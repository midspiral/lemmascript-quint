import { test, type TestContext } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { emitQuintFile, loadTypedInfo } from "../src/index.js";
import {
  BinderFactory,
  qBinop,
  qBlock,
  qCallGlobal,
  qGlobal,
  qInt,
  qJoin,
  qLambda,
  qList,
  qMethod,
  qRecord,
  qTuple,
  qVar,
  renderPureDef,
  renderScopedBody,
  sanitizeBinderHint,
  type QExpr,
  type QLet,
} from "../src/quint-ir.js";

function hasQuint(): boolean {
  return spawnSync("quint", ["--version"]).status === 0;
}

function checkQuint(
  t: TestContext,
  source: string,
  checks: string,
  opts?: { candidates?: string[] },
): string {
  const cwd = mkdtempSync(path.join(tmpdir(), "lq-hygiene-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const src = path.join(cwd, "item.ts");
  writeFileSync(src, "//@ backend dafny\n" + source);
  const qnt = emitQuintFile(loadTypedInfo(src, { bodies: true }), "item.ts", opts);
  if (!hasQuint()) {
    t.skip("Quint unavailable");
    return qnt;
  }
  writeFileSync(path.join(cwd, "item.contracts.qnt"), qnt);
  writeFileSync(
    path.join(cwd, "probe.qnt"),
    `module probe {\n  import item_contracts.* from "./item.contracts"\n${checks}\n}\n`,
  );
  execFileSync("quint", ["test", "probe.qnt", "--backend=typescript", "--seed=0x42"], {
    cwd,
    stdio: "pipe",
  });
  return qnt;
}

test("quint-ir enforces fail-closed binder lookup and collision-free scoped rendering", () => {
  const bf = new BinderFactory();
  const dangling = bf.create("ghost");
  assert.throws(
    () => renderScopedBody([], [qVar(dangling)]),
    /Unbound Quint binder 'ghost'/,
  );

  // Two distinct binders sharing the same reserved hint avoid both each other and a free global `_item`.
  const p1 = bf.create("item", { ty: "int" });
  const p2 = bf.create("_item", { ty: "int" });
  const { code } = renderPureDef({
    name: "cmp",
    params: [p1, p2],
    retTy: "bool",
    clauses: [qBinop("==", qBinop("+", qVar(p1), qVar(p2)), qGlobal("_item"))],
  });
  assert.match(code, /pure def cmp\(_item0: int, _item1: int\): bool =/);
  assert.match(code, /\(\(_item0 \+ _item1\) == _item\)/);

  // Sibling lambdas reuse clean names while nested lambdas avoid enclosing binders.
  const xs = bf.create("xs", { ty: "List[int]" });
  const i1 = bf.create("i");
  const i2 = bf.create("i");
  const iNested = bf.create("i");
  const body = qBinop(
    "and",
    qMethod(qMethod(qVar(xs), "indices", []), "forall", [
      qLambda(
        [i1],
        qMethod(qMethod(qVar(xs), "indices", []), "exists", [
          qLambda([iNested], qBinop("==", qVar(i1), qVar(iNested))),
        ]),
      ),
    ]),
    qMethod(qMethod(qVar(xs), "indices", []), "forall", [
      qLambda([i2], qBinop(">=", qVar(i2), qInt("0"))),
    ]),
  );
  const siblingRes = renderScopedBody([xs], [body]);
  assert.match(siblingRes.body, /forall\(i => xs\.indices\(\)\.exists\(i0 => \(i == i0\)\)\)/);
  assert.match(siblingRes.body, /and xs\.indices\(\)\.forall\(i => \(i >= 0\)\)/);

  // Sequential block `lets` evaluate RHS before binding the LHS (let* semantics).
  const xParam = bf.create("x", { ty: "int" });
  const xLocal = bf.create("x");
  const letBlock = qBlock(
    [{ binder: xLocal, value: qBinop("+", qVar(xParam), qInt("1")) }],
    qBinop("+", qVar(xLocal), qCallGlobal("f", [qVar(xParam)])),
    4,
  );
  const letRes = renderScopedBody([xParam], [letBlock]);
  assert.match(letRes.body, /val x0 = \(x \+ 1\)/);
  assert.match(letRes.body, /\(x0 \+ f\(x\)\)/);

  // Wildcard `_` and JS `$` identifiers sanitize to valid Quint identifiers.
  assert.equal(sanitizeBinderHint("_"), "_v");
  assert.equal(sanitizeBinderHint("a$1"), "a_1");

  // Immutability invariant: mutating caller-owned collections after construction
  // never alters previously constructed QExpr or Binder values.
  const joinParts: QExpr[] = [qInt(1)];
  const joined = qJoin(" and ", joinParts, true);
  joinParts.push(qInt(2));
  assert.equal(renderScopedBody([], [joined]).body, "(1)");

  const callArgs: QExpr[] = [qInt(1)];
  const callNode = qCallGlobal("f", callArgs);
  callArgs.push(qInt(2));
  assert.equal(renderScopedBody([], [callNode]).body, "f(1)");

  const listElems: QExpr[] = [qInt(1)];
  const listNode = qList(listElems);
  const tupleNode = qTuple(listElems);
  listElems.push(qInt(2));
  assert.equal(renderScopedBody([], [listNode]).body, "[1]");
  assert.equal(renderScopedBody([], [tupleNode]).body, "(1)");

  const fields = [{ name: "a", value: qInt(1) }];
  const recNode = qRecord(fields);
  fields.push({ name: "b", value: qInt(2) });
  fields[0].name = "mutated";
  assert.equal(renderScopedBody([], [recNode]).body, "{ a: 1 }");

  const bLet = bf.create("t");
  const lets: QLet[] = [{ binder: bLet, value: qInt(1) }];
  const blockNode = qBlock(lets, qVar(bLet), 4);
  lets.push({ binder: bf.create("u"), value: qInt(2) });
  assert.equal(renderScopedBody([], [blockNode]).body, "{\n    val t = 1\n    t\n  }");

  const avoidSet = new Set(["x"]);
  const bAvoid = bf.create("x", { avoid: avoidSet });
  avoidSet.delete("x");
  assert.equal(renderScopedBody([bAvoid], [qVar(bAvoid)]).body, "x0");
});

test("hygienic binding prevents reserved-word and generated-binder capture against helpers and params", (t) => {
  checkQuint(
    t,
    String.raw`
export type Slot =
  | { tag: "free" }
  | { tag: "used"; v: number };

export interface Box {
  a: number;
  b: number;
}

export function _item(): number {
  //@ ensures \result === 2
  return 2;
}

export function _item0(): number {
  //@ ensures \result === 2
  return 2;
}

export function _val(n: number): number {
  //@ ensures \result === n + 10
  return n + 10;
}

export function same(item: number): boolean {
  //@ ensures \result === (item === _item())
  return item === _item();
}

export function ok(_item: number): boolean {
  //@ ensures \result === (_item === 4 && forall(item, 0 <= item && item < 1 ==> item !== _item0()))
  return _item === 4;
}

export function firstMatch(xs: number[], _item: number): number {
  //@ decreases xs.length
  if (xs.length === 0) return _item;
  const item = xs[0];
  if (item > 0) return item + _item0();
  return firstMatch(xs.slice(1), _item);
}

export function arrayHas(xs: number[], _idx: number): boolean {
  //@ ensures \result === xs.includes(_idx)
  return xs.includes(_idx);
}

export function arrayHasIn(xs: number[], _idx: number): boolean {
  //@ ensures \result === (_idx in xs)
  return xs.includes(_idx);
}

export function firstOrElse(xs: number[], _el: number): number {
  //@ decreases xs.length
  if (xs.length === 0) return _el;
  if (xs[0] > 0) return xs[0];
  return firstOrElse(xs.slice(1), _el);
}

export function bothItemParams(item: number, _item: number): number {
  //@ ensures \result === item - _item
  return item - _item;
}

export function reservedVsNaryHelper(val: number): number {
  //@ ensures \result === val + _val(val)
  return val + _val(val);
}

export function paramNamedRange(range: number, v: number): number[] {
  //@ requires range >= 0
  //@ decreases range
  if (range === 0) return [];
  return [v, ...paramNamedRange(range - 1, v)];
}

export function paramNamedCtor(Free: number): Slot {
  //@ ensures \result === (Free > 0 ? { tag: "free" } : { tag: "used", v: Free })
  return Free > 0 ? { tag: "free" } : { tag: "used", v: Free };
}

export function wildcardBound(): boolean {
  //@ ensures \result === exists(_, 0 <= _ && _ < 3 && _ === 2)
  return true;
}

export function mkBox(item: number): Box {
  //@ ensures \result.a === item
  //@ ensures \result.b === _item()
  return { a: item, b: _item() };
}
`,
    `
  run sameTest = same(3) == false and same(2) == true and same_valid(3) == Set(false) and same_valid(2) == Set(true)
  run okTest = ok_valid(4) == Set(true)
  run firstMatchTest = firstMatch([5], 4) == 7 and firstMatch([-1], 4) == 4
  run includesTest = arrayHas_valid([7], 7) == Set(true) and arrayHasIn_valid([7], 7) == Set(true)
  run firstOrElseTest = firstOrElse([8], 0) == 8 and firstOrElse([-1], 9) == 9
  run bothItemTest = bothItemParams(10, 3) == 7 and bothItemParams_valid(10, 3) == Set(7)
  run naryHelperTest = reservedVsNaryHelper(5) == 20 and reservedVsNaryHelper_valid(5) == Set(20)
  run rangeParamTest = paramNamedRange(3, 9) == [9, 9, 9]
  run ctorParamTest = paramNamedCtor(1) == Free and paramNamedCtor(-2) == Used({ v: -2 })
  run wildcardTest = wildcardBound_valid == Set(true)
  run candidatesTest = mkBox_candidates(5) == Set({ a: 5, b: 2 })
`,
    { candidates: ["mkBox"] },
  );
});

test("alpha-renaming invariance across adversarial parameter, local, and quantifier names", (t) => {
  // Systematically rename source variables across every binding construct in the emitter
  // (scalar contracts, includes/in, quantifiers, nested quantifiers, all five structural
  // folds, and --candidates) to adversarial names and check identical Quint evaluation.
  const adversarialTuples: readonly {
    tag: string;
    a: string;
    b: string;
    c: string;
    d: string;
    q1: string;
    q2: string;
    h: string;
    l1: string;
    l2: string;
  }[] = [
    { tag: "canon", a: "xs", b: "x", c: "y", d: "z", q1: "i", q2: "j", h: "h", l1: "u", l2: "w" },
    // Reserved Quint keywords colliding with 0-ary `_item()`, `_item0()`, and n-ary `_val(k)` helpers
    { tag: "adv1", a: "item", b: "val", c: "all", d: "match", q1: "val", q2: "_item", h: "_acc", l1: "_acc", l2: "_el" },
    // Generated fold/includes binders (`_idx`, `_el`, `_h`, `_acc`, `_i`, `_s`, `_r`)
    { tag: "adv2", a: "_el", b: "_idx", c: "_h", d: "_acc", q1: "_acc", q2: "_idx", h: "_acc", l1: "_s", l2: "_r" },
    // Result/oracle/wildcard binders (`res`, `_res`, `_r`, `result`, `_`)
    { tag: "adv3", a: "res", b: "_res", c: "_r", d: "result", q1: "_", q2: "_res", h: "item", l1: "val", l2: "_idx" },
    // Quint built-in `range` as repeat count plus `_i`, `_s`, `_exact`, `_b`, `_v`
    { tag: "adv4", a: "_s", b: "range", c: "_i", d: "_exact", q1: "_i", q2: "range", h: "_b", l1: "_exact", l2: "_v" },
    { tag: "adv5", a: "_starts", b: "_b", c: "_v", d: "Free", q1: "_b", q2: "_v", h: "Free", l1: "_exact", l2: "_res" },
    // Parameter `val`/`item` alongside `item`/`val` quantifiers and `_h`/`_i` locals
    { tag: "adv6", a: "arr", b: "val", c: "item", d: "_idx", q1: "item", q2: "val", h: "res", l1: "_h", l2: "_i" },
  ];

  const candidateFns: string[] = [];
  const decls: string[] = [
    `
export type Tag = { tag: "free" } | { tag: "held"; v: number };
export interface Pair { a: number; b: number; }
export function _item(): number {
  //@ ensures \\result === 2
  return 2;
}
export function _item0(): number {
  //@ ensures \\result === 3
  return 3;
}
export function _val(k: number): number {
  //@ ensures \\result === k + 10
  return k + 10;
}
`,
  ];

  const checks: string[] = [];

  for (const v of adversarialTuples) {
    const s = v.tag;
    candidateFns.push(`mkPair_${s}`);
    decls.push(`
export function pred_${s}(${v.a}: number[], ${v.b}: number, ${v.c}: number): boolean {
  //@ ensures \\result === (${v.a}.includes(${v.b}) && (${v.c} in ${v.a}) && forall(${v.q1}, 0 <= ${v.q1} && ${v.q1} < ${v.a}.length ==> exists(${v.q2}, 0 <= ${v.q2} && ${v.q2} < ${v.a}.length && ${v.a}[${v.q2}] >= ${v.a}[${v.q1}])) && ${v.b} !== _item() && _val(${v.c}) > _item0())
  return ${v.a}.includes(${v.b}) && ${v.a}.includes(${v.c}) && ${v.b} !== _item() && _val(${v.c}) > _item0();
}

export function sumFold_${s}(${v.a}: number[], ${v.b}: number, ${v.c}: number): number {
  //@ decreases ${v.a}.length
  if (${v.a}.length === 0) return ${v.b};
  const ${v.l1} = ${v.a}[0] + ${v.c};
  const ${v.l2} = ${v.l1} + _item();
  return ${v.l2} + sumFold_${s}(${v.a}.slice(1), ${v.b}, ${v.c});
}

export function firstAlias_${s}(${v.a}: number[], ${v.b}: number, ${v.c}: number): number {
  //@ decreases ${v.a}.length
  if (${v.a}.length === 0) return ${v.c} + _item();
  const ${v.h} = ${v.a}[0];
  if (${v.h} > ${v.b}) return ${v.h} + _item0();
  return firstAlias_${s}(${v.a}.slice(1), ${v.b}, ${v.c});
}

export function firstDirect_${s}(${v.a}: number[], ${v.b}: number, ${v.c}: number): number {
  //@ decreases ${v.a}.length
  if (${v.a}.length === 0) return ${v.c};
  if (${v.a}[0] > ${v.b}) return ${v.a}[0] + ${v.b};
  return firstDirect_${s}(${v.a}.slice(1), ${v.b}, ${v.c});
}

export function repeatFold_${s}(${v.b}: number, ${v.c}: number): number[] {
  //@ requires ${v.b} >= 0
  //@ decreases ${v.b}
  if (${v.b} === 0) return [];
  return [${v.c} + _item(), ...repeatFold_${s}(${v.b} - 1, ${v.c})];
}

export function mapFold_${s}(${v.a}: number[], ${v.b}: number): number[] {
  //@ decreases ${v.a}.length
  if (${v.a}.length === 0) return [];
  const ${v.h} = ${v.a}[0];
  const rest = mapFold_${s}(${v.a}.slice(1), ${v.b});
  if (${v.h} > 0) return [${v.h} + ${v.b} + _item(), ...rest];
  return [${v.h}, ...rest];
}

export function sliceFold_${s}(${v.a}: number[], ${v.b}: number, ${v.c}: number, ${v.d}: number): number[] {
  //@ decreases ${v.a}.length
  if (${v.a}.length === 0) return [];
  if (${v.b} === 0) {
    if (${v.c} === 0) return ${v.a};
    return [${v.d} + _item(), ...sliceFold_${s}(${v.a}.slice(1), 0, ${v.c} - 1, ${v.d})];
  }
  return [${v.a}[0], ...sliceFold_${s}(${v.a}.slice(1), ${v.b} - 1, ${v.c}, ${v.d})];
}

export function mkPair_${s}(${v.b}: number, ${v.c}: number): Pair {
  //@ ensures \\result.a === ${v.b} + _item()
  //@ ensures \\result.b === _val(${v.c})
  return { a: ${v.b} + _item(), b: _val(${v.c}) };
}
`);

    if (s !== "canon") {
      checks.push(`
  run alpha_${s}_Test =
    pred_${s}_valid([1, 5, 7], 5, 7) == pred_canon_valid([1, 5, 7], 5, 7) and
    pred_${s}_valid([2, 5], 2, 5) == pred_canon_valid([2, 5], 2, 5) and
    pred_${s}_valid([1, 5], 9, 5) == pred_canon_valid([1, 5], 9, 5) and
    sumFold_${s}([1, 4], 10, 3) == sumFold_canon([1, 4], 10, 3) and
    firstAlias_${s}([-1, 6, 9], 2, 5) == firstAlias_canon([-1, 6, 9], 2, 5) and
    firstAlias_${s}([-1, 1], 2, 5) == firstAlias_canon([-1, 1], 2, 5) and
    firstDirect_${s}([-1, 6, 9], 2, 5) == firstDirect_canon([-1, 6, 9], 2, 5) and
    firstDirect_${s}([-1, 1], 2, 5) == firstDirect_canon([-1, 1], 2, 5) and
    repeatFold_${s}(3, 4) == repeatFold_canon(3, 4) and
    mapFold_${s}([-2, 3, 5], 7) == mapFold_canon([-2, 3, 5], 7) and
    sliceFold_${s}([1, 2, 3, 4], 1, 2, 8) == sliceFold_canon([1, 2, 3, 4], 1, 2, 8) and
    mkPair_${s}_candidates(4, 5) == mkPair_canon_candidates(4, 5)
`);
    }
  }

  // Also assert exact baseline semantics for canon so all variants agree with the true answer.
  checks.unshift(`
  run canonOracleTest =
    pred_canon_valid([1, 5, 7], 5, 7) == Set(true) and
    pred_canon_valid([2, 5], 2, 5) == Set(false) and
    pred_canon_valid([1, 5], 9, 5) == Set(false) and
    sumFold_canon([1, 4], 10, 3) == 25 and
    firstAlias_canon([-1, 6, 9], 2, 5) == 9 and
    firstAlias_canon([-1, 1], 2, 5) == 7 and
    firstDirect_canon([-1, 6, 9], 2, 5) == 8 and
    firstDirect_canon([-1, 1], 2, 5) == 5 and
    repeatFold_canon(3, 4) == [6, 6, 6] and
    mapFold_canon([-2, 3, 5], 7) == [-2, 12, 14] and
    sliceFold_canon([1, 2, 3, 4], 1, 2, 8) == [1, 10, 10, 4] and
    mkPair_canon_candidates(4, 5) == Set({ a: 6, b: 15 })
`);

  checkQuint(t, decls.join("\n"), checks.join("\n"), { candidates: candidateFns });
});

test("hygienic binding handles Quint built-ins, nested same-name shadowing, and model_<fn> callers", (t) => {
  checkQuint(
    t,
    String.raw`
export function pick(n: number): number {
  //@ extern
  //@ ensures 0 <= \result && \result <= n
  return 0;
}

export function builtinParams(size: number, head: number, tail: number, next: number, to: number): number {
  //@ ensures \result === size + head + tail + next + to
  return size + head + tail + next + to;
}

export function nestedSameName(xs: number[]): boolean {
  //@ ensures \result === forall(item, 0 <= item && item < xs.length ==> exists(item, 0 <= item && item < xs.length && xs[item] > 0))
  return xs.length === 0 || xs.some(v => v > 0);
}

export function nestedWildcard(xs: number[]): boolean {
  //@ ensures \result === forall(_, 0 <= _ && _ < xs.length ==> exists(_, 0 <= _ && _ < xs.length && xs[_] > 0))
  return xs.length === 0 || xs.some(v => v > 0);
}

export function useModelAdversarial(item: number, _r: number, res: number, size: number): boolean {
  //@ ensures \result === (pick(item) + pick(size) >= _r && res >= 0)
  return pick(item) + pick(size) >= _r && res >= 0;
}
`,
    `
  pure def idPick(k: int): int = k
  run builtinsTest = builtinParams(1, 2, 3, 4, 5) == 15 and builtinParams_valid(1, 2, 3, 4, 5) == Set(15)
  run nestedShadowTest =
    nestedSameName_valid([0, 3]) == Set(true) and
    nestedSameName_valid([0, -1]) == Set(false) and
    nestedWildcard_valid([0, 3]) == Set(true) and
    nestedWildcard_valid([0, -1]) == Set(false)
  run modelCallerTest =
    useModelAdversarial_valid(idPick, 2, 5, 1, 3) == Set(true) and
    useModelAdversarial_valid(idPick, 2, 6, 1, 3) == Set(false)
`,
  );
});

test("parameters avoid type aliases and the assume keyword", t => {
  checkQuint(t, String.raw`
export interface Box { a: number }
export interface res { b: number }
export function make(Box: number): Box {
  //@ ensures \result === { a: Box }
  return { a: Box };
}
export function project(Box: Box): number {
  //@ ensures \result === Box.a
  return Box.a;
}
export function makeRes(x: number): res {
  //@ ensures \result === { b: x }
  return { b: x };
}
export function identity(assume: number): number {
  //@ ensures \result === assume
  return assume;
}
`, `
  run aliasTest = project_valid(make(7)) == Set(7) and makeRes(4).b == 4
  run keywordTest = identity_valid(3) == Set(3)
`);
});
