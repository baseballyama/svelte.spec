/-
  Annex D.7 (SvelteSSR), package 04-state-12: runs of the model checked at build time, and the hypotheses of the theorems of
  `Pkg04State12Reqs.lean` in them.
-/
import SvelteSSR.Pkg04State12Reqs

namespace SvelteSSR.Pkg04State12.Examples

/-- A class `class Box { v = $state(1); #p = $state.raw(2); constructor(a) { this.c = $state(a); } get(_) { return this.#p; } }`, and the
  function `(_) => { o.a = 7; }` in the scope of the script. -/
def P : Prog :=
  { code := [⟨"_", .set (.var "o") "a" (.lit (.int 7))⟩],
    classes := [⟨[("v", .state false (.lit (.int 1))), ("#p", .state true (.lit (.int 2)))], ⟨"a", .set (.var "this") "c" (.state false (.var "a"))⟩,
      [("get", ⟨"_", .get (.var "this") "#p"⟩)]⟩],
    dev := true, bin := fun _ a _ => some a, truthy := fun v => v != .bool false,
    toStr := fun v => match v with | .int n => toString n | _ => "?" }

def obj (l : List (String × Exp)) : Exp := l.foldl (fun o p => .fld o p.1 p.2) (.obj false)

/-- `let o = $state({ a: 1, f: { b: 2 } }); const s = $state.snapshot(o); (() => { o.a = 7 })(); let b = new Box(3); b.v = 9;` -/
def ss : List Stm :=
  [.decl "o" (.state false (obj [("a", .lit (.int 1)), ("f", obj [("b", .lit (.int 2))])])), .decl "s" (.snap false (.var "o")),
    .exp (.call (.func 0) (.lit .undef)), .decl "b" (.new 0 (.lit (.int 3))), .exp (.set (.var "b") "v" (.lit (.int 9)))]

/-- `{b.v}<p title={o.a}>{s.a}{#if b.get()}{$state.eager(b.c)}{:else}{s.f.b}{/if}</p>` -/
def T : Tpl :=
  .expr 0 (.get (.var "b") "v") (.el "p" [⟨"title", 1, .get (.var "o") "a"⟩]
    (.expr 2 (.get (.var "s") "a") (.ifb 3 (.method (.var "b") "get" (.lit .undef)) (.expr 4 (.eager (.get (.var "b") "c")) .nil)
      (.expr 5 (.get (.get (.var "s") "f") "b") .nil) .nil)) .nil)

/-- The snapshot has kept the 1; the expression 5 is not evaluated. -/
example : (component P 5 ⟨ss, T⟩).map (fun r => (r.1, sites r.2.tr)) = some ("9<p title=\"7\">13</p>", [0, 1, 2, 3, 4]) := by decide +kernel

/-- `{#each x as y}{y}{:else}{0}{/each}{9}` for the array `[4, 5]` and for `null`: the body one time for each item, or the else fragment. -/
def E (x : Exp) : Tpl := .each 0 x "y" (.expr 1 (.var "y") .nil) (.expr 2 (.lit (.int 0)) .nil) (.expr 3 (.lit (.int 9)) .nil)
example : (component P 5 ⟨[], E (.fld (.fld (.obj true) "0" (.lit (.int 4))) "1" (.lit (.int 5)))⟩).map (fun r => (r.1, sites r.2.tr)) =
    some ("459", [0, 1, 1, 3]) := by decide +kernel
example : (component P 5 ⟨[], E (.lit .null)⟩).map (fun r => (r.1, sites r.2.tr)) = some ("09", [0, 2, 3]) := by decide +kernel

/-- The hypothesis of the third part of `mutation_before_render`: the script ends with `b.v = 9` and the template starts with `{b.v}`. -/
example : ∃ s0 : List Stm, ss = s0 ++ [.exp (.set (.var "b") "v" (.lit (.int 9)))] := ⟨ss.dropLast, rfl⟩

/-- The memory with an object `{ f: () => {} }` and a cycle `a.self = a`. -/
def m : S := ⟨[], [⟨.plain, [("n", .int 1), ("self", .ref 0)]⟩, ⟨.plain, [("f", .fn 0 [])]⟩, ⟨.inst 0, [("x", .int 1), ("#y", .int 2)]⟩], []⟩

/-- The cycle is preserved, and the copy shares nothing; a function is kept, with a warning; an instance becomes a plain object. -/
example : (snapshot true false (.ref 0) m).map (fun r => (r.1, r.2.objs.drop 3, uncloned (.ref 0) m)) =
    some (.ref 3, [⟨.plain, [("n", .int 1), ("self", .ref 3)]⟩], false) := by decide +kernel
example : (snapshot true false (.ref 1) m).map (fun r => (r.1, r.2.objs.drop 3, r.2.tr.head?, uncloned (.ref 1) m)) =
    some (.ref 3, [⟨.plain, [("f", .fn 0 [])]⟩], some .warn, true) := by decide +kernel
example : (snapshot true false (.ref 2) m).map (fun r => (r.1, r.2.objs.drop 3, r.2.tr.head?.map (· == .warn))) =
    some (.ref 3, [⟨.plain, [("x", .int 1)]⟩], some false) := by decide +kernel

/-- The hypotheses of `snapshot_total` hold for the cycle. -/
example : Closed m.objs ∧ Within m.objs.length (.ref 0) := by
  refine ⟨fun a o h p hp b hb => ?_, fun a h => by cases h; decide⟩
  have key : ∀ o ∈ m.objs, ∀ p ∈ o.props, ∀ b < 5, p.2 = .ref b → b < m.objs.length := by decide +kernel
  have big : ∀ o ∈ m.objs, ∀ p ∈ o.props, (match p.2 with | .ref b => decide (b < 5) | _ => true) = true := by decide +kernel
  have ho := List.mem_of_getElem? h
  have := big o ho p hp
  rw [hb] at this
  exact key o ho p hp b (by simpa using this) hb

/-- The memories that `read_after_put` and the others are about exist. -/
example : Good S.init ∧ ∃ s', (S.make S.init .plain).2.put (.ref 0) "k" (.int 1) = some s' := ⟨good_init, _, rfl⟩

end SvelteSSR.Pkg04State12.Examples
