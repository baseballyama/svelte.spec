/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): the hypotheses of the theorems of
  `Pkg91AnnexBLegacy04Reqs` are satisfiable, on concrete components, and both outcomes of the
  theorems about updates occur.
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy04Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy04.Examples

open SvelteCore
open Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq isObj addB bump setProp)

/-! ## Reading a concrete state -/

/-- What is checked of the assignments of an event. -/
def summary (g : Cfg) (m : MState) (ev : Event) : List (Bind × Bool) :=
  (g.fire m ev).targets.map fun t => (t.bind, t.member)

theorem all_targets {g : Cfg} {m : MState} {ev : Event} {L : List (Bind × Bool)}
    (h : summary g m ev = L) {P : Bind → Bool → Prop} (hp : ∀ x ∈ L, P x.1 x.2) :
    ∀ t ∈ (g.fire m ev).targets, P t.bind t.member := by
  intro t ht
  exact hp (t.bind, t.member) (h ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem first_target {g : Cfg} {m : MState} {ev : Event} {n : String} {b : Bind} {mem o : Bool}
    (h : ((g.fire m ev).targets.head?.map fun t => (t.bind, t.member, isObj (t.env n).1)) =
      some (b, mem, o)) :
    ∃ t ∈ (g.fire m ev).targets, t.bind = b ∧ t.member = mem ∧ isObj (t.env n).1 = o := by
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  exact ⟨t, List.mem_of_mem_head? ht, he⟩

theorem leaf_exists {g : Cfg} {m : MState} {p : List Dir} {fs : List RFrame} {k : Kind} {e : Expr}
    (h : ((g.at m p).map fun x => (x.1, x.2.1, x.2.2.1)) = some (fs, k, e)) :
    ∃ l, g.at m p = some (fs, k, e, l) := by
  obtain ⟨⟨a, b, c, l⟩, hx, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨l, hx⟩

/-- The numbers of evaluations of the expressions at the paths `ps`. -/
def runs (g : Cfg) (m : MState) (ps : List (List Dir)) : List Nat :=
  ps.filterMap fun p => (g.at m p).map (·.2.2.2.runs)

/-- The path of the node number `n` of the root fragment. -/
def node (n : Nat) : List Dir := List.replicate n .next

theorem unique_nil {c : Comp} (h : c.stmts = []) : c.UniqueAssigns := by
  intro s hs; simp [Comp.rstmts, h] at hs

/-! ## Components -/

/-- A component without reactive statements: `let a = 1` (read and assigned by functions only),
    `const k = { n: 1 }`, `const l = [1]`, an import `i` that is `{ n: 1 }`, and `let m = 1` in the
    module script, with the functions `getA`, `getK`, `getL` that read them and `setA` that assigns
    `a`:

    `{getA()}{k.n}{getK()}{i.n}{m}{#each getL() as x}{x}{/each}<svelte:element this={getK()}>`

    and buttons for `setA()`, `m = 2`, `k.n = 2`, `i.n = 2` and `l.push(2)`. -/
def demo (forced : Bool) : Comp where
  decls := [⟨"a", .let_, false, false, .num 1⟩, ⟨"k", .const_, false, false, .ref 0⟩,
    ⟨"l", .const_, false, false, .ref 2⟩, ⟨"i", .import_, false, false, .ref 1⟩,
    ⟨"m", .let_, false, true, .num 1⟩, ⟨"getA", .func, false, false, .fn 0⟩,
    ⟨"getK", .func, false, false, .fn 1⟩, ⟨"getL", .func, false, false, .fn 2⟩,
    ⟨"setA", .func, false, false, .fn 3⟩]
  fns := [⟨"_", .ret (.path "a" [])⟩, ⟨"_", .ret (.path "k" ["n"])⟩, ⟨"_", .ret (.path "l" [])⟩,
    ⟨"_", .proc [.assign "a" [] (.lit (.num 5))]⟩]
  stmts := []
  heap := [[("n", .num 1)], [("n", .num 1)], [("0", .num 1)]]
  proxies := []
  forced := forced
  tpl := .text (.call "getA" (.lit .undef)) <| .text (.path "k" ["n"]) <|
    .text (.call "getK" (.lit .undef)) <| .text (.path "i" ["n"]) <| .text (.path "m" []) <|
    .each (.call "getL" (.lit .undef)) "x" (.text (.path "x" []) .nil) <|
    .elem (.call "getK" (.lit .undef)) <|
    .button [.call "setA" (.lit .undef)] <| .button [.assign "m" [] (.lit (.num 2))] <|
    .button [.assign "k" ["n"] (.lit (.num 2))] <| .button [.assign "i" ["n"] (.lit (.num 2))] <|
    .button [.method "l" [] (.push (.lit (.num 2)))] <| .button [.assign "l" ["0"] (.lit (.num 7))]
    .nil

/-- `demo` unmarked, and marked by the option `runes: false`. -/
def un : Cfg := { c := demo false }
@[inherit_doc un] def mk : Cfg := { c := demo true }

example : un.c.marked = false ∧ mk.c.marked = true := by decide
example : un.mount.ok = true ∧ mk.mount.ok = true := by decide +kernel

/-- `let sel = o0, opts = [o0], other = 1` with `<select bind:value={sel}>{#each opts as o}{o.n}{/each}`
    and buttons for `sel.n = 2`, `sel = sel` and `opts = opts`. -/
def sel : Cfg where
  c := {
    decls := [⟨"sel", .let_, false, false, .ref 0⟩, ⟨"opts", .let_, false, false, .ref 1⟩]
    fns := [], stmts := [], heap := [[("n", .num 1)], [("0", .ref 0)]], proxies := [], forced := false
    tpl := .select "sel" [] (.each (.path "opts" []) "o" (.text (.path "o" ["n"]) .nil) .nil) <|
      .button [.assign "sel" ["n"] (.lit (.num 2))] <| .button [.assign "sel" [] (.path "sel" [])] <|
      .button [.assign "opts" [] (.path "opts" [])] .nil }

/-- `class C { static n = 1 }` with `{C.n}` and a button for `C.n = 2`. -/
def cls (source : Bool) : Cfg where
  classSource := source
  c := {
    decls := [⟨"C", .class_, false, false, .ref 0⟩]
    fns := [], stmts := [], heap := [[("n", .num 1)]], proxies := [], forced := false
    tpl := .text (.path "C" ["n"]) <| .button [.assign "C" ["n"] (.lit (.num 2))] .nil }

/-! ## Classification, module script, constants, imports, methods -/

/-- The hypotheses of `classification_plain`: a click calls `setA`, and `a` is not legacy state. -/
example : NoUpdate un un.mount (.click 0) :=
  classification_plain (reach_settled (unique_nil rfl) .mount) _ rfl
    (all_targets (L := [(.inst "a", false)]) (by decide +kernel)
      (P := fun b mem => mem = false ∧ ∃ n, b = .inst n ∧ isLegacyState un.c n = false ∧
        un.c.isProp n = false ∧ un.c.implicit n = false ∧ un.c.isStore n = false ∧
        un.c.isImport n = false)
      (by
        simp only [List.mem_singleton, forall_eq, true_and]
        exact ⟨"a", rfl, by decide +kernel⟩))

/-- `a` changed all the same: `getA()` would return `5`. -/
example : ((un.step un.mount (.click 0)).rs.env "a").1 = .num 5 := by decide +kernel

/-- The hypotheses of `module_script`. -/
example : NoUpdate un un.mount (.click 1) :=
  module_script (reach_settled (unique_nil rfl) .mount) _
    (all_targets (L := [(.inst "m", false)]) (by decide +kernel)
      (P := fun b mem => ∃ n d, b = .inst n ∧ un.c.decl? n = some d ∧ d.modScript = true ∧
        (mem = true → un.c.indirect b = []))
      (by
        simp only [List.mem_singleton, forall_eq]
        exact ⟨"m", ⟨"m", .let_, false, true, .num 1⟩, rfl, by decide +kernel, rfl,
          fun h => by cases h⟩))
    (by decide +kernel)

/-- The hypotheses of `const_mutation`. -/
example : isLegacyState un.c "k" = true ∧ Updated un un.mount (.click 2) "k" := by
  obtain ⟨t, ht, hb, hm, _⟩ := first_target (g := un) (m := un.mount) (ev := .click 2) (n := "k")
    (b := .inst "k") (mem := true) (o := true) (by decide +kernel)
  exact const_mutation .mount _ "k" ⟨"k", .const_, false, false, .ref 0⟩ (by decide +kernel) rfl rfl
    rfl (by decide +kernel) t ht hm hb

/-- The hypotheses of `import_mutation`. -/
example : Updated un un.mount (.click 3) "i" := by
  obtain ⟨t, ht, hb, hm, _⟩ := first_target (g := un) (m := un.mount) (ev := .click 3) (n := "i")
    (b := .inst "i") (mem := true) (o := true) (by decide +kernel)
  exact import_mutation .mount _ "i" ⟨"i", .import_, false, false, .ref 1⟩ (by decide +kernel) rfl rfl
    t ht hm hb

/-- The hypotheses of `method_event`; the array itself changed. -/
example : NoUpdate un un.mount (.click 4) ∧
    (un.step un.mount (.click 4)).heap[2]? = some [("0", .num 1), ("1", .num 2)] :=
  ⟨method_event (reach_settled (unique_nil rfl) .mount) 4 [] [.method "l" [] (.push (.lit (.num 2)))]
    (by decide +kernel) (by simp) rfl, by decide +kernel⟩

/-- `let l = [1], a = 1, b = 1, x`, `{l[0]}` and the statements `$: x = a` and `$: { x = b }`, which
    assign the same binding, with buttons for `add()`, a function that calls `l.push(2)`, and for
    `a = 2`. -/
def two : Cfg where
  c := {
    decls := [⟨"l", .let_, false, false, .ref 0⟩, ⟨"a", .let_, false, false, .num 1⟩,
      ⟨"b", .let_, false, false, .num 1⟩, ⟨"x", .let_, false, false, .undef⟩,
      ⟨"add", .func, false, false, .fn 0⟩]
    fns := [⟨"_", .proc [.method "l" [] (.push (.lit (.num 2)))]⟩]
    stmts := [.assign "x" (.path "a" []), .block "x" (.path "b" [])]
    heap := [[("0", .num 1)]], proxies := [], forced := false
    tpl := .text (.path "l" ["0"]) <| .button [.call "add" (.lit .undef)] <|
      .button [.assign "a" [] (.lit (.num 2))] .nil }

/-- The hypothesis `UniqueAssigns` of `reach_settled` holds although two statements assign `x`. -/
theorem two_unique : two.c.UniqueAssigns := by
  have h : ∀ s ∈ two.c.rstmts, ∀ n ∈ s.deps, n ∉ s.assigns := by decide +kernel
  exact fun s1 h1 _ _ n hd ha _ => absurd ha (h s1 h1 n hd)

/-- The hypotheses of `no_assignment_event`, with the method called in a function; and `a = 2` runs
    the first statement only. -/
example : NoUpdate two two.mount (.click 0) ∧
    (two.step two.mount (.click 0)).heap[0]? = some [("0", .num 1), ("1", .num 2)] ∧
    ((two.step two.mount (.click 1)).rs.trace.map (·.1.id)) = [0, 1, 0] :=
  ⟨no_assignment_event (reach_settled two_unique .mount) _
    (List.map_eq_nil_iff.mp (show summary two two.mount (.click 0) = [] by decide +kernel))
    (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## Select -/

/-- The hypotheses of `select_indirect`: `sel.n = 2` invalidates `opts`. -/
example : Updated sel sel.mount (.click 0) "opts" := by
  obtain ⟨t, ht, hb, hm, ho⟩ := first_target (g := sel) (m := sel.mount) (ev := .click 0)
    (n := "opts") (b := .inst "sel") (mem := true) (o := true) (by decide +kernel)
  refine select_indirect .mount _ t ht hm [] "sel"
    (sites (.each (.path "opts" []) "o" (.text (.path "o" ["n"]) .nil) .nil) [0, 0] [])
    (List.mem_cons_self ..) hb.symm "opts" (by rw [hb]; decide) (by decide +kernel)
    ⟨[], ["opts"], none⟩ (by decide +kernel) "opts" (by decide) rfl ho

/-- The hypothesis of `select_only`: `sel = sel` invalidates `sel` and not `opts`. -/
example : ((sel.fire sel.mount (.click 1)).rs.env "sel").2 ≠ (sel.mount.rs.env "sel").2 ∧
    ((sel.fire sel.mount (.click 1)).rs.env "opts").2 = (sel.mount.rs.env "opts").2 := by
  refine ⟨by decide +kernel, Decidable.byContradiction fun hn => ?_⟩
  obtain ⟨t, ht, hb⟩ := select_only sel.mount (.click 1)
    (all_targets (L := [(.inst "sel", false)]) (by decide +kernel)
      (P := fun b mem => (∃ s, b = .inst s) ∧ (mem = true →
        ∀ x ∈ selects sel.c.tpl [0] [], resolve x.1 x.2.1 ≠ b))
      (by simp)) "opts" hn
  exact absurd hb (all_targets (L := [(.inst "sel", false)]) (by decide +kernel)
    (P := fun b _ => b ≠ .inst "opts") (by simp) t ht)

/-! ## Template expressions -/

/-- The places of `demo`: `{getA()}`, `{k.n}`, `{getK()}`, the collection `getL()` and the tag
    `getK()`. -/
def places : List (List Dir) := [node 0, node 1, node 2, node 5, node 6]

/-- `k.n = 2`: in the unmarked component every expression that read `k`, also inside `getK`, is
    evaluated again; in the marked one only `{k.n}`, whose static dependency is `k`. -/
example : runs un (un.step un.mount (.click 2)) places = [1, 2, 2, 1, 2] ∧
    runs mk (mk.step mk.mount (.click 2)) places = [1, 2, 1, 1, 1] := by decide +kernel

/-- With the other choice of the implementation-defined part, the tag is evaluated again. -/
example : runs { mk with thisFine := true }
    (Cfg.step { mk with thisFine := true } (Cfg.mount { mk with thisFine := true }) (.click 2))
    places = [1, 2, 1, 1, 2] := by decide +kernel

/-- `l[0] = 7`: the collection `getL()` is evaluated again only in the unmarked component. -/
example : runs un (un.step un.mount (.click 5)) places = [1, 1, 1, 2, 1] ∧
    runs mk (mk.step mk.mount (.click 5)) places = [1, 1, 1, 1, 1] := by decide +kernel

/-- The hypotheses of `coarse_update`, `this_update`, `coarse_collection` and
    `unmarked_update_any` hold for these places, before and after an event. -/
example : mk.c.marked = true ∧ (Expr.call "getK" (.lit .undef)).hasCall = true ∧
    (∃ l, mk.at mk.mount (node 2) = some ([], .text, .call "getK" (.lit .undef), l)) ∧
    (∃ l, mk.at (mk.step mk.mount (.click 2)) (node 2) =
      some ([], .text, .call "getK" (.lit .undef), l)) ∧
    (∃ l, mk.at mk.mount (node 6) = some ([], .this, .call "getK" (.lit .undef), l)) ∧
    (∃ l, mk.at mk.mount (node 5) = some ([], .coll, .call "getL" (.lit .undef), l)) :=
  ⟨rfl, rfl, leaf_exists (by decide +kernel), leaf_exists (by decide +kernel),
    leaf_exists (by decide +kernel), leaf_exists (by decide +kernel)⟩

/-- In a component without reactive statements, an event whose assignments are rooted at `n`, which
    is not the value of a `select`, changes the signal of `n` only. -/
theorem changed_only {g : Cfg} (hs : g.c.stmts = []) (m : MState) (ev : Event) (n : String)
    (ht : ∀ t ∈ (g.fire m ev).targets, t.bind = .inst n) (hi : g.c.indirect (.inst n) = [])
    (hl : (g.fire m ev).log = []) (d : Dep) (h : g.Changed m ev [] [] d = true) : d = .src n := by
  have ho : g.c.order = [] := by
    have : g.c.rstmts = [] := by simp [Comp.rstmts, hs]
    unfold Comp.order; rw [this]; rfl
  have henv : (g.step m ev).rs.env = (g.fire m ev).rs.env := by
    show (flush veq g.c.order _ _).env = _
    rw [ho]; rfl
  simp only [Cfg.Changed, itemsChg, Bool.or_false, henv, hl] at h
  cases d with
  | src x =>
    have hne : ((g.fire m ev).rs.env x).2 ≠ (m.rs.env x).2 := by
      intro he; simp [changedSig, veq, he] at h
    obtain ⟨t, htm, ha⟩ := invalidated_by_assignment m ev x hne
    have hb := ht t htm
    rcases ha with ha | ⟨_, ha⟩ | ⟨p, y, ha, _⟩
    · rw [hb] at ha; cases ha; rfl
    · rw [hb, hi] at ha; simp at ha
    · rw [hb] at ha; cases ha
  | _ => simp [changedSig] at h

/-- The hypotheses of `coarse_inner_state`: `k.n = 2` changes only the source of `k`, which
    `{getK()}` does not reference. -/
example (l l' : Leaf) (h : mk.at mk.mount (node 2) = some ([], .text, .call "getK" (.lit .undef), l))
    (h' : mk.at (mk.step mk.mount (.click 2)) (node 2) =
      some ([], .text, .call "getK" (.lit .undef), l')) : l' = l := by
  refine coarse_inner_state .mount (.click 2) rfl (node 2) [] [] .text _ _ l l' rfl h h' ?_
  intro d hd
  refine ⟨"k", changed_only rfl mk.mount (.click 2) "k" ?_ (by decide +kernel) (by decide +kernel) d
    hd, by decide⟩
  exact all_targets (L := [(.inst "k", true)]) (by decide +kernel) (P := fun b _ => b = .inst "k")
    (by simp)

/-- The hypotheses of `eval_call_reads`: `getK()` reads the source of `k`. -/
example : (un.eval un.mount.snap [] (.call "getK" (.lit .undef))).2 = [.src "k"] ∧
    (un.rd un.mount.snap [] "getK").1 = .fn 1 ∧
    un.c.fns[1]? = some ⟨"_", .ret (.path "k" ["n"])⟩ := by decide +kernel

/-- A state that differs from `s` in the import `i` only. -/
def other (s : Snap) : Snap := { s with env := upd s.env "i" (.num 7, 9) }

/-- The hypotheses of `eval_congr` for `{getK()}` and two states that differ in the signal of `i`,
    which it does not read. -/
example : un.eval (other un.mount.snap) [] (.call "getK" (.lit .undef)) =
    un.eval un.mount.snap [] (.call "getK" (.lit .undef)) := by
  have hn : ∀ n, (∀ d ∈ (un.top un.mount.snap n).2, d = .src "k") →
      un.top (other un.mount.snap) n = un.top un.mount.snap n := by
    intro n h
    by_cases hi : n = "i"
    · subst hi
      have := h (.src "i") (by decide +kernel)
      exact absurd this (by decide)
    · simp [Cfg.top, other, upd, hi]
  exact eval_congr _ _ [] [] _ (· = .src "k") ⟨hn, fun _ _ _ => rfl⟩ hn (by decide +kernel)

/-- A store `$s` that holds `1` and `getS()` that reads it: `{s1($s)}{getS()}` and a button for
    `$s = 2`. -/
def store (forced : Bool) : Cfg where
  c := {
    decls := [⟨"id", .func, false, false, .fn 0⟩, ⟨"getS", .func, false, false, .fn 1⟩]
    fns := [⟨"p", .ret (.path "p" [])⟩, ⟨"_", .ret (.path "$s" [])⟩]
    stmts := [], heap := [], proxies := [], forced := forced, stores := [("$s", .num 1)]
    tpl := .text (.call "id" (.path "$s" [])) <| .text (.call "getS" (.lit .undef)) <|
      .button [.assign "$s" [] (.lit (.num 2))] .nil }

/-- A store subscription is a static dependency of the expressions that reference it, and in a marked
    component not of those that call a function that reads it. -/
example : runs (store false) ((store false).step (store false).mount (.click 0)) [node 0, node 1] =
      [2, 2] ∧
    runs (store true) ((store true).step (store true).mount (.click 0)) [node 0, node 1] = [2, 1] ∧
    (store true).c.legacyTemplateDeps [] (.call "id" (.path "$s" [])) = [.inst "$s"] := by
  decide +kernel

/-! ## Classes -/

/-- The hypotheses of `mutated_class`: `{C.n}` shows `1`, and the click updates it. -/
example : (cls true).mount.ok = true ∧
    ((cls true).at (cls true).mount (node 0)).map (·.2.2.2.v) = some (some (.num 1)) ∧
    (((cls true).at ((cls true).step (cls true).mount (.click 0)) (node 0)).map (·.2.2.2.v)) =
      some (some (.num 2)) := by decide +kernel

example : isLegacyState (cls true).c "C" = true :=
  (mutated_class (g := cls true) rfl "C" ⟨"C", .class_, false, false, .ref 0⟩ (by decide +kernel) rfl
    rfl rfl (by decide +kernel) (by decide +kernel)).1

/-- The hypotheses of `class_without_source_throws`: without a source the component throws. -/
example : isLegacyState (cls false).c "C" = true ∧ (cls false).mount.ok = false := by
  decide +kernel

end SvelteLegacy.Pkg91AnnexBLegacy04.Examples
