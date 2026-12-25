/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): the hypotheses of the theorems of
  `Pkg91AnnexBLegacy05Proofs` are satisfiable, on concrete components.
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy05Proofs

namespace SvelteLegacy.Pkg91AnnexBLegacy05.Examples

/-- A check for the field `compiles` of `ItemEvent` that the kernel can evaluate. -/
theorem compiles_of (c : Comp) (h : (orderReactiveStatements c.rstmts).isOk = true) :
    ∃ ord, orderReactiveStatements c.rstmts = .ok ord := by
  cases ho : orderReactiveStatements c.rstmts with
  | ok o => exact ⟨o, rfl⟩
  | error e => rw [ho] at h; simp [Except.isOk, Except.toBool] at h

/-- `export let a = [{ items: [{ n: 1 }] }]; $: list = a; $: console.log(a[0].items[0].n);` with
    `{#each list as x}{#each x.items as y}<button on:click={() => (y.n += 5)}>` and
    `{y.n}` and `{a[0].items[0].n}` as texts. -/
def nested : Comp where
  decls := [⟨"a", .let_, true, .ref 0⟩]
  stmts := [.assign "list" (.path "a" []), .log (.path "a" ["0", "items", "0", "n"])]
  heap := [[("0", .ref 1)], [("items", .ref 2)], [("0", .ref 3)], [("n", .num 1)]]
  tpl := .each (.path "list" []) [("x", ⟨[], none⟩)] none
    (.each (.path "x" ["items"]) [("y", ⟨[], none⟩)] none
      (.button [⟨"y", ["n"], .inc 5⟩] (.text (.path "y" ["n"]) .nil)) .nil)
    (.text (.path "a" ["0", "items", "0", "n"]) .nil)

/-- The iteration of the inner block. -/
def fy : RFrame := ⟨⟨[0, 0], .path "x" ["items"], [("y", ⟨[], none⟩)]⟩, ⟨.ref 2, 0, .ref 3, .num 0, false, 0⟩⟩
/-- The iteration of the outer block. -/
def fx : RFrame := ⟨⟨[0], .path "list" [], [("x", ⟨[], none⟩)]⟩, ⟨.ref 0, 0, .ref 1, .num 0, false, 0⟩⟩
/-- The state of the handler before its assignment. -/
def st0 : HState := (specCfg nested).handler (specCfg nested).mount [fy, fx] []

/-- `ItemEvent` is satisfiable: the first event on the button of `nested`. -/
theorem nested_event : ItemEvent nested (specCfg nested).mount 0 .undef ⟨"y", ["n"], .inc 5⟩ st0 fy
    [fx] where
  compiles := compiles_of _ (by decide +kernel)
  reach := .mount
  noThrow := by decide +kernel
  event := ⟨[fy, fx], .button [⟨"y", ["n"], .inc 5⟩], [], [], ⟨[], none⟩, by decide +kernel, rfl, rfl,
    by decide +kernel⟩

/-- The hypotheses of `each_item_enclosing`, through an implicitly declared collection of the
    enclosing block and a prop: the mutation of `y` updates everything that depends on `a`. -/
theorem nested_updates : Updated (specCfg nested) (specCfg nested).mount
    ((specCfg nested).step (specCfg nested).mount 0 .undef) "a" :=
  each_item_enclosing nested_event fx [] (List.suffix_refl _) "a" (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- A text of `nested` that depends on `a` through both blocks (`DependsOn` is satisfiable). -/
example : DependsOn "a" [⟨⟨[0], .path "a" [], [("x", ⟨[], none⟩)]⟩, ⟨.ref 0, 0, .ref 1, .num 0, false, 0⟩⟩] "x" :=
  ⟨rfl, "a", by decide, rfl⟩

/-- `let a = [{ n: 1 }]; let cur;` with `$: list = a; $: cur = a;` and one block over each. -/
def flat : Comp where
  decls := [⟨"a", .const_, false, .ref 0⟩, ⟨"cur", .let_, false, .undef⟩]
  stmts := [.assign "list" (.path "a" []), .assign "cur" (.path "a" [])]
  heap := [[("0", .ref 1)], [("n", .num 1)]]
  tpl := .each (.path "list" []) [("x", ⟨[], none⟩)] none (.button [⟨"x", ["n"], .inc 5⟩] .nil)
    (.each (.path "cur" []) [("x", ⟨[], none⟩)] none (.input "x" ["n"] .nil) .nil)

/-- The iteration of the first block of `flat`. -/
def f1 : RFrame := ⟨⟨[0], .path "list" [], [("x", ⟨[], none⟩)]⟩, ⟨.ref 0, 0, .ref 1, .num 0, false, 0⟩⟩
/-- The iteration of the second block of `flat`. -/
def f2 : RFrame := ⟨⟨[1], .path "cur" [], [("x", ⟨[], none⟩)]⟩, ⟨.ref 0, 0, .ref 1, .num 0, false, 0⟩⟩

theorem flat_event : ItemEvent flat (specCfg flat).mount 0 .undef ⟨"x", ["n"], .inc 5⟩
    ((specCfg flat).handler (specCfg flat).mount [f1] []) f1 [] where
  compiles := compiles_of _ (by decide +kernel)
  reach := .mount
  noThrow := by decide +kernel
  event := ⟨[f1], .button [⟨"x", ["n"], .inc 5⟩], [], [], ⟨[], none⟩, by decide +kernel, rfl, rfl,
    by decide +kernel⟩

/-- The hypotheses of `each_item_transitive`: `a` is reached from the implicit `list`. -/
theorem flat_transitive : Updated (specCfg flat) (specCfg flat).mount
    ((specCfg flat).step (specCfg flat).mount 0 .undef) "a" :=
  each_item_transitive flat_event (by decide) "list" "a" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (follows_dep flat "list" "a" (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- The hypotheses of `each_item_mutate`: the implicit `list` itself. -/
theorem flat_mutate : Updated (specCfg flat) (specCfg flat).mount
    ((specCfg flat).step (specCfg flat).mount 0 .undef) "list" :=
  each_item_mutate flat_event "list" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The hypotheses of `each_item_let_not_followed`: the block over the declared `cur`; its
    `bind:value` leaves `a` as it is. -/
theorem flat_not_followed :
    let st := (specCfg flat).handler (specCfg flat).mount [f2] []
    ((specCfg flat).execOp [f2] st (bindOp "x" ["n"] (.str "v"))).rs.env "a" = st.rs.env "a" :=
  (each_item_let_not_followed (f := f2) (specCfg flat) [f2] _ _ rfl (p := ⟨[], none⟩) (by decide +kernel)
    (by decide +kernel) "cur" [] rfl (by decide +kernel)).1 "a" (by decide)

/-- `let a = [1, 2]` with `{#each a as x}<button on:click={() => (x += 5)}>`. -/
def prim : Comp where
  decls := [⟨"a", .let_, true, .ref 0⟩]
  stmts := []
  heap := [[("0", .num 1), ("1", .num 2)]]
  tpl := .each (.path "a" []) [("x", ⟨[], none⟩)] none (.button [⟨"x", [], .inc 5⟩] (.text (.path "x" []) .nil)) .nil

/-- The second iteration of `prim`. -/
def f3 : RFrame := ⟨⟨[0], .path "a" [], [("x", ⟨[], none⟩)]⟩, ⟨.ref 0, 1, .num 2, .num 1, false, 1⟩⟩

theorem prim_event : ItemEvent prim (specCfg prim).mount 1 .undef ⟨"x", [], .inc 5⟩
    ((specCfg prim).handler (specCfg prim).mount [f3] []) f3 [] where
  compiles := compiles_of _ (by decide +kernel)
  reach := .mount
  noThrow := by decide +kernel
  event := ⟨[f3], .button [⟨"x", [], .inc 5⟩], [], [], ⟨[], none⟩, by decide +kernel, rfl, rfl,
    by decide +kernel⟩

/-- The hypotheses of `each_item_prop`, with an assignment to the item. -/
theorem prim_prop : Updated (specCfg prim) (specCfg prim).mount
    ((specCfg prim).step (specCfg prim).mount 1 .undef) "a" :=
  each_item_prop prim_event "a" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The hypotheses of `each_item_writes_element`: element 1 of the array becomes 7. -/
theorem prim_writes :
    let st := (specCfg prim).handler (specCfg prim).mount [f3] []
    ∃ r, f3.it.coll = .ref r ∧
      ((specCfg prim).execOp [f3] st ⟨"x", [], .inc 5⟩).heap.get r (toString 1) = .num 7 := by
  obtain ⟨r, hr, he⟩ := each_item_writes_element (f := f3) (outer := []) (specCfg prim) [f3]
    ((specCfg prim).handler (specCfg prim).mount [f3] []) ⟨"x", [], .inc 5⟩ rfl rfl
    (by decide +kernel) (by decide +kernel)
  cases hr
  exact ⟨0, rfl, he.trans (by decide +kernel)⟩

/-- `class S { static items = [{ n: 1 }] }` with `{#each S.items as x}<button on:click={() => x.n++}>`. -/
def cls : Comp where
  decls := [⟨"S", .class_, false, .ref 0⟩]
  stmts := []
  heap := [[("items", .ref 1)], [("0", .ref 2)], [("n", .num 1)]]
  tpl := .each (.path "S" ["items"]) [("x", ⟨[], none⟩)] none
    (.button [⟨"x", ["n"], .inc 1⟩] (.text (.path "x" ["n"]) .nil)) .nil

/-- The hypothesis of `class_excluded_instantiates` holds for `cls`, whose class is referenced in the
    collection expression of a block whose item is updated. -/
theorem cls_hyp : ∀ n, cls.kindOf n = some .class_ → cls.updated n = false := by
  intro n h
  have : n = "S" := by
    simp only [Comp.kindOf, Comp.decl?, cls, List.find?] at h
    split at h
    · rename_i h'; simpa using (beq_iff_eq.mp h').symm
    · simp at h
  subst this
  decide +kernel

/-- `cls` is instantiated normally with the classification of the specification, whether or not a
    class declaration creates a source, and throws with the classification and the sources of the
    reference implementation (the NOTE of sec-islegacystate). -/
theorem cls_example : (specCfg cls).mount.ok = true ∧ (excludedCfg cls).mount.ok = true ∧
    (Cfg.mount { c := cls, state := refLegacyState cls, classSource := false }).ok = false :=
  ⟨by decide +kernel, by decide +kernel,
    class_as_state_throws cls (refLegacyState cls) "S" "items" [] _ _ _ _ rfl
      (by decide +kernel) (by decide +kernel)⟩

/-- `const gs = [{ items: [{ n: 1 }] }]` with
    `{#each gs as g}{#each g.items as x}<button on:click={() => (x.n += 5)}>{/each}{g.items[0].n}{/each}`:
    nothing is legacy state, and the text shows the new value because the item of the outer block
    is invalidated. -/
def constant : Comp where
  decls := [⟨"gs", .const_, false, .ref 0⟩]
  stmts := []
  heap := [[("0", .ref 1)], [("items", .ref 2)], [("0", .ref 3)], [("n", .num 1)]]
  tpl := .each (.path "gs" []) [("g", ⟨[], none⟩)] none
    (.each (.path "g" ["items"]) [("x", ⟨[], none⟩)] none
      (.button [⟨"x", ["n"], .inc 5⟩] .nil) (.text (.path "g" ["items", "0", "n"]) .nil)) .nil

/-- The iteration of the inner block of `constant`. -/
def fi : RFrame := ⟨⟨[0, 0], .path "g" ["items"], [("x", ⟨[], none⟩)]⟩, ⟨.ref 2, 0, .ref 3, .num 0, false, 0⟩⟩
/-- The iteration of the outer block of `constant`. -/
def fo : RFrame := ⟨⟨[0], .path "gs" [], [("g", ⟨[], none⟩)]⟩, ⟨.ref 0, 0, .ref 1, .num 0, false, 0⟩⟩

theorem constant_event : ItemEvent constant (specCfg constant).mount 0 .undef ⟨"x", ["n"], .inc 5⟩
    ((specCfg constant).handler (specCfg constant).mount [fi, fo] []) fi [fo] where
  compiles := compiles_of _ (by decide +kernel)
  reach := .mount
  noThrow := by decide +kernel
  event := ⟨[fi, fo], .button [⟨"x", ["n"], .inc 5⟩], [], [], ⟨[], none⟩, by decide +kernel, rfl, rfl,
    by decide +kernel⟩

/-- The hypotheses of `each_item_assign_context`. -/
theorem constant_context : ∃ f' outer', (f' :: outer') <:+ [fo] ∧ f'.sf.pos = [0] ∧
    f'.sf.declares "g" = true ∧ ItemUpdated (specCfg constant)
      ((specCfg constant).step (specCfg constant).mount 0 .undef) (ipath (f' :: outer')) :=
  each_item_assign_context constant_event [0] "g" (by decide +kernel)

/-- No binding of `constant` is legacy state, and the text of the outer block shows 6 after the
    event. -/
theorem constant_shows : isLegacyState constant "gs" = false ∧
    ((leaves constant.tpl [0] [] ((specCfg constant).step (specCfg constant).mount 0 .undef).dom).map
      fun x => x.2.2) = [some (.num 6)] :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The hypotheses of `each_item_let_event`: the block over the declared `cur` of `flat`. -/
theorem flat_let_event :
    ((specCfg flat).step (specCfg flat).mount 1 (.str "v")).rs.env "a" =
      (specCfg flat).mount.rs.env "a" := by
  have H : ItemEvent flat (specCfg flat).mount 1 (.str "v") (bindOp "x" ["n"] (.str "v"))
      ((specCfg flat).handler (specCfg flat).mount [f2] []) f2 [] :=
    { compiles := compiles_of _ (by decide +kernel)
      reach := .mount
      noThrow := by decide +kernel
      event := ⟨[f2], .input "x" ["n"], [], [], ⟨[], none⟩, by decide +kernel, rfl, rfl,
        by decide +kernel⟩ }
  have hctl : (controls flat.tpl [0] [] (specCfg flat).mount.dom)[1]? =
      some ([f2], .input "x" ["n"]) := by decide +kernel
  refine (each_item_let_event H ?_ "cur" [] rfl (by decide +kernel)).1 "a" (by decide) ?_
  · intro x hx
    rw [hctl] at hx
    cases hx; rfl
  · rintro ⟨s, hs, e, he⟩
    simp only [flat, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp at he

/-- `let a = [{ id: 1 }, { id: 2, n: 4 }]; const r = [the same items, reversed];` with
    `{#each a as { n = 5 } (id)}<button on:click={() => (n += 1)}>{n}{/each}` and a button
    `a = r` after the block. -/
def keyed : Comp where
  decls := [⟨"a", .let_, false, .ref 0⟩, ⟨"r", .const_, false, .ref 1⟩]
  stmts := []
  heap := [[("0", .ref 2), ("1", .ref 3)], [("0", .ref 3), ("1", .ref 2)], [("id", .num 1)],
    [("id", .num 2), ("n", .num 4)]]
  tpl := .each (.path "a" []) [("n", ⟨["n"], some 5⟩)] (some ["id"])
    (.button [⟨"n", [], .inc 1⟩] (.text (.path "n" []) .nil))
    (.button [⟨"a", [], .const (.ref 1)⟩] .nil)

/-- A default value is shown and is the old value of a compound assignment, and after a reorder an
    assignment writes the element that the iteration stands for now. -/
theorem keyed_shows :
    let g := specCfg keyed
    let shown := fun (m : MState) => (leaves keyed.tpl [0] [] m.dom).map fun x => x.2.2
    let m1 := g.step g.mount 2 .undef
    let m2 := g.step m1 1 .undef
    shown g.mount = [some (.num 5), some (.num 4)] ∧ shown m1 = [some (.num 4), some (.num 5)] ∧
      shown m2 = [some (.num 4), some (.num 6)] ∧ m2.heap.get 2 "n" = .num 6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end SvelteLegacy.Pkg91AnnexBLegacy05.Examples
