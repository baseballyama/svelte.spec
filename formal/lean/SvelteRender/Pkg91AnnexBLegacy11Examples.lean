/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: the hypotheses of the theorems can be satisfied.

  A program with three components: the parent, whose children have default content with a `let:` directive, a
  comment, and a `svelte:fragment` for the slot `x`; a component `Mid`, which forwards its slot `x` to the
  slot `y` of `Leaf`; and `Leaf`.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11Server

namespace SvelteRender.Pkg91AnnexBLegacy11.Examples

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Env)

/-- Values: undefined, texts, and objects. -/
inductive Val where
  | u
  | s (s : String)
  | o (kvs : List (String × Val))

def O : Ops Val where
  undef := .u
  unbound _ := .u
  notSnippet := .u
  truthy v := match v with | .u => false | _ => true
  nullish v := match v with | .u => true | _ => false
  text v := match v with | .s t => t | _ => ""
  list v := match v with | .o kvs => kvs.map (·.2) | _ => []
  snip? _ := none
  ofSnip _ := .u
  index _ := .u
  ofText := .s
  prop? v n := match v with | .o kvs => kvs.lookup n | _ => none

example : O.LawfulText := fun _ => ⟨rfl, rfl⟩

def name (x : String) : Rd Val Val := .read x .ret

/-- The children of `<Mid let:p={v}>` in the parent, as they are in the source. -/
def src : List (Src Val) :=
  [.expr (name "a"), .expr (name "v"), .comment "c", .text " ",
    .el "svelte:fragment" [.named "slot" (.text "x")] [] [] [.text "X", .expr (name "a")],
    .el "div" [.named "shadowrootmode" (.text "open")] [] [] [.el "slot" [] [] [] []]]

def kids : List (Nd Val) := classify false false src

def parent : Comp Val := ⟨false, [], [("a", .ret (.s "A"))], [.comp 1 [] [("p", "v")] kids]⟩

/-- `<slot p={n} {...o} name-less>` and `<Leaf><slot name="x" slot="y">none</slot></Leaf>`. -/
def mid : Comp Val := ⟨true, [], [("n", .ret (.s "1")), ("o", .ret (.o [("q", .s "Q")]))],
  [.slot [.named "p" (.expr (name "n")), .spread (name "o")] [] [.text "fallback"],
    .comp 2 [] [] [.slot [.named "name" (.text "x"), .named "slot" (.text "y")] [] [.text "none"]]]⟩

def leaf : Comp Val := ⟨false, [], [], [.el "p" [] [] [] [.slot [.named "name" (.text "y")] [] [.text "leaf"]],
  .slot [] [] [.text "empty"]]⟩

def P : List (Comp Val) := [parent, mid, leaf]

def run : R Val (List (In Val) × St Val) := mL O P 30 Sc.top (root []) ⟨[], 0⟩

mutual
/-- The tags and texts of a document. -/
def flat : Ht → List String
  | .text t => [t]
  | .comment t => [t]
  | .el tag as k => ("<" ++ tag) :: (as.map (·.2) ++ flatL k ++ [">"])
/-- `flat` for a list. -/
def flatL : List Ht → List String
  | [] => []
  | x :: xs => flat x ++ flatL xs
end

/-- The mount shows the content of the parent in the places of the slot elements, the forwarded content in
    `Leaf`, the fallback content of the default slot of `Leaf`, and a `slot` in a shadow root as an element. -/
example : run.toOption.map (fun r => flatL (viewL r.1)) = some
    ["A", "1", " ", "<div", "open", "<slot", ">", ">", "<p", "X", "A", ">", "empty"] := by decide +kernel

/-- A mount that is a reachable state. -/
theorem reach : ∃ xs st, Reach O P [] xs st ∧ run = .ok (xs, st) := by
  rcases h : run with e | ⟨xs, st⟩
  · have : run.toOption.isSome = true := rfl
    rw [h] at this; cases this
  · exact ⟨xs, st, .mount h, rfl⟩

/-- After a click in the parent (`a = 'B'`) or in `Mid` (`n = '2'`), a flush gives another reachable state. -/
def later (c : Nat) (v : Val) : R Val (List (In Val) × St Val) :=
  run.bind fun r => uL O P 30 Sc.top (root []) r.1 (r.2.write [(c, v)])

example : (later 0 (.s "B")).toOption.map (fun r => flatL (viewL r.1)) = some
    ["B", "1", " ", "<div", "open", "<slot", ">", ">", "<p", "X", "B", ">", "empty"] := by decide +kernel

example : (later 1 (.s "2")).toOption.map (fun r => flatL (viewL r.1)) = some
    ["A", "2", " ", "<div", "open", "<slot", ">", ">", "<p", "X", "A", ">", "empty"] := by decide +kernel

/-- The hypotheses about positions: the component element `Mid`, its default slot element, the component
    element `Leaf` in it, and the slot element of `Leaf` for the forwarded slot. -/
example : ∃ xs st sc sc2 own ks x zs y, Reach O P [] xs st ∧
    CompAt O P [] st.cells xs sc [] [("p", "v")] kids mid own ks ∧
    SlotAt O P [] st.cells xs sc [] [("p", "v")] kids (childSc O mid own sc [] [("p", "v")] kids)
      [.named "p" (.expr (name "n")), .spread (name "o")] [] [.text "fallback"] x ∧
    At O P st.cells true [] (childSc O mid own sc [] [("p", "v")] kids) mid.tmpl ks
      (childSc O mid own sc [] [("p", "v")] kids) mid.tmpl zs ∧
    SlotAt O P [] st.cells xs (childSc O mid own sc [] [("p", "v")] kids) [] []
      [.slot [.named "name" (.text "x"), .named "slot" (.text "y")] [] [.text "none"]] sc2 [] []
      [.text "empty"] y := by
  obtain ⟨xs, st, hr, -⟩ := reach
  obtain ⟨C0, own0, ks0, h0, c0⟩ := compAt_exists hr .here (i := 0) rfl
  cases h0
  obtain ⟨path, ns, ys, i, id, c, p1, p2, p3, p4⟩ : ∃ (path : List (Nat × Nat)) (ns : List (Nd Val)) (ys : List (In Val)) (i id c : Nat),
      At O P st.cells false path Sc.top (root []) xs Sc.top ns ys ∧
      ns[i]? = some (.comp c [] [] []) ∧ ys[i]? = some (.node id .comp own0 [.fr ks0]) ∧
      P[c]? = some parent := by cases c0 with | mk a b c d => exact ⟨_, _, _, _, _, _, a, b, c, d⟩
  have hl : own0.length = parent.state.length := by
    obtain ⟨z, e1, e2⟩ := shL_get (at_shows p1 (reach_good hr).shows) p2
    rw [p3] at e1; cases e1
    obtain ⟨C, _, _, _, e3, e4, e5, -⟩ := comp_shown e2
    rw [p4] at e3; cases e3; cases e4; exact e5
  have q1 : At O P st.cells false (path ++ [(i, 0)]) Sc.top (root []) xs
      (childSc O parent own0 Sc.top [] [] []) parent.tmpl ks0 :=
    p1.trans (.step p2 p3 (by simp only [resolve, p4, hl, ↓reduceIte]; rfl) rfl rfl (fun h => by cases h) .here)
  obtain ⟨C1, own, ks, h1, c1⟩ := compAt_exists hr q1 (i := 0) rfl
  cases h1
  obtain ⟨x, s1⟩ := slotAt_exists hr c1 .here (j := 0) rfl
  obtain ⟨path', ns', ys', i', id', c', r1, r2, r3, r4⟩ : ∃ (path : List (Nat × Nat)) (ns : List (Nd Val)) (ys : List (In Val)) (i id c : Nat),
      At O P st.cells false path Sc.top (root []) xs (childSc O parent own0 Sc.top [] [] []) ns ys ∧
      ns[i]? = some (.comp c [] [("p", "v")] kids) ∧ ys[i]? = some (.node id .comp own [.fr ks]) ∧
      P[c]? = some mid := by cases c1 with | mk a b c d => exact ⟨_, _, _, _, _, _, a, b, c, d⟩
  have hl' : own.length = mid.state.length := by
    obtain ⟨z, e1, e2⟩ := shL_get (at_shows r1 (reach_good hr).shows) r2
    rw [r3] at e1; cases e1
    obtain ⟨C, _, _, _, e3, e4, e5, -⟩ := comp_shown e2
    rw [r4] at e3; cases e3; cases e4; exact e5
  have q2 : At O P st.cells false (path' ++ [(i', 0)]) Sc.top (root []) xs
      (childSc O mid own (childSc O parent own0 Sc.top [] [] []) [] [("p", "v")] kids) mid.tmpl ks :=
    r1.trans (.step r2 r3 (by simp only [resolve, r4, hl', ↓reduceIte]; rfl) rfl rfl (fun h => by cases h) .here)
  obtain ⟨C2, own2, ks2, h2, c2⟩ := compAt_exists hr q2 (i := 1) rfl
  cases h2
  obtain ⟨y, s2⟩ := slotAt_exists hr c2 .here (j := 1) rfl
  exact ⟨xs, st, _, _, own, ks, x, ks, y, hr, c1, s1, .here, s2⟩

/-- The default slot is present, and so is `x`; no node belongs to another slot. -/
example : present "default" kids = true ∧ present "x" kids = true ∧ present "y" kids = false := ⟨rfl, rfl, rfl⟩

/-- Children that make no default slot. -/
example : ∀ s ∈ ([.text " \n", .comment "c", .el "p" [.named "slot" (.text "x")] [] [] []] : List (Src Val)),
    Empty false s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · rfl
  · rfl
  · exact ⟨by decide, "x", rfl, by decide⟩

/-- The hypotheses of `slotProp_attr` and `slotProp_spread`: a spread attribute that has not the property, and one
    that has it. -/
example : Skips O [] [("o", .thunk false (.ret (.o [("q", .s "Q")])) [])] "p" (.spread (name "o")) :=
  ⟨.o [("q", .s "Q")], rfl, rfl⟩

example : valOf O [] [] (slotProp O [.spread (.ret (.o [("p", .s "s")])), .named "p" (.text "a")] "p") =
    .ok (.s "s") := slotProp_spread (a := []) rfl rfl rfl (fun e h => by simp at h)

/-- Two programs that differ in modes. -/
example : SameButMode P (P.map fun C => { C with runes := !C.runes }) := rfl

/-- Two state cells of different instances of slot content: a slot element in an each block, whose content is
    a component with a state variable. An assignment to the one changes the first item only. -/
def P2 : List (Comp Val) :=
  [⟨false, [], [("l", .ret (.o [("0", .s "a"), ("1", .s "b")]))], [.comp 1 [.named "l" (.expr (name "l"))] [] [.comp 2 [] [] []]]⟩,
    ⟨false, ["l"], [], [.each (name "l") "x" [.slot [] [] []]]⟩, ⟨false, [], [("n", .ret (.s "0"))], [.expr (name "n")]⟩]

def run2 : R Val (List (In Val) × St Val) := mL O P2 30 Sc.top (root []) ⟨[], 0⟩

example : (run2.bind fun r => uL O P2 30 Sc.top (root []) r.1 (r.2.write [(1, .s "7")])).toOption.map
    (fun r => (flatL (viewL r.1), ownedL r.1)) = some (["7", "0"], [0, 1, 2]) := by decide +kernel

end SvelteRender.Pkg91AnnexBLegacy11.Examples
