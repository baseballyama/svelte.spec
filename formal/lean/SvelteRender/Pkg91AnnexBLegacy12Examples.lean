/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: the hypotheses of the theorems can be satisfied.

  A program whose root renders `Mid` with `let:` directives and named content, `Mid` again with implicit
  `children`, with snippet blocks, and with an attribute `children`.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Interop

namespace SvelteRender.Pkg91AnnexBLegacy12.Examples

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Env)

/-- Values: `undefined`, texts, objects, arrays and functions. -/
inductive Val where
  | u
  | s (s : String)
  | o (kvs : List (String × Val))
  | a (vs : List Val)
  | f

def O : Ops Val where
  undef := .u
  unbound _ := .u
  notSnippet := .u
  truthy v := match v with | .u => false | _ => true
  nullish v := match v with | .u => true | _ => false
  text v := match v with | .s t => t | _ => ""
  list v := match v with | .a vs => vs | _ => []
  snip? _ := none
  ofSnip _ := .f
  index _ := .u
  ofText := .s
  entries v := match v with | .o kvs => kvs | _ => []
  obj := .o
  isUndef v := match v with | .u => true | _ => false
  iter v := match v with | .a vs => some vs | _ => none
  arr := .a
  yes := .s "yes"
  typeError := .s "TypeError"
  invalidDefault := .s "invalid_default_snippet"

theorem lawful : O.Lawful := ⟨fun _ => rfl, rfl, rfl, fun _ => rfl⟩

def name (x : String) : Rd Val Val := .read x .ret

/-- The expression `x.k`. -/
def member (x k : String) : Rd Val Val := .read x fun v => .ret (O.get v k)

/-- `let:p={{ k, j: d = 'D' }}`. -/
def pat : Pat Val := .obj (.cons "k" (.id "k") none (.cons "j" (.id "d") (some (.ret (.s "D"))) .nil)) none

def lets : List (Let Val) := [("p", pat), ("n", .id "n"), ("n", .id "m")]

/-- `<b slot="x" let:n={q}>{q}</b>` and `<Leaf slot="x" let:n={q} v={q} />`, after the default content. -/
def kids : List (Nd Val) :=
  [.expr (name "k"), .expr (name "d"), .expr (name "n"), .expr (name "m"), .expr (name "a"),
    .el "b" [.named "slot" (.text "x")] [("n", .id "q")] [] [.expr (name "q")],
    .comp 2 [.named "slot" (.text "x"), .named "v" (.name "q")] [("n", .id "q")] []]

/-- `{#snippet x(props, more)}{props.n}{a}{/snippet}`, and a snippet for the default slot. -/
def snips : List (Nd Val) :=
  [.snippet "x" [.id "props", .id "more"] [.expr (member "props" "n"), .expr (name "a")],
    .snippet "children" [] [.text "S"]]

def parent (k : List (Nd Val)) : Comp Val := ⟨false, [], [("a", .ret (.s "A"))], k⟩

/-- `<slot p={o} n={n}>fallback</slot><slot name="x" n={n} />{$$slots.default}{$$slots.x}{$$slots.y}`. -/
def slots : List (Nd Val) :=
  [.slot [.named "p" (.expr (name "o")), .named "n" (.expr (name "n"))] [] [.text "fallback"],
    .slot [.named "name" (.text "x"), .named "n" (.expr (name "n"))] [] [],
    .expr (member "$$slots" "default"), .expr (member "$$slots" "x"), .expr (member "$$slots" "y")]

def mid (t : List (Nd Val)) : Comp Val :=
  ⟨true, ["children"], [("n", .ret (.s "1")), ("o", .ret (.o [("k", .s "K")]))], t⟩

def leaf : Comp Val := ⟨false, ["v"], [], [.expr (name "v")]⟩

def P (k t : List (Nd Val)) : List (Comp Val) := [parent k, mid t, leaf]

def run (k t : List (Nd Val)) : R Val (List (In Val) × St Val) := mL O (P k t) 30 Sc.top (root []) ⟨[], 0⟩

mutual
/-- The tags and texts of a document. -/
def flat : Ht → List String
  | .text t => [t]
  | .el tag as k => ("<" ++ tag) :: (as.map (·.2) ++ flatL k ++ [">"])
/-- `flat` for a list. -/
def flatL : List Ht → List String
  | [] => []
  | x :: xs => flat x ++ flatL xs
end

def shown (k t : List (Nd Val)) : Option (List String) := (run k t).toOption.map fun r => flatL (viewL r.1)

/-- `let:` directives: the content has the slot props, the named children have those of their slot, and the
    attribute `v={q}` of `Leaf` reads the directive of `Leaf`. -/
example : shown [.comp 1 [] lets kids] slots = some
    ["K", "D", "1", "1", "A", "<b", "x", "1", ">", "1", "yes", "yes", ""] := by decide +kernel

/-- Snippet blocks fill the slots, and `$$slots` has them. -/
example : shown [.comp 1 [] [] snips] slots = some ["S", "1", "A", "yes", "yes", ""] := by decide +kernel

/-- An attribute `children` does not fill the default slot. -/
example : shown [.comp 1 [.named "children" (.expr (.ret .f))] [] []] slots = some
    ["fallback", "yes", "", ""] := by decide +kernel

/-- The default content is the `children` snippet in a runes mode component. -/
example : shown [.comp 1 [] [] [.expr (name "a")]] [.render "children" false []] = some ["A"] := by
  decide +kernel

/-- With a `let:` directive, `children` throws. -/
example : (match run [.comp 1 [] lets kids] [.render "children" false []] with
    | .error (.js (.s c)) => c == "invalid_default_snippet" | _ => false) = true := by decide +kernel

/-- After `n = '2'` in `Mid`, a flush gives the new values. -/
example : (((run [.comp 1 [] lets kids] slots).bind fun r =>
    uL O (P [.comp 1 [] lets kids] slots) 30 Sc.top (root []) r.1 (r.2.write [(1, .s "2")])).toOption.map
      fun r => flatL (viewL r.1)) = some ["K", "D", "2", "2", "A", "<b", "x", "2", ">", "2", "yes", "yes", ""] := by
  decide +kernel

/-! ## Positions -/

theorem comp_length {Q : List (Comp Val)} {σ : List Val} {sc : Sc Val} {c id : Nat} {attrs : List (Attr Val)}
    {l : List (Let Val)} {k : List (Nd Val)} {own : Own} {ps : List (In Val)} {C : Comp Val}
    (h : shN O Q σ sc (.comp c attrs l k) (.node id .comp own ps)) (hC : Q[c]? = some C) :
    own.cells.length = C.state.length := by
  simp only [shN, resolve, hC] at h
  obtain ⟨⟨parts, h1, -⟩, -⟩ := h
  split at h1
  · assumption
  · cases h1

/-- Every component element at the top of the template of the root has an instance (`CompAt`), and every slot
    element at the top of the template of `Mid` has one (`SlotAt`), whatever the attributes, the directives and
    the children are: the hypotheses about positions of all theorems hold for the programs above. -/
theorem positions {attrs : List (Attr Val)} {l : List (Let Val)} {k t : List (Nd Val)}
    (h : (run [.comp 1 attrs l k] t).toOption.isSome = true) :
    ∃ xs st own0 own ks, Reach O (P [.comp 1 attrs l k] t) [] xs st ∧
      CompAt O (P [.comp 1 attrs l k] t) [] st.cells xs
        (childSc O (parent [.comp 1 attrs l k]) own0 Sc.top [] [] []) attrs l k (mid t) own ks ∧
      ∀ (j : Nat) (sattrs : List (Attr Val)) (slets : List (Let Val)) (fb : List (Nd Val)),
        t[j]? = some (.slot sattrs slets fb) →
        ∃ x, SlotAt O (P [.comp 1 attrs l k] t) [] st.cells xs
          (childSc O (parent [.comp 1 attrs l k]) own0 Sc.top [] [] []) attrs l k
          (childSc O (mid t) own (childSc O (parent [.comp 1 attrs l k]) own0 Sc.top [] [] []) attrs l k)
          sattrs slets fb x := by
  rcases e : run [.comp 1 attrs l k] t with e' | ⟨xs, st⟩
  · rw [e] at h; cases h
  have hr : Reach O (P [.comp 1 attrs l k] t) [] xs st := .mount e
  obtain ⟨z, e1, e2⟩ := shL_get (reach_shows hr) (i := 0) rfl
  obtain ⟨C0, id, own0, ks0, h0, rfl, -⟩ := comp_shown e2
  cases h0
  have hl := comp_length e2 (C := parent [.comp 1 attrs l k]) rfl
  have q1 : At O (P [.comp 1 attrs l k] t) st.cells anywhere [(0, 0)] Sc.top (root []) xs
      (childSc O (parent [.comp 1 attrs l k]) own0 Sc.top [] [] []) [.comp 1 attrs l k] ks0 :=
    .step (i := 0) (j := 0) rfl e1
      (by simp only [resolve]; exact ite_eq_left hl) rfl rfl rfl .here
  obtain ⟨C1, own, ks, h1, c1⟩ := compAt_exists hr q1 (i := 0) rfl
  cases h1
  exact ⟨xs, st, own0, own, ks, hr, c1, fun j sattrs slets fb hj => slotAt_exists hr c1 .here hj⟩

example : (run [.comp 1 [] lets kids] slots).toOption.isSome = true := by decide +kernel
example : (run [.comp 1 [] [] snips] slots).toOption.isSome = true := by decide +kernel

/-! ## The other hypotheses -/

/-- Those of the theorems about `let:` directives. -/
example : (declared lets).Nodup ∧ ("p", pat) ∈ lets ∧ "d" ∈ pat.names ∧ present "default" kids = true ∧
    slotOf (.el "b" [.named "slot" (.text "x")] [("n", .id "q")] [] [] : Nd Val) = some "x" :=
  ⟨by decide, .head _, by decide, rfl, rfl⟩

/-- `{ k: a, j: b = a, i: c = 'C' }`: a default value reads the names before it. -/
def own : Pat Val := .obj (.cons "k" (.id "a") none (.cons "j" (.id "b") (some (name "a"))
  (.cons "i" (.id "c") (some (.ret (.s "C"))) .nil))) none

/-- `{ k: a = b, j: b }`: a default value cannot read a name after it. -/
def early : Pat Val := .obj (.cons "k" (.id "a") (some (name "b")) (.cons "j" (.id "b") none .nil)) none

/-- `[, a, ...[b, ...r]]`. -/
def holes : Pat Val := .arr (.hole (.cons (.id "a") none
  (.rest (.arr (.cons (.id "b") none (.rest (.id "r")))))))

/-- The value of each name of the pattern `p` for the value `v`, where the scope has `a` and `b`. -/
def parts (p : Pat Val) (v : Val) : Option (List (String × Val)) :=
  (valOf O [] [("a", .thunk true (.ret (.s "outer a")) []), ("b", .thunk true (.ret (.s "outer b")) [])]
    (dest O p.names [] p v)).toOption

example : (parts own (.o [("k", .s "K")])).map (·.map fun e => (e.1, O.text e.2)) =
    some [("a", "K"), ("b", "K"), ("c", "C")] := by decide +kernel
example : (parts early (.o [("j", .s "J")])).isNone = true := by decide +kernel
example : (parts early (.o [("k", .s "K")])).isSome = true := by decide +kernel
example : (parts holes (.a [.s "0", .s "1", .s "2", .s "3", .s "4"])).map
    (·.map fun e => (e.1, O.text e.2 ++ String.join ((O.list e.2).map O.text))) =
    some [("a", "1"), ("b", "2"), ("r", "34")] := by decide +kernel

/-- A pattern whose default value reads its name `a` fits too. -/
example (σ : List Val) (env : Env Val) : Fits O σ env own.names [] own (.o [("k", .s "K")]) :=
  ⟨rfl, .s "K", .none, trivial, fun a ha => by
    cases valOf_ret.1 ha
    exact ⟨.s "K", .default rfl (valOf_ret.2 rfl), trivial, fun a ha => by
      cases valOf_ret.1 ha
      exact ⟨.s "C", .default rfl (valOf_ret.2 rfl), trivial, fun _ _ => trivial⟩⟩⟩

/-- An object without the property `j` fits the pattern, whose default value then applies; so `let_destructure`
    gives a value for every name. -/
example (σ : List Val) (env : Env Val) : Fits O σ env pat.names [] pat (.o [("k", .s "K")]) :=
  ⟨rfl, .s "K", .none, trivial, fun _ _ => ⟨.s "D", .default rfl (valOf_ret.2 rfl), trivial, fun _ _ => trivial⟩⟩

/-- Those about the `children` prop: with and without directives. -/
example : Implicit ([] : List (Attr Val)) kids ∧ usesLet lets kids = true ∧
    usesLet ([] : List (Let Val)) kids = false ∧ "children" ∈ (mid slots).props ∧ "children" ∉ hides (mid slots) ∧ "$$slots" ∉ hides (mid slots) ∧
    "$$slots" ∉ (mid slots).props :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- Those about snippet blocks. -/
example : present "x" snips = false ∧ present "default" snips = false ∧
    snipFor "x" snips = some ([.id "props", .id "more"], [.expr (member "props" "n"), .expr (name "a")]) ∧
    snipFor "default" snips = some ([], [.text "S"]) ∧
    (([.id "props", .id "more"] : List (Pat Val)).flatMap Pat.names).Nodup :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- An attribute whose value is truthy in every state. -/
example (env : Env Val) : ∀ σ, ∃ w, valOf O σ env (avRd O (.expr (.ret .f))) = .ok w ∧ O.truthy w = true :=
  fun _ => ⟨.f, valOf_ret.2 rfl, rfl⟩

end SvelteRender.Pkg91AnnexBLegacy12.Examples
