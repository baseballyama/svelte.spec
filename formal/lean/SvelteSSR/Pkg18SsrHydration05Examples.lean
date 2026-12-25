/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-05: the hypotheses of the theorems of
  `Pkg18SsrHydration05Reqs.lean` can be met, and their conclusions are not empty.
-/
import SvelteSSR.Pkg18SsrHydration05Reqs

namespace SvelteSSR.Pkg18SsrHydration05

set_option autoImplicit false

mutual
theorem Split.reflN : ∀ (n : DN) {a b : List DN}, Split a b → Split (n :: a) (n :: b)
  | .text i d, a, b, h => by simpa using Split.text i d [] (.inl rfl) h
  | .el i tag st ks, _, _, h => .el i tag st (Split.refl ks) h
  | .mk m, _, _, h => .mk m h
  | .raw s, _, _, h => .raw s h
theorem Split.refl : ∀ (D : List DN), Split D D
  | [] => .nil
  | n :: D => Split.reflN n (Split.refl D)
end

/-- A target that contains only the server output, or nodes around it, holds it. -/
theorem holds_self (sdev : Bool) (it : IT) (before after : List DN) (h : findStart before = none) :
    Holds sdev it (before ++ output sdev it ++ after) := ⟨before, after, h, .refl _⟩

/-- 65536 characters of one code unit are long enough for a split. -/
theorem long_first : splitLen ≤ u16len (List.replicate 65536 'x') := by
  have : ∀ n, u16len (List.replicate n 'x') = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : List.replicate (n + 1) 'x' = ['x'] ++ List.replicate n 'x' := rfl
      rw [e, units_append, ih]
      have : u16len ['x'] = 1 := by decide
      omega
  rw [this]; exact Nat.le_refl _

/-- A split target: the text of an element in two Text nodes. The hypothesis holds for the text of
    `long_first`. -/
theorem split_two (d0 d1 : Str) (h : splitLen ≤ u16len d0) :
    Split [.el 0 "p".toList {} [.text 1 (d0 ++ d1)]] [.el 0 "p".toList {} [.text 1 d0, .text 9 d1]] :=
  .el _ _ _ (by simpa using Split.text 1 d0 [(9, d1)] (.inr h) .nil) .nil

/-- The values of the server and of the client in the examples. -/
def exS : Env := ⟨fun n => if n = "a".toList then .str "A".toList else if n = "c".toList then .bool true else .undef, fun _ => []⟩
/-- The client: other values, and the other branch. -/
def exC : Env := ⟨fun n => if n = "a".toList then .num 0 else .undef, fun _ => []⟩

/-- An input, an image, an `{@html}` tag, a nested instance with an identifier, a block. -/
def exR : Root :=
  { id := true, effs := [(false, "e".toList), (true, "m".toList)],
    body := [.el inputTag [.dyn valueKey (.var "a".toList)] [(false, "act".toList), (true, "att".toList)] [],
      .el "img".toList [.dyn "src".toList (.var "a".toList), .dyn "title".toList (.var "b".toList)] [] [],
      .text [.lit (.str "t".toList), .var "a".toList], .html (.var "a".toList),
      .comp "C".toList true [(false, "f".toList)] [.text [.uid]],
      .ifb "c".toList [.el "b".toList [] [] []] []] }

example : wfL exR.body = true := by decide

/-- The hydration of the example: it succeeds with the two warnings in development mode, and with none in
    production mode. -/
example : (hydrate exC true exR (output true (render exS [] exR {}).2) {}).map (·.s.warns) =
    some [.attributeChanged, .htmlChanged] := by decide +kernel
example : (hydrate exC false exR (output true (render exS [] exR {}).2) {}).map (·.s.warns) = some [] := by
  decide +kernel

/-- The callbacks wait for the flush; the action and the attachment get the input (node 0). -/
example : (hydrate exC true exR (output true (render exS [] exR {}).2) {}).map (fun x => (x.s.ran.length,
    (flush x).s.ran.map fun c => (c.kind, c.node))) =
    some (0, [(.action, some 0), (.attachment, some 0), (.effect, none), (.effect, none), (.onMount, none)]) := by
  decide +kernel

/-- The identifiers of the server: `s1` for the root and `s2` for the nested instance. -/
example : (hydrate exC true exR (output true (render exS [] exR {}).2) {}).map (·.s.scripts.map (·.2)) =
    some [some "s1".toList, some "s2".toList] := by decide +kernel

/-- `value` is the client's, as a property. -/
example : ((0 : Nat), Val.num 0) ∈ [((0 : Nat), Val.num 0)] ∧
    (valueKey, Val.num 0) ∈ entries true exC [.dyn valueKey (.var "a".toList)] := by decide
example : wants inputTag false valueKey (.num 0) = .value "0".toList ∧
    wants inputTag false checkedKey .undef = .checked false ∧
    wants textareaTag false valueKey .null = .value [] ∧
    wants "p".toList false classKey (.str []) = .attr none ∧ wants "p".toList false classKey (.num 0) = .attr (some "0".toList) ∧
    wants "p".toList false "title".toList .null = .attr none := by decide

/-- `entries_mem` applies to an attribute after a spread attribute with the same key, and to a key of the
    last spread object. -/
example (ρ : Env) (e : Ex) : ("id".toList, e.eval ρ) ∈ entries true ρ ([.spread "o".toList] ++ .dyn "id".toList e :: []) :=
  entries_mem true ρ _ [] _ [] [] _ _ rfl (by simp) (by simp) rfl
example (ρ : Env) (v : Val) (h : ρ.obj "o".toList = [("id".toList, v)]) :
    ("id".toList, v) ∈ entries true ρ ([.stat "id".toList "x".toList] ++ .spread "o".toList :: []) :=
  entries_mem true ρ _ [] _ [] [] _ _ h (by simp) (by simp) rfl

end SvelteSSR.Pkg18SsrHydration05
