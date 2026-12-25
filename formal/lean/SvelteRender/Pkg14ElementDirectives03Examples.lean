/-
  Annex D.6 (SvelteRender), work package 14-element-directives-03: the hypotheses of the theorems of
  `Pkg14ElementDirectives03Reqs.lean` can be satisfied, with the oracle of the subcommand
  `class-directives`; and what the theorems say for one template.
-/
import SvelteRender.Pkg14ElementDirectives03Command
import SvelteSyntax.Pkg14ElementDirectives02Examples

namespace SvelteRender.Pkg14ElementDirectives03.Examples

open SvelteCore SvelteRender.Tiny

/-- A shorthand `class:` directive, or one with a value. -/
def dir (n : String) (v : Option String) (ms : List String := []) : Directive :=
  { kind := .class_, name := n, modifiers := ms, nameSpan := ⟨0, 0⟩, span := ⟨0, 0⟩,
    value := v.map (fun t => .expression ⟨.expression, ⟨0, 0⟩, t⟩ false ⟨0, 0⟩) }

/-- `class={b}`. -/
def cls : AttrItem := .attribute
  { name := "class", nameSpan := ⟨0, 0⟩, span := ⟨0, 0⟩,
    value := .expression ⟨.expression, ⟨0, 0⟩, "b"⟩ false ⟨0, 0⟩ }

/-- `class:x={b} class={b} class:$a|m`. -/
def items : List AttrItem := [.directive (dir "x" (some "b")), cls, .directive (dir "$a" none ["m"])]

/-- `<g ...></g>` in the SVG namespace, and an element with `{...o}` and a directive. -/
def tree : List TNode :=
  [.el .svg "g" (some "h") items [],
   .dyn .html ⟨.expression, ⟨0, 0⟩, "t"⟩ none
     [.spread ⟨.expression, ⟨0, 0⟩, "o"⟩ ⟨0, 0⟩, .directive (dir "x" (some "b"))] []]

/-- Two scopes, with the store `a`. -/
def scope (b : TV) (a : TV) (cs : List (String × TV)) : Scope TV :=
  withStores [("a", a)] [("b", .val b), ("t", .val (.str "p")), ("o", .val (.obj cs))]

/-- `TagOK` holds for the start tags of the template. -/
theorem ok : ∀ p ∈ tagsL tree, TagOK p := by
  intro p hp
  rw [← tagOK_iff]
  have : (tagsL tree).all tagOK = true := by decide
  exact List.all_eq_true.mp this p hp

example : TinyIdent "$a" := by
  refine ⟨⟨'$', ['a'], by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

example : ctx.eval (scope (.str "q") (.num 1) []) ⟨.expression, ⟨0, 0⟩, "$a"⟩ = .ok (.num 1) :=
  tinyIdent _ _ _ "$a" _ ⟨⟨'$', ['a'], by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide⟩ rfl

/-- The classes after mounting and after an update, element by element, and whether there is a `class`
    attribute: the hypotheses `run ... = .ok is` and `h ∈ hostsL ts is` of the theorems. -/
def show_ (scs : List (Scope TV)) : Except String (List (List String × Bool)) :=
  match run tinyX ctx tree scs with
  | .ok is => .ok ((hostsL tree is).map (fun h => (h.classList, h.st.cls.attr.isSome)))
  | .error _ => .error "error"

/-- info: Except.ok [(["q", "h", "x", "$a"], true), (["k", "x"], true)] -/
#guard_msgs in #eval show_ [scope (.str "q") (.num 1) [("class", .str "k")]]
/-- info: Except.ok [(["h"], true), ([], false)] -/
#guard_msgs in #eval show_ [scope .null .null []]
/-- info: Except.ok [(["h", "$a"], true), ([], false)] -/
#guard_msgs in #eval show_ [scope (.str "x") .null [("class", .str "k")], scope .null (.num 1) []]

/-- The hypotheses of `class_truthy` and `class_set`: the run ends normally, and its instance has an
    element with the directive. -/
theorem runs_ : ∃ is, run tinyX ctx tree [scope (.str "q") (.num 1) []] = .ok is ∧
    ∃ h ∈ hostsL tree is, .directive (dir "$a" none ["m"]) ∈ h.items ∧ classNames h.items ≠ [] := by
  refine ⟨_, rfl, _, List.mem_cons_self, ?_, ?_⟩
  · simp [items]
  · decide

/-- `class_shorthand_store` on it: the class `$a` is there, since the value of the store is 1. -/
example : ∃ is, run tinyX ctx tree [scope (.str "q") (.num 1) []] = .ok is ∧
    ∃ h ∈ hostsL tree is, ("$" ++ "a") ∈ h.classList := by
  obtain ⟨is, h1, h, h2, h3, -⟩ := runs_
  refine ⟨is, h1, h, h2, (class_shorthand_store tinyLaws tinyIdent ok (scs := []) h1 h2 h3 rfl rfl (v := .num 1)
    rfl ⟨⟨'$', ['a'], by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩ rfl).mpr rfl⟩

section syntax_
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg14ElementDirectives02 SvelteSyntax.Pkg14ElementDirectives02.Examples

/-- `class:sm:a&amp;B ` -/
def text : Build.Ctx := { S := (stringToCps "class:sm:a&amp;B ").toArray, ts := false, refs := [], topLevel := fun _ => [] }

/-- `class_name_verbatim`: `ClassDirective` matches the text up to the white space, and the name is
    `sm:a&amp;B`. -/
example : (∃ Γ', Match grammar text.S (fun _ _ => none) (.ref NT.ClassDirective) 0 [] (some (16, Γ'))) ∧
    cpsToString (text.S.extract 6 16).toList = "sm:a&amp;B" := by
  refine ⟨⟨[], ?_⟩, by decide +kernel⟩
  have hd : Head .class_ text.S 0 16 16 [] :=
    ⟨by decide +kernel, part_of (by decide +kernel), .nil (by decide +kernel)⟩
  exact (mt_dir (Γ := []) hd (.none (w := 17) rfl (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (fun h => absurd h (by decide +kernel)))).toMatch

end syntax_

end SvelteRender.Pkg14ElementDirectives03.Examples
