/-
  Annex D.6 (SvelteRender), work package 14-element-directives-04: the hypotheses of the theorems of
  `Pkg14ElementDirectives04Reqs.lean` can be satisfied, with the oracle of the subcommand
  `style-directives`; and what the theorems say for one template.
-/
import SvelteRender.Pkg14ElementDirectives04Command
import SvelteSyntax.Pkg14ElementDirectives02Examples

namespace SvelteRender.Pkg14ElementDirectives04.Examples

open SvelteCore SvelteRender.Tiny

/-- `{text}` as the value of an attribute or a directive. -/
def ex (t : String) : AttrValue := .expression ⟨.expression, ⟨0, 0⟩, t⟩ false ⟨0, 0⟩

/-- A shorthand `style:` directive, or one with a value. -/
def dir (n : String) (v : Option AttrValue) (ms : List String := []) : Directive :=
  { kind := .style, name := n, modifiers := ms, nameSpan := ⟨0, 0⟩, span := ⟨0, 0⟩, value := v }

/-- `style={b}`. -/
def sty : AttrItem := .attribute { name := "style", nameSpan := ⟨0, 0⟩, span := ⟨0, 0⟩, value := ex "b" }

/-- `style:Color={c} style={b} style:--X|important="{c}!" style:$a`, with the text `z` for `!`. -/
def items : List AttrItem :=
  [.directive (dir "Color" (some (ex "c"))), sty,
   .directive (dir "--X" (some (.chunks .double
    [.expression ⟨.expression, ⟨0, 0⟩, "c"⟩ ⟨0, 0⟩, .text "z" "z" ⟨0, 0⟩])) ["important"]),
   .directive (dir "$a" none)]

/-- An element with these items, and a `<svelte:element>` with `{...o}` and `style:color={c}`. -/
def tree : List TNode :=
  [.el .html "p" items [],
   .dyn .html ⟨.expression, ⟨0, 0⟩, "t"⟩
     [.spread ⟨.expression, ⟨0, 0⟩, "o"⟩ ⟨0, 0⟩, .directive (dir "color" (some (ex "c")))] []]

/-- A scope, with the store `a`. -/
def scope (b c : TV) (o : List (String × TV)) : Scope TV :=
  withStores [("a", .num 1)] [("b", .val b), ("c", .val c), ("t", .val (.str "p")), ("o", .val (.obj o))]

/-- The inline styles after the steps, and whether there is a `style` attribute: the hypotheses
    `run ... = .ok is` and `h ∈ hostsL ts is` of the theorems. The order is that of the block. -/
def show_ (scs : List (Scope TV)) : Except String (List (Block × Bool)) :=
  match run tinyX ctx tree scs with
  | .ok is => .ok ((hostsL tree is).map (fun h => (h.st.sty.attr.getD [], h.st.sty.attr.isSome)))
  | .error _ => .error "error"

/--
info: Except.ok [([("top", "1px", false), ("color", "red", false), ("--X", "redz", true)], true),
 ([("color", "red", false)], true)]
-/
#guard_msgs in #eval show_ [scope (.str "COLOR: blue !important; top: 1px") (.str "red") [("style", .str "color: blue")]]
/-- info: Except.ok [([("--X", "z", true)], true), ([], false)] -/
#guard_msgs in #eval show_ [scope (.str "color: blue") .null [("style", .str "color: blue")]]
/-- info: Except.ok [([("--X", "z", true)], true), ([("top", "0px", false)], true)] -/
#guard_msgs in #eval show_ [scope .null (.str "red") [], scope .null .null [("style", .str "top: 0px")]]
/-- info: Except.error "error" -/
#guard_msgs in #eval show_ [scope .null (.num 0) []] -- `color: 0` is not valid: outside the theorems


/-- `<p style:--x={c}></p>`: an empty Array is not absent, although its String is empty (style.absent),
    so it sets the custom property to the empty value; the empty String does not. -/
def emptied (c : TV) : Except String (List Block) :=
  match run tinyX ctx [.el .html "p" [.directive (dir "--x" (some (ex "c")))] []]
      [scope .null (.num 1) [], scope .null c []] with
  | .ok is => .ok ((hostsL [.el .html "p" [.directive (dir "--x" (some (ex "c")))] []] is).map (fun h => h.st.sty.attr.getD []))
  | .error _ => .error "error"
/-- info: Except.ok [[("--x", "", false)]] -/
#guard_msgs in #eval emptied (.arr [])
/-- info: Except.ok [[]] -/
#guard_msgs in #eval emptied (.str "")

/-- The CSS names of the directives of every start tag of the template are different. -/
theorem ok : ∀ p ∈ tagsL tree, (cssNames p).Nodup := by
  have h : ("Color" : String).toLower = "color" := by decide +kernel
  have hw : ∀ s ∈ ["Color", "color", "--X", "$a"], NoWs s.toList := by unfold NoWs; decide +kernel
  have h1 : cssName "Color" = "color" := by
    rw [cssName_eq (hw _ (by simp)), String.startsWith_string_eq_false_iff.mpr (by decide +kernel)]; exact h
  have h2 : cssName "--X" = "--X" :=
    cssName_custom (hw _ (by simp)) (String.startsWith_string_iff.mpr (by decide +kernel))
  have h3 : cssName "$a" = "$a" := by
    rw [cssName_eq (hw _ (by simp)), String.startsWith_string_eq_false_iff.mpr (by decide +kernel)]; decide +kernel
  intro p hp
  have : p = items ∨ p = [.spread ⟨.expression, ⟨0, 0⟩, "o"⟩ ⟨0, 0⟩, .directive (dir "color" (some (ex "c")))] := by
    simpa [tree, tagsL, tagsN] using hp
  rcases this with rfl | rfl
  · show [cssName "Color", cssName "--X", cssName "$a"].Nodup
    rw [h1, h2, h3]; decide
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

example : TinyIdent "$a" := by
  refine ⟨⟨'$', ['a'], by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- `CaseOnly` for a function that changes a name: `Color` to `color`. -/
example : CaseOnly (fun d => if d.name = "Color" then "color" else d.name) := by
  intro d
  dsimp only
  split
  · rename_i h
    rw [h]
    exact .inr ⟨by decide +kernel, String.startsWith_string_eq_false_iff.mpr (by decide +kernel),
      String.startsWith_string_eq_false_iff.mpr (by decide +kernel), by unfold NoWs; decide +kernel,
      by unfold NoWs; decide +kernel⟩
  · exact .inl rfl

/-- A `<svelte:element>` alone, whose base is null: a run that the kernel computes, with an element
    whose directive has a value. `known` and `fits` hold for the names and values it uses. -/
def small : List TNode := [.dyn .html ⟨.expression, ⟨0, 0⟩, "t"⟩ [.directive (dir "--y" (some (ex "c")))] []]

/-- The oracle with a CSS that accepts every declaration. -/
def allX : SX TV := { tinyX with css := { tinyCss with known := fun _ => true, fits := fun _ _ => true } }

/-- `ctx` with conversions of Strings that the kernel computes. -/
def ctxT : RCtx TV :=
  { ctx with
    text := fun v => match v with | .str s => .ok s | v => ctx.text v
    string? := fun v => match v with | .str s => some s | v => ctx.string? v }

theorem ctxT_eq : ctxT = ctx := by
  have : (fun v : TV => match v with | .str s => .ok s | v => ctx.text v) = ctx.text := by
    funext v
    split
    · exact (tinyString.text _).symm
    · rfl
  have h2 : (fun v : TV => match v with | .str s => some s | v => ctx.string? v) = ctx.string? := by
    funext v
    split
    · exact (tiny_string _).symm
    · rfl
  unfold ctxT
  rw [this, h2]

/-- The hypotheses of `style_set`, `style_absent`, `style_important` and `style_svelte_element`: the run
    ends normally, and its instance has an element with the directive. -/
theorem runs_ : ∃ is, run allX ctx small [scope .null (.str "q") [], scope .null (.str "r") []] = .ok is ∧
    ∃ h ∈ hostsL small is, .directive (dir "--y" (some (ex "c"))) ∈ h.items ∧ styleDirs h.items ≠ [] := by
  rw [← ctxT_eq]
  have h : (match run allX ctxT small ([scope .null (.str "q") []] ++ [scope .null (.str "r") []]) with
      | .ok is => (hostsL small is).length
      | .error _ => 0) = 1 := by decide +kernel
  split at h
  · rename_i is hr
    match hl : hostsL small is, h with
    | [y], _ =>
      have hy : y ∈ hostsL small is := by rw [hl]; exact List.mem_cons_self
      have : y.items = [.directive (dir "--y" (some (ex "c")))] := by
        simpa [small, tagsL, tagsN] using host_tag hy hr
      refine ⟨is, hr, y, hl ▸ List.mem_cons_self, ?_, ?_⟩
      · rw [this]; exact List.mem_cons_self
      · rw [this]; decide
  · cases h

theorem small_ok : ∀ p ∈ tagsL small, (cssNames p).Nodup := by
  intro p hp
  have : p = [.directive (dir "--y" (some (ex "c")))] := by simpa [small, tagsL, tagsN] using hp
  subst this
  exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

/-- `style_set` on it: the property has the value of the second scope. -/
example : ∃ is, run allX ctx small [scope .null (.str "q") [], scope .null (.str "r") []] = .ok is ∧
    ∃ h ∈ hostsL small is, h.get (cssName "--y") = some ("r", false) := by
  obtain ⟨is, h1, h, h2, h3, -⟩ := runs_
  refine ⟨is, h1, h, h2, ?_⟩
  obtain ⟨s, h4, h5⟩ := style_set (X := allX) ⟨rfl⟩ small_ok (scs := [scope .null (.str "q") []]) h1 h2 h3 rfl rfl
    (v := .str "r") rfl (by unfold absent; rw [show ctx.string? (.str "r") = some "r" from tiny_string "r"]; decide)
  rw [show ctx.text (.str "r") = .ok "r" from tinyString.text "r"] at h4
  cases h4
  exact h5

/-- The hypotheses of `style_order` about the start tags: `style:Color={c} style={b}` and
    `style={b} style:Color={c}`. -/
example : ([.directive (dir "Color" none)] ++ [] : List AttrItem) = [] ++ [.directive (dir "Color" none)] ∧
    styleAttribute [.directive (dir "Color" none)] = none ∧
    ([.directive (dir "Color" none)] : List AttrItem).any isSpread = false := ⟨rfl, rfl, rfl⟩

/-- The hypothesis of `style_render` about the values: a directive with a String that is not empty. -/
example : dirValue ctx (scope .null (.str "r") []) (valueOf (dir "--y" (some (ex "c")))) ≠ .ok (some "") := by
  rw [← ctxT_eq]
  have h : (match dirValue ctxT (scope .null (.str "r") []) (valueOf (dir "--y" (some (ex "c")))) with
    | .ok (some s) => s == ""
    | _ => false) = false := by decide +kernel
  intro h0
  rw [h0] at h
  cases h

/-- The hypothesis of `style_render` about the base: it is null, or a String that the CSS tokenizer
    reads as `parseDecls` does. -/
example (s : String) : ¬ IsBase tinyX ctx false [] [.directive (dir "--y" (some (ex "c")))] (some s) := by
  intro h; cases h
#guard Link.readBase tinyX.css.tok "COLOR: blue; top: 1px" == parseDecls "COLOR: blue; top: 1px"

section syntax_
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Pkg14ElementDirectives02 SvelteSyntax.Pkg14ElementDirectives02.Examples

/-- `style:--Ab ` -/
def text : Build.Ctx := { S := (stringToCps "style:--Ab ").toArray, ts := false, refs := [], topLevel := fun _ => [] }

/-- `name_noWs`: `StyleDirective` matches the text up to the white space, and the name is `--Ab`. -/
example : (∃ Γ', Match grammar text.S (fun _ _ => none) (.ref NT.StyleDirective) 0 [] (some (10, Γ'))) ∧
    cpsToString (text.S.extract 6 10).toList = "--Ab" := by
  refine ⟨⟨[], ?_⟩, by decide +kernel⟩
  have hd : Head .style text.S 0 10 10 [] :=
    ⟨by decide +kernel, part_of (by decide +kernel), .nil (by decide +kernel)⟩
  exact (mt_dir (Γ := []) hd (.none (w := 11) rfl (ws_of (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (fun h => absurd h (by decide +kernel)))).toMatch

end syntax_

end SvelteRender.Pkg14ElementDirectives04.Examples
