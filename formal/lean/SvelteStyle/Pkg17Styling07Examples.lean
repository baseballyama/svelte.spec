/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: examples (sec-annex-d-lean-checking). The nontrivial
  hypotheses of the theorems are satisfied by examples, computed by the kernel or the interpreter, and hypotheses
  that look redundant are shown to be needed.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Command
import SvelteStyle.Pkg17Styling07Rules

namespace SvelteStyle.Pkg17Styling07.Examples

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05

instance (P : AParams) (env : Env) (rc : RCtx) (l : List Rel) (e : TRef) (dir : Dir) : Decidable (Applies P env rc l e dir) :=
  inferInstanceAs (Decidable (_ = true))
instance (env : Env) (rc : RCtx) (r : Rel) : Decidable (Glob env rc r) := inferInstanceAs (Decidable (_ = true))
instance (P : AParams) (env : Env) (rc : RCtx) (r : Rel) (e : TRef) (dir : Dir) : Decidable (Might P env rc r e dir) :=
  inferInstanceAs (Decidable (_ = true))

/-- The analysis that the executable runs. -/
def P : AParams := AParams.fixZWith []
/-- A type selector. -/
def ty (n : String) : Simple := .type n none
/-- A complex selector with one relative selector. -/
def one (i : Nat) (ss : List Simple) : Cx := ⟨i, [⟨i + 1, none, ss⟩]⟩
/-- `:global(x)` for a compound selector `x`. -/
def gl (i : Nat) (ss : List Simple) : Simple := .pc "global" (some [one i ss])
/-- `<div><p><b></b></p></div>`. -/
def t : List Node := [.el 0 "div" [] [.el 1 "p" [] [.el 2 "b" [] []]]]
/-- The text of the effective selectors, with the scope class `S`. -/
def text (Q : Option (List Cx)) (sc : List Nat) (c : Cx) : List String := (effSel Q [] sc false c).map (Cx.text "S")
/-- An element with the given name in elements with the given names (the outermost first), each with whether it bears the
    scope. -/
def at_ (up : List (String × Bool)) (n : String × Bool) : Pos Nat :=
  ⟨.mk { tag := n.1, attrs := [], bears := n.2 } [], up.reverse.map fun u => ⟨{ tag := u.1, attrs := [], bears := u.2 }, [], []⟩⟩

/-! ## css.scope.descendant -/

/-- `div p`. -/
def divP : Cx := ⟨1, [⟨2, none, [ty "div"]⟩, ⟨3, some .desc, [ty "p"]⟩]⟩
#guard text none [2, 3] divP == ["div.S p:where(.S)"]
-- the hypotheses of `scope_descendant` hold for `div` and for `p`
example : receives [2, 3] ⟨2, none, [ty "div"]⟩ = true ∧ receives [2, 3] ⟨3, some .desc, [ty "p"]⟩ = true ∧
    [ty "div"].all single = true := by decide +kernel
-- a `p` that bears the scope is not matched if only an element without the scope is a `div` around it
#guard !elems Opq.none none [] [2, 3] divP (at_ [("html", false), ("div", false)] ("p", true)) &&
  elems Opq.none none [] [2, 3] divP (at_ [("html", false), ("div", true), ("div", false)] ("p", true)) &&
  !elems Opq.none none [] [2, 3] divP (at_ [("html", false), ("div", true)] ("p", false))

/-! ## `:global(...)` -/

-- `div :global(b)`, `p:global(.x)`, `:global(.x).y`, `:global(.x):hover`
#guard text none [2, 3] ⟨1, [⟨2, none, [ty "div"]⟩, ⟨3, some .desc, [gl 4 [ty "b"]]⟩]⟩ == ["div.S b"]
#guard text none [2] (one 1 [ty "p", gl 4 [.cls "x"]]) == ["p.S.x"]
#guard text none [2] (one 1 [gl 4 [.cls "x"], .cls "y"]) == [".x.y.S"]
#guard text none [2] (one 1 [gl 4 [.cls "x"], .pc "hover" none]) == [".x:hover"]
/-- `.a .b` and `.c`, the arguments of the next selectors. -/
def ab : Cx := ⟨10, [⟨11, none, [.cls "a"]⟩, ⟨12, some .desc, [.cls "b"]⟩]⟩
def listArgs : Simple := .pc "global" (some [ab, one 20 [.cls "c"]])
-- `:global(.a .b, .c)`, also in a nested rule, after a combinator and in `:has(...)`; `p:global(.a .b)`
#guard text none [2] (one 1 [listArgs]) == [".a .b", ".c"]
#guard text (some [one 30 [ty "div"]]) [2] ⟨1, [⟨2, some .child, [listArgs]⟩]⟩ == [":is(div) > .a .b", ":is(div) > .c"]
#guard text none [2] (one 1 [ty "p", .pc "has" (some [one 5 [listArgs]])]) == ["p.S:has(.a .b, .c)"]
#guard text none [2] (one 1 [ty "p", .pc "global" (some [ab])]) == ["p.S.a .b"]
-- the hypotheses of `global_fn` hold for `:global(.x):not(.y)`, whose argument is one of `silentS`
example : Rel.isGlobal ⟨2, none, [gl 4 [.cls "x"], .pc "not" (some [one 6 [.cls "y"]])]⟩ = true ∧
    bareSs [gl 4 [.cls "x"], .pc "not" (some [one 6 [.cls "y"]])] = false ∧
    silentSs [gl 4 [.cls "x"], .pc "not" (some [one 6 [.cls "y"]])] = [7] ∧
    [Simple.pc "not" (some [one 6 [.cls "y"]])].all single = true := by decide +kernel
-- the hypotheses of `global_fn_compound` hold for `p:global(.x)`
example : receives [2] ⟨2, none, [ty "p", gl 4 [.cls "x"]]⟩ = true ∧ [ty "p"].all single = true := by decide +kernel
-- `:global(.x):has(b)`: the analysis marks `b` and not the compound selector, which is therefore not scoped, although it does not
-- satisfy IsGlobalRelativeSelector (reported by the package)
def globalHas : List Item := [.rule [one 1 [gl 4 [.cls "x"], .pc "has" (some [one 6 [ty "b"]])]] []]
#guard Rel.isGlobal ⟨2, none, [gl 4 [.cls "x"], .pc "has" (some [one 6 [ty "b"]])]⟩ == false
#guard decide (Unique globalHas) && (effectiveG globalHas (pruneU P globalHas t)).map (·.sel.map (Cx.text "S")) == [[".x:has(b.S)"]]

/-! ## Bare `:global` -/

/-- `p :global.x b, div :global { }`, then `p { :global.x b { } :global { i { } } }`. -/
def inline : Cx := ⟨1, [⟨2, none, [ty "p"]⟩, ⟨3, some .desc, [.pc "global" none, .cls "x"]⟩, ⟨4, some .desc, [ty "b"]⟩]⟩
def nested : Cx := ⟨31, [⟨32, none, [.pc "global" none, .cls "x"]⟩, ⟨33, some .desc, [ty "b"]⟩]⟩
def prefixed : Cx := ⟨5, [⟨6, none, [ty "div"]⟩, ⟨7, some .desc, [.pc "global" none]⟩]⟩
def lone : Cx := ⟨41, [⟨42, none, [.pc "global" none]⟩]⟩
def loneBlock : List Item := [.rule [one 50 [ty "i"]] [.decl "a" "b"]]
def sheet : List Item := [.rule [inline] [], .rule [prefixed] loneBlock,
  .rule [one 21 [ty "p"]] [.rule [nested] [], .rule [lone] [.rule [one 60 [ty "i"]] []]], .rule [⟨70, [⟨71, none, [.pc "global" none]⟩]⟩] [.rule [one 80 [ty "i"]] []]]
/-- The effective selectors of `sheet`. -/
def effective : List (List String) := (effectiveG sheet (pruneU P sheet t)).map (·.sel.map (Cx.text "S"))
#guard effective == [["p.S.x b"], ["div.S"], [":is(div.S) i"], ["p.S"], [":is(p.S).x b"], [":is(p.S) i"], ["i"]]
#guard decide (Unique sheet) && decide (Distinct sheet)
-- a lone global block in a global block, at the top level and in a rule, counts as its contents
#guard (effectiveG [.rule [⟨70, [⟨71, none, [.pc "global" none]⟩]⟩] [.rule [lone] [.rule [one 80 [ty "html"]] []],
    .rule [one 90 [ty "p"]] [.rule [⟨100, [⟨101, none, [.pc "global" none]⟩]⟩] [.rule [one 110 [ty "i"]] []]]]] ⟨[], [], [70]⟩).map
  (·.sel.map (Cx.text "S")) == [["html"], ["p"], [":is(p) i"]]
example : RuleAt [] sheet [] [inline] [] := .here (by rw [sheet, rulesIn]; exact List.mem_cons_self)
example : inline.rels = (⟨2, none, [ty "p"]⟩ :: []) ++ ⟨3, some .desc, .pc "global" none :: [.cls "x"]⟩ :: [⟨4, some .desc, [ty "b"]⟩] := rfl
example : RuleAt [] sheet [[one 21 [ty "p"]]] [nested] [] :=
  .nested (sel := [one 21 [ty "p"]]) (block := [.rule [nested] [], .rule [lone] [.rule [one 60 [ty "i"]] []]])
    (by rw [sheet, rulesIn, rulesIn, rulesIn]; simp) (by decide) (.here (by rw [rulesIn]; exact List.mem_cons_self))
#guard isLoneGlobal [lone] && !isLoneGlobal [prefixed] && isGlobalBlockRule [prefixed] && !globI loneBlock && !scopedI loneBlock
-- the marks: `p`, `div` and `p`; nothing after `:global` is marked, although the component has a `b` in a `p`
#guard ((pruneU P sheet t).rels.eraseDups.filter fun i => i ∈ [2, 3, 4, 6, 7, 22, 32, 33, 42]) == [2, 6, 22]
-- `Unique` is needed: if the argument of `p:not(b)` has the number of another `b`, it is marked with that
#guard (pruneU P [.rule [one 1 [ty "p", .pc "not" (some [⟨3, [⟨4, none, [ty "b"]⟩]⟩])]] [], .rule [⟨90, [⟨4, none, [ty "b"]⟩]⟩] []] t).rels.contains 4
-- the hypotheses of `might_scoped` and `applies_marked` hold for `p` in `p :global.x b`
#guard combsOk inline.rels && (elements t).any (fun e => decide (Applies P (envOf sheet false) [[inline]]
  (matchingSelectors (envOf sheet false) [[inline]] inline) e .bwd)) && !(envOf sheet false).globalLike ⟨2, none, [ty "p"]⟩

/-! ## css.global.root -/

/-- `:root p, :root:has(b)`. -/
def rootHas_ : Rel := ⟨94, none, [.pc "root" none, .pc "has" (some [one 95 [ty "b"]])]⟩
def rootSheet : List Item := [.rule [⟨90, [⟨91, none, [.pc "root" none]⟩, ⟨92, some .desc, [ty "p"]⟩]⟩, ⟨93, [rootHas_]⟩] []]
#guard (effectiveG rootSheet (pruneU P rootSheet t)).map (·.sel.map (Cx.text "S")) == [[":root p.S", ":root:has(b:where(.S))"]]
-- the hypotheses of `root_marked` and `root_specificity` hold for `:root:has(b)`
#guard keeps (envOf rootSheet false) rootHas_ && rootHas_.getsScope (pruneU P rootSheet t).rels && noScope rootHas_.sels &&
  (loneArgs [rootHas_]).isNone && (effSel none [] (pruneU P rootSheet t).rels false ⟨93, [rootHas_]⟩).map effSpc == [⟨0, 1, 1⟩]
-- the hypotheses of `root_has_scoped` hold for the `b` in it: the analysis reaches it below `p` (`hasArg_iff`)
#guard (elements t).any (fun e => decide (Might P (envOf rootSheet false) [[⟨93, [rootHas_]⟩]] (rootHas (envOf rootSheet false) rootHas_) e .bwd) &&
  (hasArg P (envOf rootSheet false) 1000 [[⟨93, [rootHas_]⟩]] e (one 95 [ty "b"])).1) && !(envOf rootSheet false).globalLike ⟨96, none, [ty "b"]⟩ &&
  receives (pruneU P rootSheet t).rels ⟨96, none, [ty "b"]⟩
-- the hypotheses of `root_has_anywhere` hold for `:root:has(b) p`, and `b` is scoped
def rootHasP : Cx := ⟨93, [rootHas_, ⟨97, some .desc, [ty "p"]⟩]⟩
def rootSheet2 : List Item := [.rule [rootHasP] []]
#guard combsOk rootHasP.rels && (elements t).any (fun e => decide (Applies P (envOf rootSheet2 false) [[rootHasP]]
    (matchingSelectors (envOf rootSheet2 false) [[rootHasP]] rootHasP) e .bwd)) && keeps (envOf rootSheet2 false) rootHas_ &&
  (effectiveG rootSheet2 (pruneU P rootSheet2 t)).map (·.sel.map (Cx.text "S")) == [[":root:has(b:where(.S)) p:where(.S)"]]
-- `:host` and the view-transition pseudo-elements receive nothing, even if marked; a type selector with one does
#guard text none [2] ⟨1, [⟨2, none, [ty "b", .pe "view-transition-old" (some [one 3 [ty "root"]])]⟩]⟩ == ["b.S::view-transition-old(root)"]
#guard text none [2] (one 1 [.pc "host" none]) == [":host"] && text none [2] (one 1 [.pe "view-transition" none]) == ["::view-transition"]

/-! ## `:global(...)` in arguments, and nested rules -/

-- the hypotheses of `global_fn_args` hold for `:global(.a)` in `p:is(:global(.a) b)`
def isRel : Rel := ⟨122, none, [ty "p", .pc "is" (some [⟨123, [⟨124, none, [gl 126 [.cls "a"]]⟩, ⟨125, some .desc, [ty "b"]⟩]⟩])]⟩
example : InArgs ⟨123, [⟨124, none, [gl 126 [.cls "a"]]⟩, ⟨125, some .desc, [ty "b"]⟩]⟩ [isRel] :=
  .here (r := isRel) (n := "is") List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
-- the hypotheses of `nested_applies` hold for the rules `p { :global.x b { } }` of `sheet`, and those of `lone_applies` for `p { :global { ... } }`
#guard !(usedOf (pruneU P sheet t).used [one 21 [ty "p"]]).isEmpty && !(usedOf (pruneU P sheet t).used [nested]).isEmpty &&
  !isGlobalBlockRule [one 21 [ty "p"]] && isLoneGlobal [lone]
example (used : List Nat) : KeptAt used [] sheet [] [one 21 [ty "p"]] [.rule [nested] [], .rule [lone] [.rule [one 60 [ty "i"]] []]] :=
  .here (by rw [sheet, rulesIn, rulesIn, rulesIn]; simp)

/-! ## Nesting -/

-- `&:hover`, `& b`, `b` and `> b` in `p { }`, with `b` marked
def parent : List Cx := [⟨1, [⟨2, none, [ty "p", .scope]⟩]⟩]
#guard text (some parent) [2] (one 1 [.nest, .pc "hover" none]) == [":is(p.S):hover"]
#guard text (some parent) [2] (one 1 [ty "b"]) == [":is(p.S) b.S"] && text (some parent) [2] ⟨1, [⟨2, some .child, [ty "b"]⟩]⟩ == [":is(p.S) > b.S"]
-- the hypotheses of `nesting_implicit` hold for `b`, those of `nesting_scope` for `&:hover`
example : nestR [] true [⟨2, none, [ty "b"]⟩] = false ∧ loneArgs [⟨2, none, [ty "b"]⟩] = none ∧ Rel.startsBlock ⟨2, none, [ty "b"]⟩ = false :=
  ⟨by simp [nestR, nestSs, nestS, ty, Rel.startsBlock, Simple.isBareGlobal, Simple.hasNest], rfl, rfl⟩
example : Simple.nest ∈ [.nest, .pc "hover" none] := List.mem_cons_self
-- a `&` that is only in an unused argument is removed with it, and the selector is then a descendant of the parent rule
#guard nestR [9] true [⟨2, none, [ty "b", .pc "is" (some [⟨9, [⟨10, none, [.nest]⟩]⟩, one 12 [ty "b"]])]⟩] == false

end SvelteStyle.Pkg17Styling07.Examples
