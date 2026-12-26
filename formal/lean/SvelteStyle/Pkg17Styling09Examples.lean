/-
  Annex D.8 (SvelteStyle), work package 17-styling-09: examples. They show that the hypotheses of the theorems are satisfiable by
  one style sheet (with marks computed by the analysis), and what the definitions give on it.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling09Command

namespace SvelteStyle.Pkg17Styling09.Examples

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07

/-- A complex selector of one compound selector. -/
def one (i : Nat) (s : List Simple) : Cx := ⟨i, [⟨i + 1, none, s⟩]⟩
/-- A type selector. -/
def ty (n : String) : Simple := .type n none

/-- The style sheet
    ```
    @layer a, b;
    .u, p, p:is(.u, p) { @apply --x; animation: 1s /* c */ k!important, g; @media all { b { top: 1px } } }
    @media all { .u { left: 0 } p { top: 2px } }
    @-WebKit-Keyframes k { from { top: 0 } }
    :global { @keyframes g { to { top: 0 } } b { animation-name: g } }
    .u { @keyframes j { to { top: 0 } } }
    ``` -/
def sheet : List Item := [
  .at "layer" "a, b" none,
  .rule [one 10 [.cls "u"], one 20 [ty "p"], one 30 [ty "p", .pc "is" (some [one 40 [.cls "u"], one 50 [ty "p"]])]]
    [.at "apply" "--x" none, .decl "animation" "1s /* c */ k!important, g", .at "media" "all" (some [.rule [one 60 [ty "b"]] [.decl "top" "1px"]])],
  .at "media" "all" (some [.rule [one 70 [.cls "u"]] [.decl "left" "0"], .rule [one 80 [ty "p"]] [.decl "top" "2px"]]),
  .at "-WebKit-Keyframes" "k" (some [.rule [one 90 [ty "from"]] [.decl "top" "0"]]),
  .rule [one 100 [.pc "global" none]]
    [.at "keyframes" "g" (some [.rule [one 110 [ty "to"]] [.decl "top" "0"]]), .rule [one 120 [ty "b"]] [.decl "animation-name" "g"]],
  .rule [one 130 [.cls "u"]] [.at "keyframes" "j" (some [.rule [one 140 [ty "to"]] [.decl "top" "0"]])]]

/-- The template `<p><b></b></p>`. -/
def t : List Node := [.el 0 "p" [] [.el 1 "b" [] []]]

/-- The parameters of the analysis that the command uses. -/
def P : AParams := .fixZWith []
/-- The marks of the analysis. -/
def m : Marks := pruneU P sheet t
/-- The effective style sheet. -/
def eff : List Item := effSheet (kfScopedName "h") sheet m

/-- A readable form: rules with the text of their selectors, at-rules and declarations. -/
def show' : List Item → String
  | [] => ""
  | .rule sel b :: is => listText "S" sel ++ "{" ++ show' b ++ "}" ++ show' is
  | .at n p none :: is => "@" ++ n ++ " " ++ p ++ ";" ++ show' is
  | .at n p (some b) :: is => "@" ++ n ++ " " ++ p ++ "{" ++ show' b ++ "}" ++ show' is
  | .decl p v :: is => p ++ ":" ++ v ++ ";" ++ show' is

-- the hypotheses of `removal`, `unused_gone`, `kf_exempt` and `css_effSheet`
#guard decide (Numbered sheet) && noEmpty sheet && clean sheet

-- the selectors of keyframes are not reported (`kf_exempt`), the others are; one in a removed rule is not looked at
#guard kfIds sheet == [90, 110, 140] && warnings P sheet t == [10, 40, 70, 130]

-- the whole effective style sheet (`rest_kept`, `removal`, `kfs_eff`, `anim_eff`)
#guard show' eff ==
  "@layer a, b;p.S, p.S:is(p:where(.S)){@apply --x;animation:1s /* c */ svelte-h-k!important, g;@media all{b:where(.S){top:1px;}}}" ++
  "@media all{p.S{top:2px;}}@-WebKit-Keyframes svelte-h-k{from{top:0;}}@keyframes g{to{top:0;}}b{animation-name:g;}"

-- `removal`: the same with every selector used, and what is cut out of it
#guard unusedIds m.used sheet == [10, 40, 70, 130]
#guard show' (effSheet (kfScopedName "h") sheet (allUsed sheet m)) ==
  "@layer a, b;.u, p.S, p.S:is(.u, p:where(.S)){@apply --x;animation:1s /* c */ svelte-h-k!important, g;@media all{b:where(.S){top:1px;}}}" ++
  "@media all{.u{left:0;}p.S{top:2px;}}@-WebKit-Keyframes svelte-h-k{from{top:0;}}@keyframes g{to{top:0;}}b{animation-name:g;}" ++
  ".u{@keyframes svelte-h-j{to{top:0;}}}"

-- `at_as_top`: the rules taken out of the at-rules
#guard show' (effSheet (kfScopedName "h") (splice sheet) (pruneU P (splice sheet) t)) ==
  "@layer a, b;p.S, p.S:is(p:where(.S)){@apply --x;animation:1s /* c */ svelte-h-k!important, g;b:where(.S){top:1px;}}" ++
  "p.S{top:2px;}@-WebKit-Keyframes svelte-h-k{from{top:0;}}@keyframes g{to{top:0;}}b{animation-name:g;}"

-- the hypotheses of `kf_reference`, `kf_vendor` (an at-rule outside global blocks and a reference to it), of `kf_global_block` (one in a
-- global block, whose name is not local) and of `kf_unknown`; `j` is a local name although its at-rule is in a removed rule
#guard localKeyframes sheet == ["k", "j"]
#guard (atsKept m.used false sheet).map (fun (g, n, p, _) => (g, n, p)) ==
  [(false, "layer", "a, b"), (false, "apply", "--x"), (false, "media", "all"), (false, "media", "all"), (false, "-WebKit-Keyframes", "k"),
    (true, "keyframes", "g")]
#guard kfNames.contains (lower "-WebKit-Keyframes") && !startsWith' "-global-" (kfName "k")
#guard (animValues (keptI m.used false sheet)) == ["1s /* c */ k!important, g", "g"]
#guard (kfTokens "1s /* c */ k!important, g").filter (·.2 != "") == [(true, "1s"), (true, "k"), (true, "important"), (true, "g")]
#guard (kfTokens "\"a k b\", k").filter (·.2 != "") == [(false, "\"a k b\""), (true, "k")]
#guard "h9z-A_".toList.all kfClean

-- `Readable` holds for the names of the reference and for other prefixes, and fails for names with a delimiter
example : Readable (kfScopedName "h9z") (localKeyframes sheet) := readable_reference "h9z" (by decide) _
example : Readable ("my_scope-" ++ ·) (localKeyframes sheet) := readable_prefix "my_scope-" (by decide) _
example : ¬ Readable (fun k => k ++ " x") ["k"] := fun h => absurd (h "k").2 (by decide)

-- `outer_kept`, `kf_exempt`: the at-rules outside of rules
#guard ((outer isLoneGlobal [] sheet).map fun (A, n, p, b) => (A, n, p, b.isSome)) ==
  [([], "layer", "a, b", false), ([], "media", "all", false), ([], "-WebKit-Keyframes", "", true), ([], "keyframes", "", true)]

-- `applies_used`: the declarations with the at-rules around them and their rules
#guard ((readCss [] none eff).map fun d => (d.around, d.prop, d.value)) ==
  ((owned (envOf sheet) m [] none false false (kfSheet (kfScopedName "h") sheet)).map fun (A, _, p, v) => (A, p, v))
#guard ((readCss [] none eff).map fun d => (d.around, d.sel.map (listText "S"), d.prop)) ==
  [([], some "p.S, p.S:is(p:where(.S))", "animation"), ([("media", "all")], some ":is(p.S, p.S:is(p:where(.S))) b:where(.S)", "top"),
    ([("media", "all")], some "p.S", "top"), ([], some "b", "animation-name")]

-- `isKeyframes_iff`, `isAnimationProp_iff`
#guard isKeyframes "KEYFRAMES" && isKeyframes "-MS-keyframes" && !isKeyframes "-khtml-keyframes" && !isKeyframes "keyframe"
-- the hypothesis of `conditional_not_kf`
#guard lower "MeDia" == "media" && !isKeyframes "MeDia"
#guard isAnimationProp "-O-Animation-Name" && isAnimationProp "ANIMATION" && !isAnimationProp "animation-duration"

end SvelteStyle.Pkg17Styling09.Examples
