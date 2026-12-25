/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03 (sec-svelte-transition): what the clause
  says, apart from the source of the reference: the defaults, the declaration lists of `fade`,
  `blur`, `fly` and `scale`, and when a text is a CSS text of a declaration list
  (sec-stdlib-motion-conventions, "CSS text").
-/
import SvelteRender.Pkg21StdlibMotion03

namespace SvelteRender
namespace Pkg21StdlibMotion03

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)

/-! ### CSS text -/

/-- White space of CSS: space, tab, line feed, carriage return, form feed.
    (sec-stdlib-motion-conventions) -/
def cssWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

/-- A text of white space only, or the empty text. (sec-stdlib-motion-conventions) -/
def Blank (s : String) : Prop := ∀ c ∈ s.toList, cssWs c = true

/-- A piece of a value (sec-stdlib-motion-conventions): a text, a number, a comma after which white
    space is insignificant, or the base of `base fn(...)`, which a space separates from `fn(...)`. -/
inductive Tok where
  | text (s : String)
  | num (d : Dbl)
  | comma
  | base (s : String)
deriving DecidableEq, Repr

/-- A declaration: the property and the pieces of its value. (sec-stdlib-motion-conventions) -/
abbrev Decl := String × List Tok

/-- The texts of a piece: a number is formatted with Number::toString; an empty base leaves at most
    white space. (sec-stdlib-motion-conventions) -/
def Tok.Spells (J : Js) : Tok → String → Prop
  | .text s, x => x = s
  | .num d, x => x = J.toStr d
  | .comma, x => ∃ w, Blank w ∧ x = "," ++ w
  | .base b, x => ∃ w, Blank w ∧ (b ≠ "" → w ≠ "") ∧ x = b ++ w

/-- The texts of a value. (sec-stdlib-motion-conventions) -/
def ValueSpells (J : Js) : List Tok → String → Prop
  | [], x => x = ""
  | t :: r, x => ∃ a b, t.Spells J a ∧ ValueSpells J r b ∧ x = a ++ b

/-- The texts of a declaration, with white space around it and around the colon.
    (sec-stdlib-motion-conventions) -/
def DeclSpells (J : Js) (d : Decl) (x : String) : Prop :=
  ∃ w1 w2 w3 v w4, Blank w1 ∧ Blank w2 ∧ Blank w3 ∧ ValueSpells J d.2 v ∧ Blank w4 ∧
    x = w1 ++ d.1 ++ w2 ++ ":" ++ w3 ++ v ++ w4

/-- The CSS texts of a declaration list: its declarations in order, separated by `;`; a `;` after
    the last one is optional. (sec-stdlib-motion-conventions) -/
def Spells (J : Js) : List Decl → String → Prop
  | [], x => Blank x
  | d :: r, x => ∃ a b, DeclSpells J d a ∧ x = a ++ b ∧ ((r = [] ∧ b = "") ∨ ∃ b', b = ";" ++ b' ∧ Spells J r b')

/-- One text of a piece. (sec-stdlib-motion-conventions) -/
def Tok.canon (J : Js) : Tok → String
  | .text s => s
  | .num d => J.toStr d
  | .comma => ", "
  | .base b => if b = "" then "" else b ++ " "

/-- One text of a value. (sec-stdlib-motion-conventions) -/
def valueText (J : Js) (v : List Tok) : String := v.foldr (fun t s => t.canon J ++ s) ""

/-- One text of a declaration list, without a final `;`. (sec-stdlib-motion-conventions) -/
def declsText (J : Js) : List Decl → String
  | [] => ""
  | [d] => d.1 ++ ":" ++ valueText J d.2
  | d :: r => d.1 ++ ":" ++ valueText J d.2 ++ ";" ++ declsText J r

/-- A text without its white space. (sec-stdlib-motion-conventions) -/
def squash (s : String) : List Char := s.toList.filter fun c => !cssWs c

theorem squash_append (a b : String) : squash (a ++ b) = squash a ++ squash b := by simp [squash]

theorem squash_blank {s : String} (h : Blank s) : squash s = [] := by
  simp only [squash, List.filter_eq_nil_iff]
  intro c hc
  simp [h c hc]

theorem blank_empty : Blank "" := by intro c hc; simp at hc
theorem blank_space : Blank " " := by unfold Blank; decide

theorem squash_tok {J : Js} {t : Tok} {x : String} (h : t.Spells J x) : squash x = squash (t.canon J) := by
  cases t with
  | text s => cases h; rfl
  | num d => cases h; rfl
  | comma =>
    obtain ⟨w, hw, rfl⟩ := h
    rw [squash_append, squash_blank hw]
    have : squash "," ++ [] = squash ", " := by decide
    exact this
  | base b =>
    obtain ⟨w, hw, _, rfl⟩ := h
    rw [squash_append, squash_blank hw]
    simp only [Tok.canon]
    split
    · next e => subst e; simp
    · rw [squash_append, squash_blank blank_space]

theorem squash_value {J : Js} : ∀ {v : List Tok} {x : String}, ValueSpells J v x → squash x = squash (valueText J v)
  | [], x, h => by cases h; rfl
  | t :: r, x, h => by
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    rw [squash_append, squash_tok ha, squash_value hb]
    simp only [valueText, List.foldr_cons, squash_append]

theorem squash_decl {J : Js} {d : Decl} {x : String} (h : DeclSpells J d x) :
    squash x = squash (d.1 ++ ":" ++ valueText J d.2) := by
  obtain ⟨w1, w2, w3, v, w4, h1, h2, h3, hv, h4, rfl⟩ := h
  simp only [squash_append, squash_blank h1, squash_blank h2, squash_blank h3, squash_blank h4, squash_value hv,
    List.nil_append, List.append_nil]

/-- `Spells` leaves only white space and the final `;` open: every text of a nonempty declaration
    list is `declsText` when white space is removed, with or without a `;` at the end. So it fixes the
    properties, their order, and each number and unit. (sec-stdlib-motion-conventions) -/
theorem spells_text {J : Js} : ∀ {l : List Decl} {x : String}, l ≠ [] → Spells J l x →
    squash x = squash (declsText J l) ∨ squash x = squash (declsText J l) ++ [';']
  | [], _, h, _ => absurd rfl h
  | [d], x, _, h => by
    obtain ⟨a, b, ha, rfl, hb⟩ := h
    rw [squash_append, squash_decl ha]
    rcases hb with ⟨_, rfl⟩ | ⟨b', rfl, hb⟩
    · left; simp [declsText, squash]
    · right
      have : squash ";" = [';'] := by decide
      rw [squash_append ";", squash_blank (s := b') hb, this]; rfl
  | d :: e :: r, x, _, h => by
    obtain ⟨a, b, ha, rfl, hb⟩ := h
    rcases hb with ⟨h, _⟩ | ⟨b', rfl, hb⟩
    · cases h
    · have ih := spells_text (by simp) hb
      rw [squash_append, squash_append, squash_decl ha]
      simp only [declsText]
      rw [squash_append (d.1 ++ ":" ++ valueText J d.2 ++ ";"), squash_append (d.1 ++ ":" ++ valueText J d.2)]
      rcases ih with ih | ih
      · left; simp [ih]
      · right; simp [ih]

/-! ### The defaults and the declarations of the clause -/

/-- The defaults of the parameters (sec-transition-fade, sec-transition-blur, sec-transition-fly,
    sec-transition-slide, sec-transition-scale, sec-transition-draw, sec-crossfadeconfiguration step 2),
    `undef` for one that has none. An easing function and the function `d => Math.sqrt(d) * 30` are
    those of the module; `own_easing` says which functions they are. -/
def specDefaults : String → List (String × Val)
  | "fade" => [("delay", .num (.zero false)), ("duration", .num (.num 400)), ("easing", .own "linear")]
  | "blur" => [("delay", .num (.zero false)), ("duration", .num (.num 400)), ("easing", .own "cubic_in_out"),
      ("amount", .num (.num 5)), ("opacity", .num (.zero false))]
  | "fly" => [("delay", .num (.zero false)), ("duration", .num (.num 400)), ("easing", .own "cubic_out"),
      ("x", .num (.zero false)), ("y", .num (.zero false)), ("opacity", .num (.zero false))]
  | "slide" => [("delay", .num (.zero false)), ("duration", .num (.num 400)), ("easing", .own "cubic_out"),
      ("axis", .str "y")]
  | "scale" => [("delay", .num (.zero false)), ("duration", .num (.num 400)), ("easing", .own "cubic_out"),
      ("start", .num (.zero false)), ("opacity", .num (.zero false))]
  | "draw" => [("delay", .num (.zero false)), ("easing", .own "cubic_in_out")]
  | "crossfade" => [("delay", .num (.zero false)), ("duration", .own "crossfade_duration"), ("easing", .own "cubic_out")]
  | _ => []

/-- The value with which the function `f` uses the parameter `k`: its default if the property is
    `undefined`, and the property as given otherwise, `null` included. (lib.transition.params-default) -/
def eff (f : String) (g : String → Val) (k : String) : Val := orDefault (g k) (getP (specDefaults f) k)

/-- ToNumber of the computed `opacity`. (sec-transition-fade) -/
def opacityOf (J : Js) (W : World) (n : Nat) : Dbl := J.toNumber (W.style n "opacity")

/-- A computed value, or the empty String if it is `none`: the base transform, or the base filter.
    (sec-transition-common, sec-transition-blur) -/
def baseOf (s : String) : String := if s = "none" then "" else s

/-- `o - od * u` with `od = o * (1 - opacity)`. (sec-transition-blur, sec-transition-fly,
    sec-transition-scale) -/
def fadeTo (J : Js) (o : Dbl) (opacity : Val) (u : Dbl) : Dbl :=
  o.sub ((o.mul ((Dbl.num 1).sub (toNum J opacity))).mul u)

/-- The declarations of `fade`. (lib.transition.fade.css) -/
def fadeDecls (J : Js) (W : World) (n : Nat) (t : Dbl) : List Decl :=
  [("opacity", [.num (t.mul (opacityOf J W n))])]

/-- The declarations of `blur`, for the parameters after their defaults. (lib.transition.blur.css) -/
def blurDecls (J : Js) (W : World) (n : Nat) (p : String → Val) (u : Dbl) : List Decl :=
  let l := splitCssUnit (p "amount")
  [("opacity", [.num (fadeTo J (opacityOf J W n) (p "opacity") u)]),
   ("filter", [.base (baseOf (W.style n "filter")), .text "blur(", .num (u.mul (toNum J l.1)), .text l.2, .text ")"])]

/-- The declarations of `fly`, for the parameters after their defaults. (lib.transition.fly.css) -/
def flyDecls (J : Js) (W : World) (n : Nat) (p : String → Val) (t u : Dbl) : List Decl :=
  let x := splitCssUnit (p "x")
  let y := splitCssUnit (p "y")
  [("transform", [.base (baseOf (W.style n "transform")), .text "translate(",
      .num (((Dbl.num 1).sub t).mul (toNum J x.1)), .text x.2, .comma,
      .num (((Dbl.num 1).sub t).mul (toNum J y.1)), .text y.2, .text ")"]),
   ("opacity", [.num (fadeTo J (opacityOf J W n) (p "opacity") u)])]

/-- The declarations of `scale`, for the parameters after their defaults. (lib.transition.scale.css) -/
def scaleDecls (J : Js) (W : World) (n : Nat) (p : String → Val) (u : Dbl) : List Decl :=
  [("transform", [.base (baseOf (W.style n "transform")), .text "scale(",
      .num ((Dbl.num 1).sub (((Dbl.num 1).sub (toNum J (p "start"))).mul u)), .text ")"]),
   ("opacity", [.num (fadeTo J (opacityOf J W n) (p "opacity") u)])]

/-- The declarations by function name, for the subcommand `transition-config`.
    (sec-svelte-transition) -/
def specDecls (J : Js) (W : World) (f : String) (n : Nat) (g : String → Val) (t u : Dbl) : Option (List Decl) :=
  match f with
  | "fade" => some (fadeDecls J W n t)
  | "blur" => some (blurDecls J W n (eff "blur" g) u)
  | "fly" => some (flyDecls J W n (eff "fly" g) t u)
  | "scale" => some (scaleDecls J W n (eff "scale" g) u)
  | _ => none

end Pkg21StdlibMotion03
end SvelteRender
