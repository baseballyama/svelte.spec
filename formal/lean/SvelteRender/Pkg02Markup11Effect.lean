/-
  Annex D.6 (SvelteRender), work package 02-markup-11: the `render` effect of a `class` or `style` attribute on the
  reactivity machine (sec-attribute-runtime-client, attr.class.update, attr.style.update).

  The effect reads signals in the expressions of the value (`site`), and ToClassValue reads the elements and the
  properties of state proxies (`shp`), at any depth. After a flush the String that the last run of the effect
  computed is that of the current state, so a change of a nested element of a class value is applied too.
-/
import SvelteRender.Pkg02Markup11Reqs
import SvelteRender.Pkg02Markup09Thm

namespace SvelteRender.Pkg02Markup11

open SvelteCore
open SvelteRender.Lower (avalOf)
open SvelteRender.Pkg02Markup08 (rdBind rdBind_eval)
open SvelteRender.Pkg02Markup09 (valueRd valueRd_eval)

variable {V : Type}

/-- A program that reads signals, followed by another one if it ends normally. -/
def rbind {α β : Type} (p : Rd V (R V α)) (k : α → Rd V (R V β)) : Rd V (R V β) :=
  rdBind p fun r => match r with
    | .ok a => k a
    | .error e => .pure (.error e)

theorem rbind_eval {α β : Type} (o : SvelteReactivity.Sig → V) (p : Rd V (R V α)) (k : α → Rd V (R V β)) :
    (rbind p k).eval o = (p.eval o >>= fun a => (k a).eval o) := by
  unfold rbind
  rw [rdBind_eval]
  cases p.eval o <;> rfl

/-- `mapR` with reads. -/
def mapRd {α β : Type} (f : α → Rd V (R V β)) : List α → Rd V (R V (List β))
  | [] => .pure (.ok [])
  | a :: as => rbind (f a) fun b => rbind (mapRd f as) fun bs => .pure (.ok (b :: bs))

theorem mapRd_eval {α β : Type} (o : SvelteReactivity.Sig → V) (f : α → Rd V (R V β)) : ∀ l : List α,
    (mapRd f l).eval o = mapR (fun a => (f a).eval o) l
  | [] => rfl
  | a :: as => by
    simp only [mapRd, rbind_eval, mapR, mapRd_eval o f as]
    rfl

/-- The operations on values when the expressions and the shapes of the values are read in the state `o`. -/
def inState (C : Vals V) (site : Js → Rd V (R V V)) (shp : V → Rd V (R V (Shape V)))
    (o : SvelteReactivity.Sig → V) : Vals V :=
  { C with eval := fun _ e => (site e).eval o, shape := fun v => (shp v).eval o }

section
variable (C : Vals V) (site : Js → Rd V (R V V)) (shp : V → Rd V (R V (Shape V)))

/-- Clsx with its reads (`clsx`). -/
def clsxRd : Nat → V → Rd V (R V String)
  | 0, _ => .pure (throw (.model "arrays nested too deeply in a class value"))
  | n + 1, v => rbind (shp v) fun s => match s with
    | .text => .pure (C.text v)
    | .arr xs => rbind (mapRd (fun x => if C.truthy x then clsxRd n x else .pure (pure "")) xs) fun ps =>
        .pure (pure (joined (ps.filter (· ≠ ""))))
    | .obj es => .pure (pure (keysText (truthyKeys C.toRCtx es)))
    | _ => .pure (pure "")

theorem clsxRd_eval (o : SvelteReactivity.Sig → V) : ∀ (n : Nat) (v : V),
    (clsxRd C shp n v).eval o = clsx (inState C site shp o) n v
  | 0, _ => rfl
  | n + 1, v => by
    unfold clsxRd clsx
    rw [rbind_eval]
    show _ = ((shp v).eval o >>= _)
    congr 1; funext s
    cases s with
    | arr xs =>
      simp only [rbind_eval, mapRd_eval]
      congr 1
      congr 1; funext x
      show _ = if C.truthy x then _ else _
      split
      · exact clsxRd_eval o n x
      · rfl
    | _ => rfl

/-- The function of the effect of a class attribute (sec-class-attribute): it evaluates the value and converts it. -/
def classRd (a : AttrValue) : Rd V (R V (Option String)) :=
  match avalOf a with
  | .bool => .pure (pure (some ""))
  | .text s => .pure (pure (attrOf s))
  | v => rbind (valueRd C.toRCtx site v) fun w => rbind (rbind (shp w) fun s => match s with
      | .nullish => .pure (pure "")
      | .arr _ | .obj _ => if converts C a then clsxRd C shp C.depth w else .pure (C.str w)
      | _ => .pure (C.str w)) fun s => .pure (pure (attrOf s))

theorem classRd_eval (o : SvelteReactivity.Sig → V) (sc : Scope V) (a : AttrValue) :
    (classRd C site shp a).eval o = classAttr (inState C site shp o) sc a := by
  have key : ∀ v : AVal, (rbind (valueRd C.toRCtx site v) fun w => rbind (rbind (shp w) fun s => match s with
      | .nullish => .pure (pure "")
      | .arr _ | .obj _ => if converts C a then clsxRd C shp C.depth w else .pure (C.str w)
      | _ => .pure (C.str w)) fun s => .pure (pure (attrOf s))).eval o =
      (attrValue (inState C site shp o).toRCtx sc v >>= fun w =>
        classString (inState C site shp o) (converts (inState C site shp o) a) w >>= fun s => pure (attrOf s)) := by
    intro v
    rw [rbind_eval, valueRd_eval C.toRCtx site sc o v]
    show (attrValue (inState C site shp o).toRCtx sc v >>= _) = _
    congr 1; funext w
    simp only [rbind_eval, classString]
    show _ = (((shp w).eval o >>= _) >>= _)
    congr 1
    congr 1; funext s
    have hc : converts (inState C site shp o) a = converts C a := by cases a <;> rfl
    rw [hc]
    cases s <;> dsimp only <;> first
      | rfl
      | (split
         · exact clsxRd_eval C site shp o C.depth w
         · rfl)
  unfold classRd classAttr
  cases avalOf a with
  | bool => rfl
  | text s => rfl
  | expr e => exact key (.expr e)
  | concat ps => exact key (.concat ps)

/-- The function of the effect of a style attribute (sec-style-attribute). -/
def styleRd (a : AttrValue) : Rd V (R V (Option String)) :=
  match avalOf a with
  | .bool => .pure (pure (some ""))
  | .text s => .pure (pure (some s))
  | .expr e => rbind (site e) fun w => .pure (styleBaseV C.toRCtx w)
  | .concat ps => rbind (Pkg02Markup08.runRd C.text site ps) fun s => .pure (pure (some s))

theorem styleRd_eval (o : SvelteReactivity.Sig → V) (sc : Scope V) (a : AttrValue) :
    (styleRd C site a).eval o = styleAttr (inState C site shp o) sc a := by
  unfold styleRd styleAttr
  cases hv : avalOf a with
  | bool => rfl
  | text s => rfl
  | expr e => dsimp only; rw [rbind_eval]; rfl
  | concat ps =>
    dsimp only
    rw [rbind_eval, Pkg02Markup08.runRd_eval C.toRCtx site sc o ps]
    rfl
end

variable [Inhabited V] [DecidableEq V] {G : SvelteReactivity.Graph V}

/-- **After a flush the class String is that of the current state** (attr.class.update): let effect `x` be the
    `render` effect of the `class` attribute `a`. When a flush of a reachable state of the reactivity machine ends
    normally, whatever was written before it, also into an array or an object of the class value, the String that
    the last run of the effect computed is the one of the values in the current state. `class_update` says what the
    element shows after the run. -/
theorem class_effect (hg : G.Acyclic) (hrm : G.Std) (C : Vals V) (site : Js → Rd V (R V V))
    (shp : V → Rd V (R V (Shape V))) (sc : Scope V) (a : AttrValue) {st st' : SvelteReactivity.St V}
    (hr : SvelteReactivity.Reachable G st) (n : Nat) (hf : SvelteReactivity.flush G n st = .ok st') {x : Nat}
    (hx : x < G.nEff) (he : G.eff x = (classRd C site shp a).toEff) (hs : served st' x = true) :
    (classRd C site shp a).eval (SvelteReactivity.oracle (st'.effDeps x)) =
      classAttr (inState C site shp (SvelteReactivity.trueVal G st'.src)) sc a := by
  rw [effect_output_current hg hrm hr n hf hx he hs, classRd_eval C site shp _ sc]

/-- **After a flush the style String is that of the current state** (attr.style.update), as `class_effect`;
    `style_update` says what the element shows after the run. -/
theorem style_effect (hg : G.Acyclic) (hrm : G.Std) (C : Vals V) (site : Js → Rd V (R V V))
    (shp : V → Rd V (R V (Shape V))) (sc : Scope V) (a : AttrValue) {st st' : SvelteReactivity.St V}
    (hr : SvelteReactivity.Reachable G st) (n : Nat) (hf : SvelteReactivity.flush G n st = .ok st') {x : Nat}
    (hx : x < G.nEff) (he : G.eff x = (styleRd C site a).toEff) (hs : served st' x = true) :
    (styleRd C site a).eval (SvelteReactivity.oracle (st'.effDeps x)) =
      styleAttr (inState C site shp (SvelteReactivity.trueVal G st'.src)) sc a := by
  rw [effect_output_current hg hrm hr n hf hx he hs, styleRd_eval C site shp _ sc]

/-! ## What the element shows after a flush -/

open SvelteRender.Pkg14ElementDirectives03 (ClassEl)
open SvelteRender.Pkg14ElementDirectives04 (Css StyleEl setStyle rewrite baseDecls blockOf)

/-- The class of an element after its creation or hydration from any attribute, and any number of runs of its effect
    that each wrote any class String. -/
inductive ClassRuns (ns : Ns) : ClassEl → Prop
  | start (a : Option String) : ClassRuns ns (classFrom ns a)
  | same (a : Option String) : ClassRuns ns { classFrom ns a with cache := some a }
  | run {el : ClassEl} (c : Option String) : ClassRuns ns el → ClassRuns ns (writeClass el c)

theorem classRuns_cache {ns : Ns} {el : ClassEl} (h : ClassRuns ns el) :
    ∀ c, el.cache = some c → el.attr = c := by
  induction h with
  | start a => intro c h; cases h
  | same a => intro c h; cases h; rfl
  | run c _ ih =>
    intro c' h
    have := writeClass_attr _ c ih
    rw [this.2] at h; cases h; exact this.1

/-- The inline style of an element after its creation or hydration, and any number of runs of its effect. -/
inductive StyleRuns (css : Css) : StyleEl → Prop
  | start (a : Option String) : StyleRuns css (styleFrom css a)
  | same (a : Option String) : StyleRuns css { styleFrom css a with cache := some (a, []) }
  | run {st : StyleEl} (s : Option String) : StyleRuns css st → StyleRuns css (setStyle css st s [])

theorem styleRuns_cache {css : Css} {st : StyleEl} (h : StyleRuns css st) :
    ∀ b ds, st.cache = some (b, ds) → ds = [] ∧ st.attr = rewrite css b [] := by
  induction h with
  | start a => intro b ds h; cases h
  | same a => intro b ds h; cases h; exact ⟨rfl, rfl⟩
  | run s _ ih =>
    intro b ds h
    have := setStyle_attr _ s ih
    rw [this.2] at h; cases h; exact ⟨rfl, this.1⟩

/-- **attr.class.update, from the state to the element**: after a flush, whatever was written before it, the `class`
    attribute of the element after the last run of the effect is the class String of the current state. `el` is the
    element before that run, after any earlier runs with other values, and `c` the String that the run computed. -/
theorem class_shown (hg : G.Acyclic) (hrm : G.Std) (C : Vals V) (site : Js → Rd V (R V V))
    (shp : V → Rd V (R V (Shape V))) (sc : Scope V) (a : AttrValue) {st st' : SvelteReactivity.St V}
    (hr : SvelteReactivity.Reachable G st) (n : Nat) (hf : SvelteReactivity.flush G n st = .ok st') {x : Nat}
    (hx : x < G.nEff) (he : G.eff x = (classRd C site shp a).toEff) (hs : served st' x = true)
    {ns : Ns} {el : ClassEl} (hel : ClassRuns ns el) {c : Option String}
    (hc : (classRd C site shp a).eval (SvelteReactivity.oracle (st'.effDeps x)) = .ok c) :
    classAttr (inState C site shp (SvelteReactivity.trueVal G st'.src)) sc a = .ok (writeClass el c).attr := by
  rw [← class_effect hg hrm C site shp sc a hr n hf hx he hs, hc, (writeClass_attr el c (classRuns_cache hel)).1]

/-- **attr.style.update, from the state to the element**, as `class_shown`: the whole inline style is that of the
    style String of the current state. -/
theorem style_shown (hg : G.Acyclic) (hrm : G.Std) (C : Vals V) (site : Js → Rd V (R V V))
    (shp : V → Rd V (R V (Shape V))) (sc : Scope V) (a : AttrValue) {st st' : SvelteReactivity.St V}
    (hr : SvelteReactivity.Reachable G st) (n : Nat) (hf : SvelteReactivity.flush G n st = .ok st') {x : Nat}
    (hx : x < G.nEff) (he : G.eff x = (styleRd C site a).toEff) (hs : served st' x = true)
    {css : Css} {el : StyleEl} (hel : StyleRuns css el) {s : Option String}
    (hc : (styleRd C site a).eval (SvelteReactivity.oracle (st'.effDeps x)) = .ok s) :
    styleAttr (inState C site shp (SvelteReactivity.trueVal G st'.src)) sc a = .ok s ∧
      (setStyle css el s []).attr = s.map fun t => blockOf css (baseDecls css (some t)) := by
  refine ⟨by rw [← style_effect hg hrm C site shp sc a hr n hf hx he hs, hc], ?_⟩
  rw [(setStyle_attr el s (styleRuns_cache hel)).1]
  unfold rewrite
  rw [declarations_nil]
  cases s with
  | none => rfl
  | some t => simp

end SvelteRender.Pkg02Markup11
