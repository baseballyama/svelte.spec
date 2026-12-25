/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03 (sec-svelte-transition): one theorem per
  requirement, about `transition` and `crossfadeConfiguration`, the evaluation of the source of the
  reference, and `cssText`, a later call of `css`, which `svelte-model transition-config` runs.
-/
import SvelteRender.Pkg21StdlibMotion03Source
import SvelteRender.Pkg21StdlibMotion03Decls
import SvelteRender.Pkg21StdlibMotion03Unit

namespace SvelteRender
namespace Pkg21StdlibMotion03

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl run litD table)

/-- The six functions of sec-transition-common. -/
def six : List String := ["fade", "blur", "fly", "slide", "scale", "draw"]

theorem lit0 : litD 0 0 = .zero false := by decide +kernel
theorem lit1 : litD 1 0 = .num 1 := by decide +kernel
theorem lit5 : litD 5 0 = .num 5 := by decide +kernel
theorem lit400 : litD 400 0 = .num 400 := by decide +kernel

/-! ### Parameters -/

/-- The destructured parameters of every function of the module are the values of the clause: `eff`
    with its defaults. (lib.transition.params-default) -/
theorem bind_eff {f : String} {fn : Fn} (h : reference f = some fn) (J : Js) (W : World) (g : String → Val) (s : Env) :
    bindParams J W g fn.params s = (fn.params.map fun p => (p.1, eff f g p.1)).reverse ++ s := by
  unfold reference at h
  split at h
  all_goals first
    | (injection h with h; subst h
       simp [bindParams, blurFn, fadeFn, flyFn, slideFn, scaleFn, drawFn, crossfadeFn, eff, getP, specDefaults,
         Ex.eval, lit0, lit5, lit400])
    | cases h

/-- Two objects with the same values after the defaults give the same call. (lib.transition.params-default) -/
theorem call_eff {f : String} {fn : Fn} (h : reference f = some fn) (J : Js) (W : World) (s : Env) {g g' : String → Val}
    (e : ∀ k, eff f g k = eff f g' k) : callFn J W fn s g = callFn J W fn s g' := by
  unfold callFn
  rw [bind_eff h, bind_eff h]
  simp only [e]

theorem eff_default (f : String) (g : String → Val) (k : String) (h : g k = .undef) (x : String) :
    eff f g x = eff f (fun y => if y = k then getP (specDefaults f) k else g y) x := by
  unfold eff
  by_cases hx : x = k
  · subst hx
    simp only [h, ite_true]
    generalize getP (specDefaults f) x = v
    cases v <;> rfl
  · simp [hx]

/-- lib.transition.params-default, for each function (`f` is any name; for a name that is not one of
    `six` or `crossfade` both sides are `none`, and `config_shape` says that the six return): `undefined` as the parameters object is an
    empty object; a parameter whose value is `undefined` is used with its default, that is, the result
    (configuration and `css` alike) is that of the call with the default given explicitly; and more
    generally the result depends only on the values after the defaults. -/
theorem params_default (J : Js) (W : World) (f : String) (n : Nat) :
    transition J W f n .undef = transition J W f n (.obj fun _ => .undef) ∧
    (∀ g k, g k = .undef → transition J W f n (.obj g) =
      transition J W f n (.obj fun x => if x = k then getP (specDefaults f) k else g x)) ∧
    ∀ g g', (∀ k, eff f g k = eff f g' k) → transition J W f n (.obj g) = transition J W f n (.obj g') := by
  have key : ∀ g g', (∀ k, eff f g k = eff f g' k) → transition J W f n (.obj g) = transition J W f n (.obj g') := by
    intro g g' e
    unfold transition
    cases h : reference f with
    | none => rfl
    | some fn => exact call_eff h J W _ e
  refine ⟨?_, fun g k h => key _ _ (eff_default f g k h), key⟩
  unfold transition
  cases reference f <;> rfl

/-- lib.transition.params-default, for the configuration that `crossfade` makes for a counterpart: the
    defaults apply to the merged object. -/
theorem params_default_crossfade (J : Js) (W : World) (m n : Nat) (d p : List (String × Val)) :
    (∀ k, getP (assign (assign [] d) p) k = .undef → crossfadeConfiguration J W m n d p =
      crossfadeConfiguration J W m n d (p ++ [(k, getP (specDefaults "crossfade") k)])) ∧
    ∀ d' p', (∀ k, eff "crossfade" (getP (assign (assign [] d) p)) k = eff "crossfade" (getP (assign (assign [] d') p')) k) →
      crossfadeConfiguration J W m n d p = crossfadeConfiguration J W m n d' p' := by
  refine ⟨fun k h => ?_, fun d' p' e => call_eff (f := "crossfade") rfl J W _ e⟩
  refine call_eff (f := "crossfade") rfl J W _ fun x => ?_
  rw [eff_default _ _ k h]
  unfold eff
  congr 1
  simp only [assign, List.foldl_append, List.foldl_cons, List.foldl_nil, getP]
  by_cases hx : x = k
  · simp [hx]
  · simp [hx, Ne.symm hx]

/-- The easing defaults are the functions that the clause names: the identity, `cubicOut` and
    `cubicInOut` of the tables of sec-svelte-easing, with the same result for every Number; and the
    default duration of `crossfade` is `Math.sqrt(d) * 30`. (lib.transition.fade.config,
    lib.transition.blur.config, lib.transition.fly.config, lib.transition.scale.config) -/
theorem own_easing (J : Js) (t : Dbl) :
    callVal J (.own "linear") [.num t] = .num t ∧
    callVal J (.own "cubic_out") [.num t] = .num (run J.math table "cubicOut" t) ∧
    callVal J (.own "cubic_in_out") [.num t] = .num (run J.math table "cubicInOut" t) ∧
    callVal J (.own "crossfade_duration") [.num t] = .num ((J.math.sqrt t).mul (.num 30)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have : litD 30 0 = .num 30 := by decide +kernel
  rw [← this]; rfl

/-! ### Configurations -/

/-- The four properties of a configuration, with `css` a function. (lib.transition.config-shape) -/
def Shape (c : Config) (delay duration easing : Val) : Prop :=
  ∃ s ps e, c = [("delay", .val delay), ("duration", .val duration), ("easing", .val easing), ("css", .clos s ps e)]

/-- The object that a parameters argument stands for. (lib.transition.params-default) -/
def Arg.get : Arg → String → Val
  | .obj g => g
  | _ => fun _ => .undef

/-- The duration of `draw`, for the values of its parameters and the length (sec-transition-draw). -/
def drawDuration (J : Js) (len : Val) (duration speed : Val) : Val :=
  if duration = .undef then (if speed = .undef then .num (litD 800 0) else .num ((toNum J len).div (toNum J speed)))
  else if isFn J duration then callVal J duration [len] else duration

theorem seqV_undef (v : Val) : seqV v .undef = decide (v = .undef) := by cases v <;> rfl

/-- An `if` statement that at most assigns one variable. (sec-transition-draw) -/
theorem exec_ifs_set (J : Js) (W : World) (c : Ex) (x : String) (e : Ex) (k : Bl) (s : Env) :
    exec J W (.ifs c (.set x e .done) .done k) s =
      exec J W k (if toBool (c.eval J W s) then (x, e.eval J W s) :: s else s) := by
  simp only [exec]
  cases toBool (c.eval J W s) <;> rfl

/-- The `if` statement that determines the duration of `draw`. (sec-transition-draw) -/
theorem exec_ifs_dur (J : Js) (W : World) (c1 c2 c3 : Ex) (x : String) (e1 e2 e3 : Ex) (k : Bl) (s : Env) :
    exec J W (.ifs c1 (.ifs c2 (.set x e1 .done) (.set x e2 .done) .done) (.ifs c3 (.set x e3 .done) .done .done) k) s =
      exec J W k (if toBool (c1.eval J W s) then (if toBool (c2.eval J W s) then (x, e1.eval J W s) :: s else (x, e2.eval J W s) :: s)
        else if toBool (c3.eval J W s) then (x, e3.eval J W s) :: s else s) := by
  simp only [exec]
  cases toBool (c1.eval J W s) <;> cases toBool (c2.eval J W s) <;> cases toBool (c3.eval J W s) <;> rfl

/-- The configuration of `draw`. (sec-transition-draw) -/
theorem draw_shape (J : Js) (W : World) (n : Nat) (g : String → Val) :
    ∃ c len, transition J W "draw" n (.obj g) = some c ∧
      Shape c (eff "draw" g "delay") (drawDuration J (.num len) (g "duration") (g "speed")) (eff "draw" g "easing") := by
  have h1 : ∀ v : Val, orDefault v .undef = v := by intro v; cases v <;> rfl
  have run : transition J W "draw" n (.obj g) = (exec J W drawFn.body (bindParams J W g drawFn.params [("node", .node n)])).2 := rfl
  rw [run, bind_eff (f := "draw") rfl]
  simp only [drawFn]
  rw [exec, exec, exec_ifs_set]
  generalize hs : (if (_ : Bool) = true then _ else _ : Env) = s1
  obtain ⟨len, e1, e2, e3, e4, e5⟩ : ∃ len, s1.get "len" = .num len ∧ s1.get "delay" = eff "draw" g "delay" ∧
      s1.get "duration" = g "duration" ∧ s1.get "speed" = g "speed" ∧ s1.get "easing" = eff "draw" g "easing" := by
    rw [← hs]
    split
    · exact ⟨_, rfl, rfl, h1 _, h1 _, rfl⟩
    · exact ⟨_, rfl, rfl, h1 _, h1 _, rfl⟩
  clear hs
  rw [exec_ifs_dur]
  have c1 : toBool (Ex.eval J W (.seq (.var "duration") .undef) s1) = decide (g "duration" = .undef) := by
    rw [← e3]; exact seqV_undef _
  have c2 : toBool (Ex.eval J W (.seq (.var "speed") .undef) s1) = decide (g "speed" = .undef) := by
    rw [← e4]; exact seqV_undef _
  have c3 : toBool (Ex.eval J W (.isFn (.var "duration")) s1) = isFn J (g "duration") := by rw [← e3]; rfl
  rw [c1, c2, c3]
  refine ⟨_, len, rfl, ?_⟩
  unfold drawDuration
  by_cases h2 : g "duration" = .undef
  · simp only [h2, decide_true, ite_true]
    by_cases h3 : g "speed" = .undef
    · simp only [h3, decide_true, ite_true, ← e2, ← e5]
      exact ⟨_, _, _, rfl⟩
    · simp only [h3, decide_false, Bool.false_eq_true, ite_false]
      simp only [← e1, ← e2, ← e4, ← e5]
      exact ⟨_, _, _, rfl⟩
  · simp only [h2, decide_false, Bool.false_eq_true, ite_false]
    cases h3 : isFn J (g "duration") with
    | true =>
      simp only [ite_true, ← e1, ← e2, ← e3, ← e5]
      exact ⟨_, _, _, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, ← e2, ← e3, ← e5]
      exact ⟨_, _, _, rfl⟩

/-- lib.transition.config-shape: called with any parameters argument other than `null`, each of the six
    functions returns an object whose own properties are exactly `delay`, `duration`, `easing` and
    `css`, in this order, with `css` a function; so it has no property `tick`. -/
theorem config_shape (J : Js) (W : World) (f : String) (hf : f ∈ six) (n : Nat) (a : Arg) (ha : a ≠ .null) :
    ∃ c, transition J W f n a = some c ∧ c.map (·.1) = ["delay", "duration", "easing", "css"] ∧ c.get "tick" = none ∧
      (∃ s ps e, c.get "css" = some (.clos s ps e)) ∧
      c.get "delay" = some (.val (eff f a.get "delay")) ∧ c.get "easing" = some (.val (eff f a.get "easing")) ∧
      (f ≠ "draw" → c.get "duration" = some (.val (eff f a.get "duration"))) := by
  have key : ∀ g, ∃ c d, transition J W f n (.obj g) = some c ∧ Shape c (eff f g "delay") d (eff f g "easing") ∧
      (f ≠ "draw" → d = eff f g "duration") := by
    intro g
    simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hf
    have hd : eff f g "delay" = orDefault (g "delay") (.num (litD 0 0)) := by
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [lit0]; rfl)
    have hu : f ≠ "draw" → eff f g "duration" = orDefault (g "duration") (.num (litD 400 0)) := by
      intro h
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h | (rw [lit400]; rfl)
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inr =>
      obtain ⟨c, len, h, hs⟩ := draw_shape J W n g
      exact ⟨c, _, h, hs, fun h => absurd rfl h⟩
    all_goals
      rw [hd]
      exact ⟨_, _, rfl, ⟨_, _, _, rfl⟩, fun h => (hu h).symm⟩
  have fin : ∀ g, ∃ c, transition J W f n (.obj g) = some c ∧ c.map (·.1) = ["delay", "duration", "easing", "css"] ∧ c.get "tick" = none ∧
      (∃ s ps e, c.get "css" = some (.clos s ps e)) ∧
      c.get "delay" = some (.val (eff f g "delay")) ∧ c.get "easing" = some (.val (eff f g "easing")) ∧
      (f ≠ "draw" → c.get "duration" = some (.val (eff f g "duration"))) := by
    intro g
    obtain ⟨c, d, h, ⟨s, ps, e, rfl⟩, hd⟩ := key g
    refine ⟨_, h, rfl, rfl, ⟨s, ps, e, rfl⟩, rfl, rfl, fun h => ?_⟩
    rw [← hd h]; rfl
  cases a with
  | null => exact absurd rfl ha
  | obj g => exact fin g
  | undef => rw [(params_default J W f n).1]; exact fin _

/-- What a configuration theorem says about a function: for every parameters object, the values of
    `delay`, `duration` and `easing` are the properties as given, or `0`, `400` and the easing
    default. (lib.transition.fade.config, lib.transition.blur.config, lib.transition.fly.config,
    lib.transition.scale.config) -/
def HasConfig (J : Js) (W : World) (f : String) (easing : Val) : Prop :=
  ∀ (n : Nat) (g : String → Val), ∃ c, transition J W f n (.obj g) = some c ∧
    c.get "delay" = some (.val (orDefault (g "delay") (.num (.zero false)))) ∧
    c.get "duration" = some (.val (orDefault (g "duration") (.num (.num 400)))) ∧
    c.get "easing" = some (.val (orDefault (g "easing") easing))

/-- lib.transition.fade.config: the parameters, or `0`, `400` and the identity function. -/
theorem fade_config (J : Js) (W : World) :
    HasConfig J W "fade" (.own "linear") ∧ ∀ t, callVal J (.own "linear") [.num t] = .num t := by
  refine ⟨fun n g => ?_, fun _ => rfl⟩
  rw [← lit0, ← lit400]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- lib.transition.blur.config: the parameters, or `0`, `400` and a function equal to `cubicInOut`. -/
theorem blur_config (J : Js) (W : World) :
    HasConfig J W "blur" (.own "cubic_in_out") ∧
    ∀ t, callVal J (.own "cubic_in_out") [.num t] = .num (run J.math table "cubicInOut" t) := by
  refine ⟨fun n g => ?_, fun t => (own_easing J t).2.2.1⟩
  rw [← lit0, ← lit400]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- lib.transition.fly.config: the parameters, or `0`, `400` and a function equal to `cubicOut`. -/
theorem fly_config (J : Js) (W : World) :
    HasConfig J W "fly" (.own "cubic_out") ∧
    ∀ t, callVal J (.own "cubic_out") [.num t] = .num (run J.math table "cubicOut" t) := by
  refine ⟨fun n g => ?_, fun t => (own_easing J t).2.1⟩
  rw [← lit0, ← lit400]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- lib.transition.scale.config: the parameters, or `0`, `400` and a function equal to `cubicOut`. -/
theorem scale_config (J : Js) (W : World) :
    HasConfig J W "scale" (.own "cubic_out") ∧
    ∀ t, callVal J (.own "cubic_out") [.num t] = .num (run J.math table "cubicOut" t) := by
  refine ⟨fun n g => ?_, fun t => (own_easing J t).2.1⟩
  rw [← lit0, ← lit400]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### Later calls of `css` -/

/-- An expression that reads nothing from the host: no computed style, rectangle or length.
    (lib.transition.computed-at-call) -/
def Ex.still : Ex → Bool
  | .computedStyle _ => false
  | .boundingRect _ => false
  | .totalLength _ => false
  | .mem _ _ => false
  | .memAt _ _ => false
  | .item a _ => a.still
  | .slice1 a => a.still
  | .upper a => a.still
  | .mapS _ e a => e.still && a.still
  | .plus a => a.still
  | .add a b => a.still && b.still
  | .sub a b => a.still && b.still
  | .mul a b => a.still && b.still
  | .div a b => a.still && b.still
  | .min a b => a.still && b.still
  | .sqrt a => a.still
  | .parseFloat a => a.still
  | .parseInt a => a.still
  | .seq a b => a.still && b.still
  | .sne a b => a.still && b.still
  | .isFn a => a.still
  | .cond c a b => c.still && a.still && b.still
  | .cat a b => a.still && b.still
  | .call f a => f.still && a.still
  | .dim p v t => p.still && v.still && t.still
  | .lit _ _ => true
  | .str _ => true
  | .strs _ => true
  | .undef => true
  | .var _ => true
  | .fn _ => true

/-- The value of such an expression does not depend on the world. (lib.transition.computed-at-call) -/
theorem eval_still (J : Js) (W W' : World) : ∀ (e : Ex) (s : Env), e.still = true → e.eval J W s = e.eval J W' s := by
  intro e
  induction e with
  | computedStyle | boundingRect | totalLength | mem | memAt => intro s h; cases h
  | lit | str | strs | undef | var | fn => intros; rfl
  | mapS x e a ihe iha =>
    intro s h
    simp only [Ex.still, Bool.and_eq_true] at h
    simp only [Ex.eval, iha s h.2, fun y => ihe ((x, Val.str y) :: s) h.1]
  | item _ _ ih | slice1 _ ih | upper _ ih | plus _ ih | sqrt _ ih | parseFloat _ ih | parseInt _ ih | isFn _ ih =>
    intro s h
    simp only [Ex.still] at h
    simp only [Ex.eval, ih s h]
  | add _ _ iha ihb | sub _ _ iha ihb | mul _ _ iha ihb | div _ _ iha ihb | min _ _ iha ihb | seq _ _ iha ihb
  | sne _ _ iha ihb | cat _ _ iha ihb | call _ _ iha ihb =>
    intro s h
    simp only [Ex.still, Bool.and_eq_true] at h
    simp only [Ex.eval, iha s h.1, ihb s h.2]
  | cond _ _ _ ihc iha ihb | dim _ _ _ ihc iha ihb =>
    intro s h
    simp only [Ex.still, Bool.and_eq_true] at h
    simp only [Ex.eval, ihc s h.1.1, iha s h.1.2, ihb s h.2]

/-- Every arrow function in a body reads nothing from the host. (lib.transition.computed-at-call) -/
def Bl.still : Bl → Bool
  | .done => true
  | .let_ _ _ k => k.still
  | .split _ _ _ k => k.still
  | .set _ _ k => k.still
  | .ifs _ a b k => a.still && b.still && k.still
  | .warnDisplay k => k.still
  | .ret ps => ps.all fun p => match p.2 with | .arrow _ e => e.still | .ex _ => true

theorem exec_still (J : Js) (W : World) : ∀ (b : Bl) (s s' : Env) (c : Config), b.still = true → exec J W b s = (s', some c) →
    ∀ k t ps e, (k, PVal.clos t ps e) ∈ c → e.still = true := by
  intro b
  induction b with
  | done => intro s s' c _ h; cases h
  | let_ _ _ k ih | split _ _ _ k ih | set _ _ k ih | warnDisplay k ih =>
    intro s s' c hb h
    exact ih _ _ _ hb h
  | ifs t a b k iha ihb ihk =>
    intro s s' c hb h
    simp only [Bl.still, Bool.and_eq_true] at hb
    simp only [exec] at h
    split at h
    · next s2 r hr =>
      cases h
      split at hr
      · exact iha _ _ _ hb.1.1 hr
      · exact ihb _ _ _ hb.1.2 hr
    · exact ihk _ _ _ hb.2 h
  | ret ps =>
    intro s s' c hb h k t xs e hm
    simp only [exec, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [mkConfig, List.mem_map] at hm
    obtain ⟨p, hp, he⟩ := hm
    have := List.all_eq_true.mp hb p hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, he⟩ := he
    split at he
    · cases he
    · next h2 => cases he; simpa [h2] using this

theorem get_mem : ∀ (c : Config) (k : String) (v : PVal), c.get k = some v → (k, v) ∈ c
  | [], _, _, h => by cases h
  | (y, w) :: r, k, v, h => by
    simp only [Config.get] at h
    split at h
    · next e => cases h; simp [e]
    · exact List.mem_cons_of_mem _ (get_mem r k v h)

theorem reference_still {f : String} {fn : Fn} (h : reference f = some fn) : fn.body.still = true := by
  unfold reference at h
  split at h
  all_goals first
    | (injection h with h; subst h; decide)
    | cases h

theorem call_still {f : String} {fn : Fn} (h : reference f = some fn) (J : Js) (W W' : World) (s : Env) (g : String → Val)
    {c : Config} (hc : callFn J W fn s g = some c) (args : List Val) : cssText J W' c args = cssText J W c args := by
  have hs := fun k t ps e => exec_still J W fn.body (bindParams J W g fn.params s) _ c (reference_still h)
    (Prod.ext rfl hc) k t ps e
  simp only [cssText]
  split
  · next t ps e hg => rw [eval_still J W' W e _ (hs _ _ _ _ (get_mem _ _ _ hg))]
  · rfl

/-- lib.transition.computed-at-call: a call of `css`, with any arguments and at any later time,
    returns the text that it returns with the styles, rectangles and lengths of the time of the call of
    the transition function (`W`), whatever they are now (`W'`). For the six functions and any
    parameters. A computed style declaration is live in the model, so this fails for a function
    whose `css` reads it (see `late_read` in Pkg21StdlibMotion03Examples.lean). -/
theorem computed_at_call (J : Js) (W W' : World) (f : String) (n : Nat) (a : Arg) (c : Config)
    (h : transition J W f n a = some c) (args : List Val) : cssText J W' c args = cssText J W c args := by
  unfold transition at h
  split at h
  · next fn hf => exact call_still hf J W W' _ _ h args
  · next fn hf => exact call_still hf J W W' _ _ h args
  · cases h

/-- The configuration of a counterpart exists for all parameters, and its `css` is a function that
    returns a text, so `params_default_crossfade` and `computed_at_call_crossfade` are not about calls
    without a result. (sec-crossfadeconfiguration, lib.transition.computed-at-call) -/
theorem crossfade_returns (J : Js) (W : World) (m n : Nat) (d p : List (String × Val)) :
    ∃ c, crossfadeConfiguration J W m n d p = some c ∧ c.map (·.1) = ["delay", "duration", "easing", "css"] ∧
      ∀ W' args, ∃ s, cssText J W' c args = some s :=
  ⟨_, rfl, rfl, fun _ _ => ⟨_, rfl⟩⟩

/-- lib.transition.computed-at-call, for the configuration that `crossfade` makes for a counterpart. -/
theorem computed_at_call_crossfade (J : Js) (W W' : World) (m n : Nat) (d p : List (String × Val)) (c : Config)
    (h : crossfadeConfiguration J W m n d p = some c) (args : List Val) : cssText J W' c args = cssText J W c args :=
  call_still (f := "crossfade") rfl J W W' _ _ h args

/-! ### Declarations -/

theorem base_val (J : Js) (s : String) :
    toStr J (if toBool (.bool (seqV (.str s) (.str "none"))) then .str "" else .str s) = baseOf s := by
  by_cases h : s = "none"
  · subst h; rfl
  · have : seqV (.str s) (.str "none") = false := by simp [seqV, h]
    simp [this, toBool, toStr, baseOf, h]

theorem spells_base (J : Js) (s : String) : (Tok.base s).Spells J (s ++ " ") :=
  ⟨" ", blank_space, fun _ => by decide, rfl⟩

theorem blank_nl : Blank "\n\t\t\t" := by unfold Blank; decide

theorem spells_comma (J : Js) : Tok.comma.Spells J ", " := ⟨" ", blank_space, rfl⟩

/-- lib.transition.fade.css: a later call `css(t, u)` returns a CSS text of the declaration
    `opacity: t * o`, with `o` the computed opacity at the time of the call of `fade`. -/
theorem fade_css (J : Js) (W : World) (n : Nat) (g : String → Val) (t : Dbl) (u : Val) :
    ∃ c, transition J W "fade" n (.obj g) = some c ∧
      ∀ W', ∃ s, cssText J W' c [.num t, u] = some s ∧ Spells J (fadeDecls J W n t) s := by
  refine ⟨_, rfl, fun W' => ⟨_, rfl, ?_⟩⟩
  show Spells J _ ("opacity: " ++ J.toStr (t.mul (opacityOf J W n)))
  refine ⟨_, "", ⟨"", "", " ", J.toStr (t.mul (opacityOf J W n)), "", blank_empty, blank_empty, blank_space,
    ⟨_, "", rfl, rfl, by simp⟩, blank_empty, rfl⟩, ?_, .inl ⟨rfl, rfl⟩⟩
  simp

/-- lib.transition.blur.css: a later call `css(t, u)` returns a CSS text of the two declarations of the
    clause, `opacity` and then `filter` with the base filter, where `eff` gives `amount` and `opacity`
    their defaults `5` and `0`. -/
theorem blur_css (J : Js) (W : World) (n : Nat) (g : String → Val) (t : Val) (u : Dbl) :
    ∃ c, transition J W "blur" n (.obj g) = some c ∧
      ∀ W', ∃ s, cssText J W' c [t, .num u] = some s ∧ Spells J (blurDecls J W n (eff "blur" g) u) s := by
  have ho : eff "blur" g "opacity" = orDefault (g "opacity") (.num (litD 0 0)) := by rw [lit0]; rfl
  have ha : eff "blur" g "amount" = orDefault (g "amount") (.num (litD 5 0)) := by rw [lit5]; rfl
  refine ⟨_, rfl, fun W' => ⟨_, rfl, ?_⟩⟩
  simp only [blurDecls, fadeTo, ho, ha]
  rw [← lit1]
  generalize hA : splitCssUnit (orDefault (g "amount") (.num (litD 5 0))) = A
  show Spells J _ ("opacity: " ++ J.toStr ((opacityOf J W n).sub (((opacityOf J W n).mul
      ((litD 1 0).sub (toNum J (orDefault (g "opacity") (.num (litD 0 0)))))).mul u)) ++ "; filter: " ++
      toStr J (if toBool (.bool (seqV (.str (W.style n "filter")) (.str "none"))) then .str "" else .str (W.style n "filter")) ++
      " blur(" ++ J.toStr (u.mul (toNum J (splitCssUnit (orDefault (g "amount") (.num (litD 5 0)))).1)) ++
      (splitCssUnit (orDefault (g "amount") (.num (litD 5 0)))).2 ++ ");")
  rw [base_val, hA]
  refine ⟨_, _, ⟨"", "", " ", _, "", blank_empty, blank_empty, blank_space, ⟨_, "", rfl, rfl, rfl⟩, blank_empty, rfl⟩, ?_,
    .inr ⟨_, rfl, _, ";", ⟨" ", "", " ", _, "", blank_space, blank_empty, blank_space,
      ⟨_, _, spells_base J _, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, "", rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, blank_empty, rfl⟩,
      rfl, .inr ⟨"", rfl, blank_empty⟩⟩⟩
  simp [String.append_assoc]
  simp only [-String.reduceAppend, show ("; filter: " : String) = ";" ++ " filter: " from by decide, show (" blur(" : String) = " " ++ "blur(" from by decide,
    String.append_assoc]

/-- lib.transition.fly.css: a later call `css(t, u)` returns a CSS text of the two declarations of the
    clause: `transform` with the base transform before the translation, and `opacity`. -/
theorem fly_css (J : Js) (W : World) (n : Nat) (g : String → Val) (t u : Dbl) :
    ∃ c, transition J W "fly" n (.obj g) = some c ∧
      ∀ W', ∃ s, cssText J W' c [.num t, .num u] = some s ∧ Spells J (flyDecls J W n (eff "fly" g) t u) s := by
  have ho : eff "fly" g "opacity" = orDefault (g "opacity") (.num (litD 0 0)) := by rw [lit0]; rfl
  have hx : eff "fly" g "x" = orDefault (g "x") (.num (litD 0 0)) := by rw [lit0]; rfl
  have hy : eff "fly" g "y" = orDefault (g "y") (.num (litD 0 0)) := by rw [lit0]; rfl
  refine ⟨_, rfl, fun W' => ⟨_, rfl, ?_⟩⟩
  simp only [flyDecls, fadeTo, ho, hx, hy]
  rw [← lit1]
  generalize hA : splitCssUnit (orDefault (g "x") (.num (litD 0 0))) = A
  generalize hB : splitCssUnit (orDefault (g "y") (.num (litD 0 0))) = B
  show Spells J _ ("\n\t\t\ttransform: " ++
      toStr J (if toBool (.bool (seqV (.str (W.style n "transform")) (.str "none"))) then .str "" else .str (W.style n "transform")) ++
      " translate(" ++ J.toStr (((litD 1 0).sub t).mul (toNum J (splitCssUnit (orDefault (g "x") (.num (litD 0 0)))).1)) ++
      (splitCssUnit (orDefault (g "x") (.num (litD 0 0)))).2 ++ ", " ++
      J.toStr (((litD 1 0).sub t).mul (toNum J (splitCssUnit (orDefault (g "y") (.num (litD 0 0)))).1)) ++
      (splitCssUnit (orDefault (g "y") (.num (litD 0 0)))).2 ++ ");\n\t\t\topacity: " ++
      J.toStr ((opacityOf J W n).sub (((opacityOf J W n).mul
      ((litD 1 0).sub (toNum J (orDefault (g "opacity") (.num (litD 0 0)))))).mul u)))
  rw [base_val, hA, hB]
  refine ⟨_, _, ⟨"\n\t\t\t", "", " ", _, "", blank_nl, blank_empty, blank_space,
      ⟨_, _, spells_base J _, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, spells_comma J, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, "", rfl, rfl, rfl⟩,
        rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, blank_empty, rfl⟩, ?_,
    .inr ⟨_, rfl, _, "", ⟨"\n\t\t\t", "", " ", _, "", blank_nl, blank_empty, blank_space, ⟨_, "", rfl, rfl, rfl⟩, blank_empty, rfl⟩,
      rfl, .inl ⟨rfl, rfl⟩⟩⟩
  simp [String.append_assoc]
  simp only [-String.reduceAppend, show (" translate(" : String) = " " ++ "translate(" from by decide, show (");\n\t\t\topacity: " : String) = ")" ++ (";" ++ "\n\t\t\topacity: ") from by decide,
    String.append_assoc]

/-- lib.transition.scale.css: a later call `css(t, u)` returns a CSS text of the two declarations of the
    clause: `transform` with the base transform before the scaling, and `opacity`. -/
theorem scale_css (J : Js) (W : World) (n : Nat) (g : String → Val) (t : Val) (u : Dbl) :
    ∃ c, transition J W "scale" n (.obj g) = some c ∧
      ∀ W', ∃ s, cssText J W' c [t, .num u] = some s ∧ Spells J (scaleDecls J W n (eff "scale" g) u) s := by
  have ho : eff "scale" g "opacity" = orDefault (g "opacity") (.num (litD 0 0)) := by rw [lit0]; rfl
  have hs : eff "scale" g "start" = orDefault (g "start") (.num (litD 0 0)) := by rw [lit0]; rfl
  refine ⟨_, rfl, fun W' => ⟨_, rfl, ?_⟩⟩
  simp only [scaleDecls, fadeTo, ho, hs]
  rw [← lit1]
  show Spells J _ ("\n\t\t\ttransform: " ++
      toStr J (if toBool (.bool (seqV (.str (W.style n "transform")) (.str "none"))) then .str "" else .str (W.style n "transform")) ++
      " scale(" ++ J.toStr ((litD 1 0).sub (((litD 1 0).sub (toNum J (orDefault (g "start") (.num (litD 0 0))))).mul u)) ++
      ");\n\t\t\topacity: " ++
      J.toStr ((opacityOf J W n).sub (((opacityOf J W n).mul
      ((litD 1 0).sub (toNum J (orDefault (g "opacity") (.num (litD 0 0)))))).mul u)) ++ "\n\t\t")
  rw [base_val]
  refine ⟨_, _, ⟨"\n\t\t\t", "", " ", _, "", blank_nl, blank_empty, blank_space,
      ⟨_, _, spells_base J _, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, "", rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, blank_empty, rfl⟩, ?_,
    .inr ⟨_, rfl, _, "", ⟨"\n\t\t\t", "", " ", _, "\n\t\t", blank_nl, blank_empty, blank_space, ⟨_, "", rfl, rfl, rfl⟩, by unfold Blank; decide, rfl⟩,
      rfl, .inl ⟨rfl, rfl⟩⟩⟩
  simp [String.append_assoc]
  simp only [-String.reduceAppend, show (" scale(" : String) = " " ++ "scale(" from by decide, show (");\n\t\t\topacity: " : String) = ")" ++ (";" ++ "\n\t\t\topacity: ") from by decide,
    String.append_assoc]

/-! ### Lengths -/

/-- A length parameter as the requirement names it: the value, its Number and its unit. A Number is
    in pixels; a String is a numeral with a unit, or without one (pixels), in optional white space.
    (lib.transition.css-unit) -/
inductive Length : Val → Dbl → String → Prop where
  | number (d : Dbl) : Length (.num d) d "px"
  | withUnit (w1 w2 : List Char) (N : Numeral) (u : List Char) : N.Wf → IsUnit u → u ≠ [] →
      (∀ c ∈ w1, isWs c = true) → (∀ c ∈ w2, isWs c = true) →
      Length (.str (lengthText w1 w2 N u)) N.value (String.ofList u)
  | alone (w1 w2 : List Char) (N : Numeral) : N.Wf →
      (∀ c ∈ w1, isWs c = true) → (∀ c ∈ w2, isWs c = true) →
      Length (.str (lengthText w1 w2 N [])) N.value "px"

theorem Length.split {v : Val} {d : Dbl} {u : String} (h : Length v d u) : splitCssUnit v = (.num d, u) := by
  cases h with
  | number => rfl
  | withUnit w1 w2 N u hN hu hne h1 h2 => rw [split_unit.2 w1 w2 N u hN hu h1 h2]; simp [hne]
  | alone w1 w2 N hN h1 h2 =>
    rw [split_unit.2 w1 w2 N [] hN ⟨by simp, by simp⟩ h1 h2]; simp

/-- A length given as a parameter is the value that the function uses. (lib.transition.css-unit) -/
theorem Length.eff {g : String → Val} {k : String} {d : Dbl} {v : String} (h : Length (g k) d v) (f : String) :
    Length (eff f g k) d v := by
  have e : Pkg21StdlibMotion03.eff f g k = g k := by
    unfold Pkg21StdlibMotion03.eff
    generalize getP (specDefaults f) k = z
    revert h
    cases g k <;> intro h <;> first | rfl | cases h
  rw [e]; exact h

/-- lib.transition.css-unit: for all lengths of the requirement as `x` and `y` of `fly` or as
    `amount` of `blur`, the declaration that `css` returns has the Number of the length, multiplied by
    `1 - t` or `u`, with the unit of the length, which is `px` for a Number and for a String without a
    unit. The lengths are those after the defaults (`eff`), so one of `x` and `y` may be left out; for a
    given length, see `Length.eff`. -/
theorem css_unit (J : Js) (W : World) (n : Nat) (g : String → Val) (t u : Dbl) :
    (∀ dx ux dy uy, Length (eff "fly" g "x") dx ux → Length (eff "fly" g "y") dy uy →
      ∃ c, transition J W "fly" n (.obj g) = some c ∧ ∀ W', ∃ s, cssText J W' c [.num t, .num u] = some s ∧
        Spells J [("transform", [.base (baseOf (W.style n "transform")), .text "translate(",
            .num (((Dbl.num 1).sub t).mul dx), .text ux, .comma, .num (((Dbl.num 1).sub t).mul dy), .text uy, .text ")"]),
          ("opacity", [.num (fadeTo J (opacityOf J W n) (eff "fly" g "opacity") u)])] s) ∧
    (∀ d v, Length (eff "blur" g "amount") d v →
      ∃ c, transition J W "blur" n (.obj g) = some c ∧ ∀ W', ∃ s, cssText J W' c [.num t, .num u] = some s ∧
        Spells J [("opacity", [.num (fadeTo J (opacityOf J W n) (eff "blur" g "opacity") u)]),
          ("filter", [.base (baseOf (W.style n "filter")), .text "blur(", .num (u.mul d), .text v, .text ")"])] s) := by
  refine ⟨fun dx ux dy uy h1 h2 => ?_, fun d v h => ?_⟩
  · have := fly_css J W n g t u
    simp only [flyDecls, h1.split, h2.split] at this
    exact this
  · have := blur_css J W n g (.num t) u
    simp only [blurDecls, h.split] at this
    exact this

end Pkg21StdlibMotion03
end SvelteRender
