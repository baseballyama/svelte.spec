/-
  Annex D.1, package 21-stdlib-motion-14: the life of an attachment `fromAction(action, fn)`
  (sec-fromaction): what its events are, from the creation of its effect to its destruction, for every
  page and every sequence of operations.

  Nothing is assumed here about the functions, the deriveds or the operations.
-/
import SvelteReactivity.Pkg21StdlibMotion14

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg21StdlibMotion14

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06

variable {V X R : Type}

/-! ### The events of the attachment -/

/-- Whether an event is one of an attachment: its creation, its destruction, or a call of `fn`, `action`,
  `update` or `destroy` and its end. -/
def CEv.own : CEv V X → Bool
  | .inner _ => false
  | .expr _ => false
  | _ => true

/-- The events of the attachments of a page. -/
def own (l : List (CEv V X)) : List (CEv V X) := l.filter CEv.own

theorem own_append (a b : List (CEv V X)) : own (a ++ b) = own a ++ own b := List.filter_append ..

theorem own_inner (l : List (Ev V X)) : own (l.map .inner) = [] := by
  unfold own; rw [List.filter_eq_nil_iff]; intro e he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  simp [CEv.own]

@[simp] theorem own_on (w : W V X R) (m : Mem V X R) : own (w.on m).log = own w.log := by
  simp [W.on, own_append, own_inner]

theorem own_push (w : W V X R) (e : CEv V X) : own (w.push e).log = own w.log ++ (if e.own then [e] else []) := by
  unfold W.push; rw [own_append]; congr 1; cases h : e.own <;> simp [own, h]

@[simp] theorem own_bring (w : W V X R) (d : DS V X R) : own (w.bring d).log = own w.log := rfl
@[simp] theorem own_tick (w : W V X R) : own w.tick.log = own w.log := rfl
@[simp] theorem own_raise (w : W V X R) (x : X) : own (w.raise x).log = own w.log := rfl

variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (E : Env V X)

/-- Untracked code records nothing, and an exception is the completion of the code, not a state of the
  memory. -/
theorem exec_free (h : Host V X) (tr act : Bool) : ∀ (c : Code V X) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (m : Mem V X R),
    (exec g h tr act c acc ks m).m.exc = m.exc ∧ (tr = false → (exec g h tr act c acc ks m).acc = acc) := by
  intro c
  induction c with
  | ret | payload | fn | throw => intro acc ks m; exact ⟨rfl, fun _ => rfl⟩
  | get t k ih =>
    intro acc ks m; rw [exec]
    refine ⟨(ih _ _ _ _).1, fun h => ?_⟩
    rw [(ih _ _ _ _).2 h, h]; rfl
  | peek t k ih => intro acc ks m; rw [exec]; exact ih _ _ _ _
  | set i v k ih => intro acc ks m; rw [exec]; exact ih _ _ _
  | effect b k _ ih =>
    intro acc ks m; rw [exec]; split
    · exact ih _ _ _
    · exact ⟨rfl, fun _ => rfl⟩
  | tracking k ih => intro acc ks m; rw [exec]; exact ih _ _ _ _
  | print t k ih => intro acc ks m; rw [exec]; exact ih _ _ _

/-! ### The grammar of a life -/

/-- The events of a call of `fn` that returns `v`; none for the default function of step 1. -/
def fnRet (fn : Option V) (v : V) : List (CEv V X) :=
  match fn with
  | some c => [.call .fn c E.h.undef [], .ret .fn v]
  | none => []

/-- `v` is a value of `fn()`: any value, but undefined without `fn` (step 1 of sec-fromaction). -/
def Env.Arg (E : Env V X) (fn : Option V) (v : V) : Prop := fn = none → v = E.h.undef

/-- The events of the application of `fromAction(a, fn)` to the element (step 2 of sec-fromaction): `fn` is
  called, then `a` with the element and the value `v` of `fn()`; when `a` returns an `r` with a truthy
  `update`, `fn` is called once more. The indices: the `update` of the render effect and the registered
  `destroy`. An exception of one of the calls ends the application. -/
inductive Applied (a : V) (fn : Option V) : Option V → Option V → List (CEv V X) → Prop where
  | fnThrows (c x) (h : fn = some c) : Applied a fn none none [.call .fn c E.h.undef [], .threw .fn x]
  | throws (v x) (hv : E.Arg fn v) :
      Applied a fn none none (fnRet E fn v ++ [.call .action a E.h.undef [E.el, v], .threw .action x])
  | plain (v r) (hv : E.Arg fn v) (hu : E.method E.updateOf r = none) :
      Applied a fn none (E.method E.destroyOf r) (fnRet E fn v ++ [.call .action a E.h.undef [E.el, v], .ret .action r])
  | update (v r u v') (hv : E.Arg fn v) (hu : E.method E.updateOf r = some u) :
      Applied a fn (some u) (E.method E.destroyOf r)
        (fnRet E fn v ++ [.call .action a E.h.undef [E.el, v], .ret .action r] ++ fnRet E fn v')
  | updateThrows (v r u c x) (hv : E.Arg fn v) (hu : E.method E.updateOf r = some u) (h : fn = some c) :
      Applied a fn none none
        (fnRet E fn v ++ [.call .action a E.h.undef [E.el, v], .ret .action r] ++ [.call .fn c E.h.undef [], .threw .fn x])

/-- One later run of the render effect with the function `u` (step 2.d.ii of sec-fromaction): `fn` is
  called, and then `u` with the value of `fn()` as the only argument and undefined as this value, unless `fn`
  threw. -/
inductive Rerun (fn : Option V) (u : V) : List (CEv V X) → Prop where
  | ok (v r) (hv : E.Arg fn v) : Rerun fn u (fnRet E fn v ++ [.call .update u E.h.undef [v], .ret .update r])
  | fnThrows (c x) (h : fn = some c) : Rerun fn u [.call .fn c E.h.undef [], .threw .fn x]
  | throws (v x) (hv : E.Arg fn v) : Rerun fn u (fnRet E fn v ++ [.call .update u E.h.undef [v], .threw .update x])

/-- Any number of later runs; none if there is no render effect. -/
inductive Reruns (fn : Option V) : Option V → List (CEv V X) → Prop where
  | nil (u) : Reruns fn u []
  | snoc {u l r} (hl : Reruns fn (some u) l) (hr : Rerun E fn u r) : Reruns fn (some u) (l ++ r)

/-- The events of an attachment `f` whose effect exists, in the state `k`: its creation and, once it has
  run, its application and the later runs of its render effect. No signal is a dependency of the effect
  that called the action. For an attachment that is not from `fromAction`, only the creation is an event. -/
def Alive (f : V) : Kid V X → List (CEv V X) → Prop
  | .plain _, l => E.conv f = none ∧ l = [.new f]
  | .conv a fn none, l => (∃ c, E.conv f = some (a, c) ∧ fn = E.thunk c) ∧ l = [.new f]
  | .conv a fn (some ap), l => (∃ c, E.conv f = some (a, c) ∧ fn = E.thunk c) ∧ ap.deps = [] ∧
      ∃ l1 l2, l = .new f :: (l1 ++ l2) ∧ Applied E a fn (ap.upd.map Upd.f) ap.destroy l1 ∧ Reruns E fn (ap.upd.map Upd.f) l2

/-- The function registered in step 2.e of sec-fromaction. -/
def Kid.destroy : Kid V X → Option V
  | .conv _ _ (some ap) => ap.destroy
  | _ => none

/-- The events of the destruction of the effect of an attachment: one call of the registered function `d`,
  if any, without arguments (step 2.e). -/
def Ending (d : Option V) (t : List (CEv V X)) : Prop :=
  match d with
  | some d => (∃ v, t = [.call .destroy d E.tdThis [], .ret .destroy v, .gone]) ∨
      ∃ x, t = [.call .destroy d E.tdThis [], .threw .destroy x, .gone]
  | none => t = [.gone]

/-- The events of an attachment whose effect has been destroyed. -/
def Ended (l : List (CEv V X)) : Prop := ∃ f k l0 t, Alive E f k l0 ∧ Ending E k.destroy t ∧ l = l0 ++ t

/-- The events of a page: the lives of the attachments that have been cleaned up, one after the other,
  and that of the current one, if any. -/
def Hist (t : Tag V X) (l : List (CEv V X)) : Prop :=
  ∃ ls : List (List (CEv V X)), (∀ x ∈ ls, Ended E x) ∧
    match t.kid with
    | none => l = ls.flatten
    | some k => ∃ x, Alive E t.cur k x ∧ l = ls.flatten ++ x

/-! ### The calls -/

theorem callR_spec (tr act : Bool) (r : Role) (f this : V) (args : List V) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (w : W V X R) :
    (callR g E tr act r f this args acc ks w).w.m.exc = w.m.exc ∧
    (tr = false → (callR g E tr act r f this args acc ks w).acc = acc) ∧
    ((∃ v, (callR g E tr act r f this args acc ks w).res = .ok v ∧
        own (callR g E tr act r f this args acc ks w).w.log = own w.log ++ [.call r f this args, .ret r v]) ∨
     (∃ x, (callR g E tr act r f this args acc ks w).res = .error x ∧
        own (callR g E tr act r f this args acc ks w).w.log = own w.log ++ [.call r f this args, .threw r x])) := by
  have k := exec_free g E.h tr act (E.call f this args) acc ks (w.push (.call r f this args)).off
  unfold callR
  dsimp only
  split
  · rename_i v hv
    refine ⟨k.1, k.2, Or.inl ⟨v, rfl, ?_⟩⟩
    rw [own_push, own_on, own_push]; simp [CEv.own]
  · rename_i x hx
    refine ⟨k.1, k.2, Or.inr ⟨x, rfl, ?_⟩⟩
    rw [own_push, own_on, own_push]; simp [CEv.own]

theorem callFn_spec (tr : Bool) (fn : Option V) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (w : W V X R) :
    (callFn g E tr fn acc ks w).w.m.exc = w.m.exc ∧
    (tr = false → (callFn g E tr fn acc ks w).acc = acc) ∧
    ((∃ v, (callFn g E tr fn acc ks w).res = .ok v ∧ E.Arg fn v ∧
        own (callFn g E tr fn acc ks w).w.log = own w.log ++ fnRet E fn v) ∨
     (∃ c x, fn = some c ∧ (callFn g E tr fn acc ks w).res = .error x ∧
        own (callFn g E tr fn acc ks w).w.log = own w.log ++ [.call .fn c E.h.undef [], .threw .fn x])) := by
  cases fn with
  | none => exact ⟨rfl, fun _ => rfl, Or.inl ⟨_, rfl, fun _ => rfl, by simp [callFn, fnRet]⟩⟩
  | some c =>
    obtain ⟨h1, h2, h3⟩ := callR_spec g E tr true .fn c E.h.undef [] acc ks w
    refine ⟨h1, h2, ?_⟩
    rcases h3 with ⟨v, h3, h4⟩ | ⟨x, h3, h4⟩
    · exact Or.inl ⟨v, h3, (by intro hc; cases hc), h4⟩
    · exact Or.inr ⟨c, x, rfl, h3, h4⟩

/-- The application: its events, the dependencies of the effect, and when it throws. -/
theorem apply_spec (a : V) (fn : Option V) (w : W V X R) :
    (apply g E a fn w).1.deps = [] ∧
    ∃ l, own (apply g E a fn w).2.log = own w.log ++ l ∧
      Applied E a fn ((apply g E a fn w).1.upd.map Upd.f) (apply g E a fn w).1.destroy l ∧
      ((∀ r x, .threw r x ∉ l) → (apply g E a fn w).2.m.exc = w.m.exc) ∧
      ((apply g E a fn w).2.m.exc = none → ∀ r x, .threw r x ∉ l) := by
  have hret : ∀ (fn : Option V) (v : V) r x, (.threw r x : CEv V X) ∉ fnRet E fn v := by
    intro fn v r x; cases fn <;> simp [fnRet]
  unfold apply
  dsimp only
  obtain ⟨p1, p2, p3⟩ := callFn_spec g E false fn [] [] w.tick
  rcases p3 with ⟨v, p3, p4, p5⟩ | ⟨c, x, p3, p4, p5⟩
  · simp only [p3]
    obtain ⟨c1, c2, c3⟩ := callR_spec g E false true .action a E.h.undef [E.el, v] (callFn g E false fn [] [] w.tick).acc
      (callFn g E false fn [] [] w.tick).kids (callFn g E false fn [] [] w.tick).w
    have hd := (c2 rfl).trans (p2 rfl)
    rcases c3 with ⟨r, c3, c4⟩ | ⟨x, c3, c4⟩
    · simp only [c3]
      cases hu : E.method E.updateOf r with
      | none =>
        refine ⟨hd, _, by rw [c4, p5, own_tick, List.append_assoc], .plain v r p4 hu, fun _ => c1.trans p1, fun _ r x => ?_⟩
        simp [hret]
      | some u =>
        dsimp only
        obtain ⟨q1, q2, q3⟩ := callFn_spec g E true fn [] [] (callR g E false true .action a E.h.undef [E.el, v] (callFn g E false fn [] [] w.tick).acc
          (callFn g E false fn [] [] w.tick).kids (callFn g E false fn [] [] w.tick).w).w
        rcases q3 with ⟨v', q3, q4, q5⟩ | ⟨c, x, q3, q4, q5⟩
        · simp only [q3]
          refine ⟨hd, _, by rw [q5, c4, p5, own_tick]; simp only [List.append_assoc]; rfl, ?_, fun _ => (q1.trans c1).trans p1, fun _ r x => ?_⟩
          · have := Applied.update (E := E) (a := a) (fn := fn) v r u v' p4 hu
            simpa using this
          · simp [hret]
        · simp only [q4]
          refine ⟨hd, _, by rw [own_raise, q5, c4, p5, own_tick]; simp only [List.append_assoc]; rfl, ?_, fun h => ?_, fun h => ?_⟩
          · have := Applied.updateThrows (E := E) (a := a) (fn := fn) v r u c x p4 hu q3
            simpa using this
          · exact absurd (by simp) (h .fn x)
          · simp [W.raise, Mem.raise] at h
    · simp only [c3]
      refine ⟨hd, _, by rw [own_raise, c4, p5, own_tick, List.append_assoc], .throws v x p4, fun h => ?_, fun h => ?_⟩
      · exact absurd (by simp) (h .action x)
      · simp [W.raise, Mem.raise] at h
  · simp only [p4]
    refine ⟨p2 rfl, _, by rw [own_raise, p5, own_tick], .fnThrows c x p3, fun h => ?_, fun h => ?_⟩
    · exact absurd (by simp) (h .fn x)
    · simp [W.raise, Mem.raise] at h

/-- A later run of the render effect: its events. -/
theorem rerun_spec (fn : Option V) (u : Upd V X) (w : W V X R) :
    (rerun g E fn u w).1.f = u.f ∧ ∃ l, own (rerun g E fn u w).2.log = own w.log ++ l ∧ Rerun E fn u.f l := by
  unfold rerun
  dsimp only
  obtain ⟨p1, p2, p3⟩ := callFn_spec g E true fn [] [] (w.on (killL g E.h u.kids w.off)).tick
  rcases p3 with ⟨v, p3, p4, p5⟩ | ⟨c, x, p3, p4, p5⟩
  · simp only [p3]
    obtain ⟨c1, c2, c3⟩ := callR_spec g E true true .update u.f E.h.undef [v] (callFn g E true fn [] [] (w.on (killL g E.h u.kids w.off)).tick).acc
      (callFn g E true fn [] [] (w.on (killL g E.h u.kids w.off)).tick).kids (callFn g E true fn [] [] (w.on (killL g E.h u.kids w.off)).tick).w
    rcases c3 with ⟨r, c3, c4⟩ | ⟨x, c3, c4⟩
    · simp only [c3]
      exact ⟨trivial, _, by rw [c4, p5, own_tick, own_on, List.append_assoc], .ok v r p4⟩
    · simp only [c3]
      exact ⟨trivial, _, by rw [own_raise, c4, p5, own_tick, own_on, List.append_assoc], .throws v x p4⟩
  · simp only [p4]
    exact ⟨trivial, _, by rw [own_raise, p5, own_tick, own_on], .fnThrows c x p3⟩

@[simp] theorem own_killSubs (ap : Ap V X) (w : W V X R) : own (killSubs g E ap w).log = own w.log := by
  unfold killSubs; cases ap.upd <;> simp

/-- **The destruction calls `destroy` once**, if it was registered, and nothing else. -/
theorem killKid_spec (k : Kid V X) (w : W V X R) :
    ∃ t, own (killKid g E k w).log = own w.log ++ t ∧ Ending E k.destroy t := by
  have hg : (if (CEv.gone : CEv V X).own = true then [.gone] else []) = [(.gone : CEv V X)] := rfl
  unfold killKid
  rw [own_push, hg]
  match k with
  | .plain e => exact ⟨_, by rw [own_on], rfl⟩
  | .conv _ _ none => exact ⟨_, rfl, rfl⟩
  | .conv _ _ (some ap) =>
    dsimp only
    unfold killAp
    cases hd : ap.destroy with
    | none =>
      refine ⟨[.gone], by dsimp only; rw [own_killSubs], ?_⟩
      simp only [Kid.destroy, hd, Ending]
    | some d =>
      dsimp only
      obtain ⟨_, _, c3⟩ := callR_spec g E false false .destroy d E.tdThis [] [] [] (killSubs g E ap w)
      simp only [Kid.destroy, hd, Ending]
      rcases c3 with ⟨v, _, c4⟩ | ⟨x, _, c4⟩
      · exact ⟨_, by rw [c4, own_killSubs, List.append_assoc]; rfl, Or.inl ⟨v, rfl⟩⟩
      · exact ⟨_, by rw [c4, own_killSubs, List.append_assoc]; rfl, Or.inr ⟨x, rfl⟩⟩

/-- The effects below an attachment that does not run have no event of it. -/
theorem visitAp_spec (ap : Ap V X) (w : W V X R) :
    own (visitAp g E ap w).2.log = own w.log ∧ (visitAp g E ap w).1.deps = ap.deps ∧
    (visitAp g E ap w).1.upd.map (fun u => (u.f, u.deps)) = ap.upd.map (fun u => (u.f, u.deps)) ∧
    (visitAp g E ap w).1.destroy = ap.destroy := by
  unfold visitAp
  dsimp only
  cases hu : ap.upd <;> simp [hu]

/-! ### Every step keeps the history -/

variable {E}

/-- The events of the current attachment go on. -/
theorem Hist.grow {t t' : Tag V X} {k k' : Kid V X} {l r : List (CEv V X)} (hh : Hist E t l) (hk : t.kid = some k)
    (hk' : t'.kid = some k') (hc : ∀ x, Alive E t.cur k x → Alive E t'.cur k' (x ++ r)) : Hist E t' (l ++ r) := by
  obtain ⟨ls, h1, h2⟩ := hh
  rw [hk] at h2
  obtain ⟨x, h2, h3⟩ := h2
  refine ⟨ls, h1, ?_⟩
  rw [hk']
  exact ⟨_, hc x h2, by rw [h3, List.append_assoc]⟩

/-- The effect of the current attachment is destroyed. -/
theorem Hist.close {t t' : Tag V X} {k : Kid V X} {l r : List (CEv V X)} (hh : Hist E t l) (hk : t.kid = some k)
    (hr : Ending E k.destroy r) (hk' : t'.kid = none) : Hist E t' (l ++ r) := by
  obtain ⟨ls, h1, h2⟩ := hh
  rw [hk] at h2
  obtain ⟨x, h2, h3⟩ := h2
  refine ⟨ls ++ [x ++ r], ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h1 y hy
    · rw [List.mem_singleton.mp hy]; exact ⟨_, _, _, _, h2, hr, rfl⟩
  · rw [hk', h3]; simp

/-- An attachment is created. -/
theorem Hist.create {t t' : Tag V X} {k : Kid V X} {l r : List (CEv V X)} (hh : Hist E t l) (hk : t.kid = none)
    (hk' : t'.kid = some k) (hr : Alive E t'.cur k r) : Hist E t' (l ++ r) := by
  obtain ⟨ls, h1, h2⟩ := hh
  rw [hk] at h2
  subst h2
  refine ⟨ls, h1, ?_⟩
  rw [hk']
  exact ⟨r, hr, rfl⟩

theorem Hist.same {t t' : Tag V X} {l : List (CEv V X)} (hh : Hist E t l) (hk : t'.kid = t.kid) (hc : t'.cur = t.cur) : Hist E t' l := by
  obtain ⟨ls, h1, h2⟩ := hh
  exact ⟨ls, h1, by rw [hk, hc]; exact h2⟩

variable (E)

/-- What a run of the block effect does (step 3 of sec-applyattachment). Its events are an evaluation; if the
  value is not strictly equal to the current one, the destruction of the effect of the attachment, if
  any, and the creation of one for a truthy value. -/
theorem evalTag_spec (e : Code V X) (t : Tag V X) (w : W V X R) :
    ((∃ x, (evalTag g E e t w).2.m.exc = some x) ∧ own (evalTag g E e t w).2.log = own w.log ∧
      (evalTag g E e t w).1.kid = t.kid ∧ (evalTag g E e t w).1.cur = t.cur) ∨
    ∃ f, .expr f ∈ (evalTag g E e t w).2.log ∧
      ((E.h.strictEq f t.cur = true ∧ own (evalTag g E e t w).2.log = own w.log ∧
          (evalTag g E e t w).1.kid = t.kid ∧ (evalTag g E e t w).1.cur = t.cur) ∨
       (E.h.strictEq f t.cur = false ∧ (evalTag g E e t w).1.cur = f ∧
        ∃ c, (∀ k, t.kid = some k → Ending E k.destroy c) ∧ (t.kid = none → c = []) ∧
          ((E.h.truthy f = false ∧ (evalTag g E e t w).1.kid = none ∧ own (evalTag g E e t w).2.log = own w.log ++ c) ∨
           (E.h.truthy f = true ∧ ∃ k, (evalTag g E e t w).1.kid = some k ∧ Alive E f k [.new f] ∧
              own (evalTag g E e t w).2.log = own w.log ++ (c ++ [.new f]))))) := by
  have hmem : ∀ (k : Kid V X) (v : W V X R) (ev : CEv V X), ev ∈ v.log → ev ∈ (killKid g E k v).log := by
    have hR : ∀ tr act r f this args acc ks (v : W V X R) (ev : CEv V X), ev ∈ v.log → ev ∈ (callR g E tr act r f this args acc ks v).w.log := by
      intro tr act r f this args acc ks v ev hv
      unfold callR
      dsimp only
      split <;> simp [W.push, W.on, hv]
    intro k v ev hv
    unfold killKid
    have : ev ∈ (match k with
      | .plain e => v.on (kill g E.h e v.off)
      | .conv _ _ (some ap) => killAp g E ap v
      | .conv _ _ none => v : W V X R).log := by
      match k with
      | .plain e => simp [W.on, hv]
      | .conv _ _ none => exact hv
      | .conv _ _ (some ap) =>
        show ev ∈ (killAp g E ap v).log
        have h2 : ev ∈ (killSubs g E ap v).log := by
          unfold killSubs; cases ap.upd <;> simp [W.on, hv]
        unfold killAp
        cases ap.destroy with
        | none => exact h2
        | some d => exact hR _ _ _ _ _ _ _ _ _ _ h2
    exact List.mem_append_left _ this
  unfold evalTag
  dsimp only
  split
  · rename_i x hx
    exact Or.inl ⟨⟨x, rfl⟩, by rw [own_raise, own_on], rfl, rfl⟩
  · rename_i f hf
    refine Or.inr ⟨f, ?_⟩
    have hw1 : own ((w.on (exec g E.h true false e [] [] w.tick.off).m).push (.expr f)).log = own w.log := by
      rw [own_push, own_on]; simp [CEv.own]
    have hw2 : .expr f ∈ ((w.on (exec g E.h true false e [] [] w.tick.off).m).push (.expr f)).log := by simp [W.push]
    generalize (w.on (exec g E.h true false e [] [] w.tick.off).m).push (.expr f) = w2 at hw1 hw2 ⊢
    by_cases hs : E.h.strictEq f t.cur = true
    · rw [ite_eq_left hs]
      exact ⟨hw2, Or.inl ⟨hs, hw1, rfl, rfl⟩⟩
    · rw [ite_eq_right hs]
      have hs' : E.h.strictEq f t.cur = false := by simpa using hs
      obtain ⟨c, hc1, hc2, hc3, hc4⟩ : ∃ c, own (killOpt g E t.kid w2).log = own w.log ++ c ∧
          (∀ k, t.kid = some k → Ending E k.destroy c) ∧ (t.kid = none → c = []) ∧
          .expr f ∈ (killOpt g E t.kid w2).log := by
        cases hk : t.kid with
        | none => exact ⟨[], by simp [hw1, killOpt], fun k h => (by cases h), fun _ => rfl, hw2⟩
        | some k =>
          obtain ⟨c, h1, h2⟩ := killKid_spec g E k w2
          exact ⟨c, by unfold killOpt; dsimp only; rw [h1, hw1], fun k' h => (by cases h; exact h2), fun h => (by cases h), hmem k w2 _ hw2⟩
      generalize (killOpt g E t.kid w2) = w3 at hc1 hc4 ⊢
      by_cases ht : E.h.truthy f = true
      · rw [ite_eq_left ht]
        unfold newKid
        cases hcv : E.conv f with
        | none =>
          refine ⟨by simp [W.push, hc4], Or.inr ⟨hs', rfl, c, hc2, hc3, Or.inr ⟨ht, _, rfl, ⟨hcv, rfl⟩, ?_⟩⟩⟩
          rw [own_push]; simp only [CEv.own, ite_true]; rw [← List.append_assoc, ← hc1]
        | some q =>
          obtain ⟨a, fn⟩ := q
          refine ⟨by simp [W.push, hc4], Or.inr ⟨hs', rfl, c, hc2, hc3, Or.inr ⟨ht, _, rfl, ⟨⟨fn, hcv, rfl⟩, rfl⟩, ?_⟩⟩⟩
          rw [own_push]; simp only [CEv.own, ite_true]; rw [← List.append_assoc, ← hc1]
      · rw [ite_eq_right ht]
        exact ⟨hc4, Or.inr ⟨hs', rfl, c, hc2, hc3, Or.inl ⟨by simpa using ht, rfl, hc1⟩⟩⟩

theorem evalTag_hist (e : Code V X) (t : Tag V X) (w : W V X R) (hh : Hist E t (own w.log)) :
    Hist E (evalTag g E e t w).1 (own (evalTag g E e t w).2.log) := by
  rcases evalTag_spec g E e t w with ⟨_, h1, h2, h3⟩ | ⟨f, _, ⟨_, h1, h2, h3⟩ | ⟨_, hcur, c, h1, h2, h3⟩⟩
  · rw [h1]; exact hh.same h2 h3
  · rw [h1]; exact hh.same h2 h3
  · -- the page after the destruction
    have hm : Hist E { t with kid := none } (own w.log ++ c) := by
      cases hk : t.kid with
      | none => rw [h2 hk, List.append_nil]; exact hh.same hk.symm rfl
      | some k => exact hh.close hk (h1 k hk) rfl
    rcases h3 with ⟨_, h4, h5⟩ | ⟨_, k, h4, h5, h6⟩
    · rw [h5]
      obtain ⟨ls, k1, k2⟩ := hm
      exact ⟨ls, k1, by rw [h4]; exact k2⟩
    · rw [h6, ← List.append_assoc]
      exact hm.create rfl h4 (by rw [hcur]; exact h5)

theorem stepA_hist (e : Code V X) (t : Tag V X) (w : W V X R) (hh : Hist E t (own w.log)) :
    Hist E (stepA g E e t w).1 (own (stepA g E e t w).2.log) := by
  unfold stepA
  split
  · exact hh
  · split
    · exact evalTag_hist g E e t w hh
    · dsimp only; split
      · exact evalTag_hist g E e t _ hh
      · exact hh

theorem stepB_hist (t : Tag V X) (w : W V X R) (hh : Hist E t (own w.log)) :
    Hist E (stepB g E t w).1 (own (stepB g E t w).2.log) := by
  unfold stepB
  split
  · exact hh
  · split
    · rename_i a fn ap hk
      split
      · rename_i u hu
        dsimp only
        split
        · obtain ⟨h1, r, h2, h3⟩ := rerun_spec g E fn u (w.bring (stale g u.deps w.m.ds).2)
          rw [h2, own_bring]
          refine hh.grow hk rfl (fun x hx => ?_)
          obtain ⟨k1, k2, l1, l2, k3, k4, k5⟩ := hx
          rw [hu] at k4 k5
          refine ⟨k1, k2, l1, l2 ++ r, by rw [k3]; simp, ?_, ?_⟩
          · simp only [Option.map_some, h1]; exact k4
          · simp only [Option.map_some, h1]; exact .snoc k5 h3
        · exact hh
      · exact hh
    · exact hh

/-- The dependencies of the effect that called the action are none (step 2.a of sec-fromaction). -/
theorem Hist.nodeps {t : Tag V X} {l : List (CEv V X)} (hh : Hist E t l) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : t.kid = some (.conv a fn (some ap))) : ap.deps = [] := by
  obtain ⟨_, _, h⟩ := hh
  rw [hk] at h
  obtain ⟨x, h, _⟩ := h
  exact h.2.1

theorem stepC_hist (t : Tag V X) (w : W V X R) (hh : Hist E t (own w.log)) :
    Hist E (stepC g E t w).1 (own (stepC g E t w).2.log) := by
  unfold stepC
  split
  · exact hh
  · split
    · rename_i a fn hk
      dsimp only
      obtain ⟨h1, l, h2, h3, _⟩ := apply_spec g E a fn w
      rw [h2]
      refine hh.grow hk rfl (fun x hx => ?_)
      obtain ⟨k1, k2⟩ := hx
      exact ⟨k1, h1, l, [], by rw [k2]; simp, h3, .nil _⟩
    · rename_i a fn ap hk
      have hd := hh.nodeps E hk
      have hst : stale g ap.deps w.m.ds = (false, w.m.ds) := by rw [hd]; rfl
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := visitAp_spec g E ap (w.bring w.m.ds)
      rw [h1, own_bring, ← List.append_nil (own w.log)]
      refine hh.grow hk rfl (fun x hx => ?_)
      obtain ⟨k1, k2, l1, l2, k3, k4, k5⟩ := hx
      have h3' : (visitAp g E ap (w.bring w.m.ds)).1.upd.map Upd.f = ap.upd.map Upd.f := by
        have := congrArg (Option.map Prod.fst) h3
        simpa [Option.map_map, Function.comp_def] using this
      refine ⟨k1, by rw [h2, hd], l1, l2, by rw [k3]; simp, by rw [h3', h4]; exact k4, by rw [h3']; exact k5⟩
    · rename_i e hk
      dsimp only
      rw [own_on, ← List.append_nil (own w.log)]
      exact hh.grow hk rfl (fun x hx => by rw [List.append_nil]; exact hx)
    · exact hh

theorem remove_hist (p : Page V X R) (hh : Hist E p.t (own p.w.log)) : Hist E (p.remove g E).t (own (p.remove g E).w.log) := by
  unfold Page.remove
  split
  · cases hk : p.t.kid with
    | none => exact hh.same hk.symm rfl
    | some k =>
      obtain ⟨c, h1, h2⟩ := killKid_spec g E k p.w
      show Hist E _ (own (killKid g E k p.w).log)
      rw [h1]
      exact hh.close hk h2 rfl
  · exact hh

theorem round_hist (p : Page V X R) (hh : Hist E p.t (own p.w.log)) : Hist E (p.round g E).t (own (p.round g E).w.log) :=
  stepC_hist g E _ _ (stepB_hist g E _ _ (stepA_hist g E _ _ _ hh))

theorem fail_hist (x : X) (p : Page V X R) (hh : Hist E p.t (own p.w.log)) : Hist E (p.fail g E x).t (own (p.fail g E x).w.log) := by
  unfold Page.fail
  dsimp only
  split
  · rw [own_push]; simp only [CEv.own, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact remove_hist g E _ hh
  · rw [own_push]; simp only [CEv.own, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact hh

theorem flush_hist : ∀ (n : Nat) (p : Page V X R), Hist E p.t (own p.w.log) →
    Hist E (p.flush g E n).1.t (own (p.flush g E n).1.w.log)
  | 0, _, hh => hh
  | n + 1, p, hh => by
    have r := round_hist g E p hh
    unfold Page.flush
    dsimp only
    split
    · exact fail_hist g E _ _ r
    · split
      · exact r
      · exact flush_hist n _ r

theorem step_hist (p : Page V X R) (o : Op V X) (hh : Hist E p.t (own p.w.log)) : Hist E (p.step g E o).t (own (p.step g E o).w.log) := by
  cases o with
  | handler c =>
    unfold Page.step
    dsimp only
    split
    · rw [own_push, own_on]; simp only [CEv.own, Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact hh
    · rw [own_on]; exact hh
  | flush n =>
    unfold Page.step
    dsimp only
    split
    · exact flush_hist g E n p hh
    · exact hh
  | remove => exact remove_hist g E p hh

theorem runOps_hist : ∀ (ops : List (Op V X)) (p : Page V X R), Hist E p.t (own p.w.log) →
    Hist E (p.runOps g E ops).t (own (p.runOps g E ops).w.log)
  | [], _, hh => hh
  | o :: ops, p, hh => runOps_hist ops _ (step_hist g E p o hh)

/-- **The events of the attachments of every page**: after the mount and any operations they are the lives of
  the attachments that have been cleaned up, one after the other, and that of the current one. -/
theorem history (vals : Nat → V) (e : Code V X) (b : Bool) (ops : List (Op V X)) :
    Hist E ((mount g E vals e b).runOps g E ops).t (own ((mount g E vals e b).runOps g E ops).w.log) := by
  apply runOps_hist
  have h0 : Hist E (blank (R := R) E vals e b).t (own (blank (R := R) E vals e b).w.log) := ⟨[], by simp, rfl⟩
  have h1 := stepA_hist g E e _ _ h0
  unfold mount
  dsimp only
  split
  · exact fail_hist g E _ _ h1
  · exact h1

end SvelteReactivity.Pkg21StdlibMotion14
