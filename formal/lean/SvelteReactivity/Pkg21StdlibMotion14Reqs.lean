/-
  Annex D.1, package 21-stdlib-motion-14: the requirements of `fromAction` (sec-fromaction).

  A page is the one that `mount` and any operations give (`Ready`, `ready`); the functions are arbitrary
  code, and the graph of deriveds is any acyclic one.
-/
import SvelteReactivity.Pkg21StdlibMotion14Flush

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg21StdlibMotion14

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (E : Env V X)

/-- Whether an event is a call of a function in the role `r`. -/
def CEv.calls (r : Role) : CEv V X → Bool
  | .call r' _ _ _ => r' == r
  | _ => false

/-- No event is a call in the role `r`. -/
def NoCall (r : Role) (l : List (CEv V X)) : Prop := ∀ e ∈ l, e.calls r = false

theorem NoCall.append {r : Role} {a b : List (CEv V X)} (h1 : NoCall r a) (h2 : NoCall r b) : NoCall r (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h1 e he
  · exact h2 e he

theorem fnRet_no {r : Role} (hr : r ≠ .fn) (fn : Option V) (v : V) : NoCall r (fnRet E fn v) := by
  intro e he
  cases fn with
  | none => cases he
  | some c =>
    simp only [fnRet, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases r <;> simp_all [CEv.calls]
    · rfl

/-- The later runs of the render effect call only `fn` and `update`. -/
theorem reruns_no {r : Role} (h1 : r ≠ .fn) (h2 : r ≠ .update) {fn u : Option V} {l : List (CEv V X)} (h : Reruns E fn u l) : NoCall r l := by
  induction h with
  | nil _ => intro e he; cases he
  | snoc _ hr ih =>
    refine ih.append ?_
    cases hr with
    | ok v r' _ => exact (fnRet_no E h1 _ v).append (by intro e he; cases r <;> simp at he <;> rcases he with rfl | rfl <;> simp_all [CEv.calls])
    | fnThrows c x _ => intro e he; cases r <;> simp at he <;> rcases he with rfl | rfl <;> simp_all [CEv.calls]
    | throws v x _ => exact (fnRet_no E h1 _ v).append (by intro e he; cases r <;> simp at he <;> rcases he with rfl | rfl <;> simp_all [CEv.calls])

/-- Without a render effect there are none. -/
theorem reruns_none {fn : Option V} {l : List (CEv V X)} (h : Reruns E fn none l) : l = [] := by cases h; rfl

/-- The destruction calls only the registered function. -/
theorem ending_no {r : Role} (h : r ≠ .destroy) {d : Option V} {t : List (CEv V X)} (ht : Ending E d t) : NoCall r t := by
  cases d with
  | none => cases ht; intro e he; cases he with | head => rfl | tail _ h => cases h
  | some d =>
    rcases ht with ⟨v, rfl⟩ | ⟨x, rfl⟩ <;> intro e he <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;> rcases he with rfl | rfl | rfl <;> cases r <;> simp_all [CEv.calls]

/-! ### The lives of a page -/

/-- The events of one attachment of a page: of the one that it has, or of one that was cleaned up. -/
def Lived (E : Env V X) (p : Page V X R) (f : V) (k : Kid V X) (l : List (CEv V X)) : Prop :=
  (p.t.kid = some k ∧ p.t.cur = f ∧ Alive E f k l) ∨ ∃ l0 t, Alive E f k l0 ∧ Ending E k.destroy t ∧ l = l0 ++ t

/-- **The events of the attachments of a page** are those of its attachments, one after the other. -/
theorem lives {p : Page V X R} (h : Hist E p.t (own p.w.log)) :
    ∃ ls : List (List (CEv V X)), own p.w.log = ls.flatten ∧ (∀ l ∈ ls, ∃ f k, Lived E p f k l) ∧
      ∀ k, p.t.kid = some k → ∃ ls' l, ls = ls' ++ [l] ∧ Alive E p.t.cur k l := by
  obtain ⟨ls, h1, h2⟩ := h
  have h1' : ∀ l ∈ ls, ∃ f k, Lived E p f k l := fun l hl => by
    obtain ⟨f, k, l0, t, a1, a2, a3⟩ := h1 l hl
    exact ⟨f, k, Or.inr ⟨l0, t, a1, a2, a3⟩⟩
  cases hk : p.t.kid with
  | none => rw [hk] at h2; exact ⟨ls, h2, h1', fun k h => by cases h⟩
  | some k =>
    rw [hk] at h2
    obtain ⟨x, h2, h3⟩ := h2
    refine ⟨ls ++ [x], by rw [h3]; simp, fun l hl => ?_, fun k' h => by cases h; exact ⟨ls, x, rfl, h2⟩⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact h1' l hl
    · rw [List.mem_singleton.mp hl]; exact ⟨_, k, Or.inl ⟨hk, rfl, h2⟩⟩

/-! ### lib.attachments.from-action.call -/

/-- The calls of one application: `fn`, if it was given, without arguments; and then the action `a`,
  exactly once, with undefined as this value and two arguments, the element and the value `v` of `fn()`, or
  undefined without `fn`. Or `fn` threw, and `a` is not called. -/
def CalledOnce (E : Env V X) (a : V) (fn : Option V) (l : List (CEv V X)) : Prop :=
  (∃ v rest, E.Arg fn v ∧ l = fnRet E fn v ++ .call .action a E.h.undef [E.el, v] :: rest ∧ NoCall .action rest) ∨
  ∃ c x rest, fn = some c ∧ l = .call .fn c E.h.undef [] :: .threw .fn x :: rest ∧ NoCall .action rest

theorem applied_once {a : V} {fn u d : Option V} {l : List (CEv V X)} (h : Applied E a fn u d l) : CalledOnce E a fn l := by
  have h0 : NoCall .action ([] : List (CEv V X)) := fun e he => by cases he
  cases h with
  | fnThrows c x h => exact Or.inr ⟨c, x, [], h, rfl, h0⟩
  | throws v x hv => exact Or.inl ⟨v, _, hv, rfl, by intro e he; simp at he; subst he; rfl⟩
  | plain v r hv _ => exact Or.inl ⟨v, _, hv, rfl, by intro e he; simp at he; subst he; rfl⟩
  | update v r u v' hv _ =>
    refine Or.inl ⟨v, .ret .action r :: fnRet E fn v', hv, by simp, ?_⟩
    exact NoCall.append (a := [.ret .action r]) (by intro e he; simp at he; subst he; rfl) (fnRet_no E (by simp) _ _)
  | updateThrows v r u c x hv _ h =>
    refine Or.inl ⟨v, [.ret .action r, .call .fn c E.h.undef [], .threw .fn x], hv, by simp, ?_⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl <;> rfl

theorem CalledOnce.more {a : V} {fn : Option V} {l t : List (CEv V X)} (h : CalledOnce E a fn l) (ht : NoCall .action t) : CalledOnce E a fn (l ++ t) := by
  rcases h with ⟨v, rest, h1, rfl, h3⟩ | ⟨c, x, rest, h1, rfl, h3⟩
  · exact Or.inl ⟨v, rest ++ t, h1, by simp, h3.append ht⟩
  · exact Or.inr ⟨c, x, rest ++ t, h1, by simp, h3.append ht⟩

/-- **lib.attachments.from-action.call.** For every page and every attachment `f = fromAction(a, c)` that it
  has or had: the events begin with the creation of its effect. If the effect has run (`ap` is given; a
  flush that throws nothing has run it, `flush_applied`), then in its whole life `a` was called exactly once,
  after `fn`, with the element and the value of `fn()` (`CalledOnce`), unless `fn` threw. If it has not run,
  because the element was removed or the expression changed before, there is no call at all. -/
theorem from_action_call {p : Page V X R} (h : Hist E p.t (own p.w.log)) :
    ∃ ls : List (List (CEv V X)), own p.w.log = ls.flatten ∧ ∀ l ∈ ls, ∃ f k, Lived E p f k l ∧ ∃ l', l = .new f :: l' ∧
      ∀ a c, E.conv f = some (a, c) →
        (∃ ap, k = .conv a (E.thunk c) (some ap) ∧ CalledOnce E a (E.thunk c) l') ∨
        (k = .conv a (E.thunk c) none ∧ (l' = [] ∨ l' = [.gone])) := by
  obtain ⟨ls, h1, h2, _⟩ := lives E h
  refine ⟨ls, h1, fun l hl => ?_⟩
  obtain ⟨f, k, hlv⟩ := h2 l hl
  refine ⟨f, k, hlv, ?_⟩
  have key : ∀ l0, Alive E f k l0 → ∃ l', l0 = .new f :: l' ∧ ∀ a c, E.conv f = some (a, c) →
      (∃ ap, k = .conv a (E.thunk c) (some ap) ∧ CalledOnce E a (E.thunk c) l') ∨ (k = .conv a (E.thunk c) none ∧ l' = []) := by
    intro l0 ha
    match k, ha with
    | .plain e, ⟨h3, h4⟩ => exact ⟨[], h4, fun a c hc => by rw [h3] at hc; cases hc⟩
    | .conv a fn none, ⟨⟨c, h3, h4⟩, h5⟩ =>
      exact ⟨[], h5, fun a' c' hc => by rw [h3] at hc; cases hc; rw [h4]; exact Or.inr ⟨rfl, rfl⟩⟩
    | .conv a fn (some ap), ⟨⟨c, h3, h4⟩, _, l1, l2, h5, h6, h7⟩ =>
      refine ⟨_, h5, fun a' c' hc => ?_⟩
      rw [h3] at hc
      cases hc
      subst h4
      exact Or.inl ⟨ap, rfl, (applied_once E h6).more E (reruns_no E (by simp) (by simp) h7)⟩
  rcases hlv with ⟨_, _, ha⟩ | ⟨l0, t, ha, ht, rfl⟩
  · obtain ⟨l', h3, h4⟩ := key l ha
    exact ⟨l', h3, fun a c hc => (h4 a c hc).imp id (fun h => ⟨h.1, Or.inl h.2⟩)⟩
  · obtain ⟨l', h3, h4⟩ := key l0 ha
    refine ⟨l' ++ t, by rw [h3]; rfl, fun a c hc => ?_⟩
    rcases h4 a c hc with ⟨ap, h5, h6⟩ | ⟨h5, h6⟩
    · exact Or.inl ⟨ap, h5, h6.more E (ending_no E (by simp) ht)⟩
    · subst h5
      exact Or.inr ⟨rfl, Or.inr (by rw [h6]; exact ht)⟩

/-! ### lib.attachments.from-action.untracked -/

/-- **lib.attachments.from-action.untracked**, the effect: whatever `fn` and the action read, the effect that
  called them has no dependency, so no state of the signals makes it dirty (sec-isdirty). -/
theorem from_action_untracked {p : Page V X R} (h : Hist E p.t (own p.w.log)) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (d : DS V X R) : ap.deps = [] ∧ (stale g ap.deps d).1 = false := by
  have := h.nodeps E hk
  exact ⟨this, by rw [this]; rfl⟩

/-- **lib.attachments.from-action.untracked.** An attachment has been applied. After any operations, whatever
  signals they have changed, if no signal that the attachment expression read has another version: the
  attachment has not been applied again. It is the same one, with the same `update` and `destroy`, and all
  its events since are later runs of its render effect; none is a call of the action, and none an application
  or a cleanup. -/
theorem from_action_not_reapplied (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (ops : List (Op V X)) (ha : (p.runOps g E ops).alive = true)
    (hs : Same (p.runOps g E ops).w.m.ds p.t.deps) :
    ∃ l, own (p.runOps g E ops).w.log = own p.w.log ++ l ∧ Reruns E fn (ap.upd.map Upd.f) l ∧
      NoCall .action l ∧ NoCall .destroy l ∧
      ∃ ap', (p.runOps g E ops).t.kid = some (.conv a fn (some ap')) ∧ ap'.upd.map Upd.f = ap.upd.map Upd.f ∧ ap'.destroy = ap.destroy := by
  have hr : p.t.ran = true := by
    cases h : p.t.ran with
    | true => rfl
    | false => have := hp.good.2.2.2 h; rw [hk] at this; cases this
  obtain ⟨_, _, _, a', fn', ap1, ap', h1, h2, h3, h4, l, h5, h6⟩ := runOps_calm E hg ops p hp.good hp.exc hr ⟨a, fn, ap, hk⟩ hp.alive ha hs
  rw [hk] at h1
  cases h1
  exact ⟨l, h5, h6, reruns_no E (by simp) (by simp) h6, reruns_no E (by simp) (by simp) h6, ap', h2, h3, h4⟩

/-- Also when the expression is evaluated again: the action is not called while the attachment stays (`After`:
  until the expression has another value or the element is removed). -/
theorem from_action_one_call (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (ops : List (Op V X)) :
    (∃ l, own (p.runOps g E ops).w.log = own p.w.log ++ l ∧ NoCall .action l) ∨
    ∃ l c l', own (p.runOps g E ops).w.log = own p.w.log ++ (l ++ (c ++ l')) ∧ NoCall .action (l ++ c) ∧ Ending E ap.destroy c := by
  rcases runOps_after E hg ops p hp.good hp.exc hp.alive _ _ _ hk with ⟨_, _, _, l, h1, h2⟩ | ⟨l, c, l', h1, h2, h3⟩
  · exact Or.inl ⟨l, h2, reruns_no E (by simp) (by simp) h1⟩
  · exact Or.inr ⟨l, c, l', h3, (reruns_no E (by simp) (by simp) h1).append (ending_no E (by simp) h2), h2⟩

/-! ### lib.attachments.from-action.update -/

/-- `update` is not called when the attachment is applied. -/
theorem update_not_at_first {a : V} {fn u d : Option V} {l : List (CEv V X)} (h : Applied E a fn u d l) : NoCall .update l := by
  cases h with
  | fnThrows c x h => intro e he; simp at he; rcases he with rfl | rfl <;> rfl
  | throws v x hv => exact (fnRet_no E (by simp) _ _).append (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)
  | plain v r hv _ => exact (fnRet_no E (by simp) _ _).append (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)
  | update v r u v' hv _ =>
    exact ((fnRet_no E (by simp) _ _).append (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)).append (fnRet_no E (by simp) _ _)
  | updateThrows v r u c x hv _ h =>
    exact ((fnRet_no E (by simp) _ _).append (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)).append
      (by intro e he; simp at he; rcases he with rfl | rfl <;> rfl)

/-- A truthy `update` of the object that the action returned gives the attachment a render effect with that
  function, unless `fn` threw in its first run, which is the exception of the attachment. -/
theorem update_registered {f a : V} {fn : Option V} {ap : Ap V X} {l : List (CEv V X)} (h : Alive E f (.conv a fn (some ap)) l) {r : V}
    (hr : .ret .action r ∈ l) {u : V} (hu : E.method E.updateOf r = some u) :
    ap.upd.map Upd.f = some u ∨ (ap.upd = none ∧ ∃ x, .threw .fn x ∈ l) := by
  obtain ⟨_, _, l1, l2, rfl, h6, h7⟩ := h
  have hfn : ∀ v, .ret .action r ∉ fnRet E fn v := by intro v; cases fn <;> simp [fnRet]
  have hrr : ∀ {u' l}, Reruns E fn u' l → .ret .action r ∉ l := by
    intro u' l hl
    induction hl with
    | nil _ => simp
    | snoc _ hh ih =>
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hm
      · cases hh with
        | ok v r' _ => simp [hfn] at hm
        | fnThrows c x _ => simp at hm
        | throws v x _ => simp [hfn] at hm
  have hr1 : .ret .action r ∈ l1 := by
    rcases List.mem_cons.mp hr with h | h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · exact absurd h (hrr h7)
  generalize hup : ap.upd.map Upd.f = up at h6
  generalize ap.destroy = dd at h6
  cases h6 with
  | fnThrows c x _ => simp at hr1
  | throws v x _ => simp [hfn] at hr1
  | plain v r' _ hu' => simp [hfn] at hr1; subst hr1; rw [hu] at hu'; cases hu'
  | update v r' u' v' _ hu' => simp [hfn] at hr1; subst hr1; rw [hu] at hu'; cases hu'; exact Or.inl rfl
  | updateThrows v r' u' c x _ hu' _ =>
    refine Or.inr ⟨?_, x, by simp⟩
    cases h : ap.upd with
    | none => rfl
    | some _ => rw [h] at hup; cases hup

/-- Every signal that `fn` read in the last run of the render effect, by a tracked Get, is a dependency of
  that effect (sec-adddependency); `m0` is the memory in which that call of `fn` ran. -/
theorem update_reads (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a c : V} {ap : Ap V X} {u : Upd V X}
    (hk : p.t.kid = some (.conv a (some c) (some ap))) (hu : ap.upd = some u) :
    ∃ m0 : Mem V X R, Inv g m0.ds ∧ VerStep (exec g E.h true true (E.call c E.h.undef []) [] [] m0).m.ds p.w.m.ds ∧
      ∀ s ∈ reads (g := g) true true (E.call c E.h.undef []) m0, ∃ x ∈ u.deps, x.sig = s := by
  obtain ⟨_, _, h⟩ := hp.good.2.2.1 _ hk
  obtain ⟨m0, t, h1, h2, h3⟩ := (h u hu).2.2 c rfl
  refine ⟨m0, h1, h3, fun s hs => ?_⟩
  obtain ⟨x, hx, hs⟩ := exec_reads E.h hg true (E.call c E.h.undef []) [] [] m0 h1 s hs
  exact ⟨x, by rw [h2]; exact List.mem_append_left _ hx, hs⟩

/-- **lib.attachments.from-action.update.** The render effect of an applied attachment has recorded a signal
  that has another version now (`update_reads`: all that `fn` read are recorded). Then a flush in which the
  attachment expression does not throw calls `fn` again and, if it returns `v`, calls `update` with `v` as
  the only argument (`Rerun`), as the next events of the attachment; or the attachment was cleaned up,
  because its expression has another value now. -/
theorem from_action_update (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X} {u : Upd V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (hu : ap.upd = some u) (hd : ∃ x ∈ u.deps, p.w.m.ds.curVer x.sig ≠ x.ver)
    (hx : (stepA g E p.expr p.t p.w).2.m.exc = none) (n : Nat) :
    (∃ r l, Rerun E fn u.f r ∧ own (p.flush g E (n + 1)).1.w.log = own p.w.log ++ (r ++ l)) ∨
    ∃ c l, Ending E ap.destroy c ∧ own (p.flush g E (n + 1)).1.w.log = own p.w.log ++ (c ++ l) := by
  obtain ⟨l, hl⟩ := flush_own E hg n p hp.good
  rcases round_cases E hg p hp.good hk hu hx with ⟨c, l', h1, h2⟩ | ⟨r, h1, h2⟩ | ⟨_, h1, _⟩
  · exact Or.inr ⟨c, l' ++ l, h1, by rw [hl, h2]; simp⟩
  · exact Or.inl ⟨r, l, h1, by rw [hl, h2]; simp⟩
  · obtain ⟨x, hx, hne⟩ := hd
    exact absurd (h1 x hx) hne

/-- **lib.attachments.from-action.update**, for any signals, also a derived whose sources have changed, and
  for changes made during the flush: if at the end of a flush that settles a signal that `fn` had read has
  another value than the one that it read (`Differs`), then in the flush `fn` was called again and
  `update` with its value, or the attachment was cleaned up. -/
theorem from_action_update_settled (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X} {u : Upd V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (hu : ap.upd = some u) {n : Nat} (hs : (p.flush g E n).2 = .settled)
    (hd : Differs g (p.flush g E n).1.w.m.ds u.deps) :
    (∃ r l, Rerun E fn u.f r ∧ own (p.flush g E n).1.w.log = own p.w.log ++ (r ++ l)) ∨
    ∃ c l, Ending E ap.destroy c ∧ own (p.flush g E n).1.w.log = own p.w.log ++ (c ++ l) := by
  rcases flush_cases E hg n p hp.good hs a fn ap u hk hu with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exfalso
    have f := (flush_ok E hg n p hp.good hp.exc).1
    obtain ⟨_, _, hv⟩ := hp.good.2.2.1 _ hk
    exact Fresh.not_differs hg f.good.1 ((hv u hu).1.step f.st.vs) h hd

/-! ### lib.attachments.from-action.no-update, lib.attachments.from-action.result -/

/-- Steps 2.b to 2.d of sec-fromaction: there is no function exactly for undefined, null, and an object whose
  property is falsy (or missing: Get gives undefined). -/
theorem method_none (get : V → V) (r : V) : E.method get r = none ↔ (E.h.nullish r = true ∨ E.h.truthy (get r) = false) := by
  unfold Env.method
  cases E.h.nullish r <;> cases E.h.truthy (get r) <;> simp

/-- The life of an attachment whose action returned `r` without a truthy `update`: `fn` was called once, before
  the action, and there is no other event until the cleanup. -/
theorem no_update_life {f a : V} {fn : Option V} {ap : Ap V X} {l : List (CEv V X)} (h : Alive E f (.conv a fn (some ap)) l) {r : V}
    (hr : .ret .action r ∈ l) (hu : E.method E.updateOf r = none) :
    ap.upd = none ∧ ap.destroy = E.method E.destroyOf r ∧
      ∃ v, E.Arg fn v ∧ l = .new f :: (fnRet E fn v ++ [.call .action a E.h.undef [E.el, v], .ret .action r]) := by
  obtain ⟨_, _, l1, l2, rfl, h6, h7⟩ := h
  have hfn : ∀ v, .ret .action r ∉ fnRet E fn v := by intro v; cases fn <;> simp [fnRet]
  have hrr : ∀ {u' l}, Reruns E fn u' l → .ret .action r ∉ l := by
    intro u' l hl
    induction hl with
    | nil _ => simp
    | snoc _ hh ih =>
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hm
      · cases hh with
        | ok v r' _ => simp [hfn] at hm
        | fnThrows c x _ => simp at hm
        | throws v x _ => simp [hfn] at hm
  have hr1 : .ret .action r ∈ l1 := by
    rcases List.mem_cons.mp hr with h | h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · exact absurd h (hrr h7)
  generalize hup : ap.upd.map Upd.f = up at h6 h7
  generalize hdd : ap.destroy = dd at h6
  cases h6 with
  | fnThrows c x _ => simp at hr1
  | throws v x _ => simp [hfn] at hr1
  | plain v r' hv hu' =>
    simp [hfn] at hr1
    subst hr1
    refine ⟨?_, rfl, v, hv, by rw [reruns_none E h7, List.append_nil]⟩
    cases h : ap.upd with
    | none => rfl
    | some _ => rw [h] at hup; cases hup
  | update v r' u' v' _ hu' => simp [hfn] at hr1; subst hr1; rw [hu] at hu'; cases hu'
  | updateThrows v r' u' c x _ hu' _ => simp [hfn] at hr1; subst hr1; rw [hu] at hu'; cases hu'

/-- **lib.attachments.from-action.no-update.** The action returned `r`, which is undefined, null or an object
  without a truthy `update` (`method_none`). After any operations, whatever they change, `fn` has not been
  called again: the attachment has had no event at all, or its cleanup was the next one. -/
theorem from_action_no_update (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (hu : ap.upd = none) (ops : List (Op V X)) :
    own (p.runOps g E ops).w.log = own p.w.log ∨
    ∃ c l, Ending E ap.destroy c ∧ NoCall .fn c ∧ own (p.runOps g E ops).w.log = own p.w.log ++ (c ++ l) := by
  rcases runOps_after E hg ops p hp.good hp.exc hp.alive _ _ _ hk with ⟨_, _, _, l, h1, h2⟩ | ⟨l, c, l', h1, h2, h3⟩
  · rw [hu] at h1
    rw [reruns_none E h1, List.append_nil] at h2
    exact Or.inl h2
  · rw [hu] at h1
    rw [reruns_none E h1, List.nil_append] at h3
    exact Or.inr ⟨c, l', h2, ending_no E (by simp) h2, h3⟩

/-- **lib.attachments.from-action.result**, the application: if the calls of `fn` and of the action return,
  and the result is undefined, null, or an object without `update` and `destroy`, the attachment is
  applied without an exception, and nothing is registered. -/
theorem from_action_result (a : V) (fn : Option V) (w : W V X R) :
    ∃ l, own (apply g E a fn w).2.log = own w.log ++ l ∧
      ∀ r, .ret .action r ∈ l → E.method E.updateOf r = none →
        (apply g E a fn w).2.m.exc = w.m.exc ∧ (apply g E a fn w).1.upd = none ∧ (apply g E a fn w).1.destroy = E.method E.destroyOf r := by
  obtain ⟨_, l, h1, h2, h3, _⟩ := apply_spec g E a fn w
  refine ⟨l, h1, fun r hr hu => ?_⟩
  have hfn : ∀ v, .ret .action r ∉ fnRet E fn v := by intro v; cases fn <;> simp [fnRet]
  have hth : ∀ v r' x, .threw r' x ∉ fnRet E fn v := by intro v r' x; cases fn <;> simp [fnRet]
  generalize hup : (apply g E a fn w).1.upd.map Upd.f = up at h2
  generalize (apply g E a fn w).1.destroy = dd at h2
  cases h2 with
  | fnThrows c x _ => simp at hr
  | throws v x _ => simp [hfn] at hr
  | plain v r' hv hu' =>
    simp [hfn] at hr
    subst hr
    refine ⟨h3 (fun r' x => by simp [hth]), ?_, rfl⟩
    cases h : (apply g E a fn w).1.upd with
    | none => rfl
    | some _ => rw [h] at hup; cases hup
  | update v r' u' v' _ hu' => simp [hfn] at hr; subst hr; rw [hu] at hu'; cases hu'
  | updateThrows v r' u' c x _ hu' _ => simp [hfn] at hr; subst hr; rw [hu] at hu'; cases hu'

/-- **lib.attachments.from-action.result**, afterwards: after any operations no function has been called; the
  only event is the destruction of the effect when the attachment is cleaned up. -/
theorem from_action_result_nothing (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) (hu : ap.upd = none) (hd : ap.destroy = none) (ops : List (Op V X)) :
    own (p.runOps g E ops).w.log = own p.w.log ∨ ∃ l, own (p.runOps g E ops).w.log = own p.w.log ++ .gone :: l := by
  rcases from_action_no_update E hg hp hk hu ops with h | ⟨c, l, h1, _, h3⟩
  · exact Or.inl h
  · rw [hd] at h1
    cases h1
    exact Or.inr ⟨l, h3⟩

/-! ### lib.attachments.from-action.destroy -/

/-- A page whose element has been removed has no attachment. -/
def Page.Over (p : Page V X R) : Prop := p.alive = false → p.t.kid = none

theorem remove_over (p : Page V X R) (h : p.Over) : (p.remove g E).Over := by
  unfold Page.remove; split
  · exact fun _ => rfl
  · exact h

theorem fail_over (x : X) (p : Page V X R) (h : p.Over) : (p.fail g E x).Over := by
  unfold Page.fail; dsimp only; split
  · exact remove_over E _ h
  · exact h

theorem flush_over : ∀ (n : Nat) (p : Page V X R), p.alive = true → (p.flush g E n).1.Over
  | 0, p, ha => fun h => by rw [show (p.flush g E 0).1.alive = p.alive from rfl, ha] at h; cases h
  | n + 1, p, ha => by
    have hr : (p.round g E).Over := fun h => by rw [show (p.round g E).alive = p.alive from rfl, ha] at h; cases h
    rw [flush_succ]
    split
    · exact fail_over E _ _ hr
    · split
      · exact hr
      · exact flush_over n _ ha

theorem step_over (p : Page V X R) (o : Op V X) (h : p.Over) : (p.step g E o).Over := by
  cases o with
  | handler c => unfold Page.step; dsimp only; split <;> exact h
  | flush n =>
    unfold Page.step; dsimp only; split
    · rename_i ha; exact flush_over E n p ha
    · exact h
  | remove => exact remove_over E p h

theorem runOps_over : ∀ (ops : List (Op V X)) (p : Page V X R), p.Over → (p.runOps g E ops).Over
  | [], _, h => h
  | o :: ops, p, h => runOps_over ops _ (step_over E p o h)

/-- **lib.attachments.from-action.destroy.** The action of an applied attachment returned an object with a truthy
  `destroy` (`d`). After any operations: either the attachment is still the one of the element, whose
  expression has kept its value, and `d` has not been called; or it has been cleaned up, and `d` was called
  exactly once, without arguments, at that moment. The second case holds if the element has been removed,
  and if the expression has another value (`current` of sec-applyattachment) than before. -/
theorem from_action_destroy (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X} {d : V}
    (hk : p.t.kid = some (.conv a fn (some ap))) (hd : ap.destroy = some d) (ops : List (Op V X)) :
    ((p.runOps g E ops).alive = true ∧ (p.runOps g E ops).t.cur = p.t.cur ∧ (∃ ap', (p.runOps g E ops).t.kid = some (.conv a fn (some ap')) ∧ ap'.destroy = some d) ∧
      ∃ l, own (p.runOps g E ops).w.log = own p.w.log ++ l ∧ NoCall .destroy l) ∨
    ∃ l e l', own (p.runOps g E ops).w.log = own p.w.log ++ (l ++ .call .destroy d E.tdThis [] :: e :: .gone :: l') ∧ NoCall .destroy l ∧
      ((∃ v, e = .ret .destroy v) ∨ ∃ x, e = .threw .destroy x) := by
  rcases runOps_after E hg ops p hp.good hp.exc hp.alive _ _ _ hk with ⟨h1, h2, ⟨ap', h3, _, h4⟩, l, h5, h6⟩ | ⟨l, c, l', h1, h2, h3⟩
  · exact Or.inl ⟨h1.trans hp.alive, h2, ⟨ap', h3, h4.trans hd⟩, l, h6, reruns_no E (by simp) (by simp) h5⟩
  · rw [hd] at h2
    refine Or.inr ?_
    rcases h2 with ⟨v, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨l, _, l', by rw [h3]; simp, reruns_no E (by simp) (by simp) h1, Or.inl ⟨v, rfl⟩⟩
    · exact ⟨l, _, l', by rw [h3]; simp, reruns_no E (by simp) (by simp) h1, Or.inr ⟨x, rfl⟩⟩

/-- **lib.attachments.from-action.destroy**, when: the removal of the element, by the page or by an error boundary,
  and a run of the block effect in which the expression evaluates to another value (sec-applyattachment step
  3.b), call `d` at once. -/
theorem from_action_destroy_when {p : Page V X R} (hp : Ready g E p) {a : V} {fn : Option V} {ap : Ap V X} {d : V}
    (hk : p.t.kid = some (.conv a fn (some ap))) (hd : ap.destroy = some d) :
    (∃ e, own (p.remove g E).w.log = own p.w.log ++ [.call .destroy d E.tdThis [], e, .gone]) ∧
    ((evalTag g E p.expr p.t p.w).2.m.exc = none → ∃ f, .expr f ∈ (evalTag g E p.expr p.t p.w).2.log ∧
      (E.h.strictEq f p.t.cur = false → ∃ e l, own (evalTag g E p.expr p.t p.w).2.log = own p.w.log ++ .call .destroy d E.tdThis [] :: e :: .gone :: l) ∧
      (E.h.strictEq f p.t.cur = true → own (evalTag g E p.expr p.t p.w).2.log = own p.w.log)) := by
  refine ⟨?_, fun hx => ?_⟩
  · obtain ⟨c, h1, h2⟩ := remove_after (g := g) E p hp.alive hk
    rw [hd] at h1
    rcases h1 with ⟨v, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨_, h2⟩
    · exact ⟨_, h2⟩
  · rcases evalTag_spec g E p.expr p.t p.w with ⟨⟨x, h⟩, _⟩ | ⟨f, h1, h2⟩
    · rw [hx] at h; cases h
    · refine ⟨f, h1, fun hf => ?_, fun hf => ?_⟩
      · rcases h2 with ⟨h, _⟩ | ⟨_, _, c, h3, _, h4⟩
        · rw [hf] at h; cases h
        · have h3 := h3 _ hk
          simp only [Kid.destroy, hd, Ending] at h3
          have : ∃ l, own (evalTag g E p.expr p.t p.w).2.log = own p.w.log ++ (c ++ l) := by
            rcases h4 with ⟨_, _, h5⟩ | ⟨_, _, _, _, h5⟩
            · exact ⟨[], by rw [h5, List.append_nil]⟩
            · exact ⟨_, h5⟩
          obtain ⟨l, h5⟩ := this
          rcases h3 with ⟨v, rfl⟩ | ⟨x, rfl⟩
          · exact ⟨_, l, h5⟩
          · exact ⟨_, l, h5⟩
      · rcases h2 with ⟨_, h, _⟩ | ⟨h, _⟩
        · exact h
        · rw [hf] at h; cases h

/-- When a signal that the attachment expression read has another version, the block effect runs in the next
  flush: phase 1 of its first round evaluates the expression. -/
theorem from_action_expr_runs (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {k : Kid V X} (hk : p.t.kid = some k)
    (hd : ∃ x ∈ p.t.deps, p.w.m.ds.curVer x.sig ≠ x.ver) :
    ∃ d, VerStep p.w.m.ds d ∧ Inv g d ∧ stepA g E p.expr p.t p.w = evalTag g E p.expr p.t (p.w.bring d) := by
  obtain ⟨x, hx, hne⟩ := hd
  have hr : p.t.ran = true := by
    cases h : p.t.ran with
    | true => rfl
    | false => have := hp.good.2.2.2 h; rw [hk] at this; cases this
  obtain ⟨_, h2, h3, _⟩ := stale_ok hg p.t.deps p.w.m.ds hp.good.1
  refine ⟨_, h2, h3, ?_⟩
  unfold stepA
  simp only [hp.exc, hr, Option.isSome_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stale_moved hg hp.good.1 hp.good.2.1 hx hne]

/-- With `destroy` and any `update`: the registered function is the truthy `destroy` of the returned object. -/
theorem destroy_registered {f a : V} {fn : Option V} {ap : Ap V X} {l : List (CEv V X)} (h : Alive E f (.conv a fn (some ap)) l) {r : V}
    (hr : .ret .action r ∈ l) : ap.destroy = E.method E.destroyOf r ∨ (ap.destroy = none ∧ ∃ x, .threw .fn x ∈ l) := by
  obtain ⟨_, _, l1, l2, rfl, h6, h7⟩ := h
  have hfn : ∀ v, .ret .action r ∉ fnRet E fn v := by intro v; cases fn <;> simp [fnRet]
  have hrr : ∀ {u' l}, Reruns E fn u' l → .ret .action r ∉ l := by
    intro u' l hl
    induction hl with
    | nil _ => simp
    | snoc _ hh ih =>
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hm
      · cases hh with
        | ok v r' _ => simp [hfn] at hm
        | fnThrows c x _ => simp at hm
        | throws v x _ => simp [hfn] at hm
  have hr1 : .ret .action r ∈ l1 := by
    rcases List.mem_cons.mp hr with h | h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · exact h
      · exact absurd h (hrr h7)
  generalize hup : ap.upd.map Upd.f = up at h6 h7
  generalize ap.destroy = dd at h6
  cases h6 with
  | fnThrows c x _ => simp at hr1
  | throws v x _ => simp [hfn] at hr1
  | plain v r' hv hu' => simp [hfn] at hr1; subst hr1; exact Or.inl rfl
  | update v r' u' v' _ hu' => simp [hfn] at hr1; subst hr1; exact Or.inl rfl
  | updateThrows v r' u' c x _ hu' _ => exact Or.inr ⟨rfl, x, by simp⟩

/-! ### lib.attachments.from-action.not-method -/

/-- The this values of all calls, also those of `update` and `destroy`, are undefined, or the value that the implementation passes to the functions of a destroyed effect. -/
theorem this_values {p : Page V X R} (h : Hist E p.t (own p.w.log)) {r : Role} {u this : V} {args : List V}
    (hc : .call r u this args ∈ p.w.log) : this = E.h.undef ∨ this = E.tdThis := by
  have hc : .call r u this args ∈ own p.w.log := List.mem_filter.mpr ⟨hc, rfl⟩
  obtain ⟨ls, h1, h2, _⟩ := lives E h
  rw [h1] at hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨f, k, hlv⟩ := h2 l hl
  have hfn : ∀ fn v, .call r u this args ∈ fnRet E fn v → this = E.h.undef := by
    intro fn v hm; cases fn <;> simp [fnRet] at hm; exact hm.2.2.1
  have hrr : ∀ fn up l, Reruns E fn up l → .call r u this args ∈ l → this = E.h.undef := by
    intro fn up l h
    induction h with
    | nil _ => intro hm; cases hm
    | snoc _ hh ih =>
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih hm
      · cases hh with
        | ok v r' _ =>
          simp only [List.mem_append, List.mem_cons, CEv.call.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hm
          exact hm.elim (hfn _ _) (·.2.2.1)
        | fnThrows c x _ => simp at hm; exact hm.2.2.1
        | throws v x _ =>
          simp only [List.mem_append, List.mem_cons, CEv.call.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hm
          exact hm.elim (hfn _ _) (·.2.2.1)
  have hal : ∀ l0, Alive E f k l0 → .call r u this args ∈ l0 → this = E.h.undef := by
    intro l0 ha hm
    match k, ha with
    | .plain e, ⟨_, h4⟩ => rw [h4] at hm; simp at hm
    | .conv a fn none, ⟨_, h4⟩ => rw [h4] at hm; simp at hm
    | .conv a fn (some ap), ⟨_, _, l1, l2, h5, h6, h7⟩ =>
      rw [h5] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      rcases List.mem_append.mp hm with hm | hm
      · clear h7
        generalize ap.upd.map Upd.f = up at h6
        generalize ap.destroy = dd at h6
        cases h6 with
        | fnThrows c x _ => simp at hm; exact hm.2.2.1
        | throws v x _ =>
          simp only [List.mem_append, List.mem_cons, CEv.call.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hm
          exact hm.elim (hfn _ _) (·.2.2.1)
        | plain v r' _ _ =>
          simp only [List.mem_append, List.mem_cons, CEv.call.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hm
          exact hm.elim (hfn _ _) (·.2.2.1)
        | update v r' u' v' _ _ =>
          simp only [List.mem_append, List.mem_cons, CEv.call.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hm
          exact hm.elim (fun h => h.elim (hfn _ _) (·.2.2.1)) (hfn _ _)
        | updateThrows v r' u' c x _ _ _ =>
          simp only [List.mem_append, List.mem_cons, CEv.call.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at hm
          exact hm.elim (fun h => h.elim (hfn _ _) (·.2.2.1)) (·.2.2.1)
      · exact hrr _ _ _ h7 hm
  rcases hlv with ⟨_, _, ha⟩ | ⟨l0, t, ha, ht, rfl⟩
  · exact Or.inl (hal l ha hc)
  · rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl (hal l0 ha hc)
    · refine Or.inr ?_
      cases hd : k.destroy with
      | none => rw [hd] at ht; cases ht; simp at hc
      | some d =>
        rw [hd] at ht
        rcases ht with ⟨v, rfl⟩ | ⟨x, rfl⟩ <;> simp at hc <;> exact hc.2.2.1

/-- **lib.attachments.from-action.not-method.** No call of `update` or `destroy` has an object that an action
  returned as its this value: the functions come from a value `r` that is not undefined or null, and the
  this value of each call is undefined or null. `hu` is a fact of ECMAScript; `ht` allows what the
  implementation chooses for the functions of a destroyed effect (null in the reference). -/
theorem from_action_not_method (hu : E.h.nullish E.h.undef = true) (ht : E.h.nullish E.tdThis = true)
    {p : Page V X R} (h : Hist E p.t (own p.w.log)) {role : Role} {u this : V} {args : List V}
    (hc : .call role u this args ∈ p.w.log) :
    E.h.nullish this = true ∧ ∀ r, (E.method E.updateOf r = some u ∨ E.method E.destroyOf r = some u) → this ≠ r := by
  have hn : E.h.nullish this = true := by
    rcases this_values E h hc with rfl | rfl
    · exact hu
    · exact ht
  refine ⟨hn, fun r hm he => ?_⟩
  subst he
  unfold Env.method at hm
  simp [hn] at hm

/-- The functions that are called as `update` and `destroy` are the properties of the object that the action
  of the same attachment returned: `u` is Get(r, "update") of a returned `r` whenever a render effect calls it,
  and the registered function is Get(r, "destroy"). -/
theorem methods_of_result {f a : V} {fn : Option V} {ap : Ap V X} {l : List (CEv V X)} (h : Alive E f (.conv a fn (some ap)) l) :
    (∀ u, ap.upd.map Upd.f = some u → ∃ r, .ret .action r ∈ l ∧ E.method E.updateOf r = some u) ∧
    (∀ d, ap.destroy = some d → ∃ r, .ret .action r ∈ l ∧ E.method E.destroyOf r = some d) := by
  obtain ⟨_, _, l1, l2, rfl, h6, _⟩ := h
  generalize ap.upd.map Upd.f = up at h6
  generalize ap.destroy = dd at h6
  cases h6 with
  | fnThrows c x _ => exact ⟨fun u h => (by cases h), fun d h => (by cases h)⟩
  | throws v x _ => exact ⟨fun u h => (by cases h), fun d h => (by cases h)⟩
  | plain v r _ hu => exact ⟨fun u h => (by cases h), fun d h => ⟨r, by simp, h⟩⟩
  | update v r u v' _ hu => exact ⟨fun u' h => (by cases h; exact ⟨r, by simp, hu⟩), fun d h => ⟨r, by simp, h⟩⟩
  | updateThrows v r u c x _ _ _ => exact ⟨fun u h => (by cases h), fun d h => (by cases h)⟩

end SvelteReactivity.Pkg21StdlibMotion14
