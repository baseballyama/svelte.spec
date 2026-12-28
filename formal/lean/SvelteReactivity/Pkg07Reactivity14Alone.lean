/-
  Annex D.1, package 07-reactivity-14: an effect that does not run again is left alone, also by an operation that an exception
  ends.

  `Fate` (`Pkg07Reactivity13Fate.lean`) says nothing about an effect that did not start a run if an exception propagates. Only
  exhausted fuel needs that: the destruction of the children and the teardown, which come before the function of an effect,
  raise no exception in the model (`kill_exc`, `tear_exc`). `Fd x a b`: a run of `x` started, or `x` has the dependencies, the
  teardown and the life that it had and there is no event of it, or `x` was destroyed. So the teardown of an effect is called
  only because the effect runs again or is destroyed.

  Clause references: sec-runeffect, sec-runteardown, sec-destroyeffect, sec-updatereaction, sec-flushbatch.
-/
import SvelteReactivity.Pkg07Reactivity14Exc

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity14

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX)
open SvelteReactivity.Pkg07Reactivity13

variable {V X R : Type}

/-- What became of `x`, which had the record `r` and started no run, while the events `l` were added: it is as it was and there is
  no event of it, or it is destroyed. -/
def Alone (x : Nat) (b : TS V X R) (l : List (Ev V)) (r : Ef V X) : Prop :=
  ∃ r', b.effs x = some r' ∧ r'.deps = r.deps ∧ r'.runs = r.runs ∧ ((r'.dead = r.dead ∧ r'.td = r.td ∧ l.filter (about x) = []) ∨ r'.dead = true)

/-- Between `a` and `b` a run of `x` started, or `x` was left alone or destroyed; or the machine ran out of fuel. -/
def Fd (x : Nat) (a b : TS V X R) : Prop :=
  b.dry = true ∨ ∀ l, b.ev = a.ev ++ l → x ∉ stkE a → ∀ r, a.effs x = some r → Ev.start x ∈ l ∨ (x ∉ stkE b ∧ Alone x b l r)

theorem Fd.none {x : Nat} {a b : TS V X R} (h : a.effs x = none) : Fd x a b := .inr (fun _ _ _ r hr => by rw [h] at hr; cases hr)

theorem Fd.k {x : Nat} {a b : TS V X R} (h : x ∉ stkE a → K x a b) : Fd x a b := by
  refine .inr (fun l hl hs r hr => .inr ?_)
  have k := h hs
  obtain ⟨r', h1, h2⟩ := k.rec' r hr
  obtain ⟨m, h3, h4⟩ := k.ev
  have : m = l := List.append_cancel_left (h3.symm.trans hl)
  subst this
  exact ⟨k.stk hs, r', h1, h2.2.2.1, h2.2.2.2.2.1, .inl ⟨h2.2.2.2.2.2.1, h2.2.2.2.2.2.2, h4⟩⟩

theorem _root_.SvelteReactivity.Pkg07Reactivity13.Step.fd {a b : TS V X R} (h : Step a b) (x : Nat) : Fd x a b := .k (fun _ => h.k x)

theorem Fd.trans {x : Nat} {a b c : TS V X R} (hl : Later a b) (hm : Later b c) (hd : b.dry = true → c.dry = true) (h : Fd x a b) (k : Fd x b c) : Fd x a c := by
  rcases h with h | h
  · exact .inl (hd h)
  · rcases k with k | k
    · exact .inl k
    · obtain ⟨⟨l, hl⟩, _⟩ := hl
      obtain ⟨⟨m, hm⟩, _⟩ := hm
      refine .inr (fun n hn hs r hr => ?_)
      have : n = l ++ m := List.append_cancel_left (hn.symm.trans (by rw [hm, hl, List.append_assoc]))
      subst this
      rcases h l hl hs r hr with h1 | ⟨h0, r', h1, h2, h3, h4⟩
      · exact .inl (List.mem_append_left _ h1)
      · rcases k m hm h0 r' h1 with k1 | ⟨k0, q, k1, k2, k3, k4⟩
        · exact .inl (List.mem_append_right _ k1)
        · refine .inr ⟨k0, q, k1, k2.trans h2, k3.trans h3, ?_⟩
          rcases k4 with ⟨b1, b2, b3⟩ | b1
          · rcases h4 with ⟨a1, a2, a3⟩ | a1
            · exact .inl ⟨b1.trans a1, b2.trans a2, by rw [List.filter_append, a3, b3]; rfl⟩
            · exact .inr (b1.trans a1)
          · exact .inr b1

/-- Two tasks, one after the other. -/
theorem Fd.seq {P Q : Nat → Prop} {p q : Bool} {x : Nat} {a b c : TS V X R} (h1 : Good P p a b) (h2 : Good Q q b c) (h : Fd x a b) (k : Fd x b c) : Fd x a c :=
  h.trans h1.later h2.later h2.dry k

/-- An elementary step, then a task. -/
theorem Fd.pre {Q : Nat → Prop} {q : Bool} {x : Nat} {a b c : TS V X R} (s : Step a b) (h2 : Good Q q b c) (k : Fd x b c) : Fd x a c :=
  (s.fd x).trans s.later h2.later h2.dry k

/-- A task, then a step that ends no run. -/
theorem Fd.post {P : Nat → Prop} {p : Bool} {x : Nat} {a b c : TS V X R} (h1 : Good P p a b) (h : Fd x a b) (s : Step b c) : Fd x a c :=
  h.trans h1.later s.later (s.k 0).dry.trans (s.fd x)

section
variable [Inhabited V] [DecidableEq V] (g : G V X R)

/-- Steps 4 to 6 of DestroyEffect (sec-destroyeffect). -/
theorem finish_fd (e x : Nat) (st : TS V X R) : Fd x st (markDead e (tear g e st)) := by
  obtain ⟨t1, _, _, _, t5, t6⟩ := tear_ok g e st
  obtain ⟨m1, _, _, _, m5, m6⟩ := markDead_ok e (tear g e st)
  by_cases hx : x = e
  · subst hx
    refine .inr (fun l hl hs r hr => .inr ⟨by rw [m5, t5]; exact hs, ?_⟩)
    obtain ⟨r1, h1, ⟨_, _, a3, _, a5, a6, _⟩, _, _⟩ := t6 r hr
    cases hd : r1.dead with
    | true =>
      rw [(m6 r1 h1).1 hd]
      exact ⟨r1, h1, a3, a5, .inr hd⟩
    | false =>
      obtain ⟨r2, h5, ⟨_, _, b3, _, b5, b6, _⟩, _, _⟩ := (m6 r1 h1).2 hd
      exact ⟨r2, h5, b3.trans a3, b5.trans a5, .inr b6⟩
  · exact .k (fun _ => (t1 x hx).trans (m1 x hx))

/-- A destruction starts no run and leaves the effects alone that it does not destroy, also while an exception propagates. -/
theorem kill_fd : ∀ n : Nat, (∀ (e : Nat) (st : TS V X R), WF st → ∀ x, Fd x st (go g n (.destroyE e) st)) ∧
    (∀ (cs : List Nat) (st : TS V X R), WF st → ∀ x, Fd x st (go g n (.kill cs) st)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl⟩
  | succ n ih =>
    constructor
    · intro e st w x
      unfold go; split
      · exact (Step.refl st).fd x
      · rename_i r hr
        split
        · exact (Step.refl st).fd x
        · have s := upE_step' e (fun r => { r with kids := [] }) st (fun r => .refl r) (fun _ => rfl)
          have gk := go_good g n (.kill r.kids) _ (s.wf w) trivial
          exact .pre s (gk.weak (Q := fun x => x = e) (fun _ _ _ _ h => h.elim) |>.trans (fun w => finish_good g e w)) (.seq gk (finish_good g e gk.wf) (ih.2 _ _ (s.wf w) x) (finish_fd g e x _))
    · intro cs st w x
      cases cs with
      | nil => unfold go; exact (Step.refl st).fd x
      | cons c cs =>
        unfold go; split
        · have s := detach_step c st
          exact .pre s (go_good g n (.kill cs) _ (s.wf w) trivial) (ih.2 cs _ (s.wf w) x)
        · have gd := go_good g n (.destroyE c) st w trivial
          exact .seq gd (go_good g n (.kill cs) _ gd.wf trivial) (ih.1 c st w x) (ih.2 cs _ gd.wf x)

theorem not_exc {st : TS V X R} (h : ¬ st.exc = true) : st.exc = false := by simpa using h

/-- **Every task leaves an effect alone that it does not run and does not destroy**, also if an exception ends the task. -/
theorem go_fd : ∀ (n : Nat) (t : T V X) (st : TS V X R), WF st → Pre t st → st.exc = false → ∀ x, Fd x st (go g n t st) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ => .inl rfl
  | succ n ih =>
    intro t st w hp h0 x
    have gd : ∀ (t : T V X) (a : TS V X R), WF a → Pre t a → Good (tp t) (pops t) a (go g n t a) := fun t a w h => go_good g n t a w h
    -- an elementary step that raises no exception, then a task
    have st' : ∀ (t : T V X) {a b : TS V X R}, WF a → Step a b → b.exc = false → Pre t b → Fd x a (go g n t b) := fun t a b wa s hb hq =>
      .pre s (gd t b (s.wf wa) hq) (ih t b (s.wf wa) hq hb x)
    have ab : ∀ {P : Nat → Prop} {a b : TS V X R}, Good P false a b → Fd x a b → Fd x a (abrupt b) := fun h1 h =>
      .seq h1 (.ends (P := fun _ => False) h1.wf (abrupt_ends _)) h (.k ((abrupt_ends _).k x))
    cases t with
    | runE e =>
      unfold go; split
      · exact (Step.refl st).fd x
      · rename_i r hr
        split
        · exact (Step.refl st).fd x
        · dsimp only
          generalize (if r.k = .block then _ else _ : List Nat) = ks
          have s1 : Step st { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } :=
            (upE_step' e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun r => .refl r) (fun _ => rfl)).trans (act_step _ _)
          have x1 : ({ upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } : TS V X R).exc = false := (upE_exc e _ st).trans h0
          generalize { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } = a1 at s1 x1 ⊢
          have w1 := s1.wf w
          have gk : Good (fun _ => False) false a1 (go g n (.kill ks) a1) := gd (.kill ks) a1 w1 trivial
          have F1 : Fd x st (go g n (.kill ks) a1) := .pre s1 gk ((kill_fd g n).2 ks a1 w1 x)
          have G1 : Good (fun _ => False) false st (go g n (.kill ks) a1) := (Good.step w s1).trans (fun _ => gk)
          have K1 := (kill_exc g n).2 ks a1 w1
          generalize go g n (.kill ks) a1 = a2 at gk F1 G1 K1 ⊢
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tear_ok g e a2
          have hdr : (tear g e a2).dry = a2.dry := (t1 (e + 1) (by omega)).dry
          have hdead : (tear g e a2).live e = false → tear g e a2 = a2 := by
            intro hl
            refine tear_none g (fun q hq => ?_)
            cases hqd : q.dead with
            | true => exact G1.wf.td e q hq hqd
            | false =>
              obtain ⟨q', h1, h2, _⟩ := t6 q hq
              rw [liveB_iff.mpr ⟨q', h1, h2.2.2.2.2.2.1.trans hqd⟩] at hl; cases hl
          split
          · rename_i hc
            have sa := act_step st.act (tear g e a2)
            by_cases hl : (tear g e a2).live e = false
            · rw [hdead hl] at sa ⊢
              exact .post G1 F1 sa
            · have hex : (tear g e a2).exc = true := by simpa [hl] using hc
              refine .inl ?_
              show (tear g e a2).dry = true
              cases hd : a2.dry with
              | true => exact hdr.trans hd
              | false => rw [tear_exc, K1 hd, x1] at hex; cases hex
          · rename_i hc
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hc
            obtain ⟨hex, hlv⟩ := hc
            obtain ⟨q, hq1, _⟩ := liveB_iff.mp hlv
            obtain ⟨u1, u2, u3, _, u5⟩ := startRun_ok e st.act (tear g e a2)
            obtain ⟨_, u6⟩ := u5 q hq1
            have w3 := u3 (t3 G1.wf)
            have x3 : (startRun e st.act (tear g e a2)).exc = false := (startRun_exc ..).trans hex
            have ge := gd (.exec (g.prog r.t r.runs)) _ w3 trivial
            have F3 := ih (.exec (g.prog r.t r.runs)) _ w3 trivial x3 x
            have kz := u1 (e + 1) (by omega)
            have L := (G1.later.trans t2).trans u2
            generalize startRun e st.act (tear g e a2) = a3 at u1 u2 u6 ge F3 kz L ⊢
            by_cases hx : x = e
            · subst hx
              refine .inr (fun l hl _ _ _ => .inl ?_)
              refine L.mem ge.later ?_ l hl
              obtain ⟨⟨m, hm⟩, _⟩ := G1.later.trans t2
              exact ⟨m ++ [.start x], by rw [u6, hm, List.append_assoc], by simp⟩
            · have k := (t1 x hx).trans (u1 x hx)
              exact (F1.trans G1.later k.later k.dry.trans (.k (fun _ => k))).trans L ge.later ge.dry F3
    | exec p =>
      have again : ∀ (p : P V X) {a b : TS V X R}, WF a → Step a b → b.exc = false → Fd x a (go g n (.exec p) b) := fun p _ _ w s hb => st' (.exec p) w s hb trivial
      -- a task of the function, and the rest of the function or the propagation of the exception
      have sub : ∀ {Q : Nat → Prop} (p : P V X) {b : TS V X R}, Good Q false st b → Fd x st b → Fd x st (if b.exc then abrupt b else go g n (.exec p) b) := by
        intro Q p b h1 h
        split
        · exact ab h1 h
        · rename_i hx
          exact .seq h1 (gd (.exec p) b h1.wf trivial) h (ih (.exec p) b h1.wf trivial (not_exc hx) x)
      have ab0 : Fd x st (abrupt st) := .k ((abrupt_ends st).k x)
      unfold go
      cases p with
      | ret td => exact .k ((commit_ends g td st).k x)
      | throw => exact ab0
      | read s k => exact again _ w (rd_step g _ s st) ((rd_exc ..).trans h0)
      | readU s k => exact again _ w (rd_step g _ s st) ((rd_exc ..).trans h0)
      | write i v next => exact again _ w (wr_step g i v st) ((wr_exc ..).trans h0)
      | assign j v next => exact again _ w (asg_step g j v st) ((asg_exc ..).trans h0)
      | spawn t k => exact sub _ (gd (.spawn st.act t) st w trivial) (ih (.spawn st.act t) st w trivial h0 x)
      | spawnAt p t k =>
        dsimp only; split
        · exact sub _ (gd (.spawn (some p) t) st w trivial) (ih (.spawn (some p) t) st w trivial h0 x)
        · exact ab0
      | flush next => exact sub _ (gd .fsync st w trivial) (ih .fsync st w trivial h0 x)
      | destroy e next =>
        have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
        have g0 := gd (.destroyE e) (emit (.ask e) st) (s.wf w) trivial
        have g1 : Good (fun _ => False) false st (go g n (.destroyE e) (emit (.ask e) st)) :=
          ⟨s.later.trans g0.later, g0.exc, g0.lost, g0.dry, g0.fuel, g0.next, g0.wf, g0.stk, fun x => (g0.fate x).ask⟩
        exact sub _ g1 (.pre s g0 ((kill_fd g n).1 e _ (s.wf w) x))
      | pause e next => exact again _ w (pauseE_step e st) ((pauseE_exc ..).trans h0)
      | resume e next => exact again _ w (resumeE_step e st) ((resumeE_exc ..).trans h0)
      | kids k => exact again _ w (.refl st) h0
      | out v next => exact again _ w (emit_step (.log v) (fun _ => rfl) st) h0
    | spawn par t =>
      cases hr : st.effs x with
      | none => exact .none hr
      | some r0 =>
        have hne : x ≠ st.next := Nat.ne_of_lt (w.lt x r0 hr)
        unfold go; dsimp only
        split
        · exact (raise_step st).fd x
        · -- the first run of the new effect, and its destruction if the run throws
          have run : ∀ (a s : TS V X R), Step st a → a.next = st.next → a.exc = false → Step (create g par t a) s → s.exc = false →
              let st2 := go g n (.exec (g.prog t 0)) (startRun st.next st.act s)
              ∃ P, Good P false st st2 ∧ Fd x st st2 ∧ ∀ fr, Fd x st (go g n (.destroyE st.next) { st2 with fresh := fr }) := by
            intro a s sa hn ha hs hx
            have wa := sa.wf w
            obtain ⟨c1, c2, c3, c4, c5, r, c6, _⟩ := create_ok g par t wa
            have k1 := ((sa.k x).trans (c1 x (hn ▸ hne))).trans (hs.k x)
            have ws := hs.wf c3
            obtain ⟨u1, u2, u3, u4, u5⟩ := startRun_ok st.next st.act s
            obtain ⟨r', c7, _⟩ := (hs.k _).rec' r c6
            obtain ⟨u5, _⟩ := u5 r' (hn ▸ c7)
            have k2 := k1.trans (u1 x hne)
            have w2 := u3 ws
            have x2 : (startRun st.next st.act s).exc = false := (startRun_exc ..).trans hx
            have ge := gd (.exec (g.prog t 0)) _ w2 trivial
            have F := (Fd.k (fun _ => k2)).trans k2.later ge.later ge.dry (ih (.exec (g.prog t 0)) _ w2 trivial x2 x)
            have hstk : stkE (startRun st.next st.act s) = st.next :: stkE st := by rw [u5, hs.stk, c5, sa.stk]
            have hnx : (startRun st.next st.act s).next = st.next + 1 := by rw [u4, hs.next, c4, hn]
            dsimp only
            generalize go g n (.exec (g.prog t 0)) (startRun st.next st.act s) = b at ge F ⊢
            have G2 : Good (fun _ => True) false st b := by
              refine ⟨k2.later.trans ge.later, ge.exc ∘ k2.exc, ge.lost.trans k2.lost, ge.dry ∘ k2.dry.trans, fun hd => (ge.fuel hd).imp k2.dry.symm.trans id,
                Nat.le_trans (by rw [hnx]; omega) ge.next, ge.wf, fun h => by rw [ge.stk h, hstk]; rfl, fun y => ?_⟩
              refine ⟨k2.later.trans ge.later, fun l hl hs' q hq => ?_⟩
              have hy : y ≠ st.next := Nat.ne_of_lt (w.lt y q hq)
              have ky := (((sa.k y).trans (c1 y (hn ▸ hy))).trans (hs.k y)).trans (u1 y hy)
              exact ((K.fate ky.later (fun _ => ky) _).trans ((ge.fate y).weak (fun _ _ _ _ => trivial))).2 l hl hs' q hq
            refine ⟨_, G2, F, fun fr => ?_⟩
            have sf : Step b { b with fresh := fr } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)
            have wf := sf.wf ge.wf
            have gx := gd (.destroyE st.next) _ wf trivial
            exact (Fd.post G2 F sf).trans (G2.later.trans sf.later) gx.later gx.dry ((kill_fd g n).1 _ _ wf x)
          split
          · rename_i hk
            obtain ⟨c1, c2, c3, c4, c5, r, c6, c7, c8, c9, _⟩ := create_ok g par t w
            have kc := c1 x hne
            suffices h : ∀ b, Step (create g par t st) b → Fd x st (attach par st.next b) by
              apply h
              split
              · rename_i f fs _ hf
                refine step_q rfl rfl rfl id rfl rfl rfl (fun q hq e he => ?_)
                rcases List.mem_cons.mp hq with hq | hq
                · subst hq
                  rcases List.mem_append.mp he with he | he
                  · exact .inl ⟨f, by simp [hf], he⟩
                  · exact .inr (by rw [List.mem_singleton.mp he]; exact ⟨r, c6, c7.trans hk⟩)
                · exact .inl ⟨q, by simp [hf, hq], he⟩
              · refine scheduleE_step _ _ _ (fun _ hq => ?_)
                obtain ⟨⟨q, h1, _, h2, _⟩, _⟩ := hq
                rw [c6] at h1; cases h1; exact h2 ((status_nc (by rw [c9]; simp)).trans c9)
            intro b hb
            exact .k (fun _ => (kc.trans (hb.k x)).trans ((attach_step _ _ _).k x))
          · have se := ensure_step st
            obtain ⟨_, r1, r2, r3⟩ := run (ensure st) _ se se.next ((ensure_exc st).trans h0) (.refl _) ((ensure_exc st).trans h0)
            split
            · exact r3 (go g n _ _).fresh
            · exact .post r1 r2 (attach_step _ _ _)
          · obtain ⟨_, r1, r2, r3⟩ := run st { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } (.refl _) rfl h0 (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)) h0
            split
            · exact r3 st.fresh
            · exact .post r1 r2 (attachS_step _ _ _ _)
    | destroyE e => exact (kill_fd g (n + 1)).1 e st w x
    | kill cs => exact (kill_fd g (n + 1)).2 cs st w x
    | fsync =>
      unfold go; split
      · exact (Step.refl st).fd x
      · dsimp only
        have s : Step st { st with nfl := st.nfl + 1 } := step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)
        have F1 : Fd x st (go g n .flush { st with nfl := st.nfl + 1 }) := st' .flush w s h0 trivial
        have g1 := (Good.step (P := fun _ => False) w s).trans (fun w => gd .flush _ w trivial)
        split
        · exact F1
        · exact .post g1 F1 (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl))
    | flush =>
      unfold go; split
      · exact (Step.refl st).fd x
      · rename_i b _
        dsimp only
        have F1 : Fd x st (go g n .loop (openB b st)) := st' .loop w (openB_step b st) ((openB_exc b st).trans h0) trivial
        have g1 := (Good.step (P := fun _ => False) w (openB_step b st)).trans (fun w => gd .loop _ w trivial)
        split
        · exact F1
        · rename_i hx
          have x1 := (commitB_exc _).trans (not_exc hx)
          have wc := (commitB_step (go g n .loop (openB b st))).wf g1.wf
          have g2 := (Good.step (P := fun _ => False) g1.wf (commitB_step _)).trans (fun w => gd .users _ w trivial)
          have F2 := Fd.seq g1 g2 F1 (st' .users g1.wf (commitB_step _) x1 trivial)
          have G2 := g1.trans (fun _ => g2)
          split
          · exact F2
          · rename_i hx2
            have ht := tail_step (go g n .users (commitB (go g n .loop (openB b st))))
            exact .seq G2 ((Good.step (P := fun _ => False) G2.wf ht).trans (fun w => gd .flush _ w trivial)) F2 (st' .flush G2.wf ht (not_exc hx2) trivial)
    | loop =>
      unfold go; split
      · exact (Step.refl st).fd x
      · split
        · split
          · exact (raise_step st).fd x
          · dsimp only
            have s : Step st (resolveL st.sched { st with count := st.count + 1 }) :=
              Step.trans (b := { st with count := st.count + 1 }) (step_q rfl rfl rfl id rfl rfl rfl (fr_same rfl)) (resolveL_step _ _)
            have F1 : Fd x st (go g n .trav (resolveL st.sched { st with count := st.count + 1 })) := st' .trav w s ((resolveL_exc _ _).trans h0) trivial
            have g1 := (Good.step (P := fun _ => False) w s).trans (fun w => gd .trav _ w trivial)
            split
            · exact F1
            · rename_i hx
              have ht := recollect_step (go g n .trav (resolveL st.sched { st with count := st.count + 1 }))
              exact .seq g1 ((Good.step (P := fun _ => False) g1.wf ht).trans (fun w => gd .loop _ w trivial)) F1 (st' .loop g1.wf ht ((recollect_exc _).trans (not_exc hx)) trivial)
        · exact (Step.refl st).fd x
    | evals l =>
      cases l with
      | nil => unfold go; exact (Step.refl st).fd x
      | cons q l =>
        unfold go; split
        · exact ih (.evals l) st w trivial h0 x
        · dsimp only
          have g1 := gd (.spawn q.1 q.2) st w trivial
          have F1 := ih (.spawn q.1 q.2) st w trivial h0 x
          split
          · exact F1
          · rename_i hx
            exact .seq g1 (gd (.evals l) _ g1.wf trivial) F1 (ih (.evals l) _ g1.wf trivial (not_exc hx) x)
    | trav =>
      unfold go; dsimp only
      have g1 := gd (.evals (g.evals st)) st w trivial
      have F1 := ih (.evals (g.evals st)) st w trivial h0 x
      split
      · exact F1
      · rename_i hx
        exact .seq g1 (gd .trav1 _ g1.wf trivial) F1 (ih .trav1 _ g1.wf trivial (not_exc hx) x)
    | users =>
      unfold go; dsimp only
      have g1 := gd (.evals (g.evals st)) st w trivial
      have F1 := ih (.evals (g.evals st)) st w trivial h0 x
      split
      · exact F1
      · rename_i hx
        exact .seq g1 (gd .users1 _ g1.wf trivial) F1 (ih .users1 _ g1.wf trivial (not_exc hx) x)
    | trav1 =>
      unfold go; split
      · exact (Step.refl st).fd x
      · rename_i f fs hf
        split
        · split
          · exact st' .trav w (fr_step hf (fun _ h => h)) h0 trivial
          · rename_i c _
            dsimp only
            have g1 := gd (.visit c) st w trivial
            have F1 := ih (.visit c) st w trivial h0 x
            split
            · exact F1
            · rename_i hx
              exact .seq g1 (gd .trav _ g1.wf trivial) F1 (ih .trav _ g1.wf trivial (not_exc hx) x)
        · split
          · refine st' .trav w (Step.trans (fr_step hf ?_) (clean_step _ _)) ((upE_exc _ _ _).trans h0) trivial; exact fun _ h => h
          · split
            · refine st' .trav w (Step.trans (fr_step hf ?_) (clean_step _ _)) ((upE_exc _ _ _).trans h0) trivial; exact fun _ h => h
            · exact st' .trav w (fr_step hf (fun _ h => h)) h0 trivial
          · exact (Step.refl st).fd x
    | visit c =>
      have push : ∀ a : TS V X R, Step a (enter c a) := fun a => upF_step _ a (fun _ => rfl)
      have skip : Step st (pass c st) := upF_step _ st (fun _ => rfl)
      -- a visit that runs nothing raises no exception, so `Fate` is enough
      have G := go_good g (n + 1) (.visit c) st w trivial
      have calm : (go g (n + 1) (.visit c) st).exc = false → Fd x st (go g (n + 1) (.visit c) st) := fun h => .inr (fun l hl hs r hr => by
        rcases (G.fate x).2 l hl hs r hr with ⟨_, _, k | k⟩ | ⟨k0, r', k1, k2, _, k3⟩
        · exact .inl k
        · unfold Bad at k; rw [h] at k; cases k
        · exact .inr ⟨k0, r', k1, k2.2.2.1, k2.2.2.2.2, k3.imp id (·.2.1)⟩)
      cases hr : st.effs c with
      | none => unfold go; rw [hr]; exact skip.fd x
      | some r =>
        obtain ⟨r1, hr1, hs1⟩ := ((push st).k c).rec' r hr
        have sd := isDirty_step g c (enter c st)
        have xe : (enter c st).exc = false := (upF_exc _ st).trans h0
        have xd : (isDirty g c (enter c st)).2.exc = false := (isDirty_exc ..).trans xe
        revert calm; clear G
        unfold go; rw [hr]; dsimp only
        intro calm
        split
        · exact skip.fd x
        · split
          · exact skip.fd x
          · split
            · exact ((push st).trans (clean_step c _)).fd x
            · rename_i hbr
              split
              · rename_i h1 h2 h3
                rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hbr, ite_eq_left h3] at calm
                exact calm ((upF_exc _ _).trans xe)
              · split
                · rename_i hd
                  exact st' (.runE c) w ((push st).trans sd) xd (fun q hq => by
                    obtain ⟨q', h1, h2⟩ := (sd.k c).rec' r1 hr1
                    rw [h1] at hq; cases hq
                    exact ⟨isDirty_back g hd, by rw [h2.1, hs1.1]; simpa using hbr⟩)
                · exact ((push st).trans sd).fd x
    | users1 =>
      unfold go; split
      · exact (Step.refl st).fd x
      · rename_i f fs hf
        split
        · exact (Step.refl st).fd x
        · rename_i e es he
          dsimp only
          have s1 : Step st { st with frames := { f with effs := es } :: fs } := fr_step hf (fun x hx => by rw [he]; exact List.mem_cons_of_mem _ hx)
          obtain ⟨r, hr, hk⟩ := w.us f (by simp [hf]) e (by simp [he])
          split
          · have sd := isDirty_step g e { st with frames := { f with effs := es } :: fs }
            have xd : (isDirty g e { st with frames := { f with effs := es } :: fs }).2.exc = false := (isDirty_exc ..).trans h0
            split
            · rename_i hd
              have pr : Pre (.runE e) (isDirty g e { st with frames := { f with effs := es } :: fs }).2 := fun q hq => by
                obtain ⟨q', h1, h2⟩ := (sd.k e).rec' r hr
                rw [h1] at hq; cases hq
                exact ⟨isDirty_back g hd, by rw [h2.1, hk]; rfl⟩
              have F1 := st' (.runE e) w (s1.trans sd) xd pr
              have g1 := (Good.step (P := fun _ => False) w (s1.trans sd)).trans (fun w => gd (.runE e) _ w pr)
              split
              · exact F1
              · rename_i hx
                exact .seq g1 (gd .users _ g1.wf trivial) F1 (ih .users _ g1.wf trivial (not_exc hx) x)
            · exact st' .users w (s1.trans sd) xd trivial
          · exact st' .users w s1 h0 trivial

/-- An operation leaves an effect alone that it does not run and does not destroy, before `settle`. -/
theorem opGo_fd (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (h0 : st.exc = false) (x : Nat) : Fd x st (opGo g n o st) := by
  cases o with
  | set i v => exact (wr_step g i v st).fd x
  | assign j v => exact (asg_step g j v st).fd x
  | get s => exact (rd_step g _ s st).fd x
  | flush => exact go_fd g n .fsync st w trivial h0 x
  | mount t =>
    show Fd x st (if g.kind t = .root then _ else _); split
    · exact go_fd g n (.spawn none t) st w trivial h0 x
    · exact (Step.refl st).fd x
  | mountAt p t =>
    show Fd x st (if st.live p then _ else _); split
    · exact go_fd g n (.spawn (some p) t) st w trivial h0 x
    · exact (Step.refl st).fd x
  | destroy e =>
    have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
    exact .pre s (go_good g n (.destroyE e) _ (s.wf w) trivial) ((kill_fd g n).1 e _ (s.wf w) x)
  | pause e => exact (pauseE_step e st).fd x
  | resume e => exact (resumeE_step e st).fd x

variable {g}

/-- An operation leaves an effect alone that it does not run and does not destroy, also if an exception ended it: step 3.b of
  sec-flushbatch changes only statuses. -/
theorem step_fd {st : TS V X R} (h : Reach g st) (n : Nat) (o : Op V) (x : Nat) : Fd x st (step g n o st) := by
  obtain ⟨w, _, h0⟩ := reach_wf h
  have f := opGo_fd g n o w h0 x
  have hsx : x ∉ stkE (step g n o st) := stkE_nil (reach_wf (.step n o h)).2.1 x
  have hd : (step g n o st).dry = (opGo g n o st).dry := by show (settle _).dry = _; unfold settle; split <;> rfl
  obtain ⟨e1, e2, _⟩ := settle_eq (opGo g n o st)
  rcases f with f | f
  · exact .inl (hd.trans f)
  · refine .inr (fun l hl hs r hr => ?_)
    have hl : (settle (opGo g n o st)).ev = st.ev ++ l := hl
    rw [e2] at hl
    rcases f l hl hs r hr with k | ⟨_, r', k1, k2, k3, k4⟩
    · exact .inl k
    · obtain ⟨r2, a1, ⟨_, _, b3, _, b5, b6, b7⟩, _⟩ := e1 x r' k1
      exact .inr ⟨hsx, r2, a1, b3.trans k2, b5.trans k3, by rw [b6, b7]; exact k4⟩

theorem runs_fd (ops : List (Nat × Op V)) {st : TS V X R} (h : Reach g st) (x : Nat) : Fd x st (runs g ops st) := by
  induction ops generalizing st with
  | nil => exact (Step.refl st).fd x
  | cons o ops ih =>
    have h1 := Reach.step (g := g) o.1 o.2 h
    have L : ∀ {a : TS V X R} (_ : Reach g a) (os : List (Nat × Op V)), (∃ l, (runs g os a).ev = a.ev ++ l) := fun ha os => (runs_fate os ha x).2.1
    have D : ∀ (os : List (Nat × Op V)) {a : TS V X R}, Reach g a → a.dry = true → (runs g os a).dry = true := by
      intro os
      induction os with
      | nil => exact fun _ h => h
      | cons o os ih' =>
        intro a ha hd
        refine ih' (.step o.1 o.2 ha) ?_
        have e : (step g o.1 o.2 a).dry = (opGo g o.1 o.2 a).dry := by show (settle _).dry = _; unfold settle; split <;> rfl
        exact e.trans ((opGo_good (g := g) o.1 o.2 (reach_wf ha).1).dry hd)
    rcases step_fd h o.1 o.2 x with f | f
    · exact .inl (D ops h1 f)
    · rcases ih h1 with k | k
      · exact .inl k
      · obtain ⟨l, hl⟩ := (step_fate h o.1 o.2 x).2.1
        obtain ⟨m, hm⟩ := L h1 ops
        refine .inr (fun n hn hs r hr => ?_)
        have hn : (runs g ops (step g o.1 o.2 st)).ev = st.ev ++ n := hn
        have : n = l ++ m := List.append_cancel_left (hn.symm.trans (by rw [hm, hl, List.append_assoc]))
        subst this
        rcases f l hl hs r hr with h1' | ⟨h0, r', h1', h2, h3, h4⟩
        · exact .inl (List.mem_append_left _ h1')
        · rcases k m hm h0 r' h1' with k1 | ⟨k0, q, k1, k2, k3, k4⟩
          · exact .inl (List.mem_append_right _ k1)
          · refine .inr ⟨k0, q, k1, k2.trans h2, k3.trans h3, ?_⟩
            rcases k4 with ⟨b1, b2, b3⟩ | b1
            · rcases h4 with ⟨a1, a2, a3⟩ | a1
              · exact .inl ⟨b1.trans a1, b2.trans a2, by rw [List.filter_append, a3, b3]; rfl⟩
              · exact .inr (b1.trans a1)
            · exact .inr b1

end

end SvelteReactivity.Pkg07Reactivity14
