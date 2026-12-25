/-
  Annex D.1, package 07-reactivity-03: what DestroyEffect does, exactly.

  `destroyEv st e` is a list of events computed from the effect tree of a state: for each child of `e`
  in the order of [[Children]], the abort of its signal (if its last run requested one) and, unless it is
  a root effect, the events of its own destruction; then the teardown of `e`, if it has one, and its
  destruction. `destroyE_exact`: DestroyEffect of `e` adds exactly these events, and changes no effect
  outside the destroyed part of the tree. `destroyE_halts`: DestroyEffect returns, with no new exception.

  Clause references: sec-destroyeffect, sec-destroyeffectchildren, sec-runteardown,
  sec-reactivity-abort-runs, sec-effect-root.
-/
import SvelteReactivity.Pkg07Reactivity03Tree

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V]

section defs
variable (g : MG V X R)

/-- The abort of the signal of effect `c` by DestroyEffectChildren (step 2.a of
  sec-destroyeffectchildren), if its last run requested one. -/
def abortEv (st : MS V X R) (c : Nat) : List (MEv R) :=
  match st.effs c with
  | some r => if r.req then [MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩] else []
  | none => []

/-- The events of DestroyEffect(e) in the effect tree of `st`. -/
def destroyEv (st : MS V X R) (e : Nat) : List (MEv R) :=
  match st.effs e with
  | none => []
  | some r =>
    if r.dead then [] else
    r.kids.flatMap (fun c => abortEv g st c ++
      (if isRootB g st c then [] else if _h : e < c ∧ c < st.next then destroyEv st c else [])) ++
    (if r.td.isSome then [MEv.teardown e] else []) ++ [MEv.destroy e]
termination_by st.next - e

/-- The events of DestroyEffectChildren for the children `cs`. -/
def kidsEv (st : MS V X R) (cs : List Nat) : List (MEv R) :=
  cs.flatMap (fun c => abortEv g st c ++ if isRootB g st c then [] else destroyEv g st c)

/-- The effects that DestroyEffect(e) reaches: `e`, its children, and what it reaches from the children that
  are not root effects. -/
inductive Z (st : MS V X R) : Nat → Nat → Prop where
  | self (e : Nat) : Z st e e
  | root {e c : Nat} {r : ER V X} : st.effs e = some r → r.dead = false → c ∈ r.kids → isRootB g st c = true → Z st e c
  | kid {e c x : Nat} {r : ER V X} : st.effs e = some r → r.dead = false → c ∈ r.kids → isRootB g st c = false →
      Z st c x → Z st e x

/-- The effects that DestroyEffect(e) destroys: `e` and its descendants, stopping at root effects. -/
inductive Under (st : MS V X R) : Nat → Nat → Prop where
  | self {e : Nat} {r : ER V X} : st.effs e = some r → r.dead = false → Under st e e
  | kid {e c x : Nat} {r : ER V X} : st.effs e = some r → r.dead = false → c ∈ r.kids → isRootB g st c = false →
      Under st c x → Under st e x

end defs

variable {g : MG V X R}

theorem TI.lt {st : MS V X R} (hw : WF st) (ht : TI st) {p c : Nat} {r : ER V X} (hr : st.effs p = some r) (hc : c ∈ r.kids) :
    p < c ∧ c < st.next := by
  obtain ⟨rc, h, _⟩ := ht.par p r c hr hc
  exact ⟨hw.kids p r c hr hc, hw.lt h⟩

theorem flatMap_congr' {α β : Type} {l : List α} {f h : α → List β} (H : ∀ a ∈ l, f a = h a) : l.flatMap f = l.flatMap h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [H a (by simp), ih (fun x hx => H x (List.mem_cons_of_mem _ hx))]

theorem destroyEv_eq {st : MS V X R} (hw : WF st) (ht : TI st) {e : Nat} {r : ER V X} (hr : st.effs e = some r)
    (hd : r.dead = false) :
    destroyEv g st e = kidsEv g st r.kids ++ (if r.td.isSome then [MEv.teardown e] else []) ++ [MEv.destroy e] := by
  rw [destroyEv, hr]
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  congr 2
  unfold kidsEv
  apply flatMap_congr'
  intro c hc
  rw [dite_eq_left (ht.lt hw hr hc)]

theorem destroyEv_dead {st : MS V X R} {e : Nat} {r : ER V X} (hr : st.effs e = some r) (hd : r.dead = true) :
    destroyEv g st e = [] := by
  rw [destroyEv, hr]; simp [hd]

theorem Z.le {st : MS V X R} (hw : WF st) {e x : Nat} (h : Z g st e x) : e ≤ x := by
  induction h with
  | self => exact Nat.le_refl _
  | root hr _ hc _ => exact Nat.le_of_lt (hw.kids _ _ _ hr hc)
  | kid hr _ hc _ _ ih => exact Nat.le_trans (Nat.le_of_lt (hw.kids _ _ _ hr hc)) ih

theorem Under.z {st : MS V X R} {e x : Nat} (h : Under g st e x) : Z g st e x := by
  induction h with
  | self => exact .self _
  | kid hr hd hc hk _ ih => exact .kid hr hd hc hk ih

/-- Above an effect that DestroyEffect(e) reaches, other than `e`, is an effect that it reaches. -/
theorem Z.up {st : MS V X R} (hw : WF st) (ht : TI st) {e x : Nat} (h : Z g st e x) :
    x = e ∨ ∃ q rx, st.effs x = some rx ∧ rx.parent = some q ∧ q < x ∧ Z g st e q := by
  induction h with
  | self => exact .inl rfl
  | root hr _ hc _ =>
    obtain ⟨rc, h1, h2⟩ := ht.par _ _ _ hr hc
    exact .inr ⟨_, rc, h1, h2, hw.kids _ _ _ hr hc, .self _⟩
  | kid hr hd hc hk _ ih =>
    rcases ih with ih | ⟨q, rx, h1, h2, h0, h3⟩
    · subst ih
      obtain ⟨rc, h1, h2⟩ := ht.par _ _ _ hr hc
      exact .inr ⟨_, rc, h1, h2, hw.kids _ _ _ hr hc, .self _⟩
    · exact .inr ⟨q, rx, h1, h2, h0, .kid hr hd hc hk h3⟩

/-- The parts of the tree below two children of one effect are disjoint. -/
theorem Z.disj {st : MS V X R} (hw : WF st) (ht : TI st) {p c1 c2 : Nat} {r1 r2 : ER V X} (h1 : st.effs c1 = some r1)
    (h2 : st.effs c2 = some r2) (p1 : r1.parent = some p) (p2 : r2.parent = some p) (l1 : p < c1) (l2 : p < c2)
    (hne : c1 ≠ c2) : ∀ x, Z g st c1 x → Z g st c2 x → False := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
  intro z1 z2
  rcases z1.up hw ht with e1 | ⟨q1, rx, a1, a2, a0, a3⟩
  · subst e1
    rcases z2.up hw ht with e2 | ⟨q2, rx, b1, b2, _, b3⟩
    · exact hne e2
    · rw [h1] at b1; cases b1; rw [p1] at b2; cases b2
      have := b3.le hw; omega
  · rcases z2.up hw ht with e2 | ⟨q2, rx', b1, b2, _, b3⟩
    · subst e2; rw [h2] at a1; cases a1; rw [p2] at a2; cases a2
      have := a3.le hw; omega
    · rw [a1] at b1; cases b1; rw [a2] at b2; cases b2
      exact ih q1 a0 a3 b3

theorem isRootB_congr {a b : MS V X R} {c : Nat} {r r' : ER V X} (h : a.effs c = some r) (h' : b.effs c = some r')
    (ht : r'.t = r.t) : isRootB g b c = isRootB g a c := by
  unfold isRootB; rw [h, h']; simp only [ht]

/-- What DestroyEffect(e) reaches, and its events, depend only on the records of the effects that it reaches;
  of the record of `e` itself, not on the signal. -/
theorem destroyEv_congr {a b : MS V X R} (hw : WF a) (ht : TI a) (hw' : WF b) (ht' : TI b) (_hn : b.next = a.next) :
    ∀ m e, a.next - e ≤ m → (∃ r r', a.effs e = some r ∧ b.effs e = some r' ∧ r'.dead = r.dead ∧ r'.td = r.td ∧ r'.kids = r.kids) →
      (∀ x, x ≠ e → Z g a e x → b.effs x = a.effs x) →
      destroyEv g b e = destroyEv g a e ∧ ∀ x, Z g b e x → Z g a e x := by
  intro m
  induction m with
  | zero =>
    intro e hm ⟨r, _, hr, _⟩ _
    have := hw.lt hr; omega
  | succ m ih =>
    intro e hm ⟨r, r', hr, hr', hd, htd, hk⟩ hx
    cases hdead : r.dead with
    | true =>
      rw [destroyEv_dead hr hdead, destroyEv_dead hr' (hd.trans hdead)]
      refine ⟨rfl, fun x hz => ?_⟩
      cases hz with
      | self => exact .self _
      | root h1 h2 => rw [hr'] at h1; cases h1; rw [hd, hdead] at h2; cases h2
      | kid h1 h2 => rw [hr'] at h1; cases h1; rw [hd, hdead] at h2; cases h2
    | false =>
      have kidsame : ∀ c ∈ r.kids, b.effs c = a.effs c ∧ isRootB g b c = isRootB g a c ∧ ∃ rc, a.effs c = some rc := by
        intro c hc
        have hlt := ht.lt hw hr hc
        obtain ⟨rc, h1, _⟩ := ht.par e r c hr hc
        have hs : b.effs c = a.effs c := by
          refine hx c (by omega) ?_
          cases hroot : isRootB g a c with
          | true => exact .root hr hdead hc hroot
          | false => exact .kid hr hdead hc hroot (.self _)
        exact ⟨hs, by unfold isRootB; rw [hs], rc, h1⟩
      have kid : ∀ c ∈ r.kids, isRootB g a c = false → destroyEv g b c = destroyEv g a c ∧ ∀ x, Z g b c x → Z g a c x := by
        intro c hc hroot
        have hlt := ht.lt hw hr hc
        obtain ⟨hs, _, rc, h1⟩ := kidsame c hc
        exact ih c (by omega) ⟨rc, rc, h1, by rw [hs]; exact h1, rfl, rfl, rfl⟩
          (fun x _ hz => hx x (by have := hz.le hw; omega) (.kid hr hdead hc hroot hz))
      refine ⟨?_, fun x hz => ?_⟩
      · rw [destroyEv_eq hw ht hr hdead, destroyEv_eq hw' ht' hr' (hd.trans hdead), htd, hk]
        congr 2
        unfold kidsEv
        apply flatMap_congr'
        intro c hc
        obtain ⟨hs, hroot, _⟩ := kidsame c hc
        have : abortEv g b c = abortEv g a c := by unfold abortEv; rw [hs]
        rw [this, hroot]
        cases h : isRootB g a c with
        | true => rfl
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [(kid c hc h).1]
      · cases hz with
        | self => exact .self _
        | root h1 h2 h3 h4 =>
          rw [hr'] at h1; cases h1; rw [hk] at h3
          exact .root hr hdead h3 ((kidsame _ h3).2.1 ▸ h4)
        | kid h1 h2 h3 h4 h5 =>
          rw [hr'] at h1; cases h1; rw [hk] at h3
          have h4' := (kidsame _ h3).2.1 ▸ h4
          exact .kid hr hdead h3 h4' ((kid _ h3 h4').2 _ h5)

/-- What DestroyEffectChildren reaches from child `c`. -/
def ZK (g : MG V X R) (st : MS V X R) (c x : Nat) : Prop := x = c ∨ (isRootB g st c = false ∧ Z g st c x)

theorem ZK.z {st : MS V X R} {c x : Nat} (h : ZK g st c x) : Z g st c x := by
  rcases h with h | ⟨_, h⟩
  · subst h; exact .self _
  · exact h

theorem kidsEv_congr {a b : MS V X R} (hw : WF a) (ht : TI a) (hw' : WF b) (ht' : TI b) (hn : b.next = a.next) {cs : List Nat}
    (h : ∀ c ∈ cs, (∃ r, a.effs c = some r) ∧ ∀ x, ZK g a c x → b.effs x = a.effs x) : kidsEv g b cs = kidsEv g a cs := by
  unfold kidsEv
  apply flatMap_congr'
  intro c hc
  obtain ⟨⟨r, hr⟩, hx⟩ := h c hc
  have hs := hx c (.inl rfl)
  have h1 : abortEv g b c = abortEv g a c := by unfold abortEv; rw [hs]
  have h2 : isRootB g b c = isRootB g a c := by unfold isRootB; rw [hs]
  rw [h1, h2]
  cases hroot : isRootB g a c with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(destroyEv_congr hw ht hw' ht' hn _ c (Nat.le_refl _) ⟨r, r, hr, by rw [hs]; exact hr, rfl, rfl, rfl⟩
      (fun x _ hz => hx x (.inr ⟨hroot, hz⟩))).1]

section exact
variable {g : OG V X R}

theorem nb_stable (hg : g.Std) : Stable g NB (fun _ => True) (fun _ => True) := by
  constructor
  case tear => intro st e _ h; rw [tearO_nb h]; exact h
  case start => intro st e _ h _ _; rw [tearO_nb h]; exact h
  case kill => intro st e _ h _; rw [tearO_nb h]; exact h
  case commit => intro st v h; rw [commitO_nb hg]; exact h
  all_goals intros
  all_goals first | trivial | assumption

theorem goO_nb (hg : g.Std) (n : Nat) (t : OT V X) (st : OS V X R) (hw : WF st.m) (hb : TB g t st) (h : NB st) :
    NB (goO g n t st) :=
  (goO_inv (nb_stable hg) n t st hw h (by cases t <;> simp [TP]) hb).1.2.2

/-- The effect of step 2.a of DestroyEffectChildren on the records. -/
theorem abortE_kids (a : MS V X R) (c : Nat) :
    (abortE g.mg .destroy c a).ev = a.ev ++ abortEv g.mg a c ∧
    (∀ x, x ≠ c → (abortE g.mg .destroy c a).effs x = a.effs x) ∧
    (∀ r, a.effs c = some r → ∃ r', (abortE g.mg .destroy c a).effs c = some r' ∧ r'.dead = r.dead ∧ r'.td = r.td ∧
      r'.kids = r.kids ∧ r'.t = r.t ∧ r'.parent = r.parent) ∧
    (abortE g.mg .destroy c a).next = a.next ∧ (abortE g.mg .destroy c a).exc = a.exc := by
  rcases abortE_form g.mg .destroy c a with ⟨h, hn⟩ | ⟨r, hr, hq, h⟩
  · have h0 : abortEv g.mg a c = [] := by
      unfold abortEv
      cases h' : a.effs c with
      | none => rfl
      | some r => simp [hn r h']
    rw [h, h0]
    exact ⟨by simp, fun _ _ => rfl, fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · have h0 : abortEv g.mg a c = [MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.mg.x.stale⟩] := by
      unfold abortEv; rw [hr]; simp [hq]
    refine ⟨by rw [h.ev, h0], fun x hx => by rw [h.effs]; simp [oset, hx], fun r' h' => ?_, h.next, h.exc⟩
    rw [hr] at h'; cases h'
    exact ⟨{ r with req := false }, by rw [h.effs]; simp [oset], rfl, rfl, rfl, rfl, rfl⟩

/-- What the exact theorem says of DestroyEffect(e). -/
def ExE (g : OG V X R) (e : Nat) (a b : MS V X R) : Prop :=
  b.ev = a.ev ++ destroyEv g.mg a e ∧ b.next = a.next ∧ a.exc = false ∧
  (∀ x, ¬ Z g.mg a e x → (∀ rx, a.effs x = some rx → e ∉ rx.kids) → b.effs x = a.effs x)

/-- What it says of DestroyEffectChildren for the children `cs`. -/
def ExK (g : OG V X R) (cs : List Nat) (a b : MS V X R) : Prop :=
  b.ev = a.ev ++ kidsEv g.mg a cs ∧ b.next = a.next ∧ a.exc = false ∧
  (∀ x, (∀ c ∈ cs, ¬ ZK g.mg a c x) → b.effs x = a.effs x)

/-- **DestroyEffect and DestroyEffectChildren, exactly**: if no exception propagates at the end, they add
  the events of `destroyEv` and `kidsEv` and change no other part of the tree. -/
theorem destroy_exact (hg : g.Std) : ∀ (n : Nat),
    (∀ (e : Nat) (st : OS V X R), WF st.m → TI st.m → NB st → (∃ r, st.m.effs e = some r) →
      (goO g n (.destroyE e) st).m.exc = false → ExE g e st.m (goO g n (.destroyE e) st).m) ∧
    (∀ (p : Nat) (cs : List Nat) (st : OS V X R), WF st.m → TI st.m → NB st → cs.Nodup →
      (∀ c ∈ cs, Un st.m c ∧ p < c ∧ ∃ rc, st.m.effs c = some rc ∧ rc.parent = some p) →
      (goO g n (.destroyKids cs) st).m.exc = false → ExK g cs st.m (goO g n (.destroyKids cs) st).m) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ h => (by cases h)⟩
  | succ n ih =>
    refine ⟨fun e st hw ht hb ⟨r, hr⟩ hx => ?_, fun p cs st hw ht hb hnd hcs hx => ?_⟩
    · rw [goO] at hx ⊢
      simp only [hr] at hx ⊢
      cases hd : r.dead with
      | true =>
        simp only [hd, ↓reduceIte] at hx ⊢
        exact ⟨by rw [destroyEv_dead hr hd]; simp, rfl, hx, fun _ _ _ => rfl⟩
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        have r0 := (clearKids_e1 e st.m).rs hw ht
        have hcu := clearKids_un hw ht hr
        have hce : (clearKids e st.m) = { st.m with effs := oset st.m.effs e { r with kids := [] } } := by
          unfold clearKids; rw [hr]
        have cne : ∀ x, x ≠ e → (clearKids e st.m).effs x = st.m.effs x := by
          intro x hx; rw [hce]; simp [oset, hx]
        have ce : (clearKids e st.m).effs e = some { r with kids := [] } := by rw [hce]; simp [oset]
        have cnext : (clearKids e st.m).next = st.m.next := by rw [hce]
        have cev : (clearKids e st.m).ev = st.m.ev := by rw [hce]
        have cexc : (clearKids e st.m).exc = st.m.exc := by rw [hce]
        have hk1 := goO_nb hg n (.destroyKids r.kids) (st.up (clearKids e)) r0.1 trivial hb
        rw [tearO_nb hk1] at hx ⊢
        -- the exception flag of the steps after the children
        have tq := teardownE_form g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m
        have markx : ∀ m : MS V X R, (markDead e m).exc = m.exc ∧ (markDead e m).next = m.next := by
          intro m; unfold markDead kill unlink
          constructor <;> (repeat' split) <;> rfl
        have tx : ∀ (m : MS V X R), (teardownE g.mg e m).exc = m.exc ∧ (teardownE g.mg e m).next = m.next := by
          intro m
          rcases teardownE_form g.mg e m with ⟨h, _⟩ | ⟨_, _, _, h⟩
          · rw [h]; exact ⟨rfl, rfl⟩
          · exact ⟨h.exc, h.next⟩
        have hx1 : (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.exc = false := by
          have := hx
          simp only [OS.up] at this
          rw [(markx _).1, (tx _).1] at this
          exact this
        obtain ⟨k1, k2, k3, k4⟩ := (ih.2 e r.kids (st.up (clearKids e)) r0.1 r0.2.1 hb (ht.nodup e r hr)
          (fun c hc => by
            obtain ⟨rc, h1, h2⟩ := ht.par e r c hr hc
            have hlt := hw.kids e r c hr hc
            exact ⟨(hcu c hc).1, hlt, rc, by show (clearKids e st.m).effs c = _; rw [cne c (by omega)]; exact h1, h2⟩)
          hx1)
        have kin : ∀ c ∈ r.kids, ∀ x, ZK g.mg st.m c x → x ≠ e := by
          intro c hc x hz
          have := hz.z.le hw; have := hw.kids e r c hr hc; omega
        have kev : kidsEv g.mg (clearKids e st.m) r.kids = kidsEv g.mg st.m r.kids :=
          kidsEv_congr hw ht r0.1 r0.2.1 cnext (fun c hc => by
            obtain ⟨rc, h1, _⟩ := ht.par e r c hr hc
            exact ⟨⟨rc, h1⟩, fun x hz => cne x (kin c hc x hz)⟩)
        -- what the children reach in the state after step 1 is what they reach before
        have zback : ∀ c ∈ r.kids, ∀ x, ZK g.mg (clearKids e st.m) c x → ZK g.mg st.m c x := by
          intro c hc x hz
          have hlt := hw.kids e r c hr hc
          obtain ⟨rc, h1, _⟩ := ht.par e r c hr hc
          have hc' : (clearKids e st.m).effs c = st.m.effs c := cne c (by omega)
          rcases hz with hz | ⟨h2, h3⟩
          · exact .inl hz
          · refine .inr ⟨by rw [← h2]; unfold isRootB; rw [hc'], ?_⟩
            exact (destroyEv_congr (g := g.mg) hw ht r0.1 r0.2.1 cnext _ c (Nat.le_refl _)
              ⟨rc, rc, h1, by rw [hc']; exact h1, rfl, rfl, rfl⟩
              (fun y _ hy => cne y (by have := hy.le hw; omega))).2 x h3
        have he1 : (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.effs e = some { r with kids := [] } := by
          rw [k4 e (fun c hc hz => kin c hc e (zback c hc e hz) rfl)]; exact ce
        -- the teardown and step 6
        have t1 : (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m).ev =
            (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.ev ++ (if r.td.isSome then [MEv.teardown e] else []) ∧
            (∃ q, (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m).effs e = some q) ∧
            ∀ x, x ≠ e → (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m).effs x =
              (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.effs x := by
          rcases tq with ⟨h, h'⟩ | ⟨q, hq, hs, h⟩
          · have := h' _ he1
            simp only at this
            rw [h, this]; exact ⟨by simp, ⟨_, he1⟩, fun _ _ => rfl⟩
          · rw [he1] at hq; cases hq
            simp only at hs
            refine ⟨by rw [h.ev, hs]; rfl, ⟨_, by rw [h.effs]; exact oset_same _ _ _⟩, fun x hx => by rw [h.effs]; simp [oset, hx]⟩
        obtain ⟨t2, ⟨q, t3⟩, t4⟩ := t1
        have m1 : (markDead e (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m)).ev =
            (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m).ev ++ [MEv.destroy e] := markDead_ev t3
        have dEv := destroyEv_eq (g := g.mg) hw ht hr hd
        refine ⟨?_, ?_, ?_, fun x hz hkx => ?_⟩
        · show (markDead e (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m)).ev = _
          rw [m1, t2, k1, dEv]
          show (clearKids e st.m).ev ++ kidsEv g.mg (clearKids e st.m) r.kids ++ _ ++ _ = _
          rw [kev, cev]; simp only [List.append_assoc]
        · show (markDead e (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m)).next = _
          rw [(markx _).2, (tx _).2, k2]; exact cnext
        · rw [← cexc]; exact k3
        · have hne : x ≠ e := fun h => hz (h ▸ .self _)
          have hx3 : (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.effs x = st.m.effs x := by
            rw [k4 x (fun c hc hzc => hz ?_)]
            · exact cne x hne
            · rcases zback c hc x hzc with h | ⟨h1, h2⟩
              · subst h
                cases hroot : isRootB g.mg st.m x with
                | true => exact .root hr hd hc hroot
                | false => exact .kid hr hd hc hroot (.self _)
              · exact .kid hr hd hc h1 h2
          have hx4 := (t4 x hne).trans hx3
          -- step 6 changes only the record of `e` and the [[Children]] list that has `e`
          show (markDead e (teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m)).effs x = _
          generalize teardownE g.mg e (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m = M at t3 hx4 ⊢
          have hu : (unlink e M).effs x = st.m.effs x := by
            unfold unlink; rw [t3]
            dsimp only
            split
            · rename_i p _
              split
              · rename_i rp hrp
                by_cases hxp : x = p
                · subst hxp
                  rw [hrp] at hx4
                  have hnot := hkx rp hx4.symm
                  have : rp.kids.filter (fun y => decide (y ≠ e)) = rp.kids :=
                    List.filter_eq_self.mpr (fun y hy => by
                      have : y ≠ e := fun h => hnot (h ▸ hy)
                      simpa using this)
                  simp only [oset, ↓reduceIte, this]
                  exact hx4
                · simp [oset, hxp, hx4]
              · exact hx4
            · exact hx4
          unfold markDead kill
          split
          · simp [oset, hne, hu]
          · exact hu
    · cases cs with
      | nil =>
        rw [goO] at hx ⊢
        exact ⟨by simp [kidsEv], rfl, hx, fun _ _ => rfl⟩
      | cons c cs =>
        obtain ⟨u1, u2, rc, u3, u4⟩ := hcs c (by simp)
        obtain ⟨a1, a2, a3, a4, a5⟩ := abortE_kids (g := g) st.m c
        obtain ⟨rc1, b1, b2, b3, b4, b5, b6⟩ := a3 rc u3
        have r1 := (abortE_e1 g.mg .destroy c st.m).rs hw ht
        have hroot1 : isRootB g.mg st.m c = (g.kind rc1.t == .root) := by unfold isRootB; rw [u3, b5]; rfl
        have hndc := List.nodup_cons.mp hnd
        -- the rest, from a state `b` in which only what `c` reaches has changed
        have rest : ∀ (b : OS V X R), Rs [c] st.m b.m → NB b → b.m.next = st.m.next →
            (∀ x, ¬ ZK g.mg st.m c x → b.m.effs x = st.m.effs x) →
            b.m.ev = st.m.ev ++ (abortEv g.mg st.m c ++ if isRootB g.mg st.m c then [] else destroyEv g.mg st.m c) →
            (goO g n (.destroyKids cs) b).m.exc = false →
            (b.m.exc = false → st.m.exc = false) → ExK g (c :: cs) st.m (goO g n (.destroyKids cs) b).m := by
          intro b rb hnb hnext hsame hev hx' hexc
          have nz : ∀ c' ∈ cs, ∀ x, Z g.mg st.m c' x → ¬ ZK g.mg st.m c x := by
            intro c' hc' x hz hzc
            obtain ⟨_, w2, rc', w3, w4⟩ := hcs c' (List.mem_cons_of_mem _ hc')
            exact Z.disj hw ht u3 w3 u4 w4 u2 w2 (fun h => hndc.1 (h ▸ hc')) x hzc.z hz
          have hs' : ∀ c' ∈ cs, b.m.effs c' = st.m.effs c' := fun c' hc' => hsame c' (nz c' hc' c' (.self _))
          obtain ⟨k1, k2, k3, k4⟩ := ih.2 p cs b rb.1 rb.2.1 hnb hndc.2 (fun c' hc' => by
            obtain ⟨w1, w2, rc', w3, w4⟩ := hcs c' (List.mem_cons_of_mem _ hc')
            exact ⟨rb.2.2.2.un w1 (hw.lt w3), w2, rc', by rw [hs' c' hc']; exact w3, w4⟩) hx'
          have kev : kidsEv g.mg b.m cs = kidsEv g.mg st.m cs :=
            kidsEv_congr hw ht rb.1 rb.2.1 hnext (fun c' hc' => by
              obtain ⟨_, _, rc', w3, _⟩ := hcs c' (List.mem_cons_of_mem _ hc')
              exact ⟨⟨rc', w3⟩, fun x hz => hsame x (nz c' hc' x hz.z)⟩)
          refine ⟨?_, k2.trans hnext, hexc k3, fun x hz => ?_⟩
          · rw [k1, kev, hev]
            simp only [kidsEv, List.flatMap_cons, List.append_assoc]
          · rw [k4 x (fun c' hc' hz' => hz c' (List.mem_cons_of_mem _ hc') ?_)]
            · exact hsame x (hz c (by simp))
            · rcases hz' with h | ⟨h1, h2⟩
              · exact .inl h
              · obtain ⟨_, _, rc', w3, _⟩ := hcs c' (List.mem_cons_of_mem _ hc')
                refine .inr ⟨by rw [← h1]; unfold isRootB; rw [hs' c' hc'], ?_⟩
                exact (destroyEv_congr (g := g.mg) hw ht rb.1 rb.2.1 hnext _ c' (Nat.le_refl _)
                  ⟨rc', rc', w3, by rw [hs' c' hc']; exact w3, rfl, rfl, rfl⟩ (fun y _ hy => hsame y (nz c' hc' y hy))).2 x h2
        rw [goO] at hx ⊢
        have he : (st.up (abortE g.mg .destroy c)).m.effs c = some rc1 := b1
        simp only [he] at hx ⊢
        by_cases hk : g.kind rc1.t = .root
        · simp only [hk, ↓reduceIte] at hx ⊢
          have hrt : isRootB g.mg st.m c = true := by rw [hroot1, hk]; rfl
          have hd : detach c (abortE g.mg .destroy c st.m) = { abortE g.mg .destroy c st.m with
              effs := oset (abortE g.mg .destroy c st.m).effs c { rc1 with parent := none } } := by
            unfold detach; rw [b1]
          refine rest ((st.up (abortE g.mg .destroy c)).up (detach c)) (r1.tr hw (detach_rs r1.1 r1.2.1 (r1.2.2.2.un u1 (hw.lt u3)))) hb ?_ ?_ ?_ hx ?_
          · show (detach c (abortE g.mg .destroy c st.m)).next = _; rw [hd]; exact a4
          · intro x hz
            have hne : x ≠ c := fun h => hz (.inl h)
            show (detach c (abortE g.mg .destroy c st.m)).effs x = _
            rw [hd]; simp [oset, hne, a2 x hne]
          · show (detach c (abortE g.mg .destroy c st.m)).ev = _
            rw [hd, hrt]; simp [a1]
          · intro h
            have : (detach c (abortE g.mg .destroy c st.m)).exc = false := h
            rw [hd] at this; rw [← a5]; exact this
        · simp only [hk, ↓reduceIte] at hx ⊢
          have hrt : isRootB g.mg st.m c = false := by rw [hroot1]; simpa using hk
          have r2 := goO_ti (g := g) n (.destroyE c) (st.up (abortE g.mg .destroy c)) r1.1 r1.2.1 trivial trivial
          have hb2 := goO_nb hg n (.destroyE c) (st.up (abortE g.mg .destroy c)) r1.1 trivial hb
          have hw2 : ∀ {b : MS V X R}, Rs [] st.m b → Rs [c] st.m b :=
            fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.kids, fun x r hr hu _ => h.2.2.2.par x r hr hu (by simp)⟩
          -- the exception flag after DestroyEffect(c)
          have hx2 : (goO g n (.destroyE c) (st.up (abortE g.mg .destroy c))).m.exc = false := by
            obtain ⟨_, _, k3, _⟩ := ih.2 p cs _ r2.1 r2.2.1 hb2 hndc.2 (fun c' hc' => by
              obtain ⟨w1, w2, rc', w3, w4⟩ := hcs c' (List.mem_cons_of_mem _ hc')
              have hne : c' ≠ c := fun h => hndc.1 (h ▸ hc')
              have hu1 : Un (abortE g.mg .destroy c st.m) c' := r1.2.2.2.un w1 (hw.lt w3)
              have hl1 : c' < (abortE g.mg .destroy c st.m).next := by rw [a4]; exact hw.lt w3
              obtain ⟨r', k1, k2⟩ := r2.2.2.2.par c' rc' (by show (abortE g.mg .destroy c st.m).effs c' = _; rw [a2 c' hne]; exact w3) hu1 (by simp [xs])
              exact ⟨r2.2.2.2.un hu1 hl1, w2, r', k1, k2.trans w4⟩) hx
            exact k3
          obtain ⟨k1, k2, k3, k4⟩ := ih.1 c (st.up (abortE g.mg .destroy c)) r1.1 r1.2.1 hb ⟨rc1, b1⟩ hx2
          have cg := destroyEv_congr (g := g.mg) hw ht r1.1 r1.2.1 a4 _ c (Nat.le_refl _)
            ⟨rc, rc1, u3, b1, b2, b3, b4⟩ (fun x hx _ => a2 x hx)
          refine rest _ (hw2 (r1.tr hw r2)) hb2 (k2.trans a4) ?_ ?_ hx (fun _ => ?_)
          · intro x hz
            have hne : x ≠ c := fun h => hz (.inl h)
            rw [k4 x (fun h => hz (.inr ⟨hrt, cg.2 x h⟩)) (fun rx hrx => r1.2.2.2.un u1 (hw.lt u3) x rx hrx)]
            exact a2 x hne
          · rw [k1]
            show (abortE g.mg .destroy c st.m).ev ++ destroyEv g.mg (abortE g.mg .destroy c st.m) c = _
            rw [a1, cg.1, hrt]; simp
          · rw [← a5]; exact k3

/-- A task ends with the same result for every amount of fuel from some amount on, creates no effect, and
  raises no exception. -/
def Halts (g : OG V X R) (t : OT V X) (st : OS V X R) : Prop :=
  ∃ N res, (∀ n, N ≤ n → goO g n t st = res) ∧ res.m.exc = st.m.exc ∧ res.m.next = st.m.next

/-- **DestroyEffect returns**, and raises no exception (req reactivity.effect.non-function-return): it
  calls only callable teardowns. -/
theorem destroy_halts (hg : g.Std) : ∀ (m : Nat) (e : Nat) (st : OS V X R), WF st.m → TI st.m → NB st →
    st.m.next - e ≤ m → Halts g (.destroyE e) st := by
  intro m
  induction m with
  | zero =>
    intro e st hw ht hb hm
    have hn : st.m.effs e = none := hw.none e (by omega)
    refine ⟨1, st, fun n hn' => ?_, rfl, rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn'
    rw [Nat.add_comm, goO]; simp only [hn]
  | succ m ih =>
    -- the children
    have kids : ∀ (cs : List Nat) (st : OS V X R), WF st.m → TI st.m → NB st →
        (∀ c ∈ cs, st.m.next - c ≤ m ∧ Un st.m c ∧ c < st.m.next) → Halts g (.destroyKids cs) st := by
      intro cs
      induction cs with
      | nil =>
        intro st _ _ _ _
        refine ⟨1, st, fun n hn' => ?_, rfl, rfl⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn'
        rw [Nat.add_comm, goO]
      | cons c cs ihc =>
        intro st hw ht hb hcs
        have r1 := (abortE_e1 g.mg .destroy c st.m).rs hw ht
        obtain ⟨_, _, _, a4, a5⟩ := abortE_kids (g := g) st.m c
        obtain ⟨u1, u2, u3⟩ := hcs c (by simp)
        have rest : ∀ (b : OS V X R), Rs [c] st.m b.m → NB b → b.m.next = st.m.next → Halts g (.destroyKids cs) b := by
          intro b rb hnb hnx
          refine ihc b rb.1 rb.2.1 hnb (fun x hx => ?_)
          obtain ⟨w1, w2, w3⟩ := hcs x (List.mem_cons_of_mem _ hx)
          exact ⟨by rw [hnx]; exact w1, rb.2.2.2.un w2 w3, by rw [hnx]; exact w3⟩
        have hw2 : ∀ {b : MS V X R}, Rs [] st.m b → Rs [c] st.m b :=
          fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.kids, fun x r hr hu _ => h.2.2.2.par x r hr hu (by simp)⟩
        cases hrc : (st.up (abortE g.mg .destroy c)).m.effs c with
        | none =>
          obtain ⟨N, res, h1, h2, h3⟩ := rest (st.up (abortE g.mg .destroy c)) (hw2 r1) hb a4
          refine ⟨N + 1, res, fun n hn => ?_, h2.trans a5, h3.trans a4⟩
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
          rw [show N + 1 + n = (N + n) + 1 by omega, goO]
          simp only [hrc]; exact h1 _ (by omega)
        | some rc =>
          by_cases hk : g.kind rc.t = .root
          · have dn : (detach c (abortE g.mg .destroy c st.m)).next = st.m.next ∧ (detach c (abortE g.mg .destroy c st.m)).exc = st.m.exc := by
              unfold detach; split <;> exact ⟨a4, a5⟩
            obtain ⟨N, res, h1, h2, h3⟩ := rest ((st.up (abortE g.mg .destroy c)).up (detach c))
              (r1.tr hw (detach_rs r1.1 r1.2.1 (r1.2.2.2.un u2 u3))) hb dn.1
            refine ⟨N + 1, res, fun n hn => ?_, h2.trans dn.2, h3.trans dn.1⟩
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [show N + 1 + n = (N + n) + 1 by omega, goO]
            simp only [hrc, hk, ↓reduceIte]; exact h1 _ (by omega)
          · obtain ⟨N1, res1, h1, h2, h3⟩ := ih c (st.up (abortE g.mg .destroy c)) r1.1 r1.2.1 hb
              (by show (abortE g.mg .destroy c st.m).next - c ≤ m; rw [a4]; exact u1)
            have r2 := goO_ti (g := g) N1 (.destroyE c) (st.up (abortE g.mg .destroy c)) r1.1 r1.2.1 trivial trivial
            have hb2 := goO_nb hg N1 (.destroyE c) (st.up (abortE g.mg .destroy c)) r1.1 trivial hb
            rw [h1 N1 (Nat.le_refl _)] at r2 hb2
            obtain ⟨N2, res2, k1, k2, k3⟩ := rest res1 (hw2 (r1.tr hw r2)) hb2 (h3.trans a4)
            refine ⟨max N1 N2 + 1, res2, fun n hn => ?_, k2.trans (h2.trans a5), k3.trans (h3.trans a4)⟩
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [show max N1 N2 + 1 + n = (max N1 N2 + n) + 1 by omega, goO]
            simp only [hrc, hk, ↓reduceIte]
            rw [h1 _ (by omega)]; exact k1 _ (by omega)
    intro e st hw ht hb hm
    cases hr : st.m.effs e with
    | none =>
      refine ⟨1, st, fun n hn' => ?_, rfl, rfl⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn'
      rw [Nat.add_comm, goO]; simp only [hr]
    | some r =>
      cases hd : r.dead with
      | true =>
        refine ⟨1, st, fun n hn' => ?_, rfl, rfl⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn'
        rw [Nat.add_comm, goO]; simp only [hr, hd, ↓reduceIte]
      | false =>
        have r0 := (clearKids_e1 e st.m).rs hw ht
        have cn : (clearKids e st.m).next = st.m.next ∧ (clearKids e st.m).exc = st.m.exc := by
          unfold clearKids; split <;> exact ⟨rfl, rfl⟩
        obtain ⟨N, res, h1, h2, h3⟩ := kids r.kids (st.up (clearKids e)) r0.1 r0.2.1 hb (fun c hc => by
          have h1 := clearKids_un hw ht hr c hc
          have h2 := hw.kids e r c hr hc
          have h3 := hw.lt hr
          exact ⟨by show (clearKids e st.m).next - c ≤ m; rw [cn.1]; omega, h1⟩)
        have hnb := goO_nb hg N (.destroyKids r.kids) (st.up (clearKids e)) r0.1 trivial hb
        rw [h1 N (Nat.le_refl _)] at hnb
        have tx : (teardownE g.mg e res.m).exc = res.m.exc ∧ (teardownE g.mg e res.m).next = res.m.next := by
          rcases teardownE_form g.mg e res.m with ⟨h, _⟩ | ⟨_, _, _, h⟩
          · rw [h]; exact ⟨rfl, rfl⟩
          · exact ⟨h.exc, h.next⟩
        have markx : ∀ m : MS V X R, (markDead e m).exc = m.exc ∧ (markDead e m).next = m.next := by
          intro m; unfold markDead kill unlink
          constructor <;> (repeat' split) <;> rfl
        refine ⟨N + 1, (tearO g e res).up (markDead e), fun n hn => ?_, ?_, ?_⟩
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
          rw [show N + 1 + n = (N + n) + 1 by omega, goO]
          simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]
          rw [h1 _ (by omega)]
        · rw [tearO_nb hnb]; exact (markx _).1.trans (tx.1.trans (h2.trans cn.2))
        · rw [tearO_nb hnb]; exact (markx _).2.trans (tx.2.trans (h3.trans cn.1))

end exact

end SvelteReactivity.Pkg07Reactivity03
