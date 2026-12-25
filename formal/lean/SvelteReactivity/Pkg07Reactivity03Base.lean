/-
  Annex D.1, package 07-reactivity-03: what the elementary operations of the machine change, and the
  induction over its tasks (`goO_inv`): a property of states that every elementary operation keeps is
  kept by every task.

  Clause references: sec-runeffect, sec-createeffect, sec-destroyeffect, sec-updatereaction.
-/
import SvelteReactivity.Pkg07Reactivity03Machine

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type}

/-- Two states with the same effects, runs in progress, events and exception (an operation on signals,
  the schedule or the records of a run). -/
structure Q (a b : MS V X R) : Prop where
  effs : b.effs = a.effs
  next : b.next = a.next
  stk : b.stk.map Fr.e = a.stk.map Fr.e
  ev : b.ev = a.ev
  exc : b.exc = a.exc

theorem Q.refl (a : MS V X R) : Q a a := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Q.trans {a b c : MS V X R} (h : Q a b) (k : Q b c) : Q a c :=
  ⟨k.effs.trans h.effs, k.next.trans h.next, k.stk.trans h.stk, k.ev.trans h.ev, k.exc.trans h.exc⟩

/-- An operation that starts no run and replaces at most the record of one existing effect, which keeps its
  template, [[Destroyed]] and [[Parent]] and gets no new child. -/
def E1 (a b : MS V X R) : Prop :=
  b.next = a.next ∧ (∀ x ∈ b.stk.map Fr.e, x ∈ a.stk.map Fr.e) ∧
  (b.effs = a.effs ∨ ∃ e r r', a.effs e = some r ∧ b.effs = oset a.effs e r' ∧ r'.t = r.t ∧
    r'.dead = r.dead ∧ r'.kids.Sublist r.kids ∧ r'.parent = r.parent)

/-- Every effect has a number below `next`, also those with a run in progress, and the number of a child is
  greater than that of its parent (sec-createeffect). -/
structure WF (st : MS V X R) : Prop where
  none : ∀ e, st.next ≤ e → st.effs e = Option.none
  kids : ∀ p r c, st.effs p = some r → c ∈ r.kids → p < c
  stk : ∀ x ∈ st.stk.map Fr.e, x < st.next

/-- Effect records persist, with their template; a destroyed effect stays destroyed. -/
def Mono (a b : MS V X R) : Prop :=
  a.next ≤ b.next ∧ ∀ e r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ r'.t = r.t ∧ (r.dead = true → r'.dead = true)

theorem Mono.refl (a : MS V X R) : Mono a a := ⟨Nat.le_refl _, fun _ r h => ⟨r, h, rfl, id⟩⟩
theorem Mono.trans {a b c : MS V X R} (h : Mono a b) (k : Mono b c) : Mono a c := by
  refine ⟨Nat.le_trans h.1 k.1, fun e r hr => ?_⟩
  obtain ⟨r1, h1, t1, d1⟩ := h.2 e r hr
  obtain ⟨r2, h2, t2, d2⟩ := k.2 e r1 h1
  exact ⟨r2, h2, t2.trans t1, fun hd => d2 (d1 hd)⟩

theorem WF.lt {st : MS V X R} (h : WF st) {e : Nat} {r : ER V X} (hr : st.effs e = some r) : e < st.next := by
  rcases Nat.lt_or_ge e st.next with h' | h'
  · exact h'
  · rw [h.none e h'] at hr; cases hr

/-- The effect keeps [[Destroyed]]. -/
def Kd (a b : MS V X R) (e : Nat) : Prop := ∀ r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ r'.dead = r.dead

theorem Kd.refl (a : MS V X R) (e : Nat) : Kd a a e := fun r h => ⟨r, h, rfl⟩
theorem Kd.trans {a b c : MS V X R} {e : Nat} (h : Kd a b e) (k : Kd b c e) : Kd a c e := by
  intro r hr
  obtain ⟨r1, h1, d1⟩ := h r hr
  obtain ⟨r2, h2, d2⟩ := k r1 h1
  exact ⟨r2, h2, d2.trans d1⟩

theorem E1.kd {a b : MS V X R} (h : E1 a b) (x : Nat) : Kd a b x := by
  intro q hq
  obtain ⟨_, _, h | ⟨e, r, r', he, h, _, hd, _, _⟩⟩ := h
  · exact ⟨q, by rw [h]; exact hq, rfl⟩
  · by_cases hx : x = e
    · subst hx; rw [he] at hq; cases hq; exact ⟨r', by simp [h, oset], hd⟩
    · exact ⟨q, by simp [h, oset, hx, hq], rfl⟩

theorem E1.mono {a b : MS V X R} (h : E1 a b) : Mono a b := by
  obtain ⟨hn, _, h | ⟨e, r, r', he, h, ht, hd, _, _⟩⟩ := h
  · exact ⟨Nat.le_of_eq hn.symm, fun x q hq => ⟨q, by rw [h]; exact hq, rfl, id⟩⟩
  · refine ⟨Nat.le_of_eq hn.symm, fun x q hq => ?_⟩
    by_cases hx : x = e
    · subst hx; rw [he] at hq; cases hq; exact ⟨r', by simp [h, oset], ht, fun h => hd.trans h⟩
    · exact ⟨q, by simp [h, oset, hx, hq], rfl, id⟩

theorem E1.wf {a b : MS V X R} (h : E1 a b) (hw : WF a) : WF b := by
  obtain ⟨hn, hs, h⟩ := h
  refine ⟨?_, ?_, fun x hx => by rw [hn]; exact hw.stk x (hs x hx)⟩
  · rcases h with h | ⟨e, r, r', he, h, _⟩
    · intro x hx; rw [h]; exact hw.none x (by omega)
    · intro x hx
      have hxe : x ≠ e := fun h' => by have := hw.lt he; omega
      simp [h, oset, hxe, hw.none x (by omega)]
  · rcases h with h | ⟨e, r, r', he, h, _, _, hk, _⟩
    · intro p q c hq hc; rw [h] at hq; exact hw.kids p q c hq hc
    · intro p q c hq hc
      rw [h] at hq
      by_cases hp : p = e
      · subst hp; simp [oset] at hq; subst hq; exact hw.kids p r c he (hk.subset hc)
      · simp [oset, hp] at hq; exact hw.kids p q c hq hc

theorem E1.refl (a : MS V X R) : E1 a a := ⟨rfl, fun _ h => h, .inl rfl⟩
theorem Q.e1 {a b : MS V X R} (h : Q a b) : E1 a b := ⟨h.next, fun x hx => by rw [h.stk] at hx; exact hx, .inl h.effs⟩
theorem E1.q {a b c : MS V X R} (h : E1 a b) (k : Q b c) : E1 a c := by
  refine ⟨k.next.trans h.1, fun x hx => h.2.1 x (by rw [k.stk] at hx; exact hx), ?_⟩; rw [k.effs]; exact h.2.2
theorem Q.aft {a b c : MS V X R} (k : Q b c) (h : E1 a b) : E1 a c := h.q k
theorem Q.qaft {a b c : MS V X R} (k : Q b c) (h : Q a b) : Q a c := h.trans k

/-- Replacing the record of one existing effect. -/
theorem E1.oset {a b : MS V X R} {e : Nat} {r : ER V X} (r' : ER V X) (he : a.effs e = some r) (h : b.effs = oset a.effs e r')
    (hn : b.next = a.next) (ht : r'.t = r.t) (hd : r'.dead = r.dead) (hk : r'.kids.Sublist r.kids)
    (hp : r'.parent = r.parent) (hs : ∀ x ∈ b.stk.map Fr.e, x ∈ a.stk.map Fr.e) : E1 a b :=
  ⟨hn, hs, .inr ⟨e, r, r', he, h, ht, hd, hk, hp⟩⟩
theorem E1.same {a b : MS V X R} (h : b.effs = a.effs) (hn : b.next = a.next)
    (hs : ∀ x ∈ b.stk.map Fr.e, x ∈ a.stk.map Fr.e) : E1 a b := ⟨hn, hs, .inl h⟩

/-- `E1` for the record of effect `x`. -/
def E1At (x : Nat) (a b : MS V X R) : Prop :=
  b.next = a.next ∧ (∀ y ∈ b.stk.map Fr.e, y ∈ a.stk.map Fr.e) ∧
  (b.effs = a.effs ∨ ∃ r r', a.effs x = some r ∧ b.effs = XM.oset a.effs x r' ∧ r'.t = r.t ∧
    r'.dead = r.dead ∧ r'.kids.Sublist r.kids ∧ r'.parent = r.parent)

theorem E1At.e1 {x : Nat} {a b : MS V X R} (h : E1At x a b) : E1 a b := by
  obtain ⟨h1, h2, h3 | ⟨r, r', h3⟩⟩ := h
  · exact ⟨h1, h2, .inl h3⟩
  · exact ⟨h1, h2, .inr ⟨x, r, r', h3⟩⟩

theorem E1At.set {a b : MS V X R} {x : Nat} {r : ER V X} (r' : ER V X) (he : a.effs x = some r) (h : b.effs = XM.oset a.effs x r')
    (hn : b.next = a.next) (ht : r'.t = r.t) (hd : r'.dead = r.dead) (hk : r'.kids.Sublist r.kids)
    (hp : r'.parent = r.parent) (hs : ∀ x ∈ b.stk.map Fr.e, x ∈ a.stk.map Fr.e) : E1At x a b :=
  ⟨hn, hs, .inr ⟨r, r', he, h, ht, hd, hk, hp⟩⟩

theorem E1At.q {x : Nat} {a b c : MS V X R} (h : E1At x a b) (k : Q b c) : E1At x a c := by
  refine ⟨k.next.trans h.1, fun x hx => h.2.1 x (by rw [k.stk] at hx; exact hx), ?_⟩; rw [k.effs]; exact h.2.2

theorem setReq_form (e : Nat) (b : Bool) (a : MS V X R) : setReq e b a = a ∨ ∃ r, a.effs e = some r ∧
    setReq e b a = { a with effs := XM.oset a.effs e { r with req := b } } := by
  unfold setReq; split
  · rename_i r hr; exact .inr ⟨r, hr, rfl⟩
  · exact .inl rfl

theorem setReq_e1 (e : Nat) (b : Bool) (a : MS V X R) : E1 a (setReq e b a) := by
  rcases setReq_form e b a with h | ⟨r, hr, h⟩
  · rw [h]; exact E1.refl _
  · rw [h]; exact E1.oset _ hr rfl rfl rfl rfl (List.Sublist.refl _) rfl (fun _ h => h)

theorem E1At.setReq {x : Nat} {a b : MS V X R} (h : E1At x a b) (q : Bool) : E1At x a (setReq x q b) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases setReq_form x q b with h | ⟨r, hr, h⟩
  · rw [h]; exact ⟨h1, h2, h3⟩
  · rw [h]
    rcases h3 with h3 | ⟨r0, r1, h4, h5, h6, h7, h8, h9⟩
    · rw [h3] at hr; exact ⟨h1, h2, .inr ⟨r, { r with req := q }, hr, by rw [h3], rfl, rfl, List.Sublist.refl _, rfl⟩⟩
    · have : r = r1 := by rw [h5] at hr; simp [XM.oset] at hr; exact hr.symm
      subst this
      refine ⟨h1, h2, .inr ⟨r0, { r with req := q }, h4, ?_, h6, h7, h8, h9⟩⟩
      funext y
      show XM.oset b.effs x _ y = _
      rw [h5]; simp only [XM.oset]; split <;> rfl

theorem raise_e1 (a : MS V X R) : E1 a (raise a) := E1.same rfl rfl (fun _ h => h)

theorem clearKids_e1 (e : Nat) (a : MS V X R) : E1 a (clearKids e a) := by
  unfold clearKids; split
  · rename_i r h; exact E1.oset _ h rfl rfl rfl rfl (List.nil_sublist _) rfl (fun _ h => h)
  · exact E1.refl _
/-- Step 2.b of DestroyEffectChildren changes only the [[Parent]] of the child. -/
theorem detach_wf {a : MS V X R} (hw : WF a) (c : Nat) :
    WF (detach c a) ∧ Mono a (detach c a) ∧ ∀ x, Kd a (detach c a) x := by
  unfold detach; split
  · rename_i r h
    refine ⟨⟨fun x hx => ?_, fun x r' y hr hy => ?_, hw.stk⟩, ⟨Nat.le_refl _, fun x r' hr => ?_⟩, fun x r' hr => ?_⟩
    · have : x ≠ c := fun h' => by have := hw.lt h; have : a.next ≤ x := hx; omega
      simp [oset, this, hw.none x hx]
    · by_cases hx : x = c
      · subst hx; simp [oset] at hr; subst hr; exact hw.kids x r y h hy
      · simp [oset, hx] at hr; exact hw.kids x r' y hr hy
    · by_cases hx : x = c
      · subst hx; rw [h] at hr; cases hr; exact ⟨{ r with parent := none }, by simp [oset], rfl, id⟩
      · exact ⟨r', by simp [oset, hx, hr], rfl, id⟩
    · by_cases hx : x = c
      · subst hx; rw [h] at hr; cases hr; exact ⟨{ r with parent := none }, by simp [oset], rfl⟩
      · exact ⟨r', by simp [oset, hx, hr], rfl⟩
  · exact ⟨hw, Mono.refl _, fun _ => Kd.refl _ _⟩
theorem unlink_e1 (e : Nat) (a : MS V X R) : E1 a (unlink e a) := by
  unfold unlink; split
  · split
    · split
      · rename_i r h; exact E1.oset _ h rfl rfl rfl rfl List.filter_sublist rfl (fun _ h => h)
      · exact E1.refl _
    · exact E1.refl _
  · exact E1.refl _
theorem abruptR_e1 (a : MS V X R) : E1 a (abruptR a) := by
  unfold abruptR; split
  · rename_i hs; unfold abruptRun; split
    · exact E1.same rfl rfl (fun _ h => h)
    · rename_i h; rw [hs] at h; cases h
  · rename_i f fs hs
    refine E1At.e1 (E1At.setReq ?_ _)
    unfold abruptRun; rw [hs]
    have hs' : ∀ x ∈ fs.map Fr.e, x ∈ a.stk.map Fr.e := fun x hx => by rw [hs]; exact List.mem_cons_of_mem _ hx
    dsimp only; split
    · exact ⟨rfl, hs', .inl rfl⟩
    · rename_i r h; split
      · exact ⟨rfl, hs', .inl rfl⟩
      · exact E1At.set _ h rfl rfl rfl rfl (List.Sublist.refl _) rfl hs'

/-- Step 6.a of CreateEffect, for a child with a greater number than its parent. -/
theorem attach_wf {a : MS V X R} (hw : WF a) (p : Option Nat) (c : Nat) (hp : ∀ q, p = some q → q < c) :
    WF (attach p c a) ∧ Mono a (attach p c a) ∧ ∀ x, Kd a (attach p c a) x := by
  unfold attach; split
  · split
    · rename_i q _ r h
      have hlt : q < c := hp q rfl
      refine ⟨⟨fun x hx => ?_, fun x r' c' hr hc => ?_, hw.stk⟩, ⟨Nat.le_refl _, fun x r' hr => ?_⟩, fun x r' hr => ?_⟩
      · have : x ≠ q := fun h' => by have := hw.lt h; have : a.next ≤ x := hx; omega
        simp [oset, this, hw.none x hx]
      · by_cases hx : x = q
        · subst hx; simp [oset] at hr; subst hr
          rcases List.mem_append.mp hc with hc | hc
          · exact hw.kids x r c' h hc
          · simp at hc; omega
        · simp [oset, hx] at hr; exact hw.kids x r' c' hr hc
      · by_cases hx : x = q
        · subst hx; rw [h] at hr; cases hr; exact ⟨{ r with kids := r.kids ++ [c] }, by simp [oset], rfl, id⟩
        · exact ⟨r', by simp [oset, hx, hr], rfl, id⟩
      · by_cases hx : x = q
        · subst hx; rw [h] at hr; cases hr; exact ⟨{ r with kids := r.kids ++ [c] }, by simp [oset], rfl⟩
        · exact ⟨r', by simp [oset, hx, hr], rfl⟩
    · exact ⟨hw, Mono.refl _, fun _ => Kd.refl _ _⟩
  · exact ⟨hw, Mono.refl _, fun _ => Kd.refl _ _⟩

/-- Step 6 of DestroyEffect: only the effect itself becomes destroyed. -/
theorem kill_wf {a : MS V X R} (hw : WF a) (e : Nat) :
    WF (kill e a) ∧ Mono a (kill e a) ∧ ∀ x, x ≠ e → Kd a (kill e a) x := by
  unfold kill; split
  · rename_i r h
    refine ⟨⟨fun x hx => ?_, fun x r' c hr hc => ?_, hw.stk⟩, ⟨Nat.le_refl _, fun x r' hr => ?_⟩, fun x hx r' hr => ⟨r', by simp [oset, hx, hr], rfl⟩⟩
    · have : x ≠ e := fun h' => by have := hw.lt h; have : a.next ≤ x := hx; omega
      simp [oset, this, hw.none x hx]
    · by_cases hx : x = e
      · subst hx; simp [oset] at hr; subst hr; exact hw.kids x r c h hc
      · simp [oset, hx] at hr; exact hw.kids x r' c hr hc
    · by_cases hx : x = e
      · subst hx; rw [h] at hr; cases hr; exact ⟨{ r with dead := true }, by simp [oset], rfl, fun _ => rfl⟩
      · exact ⟨r', by simp [oset, hx, hr], rfl, id⟩
  · exact ⟨hw, Mono.refl _, fun _ _ => Kd.refl _ _⟩

theorem createP_mono {a : MS V X R} (hw : WF a) (p : Option Nat) (t : Nat) :
    Mono a (createP p t a) ∧ WF (createP p t a) := by
  refine ⟨⟨by simp [createP], fun e r hr => ⟨r, ?_, rfl, id⟩⟩, ⟨fun e he => ?_, fun q r c hr hc => ?_, fun x hx => ?_⟩⟩
  · have := hw.lt hr
    simp [createP, oset, show e ≠ a.next by omega, hr]
  · simp only [createP] at he
    simp [createP, oset, show e ≠ a.next by omega, hw.none e (by omega)]
  · by_cases hq : q = a.next
    · simp [createP, oset, hq] at hr; subst hr; simp at hc
    · simp [createP, oset, hq] at hr; exact hw.kids q r c hr hc
  · have := hw.stk x hx; simp only [createP]; omega

section
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

theorem schedule_q (a : MS V X R) (e : Nat) : Q a (schedule a e) := by
  unfold schedule; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ensureBatch_q (a : MS V X R) : Q a (ensureBatch a) := by
  unfold ensureBatch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem markRun_q (a : MS V X R) (x : Sig) : Q a (markRun a x) := by
  obtain ⟨l, h, _⟩ := markRun_eq a x
  rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wr_q (b : Bool) (a : MS V X R) (i : Nat) (v : V) : Q a (wr g b a i v) := by
  rcases wr_cases g b a i v with h | ⟨_, h⟩ | ⟨l, stk', bb, h, hs, _⟩ <;> rw [h]
  · exact Q.refl _
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, hs, rfl, rfl⟩

theorem wrList_q (ws : List (Nat × V)) : ∀ a : MS V X R, Q a (wrList g ws a) := by
  induction ws with
  | nil => exact fun a => Q.refl _
  | cons p ws ih => exact fun a => (wr_q g false a p.1 p.2).trans (ih _)

theorem drainD_q (a : MS V X R) : Q a (drainD g a) :=
  Q.trans (b := { a with d := { a.d with lw := [] } }) ⟨rfl, rfl, rfl, rfl, rfl⟩ (wrList_q g _ _)

theorem readE_q (t : Bool) (s : Sig) (a : MS V X R) : Q a (readE g t s a).1 := by
  unfold readE
  refine Q.trans ?_ (drainD_q g _)
  split
  · unfold recordTop; split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rename_i f fs h
      exact ⟨rfl, rfl, by have h' : a.stk = f :: fs := h; simp [h'], rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem asgE_q (d : Nat) (w : V) (a : MS V X R) : Q a (asgE g d w a) := by
  unfold asgE
  refine Q.trans ?_ (drainD_q g _)
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact (markRun_q _ _).qaft ((ensureBatch_q _).qaft ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem markReq_e1 (a : MS V X R) : E1 a (markReq a) := by
  unfold markReq; split
  · exact E1.refl _
  · exact setReq_e1 _ _ _

theorem setRq_q (a : MS V X R) : Q a (setRq a) := by
  unfold setRq; split
  · exact Q.refl _
  · rename_i f fs h; exact ⟨rfl, rfl, by simp [h], rfl, rfl⟩

theorem isDirtyE_q (e : Nat) (a : MS V X R) : Q a (isDirtyE g e a).2 := by
  unfold isDirtyE; split
  · split
    · exact Q.refl _
    · exact (drainD_q g _).qaft ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact Q.refl _

/-- What `abortE` does (sec-reactivity-abort-runs). -/
theorem abortE_form (why : Why) (e : Nat) (a : MS V X R) :
    (abortE g why e a = a ∧ ∀ r, a.effs e = some r → r.req = false) ∨ ∃ r, a.effs e = some r ∧ r.req = true ∧
      Q { a with effs := oset a.effs e { r with req := false },
                 ev := a.ev ++ [MEv.abort ⟨.eff e, r.runs - 1, why, g.x.stale⟩] } (abortE g why e a) := by
  unfold abortE; split
  · rename_i r h; split
    · rename_i hq; exact .inr ⟨r, h, hq, wrList_q g _ _⟩
    · rename_i hq; exact .inl ⟨rfl, fun r' h' => by rw [h] at h'; cases h'; simpa using hq⟩
  · rename_i h; exact .inl ⟨rfl, fun r' h' => by rw [h] at h'; cases h'⟩

theorem abortE_e1 (why : Why) (e : Nat) (a : MS V X R) : E1 a (abortE g why e a) := by
  rcases abortE_form g why e a with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact E1.refl _
  · exact h.aft (E1.oset _ hr rfl rfl rfl rfl (List.Sublist.refl _) rfl (fun _ h => h))

/-- What `teardownE` does (sec-runteardown). -/
theorem teardownE_form (e : Nat) (a : MS V X R) :
    (teardownE g e a = a ∧ ∀ r, a.effs e = some r → r.td = none) ∨
    ∃ r, a.effs e = some r ∧ r.td.isSome = true ∧
      Q { a with effs := oset a.effs e { r with td := none }, ev := a.ev ++ [MEv.teardown e] } (teardownE g e a) := by
  unfold teardownE; split
  · rename_i r h; split
    · rename_i ws hq; exact .inr ⟨r, h, by simp [hq], wrList_q g _ _⟩
    · rename_i hq; exact .inl ⟨rfl, fun r' h' => by rw [h] at h'; cases h'; exact hq⟩
  · rename_i h; exact .inl ⟨rfl, fun r' h' => by rw [h] at h'; cases h'⟩

theorem teardownE_e1 (e : Nat) (a : MS V X R) : E1 a (teardownE g e a) := by
  rcases teardownE_form g e a with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact E1.refl _
  · exact h.aft (E1.oset _ hr rfl rfl rfl rfl (List.Sublist.refl _) rfl (fun _ h => h))

theorem passW_e (f : Fr V X) (st : MS V X R) (fs : List (Fr V X)) : (passW g f st fs).map Fr.e = fs.map Fr.e := by
  cases fs with
  | nil => rfl
  | cons f' fs => simp only [passW]; split <;> rfl

theorem commitR_e1 (td : Option (List (Nat × V))) (a : MS V X R) : E1 a (commitR g td a) := by
  unfold commitR; split
  · rename_i hs; unfold commitRun; rw [hs]; exact E1.refl _
  · rename_i f fs hs
    refine E1At.e1 (E1At.setReq ?_ _)
    unfold commitRun; rw [hs]
    have hs' : ∀ x ∈ (passW g f a fs).map Fr.e, x ∈ a.stk.map Fr.e := fun x hx => by
      rw [passW_e] at hx; rw [hs]; exact List.mem_cons_of_mem _ hx
    dsimp only; split
    · exact ⟨rfl, hs', .inl rfl⟩
    · rename_i r h; split
      · split
        · refine E1At.q ?_ (wrList_q g _ _)
          exact ⟨rfl, hs', .inl rfl⟩
        · exact ⟨rfl, hs', .inl rfl⟩
      · split
        · refine E1At.q ?_ (schedule_q _ _)
          exact E1At.set _ h rfl rfl rfl rfl (List.Sublist.refl _) rfl hs'
        · exact E1At.set _ h rfl rfl rfl rfl (List.Sublist.refl _) rfl hs'

/-- The two parts of `startRun` (steps 5 and 6 of sec-runeffect). -/
theorem startRun_mono {a : MS V X R} (hw : WF a) (e : Nat) :
    Mono a (startRun g e a) ∧ WF (startRun g e a) := by
  have h1 := abortE_e1 g .rerun e a
  unfold startRun; dsimp only; split
  · rename_i r h
    have h2 : E1 (abortE g .rerun e a) { abortE g .rerun e a with
        effs := oset (abortE g .rerun e a).effs e { r with forced := false, runs := r.runs + 1 },
        ev := (abortE g .rerun e a).ev ++ [MEv.start e r.runs] } :=
      E1.oset _ h rfl rfl rfl rfl (List.Sublist.refl _) rfl (fun _ h => h)
    have w2 := h2.wf (h1.wf hw)
    refine ⟨h1.mono.trans h2.mono, ⟨w2.none, w2.kids, fun x hx => ?_⟩⟩
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact (h1.wf hw).lt h
    · exact w2.stk x hx
  · exact ⟨h1.mono, h1.wf hw⟩

end

section
variable [Inhabited V] [DecidableEq V] (g : OG V X R)

theorem tearO_e1 (e : Nat) (st : OS V X R) : E1 st.m (tearO g e st).m := by
  unfold tearO; split
  · exact raise_e1 _
  · exact teardownE_e1 g.mg e _

theorem commitO_e1 (v : Rv V) (st : OS V X R) : E1 st.m (commitO g v st).m := by
  unfold commitO; split
  · exact E1.refl _
  · dsimp only
    have h := commitR_e1 g.mg v.callee st.m
    split
    · split
      · exact ⟨h.1, h.2.1, h.2.2⟩
      · exact h
    · exact h

theorem commitO_owned (v : Rv V) (st : OS V X R) : (commitO g v st).owned = st.owned := by
  unfold commitO; split
  · rfl
  · dsimp only; split
    · split <;> rfl
    · rfl

theorem tearO_owned (e : Nat) (st : OS V X R) : (tearO g e st).owned = st.owned := by
  unfold tearO; split <;> rfl

/-- A property of states that every elementary operation of the machine keeps, when RunEffect is
  performed only on effects of `S` and DestroyEffect only on effects of `D`. -/
structure Stable (I : OS V X R → Prop) (S D : Nat → Prop) : Prop where
  q : ∀ (st : OS V X R) m', Q st.m m' → I st → I { st with m := m' }
  exc : ∀ st, I st → I (st.up raise)
  clear : ∀ st e, I st → I (st.up (clearKids e))
  attach : ∀ st p c, I st → I (st.up (attach p c))
  detach : ∀ st c, I st → I (st.up (detach c))
  abort : ∀ st c, I st → I (st.up (abortE g.mg .destroy c))
  tear : ∀ st e, S e → I st → I (tearO g e st)
  start : ∀ st e, S e → I st → (tearO g e st).m.exc = false → (tearO g e st).m.live e = true →
    I ((tearO g e st).up (startRun g.mg e))
  kill : ∀ st e, D e → I st → (∀ r, (tearO g e st).m.effs e = some r → r.dead = false) → I ((tearO g e st).up (markDead e))
  sig : ∀ st, I st → I (st.up markReq)
  commit : ∀ st v, I st → I (commitO g v st)
  abrupt : ∀ st, I st → I (st.up abruptR)
  user : ∀ st p t, WF st.m → g.server = false → I st → I (st.up (createP p t))
  sync : ∀ st p t, WF st.m → g.server = false → I st → I (st.up (fun m => startRun g.mg st.m.next (createP p t m)))
  ownNil : ∀ (st : OS V X R) k, I st → I { st with owned := fset st.owned k [] }
  ownAdd : ∀ (st : OS V X R) k c r, st.m.effs c = some r → g.kind r.t ≠ .root → I st →
    I { st with owned := fset st.owned k (st.owned k ++ [c]) }
  dirtyS : ∀ (st : OS V X R) e, I st → st.m.live e = true → (isDirtyE g.mg e st.m).1 = true → S e
  nonrootD : ∀ (st : OS V X R) c r, I st → st.m.effs c = some r → g.kind r.t ≠ .root → D c
  ownedD : ∀ (st : OS V X R) k c, I st → c ∈ st.owned k → D c
  newD : ∀ (st : OS V X R), WF st.m → I st → D st.m.next

/-- What `goO_inv` asks of a task. -/
def TP (S D : Nat → Prop) : OT V X → Prop
  | .runE e => S e
  | .destroyE e => D e
  | .destroyAll cs => ∀ c ∈ cs, D c
  | _ => True

/-- The parent that a new effect gets exists. -/
def TB (t : OT V X) (a : OS V X R) : Prop :=
  match t with
  | .spawn par _ => ∀ p, par = some p → p < a.m.next
  | .spawnD k _ => ∀ p, g.owner k = some p → p < a.m.next
  | _ => True

/-- CreateEffect creates the effect whose number is `next`, unless it ran out of fuel; DestroyEffect and
  DestroyEffectChildren destroy no effect whose number is smaller than those of their arguments. -/
def Extra (t : OT V X) (a b : OS V X R) : Prop :=
  match t with
  | .spawn _ t' => b.m.exc = false → g.server = false → ∃ r, b.m.effs a.m.next = some r ∧ r.t = t'
  | .destroyE c => ∀ e, e < c → Kd a.m b.m e
  | .destroyKids cs => ∀ e, (∀ c ∈ cs, e < c) → Kd a.m b.m e
  | _ => True

/-- The result of a task: effect records persist, and the property is kept. -/
def Res (I : OS V X R → Prop) (a b : OS V X R) : Prop := WF b.m ∧ Mono a.m b.m ∧ I b

theorem Res.tr {I : OS V X R → Prop} {a b c : OS V X R} (h : Res I a b) (k : Res I b c) : Res I a c :=
  ⟨k.1, h.2.1.trans k.2.1, k.2.2⟩

theorem Res.e1 {I : OS V X R → Prop} {a b : OS V X R} (hw : WF a.m) (h : E1 a.m b.m) (hi : I b) : Res I a b :=
  ⟨h.wf hw, h.mono, hi⟩

variable {g}

theorem topEff_lt {a : MS V X R} (hw : WF a) : ∀ p, topEff a = some p → p < a.next := by
  intro p hp
  unfold topEff at hp
  cases hs : a.stk with
  | nil => rw [hs] at hp; cases hp
  | cons f fs => rw [hs] at hp; simp at hp; exact hw.stk p (by rw [hs]; simp [hp])

/-- **Induction over the tasks.** A property that every elementary operation keeps (`Stable`) is kept by
  every task of the machine, with any amount of fuel; effect records persist. -/
theorem goO_inv {I : OS V X R → Prop} {S D : Nat → Prop} (h : Stable g I S D) : ∀ (n : Nat) (t : OT V X)
    (st : OS V X R), WF st.m → I st → TP S D t → TB g t st → Res I st (goO g n t st) ∧ Extra g t st (goO g n t st) := by
  intro n
  induction n with
  | zero =>
    intro t st hw hi _ _
    refine ⟨Res.e1 hw (raise_e1 _) (h.exc _ hi), ?_⟩
    cases t <;> simp only [Extra, goO]
    · intro h; cases h
    · exact fun e _ => (raise_e1 _).kd e
    · exact fun e _ => (raise_e1 _).kd e
  | succ n ih =>
    intro t st hw hi ht hb
    have qr : ∀ {a : OS V X R} {m'}, WF a.m → I a → Q a.m m' → Res I a { a with m := m' } :=
      fun hw hi hq => Res.e1 hw hq.e1 (h.q _ _ hq hi)
    have ab : ∀ {a : OS V X R}, WF a.m → I a → Res I a (a.up abruptR) :=
      fun hw hi => Res.e1 hw (abruptR_e1 _) (h.abrupt _ hi)
    cases t with
    | runE e =>
      refine ⟨?_, trivial⟩
      rw [goO]
      split
      · exact ⟨hw, Mono.refl _, hi⟩
      · rename_i r hr
        split
        · exact ⟨hw, Mono.refl _, hi⟩
        · have r0 : Res I st (st.up (clearKids e)) := Res.e1 hw (clearKids_e1 _ _) (h.clear _ _ hi)
          have r1 := r0.tr (ih (.destroyKids r.kids) _ r0.1 r0.2.2 (by trivial) (by trivial)).1
          have r2 := r1.tr (Res.e1 r1.1 (tearO_e1 g e _) (h.tear _ e ht r1.2.2))
          dsimp only
          split
          · exact r2
          · rename_i hc
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hc
            have hs := startRun_mono g.mg r2.1 e
            exact (r2.tr ⟨hs.2, hs.1, h.start _ e ht r1.2.2 hc.1 hc.2⟩).tr
              (ih _ _ hs.2 (h.start _ e ht r1.2.2 hc.1 hc.2) (by trivial) (by trivial)).1
    | exec p =>
      refine ⟨?_, trivial⟩
      cases p with
      | ret v => rw [goO]; exact Res.e1 hw (commitO_e1 g v st) (h.commit _ v hi)
      | throw => rw [goO]; exact ab hw hi
      | read s k =>
        rw [goO]
        have r1 := qr hw hi (readE_q g.mg (tracksTop g.mg st.m) s st.m)
        have r2 := r1.tr (ih (.evals (evald st.m.d (readE g.mg (tracksTop g.mg st.m) s st.m).1.d (sigB s))) _ r1.1 r1.2.2 (by trivial) (by trivial)).1
        split
        · exact r2.tr (ab r2.1 r2.2.2)
        · exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
      | readU s k =>
        rw [goO]
        have r1 := qr hw hi (readE_q g.mg false s st.m)
        have r2 := r1.tr (ih (.evals (evald st.m.d (readE g.mg false s st.m).1.d (sigB s))) _ r1.1 r1.2.2 (by trivial) (by trivial)).1
        split
        · exact r2.tr (ab r2.1 r2.2.2)
        · exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
      | write i v next =>
        rw [goO]
        have r1 := qr hw hi (wr_q g.mg (tracksTop g.mg st.m) st.m i v)
        exact r1.tr (ih _ _ r1.1 r1.2.2 (by trivial) (by trivial)).1
      | assign d v next =>
        rw [goO]
        have r1 := qr hw hi (asgE_q g.mg d v st.m)
        have r2 := r1.tr (ih (.evals (evald st.m.d (asgE g.mg d v st.m).d (d + 1))) _ r1.1 r1.2.2 (by trivial) (by trivial)).1
        split
        · exact r2.tr (ab r2.1 r2.2.2)
        · exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
      | spawn t next =>
        rw [goO]
        have r2 := (ih (.spawn (topEff st.m) t) st hw hi (by trivial) (topEff_lt hw)).1
        split
        · exact r2.tr (ab r2.1 r2.2.2)
        · exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
      | flush next =>
        rw [goO]
        have r2 := (ih .flush st hw hi (by trivial) (by trivial)).1
        split
        · exact r2.tr (ab r2.1 r2.2.2)
        · exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
      | signal next =>
        rw [goO]
        have r0 : Res I st (st.up markReq) := Res.e1 hw (markReq_e1 _) (h.sig _ hi)
        have r1 := r0.tr (qr r0.1 r0.2.2 (setRq_q (markReq st.m)))
        exact r1.tr (ih _ _ r1.1 r1.2.2 (by trivial) (by trivial)).1
      | tracking k => rw [goO]; exact (ih _ _ hw hi (by trivial) (by trivial)).1
    | spawn par t =>
      rw [goO]
      split
      · rename_i hs
        exact ⟨⟨hw, Mono.refl _, hi⟩, fun _ h' => by rw [hs] at h'; cases h'⟩
      · rename_i hs
        simp only [Bool.not_eq_true] at hs
        have cm := createP_mono hw par t
        have hc : (createP par t st.m).effs st.m.next = some ⟨t, par, [], [], false, false, false, none, 0, false⟩ := by
          simp [createP, oset]
        dsimp only
        split
        · have r1 : Res I st (st.up (createP par t)) := ⟨cm.2, cm.1, h.user _ par t hw hs hi⟩
          have hq := (ensureBatch_q (createP par t st.m)).trans (schedule_q _ st.m.next)
          have r2 := qr r1.1 r1.2.2 hq
          have aw := attach_wf r2.1 par st.m.next hb
          have r3 := r2.tr (c := ({ st.up (createP par t) with m := schedule (ensureBatch (createP par t st.m)) st.m.next } : OS V X R).up
            (attach par st.m.next)) ⟨aw.1, aw.2.1, h.attach _ par st.m.next r2.2.2⟩
          refine ⟨r1.tr r3, fun _ _ => ?_⟩
          obtain ⟨r', h1, h2, _⟩ := r3.2.1.2 _ _ hc
          exact ⟨r', h1, h2⟩
        · have sm := startRun_mono g.mg cm.2 st.m.next
          have r1 : Res I st (st.up (fun m => startRun g.mg st.m.next (createP par t m))) :=
            ⟨sm.2, cm.1.trans sm.1, h.sync _ par t hw hs hi⟩
          have r2 := (ih (.exec (g.prog t)) _ r1.1 r1.2.2 (by trivial) (by trivial)).1
          have r2c : Mono (createP par t st.m) (goO g n (.exec (g.prog t)) (st.up (fun m => startRun g.mg st.m.next (createP par t m)))).m :=
            sm.1.trans r2.2.1
          split
          · have r3 := (ih (.destroyE st.m.next) _ r2.1 r2.2.2 (h.newD st hw hi) (by trivial)).1
            refine ⟨(r1.tr r2).tr r3, fun _ _ => ?_⟩
            obtain ⟨r', h1, h2, _⟩ := (r2c.trans r3.2.1).2 _ _ hc
            exact ⟨r', h1, h2⟩
          · have aw := attach_wf r2.1 par st.m.next hb
            have r3 : Res I _ ((goO g n (.exec (g.prog t)) (st.up (fun m => startRun g.mg st.m.next (createP par t m)))).up (attach par st.m.next)) :=
              ⟨aw.1, aw.2.1, h.attach _ par st.m.next r2.2.2⟩
            refine ⟨(r1.tr r2).tr r3, fun _ _ => ?_⟩
            obtain ⟨r', h1, h2, _⟩ := (r2c.trans r3.2.1).2 _ _ hc
            exact ⟨r', h1, h2⟩
    | destroyE e =>
      rw [goO]
      split
      · exact ⟨⟨hw, Mono.refl _, hi⟩, fun _ _ => Kd.refl _ _⟩
      · rename_i r hr
        split
        · exact ⟨⟨hw, Mono.refl _, hi⟩, fun _ _ => Kd.refl _ _⟩
        · rename_i hdead
          have e0 := clearKids_e1 e st.m
          have r0 : Res I st (st.up (clearKids e)) := Res.e1 hw e0 (h.clear _ _ hi)
          obtain ⟨r1, x1⟩ := ih (.destroyKids r.kids) _ r0.1 r0.2.2 (by trivial) (by trivial)
          have r1 := r0.tr r1
          have e2 := tearO_e1 g e (goO g n (.destroyKids r.kids) (st.up (clearKids e)))
          have w2 := e2.wf r1.1
          have e3 := unlink_e1 e (tearO g e (goO g n (.destroyKids r.kids) (st.up (clearKids e)))).m
          have k4 := kill_wf (e3.wf w2) e
          have hk : Kd st.m (tearO g e (goO g n (.destroyKids r.kids) (st.up (clearKids e)))).m e :=
            ((e0.kd e).trans (x1 e (fun c hc => hw.kids e r c hr hc))).trans (e2.kd e)
          refine ⟨r1.tr ⟨k4.1, (e2.mono.trans e3.mono).trans k4.2.1, h.kill _ e ht r1.2.2 (fun q hq => ?_)⟩, fun x hx => ?_⟩
          · obtain ⟨r', hr', hd'⟩ := hk r hr
            rw [hr'] at hq; cases hq; rw [hd']; simpa using hdead
          · exact ((((e0.kd x).trans (x1 x (fun c hc => Nat.lt_trans hx (hw.kids e r c hr hc)))).trans (e2.kd x)).trans (e3.kd x)).trans
              (k4.2.2 x (by omega))
    | destroyKids cs =>
      cases cs with
      | nil => rw [goO]; exact ⟨⟨hw, Mono.refl _, hi⟩, fun _ _ => Kd.refl _ _⟩
      | cons c cs =>
        rw [goO]
        have e1 := abortE_e1 g.mg .destroy c st.m
        have r1 : Res I st (st.up (abortE g.mg .destroy c)) := Res.e1 hw e1 (h.abort _ c hi)
        split
        · rename_i rc hrc
          split
          · have e2 := detach_wf r1.1 c
            have r2 := r1.tr (c := (st.up (abortE g.mg .destroy c)).up (detach c)) ⟨e2.1, e2.2.1, h.detach _ c r1.2.2⟩
            obtain ⟨r3, x3⟩ := ih (.destroyKids cs) _ r2.1 r2.2.2 (by trivial) (by trivial)
            exact ⟨r2.tr r3, fun x hx => ((e1.kd x).trans (e2.2.2 x)).trans (x3 x (fun y hy => hx y (List.mem_cons_of_mem _ hy)))⟩
          · rename_i hk
            obtain ⟨r2, x2⟩ := ih (.destroyE c) _ r1.1 r1.2.2 (h.nonrootD _ c rc r1.2.2 hrc hk) (by trivial)
            obtain ⟨r3, x3⟩ := ih (.destroyKids cs) _ r2.1 r2.2.2 (by trivial) (by trivial)
            exact ⟨(r1.tr r2).tr r3, fun x hx => ((e1.kd x).trans (x2 x (hx c (by simp)))).trans
              (x3 x (fun y hy => hx y (List.mem_cons_of_mem _ hy)))⟩
        · obtain ⟨r3, x3⟩ := ih (.destroyKids cs) _ r1.1 r1.2.2 (by trivial) (by trivial)
          exact ⟨r1.tr r3, fun x hx => (e1.kd x).trans (x3 x (fun y hy => hx y (List.mem_cons_of_mem _ hy)))⟩
    | destroyAll cs =>
      refine ⟨?_, trivial⟩
      cases cs with
      | nil => rw [goO]; exact ⟨hw, Mono.refl _, hi⟩
      | cons c cs =>
        rw [goO]
        have r1 := (ih (.destroyE c) st hw hi (ht c (by simp)) (by trivial)).1
        exact r1.tr (ih _ _ r1.1 r1.2.2 (by exact fun x hx => ht x (List.mem_cons_of_mem _ hx)) (by trivial)).1
    | evals ks =>
      refine ⟨?_, trivial⟩
      cases ks with
      | nil => rw [goO]; exact ⟨hw, Mono.refl _, hi⟩
      | cons k ks =>
        rw [goO]
        split
        · rename_i hce
          have hown : ∀ p, g.owner k = some p → p < st.m.next := by
            intro p hp
            unfold canEval at hce
            rw [hp] at hce
            simp only [MS.live] at hce
            cases hr : st.m.effs p with
            | none => rw [hr] at hce; cases hce
            | some r => exact hw.lt hr
          have r0 : Res I st { st with owned := fset st.owned k [] } := ⟨hw, Mono.refl _, h.ownNil _ k hi⟩
          have r1 := r0.tr (ih (.destroyAll (st.owned k)) _ r0.1 r0.2.2 (fun c hc => h.ownedD st k c hi hc) (by trivial)).1
          have r2 := r1.tr (ih (.spawnD k (g.body k (st.m.d.runs k - 1))) _ r1.1 r1.2.2 (by trivial)
            (fun p hp => Nat.lt_of_lt_of_le (hown p hp) r1.2.1.1)).1
          exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
        · exact (ih _ _ hw hi (by trivial) (by trivial)).1
    | spawnD k ts =>
      refine ⟨?_, trivial⟩
      cases ts with
      | nil => rw [goO]; exact ⟨hw, Mono.refl _, hi⟩
      | cons t ts =>
        rw [goO]
        split
        · exact ⟨hw, Mono.refl _, hi⟩
        split
        · exact ⟨hw, Mono.refl _, hi⟩
        split
        · exact Res.e1 hw (raise_e1 _) (h.exc _ hi)
        rename_i hs _
        simp only [Bool.not_eq_true] at hs
        obtain ⟨r1, x1⟩ := ih (.spawn (g.owner k) t) st hw hi trivial hb
        dsimp only
        split
        · exact r1
        · rename_i hx
          simp only [Bool.not_eq_true] at hx
          split
          · exact r1.tr (ih _ _ r1.1 r1.2.2 (by trivial) (by exact fun p hp => Nat.lt_of_lt_of_le (hb p hp) r1.2.1.1)).1
          · rename_i hk
            obtain ⟨r, hr, hrt⟩ := x1 hx hs
            have r2 : Res I (goO g n (.spawn (g.owner k) t) st) { goO g n (.spawn (g.owner k) t) st with
                owned := fset (goO g n (.spawn (g.owner k) t) st).owned k ((goO g n (.spawn (g.owner k) t) st).owned k ++ [st.m.next]) } :=
              ⟨r1.1, Mono.refl _, h.ownAdd _ k st.m.next r hr (by rw [hrt]; exact hk) r1.2.2⟩
            exact (r1.tr r2).tr (ih _ _ r2.1 r2.2.2 (by trivial) (by exact fun p hp => Nat.lt_of_lt_of_le (hb p hp) r1.2.1.1)).1
    | flush =>
      refine ⟨?_, trivial⟩
      rw [goO]
      split
      · exact ⟨hw, Mono.refl _, hi⟩
      split
      · exact ⟨hw, Mono.refl _, hi⟩
      split
      · exact qr hw hi ⟨rfl, rfl, rfl, rfl, rfl⟩
      split
      · exact Res.e1 hw (raise_e1 _) (h.exc _ hi)
      · have r1 := qr (m' := { st.m with count := st.m.count + 1, frames := (st.m.sched ++ pullE g.mg st.m) :: st.m.frames, sched := [] })
          hw hi ⟨rfl, rfl, rfl, rfl, rfl⟩
        have r2 := r1.tr (ih .round _ r1.1 r1.2.2 (by trivial) (by trivial)).1
        exact r2.tr (ih _ _ r2.1 r2.2.2 (by trivial) (by trivial)).1
    | round =>
      refine ⟨?_, trivial⟩
      rw [goO]
      split
      · exact ⟨hw, Mono.refl _, hi⟩
      split
      · exact ⟨hw, Mono.refl _, hi⟩
      · exact qr hw hi ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rename_i e es fs _
        have r1 := qr (m' := { st.m with frames := es :: fs }) hw hi ⟨rfl, rfl, rfl, rfl, rfl⟩
        dsimp only
        split
        · rename_i hl
          have hd := h.dirtyS _ e r1.2.2 hl
          have r2 := r1.tr (qr r1.1 r1.2.2 (isDirtyE_q g.mg e _))
          have r3 := r2.tr (ih (.evals (evald st.m.d (isDirtyE g.mg e { st.m with frames := es :: fs }).2.d (depB { st.m with frames := es :: fs } e))) _ r2.1 r2.2.2 (by trivial) (by trivial)).1
          split
          · rename_i hc
            have r4 := r3.tr (ih (.runE e) _ r3.1 r3.2.2 (hd hc) (by trivial)).1
            exact r4.tr (ih _ _ r4.1 r4.2.2 (by trivial) (by trivial)).1
          · exact r3.tr (ih _ _ r3.1 r3.2.2 (by trivial) (by trivial)).1
        · exact r1.tr (ih _ _ r1.1 r1.2.2 (by trivial) (by trivial)).1

/-- Effect records persist in every task of the machine. -/
theorem goO_mono (n : Nat) (t : OT V X) (st : OS V X R) (hw : WF st.m) (hb : TB g t st) :
    WF (goO g n t st).m ∧ Mono st.m (goO g n t st).m ∧ Extra g t st (goO g n t st) := by
  have hS : Stable g (fun _ => True) (fun _ => True) (fun _ => True) := by
    constructor <;> intros <;> trivial
  obtain ⟨⟨h1, h2, _⟩, h3⟩ := goO_inv hS n t st hw trivial (by cases t <;> simp [TP]) hb
  exact ⟨h1, h2, h3⟩

/-- What an operation from outside does to a property that every elementary operation keeps. -/
theorem runOp_inv {I : OS V X R → Prop} {S D : Nat → Prop} (h : Stable g I S D)
    (hst : ∀ st : OS V X R, I st → I (st.up settle)) (fuel : Nat) (op : TopOp V) (st : OS V X R) (hw : WF st.m)
    (hi : I st) (hd : ∀ e n, op = .destroy e n → D e) : Res I st (runOp g fuel op st) := by
  have settle' : ∀ {a b : OS V X R}, Res I a b → Res I a (b.up settle) := by
    intro a b r
    refine ⟨?_, ?_, hst _ r.2.2⟩
    · refine E1.wf (a := b.m) ?_ r.1
      show E1 b.m (settle b.m)
      unfold settle; split
      · exact E1.same rfl rfl (by simp [drop])
      · exact E1.same rfl rfl (fun _ h => h)
    · have h1 : (settle b.m).effs = b.m.effs := by unfold settle; split <;> rfl
      have h2 : (settle b.m).next = b.m.next := by unfold settle; split <;> rfl
      refine ⟨by show _ ≤ (settle b.m).next; rw [h2]; exact r.2.1.1, fun e q hq => ?_⟩
      show ∃ r', (settle b.m).effs e = some r' ∧ _
      rw [h1]; exact r.2.1.2 e q hq
  have qr : ∀ {m'}, Q st.m m' → Res I st { st with m := m' } :=
    fun hq => Res.e1 hw hq.e1 (h.q _ _ hq hi)
  cases op with
  | set i v => exact qr (wr_q g.mg false st.m i v)
  | assign d v =>
    have r1 := qr (asgE_q g.mg d v st.m)
    exact settle' (r1.tr (goO_inv h fuel (.evals (evald st.m.d (asgE g.mg d v st.m).d (d + 1))) _ r1.1 r1.2.2 trivial trivial).1)
  | get s =>
    have r1 := qr (readE_q g.mg false s st.m)
    exact settle' (r1.tr (goO_inv h fuel (.evals (evald st.m.d (readE g.mg false s st.m).1.d (sigB s))) _ r1.1 r1.2.2 trivial trivial).1)
  | flush n => exact settle' (goO_inv h n .flush st hw hi trivial trivial).1
  | mount t n => exact settle' (goO_inv h n (.spawn (topEff st.m) t) st hw hi trivial (topEff_lt hw)).1
  | destroy e n => exact settle' (goO_inv h n (.destroyE e) st hw hi (hd e n rfl) trivial).1
  | disconnect k =>
    refine qr (m' := if affected st.m (.der k) = [] then drainD g.mg { st.m with d := disconnectD g.x k st.m.d } else st.m) ?_
    split
    · exact (drainD_q g.mg _).qaft ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Q.refl _

theorem oreach_wf {st : OS V X R} (h : OReach g st) : WF st.m := by
  induction h with
  | init vals => exact ⟨fun _ _ => rfl, (by intro p r c h; cases h), (by intro x h; cases h)⟩
  | step fuel op _ ih =>
    have hS : Stable g (fun _ => True) (fun _ => True) (fun _ => True) := by
      constructor <;> intros <;> trivial
    exact (runOp_inv hS (fun _ _ => trivial) fuel op _ ih trivial (fun _ _ _ => trivial)).1

/-- A property that holds initially and that every elementary operation keeps holds in every reachable
  state. -/
theorem oreach_inv {I : OS V X R → Prop} (h : Stable g I (fun _ => True) (fun _ => True))
    (hst : ∀ st : OS V X R, I st → I (st.up settle)) (h0 : ∀ vals, I (OS.init vals)) {st : OS V X R}
    (hr : OReach g st) : I st := by
  induction hr with
  | init vals => exact h0 vals
  | step fuel op hr ih => exact (runOp_inv h hst fuel op _ (oreach_wf hr) ih (fun _ _ _ => trivial)).2.2

end

end SvelteReactivity.Pkg07Reactivity03
