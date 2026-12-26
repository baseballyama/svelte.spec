/-
  Annex D.1, package 07-reactivity-08: what an operation leaves alone. Whatever an operation of the machine of
  `Pkg05DerivedEffects07Machine.lean` does (it may write, and create effects),
  * a derived that is up to date, and uses no signal that the operation writes, is not evaluated: its record stays the same;
  * an effect whose dependencies are up to date, and that uses no signal that the operation writes, does not run: its
    [[Deps]] stay the same, unless it is destroyed
  (`go_k`). So a read, tracked or not, does not change which effects that are up to date a later write reaches
  (`uses_kept`).

  Clause references: sec-get, sec-isdirty, sec-updatederived, sec-executederived, sec-runeffect, sec-flushbatch,
  sec-markreactions.
-/
import SvelteReactivity.Pkg07Reactivity08Origin

namespace SvelteReactivity.Pkg07Reactivity08

open SvelteReactivity.Pkg05DerivedEffects07

/-- Effect `e` has started its first run, and its dependencies are up to date (sec-isdirty). -/
def EffFresh (st : St) (e : Nat) : Prop := (st.effs e).pending = false ∧ ∀ p ∈ (st.effs e).deps, Fresh st p

/-- Dependency `p` uses signal `s`: it is `s`, or a derived that read, in its last evaluation, a signal that uses it. For a
  source, this is `Uses` (`on_src`). -/
inductive On (st : St) (s : Sig) : Dp → Prop
  | here {p : Dp} : p.sig = s → On st s p
  | der {p q : Dp} {d : Nat} : p.sig = .der d → q ∈ (st.ders d).deps → On st s q → On st s p

theorem on_src {st : St} {i : Nat} {p : Dp} : On st (.src i) p ↔ Uses st i p :=
  ⟨fun h => by induction h with | here h => exact .src h | der h h' _ ih => exact .der h h' ih,
   fun h => by induction h with | src h => exact .here h | der h h' _ ih => exact .der h h' ih⟩

theorem on_congr {st st' : St} (h : st'.ders = st.ders) {s : Sig} {p : Dp} : On st' s p ↔ On st s p :=
  ⟨fun hh => by induction hh with | here h => exact .here h | der h1 h2 _ ih => exact .der h1 (h ▸ h2) ih,
   fun hh => by induction hh with | here h => exact .here h | der h1 h2 _ ih => exact .der h1 (h ▸ h2) ih⟩

/-- No source (and no count of pending work) that `p` uses was written between `st` and `st'`. -/
def Kept (st st' : St) (p : Dp) : Prop := ∀ s, (∀ d, s ≠ .der d) → On st s p → st'.ver s = st.ver s

/-- From before an operation to after it; `x` is the effect that the operation runs, if any. -/
structure K (x : Option Nat) (st st' : St) : Prop where
  bad : st.bad = true → st'.bad = true
  evals : st'.evals = st.evals
  nd : st.nd ≤ st'.nd
  ne : st.ne ≤ st'.ne
  ver : ∀ s, (∀ d, s ≠ .der d) → st.ver s ≤ st'.ver s
  dead : ∀ e, e < st.ne → (st.effs e).dead = true → (st'.effs e).dead = true
  der : st'.bad = false → ∀ d, Fresh st (st.dp d) → Kept st st' (st.dp d) →
    st'.ders d = st.ders d ∧ st'.ver (.der d) = st.ver (.der d)
  eff : st'.bad = false → ∀ e, e < st.ne → x ≠ some e → EffFresh st e → (∀ p ∈ (st.effs e).deps, Kept st st' p) →
    (st'.effs e).dead = true ∨ ((st'.effs e).pending = false ∧ (st'.effs e).deps = (st.effs e).deps)

theorem dp_fresh {st : St} {n d : Nat} {p : Dp} (h : FreshN st n p) (hs : p.sig = .der d) : st.dp d = p := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    have h1 := h.1
    cases p with | mk s v => cases hs; simp only at h1; rw [← h1]; rfl

/-- What is up to date, and uses nothing that was written, uses the same signals after the operation, -/
theorem K.on {x : Option Nat} {st st' : St} (h : K x st st') (hb : st'.bad = false) {p : Dp} (hp : Fresh st p)
    (hk : Kept st st' p) (s : Sig) : On st' s p ↔ On st s p := by
  obtain ⟨n, hn⟩ := hp
  induction n generalizing p with
  | zero => exact hn.elim
  | succ n ih =>
    have hd : ∀ d, p.sig = .der d → st'.ders d = st.ders d := fun d hs => by
      have e := dp_fresh hn hs
      exact (h.der hb d (e ▸ ⟨n + 1, hn⟩) (e ▸ hk)).1
    constructor
    · intro hu
      cases hu with
      | here hs => exact .here hs
      | der hs hq hu =>
        rw [hd _ hs] at hq
        exact .der hs hq ((ih (fun s' h1 h2 => hk s' h1 (.der hs hq h2)) ((hn.2 _ hs).2.2.2 _ hq)).mp hu)
    · intro hu
      cases hu with
      | here hs => exact .here hs
      | der hs hq hu =>
        exact .der hs (by rw [hd _ hs]; exact hq)
          ((ih (fun s' h1 h2 => hk s' h1 (.der hs hq h2)) ((hn.2 _ hs).2.2.2 _ hq)).mpr hu)

/-- and is still up to date. -/
theorem K.fresh {x : Option Nat} {st st' : St} (h : K x st st') (hb : st'.bad = false) {p : Dp} (hp : Fresh st p)
    (hk : Kept st st' p) : Fresh st' p := by
  obtain ⟨n, hn⟩ := hp
  refine ⟨n, ?_⟩
  induction n generalizing p with
  | zero => exact hn.elim
  | succ n ih =>
    have hd : ∀ d, p.sig = .der d → st'.ders d = st.ders d ∧ st'.ver (.der d) = st.ver (.der d) := fun d hs => by
      have e := dp_fresh hn hs
      exact h.der hb d (e ▸ ⟨n + 1, hn⟩) (e ▸ hk)
    refine ⟨?_, fun d hs => ?_⟩
    · rw [← hn.1]
      by_cases hh : ∃ d, p.sig = .der d
      · obtain ⟨d, hs⟩ := hh; rw [hs]; exact (hd d hs).2
      · exact hk p.sig (fun d hs => hh ⟨d, hs⟩) (.here rfl)
    · obtain ⟨a, b, c, e⟩ := hn.2 d hs
      rw [(hd d hs).1, h.evals]
      exact ⟨Nat.lt_of_lt_of_le a h.nd, b, c, fun q hq => ih (fun s' h1 h2 => hk s' h1 (.der hs hq h2)) (e q hq)⟩

theorem Kept.split {x y : Option Nat} {a b c : St} (h : K x a b) (h' : K y b c) (hb : b.bad = false) {p : Dp} (hp : Fresh a p)
    (hk : Kept a c p) : Kept a b p ∧ Kept b c p := by
  have h1 : Kept a b p := fun s hs ho => by
    have := h.ver s hs; have := h'.ver s hs; have := hk s hs ho; omega
  exact ⟨h1, fun s hs ho => by
    have ho := (h.on hb hp h1 s).mp ho
    rw [hk s hs ho, h1 s hs ho]⟩

theorem K.trans {x : Option Nat} {a b c : St} (h : K x a b) (h' : K x b c) : K x a c := by
  refine ⟨fun hb => h'.bad (h.bad hb), h'.evals.trans h.evals, Nat.le_trans h.nd h'.nd, Nat.le_trans h.ne h'.ne,
    fun s hs => Nat.le_trans (h.ver s hs) (h'.ver s hs),
    fun e he hd => h'.dead e (Nat.lt_of_lt_of_le he h.ne) (h.dead e he hd), fun hb d hd hk => ?_,
    fun hb e he hx hf hk => ?_⟩
  · have hb' := not_bad h'.bad hb
    obtain ⟨k1, k2⟩ := hk.split h h' hb' hd
    obtain ⟨h1, h2⟩ := h.der hb' d hd k1
    have h3 := h.fresh hb' hd k1
    have h4 : b.dp d = a.dp d := by
      show (⟨.der d, b.ver (.der d)⟩ : Dp) = ⟨.der d, a.ver (.der d)⟩
      rw [h2]
    obtain ⟨h5, h6⟩ := h'.der hb d (h4 ▸ h3) (h4 ▸ k2)
    exact ⟨h5.trans h1, h6.trans h2⟩
  · have hb' := not_bad h'.bad hb
    have k := fun p hp => (hk p hp).split h h' hb' (hf.2 p hp)
    rcases h.eff hb' e he hx hf (fun p hp => (k p hp).1) with h1 | ⟨h1, h2⟩
    · exact .inl (h'.dead e (Nat.lt_of_lt_of_le he h.ne) h1)
    · rcases h'.eff hb e (Nat.lt_of_lt_of_le he h.ne) hx
        ⟨h1, fun p hp => h.fresh hb' (hf.2 p (h2 ▸ hp)) (k p (h2 ▸ hp)).1⟩ (fun p hp => (k p (h2 ▸ hp)).2) with h3 | ⟨h3, h4⟩
      · exact .inl h3
      · exact .inr ⟨h3, h4.trans h2⟩

/-- The same with fewer effects that may stay the same. -/
theorem K.weak {st st' : St} (h : K none st st') (x : Option Nat) : K x st st' :=
  ⟨h.bad, h.evals, h.nd, h.ne, h.ver, h.dead, h.der, fun hb e he _ hf => h.eff hb e he nofun hf⟩

/-- The effect that ran was not up to date. -/
theorem K.drop {st st' : St} {e : Nat} (h : K (some e) st st')
    (hn : st'.bad = false → e < st.ne → ¬ EffFresh st e) : K none st st' := by
  refine ⟨h.bad, h.evals, h.nd, h.ne, h.ver, h.dead, h.der, fun hb x hx _ hf => ?_⟩
  by_cases hh : x = e
  · subst hh; exact absurd hf (hn hb hx)
  · exact h.eff hb x hx (fun h => hh (by cases h; rfl)) hf

/-- A change that starts no evaluation and no run. -/
theorem K.same {x : Option Nat} {st st' : St} (l : L st st') (hv : ∀ s, (∀ d, s ≠ .der d) → st.ver s ≤ st'.ver s)
    (h1 : ∀ e, e < st.ne → (st.effs e).dead = true → (st'.effs e).dead = true)
    (h2 : ∀ d, d < st.nd → st'.ders d = st.ders d ∧ st'.ver (.der d) = st.ver (.der d))
    (h3 : ∀ e, e < st.ne → (st'.effs e).dead = true ∨
      ((st'.effs e).pending = (st.effs e).pending ∧ (st'.effs e).deps = (st.effs e).deps)) : K x st st' := by
  refine ⟨l.bad, l.evals, l.nd, l.ne, hv, h1, fun _ d hd _ => h2 d (fresh_deps hd).1, fun _ e he _ hf _ => ?_⟩
  rcases h3 e he with h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr ⟨h.trans hf.1, h'⟩

theorem K.of_eq {x : Option Nat} {st st' : St} (l : L st st') (h1 : st'.effs = st.effs) (h2 : st'.ders = st.ders)
    (h3 : st'.ver = st.ver) : K x st st' :=
  .same l (fun s _ => by rw [h3]; exact Nat.le_refl _) (fun e _ h => by rw [h1]; exact h)
    (fun d _ => by rw [h2, h3]; exact ⟨rfl, rfl⟩) (fun e _ => .inr ⟨by rw [h1], by rw [h1]⟩)

/-- A write of a signal that is no derived. -/
theorem K.write {x : Option Nat} {st st' : St} (l : L st st') (h1 : st'.effs = st.effs) (h2 : st'.ders = st.ders)
    (s : Sig) (hs : ∀ d, s ≠ .der d) (h3 : st'.ver = upd st.ver s (st.ver s + 1)) : K x st st' := by
  refine .same l (fun y _ => ?_) (fun e _ h => by rw [h1]; exact h)
    (fun d _ => by rw [h2, h3]; exact ⟨rfl, upd_ne (Ne.symm (hs d))⟩) (fun e _ => .inr ⟨by rw [h1], by rw [h1]⟩)
  rw [h3]; simp only [upd]; split
  · next hh => subst hh; exact Nat.le_succ _
  · exact Nat.le_refl _

theorem K.refl (x : Option Nat) (st : St) : K x st st := .of_eq (.refl st) rfl rfl rfl

theorem K.emit {x : Option Nat} (st : St) (ev : Ev) : K x st (st.emit ev) := .of_eq (l_emit _ _) rfl rfl rfl

/-- A change of the record of an effect that leaves its dependencies. -/
theorem K.setE {x : Option Nat} {st : St} {e : Nat} {r : ER} (l : L st (st.setE e r)) (h1 : (st.effs e).dead = true → r.dead = true)
    (h3 : r.dead = true ∨ (r.pending = (st.effs e).pending ∧ r.deps = (st.effs e).deps)) : K x st (st.setE e r) := by
  refine .same l (fun _ _ => Nat.le_refl _) (fun y _ hy => ?_) (fun _ _ => ⟨rfl, rfl⟩) (fun y _ => ?_)
  · simp only [St.setE, upd]; split
    · next hh => subst hh; exact h1 hy
    · exact hy
  · simp only [St.setE, upd]; split
    · next hh => subst hh; exact h3
    · exact .inr ⟨rfl, rfl⟩

theorem effs_newEff (c : Ctx) (kind : EKind) (fn : Val) (st : St) {e : Nat} (he : e < st.ne) :
    ((newEff c kind fn st).effs e).dead = (st.effs e).dead ∧ ((newEff c kind fn st).effs e).pending = (st.effs e).pending ∧
      ((newEff c kind fn st).effs e).deps = (st.effs e).deps := by
  have h0 : (addEff c kind fn st).effs e = st.effs e := upd_ne (Nat.ne_of_lt he)
  have h1 : (newEff c kind fn st).effs = (addKid c.ae st.ne (addEff c kind fn st)).effs := by
    unfold newEff; split <;> rfl
  rw [h1]
  cases c.ae with
  | none => simp only [addKid]; rw [h0]; exact ⟨rfl, rfl, rfl⟩
  | some p =>
    simp only [addKid, St.setE, upd]
    split
    · next hh => subst hh; rw [h0]; exact ⟨rfl, rfl, rfl⟩
    · rw [h0]; exact ⟨rfl, rfl, rfl⟩

theorem k_newEff {x : Option Nat} (c : Ctx) (kind : EKind) (fn : Val) (st : St) (l : L st (newEff c kind fn st)) :
    K x st (newEff c kind fn st) := by
  have h1 : (newEff c kind fn st).ders = st.ders := by
    unfold newEff addKid; split <;> (split <;> rfl)
  have h2 : (newEff c kind fn st).ver = st.ver := by
    unfold newEff addKid; split <;> (split <;> rfl)
  exact .same l (fun s _ => by rw [h2]; exact Nat.le_refl _) (fun e he h => (effs_newEff c kind fn st he).1.trans h)
    (fun d _ => by rw [h1, h2]; exact ⟨rfl, rfl⟩) (fun e he => .inr (effs_newEff c kind fn st he).2)

/-- The start of a run of effect `e`. -/
theorem k_beginE (e : Nat) (st : St) : K (some e) st (beginE e st) := by
  have hx : ∀ y, (beginE e st).effs y = upd st.effs e { st.effs e with pending := false, running := true } y := fun _ => rfl
  refine ⟨id, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun y _ hy => ?_, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ y _ hy hf _ => ?_⟩
  · rw [hx]; simp only [upd]; split
    · next hh => subst hh; exact hy
    · exact hy
  · have hy : y ≠ e := fun hh => hy (by rw [hh])
    rw [hx, upd_ne hy]; exact .inr ⟨hf.1, rfl⟩

/-- The end of a run of effect `e`. -/
theorem k_endE (e : Nat) (acc : List Dp) (b : Bool) (r : Except Err Out) (st : St) : K (some e) st (endE e acc b r st) := by
  have hx : ∀ y, (endE e acc b r st).effs y = upd st.effs e { st.effs e with
      deps := if (st.effs e).dead then (st.effs e).deps else st.acc, td := tdOf r, pending := false, running := b } y := fun _ => rfl
  refine ⟨id, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun y _ hy => ?_, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ y _ hy hf _ => ?_⟩
  · rw [hx]; simp only [upd]; split
    · next hh => subst hh; exact hy
    · exact hy
  · have hy : y ≠ e := fun hh => hy (by rw [hh])
    rw [hx, upd_ne hy]; exact .inr ⟨hf.1, rfl⟩

/-- The end of an update of derived `d`, which was not up to date: only the record of `d` changes. -/
theorem K.close {st s2 s4 : St} {d : Nat} (h : K none (push d st) s2) (l : L st s4)
    (hf : s2.bad = false → ¬ Fresh st (st.dp d)) (h1 : s4.bad = s2.bad)
    (h3 : s4.effs = s2.effs) (h4 : ∀ k, k ≠ d → s4.ders k = s2.ders k) (h5 : ∀ s, s ≠ .der d → s4.ver s = s2.ver s) :
    K none st s4 := by
  have hk : ∀ {p : Dp}, Kept st s4 p → Kept (push d st) s2 p := fun hk s hs ho => by
    rw [← h5 s (hs d)]; exact hk s hs ((on_congr (st := st) (st' := push d st) rfl).mp ho)
  refine ⟨l.bad, l.evals, l.nd, l.ne, fun s hs => ?_, fun e he hd => ?_, fun hb k hf' hk' => ?_, fun hb e he hx he' hk' => ?_⟩
  · rw [h5 s (hs d)]; exact h.ver s hs
  · rw [h3]; exact h.dead e he hd
  · have hn := hf (h1 ▸ hb)
    have hne : k ≠ d := fun hh => hn (hh ▸ hf')
    obtain ⟨a, b⟩ := h.der (h1 ▸ hb) k (fresh_push hn hf') (hk hk')
    rw [h4 k hne, h5 _ (fun hh => hne (by cases hh; rfl))]; exact ⟨a, b⟩
  · have hn := hf (h1 ▸ hb)
    rw [h3]
    exact h.eff (h1 ▸ hb) e he hx ⟨he'.1, fun p hp => fresh_push hn (he'.2 p hp)⟩ (fun p hp => hk (hk' p hp))

/-- The effect that an operation runs itself. -/
def exempt : Task → Option Nat
  | .runE _ e | .runF _ e => some e
  | _ => none

section
variable {rec : Task → St → Res} (ih : ∀ t st, K (exempt t) st (rec t st).1)
  (hl : ∀ t st, L st (rec t st).1 ∧ Sp t st (rec t st))
include ih

omit ih in
theorem k_then {x : Option Nat} {st : St} {r : Res} (h : K x st r.1) {f : Out → St → Res} (hf : ∀ o s, r = (s, .ok o) → K x s (f o s).1) :
    K x st (andThen r f).1 := by
  rcases r with ⟨s, y | o⟩
  · exact h
  · exact h.trans (hf o s rfl)

omit ih in
theorem k_startWork (c : Ctx) (st : St) : K none st (startWork c st) := by
  have l := l_startWork c st
  cases h : curB c st with
  | none =>
    have e : startWork c st = { st with nw := st.nw + 1 }.emit (.work st.nw) := by simp [startWork, h]
    rw [e] at l ⊢; exact .of_eq l rfl rfl rfl
  | some b =>
    refine .write l ?_ ?_ (.cnt b) nofun ?_ <;> (unfold startWork; rw [h]; rfl)

theorem exec_k (c : Ctx) (p : Prog) (st : St) : K none st (body rec (.exec c p) st).1 := by
  have q : ∀ (st1 : St) (p' : Prog), K none st st1 → K none st (rec (.exec c p') st1).1 := fun st1 p' h =>
    h.trans (ih (.exec c p') st1)
  cases p with
  | ret v => exact .refl _ _
  | throw x => exact .refl _ _
  | say p next => exact q _ _ (.emit _ _)
  | read s k => exact q _ _ (ih (.get c s) st)
  | write i v k =>
    simp only [body]
    split
    · split
      · split
        · exact ih (.exec c _) _
        · exact q _ _ (.write (l_setSrc i v st) rfl rfl (.src i) nofun rfl)
      · exact ih (.exec c _) _
    · exact ih (.exec c _) _
  | mkSrc v k => exact q _ _ (.of_eq (l_newSrc c v st) rfl rfl rfl)
  | mkDer fn k =>
    refine q _ _ (.same (l_newDer c fn st) (fun _ _ => Nat.le_refl _) (fun _ _ h => h) (fun d hd => ⟨?_, rfl⟩) (fun _ _ => .inr ⟨rfl, rfl⟩))
    exact upd_ne (Nat.ne_of_lt hd)
  | mkEff kind fn k => exact q _ _ (ih (.mk c kind fn) st)
  | stop e k =>
    simp only [body]
    split
    · exact q _ _ (ih (.destroy c e) st)
    · exact ih (.exec c _) _
  | tracking k => exact q _ _ (.emit _ _)
  | pending k =>
    simp only [body]
    split
    · split <;> exact q _ _ (.emit _ _)
    · split
      · exact q _ _ (.emit _ _)
      · next b _ => exact q _ _ ((K.of_eq (l_note c (.cnt b) st) rfl rfl rfl).trans (.emit _ _))
  | call u f cl k =>
    simp only [body]
    split
    · exact q _ _ (((K.emit st _).trans (ih (.exec (ctxU c) (bodyOf f cl)) _)).trans (.emit _ _))
    · exact q _ _ (ih (.exec c (bodyOf f cl)) st)
  | await k => exact .of_eq (l_job _ st _) rfl rfl rfl
  | micro f k => exact q _ _ (.of_eq (l_job (.call f) st st.np) rfl rfl rfl)
  | on f k => exact q _ _ (.of_eq (l_on f st) rfl rfl rfl)
  | start k => exact q _ _ (k_startWork c st)
  | flushSync k => exact q _ _ (ih (.flush true) st)

include hl

theorem update_k (c : Ctx) (d : Nat) (st : St) : K none st (body rec (.update c d) st).1 := by
  have l0 := (update_live hl c d st).1
  revert l0
  simp only [body]
  split
  · exact fun l0 => .of_eq l0 rfl rfl rfl
  · split
    · exact fun l0 => .of_eq l0 rfl rfl rfl
    · have a : ∀ r : Res, r = (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
          else rec (.check c (st.ders d).deps) (push d st)) → K none (push d st) r.1 ∧
          (∀ x, r.2 = .error x → r.1.bad = true) ∧
          (Fresh st (st.dp d) → r.1.bad = true ∨ r = (push d st, .ok (.dirty false))) := by
        intro r hr
        subst hr
        split
        · next hv =>
          refine ⟨.refl _ _, fun _ h => (nomatch h), fun hf => ?_⟩
          have := (fresh_deps hf).2.2.1
          cases hh : (st.ders d).val <;> simp [hh] at hv this
        · have b := (hl (.check c (st.ders d).deps) (push d st)).2
          exact ⟨ih (.check c (st.ders d).deps) (push d st), b.2.1, fun hf => b.2.2.2 (fresh_deps hf).2.2.2⟩
      generalize (if (st.ders d).val.isNone then ((push d st, .ok (.dirty true)) : Res)
          else rec (.check c (st.ders d).deps) (push d st)) = r at a ⊢
      obtain ⟨k1, a2, a4⟩ := a r rfl
      -- the update ends without an evaluation
      have hpop : L st (pop r.1) → K none st (pop r.1) := by
        intro l0
        by_cases hf : Fresh st (st.dp d)
        · rcases a4 hf with h | h
          · refine ⟨l0.bad, l0.evals, l0.nd, l0.ne, k1.ver, k1.dead, fun hb => ?_, fun hb => ?_⟩ <;>
              (have hb : r.1.bad = false := hb; rw [h] at hb; cases hb)
          · rw [h]; exact .refl _ _
        · exact k1.close l0 (fun _ => hf) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      split
      · exact hpop
      · next hx =>
        intro l0
        unfold evalD at l0 ⊢
        have k2 := ih (.exec (ctxD c (r.1.ders d).owner r.1.nr) (bodyOf (r.1.ders d).fn .plain)) (beginD d r.1)
        have k3 : K none (push d st) _ := (k1.trans (.of_eq (l_beginD d r.1) rfl rfl rfl)).trans k2
        refine k3.close l0 (fun hb hf => ?_) rfl rfl (fun k hk => by simp [pop, endD, St.emit, upd, hk]) (fun s hs => ?_)
        rotate_left
        · simp only [pop, endD, St.emit]; split
          · rfl
          · exact upd_ne hs
        rcases a4 hf with h | h
        · have := k2.bad h; rw [this] at hb; cases hb
        · rw [h] at hx; cases hx
      · exact hpop

theorem body_k (t : Task) (st : St) : K (exempt t) st (body rec t st).1 := by
  cases t with
  | exec c p => exact exec_k ih c p st
  | get c s =>
    cases s with
    | src i =>
      simp only [body]; split
      · exact .of_eq (l_note c _ st) rfl rfl rfl
      · exact .refl _ _
    | der d => exact (ih (.update c d) st).trans (.of_eq (l_note c _ _) rfl rfl rfl)
    | cnt _ => exact .refl _ _
  | update c d => exact update_k ih hl c d st
  | check c ps =>
    cases ps with
    | nil => exact .refl _ _
    | cons p ps =>
      simp only [body]
      split
      · next k _ =>
        refine k_then (ih (.update c k) st) (fun _ s _ => ?_)
        split
        · exact ih (.check c ps) _
        · exact .refl _ _
      · split
        · exact ih (.check c ps) _
        · exact .refl _ _
  | runE c e =>
    simp only [body]
    have h0 : K (some e) st (clearKids e st) := .setE (l_clearKids e st) id (.inr ⟨rfl, rfl⟩)
    refine k_then (h0.trans ((ih (.destroyL _ _) _).weak _)) (fun _ s _ => ?_)
    refine k_then ((ih (.tear _ e) _).weak _) (fun _ s _ => ?_)
    split
    · exact .refl _ _
    · exact ih (.runF c e) _
  | runF c e =>
    have h1 := ((k_beginE e st).trans ((ih (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) _).weak _)).trans
      (k_endE e st.acc (st.effs e).running
        (rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)).2 _)
    simp only [body]
    split
    · exact h1
    · split
      · exact h1.trans ((ih (.tear c e) _).weak _)
      · exact h1
  | mk c kind fn =>
    have l0 : validate c kind = none → (c.der && decide (kind ≠ .root)) = false → L st (newEff c kind fn st) := fun _ _ =>
      l_newEff c kind fn st
    simp only [body]
    split
    · exact .refl _ _
    · next h1 =>
      split
      · exact .refl _ _
      · next h2 =>
        have k0 := fun x => k_newEff (x := x) c kind fn st (l0 h1 (by simpa using h2))
        split
        · exact k0 _
        · have k1 := ((k0 (some st.ne)).trans (ih (.runF c st.ne) _)).drop (fun _ h => absurd h (Nat.lt_irrefl _))
          split
          · exact k1
          · exact k_then (k1.trans (ih (.destroy c st.ne) _)) (fun _ _ _ => .refl _ _)
  | destroy c e =>
    simp only [body]
    split
    · exact .refl _ _
    · have h0 : K none st (kill e st) := .setE (l_kill e st) (fun _ => rfl) (.inl rfl)
      exact k_then (h0.trans (ih (.destroyL c _) _)) (fun _ _ _ => ih (.tear c e) _)
  | destroyL c es =>
    cases es with
    | nil => exact .refl _ _
    | cons e es =>
      simp only [body]
      split
      · exact ih (.destroyL c es) _
      · exact k_then (ih (.destroy c e) _) (fun _ _ _ => ih (.destroyL c es) _)
  | tear c e =>
    simp only [body]
    split
    · exact .refl _ _
    · next f _ =>
      have h0 : K none st (beginT e c.ae st) :=
        (K.setE (x := none) (r := { st.effs e with td := none }) (l_setE e _ rfl rfl (.inr rfl)) id (.inr ⟨rfl, rfl⟩)).trans (.emit _ _)
      exact (h0.trans (ih (.exec (ctxT c) (f .teardown)) _)).trans (.emit _ _)
  | visit u es =>
    cases es with
    | nil => exact .refl _ _
    | cons e es =>
      simp only [body]
      split
      · exact ih (.visit u es) _
      · split
        · next hp =>
          have h0 : K none st (rec (.runE .top e) st).1 :=
            (ih (.runE .top e) st).drop (fun _ _ hf => by rw [hf.1] at hp; cases hp)
          exact k_then h0 (fun _ _ _ => ih (.visit u es) _)
        · next hp =>
          have a := ih (.check .top (st.effs e).deps) st
          have b := (hl (.check .top (st.effs e).deps) st).2.2.2.2
          generalize rec (.check .top (st.effs e).deps) st = r at a b ⊢
          rcases r with ⟨s, x | o⟩
          · exact a
          · simp only [andThen]
            split
            · next hd =>
              have h1 : K none st (rec (.runE .top e) s).1 := by
                have k2 := ih (.runE .top e) s
                refine ((K.weak a (some e)).trans k2).drop (fun hb _ hf => ?_)
                rcases b hf.2 with h | h
                · have := k2.bad h; rw [this] at hb; cases hb
                · cases h
              exact k_then h1 (fun _ _ _ => ih (.visit u es) _)
            · exact K.trans a (ih (.visit u es) _)
  | loop =>
    simp only [body]
    refine k_then (ih (.visit false _) _) (fun _ s _ => k_then (ih (.visit true _) _) (fun _ s _ => ?_))
    split
    · exact .refl _ _
    · exact ih .loop _
  | flush sync =>
    have l0 := (flush_live hl sync st).1
    have a := ih .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))
    have key : ∀ st' : St, L st st' →
        (st'.bad = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.bad ∨ st'.bad = true) →
        st'.ver = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.ver →
        st'.ders = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.ders →
        st'.effs = (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.effs → K none st st' := by
      intro st' l h1 h2 h3 h4
      have hb : st'.bad = false → (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1.bad = false := by
        intro hb
        rcases h1 with h1 | h1
        · exact h1 ▸ hb
        · rw [h1] at hb; cases hb
      have hf : ∀ p, Fresh st p → Fresh ({ st with armed := false }.emit (.enter (.flush sync) .plain)) p := fun p hp =>
        fresh_mono (st := st) (st' := { st with armed := false }.emit (.enter (.flush sync) .plain)) (fun _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ h => h) (Nat.le_refl st.nd) hp
      have hk : ∀ {p : Dp}, Kept st st' p → Kept ({ st with armed := false }.emit (.enter (.flush sync) .plain))
          (rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain))).1 p := fun hk s hs ho => by
        rw [← h2]
        exact hk s hs ((on_congr (st := st) (st' := { st with armed := false }.emit (.enter (.flush sync) .plain)) rfl).mp ho)
      refine ⟨l.bad, l.evals, l.nd, l.ne, fun s hs => ?_, fun e he hd => ?_, fun hb' d hd hk' => ?_, fun hb' e he hx hh hk' => ?_⟩
      · rw [h2]; exact a.ver s hs
      · rw [h4]; exact a.dead e he hd
      · rw [h3, h2]; exact a.der (hb hb') d (hf _ hd) (hk hk')
      · rw [h4]; exact a.eff (hb hb') e he hx ⟨hh.1, fun p hp => hf p (hh.2 p hp)⟩ (fun p hp => hk (hk' p hp))
    revert l0
    simp only [body]
    split
    · exact fun l0 => key _ l0 (.inl rfl) rfl rfl rfl
    · exact fun l0 => key _ l0 (.inr rfl) rfl rfl rfl

end

/-- Every operation of the machine, with any amount of host resources. -/
theorem go_k : ∀ (n : Nat) (t : Task) (st : St), K (exempt t) st (go n t st).1
  | 0, _, st => .of_eq (l_bad st) rfl rfl rfl
  | n + 1, t, st => body_k (go_k n) (go_live n) t st

/-- Which sources a dependency that is up to date uses, directly or through deriveds, is the same after the operation, if
  none of them was written. -/
theorem uses_kept {x : Option Nat} {st st' : St} (h : K x st st') (hb : st'.bad = false) (i : Nat)
    {p : Dp} (hp : Fresh st p) (hk : Kept st st' p) : Uses st' i p ↔ Uses st i p := by
  rw [← on_src, ← on_src]; exact h.on hb hp hk (.src i)

end SvelteReactivity.Pkg07Reactivity08
