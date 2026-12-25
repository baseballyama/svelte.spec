/-
  Annex D.6 (SvelteRender), work package 12-events-04: the invariant of the elements with a merged object and of
  the effects that apply their attributes.

  * `EntOK`: how an attribute of the element is evaluated (sec-applyspreadattributes, sec-annex-e-events).
  * `Applied`: the merged object has the values of the last complete evaluation of the attributes, whose recorded
    reads are the dependencies of the effect.
  * `minv_moves`: the listeners agree with the merged object (`MEl`), and `Applied`, in every state.
  * `flush_current`: after a flush that completed, every effect has run and its reads are up to date.
  * `applied_value`: the value of an event attribute in the merged object is then the value of its expression for
    the current values of the signals (`Evaluates`).
-/
import SvelteRender.Pkg12Events04Spread

namespace SvelteRender.Pkg12Events04

open SvelteRender.Unify.Spread
open SvelteRender.BindEventsExt.Markup (Obj oget oset ohas merge withRemoved oget_oset)

variable {P : Pr}

/-! ## The invariant -/

/-- The merged object of `el` has the values that the last run of the effect `f` that completed normally evaluated,
    in the run that led to `s`: its recorded reads are the dependencies of `f`. -/
def Applied (P : Pr) (s : St) (f : Nat) (el : El) : Prop :=
  ∃ n s1 s2 vs, SInv P s1 ∧ (s1.act = some ⟨.eff f, []⟩ ∧ s1.aeff = true ∧ Past s2 s) ∧ evalEnts P n el.ents s1 = (s2, .ok vs) ∧ s2.oof = false ∧
    (s.effs f).deps = s2.acc ∧ Grow s2 s ∧
    ∀ k, evKey k = true → valOf el.prev k = valOf (merge vs) k ∨
      (ohas (merge vs) k = false ∧ (valOf el.prev k).nullish = true)

/-- The invariant of the elements with a merged object. -/
structure MInv (P : Pr) (s : St) : Prop where
  mel : ∀ x el, s.els x = some el → el.merges = true → MEl el
  app : ∀ f x el, (s.effs f).job = .attrs x → s.els x = some el → (s.effs f).ok = true → Applied P s f el
  has : ∀ x el, s.els x = some el → el.merges = true → ∃ f, (s.effs f).job = .attrs x

theorem minv_init : MInv P P.init :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem Applied.keep {s s' : St} {f : Nat} {el el' : El} (h : Applied P s f el) (g : Grow s s') (p : Past s s')
    (hd : (s'.effs f).deps = (s.effs f).deps) (he : el'.ents = el.ents) (hp : el'.prev = el.prev) :
    Applied P s' f el' := by
  obtain ⟨n, s1, s2, vs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨n, s1, s2, vs, h1, ⟨h2.1, h2.2.1, h2.2.2.trans p⟩, by rw [he]; exact h3, h4, by rw [hd]; exact h5, h6.trans g, by rw [hp]; exact h7⟩

theorem mel_new (p : Option Nat) (ents : List (String × Ent)) : MEl ⟨p, true, ents, [], [], ElS.init⟩ :=
  ⟨List.nodup_nil, fun k _ => rfl, fun _ h => (by cases h), fun _ _ => rfl⟩

theorem MEl.listen {el : El} (h : MEl el) (t : String) (c : Bool) (lb : String) :
    MEl { el with lis := el.lis ++ [natLis t c lb] } := by
  refine ⟨h.keyed, fun k hk => ?_, h.trace, h.attrs⟩
  have : ("" == k) = false := by simpa using (evKey_ne hk).symm
  simp only [List.filter_append, h.lis k hk]
  simp [natLis, this]

theorem next_value (prev : Obj Val) (vs : List (String × Val)) {k : String} (hk : evKey k = true) :
    valOf (nextObj prev vs) k = valOf (merge vs) k ∨
      (ohas (merge vs) k = false ∧ (valOf (nextObj prev vs) k).nullish = true) := by
  unfold valOf
  rw [oget_next _ _ hk]
  by_cases h : ohas (merge vs) k = true
  · simp [h]
  · refine .inr ⟨by simpa using h, ?_⟩
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

/-- **The invariant holds after every move.** -/
theorem minv_move {s s' : St} (m : Move P s s') (w : WF P s) (h : MInv P s) : MInv P s' := by
  have g := move_grow m w
  have p := move_past m
  have fresh : ∀ x el, s.els x = some el → x ≠ s.ne := fun x el hx => Nat.ne_of_lt (w.els x el hx).lt
  have noattr : ∀ f, (s.effs f).job ≠ .attrs s.ne := fun f hf => by
    obtain ⟨_, el, h2, _⟩ := w.job f _ hf
    exact fresh _ _ h2 rfl
  cases m with
  | eval e ho =>
    refine ⟨fun x el hx => h.mel x el (e.core.els ▸ hx), fun f x el hj hx hk => ?_, fun x el hx hm => ?_⟩
    · rw [e.core.effs] at hj hk; rw [e.core.els] at hx
      exact (h.app f x el hj hx hk).keep g p (by rw [e.core.effs]) rfl rfl
    · rw [e.core.els] at hx; rw [e.core.effs]; exact h.has x el hx hm
  | regular d hm hn ho =>
    have a := attachAll_alloc (P := P) s.ne d.events s
    have hnE : (attachAll P s.ne d.events s).1.ne = s.ne := by rw [a.eq]
    refine ⟨fun x el hx hmg => ?_, fun f x el hj hx hk => ?_, fun x el hx hmg => ?_⟩
    all_goals
      simp only [St.addEl, a.els, hnE] at hx
      by_cases e : x = s.ne
    · subst e; rw [upd_same] at hx; cases hx; cases hmg
    · rw [upd_other _ _ e] at hx; exact h.mel x el hx hmg
    · subst e; simp only [St.addEl, a.effs] at hj; exact absurd hj (noattr f)
    · rw [upd_other _ _ e] at hx
      simp only [St.addEl, a.effs] at hj hk
      exact (h.app f x el hj hx hk).keep g p (by simp only [St.addEl, a.effs]) rfl rfl
    · subst e; rw [upd_same] at hx; cases hx; cases hmg
    · rw [upd_other _ _ e] at hx; simp only [St.addEl, a.effs]; exact h.has x el hx hmg
  | merged d hm ho =>
    have a := (mkEnts_ok (P := P) d.entries s).1
    have hnE : (mkEnts P d.entries s).1.ne = s.ne := by rw [a.eq]
    have hnf : (mkEnts P d.entries s).1.nf = s.nf := by rw [a.eq]
    have hlt : ∀ f x, (s.effs f).job = .attrs x → f ≠ s.nf := fun f x hj => Nat.ne_of_lt (w.job f x hj).1
    refine ⟨fun x el hx hmg => ?_, fun f x el hj hx hk => ?_, fun x el hx hmg => ?_⟩
    all_goals
      simp only [St.addEl, St.addEff, a.els, hnE] at hx
    · by_cases e : x = s.ne
      · subst e; rw [upd_same] at hx; cases hx; exact mel_new _ _
      · rw [upd_other _ _ e] at hx; exact h.mel x el hx hmg
    · simp only [St.addEl, St.addEff, a.effs, hnf] at hj hk
      by_cases ef : f = s.nf
      · subst ef; rw [upd_same] at hk; cases hk
      · rw [upd_other _ _ ef] at hj hk
        by_cases e : x = s.ne
        · subst e; exact absurd hj (noattr f)
        · rw [upd_other _ _ e] at hx
          exact (h.app f x el hj hx hk).keep g p
            (by simp only [St.addEl, St.addEff, a.effs, hnf]; rw [upd_other _ _ ef]) rfl rfl
    · simp only [St.addEl, St.addEff, a.effs, hnf]
      by_cases e : x = s.ne
      · subst e; exact ⟨s.nf, by rw [upd_same]⟩
      · rw [upd_other _ _ e] at hx
        obtain ⟨f, hf⟩ := h.has x el hx hmg
        exact ⟨f, by rw [upd_other _ _ (hlt f x hf)]; exact hf⟩
  | effect j hj ho =>
    refine ⟨h.mel, fun f x el hjb hx hk => ?_, fun x el hx hmg => ?_⟩
    · simp only [St.addEff] at hjb hk
      by_cases ef : f = s.nf
      · subst ef; rw [upd_same] at hk; cases hk
      · rw [upd_other _ _ ef] at hjb hk
        exact (h.app f x el hjb hx hk).keep g p (by simp only [St.addEff]; rw [upd_other _ _ ef]) rfl rfl
    · obtain ⟨f, hf⟩ := h.has x el hx hmg
      exact ⟨f, by simp only [St.addEff]; rw [upd_other _ _ (Nat.ne_of_lt (w.job f x hf).1)]; exact hf⟩
  | job n f hf ho =>
    obtain ⟨s2, els', l, ho2, hi, _, e, hels⟩ := runEff_spec n f s ho
    have hjob : ∀ i, ((runEff P n f s).1.effs i).job = (s.effs i).job := fun i => by
      rw [e]
      by_cases e' : i = f
      · subst e'; simp [St.leaveE, upd]
      · simp [St.leaveE, upd, e']
    have hother : ∀ i, i ≠ f → (runEff P n f s).1.effs i = s.effs i := fun i hi => by
      rw [e]; exact upd_other _ _ hi
    have hok : ((runEff P n f s).1.effs f).ok = isOk (runEff P n f s).2 := by
      conv => lhs; rw [e]
      simp [St.leaveE, upd]
    have hels1 : (runEff P n f s).1.els = els' := by rw [e]; rfl
    have hdeps : ((runEff P n f s).1.effs f).deps = s2.acc := by rw [e]; simp [St.leaveE, upd]
    have g2 : Grow s2 (runEff P n f s).1 := by rw [e]; exact Grow.congr rfl rfl rfl rfl
    have p2 : Past s2 (runEff P n f s).1 := by
      rw [e]; exact ⟨Nat.le_refl _, fun _ _ => rfl, [], (List.append_nil _).symm⟩
    have hisok : isOk (runEff P n f s).2 = true → (runEff P n f s).2 = .ok () := fun h => by
      revert h; cases (runEff P n f s).2 <;> simp [isOk]
    rcases hels with ⟨e', hno⟩ | ⟨y, el1, vs, hj, h2, e', hev, hres⟩
    · refine ⟨fun x el hx => h.mel x el (by rw [hels1, e'] at hx; exact hx), fun i x el hjb hx hk => ?_,
        fun x el hx hmg => ?_⟩
      · rw [hjob] at hjb; rw [hels1, e'] at hx
        by_cases ei : i = f
        · subst ei; rw [hok] at hk; exact absurd hx (hno (hisok hk) x el hjb)
        · rw [hother i ei] at hk
          exact (h.app i x el hjb hx hk).keep g p (by rw [hother i ei]) rfl rfl
      · rw [hels1, e'] at hx
        obtain ⟨i, hi⟩ := h.has x el hx hmg
        exact ⟨i, by rw [hjob]; exact hi⟩
    · have hsinv : SInv P (s.enterE f) := w.inv.congr rfl rfl rfl rfl rfl (by simp [St.acc, St.enterE])
      refine ⟨fun x el hx hmg => ?_, fun i x el hjb hx hk => ?_, fun x el hx hmg => ?_⟩
      all_goals
        rw [hels1, e'] at hx
        by_cases ex : x = y
      · subst ex; rw [upd_same] at hx; cases hx; exact (h.mel x el1 h2 hmg).apply vs
      · rw [upd_other _ _ ex] at hx; exact h.mel x el hx hmg
      · subst ex; rw [upd_same] at hx; cases hx
        have ei : i = f := w.uniq i f x (by rw [hjob] at hjb; exact hjb) hj
        subst ei
        refine ⟨n, s.enterE i, s2, vs, hsinv, ⟨rfl, rfl, p2⟩, hev, ho2, hdeps, g2, fun k hk => ?_⟩
        rw [applySpread_prev]; exact next_value _ _ hk
      · rw [upd_other _ _ ex] at hx
        rw [hjob] at hjb
        have ei : i ≠ f := fun ei => by subst ei; rw [hj] at hjb; cases hjb; exact ex rfl
        rw [hother i ei] at hk
        exact (h.app i x el hjb hx hk).keep g p (by rw [hother i ei]) rfl rfl
      · subst ex; exact ⟨f, by rw [hjob]; exact hj⟩
      · rw [upd_other _ _ ex] at hx
        obtain ⟨i, hi⟩ := h.has x el hx hmg
        exact ⟨i, by rw [hjob]; exact hi⟩
  | @listen y el1 he t c lb ho =>
    refine ⟨fun x el hx hmg => ?_, fun i x el hjb hx hk => ?_, fun x el hx hmg => ?_⟩
    all_goals
      by_cases ex : x = y
    · subst ex; simp only [upd_same] at hx; cases hx; exact (h.mel x el1 he hmg).listen t c lb
    · simp only [upd_other _ _ ex] at hx; exact h.mel x el hx hmg
    · subst ex; simp only [upd_same] at hx; cases hx
      exact (h.app i x el1 hjb he hk).keep g p rfl rfl rfl
    · simp only [upd_other _ _ ex] at hx
      exact (h.app i x el hjb hx hk).keep g p rfl rfl rfl
    · subst ex; simp only [upd_same] at hx; cases hx; exact h.has x el1 he hmg
    · simp only [upd_other _ _ ex] at hx; exact h.has x el hx hmg

theorem minv_moves {s s' : St} (m : Moves P s s') (w : WF P s) (h : MInv P s) : MInv P s' := by
  induction m with
  | refl => exact h
  | tail m1 m ih => exact minv_move m (wf_moves m1 w) ih

theorem minv_reach {s : St} (h : Reach P s) : MInv P s := minv_moves (reach_moves h) wf_init minv_init

/-! ## How an attribute is evaluated -/

/-- How the attribute value `v` of an element with a merged object is evaluated: a static value; the function object
    of a function expression, created with the element; the expression, together with the other attributes; or the
    memo of an expression with a call, if the implementation memoizes. -/
inductive EntOK (P : Pr) (s : St) : AttrV → Ent → Prop
  | text (v : Val) : EntOK P s (.text v) (.const v)
  | func {arrow : Bool} {b c : Nat} (hc : c < s.nc) (h : s.clos c = ⟨arrow, b, .undef⟩) :
      EntOK P s (.ex (.func arrow b)) (.const (.fn c))
  | ex {e : Ex} (hf : e.isFunc = false) (hc : (e.hasCall && P.memo) = false) : EntOK P s (.ex e) (.ex e)
  | memo {e : Ex} {m : Nat} (hf : e.isFunc = false) (hc : e.hasCall = true) (hp : P.memo = true) (hm : m < s.nm)
      (h : (s.ders (.memo m)).e = e) : EntOK P s (.ex e) (.memo m)

theorem EntOK.keep {s s' : St} (k : Keep s s') {v : AttrV} {a : Ent} (h : EntOK P s v a) : EntOK P s' v a := by
  cases h with
  | text v => exact .text v
  | func hc h => exact .func (Nat.lt_of_lt_of_le hc k.nc) ((k.clos _ hc).trans h)
  | ex hf hc => exact .ex hf hc
  | memo hf hc hp hm h => exact .memo hf hc hp (Nat.lt_of_lt_of_le hm k.nm) ((k.memo _ hm).1.trans h)

theorem mkEnt_kind (s : St) (e : Ex) : EntOK P (mkEnt P s e).1 (.ex e) (mkEnt P s e).2 := by
  by_cases hf : e.isFunc = true
  · cases e with
    | func a b => exact .func (Nat.lt_succ_self _) (by simp [mkEnt, upd])
    | _ => simp [Ex.isFunc] at hf
  · have hf : e.isFunc = false := by simpa using hf
    have he : mkEnt P s e = if e.hasCall && P.memo then (newMemo s e none, .memo s.nm) else (s, .ex e) := by
      cases e with
      | func a b => simp [Ex.isFunc] at hf
      | _ => rfl
    rw [he]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact .memo hf hc.1 hc.2 (Nat.lt_succ_self _) (by simp [newMemo, upd])
    · rename_i hc; exact .ex hf (by simpa using hc)

theorem mkEnts_names : ∀ (as : List (String × AttrV)) (s : St), (mkEnts P as s).2.map (·.1) = as.map (·.1)
  | [], _ => rfl
  | (k, .text v) :: as, s => by
    have := mkEnts_names as s
    show k :: _ = _; rw [this]; rfl
  | (k, .ex e) :: as, s => by
    have := mkEnts_names as (mkEnt P s e).1
    show k :: _ = _; rw [this]; rfl

/-- The memo of an attribute is new, and not the memo of an attribute before it. -/
theorem mkEnt_memo (s : St) (e : Ex) : s.nm ≤ (mkEnt P s e).1.nm ∧
    ∀ m, (mkEnt P s e).2 = .memo m → m = s.nm ∧ (mkEnt P s e).1.nm = s.nm + 1 := by
  by_cases hf : e.isFunc = true
  · cases e with
    | func a b => exact ⟨Nat.le_refl _, fun m h => by cases h⟩
    | _ => simp [Ex.isFunc] at hf
  · have he : mkEnt P s e = if e.hasCall && P.memo then (newMemo s e none, .memo s.nm) else (s, .ex e) := by
      cases e with
      | func a b => simp [Ex.isFunc] at hf
      | _ => rfl
    rw [he]
    split
    · exact ⟨Nat.le_succ _, fun m h => by cases h; exact ⟨rfl, rfl⟩⟩
    · exact ⟨Nat.le_refl _, fun m h => by cases h⟩

/-- Each attribute, in its place, is evaluated as `EntOK` says; its memo is new (`mkEnt_memo`). -/
theorem mkEnts_split : ∀ (as : List (String × AttrV)) (k : String) (v : AttrV) (bs : List (String × AttrV))
    (s : St), ∃ as' a bs', (mkEnts P (as ++ (k, v) :: bs) s).2 = as' ++ (k, a) :: bs' ∧
      bs'.map (·.1) = bs.map (·.1) ∧ EntOK P (mkEnts P (as ++ (k, v) :: bs) s).1 v a ∧
      ∀ m, a = .memo m → s.nm ≤ m ∧ ∀ i m', (i, Ent.memo m') ∈ as' → m' < m
  | [], k, .text v, bs, s => ⟨[], .const v, _, rfl, mkEnts_names bs s, .text v, fun m h => by cases h⟩
  | [], k, .ex e, bs, s =>
    ⟨[], _, _, rfl, mkEnts_names bs _, (mkEnt_kind s e).keep (mkEnts_ok bs (mkEnt P s e).1).1.keep,
      fun m h => ⟨Nat.le_of_eq ((mkEnt_memo s e).2 m h).1.symm, fun i m' h => by cases h⟩⟩
  | (j, .text w) :: as, k, v, bs, s => by
    obtain ⟨as', a, bs', h1, h2, h3, h4⟩ := mkEnts_split as k v bs s
    refine ⟨(j, .const w) :: as', a, bs', ?_, h2, h3, fun m h => ⟨(h4 m h).1, fun i m' hm => ?_⟩⟩
    · show (j, Ent.const w) :: (mkEnts P (as ++ (k, v) :: bs) s).2 = _; rw [h1]; rfl
    · rcases List.mem_cons.mp hm with e | hm
      · cases e
      · exact (h4 m h).2 i m' hm
  | (j, .ex e) :: as, k, v, bs, s => by
    obtain ⟨as', a, bs', h1, h2, h3, h4⟩ := mkEnts_split as k v bs (mkEnt P s e).1
    have hn := mkEnt_memo (P := P) s e
    refine ⟨(j, (mkEnt P s e).2) :: as', a, bs', ?_, h2, h3,
      fun m h => ⟨Nat.le_trans hn.1 (h4 m h).1, fun i m' hm => ?_⟩⟩
    · show (j, (mkEnt P s e).2) :: (mkEnts P (as ++ (k, v) :: bs) (mkEnt P s e).1).2 = _; rw [h1]; rfl
    · rcases List.mem_cons.mp hm with e' | hm
      · have e' : (mkEnt P s e).2 = .memo m' := (Prod.mk.inj e').2.symm
        have h5 := hn.2 m' e'
        have h6 := (h4 m h).1
        omega
      · exact (h4 m h).2 i m' hm

/-- The evaluation of the attributes in source order (sec-applyspreadattributes step 2): the evaluation of one of
    them, between that of the others. -/
theorem evalEnts_split (n : Nat) : ∀ (as : List (String × Ent)) (k : String) (a : Ent) (bs : List (String × Ent))
    (s1 s2 : St) (vs : List (String × Val)), SInv P s1 → evalEnts P n (as ++ (k, a) :: bs) s1 = (s2, .ok vs) →
    s2.oof = false → ∃ va v vb s3 s4, vs = va ++ (k, v) :: vb ∧ vb.map (·.1) = bs.map (·.1) ∧
      evalEnt P n a s3 = (s4, .ok v) ∧ SInv P s3 ∧ Le P s1 s3 ∧ Le P s4 s2 ∧ Grow s4 s2 ∧
      ∀ B Ow, LOK B Ow s1 → (∀ k m, (k, Ent.memo m) ∈ as → ¬ B m) → Un B s1 → Kept B Ow s1 s3
  | as, k, a, bs, s1, s2, vs, hi, h, ho => by
    have names : ∀ (bs : List (String × Ent)) (s s' : St) (ws : List (String × Val)),
        evalEnts P n bs s = (s', .ok ws) → ws.map (·.1) = bs.map (·.1) := by
      intro bs
      induction bs with
      | nil => intro s s' ws h; cases h; rfl
      | cons p bs ih =>
        obtain ⟨j, b⟩ := p
        intro s s' ws h
        unfold evalEnts at h
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i w hw us hu
            cases h
            simp only [List.map_cons]
            rw [ih _ _ us (by rw [← hu])]
    induction as generalizing s1 vs with
    | nil =>
      rw [List.nil_append] at h
      unfold evalEnts at h
      dsimp only at h
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i us hu
          have h' := (Prod.mk.inj h)
          have e2 : us = us := rfl
          refine ⟨[], v, us, s1, (evalEnt P n a s1).1, ?_, names bs _ _ us (by rw [← hu]), by rw [← hv], hi,
            Le.refl s1, ?_, ?_, fun _ _ _ _ hu => .inr hu⟩
          · have := h'.2; cases this; rfl
          · rw [← h'.1]; exact evalEnts_le n bs _
          · have ho' : (evalEnts P n bs (evalEnt P n a s1).1).1.oof = false := by rw [h'.1]; exact ho
            have h1 := evalEnt_nice hi ((evalEnts_le n bs _).oof ho')
            rw [← h'.1]; exact (evalEnts_nice n bs _ h1.inv ho').grow
    | cons p as ih =>
      obtain ⟨j, b⟩ := p
      rw [List.cons_append] at h
      unfold evalEnts at h
      dsimp only at h
      split at h
      · cases h
      · rename_i w hw
        split at h
        · cases h
        · rename_i us hu
          have h' := (Prod.mk.inj h)
          have ho' : (evalEnts P n (as ++ (k, a) :: bs) (evalEnt P n b s1).1).1.oof = false := by rw [h'.1]; exact ho
          have h1 := evalEnt_nice hi ((evalEnts_le n _ _).oof ho')
          obtain ⟨va, v, vb, s3, s4, g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih _ us h1.inv (by rw [← hu, ← h'.1])
          refine ⟨(j, w) :: va, v, vb, s3, s4, ?_, g2, g3, g4, (evalEnt_le n b s1).trans g5, g6, g7,
            fun B Ow hl hb hu => (evalEnt_un n j b s1 hl (fun m e => hb j m (e ▸ List.mem_cons_self ..)) hu).trans
              (evalEnt_le n b s1).toCore g5.toCore fun hu' => g8 B Ow (hl.core (evalEnt_le n b s1).toCore)
                (fun i m hm => hb i m (List.mem_cons_of_mem _ hm)) hu'⟩
          have := h'.2; cases this; rw [g1]; rfl

theorem merge_last (va vb : List (String × Val)) (k : String) (v : Val) (h : k ∉ vb.map (·.1)) :
    ohas (merge (va ++ (k, v) :: vb)) k = true ∧ valOf (merge (va ++ (k, v) :: vb)) k = v := by
  have h1 : oget (merge (va ++ (k, v) :: vb)) k = some v := by
    unfold merge
    rw [List.foldl_append, List.foldl_cons]
    have : oget (oset (va.foldl (fun o p => oset o p.1 p.2) []) k v) k = some v := by rw [oget_oset]; simp
    generalize oset (va.foldl (fun o p => oset o p.1 p.2) []) k v = o at this ⊢
    induction vb generalizing o with
    | nil => exact this
    | cons p vb ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      refine ih h.2 _ ?_
      rw [oget_oset]
      have : (p.1 == k) = false := by simpa using Ne.symm h.1
      rw [this]; assumption
  exact ⟨has_of_oget _ _ v h1, by unfold valOf; rw [h1]; rfl⟩

/-! ## A flush that completed -/

theorem scan_true (n : Nat) : ∀ (fs : List Nat) (s : St), (scan P n fs s true).2.1 = true
  | [], _ => rfl
  | f :: fs, s => by
    unfold scan
    dsimp only
    generalize (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))) = c
    split
    · exact scan_true n fs _
    · split
      · exact scan_true n fs _
      · rfl

/-- A round that ran no effect and changed no source, and in which no derived was read while it was evaluated, found every effect up to date. -/
theorem scan_quiet (n : Nat) : ∀ (fs : List Nat) (s : St), SInv P s → (scan P n fs s false).1.oof = false →
    (scan P n fs s false).2.1 = false → (scan P n fs s false).1.ch = s.ch →
    Le P s (scan P n fs s false).1 ∧ Nice P s (scan P n fs s false).1 ∧
      ∀ f ∈ fs, (s.effs f).ran = true ∧ ∀ d ∈ (s.effs f).deps, UpToDate (scan P n fs s false).1 s.busy d
  | [], s, h, _, _, _ => ⟨Le.refl s, Nice.refl h, fun f hf => by cases hf⟩
  | f :: fs, s, h, ho, hb, hs => by
    unfold scan at ho hb hs ⊢
    dsimp only at ho hb hs ⊢
    by_cases hr : (s.effs f).ran = true
    · simp only [hr, ↓reduceIte] at ho hb hs ⊢
      split at ho
      · rename_i hc
        simp only [hc, ↓reduceIte] at hb hs ⊢
        have ho1 := scan_oof n fs _ _ ho
        have l1 := go_le (P := P) n (.chk (s.effs f).deps) s
        obtain ⟨n1, _, u1⟩ := go_spec n (.chk (s.effs f).deps) s h ho1
        have m1 := l1.toCore.ch
        have l2 : (go P n (.chk (s.effs f).deps) s).1.ch ≤ (scan P n fs (go P n (.chk (s.effs f).deps) s).1 false).1.ch :=
          scan_sw n fs _ _ ho
        have e1 : (go P n (.chk (s.effs f).deps) s).1.ch = s.ch := by omega
        obtain ⟨h1, h2, h3⟩ := scan_quiet n fs _ n1.inv ho hb (by omega)
        refine ⟨l1.trans h1, n1.trans l1 h1 h2, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · refine ⟨hr, fun d hd => ?_⟩
          have := (u1 e1).1 hc d hd
          have h4 := h2.upToDate h1 (by omega) (d := d) (by rw [l1.busy]; exact this)
          rw [l1.busy] at h4; exact h4
        · have := h3 i hi
          rw [l1.effs, l1.busy] at this; exact this
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb
        split at hb
        · rw [scan_true] at hb; cases hb
        · cases hb
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, isClean] at hb
      split at hb
      · rw [scan_true] at hb; cases hb
      · cases hb
where
  scan_sw (n : Nat) (fs : List Nat) (s : St) (b : Bool) (ho : (scan P n fs s b).1.oof = false) :
      s.ch ≤ (scan P n fs s b).1.ch := by
    induction fs generalizing s b with
    | nil => exact Nat.le_refl _
    | cons f fs ih =>
      unfold scan at ho ⊢
      dsimp only at ho ⊢
      have hc : s.ch ≤ (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s
          else (s, .ok (.bool true))).1.ch := by
        split
        · exact (go_le _ _ _).toCore.ch
        · exact Nat.le_refl _
      generalize (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))) = c
        at ho hc ⊢
      have hj : (runEff P n f c.1).1.oof = false → c.1.ch ≤ (runEff P n f c.1).1.ch := fun h => by
        obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f c.1 h
        rw [e]; exact l.toCore.ch
      split
      · rename_i hcl; rw [ite_eq_left hcl] at ho; exact Nat.le_trans hc (ih _ _ ho)
      · rename_i hcl
        rw [ite_eq_right hcl] at ho
        split
        · rename_i u hu
          simp only [hu] at ho
          exact Nat.le_trans hc (Nat.le_trans (hj (scan_oof n fs _ _ ho)) (ih _ _ ho))
        · rename_i u hu; simp only [hu] at ho; exact Nat.le_trans hc (hj ho)

/-- **After a flush that completed, every effect has run, and its recorded reads are up to date**
    (sec-flushbatch), if no derived was read while it was evaluated (`derived_references_self`) during the flush. -/
theorem flush_current (n : Nat) : ∀ (k : Nat) (s : St), WF P s → (flush P n k s).2 = true →
    (flush P n k s).1.oof = false → (flush P n k s).1.sr = s.sr → ∀ f, f < (flush P n k s).1.nf →
      ((flush P n k s).1.effs f).ran = true ∧
        ∀ d ∈ ((flush P n k s).1.effs f).deps, UpToDate (flush P n k s).1 (flush P n k s).1.busy d
  | 0, s, _, h, _, _ => by simp [flush] at h
  | k + 1, s, w, h, ho, hsr => by
    have hs := scan_moves (P := P) n (order s) s false (fun f hf => mem_order.mp hf)
    unfold flush at h ho hsr ⊢
    dsimp only at h ho hsr ⊢
    cases hr : (scan P n (order s) s false).2.2 with
    | error x => simp only [hr] at h; cases h
    | ok u =>
      simp only [hr] at h ho hsr ⊢
      split at h
      · rename_i hc
        simp only [hc, ↓reduceIte] at ho hsr ⊢
        have hm := flush_moves n k _ ho
        have m1 := moves_sr (hs (moves_oof hm ho)).2.1
        have m2 := moves_sr hm
        exact flush_current n k _ (wf_moves (hs (moves_oof hm ho)).2.1 w) h ho (by omega)
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at ho hsr ⊢
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_true, Decidable.not_not] at hc
        obtain ⟨h1, _, h3⟩ := scan_quiet n (order s) s w.inv ho hc.1 (by unfold St.ch; omega)
        intro f hf
        rw [h1.nf] at hf
        rw [h1.effs, h1.busy]
        exact h3 f (mem_order.mpr hf)

/-! ## The value of an attribute is current -/

/-- `v` is the value of the attribute expression `e` for the current values of the signals: the function object of a
    function expression; or the result of an evaluation of `e`, in an effect or in a memo, that was performed in the run
    that led to `s` (`Past`), whose recorded reads are all up to date in `s` and have the values that the signals have
    in `s`. -/
def Evaluates (P : Pr) (s : St) (e : Ex) (v : Val) : Prop :=
  (∃ arrow b c, e = .func arrow b ∧ v = .fn c ∧ s.clos c = ⟨arrow, b, .undef⟩) ∨
  (∃ f acc s1 s2, s1.act = some ⟨.eff f, acc⟩ ∧ s1.aeff = true ∧ Runs P (.ex .undef e) s1 (s2, .ok v) ∧ Past s2 s ∧
    ∀ d ∈ s2.acc, UpToDate s s.busy d ∧ s.cur d.sig = d.val) ∨
  CurrentValue P e s (.ok v)

theorem acc_sub {s s' : St} (l : Le P s s') : ∀ d ∈ s.acc, d ∈ s'.acc := by
  intro d hd
  have h := l.act
  unfold St.acc at hd ⊢
  cases ha : s.act with
  | none => rw [ha] at hd; cases hd
  | some f =>
    rw [ha] at hd h
    obtain ⟨f', h1, _, l, h2⟩ := h
    rw [h1]; simp only [h2]; exact List.mem_append_left _ hd

theorem record_sig {s : St} {f : Frame} (ha : s.act = some f) (d : Dep) :
    ∃ d' ∈ (record s d).acc, d'.sig = d.sig := by
  unfold record
  simp only [ha, St.acc]
  split
  · rename_i h
    obtain ⟨d', h1, h2⟩ := List.any_eq_true.mp h
    exact ⟨d', h1, by simpa using h2⟩
  · exact ⟨d, by simp, rfl⟩

theorem get_ok {n : Nat} {k : DId} {s : St} {v : Val} (hi : SInv P s) (ho : (go P n (.get (.d k)) s).1.oof = false)
    (h : (go P n (.get (.d k)) s).2 = .ok v) : ((go P n (.get (.d k)) s).1.ders k).val = some (.ok v) := by
  have hb : k ∉ s.busy := fun hb => by
    match n, ho, h with
    | 0, ho, _ => simp [go] at ho
    | n + 1, _, h => rw [go_get_d, ite_eq_left hb] at h; cases h
  have := ((go_spec n (.get (.d k)) s hi ho).2 hb).1
  rw [this, h]

/-- An attribute whose value was applied, and whose effect is up to date, has the current value. -/
theorem applied_value {s : St} (w : WF P s) {f : Nat} {el : El} (h : Applied P s f el)
    (hu : ∀ d ∈ (s.effs f).deps, UpToDate s s.busy d) {as bs : List (String × Ent)} {k : String} {a : Ent}
    (he : el.ents = as ++ (k, a) :: bs) (hk : evKey k = true) (hb : k ∉ bs.map (·.1)) {e : Ex}
    (ha : EntOK P s (.ex e) a) : Evaluates P s e (valOf el.prev k) := by
  obtain ⟨n, s1, s2, vs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨h2, hae, hpast⟩ := h2
  have hsome := evalEnts_some n el.ents s1 (by simp [St.acc, h2]) (by rw [h3])
  rw [h3] at hsome
  rw [he] at h3
  obtain ⟨va, v, vb, s3, s4, g1, g2, g3, g4, g5, g6, g7, _⟩ := evalEnts_split n as k a bs s1 s2 vs h1 h3 h4
  have hm := merge_last va vb k v (by rw [g2]; exact hb)
  have hv : valOf el.prev k = v := by
    rcases h7 k hk with h | ⟨h, _⟩
    · rw [h, g1]; exact hm.2
    · rw [g1, hm.1] at h; cases h
  rw [hv]
  have hcur : ∀ d ∈ s4.acc, UpToDate s s.busy d ∧ s.cur d.sig = d.val := fun d hd => by
    have hs := hsome d (acc_sub g6 d hd)
    have hd : d ∈ (s.effs f).deps := h5 ▸ acc_sub g6 d hd
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp hs
    exact ⟨hu d hd, by rw [hw']; exact (w.inv.eff f d hd).2 (hu d hd).1 w' hw'⟩
  have ho4 : s4.oof = false := g6.oof h4
  cases ha with
  | func hc h =>
    cases g3
    exact .inl ⟨_, _, _, rfl, rfl, h⟩
  | ex hf hc =>
    have hact := g5.act
    rw [h2] at hact
    obtain ⟨fr, e1, e2, _, _⟩ := hact
    refine .inr (.inl ⟨f, fr.acc, s3, s4, by rw [e1]; cases fr; cases e2; rfl, g5.aeff.trans hae, ⟨n, g3, ho4⟩,
      g6.toCore.past.trans hpast, hcur⟩)
  | @memo _ m hf hc hp hm' h =>
    refine .inr (.inr ?_)
    have g3' : go P n (.get (.d (.memo m))) s3 = (s4, .ok v) := g3
    have hval : (s4.ders (.memo m)).val = some (.ok v) := by
      have := get_ok (n := n) (k := .memo m) (v := v) g4 (by rw [g3']; exact ho4) (by rw [g3'])
      rw [g3'] at this; exact this
    have hact := g5.act
    rw [h2] at hact
    obtain ⟨fr, e1, _, _⟩ := hact
    -- the read of the memo is recorded
    obtain ⟨d, hd, hsig⟩ : ∃ d ∈ s4.acc, d.sig = .d (.memo m) := by
      cases n with
      | zero => have := ho4; have e := congrArg (·.1.oof) g3'; simp [go] at e; rw [this] at e; cases e
      | succ n =>
        have l := go_le (P := P) n (.upd (.memo m)) s3
        have hact := l.act
        rw [e1] at hact
        obtain ⟨fr2, e2, _, _⟩ := hact
        rw [go_get_d] at g3'
        split at g3'
        · cases g3'
        unfold R.andThen at g3'
        split at g3'
        · have := (Prod.mk.inj g3').1
          rw [← this]
          exact record_sig e2 _
        · cases g3'
    obtain ⟨hup, hcu⟩ := hcur d hd
    have hfresh := hup.2 _ hsig
    -- the memo still has the value that was read
    have hsv : (s.ders (.memo m)).val = some (.ok v) := by
      rcases (g7.trans h6).sig (.d (.memo m)) with ⟨_, e⟩ | e
      · exact e.trans hval
      · exfalso
        have h8 := hup.1
        rw [hsig] at h8
        have hi4 : SInv P s4 := by
          have := evalEnt_nice (n := n) (a := .memo m) g4 (by rw [g3]; exact ho4)
          rw [g3] at this; exact this.inv
        have := (hi4.acc d hd).1
        omega
    have hrun := w.inv.run _ _ hsv
    rw [h] at hrun
    refine ⟨_, _, hrun, fun d' hd' => ?_⟩
    have := hfresh.dep hd'
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp (hrun.some d' hd')
    exact ⟨this, by rw [hw']; exact (w.inv.deps _ d' hd').2 this.1 w' hw'⟩

end SvelteRender.Pkg12Events04
