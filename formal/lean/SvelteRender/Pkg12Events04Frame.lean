/-
  Annex D.6 (SvelteRender), work package 12-events-04: what an evaluation (`go`) changes and what it keeps
  (`Le`), for every program, task, state and amount of fuel.

  * ActiveReaction and ActiveEffect are the same after every task, whatever completes abruptly in it, and the
    reads recorded so far stay recorded (`Le.act`, `Le.aeff`, event.handler.untracked).
  * The elements, their listeners and merged objects, the effects, and the function objects that exist do not
    change (`Le.els`, `Core.clos`): a handler function is created once.
  * Without a write that changes a source, the sources and their versions are the same (`Core.src`).
  * In production mode no task adds a warning (`Core.log`, event.handler.dev-warning).
  * `go_mono`: a run that did not run out of fuel has the same result with more fuel; so `Runs` is a function
    (`Runs.det`).
-/
import SvelteRender.Pkg12Events04

namespace SvelteRender.Pkg12Events04

variable {P : Pr}

/-- The number of the events after which a value that was read may not be current: a write that changed a source, and a
    read of a derived that was being evaluated. -/
def St.ch (s : St) : Nat := s.sw + s.sr

/-- What every step keeps, apart from ActiveReaction, ActiveEffect and the deriveds being evaluated. -/
structure Core (P : Pr) (s s' : St) : Prop where
  oof : s'.oof = false → s.oof = false
  sw : s.sw ≤ s'.sw
  sr : s.sr ≤ s'.sr
  src : s'.ch = s.ch → s'.src = s.src ∧ s'.sver = s.sver
  wv : s.wv ≤ s'.wv
  els : s'.els = s.els
  ne : s'.ne = s.ne
  effs : s'.effs = s.effs
  nf : s'.nf = s.nf
  nm : s'.nm = s.nm
  expr : ∀ k, (s'.ders k).e = (s.ders k).e ∧ (s'.ders k).owner = (s.ders k).owner
  nc : s.nc ≤ s'.nc
  clos : ∀ c, c < s.nc → s'.clos c = s.clos c
  log : ∃ l, s'.log = s.log ++ l ∧ (P.dev = false → ∀ x k, Obs.warn x k ∉ l)

theorem Core.ch {s s' : St} (h : Core P s s') : s.ch ≤ s'.ch := Nat.add_le_add h.sw h.sr

/-- ActiveReaction before and after: the same reaction, with the reads recorded before and more. -/
def ActLe : Option Frame → Option Frame → Prop
  | none, b => b = none
  | some f, b => ∃ f', b = some f' ∧ f'.who = f.who ∧ ∃ l, f'.acc = f.acc ++ l

/-- What every task keeps. -/
structure Le (P : Pr) (s s' : St) : Prop extends Core P s s' where
  act : ActLe s.act s'.act
  aeff : s'.aeff = s.aeff
  busy : s'.busy = s.busy

theorem ActLe.refl (a : Option Frame) : ActLe a a := by
  cases a with
  | none => rfl
  | some f => exact ⟨f, rfl, rfl, [], by simp⟩

theorem ActLe.trans {a b c : Option Frame} (h : ActLe a b) (h' : ActLe b c) : ActLe a c := by
  cases a with
  | none => cases h; exact h'
  | some f =>
    obtain ⟨g, rfl, e1, l1, e2⟩ := h
    obtain ⟨k, rfl, e3, l2, e4⟩ := h'
    exact ⟨k, rfl, e3.trans e1, l1 ++ l2, by rw [e4, e2, List.append_assoc]⟩

theorem Core.refl (s : St) : Core P s s :=
  ⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _,
    fun _ _ => rfl, [], by simp, by simp⟩

theorem Core.trans {a b c : St} (h : Core P a b) (h' : Core P b c) : Core P a c where
  oof e := h.oof (h'.oof e)
  sw := Nat.le_trans h.sw h'.sw
  sr := Nat.le_trans h.sr h'.sr
  src e := by
    have h1 := h.ch; have h2 := h'.ch
    have e1 := h.src (by omega); have e2 := h'.src (by omega)
    exact ⟨e2.1.trans e1.1, e2.2.trans e1.2⟩
  wv := Nat.le_trans h.wv h'.wv
  els := h'.els.trans h.els
  ne := h'.ne.trans h.ne
  effs := h'.effs.trans h.effs
  nf := h'.nf.trans h.nf
  nm := h'.nm.trans h.nm
  expr k := ⟨(h'.expr k).1.trans (h.expr k).1, (h'.expr k).2.trans (h.expr k).2⟩
  nc := Nat.le_trans h.nc h'.nc
  clos c hc := (h'.clos c (Nat.lt_of_lt_of_le hc h.nc)).trans (h.clos c hc)
  log := by
    obtain ⟨l1, e1, w1⟩ := h.log
    obtain ⟨l2, e2, w2⟩ := h'.log
    refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun hd x k hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact w1 hd x k hm
    · exact w2 hd x k hm

theorem Le.refl (s : St) : Le P s s := ⟨Core.refl s, ActLe.refl _, rfl, rfl⟩

theorem Le.trans {a b c : St} (h : Le P a b) (h' : Le P b c) : Le P a c :=
  ⟨h.toCore.trans h'.toCore, h.act.trans h'.act, h'.aeff.trans h.aeff, h'.busy.trans h.busy⟩

theorem Le.andThen {s : St} {r : R} {f : St → Val → R} (h : Le P s r.1)
    (hf : ∀ s v, Le P s (f s v).1) : Le P s (r.andThen f).1 := by
  unfold R.andThen
  split
  · exact h.trans (hf _ _)
  · exact h

theorem le_record (s : St) (d : Dep) : Le P s (record s d) := by
  unfold record
  cases ha : s.act with
  | none => exact Le.refl s
  | some f =>
    refine ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
      Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ?_, rfl, rfl⟩
    rw [ha]
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only
    split
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩

theorem le_selfRead (s : St) (k : DId) : Le P s (selfRead s k).1 := by
  have h := le_record (P := P) s ⟨.d k, (s.ders k).ver, none⟩
  have e : (record s ⟨.d k, (s.ders k).ver, none⟩).sr = s.sr ∧ (record s ⟨.d k, (s.ders k).ver, none⟩).sw = s.sw := by
    unfold record; split <;> exact ⟨rfl, rfl⟩
  exact h.trans ⟨⟨id, Nat.le_refl _, by show _ ≤ s.sr + 1; omega, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp [selfRead], by simp⟩, ActLe.refl _, rfl, rfl⟩

theorem core_obs (s : St) (l : List Obs) (h : P.dev = false → ∀ x k, Obs.warn x k ∉ l) :
    Core P s (s.obs l) :=
  ⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    Nat.le_refl _, fun _ _ => rfl, l, rfl, h⟩

theorem le_obs (s : St) (l : List Obs) (h : P.dev = false → ∀ x k, Obs.warn x k ∉ l) :
    Le P s (s.obs l) := ⟨core_obs s l h, ActLe.refl _, rfl, rfl⟩

theorem le_writeS (s : St) (i : Nat) (v w : Val) : Le P s (writeS s i v w).1 := by
  unfold writeS
  split
  · exact Le.refl s
  · split
    · exact Le.refl s
    · exact ⟨⟨id, Nat.le_succ _, Nat.le_refl _, fun e => by simp only [St.ch] at e; omega, Nat.le_succ _, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ActLe.refl _, rfl, rfl⟩

theorem upd_e (s : St) (k : DId) (r : DRec) (h : r.e = (s.ders k).e ∧ r.owner = (s.ders k).owner) (j : DId) :
    (upd s.ders k r j).e = (s.ders j).e ∧ (upd s.ders k r j).owner = (s.ders j).owner := by
  unfold upd
  split
  · subst_vars; exact h
  · exact ⟨rfl, rfl⟩

theorem core_commitD (s : St) (k : DId) (v : Except Val Val) (ds : List Dep) : Core P s (commitD s k v ds) := by
  unfold commitD
  dsimp only
  split
  · exact ⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
      fun j => upd_e s k { (s.ders k) with deps := ds } ⟨rfl, rfl⟩ j, Nat.le_refl _, fun _ _ => rfl, [], by simp,
      by simp⟩
  · exact ⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_succ _, rfl, rfl, rfl, rfl, rfl,
      fun j => upd_e s k ⟨(s.ders k).e, (s.ders k).owner, some v, s.wv + 1, ds⟩ ⟨rfl, rfl⟩ j, Nat.le_refl _, fun _ _ => rfl, [],
      by simp, by simp⟩

/-- A change of ActiveReaction, ActiveEffect and the deriveds being evaluated only. -/
theorem core_ctx (s : St) (a : Option Frame) (e : Bool) (b : List DId) :
    Core P s { s with act := a, aeff := e, busy := b } :=
  ⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩

theorem commitD_ctx (s : St) (k : DId) (v : Except Val Val) (ds : List Dep) :
    (commitD s k v ds).act = s.act ∧ (commitD s k v ds).aeff = s.aeff ∧ (commitD s k v ds).busy = s.busy := by
  unfold commitD; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem le_leaveD (s : St) (k : DId) (r : R) (h : Le P (s.enterD k) r.1) : Le P s (leaveD s k r) := by
  have c := commitD_ctx { r.1 with act := s.act, aeff := s.aeff, busy := s.busy } k r.2 r.1.acc
  refine ⟨((core_ctx s _ _ _).trans h.toCore).trans ((core_ctx r.1 _ _ _).trans (core_commitD _ k r.2 _)),
    ?_, c.2.1, c.2.2⟩
  show ActLe s.act (commitD _ _ _ _).act
  rw [c.1]; exact ActLe.refl _

theorem le_restore (s : St) (r : R) (h : Core P s.quiet r.1) (hb : r.1.busy = s.busy) :
    Le P s (restore s r).1 :=
  ⟨((core_ctx s none false s.busy).trans h).trans (core_ctx r.1 _ _ _), ActLe.refl _, rfl, hb⟩

theorem le_report (s : St) (r : R) (h : Le P s r.1) : Le P s (report r) := by
  unfold report
  split
  · exact h
  · refine h.trans ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ActLe.refl _, rfl, rfl⟩

theorem le_applyV {n : Nat} (ih : ∀ t s, Le P s (go P n t s).1) (v : Val) (s : St) :
    Le P s (applyV (go P n) v s).1 := by
  unfold applyV
  split
  · exact ih _ _
  · exact Le.refl s

theorem le_callVal {n : Nat} (ih : ∀ t s, Le P s (go P n t s).1) (x : Nat) (v : Val) (s : St) :
    Le P s (callVal (go P n) x v s).1 := by
  unfold callVal
  split
  · exact ih _ _
  · exact le_obs s _ (by simp)
  · exact Le.refl s

theorem le_finishH {n : Nat} (ih : ∀ t s, Le P s (go P n t s).1) (x : Nat) (key : String) (e : Ex) (r : R) :
    Le P r.1 (finishH P (go P n) x key e r).1 := by
  have h1 : Le P r.1 (if warns P e r.2 then r.1.obs [.warn x key] else r.1) := by
    split
    · rename_i hw
      refine le_obs _ _ (fun hd => ?_)
      simp [warns, hd] at hw
    · exact Le.refl _
  unfold finishH
  dsimp only
  split
  · exact h1
  · split
    · exact h1
    · exact h1.trans (le_callVal ih x _ _)

theorem le_runH {n : Nat} (ih : ∀ t s, Le P s (go P n t s).1) (x : Nat) (l : Lis) (o : Val) (s : St) :
    Le P s (runH P (go P n) x l o s).1 := by
  unfold runH
  split
  · exact le_callVal ih x _ _
  · exact le_callVal ih x _ _
  · exact (ih _ _).trans (le_finishH ih x _ _ _)
  · exact (ih _ _).trans (le_finishH ih x _ _ _)
  · exact le_obs s _ (by simp)

theorem le_checkIn {n : Nat} (ih : ∀ t s, Le P s (go P n t s).1) (k : DId) (s : St) :
    Le P s (checkIn (go P n) k s).1 := by
  have h := ih (.chk (s.ders k).deps) { s with busy := k :: s.busy }
  exact ⟨((core_ctx s s.act s.aeff _).trans h.toCore).trans (core_ctx _ _ _ _), h.act, h.aeff, rfl⟩

/-- **What every task keeps**, whatever its completion and the fuel. -/
theorem go_le : ∀ (n : Nat) (t : Task) (s : St), Le P s (go P n t s).1
  | 0, t, s => by
    rw [go]
    exact ⟨⟨by simp, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ActLe.refl _, rfl, rfl⟩
  | n + 1, .ex t e, s => by
    have ih := go_le n
    cases e with
    | lit v => exact Le.refl s
    | func a b =>
      exact ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, Nat.le_succ _, fun c hc => by simp [go, upd, Nat.ne_of_lt hc], [], by simp [go], by simp⟩,
        ActLe.refl _, rfl, rfl⟩
    | sv i => exact ih _ _
    | dv j => exact ih _ _
    | cell i => exact Le.refl s
    | this => exact Le.refl s
    | tracking => exact Le.refl s
    | mkEffect => simp only [go]; split <;> exact Le.refl s
    | out l a => exact (ih _ _).andThen fun s v => le_obs s _ (by simp)
    | fail a => exact (ih _ _).andThen fun s v => Le.refl s
    | call f =>
      exact (ih _ _).andThen fun s v => le_applyV ih v s
    | tagged f =>
      exact (ih _ _).andThen fun s v => le_applyV ih v s
    | pick a => exact ih _ _
    | new_ => exact Le.refl s
    | setS i a => exact (ih _ _).andThen fun s v => le_writeS s i v v
    | setC i a =>
      exact (ih _ _).andThen fun s v => ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl,
        rfl, rfl, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ActLe.refl _, rfl, rfl⟩
    | incr i => exact (ih _ _).andThen fun s v => le_writeS s i v.succ v
    | seq a b => exact (ih _ _).andThen fun s v => ih _ _
    | cond c a b => exact (ih _ _).andThen fun s v => ih _ _
    | fire x ty => exact ih _ _
  | n + 1, .call c t, s => (le_obs s _ (by simp)).trans (go_le n _ _)
  | n + 1, .get (.src i), s => le_record s _
  | n + 1, .get (.d k), s => by
    simp only [go]
    split
    · exact le_selfRead s k
    · exact (go_le n _ _).andThen fun s _ => le_record s _
  | n + 1, .upd k, s => by
    simp only [go]
    split
    · exact Le.refl s
    · split
      · exact go_le n _ _
      · split
        · exact le_checkIn (go_le n) k s
        · exact (le_checkIn (go_le n) k s).trans (go_le n _ _)
  | n + 1, .chk [], s => Le.refl s
  | n + 1, .chk (⟨.src i, ver, _⟩ :: ds), s => by
    simp only [go]
    split
    · exact go_le n _ _
    · exact Le.refl s
  | n + 1, .chk (⟨.d k, ver, _⟩ :: ds), s => by
    simp only [go]
    split
    · exact Le.refl s
    · split
      · exact (go_le n _ _).trans (go_le n _ _)
      · exact go_le n _ _
  | n + 1, .exec k, s => le_leaveD s k _ (go_le n _ _)
  | n + 1, .hnd x l, s => by
    have h := le_runH (go_le n) x l (curOf s x l) (s.quiet.obs [.run x l.key])
    exact le_restore s _ ((core_obs _ _ (by simp)).trans h.toCore) h.busy
  | n + 1, .disp [], s => Le.refl s
  | n + 1, .disp ((x, l) :: hs), s => (le_report s _ (go_le n _ _)).trans (go_le n _ _)

/-- An evaluation does not start without fuel. -/
theorem oof_before {n : Nat} {t : Task} {s : St} (h : (go P n t s).1.oof = false) : s.oof = false :=
  (go_le n t s).oof h

/-! ## The steps of UpdateDerived and IsDirty -/

theorem go_upd (n : Nat) (k : DId) (s : St) : go P (n + 1) (.upd k) s =
    if k ∈ s.busy then (s, .error (.err "derived_references_self")) else
    match (s.ders k).val with
    | none => go P n (.exec k) s
    | some _ => if isClean (checkIn (go P n) k s).2
        then ((checkIn (go P n) k s).1, .ok .undef)
        else go P n (.exec k) (checkIn (go P n) k s).1 := by
  rw [go]; rfl

/-- Get of a derived (sec-get). -/
theorem go_get_d (n : Nat) (k : DId) (s : St) : go P (n + 1) (.get (.d k)) s = if k ∈ s.busy then selfRead s k else
    (go P n (.upd k) s).andThen fun s1 _ => (record s1 ⟨.d k, (s1.ders k).ver, some ((s1.ders k).val.getD (.error fuelError))⟩,
      (s1.ders k).val.getD (.error fuelError)) := by
  rw [go]

theorem go_chk_src (n i ver : Nat) (v : Option (Except Val Val)) (ds : List Dep) (s : St) :
    go P (n + 1) (.chk (⟨.src i, ver, v⟩ :: ds)) s =
      if s.sver i = ver then go P n (.chk ds) s else (s, .ok (.bool true)) := by
  rw [go]

theorem go_chk_d (n : Nat) (k : DId) (ver : Nat) (v : Option (Except Val Val)) (ds : List Dep) (s : St) :
    go P (n + 1) (.chk (⟨.d k, ver, v⟩ :: ds)) s = if k ∈ s.busy then (s, .ok (.bool true)) else
      if ((go P n (.upd k) s).1.ders k).ver = ver then go P n (.chk ds) (go P n (.upd k) s).1
      else ((go P n (.upd k) s).1, .ok (.bool true)) := by
  rw [go]

/-! ## The fuel -/

theorem andThen_oof {r : R} {f : St → Val → R} (hf : ∀ s v, Le P s (f s v).1)
    (h : (r.andThen f).1.oof = false) : r.1.oof = false := by
  unfold R.andThen at h
  split at h
  · exact (hf _ _).oof h
  · exact h

/-- Two equal first parts and two equal continuations. -/
theorem andThen_mono {r r' : R} {f f' : St → Val → R} (hf : ∀ s v, Le P s (f s v).1)
    (h : (r.andThen f).1.oof = false) (h1 : r.1.oof = false → r' = r)
    (h2 : ∀ s v, (f s v).1.oof = false → f' s v = f s v) : r'.andThen f' = r.andThen f := by
  rw [h1 (andThen_oof hf h)]
  unfold R.andThen at h ⊢
  cases hr : r.2 with
  | ok v => simp only [hr] at h ⊢; exact h2 _ _ h
  | error x => rfl

theorem applyV_mono {n : Nat} (ih : ∀ t s, (go P n t s).1.oof = false → go P (n + 1) t s = go P n t s)
    (v : Val) (s : St) (h : (applyV (go P n) v s).1.oof = false) :
    applyV (go P (n + 1)) v s = applyV (go P n) v s := by
  unfold applyV at h ⊢
  split
  · exact ih _ _ h
  · rfl

theorem callVal_mono {n : Nat} (ih : ∀ t s, (go P n t s).1.oof = false → go P (n + 1) t s = go P n t s)
    (x : Nat) (v : Val) (s : St) (h : (callVal (go P n) x v s).1.oof = false) :
    callVal (go P (n + 1)) x v s = callVal (go P n) x v s := by
  unfold callVal at h ⊢
  split
  · exact ih _ _ h
  · rfl
  · rfl

theorem finishH_mono {n : Nat} (ih : ∀ t s, (go P n t s).1.oof = false → go P (n + 1) t s = go P n t s)
    (x : Nat) (key : String) (e : Ex) (r r' : R) (hr : r.1.oof = false → r' = r)
    (h : (finishH P (go P n) x key e r).1.oof = false) :
    finishH P (go P (n + 1)) x key e r' = finishH P (go P n) x key e r := by
  rw [hr ((le_finishH (go_le n) x key e r).oof h)]
  unfold finishH at h ⊢
  dsimp only at h ⊢
  split
  · rfl
  · rename_i v hv
    split
    · rfl
    · rename_i hn
      refine callVal_mono ih _ _ _ ?_
      simpa [hv, hn] using h

theorem go_succ : ∀ (n : Nat) (t : Task) (s : St), (go P n t s).1.oof = false → go P (n + 1) t s = go P n t s
  | 0, t, s, h => by simp [go] at h
  | n + 1, .ex t e, s, h => by
    have ih := go_succ n
    have le := go_le (P := P) n
    cases e with
    | sv i => exact ih _ _ h
    | dv j => exact ih _ _ h
    | pick a => exact ih _ _ h
    | fire x ty => exact ih _ _ h
    | out l a => exact andThen_mono (P := P) (fun s v => le_obs s _ (by simp)) h (ih _ _) fun _ _ _ => rfl
    | fail a => exact andThen_mono (P := P) (fun s v => Le.refl s) h (ih _ _) fun _ _ _ => rfl
    | call f =>
      exact andThen_mono (P := P) (fun s v => le_applyV le v s) h (ih _ _) fun s v h => applyV_mono ih v s h
    | tagged f =>
      exact andThen_mono (P := P) (fun s v => le_applyV le v s) h (ih _ _) fun s v h => applyV_mono ih v s h
    | setS i a => exact andThen_mono (P := P) (fun s v => le_writeS s i v v) h (ih _ _) fun _ _ _ => rfl
    | setC i a =>
      exact andThen_mono (P := P) (fun s v => ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl,
        rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ActLe.refl _, rfl,
        rfl⟩) h (ih _ _) fun _ _ _ => rfl
    | incr i => exact andThen_mono (P := P) (fun s v => le_writeS s i v.succ v) h (ih _ _) fun _ _ _ => rfl
    | seq a b =>
      exact andThen_mono (P := P) (fun s v => le (.ex t b) s) h (ih _ _) fun s _ h => ih _ _ h
    | cond c a b =>
      exact andThen_mono (P := P) (fun s v => le (.ex t (if v.truthy then a else b)) s) h (ih _ _)
        fun s _ h => ih _ _ h
    | _ => rfl
  | n + 1, .call c t, s, h => go_succ n _ _ h
  | n + 1, .get (.src i), s, _ => rfl
  | n + 1, .get (.d k), s, h => by
    rw [go_get_d] at h ⊢
    rw [go_get_d]
    split
    · rfl
    · rename_i hb
      rw [ite_eq_right hb] at h
      exact andThen_mono (P := P) (fun s _ => le_record s _) h (go_succ n _ _) fun _ _ _ => rfl
  | n + 1, .upd k, s, h => by
    have ih := go_succ n
    have le := go_le (P := P) n
    rw [go_upd] at h ⊢
    rw [go_upd]
    split
    · rfl
    · rename_i hb
      rw [ite_eq_right hb] at h
      cases hv : (s.ders k).val with
      | none => simp only [hv] at h ⊢; exact ih _ _ h
      | some v =>
        simp only [hv] at h ⊢
        have hc : (go P n (.chk (s.ders k).deps) { s with busy := k :: s.busy }).1.oof = false := by
          split at h
          · exact h
          · exact (le (.exec k) (checkIn (go P n) k s).1).oof h
        have e : checkIn (go P (n + 1)) k s = checkIn (go P n) k s := by unfold checkIn; rw [ih _ _ hc]
        rw [e]
        split
        · rfl
        · rename_i hc'
          rw [ite_eq_right hc'] at h
          exact ih _ _ h
  | n + 1, .chk [], s, _ => rfl
  | n + 1, .chk (⟨.src i, ver, _⟩ :: ds), s, h => by
    simp only [go] at h ⊢
    split
    · rename_i hv; rw [ite_eq_left hv] at h; exact go_succ n _ _ h
    · rfl
  | n + 1, .chk (⟨.d k, ver, _⟩ :: ds), s, h => by
    have ih := go_succ n
    have le := go_le (P := P) n
    rw [go_chk_d] at h ⊢
    rw [go_chk_d]
    split
    · rfl
    · rename_i hb
      rw [ite_eq_right hb] at h
      have hc : (go P n (.upd k) s).1.oof = false := by
        split at h
        · exact (le _ _).oof h
        · exact h
      rw [ih _ _ hc]
      split
      · rename_i hv; rw [ite_eq_left hv] at h; exact ih _ _ h
      · rfl
  | n + 1, .exec k, s, h => by
    have hc : (go P n (.ex .undef (s.ders k).e) (s.enterD k)).1.oof = false :=
      ((core_ctx (P := P) _ _ _ _).trans (core_commitD _ k _ _)).oof h
    show (leaveD s k _, _) = (leaveD s k _, _)
    rw [go_succ n _ _ hc]
  | n + 1, .hnd x l, s, h => by
    have ih := go_succ n
    have h' : (runH P (go P n) x l (curOf s x l) (s.quiet.obs [.run x l.key])).1.oof = false := h
    show restore s (runH P (go P (n + 1)) x l (curOf s x l) (s.quiet.obs [.run x l.key])) =
      restore s (runH P (go P n) x l (curOf s x l) (s.quiet.obs [.run x l.key]))
    congr 1
    unfold runH at h' ⊢
    split
    · rename_i e; simp only [e] at h'; exact callVal_mono ih _ _ _ h'
    · rename_i e; simp only [e] at h'; exact callVal_mono ih _ _ _ h'
    · rename_i e; simp only [e] at h'; exact finishH_mono ih _ _ _ _ _ (ih _ _) h'
    · rename_i e; simp only [e] at h'; exact finishH_mono ih _ _ _ _ _ (ih _ _) h'
    · rfl
  | n + 1, .disp [], s, _ => rfl
  | n + 1, .disp ((x, l) :: hs), s, h => by
    have h1 : (report (go P n (.hnd x l) s)).oof = false := (go_le n _ _).oof h
    have h2 : (go P n (.hnd x l) s).1.oof = false := by
      unfold report at h1; split at h1 <;> exact h1
    show go P (n + 1) (.disp hs) (report (go P (n + 1) (.hnd x l) s)) = _
    rw [go_succ n _ _ h2, go_succ n _ _ h]
    rfl

/-- **More fuel does not change a result that was reached without running out of fuel.** -/
theorem go_mono {n m : Nat} (hm : n ≤ m) {t : Task} {s : St} (h : (go P n t s).1.oof = false) :
    go P m t s = go P n t s := by
  induction hm with
  | refl => rfl
  | step _ ih => rw [go_succ _ _ _ (by rw [ih]; exact h), ih]

/-- The result of a run does not depend on the fuel. -/
theorem Runs.det {t : Task} {s : St} {r r' : R} (h : Runs P t s r) (h' : Runs P t s r') : r = r' := by
  obtain ⟨n, rfl, hn⟩ := h
  obtain ⟨m, rfl, hm⟩ := h'
  rcases Nat.le_total n m with e | e
  · exact (go_mono e hn).symm
  · exact go_mono e hm

theorem Runs.le {t : Task} {s : St} {r : R} (h : Runs P t s r) : Le P s r.1 := by
  obtain ⟨n, rfl, _⟩ := h; exact go_le n t s

end SvelteRender.Pkg12Events04
