/-
  Annex D.6 (SvelteRender), work package 12-events-04: the states of a run, and what holds in all of them.

  * `Ev P s s'`: what an evaluation keeps, with ActiveReaction and ActiveEffect left out, so that it covers the
    states in the middle of an evaluation too.
  * `Alloc`: the creation of function objects and memos.
  * `HOK P s x name e h`: `h` is the handler function that CreateHandlerFunction (sec-createhandlerfunction)
    gives for the expression `e` of the attribute `name` of the element `x`. `attachAll_filter`: an element has
    exactly this handler for the attribute.
-/
import SvelteRender.Pkg12Events04Un

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread (evKey ElS)

variable {P : Pr}

/-! ## Evaluations -/

/-- What an evaluation keeps. -/
structure Ev (P : Pr) (s s' : St) : Prop where
  core : Core P s s'
  inv : SInv P s → SInv P s' ∧ Grow s s'
  un : ∀ B Ow, LOK B Ow s → Un B s → Kept B Ow s s'

theorem Ev.refl (s : St) : Ev P s s := ⟨Core.refl s, fun h => ⟨h, Grow.refl s⟩, fun _ _ _ h => .inr h⟩

theorem Ev.trans {a b c : St} (h : Ev P a b) (h' : Ev P b c) : Ev P a c :=
  ⟨h.core.trans h'.core, fun i => ⟨(h'.inv (h.inv i).1).1, (h.inv i).2.trans (h'.inv (h.inv i).1).2⟩, fun B Ow hl hu =>
    (h.un B Ow hl hu).trans h.core h'.core (h'.un B Ow (hl.core h.core))⟩

/-- A task that names no memo is an evaluation. -/
theorem ev_task {n : Nat} {t : Task} {s : St} (ho : (go P n t s).1.oof = false) (hx : ∀ k, t ≠ .exec k)
    (ha : ∀ B Ow, LOK B Ow s → Un B s → Avoid B Ow t) : Ev P s (go P n t s).1 := by
  refine ⟨(go_le n t s).toCore, fun h => ?_, fun B Ow hl hu => go_un n t s hl (ha B Ow hl hu) hu⟩
  have h1 := go_spec n t s h ho
  cases t with
  | get g =>
    cases g with
    | src i => exact ⟨Nice.inv h1, Nice.grow h1⟩
    | d k => exact ⟨h1.1.inv, h1.1.grow⟩
  | upd k => exact ⟨h1.1.inv, h1.1.grow⟩
  | chk ds => exact ⟨h1.1.inv, h1.1.grow⟩
  | exec k => exact absurd rfl (hx k)
  | ex _ _ => exact ⟨Nice.inv h1, Nice.grow h1⟩
  | call _ _ => exact ⟨Nice.inv h1, Nice.grow h1⟩
  | hnd _ _ => exact ⟨Nice.inv h1, Nice.grow h1⟩
  | disp _ => exact ⟨Nice.inv h1, Nice.grow h1⟩

theorem ev_ex {n : Nat} {t : Val} {e : Ex} {s : St} (ho : (go P n (.ex t e) s).1.oof = false) :
    Ev P s (go P n (.ex t e) s).1 := ev_task ho (fun _ h => by cases h) fun _ _ _ _ => trivial

theorem ev_disp {n x : Nat} {t : String} {hs : List (Nat × Lis)} {s : St}
    (hm : ∀ p ∈ hs, p ∈ handlersAt s x t) (ho : (go P n (.disp hs) s).1.oof = false) :
    Ev P s (go P n (.disp hs) s).1 :=
  ev_task ho (fun _ h => by cases h) fun _ _ hl _ p hp => avoid_handlersAt hl x t p (hm p hp)

/-- A change of the reported exceptions and of the log without a warning. -/
theorem ev_errs (s : St) (l : List Val) : Ev P s { s with errs := l } :=
  ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩,
    fun h => ⟨h.congr rfl rfl rfl rfl rfl h.acc, Grow.congr rfl rfl rfl rfl⟩,
    fun _ _ _ h => .inr (h.congr rfl rfl rfl)⟩

theorem ev_report {s : St} {r : R} (h : Ev P s r.1) : Ev P s (report r) := by
  unfold report
  split
  · exact h
  · exact h.trans (ev_errs _ _)

/-- A new ActiveReaction without recorded reads. -/
theorem ev_enter (s : St) (a : Option Who) (e : Bool) (b : List DId) (l : List Obs)
    (hl : P.dev = false → ∀ x k, Obs.warn x k ∉ l) :
    Ev P s ({ s with act := a.map (⟨·, []⟩), aeff := e, busy := b }.obs l) := by
  have ha : ({ s with act := a.map (⟨·, []⟩), aeff := e, busy := b }.obs l).acc = [] := by cases a <;> rfl
  exact ⟨(core_ctx s _ _ _).trans (core_obs _ l hl),
    fun h => ⟨h.congr rfl rfl rfl rfl rfl (by rw [ha]; simp), Grow.congr rfl rfl rfl rfl⟩,
    fun _ _ _ h => .inr (h.ctx rfl rfl (by rw [ha]; simp))⟩

/-! ## The creation of closures and memos -/

/-- `s'` is `s` with new function objects and new memos, whose owner satisfies `O`. -/
structure Alloc (O : Option (Nat × String) → Prop) (s s' : St) : Prop where
  eq : s' = { s with clos := s'.clos, nc := s'.nc, ders := s'.ders, nm := s'.nm }
  nc : s.nc ≤ s'.nc
  clos : ∀ c, c < s.nc → s'.clos c = s.clos c
  nm : s.nm ≤ s'.nm
  old : ∀ k, (∀ m, k = .memo m → m < s.nm ∨ s'.nm ≤ m) → s'.ders k = s.ders k
  new : ∀ m, s.nm ≤ m → m < s'.nm → ∃ e o, s'.ders (.memo m) = { e, owner := o } ∧ O o

variable {O : Option (Nat × String) → Prop}

theorem Alloc.refl (s : St) : Alloc O s s :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, fun _ h h' => by omega⟩

theorem Alloc.trans {a b c : St} (h : Alloc O a b) (h' : Alloc O b c) : Alloc O a c := by
  refine ⟨?_, Nat.le_trans h.nc h'.nc, fun x hx => ?_, Nat.le_trans h.nm h'.nm, fun k hk => ?_, fun m h1 h2 => ?_⟩
  · have e := h'.eq; rw [h.eq] at e; exact e
  · rw [h'.clos x (Nat.lt_of_lt_of_le hx h.nc), h.clos x hx]
  · have h1 := h.nm; have h2 := h'.nm
    rw [h'.old k fun m e => ?_, h.old k fun m e => ?_]
    · rcases hk m e with h | h <;> omega
    · rcases hk m e with h | h <;> omega
  · by_cases hb : m < b.nm
    · obtain ⟨e, o, h3, h4⟩ := h.new m h1 hb
      refine ⟨e, o, ?_, h4⟩
      rw [h'.old _ fun m' e' => by cases e'; exact .inl hb, h3]
    · exact h'.new m (by omega) h2

theorem alloc_func (s : St) (k : Clo) : Alloc O s { s with clos := upd s.clos s.nc k, nc := s.nc + 1 } :=
  ⟨rfl, Nat.le_succ _, fun c hc => by simp [upd, Nat.ne_of_lt hc], Nat.le_refl _, fun _ _ => rfl,
    fun _ h h' => absurd h' (Nat.not_lt.mpr h)⟩

theorem alloc_memo (s : St) (e : Ex) (o : Option (Nat × String)) (ho : O o) : Alloc O s (newMemo s e o) := by
  refine ⟨rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_succ _, fun k hk => ?_, fun m h h' => ?_⟩
  · have : k ≠ .memo s.nm := fun e => by
      rcases hk _ e with h | h
      · omega
      · have : s.nm + 1 ≤ s.nm := h
        omega
    simp [newMemo, upd, this]
  · have h'' : m < s.nm + 1 := h'
    have : m = s.nm := by omega
    subst this
    exact ⟨e, o, by simp [newMemo, upd], ho⟩

/-- No recorded read is of a memo that does not exist yet; such a memo has no value. -/
def Bound (s : St) : Prop := Un (fun m => s.nm ≤ m) s

theorem Alloc.acc {s s' : St} (h : Alloc O s s') : s'.acc = s.acc := by rw [h.eq]; rfl

theorem Alloc.effs {s s' : St} (h : Alloc O s s') : s'.effs = s.effs := by rw [h.eq]

theorem Alloc.els {s s' : St} (h : Alloc O s s') : s'.els = s.els := by rw [h.eq]

theorem Alloc.wv {s s' : St} (h : Alloc O s s') : s'.wv = s.wv := by rw [h.eq]

theorem Alloc.src {s s' : St} (h : Alloc O s s') : s'.src = s.src := by rw [h.eq]

theorem Alloc.sver {s s' : St} (h : Alloc O s s') : s'.sver = s.sver := by rw [h.eq]

/-- Untouched memos stay untouched when others are created. -/
theorem Alloc.un {s s' : St} (h : Alloc O s s') {B : Nat → Prop} (hu : Un B s) : Un B s' := by
  have hd : ∀ k, s'.ders k = s.ders k ∨ ((s'.ders k).val = none ∧ (s'.ders k).ver = 0 ∧ (s'.ders k).deps = []) := fun k => by
    by_cases hk : ∀ m, k = .memo m → m < s.nm ∨ s'.nm ≤ m
    · exact .inl (h.old k hk)
    · have ⟨m, hm⟩ := Classical.not_forall.mp hk
      have ⟨e, hm⟩ := Classical.not_imp.mp hm
      subst e
      obtain ⟨e, o, h1, _⟩ := h.new m (by omega) (by omega)
      exact .inr (by rw [h1]; exact ⟨rfl, rfl, rfl⟩)
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun k d hk => ?_, fun d hk => hu.acc d (h.acc ▸ hk), fun f d hk => hu.eff f d (h.effs ▸ hk)⟩
  · rcases hd (.memo m) with e | e
    · rw [e]; exact hu.val m hm
    · exact e.1
  · rcases hd (.memo m) with e | e
    · rw [e]; exact hu.ver m hm
    · exact e.2.1
  · rcases hd k with e | e
    · rw [e] at hk; exact hu.deps k d hk
    · rw [e.2.2] at hk; cases hk

theorem Alloc.past {s s' : St} (h : Alloc O s s') : Past s s' := ⟨h.nc, h.clos, [], by rw [h.eq]; simp⟩

/-- The invariant of the deriveds after the creation of memos. -/
theorem Alloc.inv {s s' : St} (h : Alloc O s s') (hu : Bound s) (hi : SInv P s) : SInv P s' := by
  have hd : ∀ k, s'.ders k = s.ders k ∨ ∃ e o, s'.ders k = { e, owner := o } := fun k => by
    by_cases hk : ∀ m, k = .memo m → m < s.nm ∨ s'.nm ≤ m
    · exact .inl (h.old k hk)
    · have ⟨m, hm⟩ := Classical.not_forall.mp hk
      have ⟨e, hm⟩ := Classical.not_imp.mp hm
      subst e
      obtain ⟨e, o, h1, _⟩ := h.new m (by omega) (by omega)
      exact .inr ⟨e, o, h1⟩
  have dok : ∀ d, (∀ m, s.nm ≤ m → d.sig ≠ .d (.memo m)) → DOK s d → DOK s' d := fun d hn ho => by
    refine ⟨h.wv ▸ ho.1, fun e => ?_⟩
    cases hs : d.sig with
    | src i =>
      intro v hv
      rw [hs] at e
      have := ho.2 (by rw [hs]; rw [← e]; simp [St.curVer, h.sver]) v hv
      rw [hs] at this; rw [← this]; simp [St.cur, h.src]
    | d k =>
      have hk : s'.ders k = s.ders k := h.old k fun m em => by
        subst em
        exact Decidable.byContradiction fun hc => hn m (by omega) hs
      intro v hv
      rw [hs] at e
      have := ho.2 (by rw [hs]; rw [← e]; simp [St.curVer, hk]) v hv
      rw [hs] at this; rw [← this]; simp [St.cur, hk]
  refine ⟨fun i => by rw [h.sver, h.wv]; exact hi.sver i, fun k => ?_, fun k d hk => ?_, fun d hk => ?_,
    fun f d hk => ?_, fun k v hv => ?_⟩
  · rcases hd k with e | ⟨_, _, e⟩
    · rw [e, h.wv]; exact hi.dver k
    · rw [e]; exact Nat.zero_le _
  · rcases hd k with e | ⟨_, _, e⟩
    · rw [e] at hk; exact dok d (hu.deps k d hk) (hi.deps k d hk)
    · rw [e] at hk; cases hk
  · rw [h.acc] at hk; exact dok d (hu.acc d hk) (hi.acc d hk)
  · rw [h.effs] at hk; exact dok d (hu.eff f d hk) (hi.eff f d hk)
  · rcases hd k with e | ⟨_, _, e⟩
    · rw [e] at hv ⊢; exact (hi.run k v hv).keep h.past
    · rw [e] at hv; cases hv

/-- No signal changes when memos are created. -/
theorem Alloc.grow {s s' : St} (h : Alloc O s s') (hu : Bound s) : Grow s s' := by
  have hd : ∀ k, (s'.ders k).ver = (s.ders k).ver ∧ (s'.ders k).val = (s.ders k).val := fun k => by
    by_cases hk : ∀ m, k = .memo m → m < s.nm ∨ s'.nm ≤ m
    · rw [h.old k hk]; exact ⟨rfl, rfl⟩
    · have ⟨m, hm⟩ := Classical.not_forall.mp hk
      have ⟨e, hm⟩ := Classical.not_imp.mp hm
      subst e
      obtain ⟨e, o, h1, _⟩ := h.new m (by omega) (by omega)
      rw [h1, hu.val m (by omega), hu.ver m (by omega)]; exact ⟨rfl, rfl⟩
  refine ⟨Nat.le_of_eq h.wv.symm, fun x => .inl ?_, fun k hk => by rw [(hd k).2]; exact hk⟩
  cases x with
  | src i => exact ⟨by simp [St.curVer, h.sver], by simp [St.cur, h.src]⟩
  | d k => exact hd k

theorem Alloc.bound {s s' : St} (h : Alloc O s s') (hu : Bound s) : Bound s' := by
  have h1 := h.un hu
  have h2 := h.nm
  exact ⟨fun m hm => h1.val m (Nat.le_trans h2 hm), fun m hm => h1.ver m (Nat.le_trans h2 hm), fun k d hd m hm => h1.deps k d hd m (Nat.le_trans h2 hm),
    fun d hd m hm => h1.acc d hd m (Nat.le_trans h2 hm), fun f d hd m hm => h1.eff f d hd m (Nat.le_trans h2 hm)⟩

/-- `h` is the handler function that CreateHandlerFunction (sec-createhandlerfunction) gives for the handler
    expression of the event attribute `name` of the element `x`. -/
inductive HOK (P : Pr) (s : St) (x : Nat) (name : String) : Ex → HFn → Prop
  | func {arrow : Bool} {b c : Nat} (hc : c < s.nc) (h : s.clos c = ⟨arrow, b, .undef⟩) :
      HOK P s x name (.func arrow b) (.value (.fn c))
  | reread {e : Ex} (hf : e.isFunc = false) (hc : (e.hasCall && P.memo) = false) : HOK P s x name e (.reread e)
  | memo {e : Ex} {m : Nat} (hf : e.isFunc = false) (hc : e.hasCall = true) (hp : P.memo = true)
      (hm : m < s.nm) (h : (s.ders (.memo m)).e = e ∧ (s.ders (.memo m)).owner = some (x, name)) :
      HOK P s x name e (.memo m e)

/-- What later states keep of function objects and memos. -/
structure Keep (s s' : St) : Prop where
  nc : s.nc ≤ s'.nc
  clos : ∀ c, c < s.nc → s'.clos c = s.clos c
  nm : s.nm ≤ s'.nm
  memo : ∀ m, m < s.nm → (s'.ders (.memo m)).e = (s.ders (.memo m)).e ∧
    (s'.ders (.memo m)).owner = (s.ders (.memo m)).owner

theorem Keep.refl (s : St) : Keep s s := ⟨Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Keep.trans {a b c : St} (h : Keep a b) (h' : Keep b c) : Keep a c :=
  ⟨Nat.le_trans h.nc h'.nc, fun x hx => (h'.clos x (Nat.lt_of_lt_of_le hx h.nc)).trans (h.clos x hx),
    Nat.le_trans h.nm h'.nm, fun m hm => by
      have h1 := h'.memo m (Nat.lt_of_lt_of_le hm h.nm); have h2 := h.memo m hm
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩

theorem Alloc.keep {s s' : St} (h : Alloc O s s') : Keep s s' :=
  ⟨h.nc, h.clos, h.nm, fun m hm => by
    rw [h.old _ fun m' e => by cases e; exact .inl hm]; exact ⟨rfl, rfl⟩⟩

theorem Core.keep {s s' : St} (h : Core P s s') : Keep s s' :=
  ⟨h.nc, h.clos, Nat.le_of_eq h.nm.symm, fun _ _ => h.expr _⟩

theorem HOK.keep {s s' : St} (k : Keep s s') {x : Nat} {name : String} {e : Ex} {h : HFn}
    (hh : HOK P s x name e h) : HOK P s' x name e h := by
  cases hh with
  | func hc h => exact .func (Nat.lt_of_lt_of_le hc k.nc) ((k.clos _ hc).trans h)
  | reread hf hc => exact .reread hf hc
  | memo hf hc hp hm h =>
    exact .memo hf hc hp (Nat.lt_of_lt_of_le hm k.nm) ⟨(k.memo _ hm).1.trans h.1, (k.memo _ hm).2.trans h.2⟩

/-- The function object or the memo of a handler function was created after the state `s`. -/
def HFn.newIn (s : St) (h : HFn) : Prop :=
  (∀ c, h = .value (.fn c) → s.nc ≤ c) ∧ ∀ m e, h = .memo m e → s.nm ≤ m

theorem mkHandler_new (x : Nat) (name : String) (s : St) (e : Ex) : (mkHandler P x name s e).2.newIn s := by
  unfold mkHandler
  split
  · exact ⟨fun c h => by cases h; exact Nat.le_refl _, fun m e h => by cases h⟩
  · split
    · exact ⟨fun c h => (by cases h), fun m e h => by cases h; exact Nat.le_refl _⟩
    · exact ⟨fun c h => (by cases h), fun m e h => by cases h⟩

theorem mkHandler_ok (x : Nat) (name : String) (s : St) (e : Ex) :
    Alloc (fun o => ∃ k, o = some (x, k)) s (mkHandler P x name s e).1 ∧
      HOK P (mkHandler P x name s e).1 x name e (mkHandler P x name s e).2 := by
  by_cases hf : e.isFunc = true
  · cases e with
    | func a b => exact ⟨alloc_func s _, .func (Nat.lt_succ_self _) (by simp [mkHandler, upd])⟩
    | _ => simp [Ex.isFunc] at hf
  · have hf : e.isFunc = false := by simpa using hf
    have he : mkHandler P x name s e = if e.hasCall && P.memo then (newMemo s e (some (x, name)), .memo s.nm e)
        else (s, .reread e) := by
      cases e with
      | func a b => simp [Ex.isFunc] at hf
      | _ => rfl
    rw [he]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨alloc_memo s e _ ⟨name, rfl⟩, .memo hf hc.1 hc.2 (Nat.lt_succ_self _) (by simp [newMemo, upd])⟩
    · rename_i hc
      exact ⟨Alloc.refl s, .reread hf (by simpa using hc)⟩

theorem attachAll_alloc (x : Nat) : ∀ (as : List (String × Ex)) (s : St),
    Alloc (fun o => ∃ k, o = some (x, k)) s (attachAll P x as s).1
  | [], s => Alloc.refl s
  | (name, e) :: as, s => (mkHandler_ok x name s e).1.trans (attachAll_alloc x as _)

/-- The listeners of the event attributes of an element: one per attribute, in order. -/
theorem attachAll_mem (x : Nat) : ∀ (as : List (String × Ex)) (s : St) (l : Lis), l ∈ (attachAll P x as s).2 →
    ∃ name e h, (name, e) ∈ as ∧ l = lisOf name h ∧ HOK P (attachAll P x as s).1 x name e h
  | [], s, l, hl => by cases hl
  | (name, e) :: as, s, l, hl => by
    obtain ⟨h1, h2⟩ := mkHandler_ok (P := P) x name s e
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨name, e, _, List.mem_cons_self .., rfl, h2.keep (attachAll_alloc x as _).keep⟩
    · obtain ⟨n, e', h, h3, h4, h5⟩ := attachAll_mem x as _ l hl
      exact ⟨n, e', h, List.mem_cons_of_mem _ h3, h4, h5⟩

theorem attachAll_filter (x : Nat) (name : String) (e : Ex) : ∀ (as : List (String × Ex)) (s : St),
    (as.map (·.1)).Nodup → (name, e) ∈ as →
    ∃ h, (attachAll P x as s).2.filter (·.key == name) = [lisOf name h] ∧
      HOK P (attachAll P x as s).1 x name e h ∧ h.newIn s
  | [], s, _, hm => by cases hm
  | (n, e') :: as, s, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2⟩ := mkHandler_ok (P := P) x n s e'
    have hs : (attachAll P x ((n, e') :: as) s).2 =
        lisOf n (mkHandler P x n s e').2 :: (attachAll P x as (mkHandler P x n s e').1).2 := rfl
    have hs1 : (attachAll P x ((n, e') :: as) s).1 = (attachAll P x as (mkHandler P x n s e').1).1 := rfl
    have hkey : (lisOf n (mkHandler P x n s e').2).key = n := rfl
    rw [hs, hs1, List.filter_cons, hkey]
    rcases List.mem_cons.mp hm with e0 | hm
    · cases e0
      refine ⟨_, ?_, h2.keep (attachAll_alloc x as _).keep, mkHandler_new x name s e⟩
      have : (attachAll P x as (mkHandler P x name s e).1).2.filter (·.key == name) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl he
        obtain ⟨n', e', h, h3, h4, _⟩ := attachAll_mem x as _ l hl
        subst h4
        have : n' = name := by simpa [lisOf] using he
        subst this
        exact hn.1 (List.mem_map.mpr ⟨_, h3, rfl⟩)
      rw [this]; simp
    · have hne : (n == name) = false := by
        simp only [beq_eq_false_iff_ne]
        intro e0; subst e0
        exact hn.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      rw [hne]
      obtain ⟨h, h3, h4, h5⟩ := attachAll_filter x name e as _ hn.2 hm
      exact ⟨h, h3, h4, fun c e => Nat.le_trans h1.nc (h5.1 c e), fun m e' e => Nat.le_trans h1.nm (h5.2 m e' e)⟩

theorem mkEnt_ok (s : St) (e : Ex) : Alloc (· = none) s (mkEnt P s e).1 ∧
    ∀ m, (mkEnt P s e).2 = .memo m → m < (mkEnt P s e).1.nm ∧ ((mkEnt P s e).1.ders (.memo m)).owner = none := by
  by_cases hf : e.isFunc = true
  · cases e with
    | func a b => exact ⟨alloc_func s _, fun m h => by cases h⟩
    | _ => simp [Ex.isFunc] at hf
  · have he : mkEnt P s e = if e.hasCall && P.memo then (newMemo s e none, .memo s.nm) else (s, .ex e) := by
      cases e with
      | func a b => simp [Ex.isFunc] at hf
      | _ => rfl
    rw [he]
    split
    · exact ⟨alloc_memo s e _ rfl, fun m h => by cases h; exact ⟨Nat.lt_succ_self _, by simp [newMemo, upd]⟩⟩
    · exact ⟨Alloc.refl s, fun m h => by cases h⟩

theorem mkEnts_ok : ∀ (as : List (String × AttrV)) (s : St), Alloc (· = none) s (mkEnts P as s).1 ∧
    ∀ k m, (k, Ent.memo m) ∈ (mkEnts P as s).2 →
      m < (mkEnts P as s).1.nm ∧ ((mkEnts P as s).1.ders (.memo m)).owner = none
  | [], s => ⟨Alloc.refl s, fun k m h => by cases h⟩
  | (k, .text v) :: as, s => by
    obtain ⟨h1, h2⟩ := mkEnts_ok as s
    refine ⟨h1, fun k' m h => ?_⟩
    rcases List.mem_cons.mp h with e | h
    · cases e
    · exact h2 k' m h
  | (k, .ex e) :: as, s => by
    obtain ⟨h1, h2⟩ := mkEnt_ok (P := P) s e
    obtain ⟨h3, h4⟩ := mkEnts_ok as (mkEnt P s e).1
    refine ⟨h1.trans h3, fun k' m h => ?_⟩
    rcases List.mem_cons.mp h with e0 | h
    · have e0 : (mkEnt P s e).2 = .memo m := (Prod.mk.inj e0).2.symm
      have := h2 m e0
      exact ⟨Nat.lt_of_lt_of_le this.1 h3.nm, (h3.keep.memo m this.1).2.trans this.2⟩
    · exact h4 k' m h

end SvelteRender.Pkg12Events04
