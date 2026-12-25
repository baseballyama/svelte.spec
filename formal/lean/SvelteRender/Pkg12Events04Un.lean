/-
  Annex D.6 (SvelteRender), work package 12-events-04: when the memo of a handler expression is evaluated
  (event.handler.memoized).

  * `Un B s`: no memo of the set `B` was evaluated or read: it has no value, and it is no recorded read.
  * `go_un`: every task that does not name a memo of `B` keeps `Un B`, unless it runs a handler function that
    owns one of them; the run of the handler function is in the log.
-/
import SvelteRender.Pkg12Events04Fresh

namespace SvelteRender.Pkg12Events04

variable {P : Pr}

/-- No memo of the set `B` has a value (or a version) or is a recorded read. -/
structure Un (B : Nat → Prop) (s : St) : Prop where
  val : ∀ m, B m → (s.ders (.memo m)).val = none
  ver : ∀ m, B m → (s.ders (.memo m)).ver = 0
  deps : ∀ k, ∀ d ∈ (s.ders k).deps, ∀ m, B m → d.sig ≠ .d (.memo m)
  acc : ∀ d ∈ s.acc, ∀ m, B m → d.sig ≠ .d (.memo m)
  eff : ∀ f, ∀ d ∈ (s.effs f).deps, ∀ m, B m → d.sig ≠ .d (.memo m)

/-- A listener whose function reads a memo of `B` is of an element and a key that `Ow` relates. -/
def LOK (B : Nat → Prop) (Ow : Nat → String → Prop) (s : St) : Prop :=
  ∀ x el, s.els x = some el → ∀ l ∈ el.lis, ∀ m e, l.h = .memo m e → B m → Ow x l.key

/-- From `s` to `s'` a handler function of a pair of `Ow` ran, or the memos of `B` are untouched. -/
def Kept (B : Nat → Prop) (Ow : Nat → String → Prop) (s s' : St) : Prop :=
  (∃ x k lg, Ow x k ∧ s'.log = s.log ++ lg ∧ Obs.run x k ∈ lg) ∨ Un B s'

variable {B : Nat → Prop} {Ow : Nat → String → Prop}

theorem Kept.trans {a b c : St} (h1 : Kept B Ow a b) (c1 : Core P a b) (c2 : Core P b c)
    (h2 : Un B b → Kept B Ow b c) : Kept B Ow a c := by
  obtain ⟨l1, e1, _⟩ := c1.log
  obtain ⟨l2, e2, _⟩ := c2.log
  rcases h1 with ⟨x, k, lg, h, e, hm⟩ | h1
  · exact .inl ⟨x, k, lg ++ l2, h, by rw [e2, e, List.append_assoc], List.mem_append_left _ hm⟩
  · rcases h2 h1 with ⟨x, k, lg, h, e, hm⟩ | h2
    · exact .inl ⟨x, k, l1 ++ lg, h, by rw [e, e1, List.append_assoc], List.mem_append_right _ hm⟩
    · exact .inr h2

theorem Un.congr {s s' : St} (h : Un B s) (h1 : s'.ders = s.ders) (h2 : s'.effs = s.effs)
    (h3 : s'.acc = s.acc) : Un B s' :=
  ⟨fun m hm => by rw [h1]; exact h.val m hm, fun m hm => by rw [h1]; exact h.ver m hm, fun k d hd => h.deps k d (h1 ▸ hd), fun d hd => h.acc d (h3 ▸ hd),
    fun f d hd => h.eff f d (h2 ▸ hd)⟩

theorem Un.ctx {s s' : St} (h : Un B s) (h1 : s'.ders = s.ders) (h2 : s'.effs = s.effs)
    (h3 : ∀ d ∈ s'.acc, ∀ m, B m → d.sig ≠ .d (.memo m)) : Un B s' :=
  ⟨fun m hm => by rw [h1]; exact h.val m hm, fun m hm => by rw [h1]; exact h.ver m hm, fun k d hd => h.deps k d (h1 ▸ hd), h3,
    fun f d hd => h.eff f d (h2 ▸ hd)⟩

theorem Un.record {s : St} (h : Un B s) (d : Dep) (hd : ∀ m, B m → d.sig ≠ .d (.memo m)) :
    Un B (record s d) := by
  obtain ⟨_, _, _, h4, h5, _, _⟩ := record_parts s d
  refine h.ctx h4 h5 fun x hx => ?_
  rcases acc_record s d hx with hx | rfl
  · exact h.acc x hx
  · exact hd

theorem Un.commit {s : St} (h : Un B s) {k : DId} (hk : ∀ m, B m → k ≠ .memo m) (v : Except Val Val)
    (ds : List Dep) (hd : ∀ d ∈ ds, ∀ m, B m → d.sig ≠ .d (.memo m)) : Un B (commitD s k v ds) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun j d hj => ?_, fun d hj => ?_, fun f d hj => ?_⟩
  · rw [commitD_other _ _ _ _ (hk m hm).symm]; exact h.val m hm
  · rw [commitD_other _ _ _ _ (hk m hm).symm]; exact h.ver m hm
  · by_cases e : j = k
    · subst e; rw [(commitD_self s j v ds).2] at hj; exact hd d hj
    · rw [commitD_other _ _ _ _ e] at hj; exact h.deps j d hj
  · have e : (commitD s k v ds).acc = s.acc := by unfold St.acc; rw [(commitD_ctx s k v ds).1]
    exact h.acc d (e ▸ hj)
  · rw [(commitD_parts s k v ds).2.2.1] at hj; exact h.eff f d hj

/-- A task does not name a memo of `B`, except a handler function of a pair of `Ow`. -/
def Avoid (B : Nat → Prop) (Ow : Nat → String → Prop) : Task → Prop
  | .get g => ∀ m, B m → g ≠ .d (.memo m)
  | .upd k | .exec k => ∀ m, B m → k ≠ .memo m
  | .chk ds => ∀ d ∈ ds, ∀ m, B m → d.sig ≠ .d (.memo m)
  | .hnd x l => ∀ m e, l.h = .memo m e → B m → Ow x l.key
  | .disp hs => ∀ p ∈ hs, ∀ m e, p.2.h = .memo m e → B m → Ow p.1 p.2.key
  | _ => True

theorem mem_handlersAt {s : St} {x : Nat} {t : String} {p : Nat × Lis} (h : p ∈ handlersAt s x t) :
    ∃ el, s.els p.1 = some el ∧ p.2 ∈ el.lis := by
  have key : ∀ (q : Lis → Bool) (ys : List Nat), p ∈ ys.flatMap (lisAt s q) →
      ∃ el, s.els p.1 = some el ∧ p.2 ∈ el.lis := by
    intro q ys hm
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hm
    unfold lisAt at hy
    cases he : s.els y with
    | none => simp [he] at hy
    | some el =>
      simp only [he] at hy
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
      exact ⟨el, he, (List.mem_filter.mp hl).1⟩
  unfold handlersAt at h
  rcases List.mem_append.mp h with h | h
  · exact key _ _ h
  · rcases List.mem_append.mp h with h | h <;> exact key _ _ h

theorem avoid_handlersAt {s : St} (h : LOK B Ow s) (x : Nat) (t : String) :
    Avoid B Ow (.disp (handlersAt s x t)) := by
  intro p hp m e he hb
  obtain ⟨el, h1, h2⟩ := mem_handlersAt hp
  exact h _ _ h1 _ h2 m e he hb

theorem LOK.core {s s' : St} (h : LOK B Ow s) (c : Core P s s') : LOK B Ow s' := by
  intro x el he; exact h x el (c.els ▸ he)

theorem kept_andThen {s : St} {r : R} {f : St → Val → R} (l1 : Le P s r.1) (l2 : ∀ s v, Le P s (f s v).1)
    (h1 : Kept B Ow s r.1) (h2 : ∀ v, Un B r.1 → Kept B Ow r.1 (f r.1 v).1) :
    Kept B Ow s (r.andThen f).1 := by
  unfold R.andThen
  split
  · exact h1.trans l1.toCore (l2 _ _).toCore (h2 _)
  · exact h1

/-- **When a memo is evaluated**: a task keeps the memos of `B` untouched, unless it runs a handler function
    that owns one of them. -/
theorem go_un : ∀ (n : Nat) (t : Task) (s : St), LOK B Ow s → Avoid B Ow t → Un B s →
    Kept B Ow s (go P n t s).1
  | 0, t, s, _, _, h => .inr (by rw [go]; exact h.congr rfl rfl rfl)
  | n + 1, .ex t e, s, hl, _, h => by
    have le := go_le (P := P) n
    have ih : ∀ t s, LOK B Ow s → Avoid B Ow t → Un B s → Kept B Ow s (go P n t s).1 := go_un n
    have ihe : ∀ t e s, LOK B Ow s → Un B s → Kept B Ow s (go P n (.ex t e) s).1 :=
      fun t e s hl h => ih (.ex t e) s hl trivial h
    have hw : ∀ s i v w, Un B s → Un B (writeS s i v w).1 := fun s i v w h => by
      unfold writeS; split
      · exact h
      · split
        · exact h
        · exact h.congr rfl rfl rfl
    have ha : ∀ v s, LOK B Ow s → Un B s → Kept B Ow s (applyV (go P n) v s).1 := fun v s hl h => by
      unfold applyV; split
      · exact ih _ _ hl trivial h
      · exact .inr h
    cases e with
    | func a b => exact .inr (h.congr rfl rfl rfl)
    | sv i => exact ih _ _ hl (fun m _ h => by cases h) h
    | dv j => exact ih _ _ hl (fun m _ h => by cases h) h
    | mkEffect => simp only [go]; split <;> exact .inr h
    | out l a => exact kept_andThen (le _ _) (fun s v => le_obs s _ (by simp)) (ihe _ _ _ hl h) fun v h => .inr (h.congr rfl rfl rfl)
    | fail a => exact kept_andThen (le _ _) (fun s v => Le.refl s) (ihe _ _ _ hl h) fun v h => .inr h
    | call f =>
      exact kept_andThen (le _ _) (fun s v => le_applyV le v s) (ihe _ _ _ hl h) fun v h =>
        ha v _ (hl.core (le _ _).toCore) h
    | tagged f =>
      exact kept_andThen (le _ _) (fun s v => le_applyV le v s) (ihe _ _ _ hl h) fun v h =>
        ha v _ (hl.core (le _ _).toCore) h
    | pick a => exact ihe _ _ _ hl h
    | setS i a =>
      exact kept_andThen (le _ _) (fun s v => le_writeS s i v v) (ihe _ _ _ hl h) fun v h => .inr (hw _ _ _ _ h)
    | setC i a =>
      exact kept_andThen (P := P) (le _ _) (fun s v => ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _,
        rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩,
        ActLe.refl _, rfl, rfl⟩) (ihe _ _ _ hl h) fun v h => .inr (h.congr rfl rfl rfl)
    | incr i =>
      exact kept_andThen (le _ _) (fun s v => le_writeS s i v.succ v)
        (ih (.get (.src i)) s hl (fun m _ h => by cases h) h) fun v h => .inr (hw _ _ _ _ h)
    | seq a b =>
      exact kept_andThen (le _ _) (fun s v => le (.ex t b) s) (ihe _ _ _ hl h) fun v h =>
        ihe _ _ _ (hl.core (le _ _).toCore) h
    | cond c a b =>
      exact kept_andThen (le _ _) (fun s v => le (.ex t (if v.truthy then a else b)) s) (ihe _ _ _ hl h)
        fun v h => ihe _ _ _ (hl.core (le _ _).toCore) h
    | fire x ty => exact ih (.disp (handlersAt s x ty)) s hl (avoid_handlersAt hl x ty) h
    | _ => exact .inr h
  | n + 1, .call c t, s, hl, _, h => by
    refine Kept.trans (b := s.obs [.enter c (if (s.clos c).arrow then (s.clos c).lex else t)]) (P := P)
      (.inr (h.congr rfl rfl rfl)) (core_obs s _ (by simp)) (go_le n _ _).toCore fun h => ?_
    exact go_un n (.ex _ _) _ hl trivial h
  | n + 1, .get (.src i), s, _, _, h => .inr (h.record _ fun m _ e => by cases e)
  | n + 1, .get (.d k), s, hl, ha, h => by
    rw [go_get_d]
    split
    · exact .inr ((h.record ⟨.d k, (s.ders k).ver, none⟩ ha).congr rfl rfl rfl)
    refine kept_andThen (go_le n _ _) (fun s _ => le_record s _)
      (go_un n (.upd k) s hl (fun m hm e => ha m hm (by rw [e])) h) fun v h => .inr (h.record _ ha)
  | n + 1, .upd k, s, hl, ha, h => by
    have le := go_le (P := P) n
    rw [go_upd]
    split
    · exact .inr h
    · split
      · exact go_un n (.exec k) s hl ha h
      · have hc : Kept B Ow s (checkIn (go P n) k s).1 := by
          have h1 := go_un n (.chk (s.ders k).deps) { s with busy := k :: s.busy } hl (h.deps k)
            (h.congr rfl rfl rfl)
          rcases h1 with ⟨x, i, lg, a, b, c⟩ | h1
          · exact .inl ⟨x, i, lg, a, b, c⟩
          · exact .inr (Un.congr h1 rfl rfl rfl)
        split
        · exact hc
        · exact hc.trans (le_checkIn le k s).toCore (le _ _).toCore fun h =>
            go_un n (.exec k) _ (hl.core (le_checkIn le k s).toCore) ha h
  | n + 1, .chk [], s, _, _, h => .inr h
  | n + 1, .chk (⟨.src i, ver, v⟩ :: ds), s, hl, ha, h => by
    rw [go_chk_src]
    split
    · exact go_un n (.chk ds) s hl (fun d hd => ha d (List.mem_cons_of_mem _ hd)) h
    · exact .inr h
  | n + 1, .chk (⟨.d k, ver, v⟩ :: ds), s, hl, ha, h => by
    have le := go_le (P := P) n
    have h1 := go_un n (.upd k) s hl (fun m hm e => ha _ (List.mem_cons_self ..) m hm (by rw [e])) h
    rw [go_chk_d]
    split
    · exact .inr h
    · split
      · exact h1.trans (le _ _).toCore (le _ _).toCore fun h =>
          go_un n (.chk ds) _ (hl.core (le _ _).toCore) (fun d hd => ha d (List.mem_cons_of_mem _ hd)) h
      · exact h1
  | n + 1, .exec k, s, hl, ha, h => by
    have h1 := go_un n (.ex .undef (s.ders k).e) (s.enterD k) hl trivial
      (h.ctx rfl rfl (by simp [St.acc, St.enterD]))
    have e : (go P (n + 1) (.exec k) s).1 = leaveD s k (go P n (.ex .undef (s.ders k).e) (s.enterD k)) := rfl
    rw [e]
    generalize go P n (.ex .undef (s.ders k).e) (s.enterD k) = r at h1
    obtain ⟨lg2, e2, _⟩ := (core_commitD (P := P) { r.1 with act := s.act, aeff := s.aeff, busy := s.busy } k r.2 r.1.acc).log
    rcases h1 with ⟨x, i, lg, a, b, c⟩ | h1
    · refine .inl ⟨x, i, lg ++ lg2, a, ?_, List.mem_append_left _ c⟩
      rw [← List.append_assoc]
      have b' : r.1.log = s.log ++ lg := b
      rw [← b']; exact e2
    · exact .inr (Un.commit (Un.ctx (s' := { r.1 with act := s.act, aeff := s.aeff, busy := s.busy }) h1 rfl rfl h.acc)
        ha _ _ h1.acc)
  | n + 1, .hnd x l, s, hl, ha, h => by
    have le := go_le (P := P) n
    have hr := le_runH le x l (curOf s x l) (s.quiet.obs [.run x l.key])
    obtain ⟨lg, e, _⟩ := hr.log
    have hq : Un B (s.quiet.obs [.run x l.key]) := h.ctx rfl rfl (by simp [St.acc, St.quiet, St.obs])
    have hlq : LOK B Ow (s.quiet.obs [.run x l.key]) := hl
    by_cases hm : ∃ m e, l.h = .memo m e ∧ B m
    · obtain ⟨m, e', h1, h2⟩ := hm
      exact .inl ⟨x, l.key, [.run x l.key] ++ lg, ha m e' h1 h2, by
        rw [← List.append_assoc]; exact e, by simp⟩
    · have hcv : ∀ v s, LOK B Ow s → Un B s → Kept B Ow s (callVal (go P n) x v s).1 := fun v s hl h => by
        unfold callVal; split
        · exact go_un n (.call _ _) _ hl trivial h
        · exact .inr (h.congr rfl rfl rfl)
        · exact .inr h
      have hfin : ∀ e r, LOK B Ow r.1 → Un B r.1 → Kept B Ow r.1 (finishH P (go P n) x l.key e r).1 :=
        fun e r hl h => by
          have h1 : Un B (if warns P e r.2 then r.1.obs [.warn x l.key] else r.1) := by
            split
            · exact h.congr rfl rfl rfl
            · exact h
          have l1 : Le P r.1 (if warns P e r.2 then r.1.obs [.warn x l.key] else r.1) := by
            split
            · rename_i hw; exact le_obs _ _ (fun hd => by simp [warns, hd] at hw)
            · exact Le.refl _
          unfold finishH
          dsimp only
          split
          · exact .inr h1
          · split
            · exact .inr h1
            · exact Kept.trans (P := P) (.inr h1) l1.toCore (le_callVal le x _ _).toCore fun h =>
                hcv _ _ (hl.core l1.toCore) h
      have h1 : Kept B Ow (s.quiet.obs [.run x l.key])
          (runH P (go P n) x l (curOf s x l) (s.quiet.obs [.run x l.key])).1 := by
        unfold runH
        split
        · exact hcv _ _ hl hq
        · exact hcv _ _ hl hq
        · rename_i e _
          exact (go_un n (.ex .undef e) _ hlq trivial hq).trans (le _ _).toCore (le_finishH le x _ _ _).toCore
            fun h => hfin e _ (hlq.core (le _ _).toCore) h
        · rename_i m e he
          have h0 := go_un n (.get (.d (.memo m))) (s.quiet.obs [.run x l.key]) hlq
            (fun m' hb e' => hm ⟨m, e, he, by cases e'; exact hb⟩) hq
          exact h0.trans (le _ _).toCore (le_finishH le x _ _ _).toCore
            fun h => hfin e _ (hlq.core (le _ _).toCore) h
        · exact .inr (hq.congr rfl rfl rfl)
      rcases h1 with ⟨y, k, lg, a, b, c⟩ | h1
      · exact .inl ⟨y, k, [.run x l.key] ++ lg, a, by rw [← List.append_assoc]; exact b,
          List.mem_append_right _ c⟩
      · exact .inr (Un.ctx h1 rfl rfl h.acc)
  | n + 1, .disp [], s, _, _, h => .inr h
  | n + 1, .disp ((x, l) :: hs), s, hl, ha, h => by
    have h1 := go_un n (.hnd x l) s hl (ha (x, l) (List.mem_cons_self ..)) h
    have h2 : Kept B Ow s (report (go P n (.hnd x l) s)) := by
      unfold report
      split
      · exact h1
      · rcases h1 with h1 | h1
        · exact .inl h1
        · exact .inr (h1.congr rfl rfl rfl)
    have l2 := le_report s _ (go_le (P := P) n (.hnd x l) s)
    exact h2.trans l2.toCore (go_le n _ _).toCore fun h =>
      go_un n (.disp hs) _ (hl.core l2.toCore) (fun p hp => ha p (List.mem_cons_of_mem _ hp)) h

end SvelteRender.Pkg12Events04
