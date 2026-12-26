/-
  Annex D.6 (SvelteRender), package 15-components-07: lifecycle functions called during an initialization,
  and `mount` called at any place, as statements about every later state.

  * lifecycle.during-init: `during_init`, `during_init_anywhere`, `hook_in_reaction`, `hook_runs`,
    `teardown_registered`, `destroyed_with`, `tears_run`.
  * context.in-reaction: `effect_context`, `derived_context`, `reaction_reads`.
  * component.mount.context-parent: `mount_root`, `mount_inherits`, `chain_child`, `chain_later`,
    `mount_context_parent`.
-/
import SvelteRender.Pkg15Components07Reqs

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-! ## Lifecycle functions during an initialization -/

/-- The end of the initialization of the instance `c` is on the control stack. -/
def Open (s : St) (c : Nat) : Prop := ∃ p q, .endInit c p q ∈ s.code

/-- The function `f` of an effect of the kind `kd` waits for the end of the initialization of the instance `c`:
    in [[DeferredEffects]], or, for `onMount` and `onDestroy`, in the `onMount` list of a legacy component. -/
def Waits (s : St) (c : Nat) (kd : Kind) (f : Clo) : Prop :=
  (∃ d ∈ s.deferred, d.ctx = c ∧ d.kind = kd ∧ f ∈ d.fn) ∨ (kd = .hook ∧ (c, .mount, f) ∈ s.legacy)

/-- An effect of the kind `kd` (`hook`: of `onMount`, sec-onmount step 4) that calls `f` belongs to the instance
    `c`: its [[Context]] is `c`; its parent is the effect `p`. -/
def Mounted (s : St) (c : Nat) (p : Option Nat) (kd : Kind) (f : Clo) : Prop :=
  ∃ (r : Nat) (R : Reac), s.rs[r]? = some R ∧ R.kind = kd ∧ R.ctx = some c ∧ R.parent = p ∧ f ∈ R.fn

theorem mounted_grow {s t : St} (h : Grow s t) {c : Nat} {p : Option Nat} {kd : Kind} {f : Clo}
    (hm : Mounted s c p kd f) : Mounted t c p kd f := by
  obtain ⟨r, R, h1, h2, h3, h4, h5⟩ := hm
  obtain ⟨R', h6, h7⟩ := h.rs r R h1
  simp only [Reac.fixed, Prod.mk.injEq] at h7
  exact ⟨r, R', h6, h7.1.trans h2, h7.2.1.trans h3, h7.2.2.2.1.trans h4, by rw [h7.2.2.1]; exact h5⟩

theorem mem_inits {code : List Instr} {c : Nat} {p q : Option Nat} (h : .endInit c p q ∈ code) : c ∈ inits code := by
  induction code with
  | nil => cases h
  | cons i t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [inits]
    · have := ih h
      cases i <;> simp [inits, this]

/-- An instance whose initialization is on the control stack is not initialized. -/
theorem open_false {s : St} (h : Inv s) {c : Nat} (ho : Open s c) : s.inited[c]? = some false := by
  obtain ⟨p, q, hm⟩ := ho
  exact inits_lt h.code.frames c (mem_inits hm)

theorem frames_home {rs : List Reac} {ini : List Bool} {home : List (Option Nat)} {t : List Instr} {i : Nat}
    {p r c q f : Option Nat} (h : Frames rs ini home (.endInit i p r :: t) c q f) : c = some i ∧ home[i]? = some f :=
  ⟨h.1.1, h.1.2.2.2⟩

/-- The rest of the control stack stays below what a step puts on it. -/
theorem mem_step (cfg : Cfg) {s : St} {i : Instr} {t : List Instr} (hs : s.code = i :: t) :
    ∀ j ∈ t, j ∈ (step cfg s).code := by
  intro j hj
  cases i with
  | stmt a e =>
    simp only [step, hs]
    cases a <;> simp only [exec] <;> (repeat' split) <;> simp [hj]
  | script as e c => simp only [step, hs]; (repeat' split) <;> simp [hj]
  | legacyInit c => simp only [step, hs, legacyInit]; (repeat' split) <;> simp [hj]
  | _ => simp only [step, hs]; (repeat' split) <;> simp [hj]

theorem userEffect_waits (s : St) (k : Kind) (fn : List Clo) (tr : Bool) {c : Nat} {kd : Kind} {f : Clo} (h : Waits s c kd f) :
    Waits (userEffect s k fn tr) c kd f := by
  unfold userEffect
  split
  · exact h
  · split
    · exact h
    · rcases h with ⟨d, hd, h⟩ | h
      · exact .inl ⟨d, List.mem_append_left _ hd, h⟩
      · exact .inr h
  · exact h

theorem lifecycle_waits (cfg : Cfg) (s : St) (k : Hook) (fn : Clo) {c : Nat} {kd : Kind} {f : Clo}
    (h : Waits s c kd f) : Waits (lifecycle cfg s k fn).1 c kd f := by
  unfold lifecycle
  split
  · exact h
  · split
    · exact h
    · split
      · split
        · exact h
        · exact userEffect_waits s _ _ _ h
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨h.1, List.mem_append_left _ h.2⟩

theorem addDep_waits (s : St) (d : Dep) {c : Nat} {kd : Kind} {f : Clo} (h : Waits s c kd f) :
    Waits (addDep s d) c kd f := by
  rw [addDep_rs]; exact h

theorem waits_exec (cfg : Cfg) (s : St) (a : Stmt) (e : Env) (t : List Instr) {c : Nat} {kd : Kind}
    {f : Clo} (h : Waits s c kd f) : Waits (exec cfg s e t a) c kd f := by
  cases a with
  | hook l k fn => exact lifecycle_waits cfg s k ⟨fn, e⟩ h
  | state i => exact addDep_waits s _ h
  | effect k fn =>
    simp only [exec]
    split
    · exact h
    · split
      · exact userEffect_waits s (.eff k) [⟨fn, e⟩] true h
      · split <;> exact h
  | guard i odd body =>
    simp only [exec]
    split
    · exact h
    · split
      · exact h
      · rw [addDep_rs]; split <;> exact h
  | use | teardown | render | mount => simp only [exec]; split <;> exact h
  | read | set | say | inc | derived | call | handler | await | comp => exact h

theorem mem_callbacks {s : St} {c : Nat} {k : LKind} {f : Clo} : f ∈ callbacks s c k ↔ (c, k, f) ∈ s.legacy := by
  simp only [callbacks, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, g⟩, h1, h2⟩
    split at h2
    · next h3 => cases h2; obtain ⟨rfl, rfl⟩ := h3; exact h1
    · cases h2
  · intro h; exact ⟨_, h, by simp⟩

/-- What a step does to a function that waits: it waits until the end of the initialization of the instance,
    where the effect is created (sec-instantiatecomponent step 4.c). -/
theorem waits_step (cfg : Cfg) {s : St} (h : Inv s) {c : Nat} {p : Option Nat} (hp : s.home[c]? = some p)
    {kd : Kind} {f : Clo} (ho : Open s c) (hw : Waits s c kd f) :
    (Open (step cfg s) c ∧ Waits (step cfg s) c kd f) ∨ Mounted (step cfg s) c p kd f := by
  obtain ⟨p', q', hm⟩ := ho
  cases hs : s.code with
  | nil => rw [hs] at hm; cases hm
  | cons i t =>
    rw [hs] at hm
    by_cases hi : i = .endInit c p' q'
    · -- the initialization ends: the effect is created
      subst hi
      right
      obtain ⟨hc, hh⟩ := frames_home (hs ▸ h.code).frames
      rw [hh] at hp
      have heff : s.eff = p := Option.some.inj hp
      have hd : ∃ d ∈ due s c, d.kind = kd ∧ f ∈ d.fn := by
        rcases hw with ⟨d, h1, h2, h3, h4⟩ | ⟨rfl, hw⟩
        · exact ⟨d, List.mem_append_left _ (List.mem_filter.mpr ⟨h1, by simp [h2]⟩), h3, h4⟩
        · exact ⟨⟨c, .hook, [f], false⟩, List.mem_append_right _ (List.mem_map.mpr ⟨f, mem_callbacks.mpr hw, rfl⟩),
            rfl, by simp⟩
      obtain ⟨d, h1, h2, h3⟩ := hd
      have hr : { kind := d.kind, ctx := s.x.cur, fn := d.fn, parent := s.eff, track := d.track } ∈
          (step cfg s).rs := by
        simp only [step, hs]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨d, h1, rfl⟩)
      obtain ⟨r, hr⟩ := List.getElem?_of_mem hr
      exact ⟨r, _, hr, h2, hc, heff, h3⟩
    · have hmt : .endInit c p' q' ∈ t := (List.mem_cons.mp hm).resolve_left fun e => hi e.symm
      left
      refine ⟨⟨p', q', mem_step cfg hs _ hmt⟩, ?_⟩
      cases i with
      | stmt a e => simp only [step, hs]; exact waits_exec cfg s a e t hw
      | endInit j a b =>
        have hne : j ≠ c := by
          rintro rfl
          have hd := (hs ▸ h.code).desc
          have := (List.pairwise_cons.mp hd).1 j (mem_inits hmt)
          omega
        simp only [step, hs]
        rcases hw with ⟨d, h1, h2, h3⟩ | ⟨h0, hw⟩
        · exact .inl ⟨d, List.mem_filter.mpr ⟨h1, by simp [h2, hne.symm]⟩, h2, h3⟩
        · exact .inr ⟨h0, List.mem_filter.mpr ⟨hw, by simp [hne.symm]⟩⟩
      | legacyInit j =>
        simp only [step, hs, legacyInit]
        have key : ∀ (rs : List Reac) (code : List Instr), Waits { s with
            rs := rs, legacy := s.legacy.filter (·.1 ≠ j)
            deferred := s.deferred ++ (if (callbacks s j .mount).isEmpty then [] else
              [⟨j, .hook, callbacks s j .mount, false⟩]) ++ (if (callbacks s j .after).isEmpty then [] else
              [⟨j, .eff .user, callbacks s j .after, true⟩]), code := code } c kd f := by
          intro rs code
          rcases hw with ⟨d, h1, h2⟩ | ⟨h0, hw⟩
          · exact .inl ⟨d, List.mem_append_left _ (List.mem_append_left _ h1), h2⟩
          · by_cases e : c = j
            · subst e
              have hf := mem_callbacks.mpr hw
              refine .inl ⟨⟨c, .hook, callbacks s c .mount, false⟩, ?_, rfl, h0.symm, hf⟩
              refine List.mem_append_left _ (List.mem_append_right _ ?_)
              cases hl : callbacks s c .mount with
              | nil => rw [hl] at hf; cases hf
              | cons a as => simp
            · exact .inr ⟨h0, List.mem_filter.mpr ⟨hw, by simp [e]⟩⟩
        split
        · exact key _ _
        · exact key _ _
      | dep r => simp only [step, hs]; exact addDep_waits s _ hw
      | _ => simp only [step, hs]; (repeat' split) <;> exact hw

/-- The instance `c` is being initialized: the end of its initialization is on the control stack. -/
theorem act_open {code : List Instr} {c : Nat} (h : act code = some (.init c)) : ∃ p q, .endInit c p q ∈ code := by
  induction code with
  | nil => simp [act] at h
  | cons i t ih =>
    cases i with
    | endInit j p q => simp only [act, Option.some.injEq, Act.init.injEq] at h; subst h; exact ⟨p, q, by simp⟩
    | endMount | endRun | endResume => simp [act] at h
    | _ =>
      obtain ⟨p, q, hm⟩ := ih h
      exact ⟨p, q, List.mem_cons_of_mem _ hm⟩

theorem open_step (cfg : Cfg) {s : St} {i : Instr} {k : List Instr} (hk : s.code = i :: k) {c : Nat} (ho : Open s c)
    (hi : ∀ p q, i ≠ .endInit c p q) : Open (step cfg s) c := by
  obtain ⟨p, q, hm⟩ := ho
  rw [hk] at hm
  exact ⟨p, q, mem_step cfg hk _ ((List.mem_cons.mp hm).resolve_left fun e => hi p q e.symm)⟩

/-- A function that waits, waits until the initialization of its instance ends, and from then on there is an
    effect that calls it (sec-instantiatecomponent step 4.c). -/
theorem waits_later {cfg : Cfg} {s : St} (hs : Reach cfg s) {c : Nat} {p : Option Nat} (hp : s.home[c]? = some p)
    {kd : Kind} {f : Clo} (ho : Open s c) (hw : Waits s c kd f) {t : St} (ht : Later cfg s t)
    (hdone : t.inited[c]? = some true) : Mounted t c p kd f := by
  have key : (Open t c ∧ Waits t c kd f) ∨ Mounted t c p kd f := by
    clear hdone
    induction ht with
    | refl => exact .inl ⟨ho, hw⟩
    | step ht' ih =>
      have hti := inv_reach (ht'.reach hs)
      rcases ih with ⟨h1, h2⟩ | h1
      · exact waits_step cfg hti ((grow_later hs ht').home c _ hp) h1 h2
      · exact .inr (mounted_grow (made_step cfg hti).grow h1)
    | event ev _ hcode ih =>
      rcases ih with ⟨⟨p, q, hm⟩, _⟩ | h1
      · rw [hcode] at hm; cases hm
      · exact .inr (mounted_grow (grow_event _ ev) h1)
  rcases key with ⟨h1, _⟩ | h1
  · have := open_false (inv_reach (ht.reach hs)) h1
    rw [hdone] at this; cases this
  · exact h1

/-- What a call of `onMount` or `onDestroy` does during the initialization of `c`: outside of a reaction or in a
    legacy component the function waits for the end of the initialization; in a reaction the effect is created
    at once, as a child of the active effect (sec-createusereffect). -/
theorem hook_waits {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {l : Nat} {h : Hook}
    (hh : h.update = false) {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k)
    {c : Nat} (ho : Open s c) (hc : s.x.cur = some c) :
    (s.run = none ∨ s.runes[c]? = some false → Waits (step cfg s) c .hook ⟨h.fn fn, e⟩) ∧
      (s.run ≠ none → s.runes[c]? = some true → (step cfg s).rs[s.rs.length]? =
        some { kind := .hook, ctx := some c, fn := [⟨h.fn fn, e⟩], parent := s.eff, track := false }) := by
  have hini := open_false (inv_reach hs) ho
  have hl : h.list = .mount := by cases h <;> simp [Hook.update] at hh <;> rfl
  have hlen : c < s.runes.length := by
    rw [(inv_reach hs).core.lenR]; exact (inv_reach hs).lt c hc
  have hg : s.runes.getD c true = s.runes[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
  constructor
  · intro hw
    simp only [step, hk, exec, lifecycle, hcl, hc, hh, hg]
    cases hr : s.runes[c] with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact .inr ⟨rfl, by simp [hl]⟩
    | true =>
      have hrun : s.run = none := hw.resolve_right fun q => by
        rw [List.getElem?_eq_getElem hlen, hr] at q; cases q
      simp only [ite_true, Bool.false_eq_true, ite_false, userEffect, hrun, hc, isInit_eq hini]
      exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl, by simp⟩
  · intro hrun hr
    have hr : s.runes[c] = true := by
      rw [List.getElem?_eq_getElem hlen] at hr; exact Option.some.inj hr
    cases hq : s.run with
    | none => exact absurd hq hrun
    | some r => simp [step, hk, exec, lifecycle, hcl, hc, hh, List.getElem?_eq_getElem hlen, hr, userEffect, hq, create]

/-- **`onMount` and `onDestroy` apply to the instance that is being initialized** (lifecycle.during-init): at
    any point of the script of the instance `c`, called directly or through functions of other modules at any
    depth (`call_act`), in runes mode and in legacy mode, the call does not throw; and as soon as `c` is
    initialized, and from then on, there is an effect that calls the registered function, whose component
    context is that of `c` and whose parent is the effect in which `c` was created, so that it is destroyed
    with `c` (`destroyed_with`). The function is `fn` for `onMount(fn)` and a function that returns `fn` for
    `onDestroy(fn)` (sec-ondestroy). For the calls that a derived or the template makes, see
    `during_init_anywhere`. -/
theorem during_init {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {l : Nat} {h : Hook}
    (hh : h.update = false) {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k)
    {c : Nat} (ha : act s.code = some (.init c)) :
    (step cfg s).log = s.log ++ [(l, .val .undef)] ∧
    ∃ p, s.home[c]? = some p ∧
      ∀ {t : St}, Later cfg (step cfg s) t → t.inited[c]? = some true → Mounted t c p .hook ⟨h.fn fn, e⟩ := by
  have hi := inv_reach hs
  have hc : s.x.cur = some c := by rw [current hs, ha]; rfl
  have hrun := running hs (by rw [ha]; simp)
  refine ⟨lifecycle_inside hh hk hc, ?_⟩
  have hlen : c < s.home.length := by rw [hi.core.lenH]; exact hi.lt c hc
  have hp := List.getElem?_eq_getElem hlen
  have ho : Open s c := act_open ha
  exact ⟨s.home[c], hp, fun ht hdone => waits_later (.step hs) ((made_step cfg hi).grow.home c _ hp)
    (open_step cfg hk ho fun _ _ q => by cases q) ((hook_waits hcl hs hh hk ho hc).1 (.inl hrun)) ht hdone⟩

/-- **The same at every point of the initialization** (lifecycle.during-init), also when a derived that is
    evaluated, or an expression or a block of the template, makes the call: `c` is the current component
    context, and the end of its initialization is still on the control stack. The call does not throw, and
    from the end of the initialization on there is an effect with the registered function whose component
    context is that of `c`. -/
theorem during_init_anywhere {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {l : Nat} {h : Hook}
    (hh : h.update = false) {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k)
    {c : Nat} (ho : Open s c) (hc : s.x.cur = some c) :
    (step cfg s).log = s.log ++ [(l, .val .undef)] ∧
      ∀ {t : St}, Later cfg (step cfg s) t → t.inited[c]? = some true → ∃ p, Mounted t c p .hook ⟨h.fn fn, e⟩ := by
  have hi := inv_reach hs
  refine ⟨lifecycle_inside hh hk hc, fun ht hdone => ?_⟩
  have hlen : c < s.home.length := by rw [hi.core.lenH]; exact hi.lt c hc
  have hlenR : c < s.runes.length := by rw [hi.core.lenR]; exact hi.lt c hc
  have hw := hook_waits hcl hs hh hk ho hc
  have hwait : Waits (step cfg s) c .hook ⟨h.fn fn, e⟩ → ∃ p, Mounted _ c p .hook ⟨h.fn fn, e⟩ := fun h1 =>
    ⟨_, waits_later (.step hs) ((made_step cfg hi).grow.home c _ (List.getElem?_eq_getElem hlen))
      (open_step cfg hk ho fun _ _ q => by cases q) h1 ht hdone⟩
  by_cases hrun : s.run = none
  · exact hwait (hw.1 (.inl hrun))
  · cases hr : s.runes[c] with
    | false => exact hwait (hw.1 (.inr (by rw [List.getElem?_eq_getElem hlenR, hr])))
    | true =>
      have h1 := hw.2 hrun (by rw [List.getElem?_eq_getElem hlenR, hr])
      exact ⟨_, mounted_grow (grow_later (.step hs) ht) ⟨_, _, h1, rfl, rfl, rfl, by simp⟩⟩

/-- In a component in runes mode, a call that a derived or an effect of the instance makes during the
    initialization creates the effect at once, as a child of this effect, or of the parent of this derived
    (sec-createusereffect step 2): it is destroyed with it (`destroyed_with`). -/
theorem hook_in_reaction {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {l : Nat} {h : Hook}
    (hh : h.update = false) {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k)
    {c : Nat} (ho : Open s c) (hc : s.x.cur = some c) (hr : s.runes[c]? = some true) {r : Nat} {R : Reac}
    (hR : s.rs[r]? = some R) (ha : act s.code = some (.react r)) (hp : plain s.code = true) :
    (step cfg s).rs[s.rs.length]? = some { kind := .hook, ctx := some c, fn := [⟨h.fn fn, e⟩], track := false
                                           parent := if R.kind = .derived then R.parent else some r } := by
  have h1 := (hook_waits hcl hs hh hk ho hc).2 (by rw [running_plain hs ha hp]; simp) hr
  rw [h1, effect_active hs hR ha hp]

/-! ## The reactions that the code of a component creates -/

/-- **An effect that the code of the component `c` creates has the component context `c`** (context.in-reaction,
    sec-createusereffect, sec-createeffect): `$effect(fn)`, `$effect.pre(fn)`, an expression, a block, an
    action or an attachment, at any point at which `c` is current, during the initialization of `c` or after
    it. For an `$effect` of the script this is not the step in which the effect is created: that is at the end
    of the initialization, when the effects of other instances have been deferred as well. -/
theorem effect_context {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {ek : EKind}
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.effect ek fn) e :: k) {c : Nat}
    (hc : s.x.cur = some c) (ho : s.inited[c]? = some true ∨ Open s c) {t : St} (ht : Later cfg (step cfg s) t)
    (hdone : t.inited[c]? = some true) : ∃ p, Mounted t c p (.eff ek) ⟨fn, e⟩ := by
  have hi := inv_reach hs
  have now : ∀ {R : Reac}, (step cfg s).rs[s.rs.length]? = some R → R.kind = .eff ek → R.ctx = some c →
      R.fn = [⟨fn, e⟩] → ∃ p, Mounted t c p (.eff ek) ⟨fn, e⟩ := fun {R} h1 h2 h3 h4 =>
    ⟨R.parent, mounted_grow (grow_later (.step hs) ht) ⟨_, _, h1, h2, h3, rfl, by simp [h4]⟩⟩
  by_cases hu : ek = .user
  · subst hu
    cases hrun : s.run with
    | some r =>
      exact now (R := { kind := .eff .user, ctx := some c, fn := [⟨fn, e⟩], parent := s.eff, track := true })
        (by simp [step, hk, exec, hcl, userEffect, hrun, create, hc]) rfl rfl rfl
    | none =>
      rcases ho with hd | ho
      · exact now (R := { kind := .eff .user, ctx := some c, fn := [⟨fn, e⟩], parent := s.eff, track := true })
          (by simp [step, hk, exec, hcl, userEffect, hrun, create, hc, isInit_eq hd]) rfl rfl rfl
      · have hlen : c < s.home.length := by rw [hi.core.lenH]; exact hi.lt c hc
        have hw : Waits (step cfg s) c (.eff .user) ⟨fn, e⟩ := by
          simp only [step, hk, exec, hcl, Bool.false_eq_true, ite_false, ite_true, userEffect, hrun, hc,
            isInit_eq (open_false hi ho)]
          exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl, by simp⟩
        exact ⟨_, waits_later (.step hs) ((made_step cfg hi).grow.home c _ (List.getElem?_eq_getElem hlen))
          (open_step cfg hk ho fun _ _ q => by cases q) hw ht hdone⟩
  · by_cases hact : ek = .action ∨ ek = .attach
    · exact now (R := { kind := .eff ek, ctx := some c, fn := [⟨fn, e⟩], parent := s.eff, track := ek = .attach })
        (by simp [step, hk, exec, hcl, hu, hact, create, hc]) rfl rfl rfl
    · exact now (R := { kind := .eff ek, ctx := some c, fn := [⟨fn, e⟩], parent := s.eff, track := true })
        (by simp [step, hk, exec, hcl, hu, hact, create, hc]) rfl rfl rfl

/-- **A derived that the code of the component `c` creates has the component context `c`** (context.in-reaction,
    sec-createderived), on the client and during server rendering, whichever component reads it. -/
theorem derived_context {cfg : Cfg} {s t : St} (hs : Reach cfg s) {d : Nat} {fn : List Stmt} {e : Env}
    {k : List Instr} (hk : s.code = .stmt (.derived d fn) e :: k) {c : Nat} (hc : s.x.cur = some c)
    (ht : Later cfg (step cfg s) t) :
    ∃ R, t.rs[s.rs.length]? = some R ∧ R.kind = .derived ∧ R.ctx = some c ∧ R.fn = [⟨fn, e⟩] := by
  obtain ⟨R, h1, h2⟩ := (grow_later (.step hs) ht).rs s.rs.length
    { kind := .derived, ctx := some c, fn := [⟨fn, e⟩], parent := s.eff, track := true }
    (by simp [step, hk, exec, create, hc])
  simp only [Reac.fixed, Prod.mk.injEq] at h2
  exact ⟨R, h1, h2.1, h2.2.1, h2.2.2.1⟩

/-- **A call of a context function in a run of a reaction with the component context `c`** (`effect_context`,
    `derived_context`, `during_init`) logs what `c` and its ancestors have set, and no error, in the first run
    and in every later one (context.in-reaction). -/
theorem reaction_reads {cfg : Cfg} {t : St} (ht : Reach cfg t) {r c : Nat} {R : Reac} (hR : t.rs[r]? = some R)
    (hc : R.ctx = some c) (ha : act t.code = some (.react r)) {l : Nat} {q : Query} {e : Env} {k : List Instr}
    (hk : t.code = .stmt (.read l q) e :: k) (hset : Settled t.x t.born c) :
    (step cfg t).log = t.log ++ [(l, reads t.x c q)] := by
  have hcur : t.x.cur = some c := by rw [current ht, ha]; simp [ctxOf, hR, hc]
  have hi := inv_reach ht
  rw [stmt_code cfg hk]
  simp only [query_reads hi.core.maps hcur (hi.lt c hcur) hset]

/-- The registered function runs with the component context of the instance (lifecycle.during-init,
    context.in-reaction): in every run of an effect of `Mounted`, `c` is current. -/
theorem hook_runs {cfg : Cfg} {t : St} (ht : Reach cfg t) {r c : Nat} {R : Reac} (hR : t.rs[r]? = some R)
    (hc : R.ctx = some c) (ha : act t.code = some (.react r)) : t.x.cur = some c := by
  rw [current ht, ha]; simp [ctxOf, hR, hc]

/-- A function that the callback of an effect returns is stored as the teardown of this effect
    (sec-onmount step 4.b); for `onDestroy(fn)` it is `fn`. -/
theorem teardown_registered {cfg : Cfg} {t : St} (ht : Reach cfg t) {r : Nat} {R : Reac} (hR : t.rs[r]? = some R)
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : t.code = .stmt (.teardown fn) e :: k)
    (ha : act t.code = some (.react r)) (hp : plain t.code = true) :
    ∃ R', (step cfg t).rs[r]? = some R' ∧ R'.teardowns = R.teardowns ++ [⟨fn, e.free⟩] := by
  have hr := running_plain ht ha hp
  refine ⟨{ R with teardowns := R.teardowns ++ [⟨fn, e.free⟩] }, ?_, rfl⟩
  simp [step, hk, exec, hr, hR]

/-- Destroying the effect in which an instance was created destroys the effects of the instance
    (lifecycle.during-init, sec-destroyeffect): every live effect whose parent is destroyed is destroyed. -/
theorem destroyed_with {cfg : Cfg} {t : St} {b r : Nat} {B R : Reac} {k : List Instr} (hk : t.code = .kill b :: k)
    (hB : t.rs[b]? = some B) (hb : B.alive = true) (hR : t.rs[r]? = some R) (ha : R.alive = true)
    (hp : R.parent = some b) (hd : R.detached = false) (hkind : R.kind = .hook) :
    .kill r ∈ (step cfg t).code := by
  have hl : r < t.rs.length := (List.getElem?_eq_some_iff.mp hR).1
  have hq : t.rs[r] = R := by rw [List.getElem?_eq_getElem hl] at hR; exact Option.some.inj hR
  have hv : r ∈ victims t b := by
    simp [victims, children, St.kindIs, hq, ha, hp, hd, hkind, hl]
  have hc : (step cfg t).code = (victims t b).map .kill ++ .tears b :: k := by
    simp [step, hk, St.kindIs, hB, hb]
  rw [hc]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hv, rfl⟩)

/-- A destroyed effect calls its teardowns, in the order in which they were registered (sec-destroyeffect). -/
theorem tears_run {cfg : Cfg} {t : St} {r : Nat} {R : Reac} {k : List Instr} (hk : t.code = .tears r :: k)
    (hR : t.rs[r]? = some R) : (step cfg t).code = bodies R.teardowns ++ .endTears t.run :: k := by
  simp only [step, hk, hR]

/-! ## Trees mounted without the `context` option -/

/-- The chain of `c` goes through that of each of its members (sec-getcontextmap). -/
theorem chain_split {recs : List Rec} (hw : Pkg15Components06.WF recs) {a : Nat} : ∀ (n d : Nat), d ≤ n → a ∈ chain recs d →
    ∃ pre, chain recs d = pre ++ chain recs a ∧ ∀ b ∈ pre, a < b := by
  intro n
  induction n with
  | zero =>
    intro d hd ha
    have := chain_le hw d d (Nat.le_refl _) a ha
    have : a = d := by omega
    subst this; exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    intro d hd ha
    cases h : recs[d]? with
    | none => simp [chain, chainF, h] at ha
    | some r =>
      have he := chain_eq hw h
      by_cases e : a = d
      · subst e; exact ⟨[], rfl, by simp⟩
      · have had := chain_le hw d d (Nat.le_refl _) a ha
        rw [he] at ha
        cases hg : r.given <;> cases hp : r.parent <;>
          simp only [hg, hp, List.mem_cons, List.not_mem_nil, or_false] at ha he <;>
          first | exact absurd ha e | skip
        rename_i p
        have hpd := hw d r h p hp
        obtain ⟨pre, h1, h2⟩ := ih p (by omega) (ha.resolve_left e)
        refine ⟨d :: pre, by rw [he, h1]; rfl, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact h2 b hb

theorem settled_sub {x : Ctx} {born : List Nat} {i j : Nat} (h : ∀ a ∈ chain x.recs j, a ∈ chain x.recs i)
    (hs : Settled x born i) : Settled x born j := fun a ha => hs a (h a ha)

/-- The chain of a context does not change (sec-component-context-record: [[Parent]] is fixed). -/
theorem chain_later {cfg : Cfg} {s t : St} (hs : Reach cfg s) (h : Later cfg s t) {d : Nat}
    (hd : d < s.x.recs.length) : chain t.x.recs d = chain s.x.recs d := by
  refine chain_congr (inv_reach hs).core.maps.wf d fun i hi => ?_
  have hl : i < s.x.recs.length := by omega
  obtain ⟨r', h1, h2, h3⟩ := (grow_later hs h).recs i _ (List.getElem?_eq_getElem hl)
  rw [h1, List.getElem?_eq_getElem hl]
  simp [h2, h3]

/-- A component that is instantiated while `d` is current is below `d` (context.parent.render-tree): its
    chain is its own context and then the chain of `d`. -/
theorem chain_child {cfg : Cfg} {s : St} (hs : Reach cfg s) {runes : Bool} {script template children : List Stmt}
    {e : Env} {k : List Instr} (hk : s.code = .stmt (.comp runes script template children) e :: k) {d : Nat}
    (hd : s.x.cur = some d) :
    (step cfg s).x.cur = some s.x.recs.length ∧
      chain (step cfg s).x.recs s.x.recs.length = s.x.recs.length :: chain s.x.recs d := by
  have hi := inv_reach hs
  have h1 : (step cfg s).x.recs = s.x.recs ++ [⟨none, s.x.cur, none⟩] := by simp [step, hk, exec, enter]
  have hw := (inv_step cfg hi).core.maps.wf
  rw [h1] at hw ⊢
  refine ⟨by simp [step, hk, exec, enter], ?_⟩
  rw [chain_eq hw (r := ⟨none, s.x.cur, none⟩) (by simp)]
  simp only [hd]
  congr 1
  refine chain_congr hi.core.maps.wf d fun i hi' => ?_
  rw [List.getElem?_append_left (by have := hi.lt d hd; omega)]

/-- `mount` without the `context` option (sec-mount steps 2.b-2.c): the root context `n` of the tree is a new
    one whose [[Parent]] is the component context that is current at the call, and the next step begins the
    initialization of the root instance, which is below `n`. -/
theorem mount_root {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {runes : Bool}
    {script template : List Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.mount none runes script template) e :: k) :
    let n := s.x.recs.length
    let t := step cfg (step cfg s)
    (step cfg s).x.recs[n]? = some ⟨none, s.x.cur, none⟩ ∧
      act t.code = some (.init (n + 1)) ∧ t.x.cur = some (n + 1) ∧ n ∈ chain t.x.recs (n + 1) := by
  intro n t
  have h1 : (step cfg s).x.recs = s.x.recs ++ [⟨none, s.x.cur, none⟩] := by simp [step, hk, exec, enter, create, hcl]
  have h2 : (step cfg s).x.cur = some n := by simp [step, hk, exec, enter, create, hcl, n]
  have h3 : (step cfg s).code = .stmt (.comp runes script template []) .top ::
      .endMount n s.x.cur s.run s.eff :: k := by simp [step, hk, exec, enter, create, hcl, n]
  have hl : (step cfg s).x.recs.length = n + 1 := by rw [h1]; simp [n]
  have hn : (step cfg s).x.recs[n]? = some ⟨none, s.x.cur, none⟩ := by rw [h1]; simp [n]
  obtain ⟨h4, h5⟩ := chain_child (.step hs) h3 h2
  rw [hl] at h4 h5
  refine ⟨hn, ?_, h4, ?_⟩
  · have : t.code = .script script (.mk none (some ([], .top))) (n + 1) :: .legacyInit (n + 1) ::
        (stmts template (.mk none (some ([], .top))) ++ .endInit (n + 1) (step cfg s).x.cur (step cfg s).run ::
          .endMount n s.x.cur s.run s.eff :: k) := by
      show (step cfg (step cfg s)).code = _
      rw [← hl]
      generalize step cfg s = s1 at h3
      simp [step, h3, exec]
    rw [this]
    exact act_stmts _ _ _
  · rw [h5, chain_eq (inv_step cfg (inv_reach hs)).core.maps.wf hn]
    simp

/-- **What a tree inherits that is mounted without the `context` option** (component.mount.context-parent): `n`
    is the root context of the tree, and `d` any context below it at any later time. For a key that no
    context of the tree on the way to `d` has set, `d` sees what the component context that was current at
    the `mount` call sees, and nothing when there was none. -/
theorem mount_inherits {cfg : Cfg} (hcl : cfg.server = false) {s t : St} (hs : Reach cfg s) {runes : Bool}
    {script template : List Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.mount none runes script template) e :: k) (ht : Later cfg (step cfg s) t) {d : Nat}
    (hd : s.x.recs.length ∈ chain t.x.recs d) :
    (∀ key : Val, (∀ a ∈ chain t.x.recs d, s.x.recs.length ≤ a → lastSet key (t.x.setsOf a) = none) →
      t.x.nearest d key = match s.x.cur with | some p => t.x.nearest p key | none => none) ∧
    (s.x.cur = none → ∀ a ∈ chain t.x.recs d, s.x.recs.length ≤ a) := by
  have hi := inv_reach (ht.reach (.step hs))
  obtain ⟨r', h1, h2, h3⟩ := (grow_later (.step hs) ht).recs _ _ (mount_root hcl hs hk).1
  obtain ⟨pre, h4, h5⟩ := chain_split hi.core.maps.wf d d (Nat.le_refl _) hd
  have h6 := chain_eq hi.core.maps.wf h1
  simp only [h2, h3] at h6
  have hge : ∀ a ∈ pre ++ [s.x.recs.length], s.x.recs.length ≤ a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.le_of_lt (h5 a ha)
    · rw [List.mem_singleton.mp ha]; exact Nat.le_refl _
  constructor
  · intro key hno
    have hz : (pre ++ [s.x.recs.length]).findSome? (fun a => lastSet key (t.x.setsOf a)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro a ha
      refine hno a ?_ (hge a ha)
      rw [h4, h6]
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ ha
      · rw [List.mem_singleton.mp ha]; exact List.mem_append_right _ (by simp)
    simp only [Ctx.nearest]
    rw [h4, h6]
    cases hc : s.x.cur with
    | none => simpa using hz
    | some p =>
      simp only
      rw [← List.singleton_append, ← List.append_assoc, List.findSome?_append, hz]
      rfl
  · intro hc a ha
    rw [h4, h6, hc] at ha
    exact hge a ha

/-- **A tree mounted without the `context` option sees the context of the component that mounts it**
    (component.mount.context-parent). The `mount` call in `s` is made at any place, directly or through
    functions of other modules: `act s.code` says what the code is part of. In the root instance and its
    descendants (`mount_root`, `chain_child`), at any later time, a `getContext` or `hasContext` call whose key
    the tree has not set on the way gives:
    * when the call was part of the initialization of a component, or of a run of an effect, an `onMount`
      callback, an action, an attachment or any other reaction of a component (`ctxOf`), what the
      same call gives for this component;
    * when it was part of none of them (an event handler, a timer callback): undefined and false. -/
theorem mount_context_parent {cfg : Cfg} (hcl : cfg.server = false) {s t : St} (hs : Reach cfg s) {runes : Bool}
    {script template : List Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.mount none runes script template) e :: k) (ht : Later cfg (step cfg s) t) {d : Nat}
    (hd : s.x.recs.length ∈ chain t.x.recs d) (hc : t.x.cur = some d) (hset : Settled t.x t.born d) (key : Lit)
    (hno : ∀ a ∈ chain t.x.recs d, s.x.recs.length ≤ a → lastSet key.val (t.x.setsOf a) = none) :
    (∀ c, ctxOf s (act s.code) = some c →
      (query t.x (.get key)).2 = reads t.x c (.get key) ∧ (query t.x (.has key)).2 = reads t.x c (.has key)) ∧
    (act s.code = none →
      (query t.x (.get key)).2 = .val .undef ∧ (query t.x (.has key)).2 = .val (.bool false)) := by
  have hi := inv_reach (ht.reach (.step hs))
  have h1 := (mount_inherits hcl hs hk ht hd).1 key.val hno
  have hg := query_reads hi.core.maps hc (hi.lt d hc) hset (.get key)
  have hh := query_reads hi.core.maps hc (hi.lt d hc) hset (.has key)
  rw [hg, hh]
  simp only [reads, h1]
  constructor
  · intro c hp
    rw [current hs, hp]
    exact ⟨rfl, rfl⟩
  · intro ha
    rw [current hs, ha]
    exact ⟨rfl, rfl⟩

end SvelteRender.Pkg15Components07
