/-
  Annex D.1, package 05-derived-effects-04: the requirements about the creation of effects
  (sec-validateeffectcreation, sec-effect-root), about writes during an evaluation (sec-derived-unsafe-mutation) and
  about the ownership of effects by deriveds (sec-effects-in-deriveds), for the operations of `go` and for every
  history of operations.

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04History

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-- An operation is a sequence of primitive changes. -/
theorem go_ok {n : Nat} {t : Task V} {st st' : St V} {r : Except (Err V) (Out V)} (h : go cf n t st = (st', r))
    (hi : InvE st) (hp : Pre t st) : Ok cf (lvl t) st st' := by
  have := (go_good cf n t st hi hp).1; rw [h] at this; exact this

theorem go_post {n : Nat} {t : Task V} {st st' : St V} {o : Out V} (h : go cf n t st = (st', .ok o))
    (hi : InvE st) (hp : Pre t st) : Post t st st' := (go_good cf n t st hi hp).2 o st' h

/-! ### effect.orphan, effect.unowned-derived, effect.in-teardown -/

/-- The error of ValidateEffectCreation for the agent state `c`, and none only if there is a current effect and no
  teardown function is being called. -/
theorem validate_eq (c : Ctx) {kind : EKind} (hk : kind ≠ .root) : validate (V := V) c kind =
    if c.ae = none then (if c.ar = none then some .orphan else some .unowned) else if c.td then some .inTeardown else none := by
  obtain ⟨ae, ar, td⟩ := c
  cases kind with
  | root => exact absurd rfl hk
  | _ => cases ae <;> cases ar <;> simp [validate]

/-- `$effect(fn)` or `$effect.pre(fn)` that ValidateEffectCreation rejects throws, and nothing changes: no effect is
  created and `fn` is not called. The program receives the exception. -/
theorem creation_throws {c : Ctx} {kind : EKind} {x : Err V} (h : validate c kind = some x) (n : Nat) (fn : Prog V)
    (k : Except (Err V) Nat → Prog V) (st : St V) :
    go cf (n + 1) (.mk c kind fn) st = (st, .error x) ∧
    go cf (n + 2) (.exec c (.mkEff kind fn k)) st = go cf (n + 1) (.exec c (k (.error x))) st := by
  have h1 : ∀ m, go cf (m + 1) (.mk c kind fn) st = (st, .error x) := by
    intro m; show body cf (go cf m) (.mk c kind fn) st = _; unfold body; dsimp only; rw [h]
  refine ⟨h1 n, ?_⟩
  show body cf (go cf (n + 1)) (.exec c (.mkEff kind fn k)) st = _
  unfold body; dsimp only; rw [h1 n]

/-- **effect.orphan**: with no current effect and no active reaction, `$effect` and `$effect.pre` throw
  `effect_orphan`, whether or not a teardown function is being called. -/
theorem orphan_throws {kind : EKind} (hk : kind ≠ .root) (td : Bool) (n : Nat) (fn : Prog V)
    (k : Except (Err V) Nat → Prog V) (st : St V) :
    go cf (n + 1) (.mk ⟨none, none, td⟩ kind fn) st = (st, .error .orphan) ∧
    go cf (n + 2) (.exec ⟨none, none, td⟩ (.mkEff kind fn k)) st = go cf (n + 1) (.exec ⟨none, none, td⟩ (k (.error .orphan))) st :=
  creation_throws (by rw [validate_eq _ hk]; rfl) n fn k st

/-- **effect.orphan for an event handler**: an uncaught call of `$effect` or `$effect.pre` ends the operation with
  `effect_orphan`, and only that is recorded. -/
theorem handler_orphan {kind : EKind} (hk : kind ≠ .root) (n : Nat) (fn : Prog V) (q : Nat → Prog V) (st : St V) :
    step cf (n + 2) (.handler (.mkEff kind fn (fun r => match r with | .ok e => q e | .error x => .throw x))) st =
      st.emit (.out (some .orphan)) := by
  unfold step; dsimp only
  rw [show Ctx.top = ⟨none, none, false⟩ from rfl, (orphan_throws hk false n fn _ st).2]
  rfl

/-- **effect.unowned-derived**: in the function of a derived whose owner is null, `$effect` and `$effect.pre` throw
  `effect_in_unowned_derived`, whatever reads the derived. -/
theorem unowned_throws {kind : EKind} (hk : kind ≠ .root) (c : Ctx) (d : Nat) (n : Nat) (fn : Prog V)
    (k : Except (Err V) Nat → Prog V) (st : St V) :
    go cf (n + 1) (.mk (ctxD c none d) kind fn) st = (st, .error .unowned) ∧
    go cf (n + 2) (.exec (ctxD c none d) (.mkEff kind fn k)) st = go cf (n + 1) (.exec (ctxD c none d) (k (.error .unowned))) st :=
  creation_throws (by rw [validate_eq _ hk]; rfl) n fn k st

/-- **effect.unowned-derived for a read**: the first read of a derived whose owner is null and whose function creates
  an effect without catching the exception throws `effect_in_unowned_derived`, and no effect exists afterwards that
  did not before. -/
theorem unowned_read_throws {kind : EKind} (hk : kind ≠ .root) (n : Nat) (c : Ctx) (g : Prog V) (q : Nat → Prog V)
    (st : St V) (d : Nat) (hd : d < st.nd) (ho : (st.ders d).owner = none) (hv : (st.ders d).val = none)
    (hw : (st.ders d).owned = []) (he : st.evaluating d = false) (hc : (st.ders d).conn = false)
    (hf : (st.ders d).fn = .mkEff kind g (fun r => match r with | .ok e => q e | .error x => .throw x)) :
    (go cf (n + 4) (.update c d) st).1.ne = st.ne ∧
      ((go cf (n + 4) (.update c d) st).1.ders d).val = some (.error .unowned) ∧
      ∀ u, c.ar = none → (go cf (n + 5) (.get c u (.der d)) st).2 = .error .unowned := by
  have hE : ∀ m, go cf (m + 3) (.evalD c d) st = (((setVal cf d (.error .unowned)
      (popRun (commitD d { id := st.nr, rx := .der d } (beginD d (st.emit (.renew d)))))).emit (.evald d), .ok .unit) : Res V) := by
    intro m
    show body cf (go cf (m + 2)) (.evalD c d) st = _
    unfold body; dsimp only
    rw [hv, he, ho, hf]
    simp only [Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    have h1 : go cf (m + 2) (.destroyOwned ⟨none, c.ar, c.td⟩ d) (st.emit (.renew d)) = (st.emit (.renew d), .ok .unit) := by
      show body cf (go cf (m + 1)) _ (st.emit (.renew d)) = _; unfold body; dsimp only; rw [show ((st.emit (.renew d)).ders d).owned = [] from hw]
    rw [h1]; simp only [andThen]
    have hx : go cf (m + 2) (.exec (ctxD c none d) (.mkEff kind g (fun r => match r with | .ok e => q e | .error x => .throw x)))
        (beginD d (st.emit (.renew d))) = (beginD d (st.emit (.renew d)), .error .unowned) := (unowned_throws hk c d m g _ (beginD d (st.emit (.renew d)))).2
    simp only [hx]
    have hcn : ((commitD d { id := st.nr, rx := .der d } (beginD d (st.emit (.renew d)))).ders d).conn = false := by
      simp [commitD, St.setD, beginD, St.emit, hc]
    have hr : (beginD d (st.emit (.renew d))).runs = { id := st.nr, rx := .der d } :: st.runs := rfl
    simp only [hr, hcn]
    rfl
  have hU : ∀ m, go cf (m + 4) (.update c d) st = go cf (m + 3) (.evalD c d) st := by
    intro m; show body cf (go cf (m + 3)) (.update c d) st = _
    unfold body; dsimp only; rw [hv]; simp [hd]
  have hval : ∀ s : St V, ((setVal cf d (.error .unowned) s).ders d).val = some (.error .unowned) := by
    intro s; unfold setVal
    have : sameVal cf (s.ders d).val (.error .unowned) = false := by unfold sameVal; split <;> simp_all
    rw [this]; simp [St.setD]
  refine ⟨?_, ?_, ?_⟩
  · rw [hU, hE]; show (setVal cf d _ _).ne = _; unfold setVal; split <;> rfl
  · rw [hU, hE]; exact hval _
  · intro u hr
    show (body cf (go cf (n + 4)) (.get c u (.der d)) st).2 = _
    unfold body; dsimp only
    simp only [tracks, hr, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, hd, ite_true, St.connected,
      Bool.and_false]
    rw [hU, hE]; simp only [andThen]
    unfold readVal
    rw [show ((setVal cf d (.error .unowned) (popRun (commitD d { id := st.nr, rx := .der d } (beginD d (st.emit (.renew d)))))).emit
      (.evald d)).ders = (setVal cf d (.error .unowned) (popRun (commitD d { id := st.nr, rx := .der d } (beginD d (st.emit (.renew d)))))).ders from rfl, hval]

/-- **effect.in-teardown**: while a teardown function is being called and there is a current effect, `$effect` and
  `$effect.pre` throw `effect_in_teardown`, whatever the active reaction (a derived that the teardown function
  reads). -/
theorem in_teardown_throws {kind : EKind} (hk : kind ≠ .root) (a : Nat) (ar : Option Rx) (n : Nat) (fn : Prog V)
    (k : Except (Err V) Nat → Prog V) (st : St V) :
    go cf (n + 1) (.mk ⟨some a, ar, true⟩ kind fn) st = (st, .error .inTeardown) ∧
    go cf (n + 2) (.exec ⟨some a, ar, true⟩ (.mkEff kind fn k)) st = go cf (n + 1) (.exec ⟨some a, ar, true⟩ (k (.error .inTeardown))) st :=
  creation_throws (by rw [validate_eq _ hk]; rfl) n fn k st

/-- **effect.in-teardown for the calls of teardown functions**: RunTeardown, when the effect runs again or is
  destroyed, with current effect `a`, for a teardown function that creates an effect: the call throws
  `effect_in_teardown`, and the function continues with the exception. -/
theorem teardown_creates_nothing {kind : EKind} (hk : kind ≠ .root) (c : Ctx) (a : Nat) (hc : c.ae = some a) (e : Nat) (w : Bool)
    (n : Nat) (fn : Prog V) (k : Except (Err V) Nat → Prog V) (st : St V) (ht : (st.effs e).td = some (.mkEff kind fn k)) :
    go cf (n + 3) (.tear c e w) st =
      go cf (n + 1) (.exec (ctxT c) (k (.error .inTeardown))) (if w then takeTd e st else takeTdDead e st) := by
  show body cf (go cf (n + 2)) (.tear c e w) st = _
  unfold body; dsimp only; rw [ht]; dsimp only
  have : ctxT c = ⟨some a, none, true⟩ := by unfold ctxT; rw [hc]
  rw [this]; exact (in_teardown_throws hk a none n fn k _).2

/-- The functions that run during a call of a teardown function, and those that they cause to run, see that a
  teardown function is being called. -/
theorem teardown_context (c : Ctx) (e d : Nat) (o : Option Nat) (kind : EKind) : (ctxT c).td = true ∧
    (ctxD c o d).td = c.td ∧ (ctxE c e kind).td = c.td ∧ (ctxS c).td = c.td := ⟨rfl, rfl, rfl, rfl⟩

/-- **effect.orphan and effect.unowned-derived for every history**: every effect that was ever created with `$effect`
  or `$effect.pre` was created with a current effect, which is its parent. -/
theorem effect_has_parent (cf : Cfg V) (n : Nat) (ops : List (Op V)) {e : Nat} {k : EKind} {m p : Option Nat}
    (h : Ev.made e k m p ∈ (steps cf n ops (init cf)).log) (hk : k ≠ .root) : p.isSome = true := by
  refine (steps_ok (cf := cf) n ops _ (init_rest cf)).1.keep (P := fun st => ∀ e k m p, Ev.made e k m p ∈ st.log → k ≠ .root → p.isSome = true)
    ?_ ?_ e k m p h hk
  · intro a b mi ha e k m p h hk
    obtain ⟨l, hl⟩ := (mic_monoS mi).log
    rw [hl] at h
    rcases List.mem_append.mp h with h | h
    · exact ha e k m p h hk
    · obtain ⟨c, hv, rfl⟩ := mic_cause mi ⟨l, hl, h⟩
      rw [validate_eq _ hk] at hv
      cases hc : c.ae with
      | none => rw [hc] at hv; simp at hv; split at hv <;> cases hv
      | some a => rfl
  · intro e k m p h; cases h

/-! ### derived.unsafe-mutation.exceptions -/

/-- A write to a source that CheckMutation accepts assigns the value and does not throw. -/
theorem write_ok {c : Ctx} {u : Bool} {i : Nat} {st : St V} (h : checkMutation c u (.src i) st = none) (n : Nat) (v : V)
    (k : Except (Err V) V → Prog V) : go cf (n + 1) (.exec c (.write u i v k)) st =
      go cf n (.exec c (k (.ok v))) (if cf.eqv v (st.sval i) then st else setSrc i v st) := by
  show body cf (go cf n) (.exec c (.write u i v k)) st = _
  unfold body; dsimp only; rw [h]

/-- An assignment to a derived that CheckMutation accepts stores the value; it throws only what the evaluation of the
  derived throws that brings it up to date first (step 2 of sec-assignderived). -/
theorem assign_ok {c : Ctx} {u : Bool} {d : Nat} {st : St V} (h : checkMutation c u (.der d) st = none) (hd : d < st.nd)
    (n : Nat) (v : V) (k : Except (Err V) V → Prog V) :
    (∀ o st1, go cf n (.update c d) st = (st1, .ok o) → go cf (n + 1) (.exec c (.assign u d v k)) st =
      go cf n (.exec c (k (.ok v))) (setVal cf d (.ok v) st1)) ∧
    (∀ x st1, go cf n (.update c d) st = (st1, .error x) → go cf (n + 1) (.exec c (.assign u d v k)) st =
      go cf n (.exec c (k (.error x))) st1) := by
  have H : go cf (n + 1) (.exec c (.assign u d v k)) st = (match (go cf n (.update c d) st).2 with
      | .ok _ => go cf n (.exec c (k (.ok v))) (setVal cf d (.ok v) (go cf n (.update c d) st).1)
      | .error x => go cf n (.exec c (k (.error x))) (go cf n (.update c d) st).1) := by
    show body cf (go cf n) (.exec c (.assign u d v k)) st = _
    unfold body; dsimp only; rw [h]; dsimp only; rw [ite_eq_left hd]; rfl
  exact ⟨fun o st1 e => by rw [H, e], fun x st1 e => by rw [H, e]⟩

/-- The value of a derived after the assignment: the assigned one, or one that is equal to it. -/
theorem assign_value (d : Nat) (v : V) (st : St V) : ∃ w, ((setVal cf d (.ok v) st).ders d).val = some (.ok w) ∧
    (w = v ∨ cf.eqv v w = true) := by
  unfold setVal
  split
  · rename_i h
    unfold sameVal at h; split at h
    · rename_i w v' h1 h2; cases h2; exact ⟨w, h1, .inr h⟩
    · cases h
  · exact ⟨v, by simp [St.setD], .inl rfl⟩

/-- **derived.unsafe-mutation.exceptions**: a write inside `Untrack` is accepted, whatever is being evaluated, for a
  source and for a derived. -/
theorem untracked_write (c : Ctx) (s : Sig) (st : St V) : checkMutation c true s st = none := by
  unfold checkMutation; split <;> rfl

/-- **derived.unsafe-mutation.exceptions**: in the function of an effect (a `$effect.pre` or a `$effect.root` that runs
  during the evaluation of a derived, or any other), a write is accepted, whatever called it. -/
theorem effect_write (c : Ctx) (e : Nat) (kind : EKind) (u : Bool) (s : Sig) (st : St V) :
    checkMutation (ctxE c e kind) u s st = none := by
  unfold checkMutation ctxE; cases kind <;> rfl

/-- What the running evaluation owns, it may write after any code. -/
theorem owned_write {b : St V} (i1 : Inv b) {F : Run} {rest : List Run} (hs : b.runs = F :: rest) {s : Sig}
    (hl : Ev.own F.id s ∈ b.log) (c : Ctx) (u : Bool) (n : Nat) (p : Prog V) :
    checkMutation c u s (go cf n (.exec c p) b).1 = none := by
  have k := (go_good cf n (.exec c p) _ i1.e trivial).1
  obtain ⟨G, rest', hG, hGi, _⟩ := shape_top hs k.shape
  have i2 := k.steps.invAll i1
  have hown := i2.f.own G (by rw [hG]; exact List.mem_cons_self) s (by rw [hGi]; exact k.steps.monoS.mem hl)
  unfold checkMutation
  split
  · split
    · rfl
    · rw [hG]; dsimp only; rw [ite_eq_left (by simpa using hown)]
  · rfl

/-- **derived.unsafe-mutation.exceptions**: a source that the running evaluation created can be written: after
  `$state(v)`, and after any code `p` that the function executes then (which may evaluate other deriveds, run effects
  and create other sources). -/
theorem created_write {st : St V} (hi : Inv st) {F : Run} {rest : List Run} (hr : st.runs = F :: rest) (v : V) (c : Ctx)
    (u : Bool) (n : Nat) (p : Prog V) :
    checkMutation c u (.src st.ns) (go cf n (.exec c p) (newSrc true v st)).1 = none := by
  have m : Mic cf 0 st (newSrc true v st) := .newSrc true v
  exact owned_write (F := { F with own := .src st.ns :: F.own }) (rest := rest) (m.one.invAll hi)
    (by simp [newSrc, ownS, hr, St.emit]) (by simp [newSrc, ownS, hr, St.emit]) c u n p

/-- The same for a derived that the running evaluation created. -/
theorem created_assign {st : St V} (hi : Inv st) {F : Run} {rest : List Run} (hr : st.runs = F :: rest) (fn : Prog V)
    (ae : Option Nat) (c : Ctx) (u : Bool) (n : Nat) (p : Prog V) :
    checkMutation c u (.der st.nd) (go cf n (.exec c p) (newDer true fn ae st)).1 = none := by
  have m : Mic cf 0 st (newDer true fn ae st) := .newDer true fn ae
  exact owned_write (F := { F with own := .der st.nd :: F.own }) (rest := rest) (m.one.invAll hi)
    (by simp [newDer, ownS, hr, St.emit]) (by simp [newDer, ownS, hr, St.emit]) c u n p

/-- The rule itself (derived.unsafe-mutation), for contrast: any other write in the function of a derived throws, and
  assigns nothing. -/
theorem other_write (c : Ctx) (o : Option Nat) (d i : Nat) (st : St V) {F : Run} {rest : List Run} (hr : st.runs = F :: rest)
    (hF : Sig.src i ∉ F.own) (n : Nat) (v : V) (k : Except (Err V) V → Prog V) :
    go cf (n + 1) (.exec (ctxD c o d) (.write false i v k)) st = go cf n (.exec (ctxD c o d) (k (.error .unsafeMutation))) st := by
  have : checkMutation (ctxD c o d) false (.src i) st = some .unsafeMutation := by
    unfold checkMutation ctxD; simp [hr, hF]
  show body cf (go cf n) (.exec _ (.write false i v k)) st = _
  unfold body; dsimp only; rw [this]

/-! ### effect.root.in-derived -/

/-- **effect.root.in-derived**: CreateEffectRoot performs no ValidateEffectCreation: with any agent state (such as that
  of a derived whose owner is null) the function of the root is called, and the only exceptions are those of that
  call. -/
theorem root_not_validated (c : Ctx) (n : Nat) (fn : Prog V) (st : St V) :
    validate (V := V) c .root = none ∧
    ((go cf n (.runE c st.ne .first) (newEff .root fn c st)).2.isOk = true →
      (go cf (n + 1) (.mk c .root fn) st).2 = .ok (.eff st.ne)) ∧
    ∀ x, (go cf (n + 1) (.mk c .root fn) st).2 = .error x →
      ∃ y, (go cf n (.runE c st.ne .first) (newEff .root fn c st)).2 = .error y := by
  refine ⟨rfl, fun h => ?_, fun x h => ?_⟩
  · show (body cf (go cf n) (.mk c .root fn) st).2 = _
    unfold body; dsimp only [validate]
    rw [ite_eq_right (by decide)]
    cases hq : (go cf n (.runE c st.ne .first) (newEff .root fn c st)).2 with
    | ok o => rfl
    | error y => rw [hq] at h; cases h
  · change (body cf (go cf n) (.mk c .root fn) st).2 = _ at h
    unfold body at h; dsimp only [validate] at h
    cases hq : (go cf n (.runE c st.ne .first) (newEff .root fn c st)).2 with
    | error y => exact ⟨y, rfl⟩
    | ok o => rw [ite_eq_right (by decide), hq] at h; cases h

/-- In the function of a root, `$effect` and `$effect.pre` do not throw, also when the owner of the derived that
  creates the root is null. -/
theorem root_function_creates (c : Ctx) (hc : c.td = false) (e : Nat) (kind : EKind) :
    validate (V := V) (ctxE c e .root) kind = none := by
  cases kind <;> simp [validate, ctxE, hc]

/-- **effect.root.in-derived for every history**: no derived owns a root effect (neither ExecuteDerived nor
  SuspendOwnedEffects reaches it), and a root effect is destroyed only by the function that `$effect.root` returned
  (event `stop`), or because its own creation threw (event `failed`). -/
theorem root_independent (cf : Cfg V) (n : Nat) (ops : List (Op V)) {e : Nat} {m p : Option Nat}
    (h : Ev.made e .root m p ∈ (steps cf n ops (init cf)).log) :
    (∀ d, e ∉ ((steps cf n ops (init cf)).ders d).owned) ∧
    (((steps cf n ops (init cf)).effs e).dead = true →
      Ev.stop e ∈ (steps cf n ops (init cf)).log ∨ Ev.failed e ∈ (steps cf n ops (init cf)).log) := by
  have hi := (steps_ok (cf := cf) n ops _ (init_rest cf)).2.inv.e
  obtain ⟨hlt, hk, _⟩ := hi.made e .root m p h
  exact ⟨fun d hd => (hi.ownR d e hd).1 hk, fun hd => hi.root e hlt hd hk⟩

/-! ### effect.owned-derived -/

/-- **effect.owned-derived, the creation**: `$effect(fn)` or `$effect.pre(fn)` in the function of a derived `d` with a
  current effect `a` creates the effect (it does not throw, unless `fn` throws at once): a new effect with parent `a`,
  that `d` owns, unless it is destroyed already. -/
theorem owned_created {st st' : St V} (hi : InvE st) {n : Nat} {c : Ctx} {a d : Nat} {kind : EKind} {fn : Prog V}
    (hk : kind ≠ .root) (ha : c.ae = some a) (hr : c.ar = some (.der d)) (ht : c.td = false) (hd : d < st.nd)
    {r : Except (Err V) (Out V)} (h : go cf (n + 1) (.mk c kind fn) st = (st', r)) :
    New st st' (.made st.ne kind (some d) (some a)) ∧ (st'.effs st.ne).kind = kind ∧ (st'.effs st.ne).maker = some d ∧
    (r = .ok (.eff st.ne) → (st'.effs st.ne).dead = false → st.ne ∈ (st'.ders d).owned) ∧
    (kind = .user → r = .ok (.eff st.ne)) ∧
    (∀ x, r = .error x → ∃ y, (go cf n (.runE c st.ne .first) (newEff kind fn c st)).2 = .error y) := by
  have hv : validate (V := V) c kind = none := by rw [validate_eq _ hk, ha, ht]; rfl
  have m : Mic cf 0 st (newEff kind fn c st) := .newEff kind fn c hv
  have i1 := mic_invE m hi
  have hmk : makerOf c st = some d := by unfold makerOf; rw [hr]; simp [hd]
  have hE : (newEff kind fn c st).effs st.ne = { kind := kind, fn := fn, parent := c.ae, maker := some d, pending := true } := by
    simp [newEff, St.emit, hmk]
  have hlt : st.ne < (newEff kind fn c st).ne := Nat.lt_succ_self _
  -- what follows the creation of the record
  have hS : Steps cf 0 (newEff kind fn c st) st' := by
    change body cf (go cf n) (.mk c kind fn) st = _ at h
    unfold body at h; dsimp only at h; rw [hv] at h; dsimp only at h
    split at h
    · cases h; exact (attach_ok _ _ _ hlt).steps
    · have k := (go_good cf n (.runE c st.ne .first) _ i1 trivial).1
      cases hq : (go cf n (.runE c st.ne .first) (newEff kind fn c st)).2 with
      | ok o => rw [hq] at h; cases h; exact k.steps.trans (attach_ok _ _ _ (Nat.lt_of_lt_of_le hlt k.steps.monoS.ne)).steps
      | error y =>
        rw [hq] at h; dsimp only at h
        have k3 : Ok cf 0 (go cf n (.runE c st.ne .first) (newEff kind fn c st)).1 _ := noteOk _ (e := .failed st.ne) rfl
        have k4 := (go_good cf n (.destroy c st.ne) _ (k3.inv (k.inv i1)) (fun _ _ => .inr (by simp [St.emit]))).1
        have k5 := andThen_ok (k.trans (k3.trans k4)) (f := fun _ st => (st, .error y)) (fun o s e => .refl s)
        rw [h] at k5; exact k5.steps
  have M := hS.monoS
  have i2 := hS.inv i1
  have hknd : (st'.effs st.ne).kind = kind := by rw [M.kind _ hlt, hE]
  have hmkr : (st'.effs st.ne).maker = some d := by rw [M.maker _ hlt, hE]
  refine ⟨New.left ?_ M, hknd, hmkr, fun _ hl => ?_, fun hu => ?_, fun x hx => ?_⟩
  · exact .last (by rw [← hmk, ← ha]; rfl)
  · exact (i2.maker st.ne d (Nat.lt_of_lt_of_le hlt M.ne) hmkr).2 (by rw [hknd]; exact hk) hl
  · change body cf (go cf n) (.mk c kind fn) st = _ at h
    unfold body at h; dsimp only at h; rw [hv] at h; dsimp only at h; rw [ite_eq_left hu] at h
    exact (congrArg Prod.snd h).symm
  · subst hx
    change body cf (go cf n) (.mk c kind fn) st = _ at h
    unfold body at h; dsimp only at h; rw [hv] at h; dsimp only at h
    split at h
    · cases h
    · cases hq : (go cf n (.runE c st.ne .first) (newEff kind fn c st)).2 with
      | error y => exact ⟨y, rfl⟩
      | ok o => rw [hq] at h; cases h

/-- **effect.owned-derived for every history**: whenever the function of a derived is called, every effect that its
  earlier evaluations created (other than a root) is destroyed, and no teardown function of it is left to call
  (`OwnedGone`); teardown functions are called at most once for each run that returned one, and the function of an
  effect is not called while one is left to call (`Alternate`). -/
theorem owned_gone (cf : Cfg V) (n : Nat) (ops : List (Op V)) :
    OwnedGone (steps cf n ops (init cf)).log ∧ Always Alternate (steps cf n ops (init cf)).log := by
  obtain ⟨h, hr⟩ := steps_ok (cf := cf) n ops _ (init_rest cf)
  refine ⟨hr.inv.e.gone, h.alternate (init_rest cf).inv.e ?_⟩
  intro pre x post hx; simp [init] at hx

/-- An owned effect stays owned as long as it is not destroyed, whether its derived is connected or not. -/
theorem stays_owned {a b : St V} (h : Steps cf lv a b) (hi : InvE a) {d e : Nat} (he : e ∈ (a.ders d).owned)
    (hd : (b.effs e).dead = false) : e ∈ (b.ders d).owned := by
  obtain ⟨hk, hm, hlt⟩ := hi.ownR d e he
  have M := h.monoS
  exact ((h.inv hi).maker e d (Nat.lt_of_lt_of_le hlt M.ne) (by rw [M.maker e hlt]; exact hm)).2 (by rw [M.kind e hlt]; exact hk) hd

end SvelteReactivity.Pkg05DerivedEffects04
