/-
  Annex D.1, package 06-props-06: the ownership warnings, for every member chain and every state.

  Requirement ids: props.mutate.warning, props.ownership.binding, bindable.mutation (state.dev.ownership-mutation, state.dev.ownership-mutation-bound,
  state.dev.ownership-binding).

  * `AllProxies`: every value reached from a value by a path of keys is a state proxy, as a relation on the runs of [[Get]];
  * `mutation_warning_iff`, `mutation_undefined`, `mutation_no_warning`, `mutation_bound`: the warning of a mutation;
  * `binding_warning_iff`, `binding_bound`: the warning of a `bind:` directive.

  Clause references: sec-props-mutation, sec-state-dev-ownership, sec-stateproxyget, sec-isstateproxy.
-/
import SvelteReactivity.Pkg06Props06

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteReactivity.Pkg06Props06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

variable {P : Type} [DecidableEq P]

/-! ### Runs of sequences -/

section seq
variable {α β γ : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {a : α}
  {A : List (Prg.Act (SV P))}

theorem bind_ok (hm : (m h).exec eq σ = (.ok a h1, A, σ1)) :
    (M.bind m f h).exec eq σ = (((f a h1).exec eq σ1).1, A ++ ((f a h1).exec eq σ1).2.1, ((f a h1).exec eq σ1).2.2) := by
  unfold M.bind; rw [Prg.exec_bind, hm]

theorem bind_err {x : Err} (hm : (m h).exec eq σ = (.err x h1, A, σ1)) : (M.bind m f h).exec eq σ = (.err x h1, A, σ1) := by
  unfold M.bind; rw [Prg.exec_bind, hm]; simp [Prg.exec]

/-- A sequence that completes: its first operation completed. -/
theorem bind_inv {b : β} {h2 : H P} (hr : ((M.bind m f h).exec eq σ).1 = .ok b h2) :
    ∃ a h1 A σ1, (m h).exec eq σ = (.ok a h1, A, σ1) ∧ ((f a h1).exec eq σ1).1 = .ok b h2 := by
  cases hq : (m h).exec eq σ with
  | mk r q =>
    obtain ⟨A, σ1⟩ := q
    cases r with
    | ok a h1 => rw [bind_ok hq] at hr; exact ⟨a, h1, A, σ1, rfl, hr⟩
    | err x h1 => rw [bind_err hq] at hr; cases hr

theorem prg_assoc {S : Type} : ∀ (p : Prg S α) (f : α → Prg S β) (g : β → Prg S γ),
    (p.bind f).bind g = p.bind (fun a => (f a).bind g)
  | .ret _, _, _ => rfl
  | .get s k, f, g => by simp only [Prg.bind]; congr; funext v; exact prg_assoc (k v) f g
  | .peek s k, f, g => by simp only [Prg.bind]; congr; funext v; exact prg_assoc (k v) f g
  | .set s v k, f, g => by simp only [Prg.bind]; rw [prg_assoc k f g]

theorem bind_assoc (m : M P α) (f : α → M P β) (g : β → M P γ) : M.bind (M.bind m f) g = M.bind m (fun a => M.bind (f a) g) := by
  funext h
  unfold M.bind
  rw [prg_assoc]
  congr
  funext r
  cases r <;> rfl

/-- An operation without result, followed by nothing. -/
theorem bind_unit (m : M P Unit) : M.bind m (fun _ => M.pure ()) = m := by
  funext h
  unfold M.bind
  generalize m h = p
  induction p with
  | ret r => cases r <;> rfl
  | get s k ih => simp only [Prg.bind]; congr; funext v; exact ih v
  | peek s k ih => simp only [Prg.bind]; congr; funext v; exact ih v
  | set s v k ih => simp only [Prg.bind]; rw [ih]

theorem pure_bind (a : α) (f : α → M P β) : M.bind (M.pure a) f = f a := rfl

end seq

/-! ### Operations that emit no warning -/

/-- The operation emits no warning. -/
def KeepW {α : Type} (m : M P α) : Prop := ∀ h, (m h).All (fun r => r.mem.warns = h.warns)

/-- The getters and setters of the program emit no warning themselves (a hypothesis about the program). -/
def EnvKeepW (E : Env P) : Prop := ∀ f t args, KeepW (E.fns f t args)

namespace KeepW
variable {α β : Type}

theorem app {m : M P α} (hm : KeepW m) (h : H P) : (m h).All (fun r => r.mem.warns = h.warns) := hm h
theorem pure (a : α) : KeepW (M.pure a : M P α) := fun _ => rfl
theorem pure' (a : α) : KeepW (Pure.pure a : M P α) := fun _ => rfl
theorem throw (e : Err) : KeepW (M.throw e : M P α) := fun _ => rfl
theorem getH : KeepW (M.getH : M P (H P)) := fun _ => rfl
theorem getS (s : Nat) : KeepW (M.getS s : M P (SV P)) := by
  intro h; unfold M.getS; split <;> exact fun _ => rfl
theorem peekS (s : Nat) : KeepW (M.peekS s : M P (SV P)) := fun _ _ => rfl
theorem newSrc (v : SV P) (own : Bool) : KeepW (M.newSrc v own : M P Nat) := fun _ => rfl

theorem bind {m : M P α} {f : α → M P β} (hm : KeepW m) (hf : ∀ a, KeepW (f a)) : KeepW (M.bind m f) := by
  intro h
  unfold M.bind
  apply Prg.All.bind (Q := fun r => r.mem.warns = h.warns) _ _ (hm h)
  intro r hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r' hr' => hr'.trans hr) _ (hf a h')
  | err e h' => exact hr

theorem of_mem {F : H P → M P α} (hF : ∀ h, KeepW (F h)) : KeepW (fun h => F h h) := fun h => hF h h

/-- A run of such an operation has the warnings of its start. -/
theorem run {m : M P α} (hm : KeepW m) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h h1 : H P} {a : α}
    (hr : ((m h).exec eq σ).1 = .ok a h1) : h1.warns = h.warns := by
  have := Prg.All.exec eq σ _ (hm h)
  rw [hr] at this; exact this

theorem addSource (i : Nat) (k : PKey) (s : Nat) : KeepW (addSource i k s : M P Unit) := by
  intro h; rw [addSource_eq]; unfold addSrcH; simp only [Prg.All, Res.mem]; split <;> rfl

theorem createProp (i : Nat) (k : PKey) (v : SV P) : KeepW (createProp i k v : M P Nat) :=
  of_mem (F := fun h => M.bind (M.newSrc v (match prxAt h i with
    | some r => ownAs h r.born
    | none => false)) (fun s => M.bind (StateExt.addSource i k s) (fun _ => M.pure s)))
    (fun _ => bind (newSrc _ _) (fun s => bind (addSource i k s) (fun _ => pure s)))

variable (E : Env P)

theorem mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : KeepW (mkProxyO E own t arr) := by
  intro h
  cases arr <;> simp [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All, Res.mem]

theorem proxifyO (own : Bool) (v : XJ P) : KeepW (proxifyO E own v) := by
  intro h
  unfold StateExt.proxifyO
  split
  · exact pure _ h
  · split
    · exact mkProxyO E _ _ _ h
    · exact mkProxyO E _ _ _ h
    · exact pure _ h

variable {E}

theorem tGet (hE : EnvKeepW E) (t : XJ P) (k : PKey) (recv : XJ P) : KeepW (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), KeepW (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact pure _
    · exact pure _
    · exact pure _
    · exact hE _ _ _
  simp only [StateExt.tGet]
  split
  · exact (hc _).app h
  · exact (hc _).app h

/-- The read of a property emits no warning, unless a getter of the program does. -/
theorem vGet (hE : EnvKeepW E) (v : XJ P) (k : PKey) : KeepW (vGet E v k) := by
  have hget : ∀ s, KeepW (M.bind (M.getS s) (fun v => M.pure (decode v)) : M P (XJ P)) := fun s => bind (getS s) (fun _ => pure _)
  have hp : ∀ i, KeepW (pget E i k) := fun i h => by
    simp only [pget]
    split
    · exact pure _ h
    · split
      · exact hget _ h
      · split
        · refine (bind ?_ (fun init => bind (createProp i k init) (fun s => hget s))).app h
          unfold initial
          split
          · exact bind (tGet hE _ _ _) (fun x => bind (of_mem (F := fun h => StateExt.proxifyO E (ownAs h _) x)
              (fun h => proxifyO E _ x)) (fun _ => pure _))
          · exact pure _
        · exact tGet hE _ _ _ h
  unfold StateExt.vGet
  split
  · exact hp _
  · split
    · exact tGet hE _ _ _
    · exact tGet hE _ _ _
    · exact pure _

theorem follow (hE : EnvKeepW E) : ∀ (ks : List PKey) (v : XJ P), KeepW (follow E v ks)
  | [], _ => pure _
  | k :: ks, v => by
    unfold Pkg06Props06.follow
    split
    · exact bind (vGet hE v k) (fun w => follow hE ks w)
    · exact pure _

end KeepW

/-! ### The values that a member chain reaches -/

/-- `v` and every value that is reached from it by the keys, one after another, is a state proxy, from the memory `h` and the values `σ` of the sources
  (props.mutate.warning): each value is the one that [[Get]] of the previous one gives. -/
inductive AllProxies (E : Env P) (eq : Nat → SV P → SV P → Bool) : H P → (Nat → SV P) → XJ P → List PKey → Prop
  | last {h : H P} {σ : Nat → SV P} {v : XJ P} : isStateProxy E v = true → AllProxies E eq h σ v []
  | step {h h1 : H P} {σ σ1 : Nat → SV P} {v w : XJ P} {k : PKey} {ks : List PKey} {A : List (Prg.Act (SV P))} : isStateProxy E v = true →
      (vGet E v k h).exec eq σ = (.ok w h1, A, σ1) → AllProxies E eq h1 σ1 w ks → AllProxies E eq h σ v (k :: ks)

/-- The walk of the check answers whether all the values are state proxies. -/
theorem follow_iff (E : Env P) (eq : Nat → SV P → SV P → Bool) : ∀ (ks : List PKey) (v : XJ P) (h : H P) (σ : Nat → SV P) (b : Bool) (h2 : H P),
    ((follow E v ks h).exec eq σ).1 = .ok b h2 → (b = true ↔ AllProxies E eq h σ v ks)
  | [], v, h, σ, b, h2, hr => by
    simp only [follow, M.pure, Prg.exec, Res.ok.injEq] at hr
    rw [← hr.1]
    exact ⟨.last, fun h => by cases h; assumption⟩
  | k :: ks, v, h, σ, b, h2, hr => by
    unfold follow at hr
    split at hr
    · rename_i hp
      obtain ⟨w, h1, A, σ1, e1, e2⟩ := bind_inv hr
      rw [follow_iff E eq ks w h1 σ1 b h2 e2]
      refine ⟨fun h => .step hp e1 h, fun h => ?_⟩
      cases h with
      | step _ e3 h4 => rw [e1] at e3; cases e3; exact h4
    · rename_i hp
      simp only [M.pure, Prg.exec, Res.ok.injEq] at hr
      rw [← hr.1]
      refine ⟨fun h => (nomatch h), fun h => ?_⟩
      cases h; contradiction

/-! ### The value of a prop that is not bound -/

/-- The prop has not been assigned locally: the source of its local value holds none. -/
def NotAssigned (d : Field P) (h : H P) (σ : Nat → SV P) : Prop := ∀ l, d.over = some l → ∀ x, cur h σ l ≠ .js x

theorem getS_exec (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) :
    ∃ A, (M.getS s h).exec eq σ = (.ok (cur h σ s) h, A, σ) ∧ setsOf A = [] := by
  unfold M.getS
  split
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem setter_unbound {A : Args P} {d : Field P} {a : Arg P} (ha : argOf A d.key = some a) (hb : boundOrUnset A d.key = false) :
    setterOf A d = none := by
  unfold setterOf
  split
  · cases a with
    | bind s g st => simp [boundOrUnset, ha] at hb
    | value _ => simp [ha]
    | getter _ => simp [ha]
  · rfl

/-- A read of a prop that has not been assigned locally is PropValue. -/
theorem readLocal_value {A : Args P} {d : Field P} {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} (hn : NotAssigned d h σ) :
    ∃ B, setsOf B = [] ∧ (readLocal A d h).exec eq σ =
      (((propValue A d h).exec eq σ).1, B ++ ((propValue A d h).exec eq σ).2.1, ((propValue A d h).exec eq σ).2.2) := by
  unfold readLocal
  cases hs : setterOf A d with
  | some _ => exact ⟨[], rfl, by simp⟩
  | none =>
    cases hl : d.over with
    | none => exact ⟨[], rfl, by simp⟩
    | some l =>
      obtain ⟨B, h1, h2⟩ := getS_exec eq σ h l
      refine ⟨B, h2, ?_⟩
      show (M.bind (M.getS l) _ h).exec eq σ = _
      rw [bind_ok h1]
      cases hx : cur h σ l with
      | js x => exact absurd hx (hn l hl x)
      | _ => rfl

/-- The value of the prop is the one of the props object, unless that is `undefined` and the prop has a fallback. -/
theorem propValue_run {A : Args P} {d : Field P} {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 : H P} {v : XJ P} {B : List (Prg.Act (SV P))}
    (hv : (propGet A d.key h).exec eq σ = (.ok v h1, B, σ1)) (hf : v = .undef → d.fallback = none) :
    (propValue A d h).exec eq σ = (.ok v h1, B, σ1) := by
  unfold propValue
  rw [bind_ok hv]
  have : (if v = .undef then d.fallback.getD .undef else v) = v := by
    split
    · rename_i hu; rw [hf hu, hu]; rfl
    · rfl
  simp [M.pure, Prg.exec, this]

/-! ### The warning of a mutation -/

variable (E : Env P)

/-- The instance compiled in production mode. -/
def prod (I : Inst P) : Inst P := { I with dev := false }

/-- A mutation in development mode is the same mutation in production mode, followed by the check. -/
theorem mutate_split (I : Inst P) (m : Mutation P) : mutate E I m = M.bind (mutate E (prod I) m) (fun _ => check E I m) := by
  have h1 : check E (prod I) m = M.pure () := by
    unfold check prod; cases m.root <;> simp
  unfold mutate
  rw [h1, bind_assoc]
  show M.bind (plain E I.args m) _ = M.bind (plain E I.args m) _
  refine congrArg (M.bind (plain E I.args m)) (funext fun _ => ?_)
  show _ = M.bind (M.bind (notify I m.root) _) _
  rw [bind_assoc]
  rfl

/-- What props.mutate.warning requires for a warning of the mutation `m` rooted at the prop `d`, where `h` and `σ` are the memory and the values of the sources when the
  mutation has been performed: development mode on the client; no `svelte-ignore` comment; every property of the chain is an `IdentifierName`, or a computed identifier or literal; the component has a parent
  component; the prop is present in the props object, by its prop name, and not bound; and the value of the prop and every value that it reaches by the keys of the chain, except the last
  key, is a state proxy. -/
structure Warns (eq : Nat → SV P → SV P → Bool) (I : Inst P) (m : Mutation P) (d : Field P) (h : H P) (σ : Nat → SV P) : Prop where
  dev : I.dev = true
  client : I.client = true
  notIgnored : m.ignored = false
  keys : ∀ k ∈ m.path ++ [m.last], k.form ≠ .other
  parent : I.hasParent = true
  present : ∃ a, argOf I.args d.key = some a ∧ ∀ s get set, a ≠ .bind s get set
  proxies : ∃ v h1 B σ1, (readLocal I.args d h).exec eq σ = (.ok v h1, B, σ1) ∧ AllProxies E eq h1 σ1 v (keysOf m.path)

theorem unbound_iff (A : Args P) (k : PKey) : boundOrUnset A k = false ↔ ∃ a, argOf A k = some a ∧ ∀ s get set, a ≠ .bind s get set := by
  unfold boundOrUnset
  cases h : argOf A k with
  | none => simp
  | some a => cases a <;> simp

/-- **`ownership_invalid_mutation` is emitted exactly in the cases of props.mutate.warning** (props.mutate.warning, state.dev.ownership-mutation). A component evaluates an assignment or an
  update expression whose target is a member chain of any length, rooted at the local binding of a prop, renamed or not, from any memory `h` and any values `σ` of the sources. The mutation without
  the check, as in production mode, completes with the memory `h1`, and with the check it completes with `h2`. The prop was not assigned locally, and its fallback is not in use. Then `h2` has the
  warnings of `h1` and exactly one `ownership_invalid_mutation` more if `Warns` holds after the mutation, and the warnings of `h1` otherwise. The hypotheses `hE` and `hA` say that the getters of the
  program emit no warning themselves. -/
theorem mutation_warning_iff (hE : EnvKeepW E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} {d : Field P} (hroot : m.root = .prop d)
    {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 h2 : H P} {B : List (Prg.Act (SV P))}
    (hprod : (mutate E (prod I) m h).exec eq σ = (.ok () h1, B, σ1)) (hdev : ((mutate E I m h).exec eq σ).1 = .ok () h2)
    (hn : NotAssigned d h1 σ1) (hf : ∀ v h', ((propGet I.args d.key h1).exec eq σ1).1 = .ok v h' → v = .undef → d.fallback = none) :
    (Warns E eq I m d h1 σ1 → h2.warns = h1.warns ++ ["ownership_invalid_mutation"]) ∧ (¬ Warns E eq I m d h1 σ1 → h2.warns = h1.warns) := by
  rw [mutate_split, bind_ok hprod] at hdev
  simp only at hdev
  unfold check at hdev
  rw [hroot] at hdev
  simp only at hdev
  by_cases hc : (I.dev && I.client && !m.ignored && checkable m && I.hasParent && !boundOrUnset I.args d.key) = true
  · rw [ite_eq_left hc] at hdev
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    obtain ⟨v, h3, B1, σ2, e1, e2⟩ := bind_inv hdev
    obtain ⟨b, h4, B2, σ3, e3, e4⟩ := bind_inv e2
    have w1 : h3.warns = h1.warns := (hA d.key).run (by rw [e1])
    have w2 : h4.warns = h3.warns := (KeepW.follow hE _ _).run (by rw [e3])
    have hv := propValue_run e1 (hf v h3 (by rw [e1]))
    obtain ⟨B3, _, e5⟩ := readLocal_value (A := I.args) (eq := eq) hn
    rw [hv] at e5
    have hiff := follow_iff E eq (keysOf m.path) v h3 σ2 b h4 (by rw [e3])
    have hW : Warns E eq I m d h1 σ1 ↔ b = true := by
      rw [hiff]
      constructor
      · intro hw
        obtain ⟨v', h', B', σ', e6, e7⟩ := hw.proxies
        rw [e5] at e6; cases e6; exact e7
      · intro ha
        refine ⟨c1, c2, c3, fun k hk => ?_, c5, (unbound_iff _ _).mp c6, v, h3, _, σ2, e5, ha⟩
        have := List.all_eq_true.mp c4 k hk
        simpa using this
    cases b with
    | true =>
      simp only [ite_true, warn, Prg.exec, Res.ok.injEq] at e4
      refine ⟨fun _ => ?_, fun hw => absurd (hW.mpr rfl) hw⟩
      rw [← e4.2]; simp [w1, w2]
    | false =>
      simp only [Bool.false_eq_true, ite_false, M.pure, Prg.exec, Res.ok.injEq] at e4
      refine ⟨fun hw => absurd (hW.mp hw) (by simp), fun _ => ?_⟩
      rw [← e4.2]; simp [w1, w2]
  · rw [ite_eq_right hc] at hdev
    simp only [M.pure, Prg.exec, Res.ok.injEq] at hdev
    refine ⟨fun hw => absurd ?_ hc, fun _ => by rw [← hdev.2]⟩
    have h4 : checkable m = true := List.all_eq_true.mpr (fun k hk => by simpa using hw.keys k hk)
    simp [hw.dev, hw.client, hw.notIgnored, h4, hw.parent, (unbound_iff _ _).mpr hw.present]

/-- **No warning when the parent passes `undefined`**, so that the fallback of the prop is in use, as for an absent prop (props.mutate.warning): the member chain is followed from the value in the props object, which is not a state proxy, although the fallback of a bindable
  prop is one. With `mutation_warning_iff`, this decides every mutation of a prop that was not assigned locally. -/
theorem mutation_undefined {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} {d : Field P} (hroot : m.root = .prop d)
    {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 h2 h3 : H P} {B : List (Prg.Act (SV P))}
    (hprod : (mutate E (prod I) m h).exec eq σ = (.ok () h1, B, σ1)) (hdev : ((mutate E I m h).exec eq σ).1 = .ok () h2)
    (hu : ((propGet I.args d.key h1).exec eq σ1).1 = .ok .undef h3) : h2.warns = h1.warns := by
  rw [mutate_split, bind_ok hprod] at hdev
  simp only at hdev
  unfold check at hdev
  rw [hroot] at hdev
  simp only at hdev
  split at hdev
  · obtain ⟨v, h4, B1, σ2, e1, e2⟩ := bind_inv hdev
    have w1 : h4.warns = h1.warns := (hA d.key).run (by rw [e1])
    rw [e1] at hu
    cases hu
    have hf : follow E (.undef : XJ P) (keysOf m.path) = M.pure false := by cases keysOf m.path <;> simp [follow, isStateProxy]
    rw [hf] at e2
    simp only [M.bind, M.pure, Prg.bind, Bool.false_eq_true, ite_false, Prg.exec, Res.ok.injEq] at e2
    rw [← e2.2]; exact w1
  · simp only [M.pure, Prg.exec, Res.ok.injEq] at hdev
    rw [← hdev.2]

/-- **No warning when the prop is absent from the props object, in production mode, or without a parent component** (props.mutate.warning), and for a rest property (state.dev.ownership-rest). For
  every member chain, every assignment and update expression, and every state, whatever the prop holds, assigned locally or not, the program is the one of production mode: the runs are the same, with the same
  result, the same memory, the same warnings, reads and writes. -/
theorem mutation_no_warning {I : Inst P} {m : Mutation P}
    (h : I.dev = false ∨ I.client = false ∨ I.hasParent = false ∨ (∀ d, m.root = .prop d → argOf I.args d.key = none)) :
    mutate E I m = mutate E (prod I) m := by
  rw [mutate_split]
  have : check E I m = M.pure () := by
    unfold check
    split
    · rfl
    · rename_i d hd
      rcases h with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [boundOrUnset, h d hd]
  rw [this]
  exact bind_unit _

/-- **A mutation of a bound prop does not emit the warning** (bindable.mutation, props.mutate.warning, state.dev.ownership-mutation-bound). The parent passes the prop with `bind:`, to any getter and setter. For every member chain,
  every assignment and update expression, and every state, the program is the one of production mode: the check adds no warning, no read and no write, also when every object of the chain is a state proxy. -/
theorem mutation_bound {I : Inst P} {m : Mutation P} {d : Field P} (hroot : m.root = .prop d) {store : Bool} {get : M P (XJ P)} {set : XJ P → M P Unit}
    (hb : argOf I.args d.key = some (.bind store get set)) : mutate E I m = mutate E (prod I) m := by
  have h1 : check E I m = M.pure () := by unfold check; rw [hroot]; simp [boundOrUnset, hb]
  have h2 : mutate E I m = M.bind (mutate E (prod I) m) (fun _ => M.pure ()) := by rw [mutate_split, h1]
  have h3 : mutate E (prod I) m = M.bind (mutate E (prod (prod I)) m) (fun _ => check E (prod I) m) := mutate_split E (prod I) m
  have h4 : check E (prod I) m = M.pure () := by unfold check prod; rw [hroot]; simp
  rw [h2, h3, h4]; exact (bind_assoc _ _ _).trans rfl

/-- The mutation of a bound prop emits only the warnings of the evaluation itself: a mutation whose getters and setters emit none emits none (bindable.mutation). -/
theorem mutation_bound_warns {I : Inst P} {m : Mutation P} {d : Field P} (hroot : m.root = .prop d) {store : Bool} {get : M P (XJ P)} {set : XJ P → M P Unit}
    (hb : argOf I.args d.key = some (.bind store get set)) (hq : KeepW (mutate E (prod I) m)) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} (h : H P) :
    ((mutate E I m h).exec eq σ).1.mem.warns = h.warns := by
  rw [mutation_bound E hroot hb]
  exact Prg.All.exec eq σ _ (hq h)

/-! ### The warning of a `bind:` directive -/

/-- What props.ownership.binding requires for the warning: development mode on the client, no `svelte-ignore` comment, a parent component, a prop in shorthand form that is present in the props object and not
  bound, and whose value is a state proxy. -/
structure BindWarns (eq : Nat → SV P → SV P → Bool) (I : Inst P) (d : Field P) (ignored : Bool) (h : H P) (σ : Nat → SV P) : Prop where
  dev : I.dev = true
  client : I.client = true
  notIgnored : ignored = false
  parent : I.hasParent = true
  shorthand : d.key = d.name
  present : ∃ a, argOf I.args d.key = some a ∧ ∀ s get set, a ≠ .bind s get set
  proxy : ∃ v h1, ((readLocal I.args d h).exec eq σ).1 = .ok v h1 ∧ isStateProxy E v = true

/-- **`ownership_invalid_binding` is emitted exactly in the cases of props.ownership.binding** (props.ownership.binding, state.dev.ownership-binding). A component passes the local binding of its prop to a child
  component with `bind:`. When the child is created, in any state in which the read of the prop completes, exactly one warning is emitted if `BindWarns` holds, and none otherwise. The attribute that the child gets
  is a binding, so that the child itself mutates the value without a warning (`mutation_bound`). -/
theorem binding_warning_iff {I : Inst P} {d : Field P} (hA : KeepW (readLocal I.args d)) (ignored : Bool) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P}
    (hr : ∃ v h1, ((readLocal I.args d h).exec eq σ).1 = .ok v h1) :
    ∃ h2, ((bindChild E I d ignored h).exec eq σ).1 = .ok (bindAttr E I d) h2 ∧
      (BindWarns E eq I d ignored h σ → h2.warns = h.warns ++ ["ownership_invalid_binding"]) ∧ (¬ BindWarns E eq I d ignored h σ → h2.warns = h.warns) := by
  unfold bindChild
  by_cases hc : (I.dev && I.client && !ignored && I.hasParent && decide (d.key = d.name) && !boundOrUnset I.args d.key) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    obtain ⟨v, h1, hv⟩ := hr
    have w1 := hA.run hv
    have hq : (readLocal I.args d h).exec eq σ = (.ok v h1, ((readLocal I.args d h).exec eq σ).2.1, ((readLocal I.args d h).exec eq σ).2.2) := by rw [← hv]
    have hW : BindWarns E eq I d ignored h σ ↔ isStateProxy E v = true := by
      constructor
      · intro hw
        obtain ⟨v', h', e1, e2⟩ := hw.proxy
        rw [hv] at e1; cases e1; exact e2
      · exact fun hp => ⟨c1, c2, c3, c4, c5, (unbound_iff _ _).mp c6, v, h1, hv, hp⟩
    rw [bind_assoc, bind_ok hq]
    cases hp : isStateProxy E v with
    | true =>
      refine ⟨_, rfl, fun _ => ?_, fun hw => absurd (hW.mpr hp) hw⟩
      simp [w1]
    | false =>
      refine ⟨_, rfl, fun hw => ?_, fun _ => w1⟩
      rw [hW, hp] at hw; cases hw
  · rw [ite_eq_right hc]
    refine ⟨h, rfl, fun hw => absurd ?_ hc, fun _ => rfl⟩
    simp [hw.dev, hw.client, hw.notIgnored, hw.parent, decide_eq_true hw.shorthand, (unbound_iff _ _).mpr hw.present]

/-- **No warning when the component received the prop with `bind:`** (props.ownership.binding, last sentence), whatever the value of the prop is, in every state, also when a read of the prop throws. -/
theorem binding_bound {I : Inst P} {d : Field P} {store : Bool} {get : M P (XJ P)} {set : XJ P → M P Unit} (hb : argOf I.args d.key = some (.bind store get set)) (ignored : Bool) :
    bindChild E I d ignored = bindChild E (prod I) d ignored := by
  unfold bindChild prod; simp [boundOrUnset, hb, bindAttr]

end SvelteReactivity.Pkg06Props06
