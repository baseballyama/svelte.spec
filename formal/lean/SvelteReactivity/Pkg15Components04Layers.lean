/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the internal methods of
  the props object over its layers.

  `To eq m σ h a σ' h'` says that the run of the operation `m` from the values `σ` of the sources and
  the memory `h` returns `a` and leaves `σ'` and `h'`. The theorems hold for every run, whatever the
  expressions of the parent and the accessors of the spread objects do.

  * `get_iff`: [[Get]] gives the property of the last layer that has the key, and undefined exactly
    when no layer has it (component.props.order);
  * `keys_iff`, `FirstOcc`: `Object.keys` lists each key of the layers once, in the order of its first
    occurrence (component.props.order);
  * `spread_iff`, `spread_nullish`, `own_property`, `phas_value`: what a spread layer contributes
    (component.props.spread).

  Clause references: sec-component-props-layers, sec-stateproxyhas, component.props.order,
  component.props.spread.
-/
import SvelteReactivity.Pkg15Components04

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### Laws of sequencing -/

/-- Sequencing with an operation that only returns its argument. -/
theorem Prg.bind_ret_right {S α : Type} : ∀ p : Prg S α, p.bind .ret = p
  | .ret _ => rfl
  | .get _ k => by simp only [Prg.bind]; congr 1; funext v; exact Prg.bind_ret_right (k v)
  | .peek _ k => by simp only [Prg.bind]; congr 1; funext v; exact Prg.bind_ret_right (k v)
  | .set _ _ k => by simp only [Prg.bind]; congr 1; exact Prg.bind_ret_right k

/-- Sequencing is associative. -/
theorem Prg.bind_assoc {S α β γ : Type} (f : α → Prg S β) (g : β → Prg S γ) :
    ∀ p : Prg S α, (p.bind f).bind g = p.bind (fun a => (f a).bind g)
  | .ret _ => rfl
  | .get _ k => by simp only [Prg.bind]; congr 1; funext v; exact Prg.bind_assoc f g (k v)
  | .peek _ k => by simp only [Prg.bind]; congr 1; funext v; exact Prg.bind_assoc f g (k v)
  | .set _ _ k => by simp only [Prg.bind]; congr 1; exact Prg.bind_assoc f g k

theorem M_pure_bind {α β : Type} (a : α) (f : α → M P β) : M.bind (M.pure a) f = f a := rfl

theorem M_bind_pure {α : Type} (m : M P α) : M.bind m M.pure = m := by
  funext h
  unfold M.bind
  refine Eq.trans ?_ (Prg.bind_ret_right (m h))
  congr 1; funext r; cases r <;> rfl

theorem M_bind_assoc {α β γ : Type} (m : M P α) (f : α → M P β) (g : β → M P γ) :
    M.bind (M.bind m f) g = M.bind m (fun a => M.bind (f a) g) := by
  funext h
  unfold M.bind
  rw [Prg.bind_assoc]
  congr 1; funext r; cases r <;> rfl

/-! ### Runs -/

/-- The run of `m` from the values `σ` and the memory `h` returns `a` and leaves the values `σ'` and the
  memory `h'` (sec-reactivity-error-operations). -/
def To {α : Type} (eq : Nat → SV P → SV P → Bool) (m : M P α) (σ : Nat → SV P) (h : H P) (a : α)
    (σ' : Nat → SV P) (h' : H P) : Prop :=
  ((m h).exec eq σ).1 = .ok a h' ∧ ((m h).exec eq σ).2.2 = σ'

section runs
variable {eq : Nat → SV P → SV P → Bool} {σ σ' : Nat → SV P} {h h' : H P}

theorem To.pure_iff {α : Type} {a b : α} : To eq (M.pure a) σ h b σ' h' ↔ a = b ∧ σ = σ' ∧ h = h' := by
  simp only [To, M.pure, Prg.exec, Res.ok.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩

theorem To.bind_iff {α β : Type} {m : M P α} {f : α → M P β} {b : β} : To eq (M.bind m f) σ h b σ' h' ↔
    ∃ a σ1 h1, To eq m σ h a σ1 h1 ∧ To eq (f a) σ1 h1 b σ' h' := by
  unfold To M.bind
  rw [Prg.exec_bind]
  generalize (m h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | ok a h1 =>
    dsimp only
    constructor
    · intro hq; exact ⟨a, σ1, h1, ⟨rfl, rfl⟩, hq⟩
    · rintro ⟨a', σ2, h2, ⟨e1, e2⟩, hq⟩
      cases e1; subst e2; exact hq
  | err x h1 =>
    simp [Prg.exec]

/-- A run has one result. -/
theorem To.unique {α : Type} {m : M P α} {a b : α} {σ1 σ2 : Nat → SV P} {h1 h2 : H P}
    (x : To eq m σ h a σ1 h1) (y : To eq m σ h b σ2 h2) : a = b ∧ σ1 = σ2 ∧ h1 = h2 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [x1] at y1; cases y1
  exact ⟨rfl, x2.symm.trans y2, rfl⟩

end runs

/-! ### [[Get]] -/

section layers
variable (E : Env P) (eq : Nat → SV P → SV P → Bool)

/-- None of the layers `ls`, consulted in this order from `σ`, `h`, has the key (`σ'` and `h'` are the
  values and the memory after the last of them) (sec-component-props-layers). -/
inductive Lacks (k : PKey) : List (Entry P) → (Nat → SV P) → H P → (Nat → SV P) → H P → Prop
  | nil {σ h} : Lacks k [] σ h σ h
  | cons {l ls σ h σ1 h1 σ' h'} : To eq (lookup E l k) σ h none σ1 h1 → Lacks k ls σ1 h1 σ' h' →
      Lacks k (l :: ls) σ h σ' h'

theorem Lacks.append {k : PKey} {l1 l2 : List (Entry P)} {σ σ1 σ2 : Nat → SV P} {h h1 h2 : H P}
    (x : Lacks E eq k l1 σ h σ1 h1) (y : Lacks E eq k l2 σ1 h1 σ2 h2) : Lacks E eq k (l1 ++ l2) σ h σ2 h2 := by
  induction x with
  | nil => exact y
  | cons hx _ ih => exact .cons hx (ih y)

theorem getR_iff (k : PKey) : ∀ (ls : List (Entry P)) (σ : Nat → SV P) (h : H P) (v : XJ P) (σ' : Nat → SV P)
    (h' : H P), To eq (getR E ls k) σ h v σ' h' ↔
      (∃ A l B σ1 h1, ls = A ++ l :: B ∧ Lacks E eq k A σ h σ1 h1 ∧ To eq (lookup E l k) σ1 h1 (some v) σ' h') ∨
      (v = .undef ∧ Lacks E eq k ls σ h σ' h')
  | [], σ, h, v, σ', h' => by
    unfold getR
    rw [To.pure_iff]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact Or.inr ⟨rfl, .nil⟩
    · rintro (⟨A, l, B, _, _, hl, _⟩ | ⟨rfl, hl⟩)
      · simp at hl
      · cases hl; exact ⟨rfl, rfl, rfl⟩
  | l :: ls, σ, h, v, σ', h' => by
    unfold getR
    rw [To.bind_iff]
    constructor
    · rintro ⟨r, σ1, h1, hl, hr⟩
      cases r with
      | some w =>
        obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hr
        exact Or.inl ⟨[], l, ls, σ, h, rfl, .nil, hl⟩
      | none =>
        rcases (getR_iff k ls σ1 h1 v σ' h').mp hr with ⟨A, x, B, σ2, h2, rfl, ha, hx⟩ | ⟨rfl, ha⟩
        · exact Or.inl ⟨l :: A, x, B, σ2, h2, rfl, .cons hl ha, hx⟩
        · exact Or.inr ⟨rfl, .cons hl ha⟩
    · rintro (⟨A, x, B, σ2, h2, hls, ha, hx⟩ | ⟨rfl, ha⟩)
      · cases ha with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hls
          obtain ⟨rfl, rfl⟩ := hls
          exact ⟨some v, σ', h', hx, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩
        | cons hl ha =>
          simp only [List.cons_append, List.cons.injEq] at hls
          obtain ⟨rfl, rfl⟩ := hls
          exact ⟨none, _, _, hl, (getR_iff k _ _ _ v σ' h').mpr (Or.inl ⟨_, x, B, σ2, h2, rfl, ha, hx⟩)⟩
      · cases ha with
        | cons hl ha =>
          exact ⟨none, _, _, hl, (getR_iff k ls _ _ .undef σ' h').mpr (Or.inr ⟨rfl, ha⟩)⟩

/-- **The last layer that has the key wins (component.props.order).** A read of the prop `k` returns `v`
  exactly when either a layer `l` has the key with the value `v` and none of the layers after it in
  source order (`B`) has the key, or `v` is undefined and no layer has the key. The layers before `l`
  are not consulted. -/
theorem get_iff (L : List (Entry P)) (k : PKey) (σ : Nat → SV P) (h : H P) (v : XJ P) (σ' : Nat → SV P)
    (h' : H P) : To eq (propsGet E L k) σ h v σ' h' ↔
      (∃ A l B σ1 h1, L = A ++ l :: B ∧ Lacks E eq k B.reverse σ h σ1 h1 ∧
        To eq (lookup E l k) σ1 h1 (some v) σ' h') ∨
      (v = .undef ∧ Lacks E eq k L.reverse σ h σ' h') := by
  unfold propsGet
  rw [getR_iff]
  constructor
  · rintro (⟨A, l, B, σ1, h1, hl, ha, hx⟩ | hn)
    · refine Or.inl ⟨B.reverse, l, A.reverse, σ1, h1, ?_, by simpa using ha, hx⟩
      have := congrArg List.reverse hl
      simpa using this
    · exact Or.inr hn
  · rintro (⟨A, l, B, σ1, h1, rfl, ha, hx⟩ | hn)
    · exact Or.inl ⟨B.reverse, l, A.reverse, σ1, h1, by simp, ha, hx⟩
    · exact Or.inr hn

/-- The definition of an attribute has its key, with the value that its getter gives. -/
theorem prop_some (k : PKey) (d : PDef P) (σ σ' : Nat → SV P) (h h' : H P) (r : Option (XJ P)) :
    To eq (lookup E (.prop k d) k) σ h r σ' h' ↔ ∃ v, r = some v ∧ To eq d.get σ h v σ' h' := by
  have hl : lookup E (.prop k d) k = M.bind d.get (fun v => M.pure (some v)) := by simp [lookup]
  rw [hl, To.bind_iff]
  constructor
  · rintro ⟨v, σ1, h1, h2, h3⟩
    obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp h3
    exact ⟨v, rfl, h2⟩
  · rintro ⟨v, rfl, h2⟩
    exact ⟨v, σ', h', h2, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩

/-- A definition of another name does not have the key and reads nothing. -/
theorem prop_none {k k' : PKey} (hk : k' ≠ k) (d : PDef P) : lookup E (.prop k' d) k = M.pure none := by
  simp [lookup, hk]

/-- **What a spread layer contributes to a read (component.props.spread).** The expression gives a value
  `x` at the read; the layer has the key exactly when `x` has it then, and the value is that of the
  property of `x` at this read. -/
theorem spread_iff (o : M P (XJ P)) (k : PKey) (σ σ' : Nat → SV P) (h h' : H P) (r : Option (XJ P)) :
    To eq (lookup E (.spread o) k) σ h r σ' h' ↔ ∃ x σ1 h1, To eq o σ h x σ1 h1 ∧
      ((r = none ∧ To eq (vHas E x k) σ1 h1 false σ' h') ∨
       (∃ v σ2 h2, r = some v ∧ To eq (vHas E x k) σ1 h1 true σ2 h2 ∧ To eq (vGet E x k) σ2 h2 v σ' h')) := by
  unfold lookup
  rw [To.bind_iff]
  constructor
  · rintro ⟨x, σ1, h1, hx, hb⟩
    refine ⟨x, σ1, h1, hx, ?_⟩
    obtain ⟨b, σ2, h2, hb1, hb2⟩ := To.bind_iff.mp hb
    cases b with
    | false =>
      obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hb2
      exact Or.inl ⟨rfl, hb1⟩
    | true =>
      obtain ⟨v, σ3, h3, hv, hp⟩ := To.bind_iff.mp hb2
      obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
      exact Or.inr ⟨v, σ2, h2, rfl, hb1, hv⟩
  · rintro ⟨x, σ1, h1, hx, ⟨rfl, hb⟩ | ⟨v, σ2, h2, rfl, hb, hv⟩⟩
    · exact ⟨x, σ1, h1, hx, To.bind_iff.mpr ⟨false, σ', h', hb, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩
    · exact ⟨x, σ1, h1, hx, To.bind_iff.mpr ⟨true, σ2, h2, hb,
        To.bind_iff.mpr ⟨v, σ', h', hv, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩⟩

/-- A value that is not an object (sec-component-props-layers). -/
def NotObject : XJ P → Prop
  | .undef => True
  | .prim _ => True
  | _ => False

omit [DecidableEq P] in
theorem nullish_notObject (I : Host P) (x : XJ P) (hx : I.nullish x = true) : NotObject x := by
  cases x <;> simp_all [Host.nullish, NotObject]

/-- **Null and undefined contribute nothing (component.props.spread).** A spread layer whose expression
  gives null or undefined (or any value that is not an object) has no key, whatever the key, and
  `Object.keys` lists no key of it; the layer does nothing but evaluate its expression. -/
theorem spread_nullish (o : M P (XJ P)) (σ σ1 : Nat → SV P) (h h1 : H P) (x : XJ P) (hx : NotObject x)
    (ho : To eq o σ h x σ1 h1) :
    (∀ k, To eq (lookup E (.spread o) k) σ h none σ1 h1) ∧ (∀ k, To eq (hasE E (.spread o) k) σ h false σ1 h1) ∧
      To eq (keysE E (.spread o)) σ h [] σ1 h1 := by
  have hh : ∀ k, vHas E x k = (M.pure false : M P Bool) := by
    intro k; funext m; cases x <;> simp_all [NotObject, vHas, proxyOf, tHas]
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · exact (spread_iff E eq o k σ σ1 h h1 none).mpr ⟨x, σ1, h1, ho, Or.inl ⟨rfl, by
      rw [hh]; exact To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩
  · unfold hasE
    exact To.bind_iff.mpr ⟨x, σ1, h1, ho, by rw [hh]; exact To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  · unfold keysE
    refine To.bind_iff.mpr ⟨x, σ1, h1, ho, ?_⟩
    have : ((vKeys E x : M P (List PKey)) h1) = .ret (.ok [] h1) := by
      cases x <;> simp_all [NotObject, vKeys, vOwnKeys, proxyOf, tKeys, M.bind, Prg.bind, M.pure, vKeys.go]
    unfold To; rw [this]; exact ⟨rfl, rfl⟩

/-! ### The objects that a spread attribute gives -/

/-- An object that is not a state proxy (nor a user Proxy over one) (sec-component-props-layers). -/
def Ordinary (x : XJ P) : Prop := proxyOf E x = none

/-- **An own property of an ordinary object is a prop (component.props.spread).** For an object that is
  not reactive, the layer has every own key of the object as it is at the read, and the value is that of
  the property then: the value of a data property, or what the accessor returns when this read calls
  it. For a data property nothing is recorded: the read performs no Get. -/
theorem own_property (hT : TLaws E.T) (x : XJ P) (hx : Ordinary E x) (k : PKey) (h : H P) (d : Desc P)
    (hd : tGop E h.objs x k = some d) :
    vHas E x k h = .ret (.ok true h) ∧
      vGet E x k h = (match d with
        | .data v _ _ _ => .ret (.ok v h)
        | .acc (some f) _ _ _ => E.fns f x [] h
        | .acc none _ _ _ => .ret (.ok .undef h)) := by
  have hp : proxyOf E x = none := hx
  have hh := tHas_of_gop E hT h x k d hd
  constructor
  · simp [vHas, hp, hh, M.pure]
  · cases x with
    | ext a =>
      simp only [vGet, hp, tGet, hd]
      cases d with
      | data => rfl
      | acc g s e c => cases g <;> rfl
    | ho i =>
      simp only [vGet, hp, tGet, hd]
      cases d with
      | data => rfl
      | acc g s e c => cases g <;> rfl
    | _ => simp [tGop] at hd

/-- A key that an ordinary object does not have, own or inherited, is no prop of the layer. -/
theorem absent_property (x : XJ P) (hx : Ordinary E x) (k : PKey) (h : H P) (hk : tHas E h.objs x k = false) :
    vHas E x k h = .ret (.ok false h) := by
  have hp : proxyOf E x = none := hx
  simp [vHas, hp, hk, M.pure]

/-- Whether the state proxy with the record `r` has the key now (sec-stateproxyhas): the source of the
  key holds a value, or there is no source yet and the target has the key. -/
def present (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) : Bool :=
  match srcOf r.sources k with
  | some s => decide (M.resolve h s (σ s) ≠ .missing)
  | none => tHas E h.objs r.target k

/-- CreateStateProxy only extends the memory: it reads and writes no source (sec-createstateproxy). -/
theorem proxifyO_ret (own : Bool) (v : XJ P) (h : H P) : ∃ w h', proxifyO E own v h = .ret (.ok w h') := by
  unfold proxifyO
  split
  · exact ⟨v, h, rfl⟩
  · have key : ∀ arr, ∃ w h', mkProxyO E own v arr h = .ret (.ok w h') := by
      intro arr
      cases arr <;>
      · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure_eq, M.pure,
          Bool.false_eq_true, ite_false, ite_true, M.pureStd_app]
        exact ⟨_, _, rfl⟩
    split
    · exact key false
    · exact key true
    · exact ⟨v, h, rfl⟩

/-- The value of a new property source (step 4.a of sec-stateproxyget): the marker `~missing~` for a key
  that the target does not have, a JavaScript value for a tracked own property. -/
theorem initial_ret (born : Nat) (t : XJ P) (k : PKey) (has : Bool) (h : H P)
    (hc : has = false ∨ tracked E h.objs t k = true) : ∃ w h', initial E born t k has h = .ret (.ok w h') ∧
      (has = true ↔ w ≠ .missing) := by
  unfold initial
  cases has with
  | false => exact ⟨.missing, h, rfl, by simp⟩
  | true =>
    have htr := hc.resolve_left (by simp)
    unfold tracked at htr
    cases hd : tGop E h.objs t k with
    | none => simp [hd] at htr
    | some d =>
      cases d with
      | acc => simp [hd] at htr
      | data v w e c =>
        obtain ⟨x, h', hx⟩ := proxifyO_ret E (ownAs h born) v h
        refine ⟨.js x, h', ?_, by simp⟩
        simp [M.bind, tGet, hd, M.pure, Prg.bind, hx]

/-- **When a state proxy has a key (component.props.spread).** The operator `in` on a state proxy tells
  whether the proxy has the key at that moment (`present`): a key that was added has a source with a
  value, a deleted key has a source with `~missing~`, and a key that nothing has read or written is
  that of the target. It changes the value of no source. -/
theorem phas_value (hE : EnvFresh E) (i : Nat) (r : PR P) (k : PKey) (h : H P) (σ : Nat → SV P) (hf : Fresh h σ)
    (hr : prxAt h i = some r) :
    ∃ h', To eq (phas E i k) σ h (present E h σ r k) σ h' := by
  have hgs : ∀ (s : Nat) (h1 : H P) (has : Bool),
      To eq (M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))) σ h1
        (if M.resolve h1 s (σ s) = .missing then false else has) σ h1 := by
    intro s h1 has
    unfold To M.bind M.getS
    split <;> simp [Prg.bind, Prg.exec, M.pure]
  cases hs : srcOf r.sources k with
  | some s =>
    refine ⟨h, ?_⟩
    have := hgs s h (decide (M.resolve h s (σ s) ≠ .missing) || tHas E h.objs r.target k)
    unfold To at this ⊢
    simp only [phas, hr, hs, M.bind, M.peekS, Prg.bind, Prg.exec, M.pure, Option.isSome_some, Bool.true_or,
      ite_true] at this ⊢
    refine ⟨this.1.trans ?_, this.2⟩
    simp only [present, hs]
    by_cases hm : M.resolve h s (σ s) = .missing <;> simp [hm]
  | none =>
    by_cases hc : (inReaction h && (!(tHas E h.objs r.target k) || tracked E h.objs r.target k)) = true
    · obtain ⟨w, h1, hw, hwm⟩ := initial_ret E r.born r.target k (tHas E h.objs r.target k) h (by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc; exact hc.2)
      have hf1 : Fresh h1 σ := by
        have := (fresh_initial hE r.born r.target k (tHas E h.objs r.target k)).app (eq := eq) hf
        rw [hw] at this; exact this
      obtain ⟨n1, n2, n3⟩ := hf1.next
      obtain ⟨h2, hc2, hres⟩ : ∃ h2, createProp i k w h1 = .ret (.ok h1.nsrc h2) ∧
          h2.inits = h1.inits ++ [(h1.nsrc, w)] := by
        unfold createProp M.bind M.newSrc addSource
        simp only [Prg.bind]
        split <;> exact ⟨_, rfl, rfl⟩
      refine ⟨h2, ?_⟩
      have := hgs h1.nsrc h2 (tHas E h.objs r.target k)
      have hv : M.resolve h2 h1.nsrc (σ h1.nsrc) = w := by
        rw [n1]; simp only [M.resolve, hres]; exact initOf_append_fresh _ _ _ n2
      rw [hv] at this
      unfold To at this ⊢
      have he : (if w = SV.missing then false else tHas E h.objs r.target k) = present E h σ r k := by
        simp only [present, hs]
        cases ht : tHas E h.objs r.target k
        · simp
        · rw [ht] at hwm; simp [hwm.mp rfl]
      rw [he] at this
      simp only [phas, hr, hs, M.bind, Prg.bind, M.pure, Option.isSome_none, Bool.false_or, hc, ite_true, hw, hc2]
        at this ⊢
      exact this
    · refine ⟨h, ?_⟩
      unfold To
      simp only [phas, hr, hs, M.bind, Prg.bind, M.pure, Option.isSome_none, Bool.false_or, hc, ite_false,
        Prg.exec, present, Bool.false_eq_true]
      exact ⟨trivial, trivial⟩

end layers

/-! ### `Object.keys` -/

/-- `ks` lists each key of `all` once, in the order of its first occurrence (component.props.order):
  no repetition, the same keys, and before each key exactly the keys that occur before its first
  occurrence. -/
structure FirstOcc (ks all : List PKey) : Prop where
  nodup : ks.Nodup
  mem : ∀ k, k ∈ ks ↔ k ∈ all
  order : ∀ pre k post, all = pre ++ k :: post → k ∉ pre →
    ∃ ks1 ks2, ks = ks1 ++ k :: ks2 ∧ ∀ x, x ∈ ks1 ↔ x ∈ pre

theorem addNew_append : ∀ (l1 l2 acc : List PKey), addNew acc (l1 ++ l2) = addNew (addNew acc l1) l2
  | [], _, _ => rfl
  | k :: l1, l2, acc => by simp only [List.cons_append, addNew]; exact addNew_append l1 l2 _

theorem addNew_prefix : ∀ (l acc : List PKey), ∃ t, addNew acc l = acc ++ t
  | [], acc => ⟨[], by simp [addNew]⟩
  | k :: l, acc => by
    unfold addNew
    split
    · exact addNew_prefix l acc
    · obtain ⟨t, ht⟩ := addNew_prefix l (acc ++ [k])
      exact ⟨k :: t, by rw [ht]; simp⟩

theorem addNew_mem : ∀ (l acc : List PKey) (x : PKey), x ∈ addNew acc l ↔ x ∈ acc ∨ x ∈ l
  | [], acc, x => by simp [addNew]
  | k :: l, acc, x => by
    unfold addNew
    rw [addNew_mem l]
    split
    · rename_i hk
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hk
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

theorem addNew_nodup : ∀ (l acc : List PKey), acc.Nodup → (addNew acc l).Nodup
  | [], _, h => h
  | k :: l, acc, h => by
    unfold addNew
    apply addNew_nodup
    split
    · exact h
    · rename_i hk
      rw [List.nodup_append]
      exact ⟨h, by simp, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; intro hab; subst hab; exact hk ha⟩

theorem addNew_firstOcc (all : List PKey) : FirstOcc (addNew [] all) all := by
  refine ⟨addNew_nodup _ _ List.nodup_nil, fun k => by simp [addNew_mem], ?_⟩
  rintro pre k post rfl hk
  have hk' : k ∉ addNew [] pre := by simp [addNew_mem, hk]
  rw [addNew_append]
  obtain ⟨t, ht⟩ := addNew_prefix post (addNew [] pre ++ [k])
  refine ⟨addNew [] pre, t, ?_, fun x => by simp [addNew_mem]⟩
  show addNew (if k ∈ addNew [] pre then addNew [] pre else addNew [] pre ++ [k]) post = _
  rw [ite_eq_right hk', ht]; simp

/-- The description determines the list. -/
theorem FirstOcc.unique : ∀ {ks ks' all : List PKey}, FirstOcc ks all → FirstOcc ks' all → ks = ks' := by
  suffices h : ∀ (n : Nat) (pre post ks ks' all : List PKey), post.length = n → all = pre ++ post →
      FirstOcc ks all → FirstOcc ks' all → (∃ a b b', ks = a ++ b ∧ ks' = a ++ b' ∧ ∀ x, x ∈ a ↔ x ∈ pre) →
      ks = ks' by
    intro ks ks' all h1 h2
    exact h _ [] all ks ks' all rfl rfl h1 h2 ⟨[], ks, ks', rfl, rfl, by simp⟩
  intro n
  induction n with
  | zero =>
    intro pre post ks ks' all hl hall h1 h2 ⟨a, b, b', e1, e2, ha⟩
    obtain rfl := List.length_eq_zero_iff.mp hl
    simp only [List.append_nil] at hall
    have hb : ∀ (ks b : List PKey), FirstOcc ks all → ks = a ++ b → b = [] := by
      intro ks b h e
      cases b with
      | nil => rfl
      | cons x b =>
        have hx : x ∈ a := (ha x).mpr (hall ▸ (h.mem x).mp (by rw [e]; simp))
        have := h.nodup
        rw [e, List.nodup_append] at this
        exact absurd rfl (this.2.2 x hx x (by simp))
    rw [e1, e2, hb ks b h1 e1, hb ks' b' h2 e2]
  | succ n ih =>
    intro pre post ks ks' all hl hall h1 h2 ⟨a, b, b', e1, e2, ha⟩
    cases post with
    | nil => simp at hl
    | cons k post =>
      have hl' : post.length = n := by simpa using hl
      have hall' : all = (pre ++ [k]) ++ post := by rw [hall]; simp
      by_cases hk : k ∈ pre
      · refine ih (pre ++ [k]) post ks ks' all hl' hall' h1 h2 ⟨a, b, b', e1, e2, fun x => ?_⟩
        rw [ha]
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨Or.inl, fun h => h.elim id (fun h => h ▸ hk)⟩
      · have split : ∀ (ks b : List PKey), FirstOcc ks all → ks = a ++ b → ∃ c, ks = (a ++ [k]) ++ c := by
          intro ks b h e
          obtain ⟨k1, k2, e3, hm⟩ := h.order pre k post hall hk
          have : k1 = a := by
            rcases List.append_eq_append_iff.mp (e3.symm.trans e) with ⟨c, h3, h4⟩ | ⟨c, h3, h4⟩
            · cases c with
              | nil => simpa using h3.symm
              | cons y c =>
                have hy : y ∈ k1 := (hm y).mpr ((ha y).mp (by rw [h3]; simp))
                have := h.nodup
                have hks : ks = k1 ++ (y :: c) ++ b := by rw [e, h3]
                rw [hks, List.append_assoc, List.nodup_append] at this
                exact absurd rfl (this.2.2 y hy y (by simp))
            · cases c with
              | nil => simpa using h3
              | cons y c =>
                have hy : y ∈ a := (ha y).mpr ((hm y).mp (by rw [h3]; simp))
                have := h.nodup
                have hks : ks = a ++ (y :: c) ++ (k :: k2) := by rw [e3, h3]
                rw [hks, List.append_assoc, List.nodup_append] at this
                exact absurd rfl (this.2.2 y hy y (by simp))
          exact ⟨k2, by rw [e3, this]; simp⟩
        obtain ⟨c, hc⟩ := split ks b h1 e1
        obtain ⟨c', hc'⟩ := split ks' b' h2 e2
        exact ih (pre ++ [k]) post ks ks' all hl' hall' h1 h2 ⟨a ++ [k], c, c', hc, hc', fun x => by
          simp [ha]⟩

section keys
variable (E : Env P) (eq : Nat → SV P → SV P → Bool)

/-- The layers, from the first to the last, have the String keys `kss` (one list per layer) (sec-component-props-layers). -/
inductive KeysOf : List (Entry P) → List (List PKey) → (Nat → SV P) → H P → (Nat → SV P) → H P → Prop
  | nil {σ h} : KeysOf [] [] σ h σ h
  | cons {l ls ks kss σ h σ1 h1 σ' h'} : To eq (keysE E l) σ h ks σ1 h1 → KeysOf ls kss σ1 h1 σ' h' →
      KeysOf (l :: ls) (ks :: kss) σ h σ' h'

theorem keysAll_iff : ∀ (L : List (Entry P)) (σ : Nat → SV P) (h : H P) (ks : List PKey) (σ' : Nat → SV P) (h' : H P),
    To eq (keysAll E L) σ h ks σ' h' ↔ ∃ kss, ks = kss.flatten ∧ KeysOf E eq L kss σ h σ' h'
  | [], σ, h, ks, σ', h' => by
    unfold keysAll
    rw [To.pure_iff]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨[], rfl, .nil⟩
    · rintro ⟨kss, rfl, hk⟩; cases hk; exact ⟨rfl, rfl, rfl⟩
  | l :: L, σ, h, ks, σ', h' => by
    unfold keysAll
    rw [To.bind_iff]
    constructor
    · rintro ⟨a, σ1, h1, ha, hb⟩
      obtain ⟨b, σ2, h2, hb2, hp⟩ := To.bind_iff.mp hb
      obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
      obtain ⟨kss, rfl, hk⟩ := (keysAll_iff L _ _ _ _ _).mp hb2
      exact ⟨a :: kss, rfl, .cons ha hk⟩
    · rintro ⟨kss, rfl, hk⟩
      cases hk with
      | @cons _ _ a kss _ _ σ1 h1 _ _ ha hk =>
        exact ⟨a, σ1, h1, ha, To.bind_iff.mpr ⟨kss.flatten, σ', h', (keysAll_iff L _ _ _ _ _).mpr ⟨kss, rfl, hk⟩,
          To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩

/-- **`Object.keys` lists each name once, in the order of its first occurrence (component.props.order).**
  `Object.keys` of the props object returns `ks` exactly when the layers have some lists of keys, from
  the first layer to the last, and `ks` is the list of `FirstOcc` for their concatenation. -/
theorem keys_iff (L : List (Entry P)) (σ : Nat → SV P) (h : H P) (ks : List PKey) (σ' : Nat → SV P) (h' : H P) :
    To eq (propsKeys E L) σ h ks σ' h' ↔ ∃ kss, KeysOf E eq L kss σ h σ' h' ∧ FirstOcc ks kss.flatten := by
  unfold propsKeys
  rw [To.bind_iff]
  constructor
  · rintro ⟨all, σ1, h1, ha, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
    obtain ⟨kss, rfl, hk⟩ := (keysAll_iff E eq L _ _ _ _ _).mp ha
    exact ⟨kss, hk, addNew_firstOcc _⟩
  · rintro ⟨kss, hk, ho⟩
    exact ⟨kss.flatten, σ', h', (keysAll_iff E eq L _ _ _ _ _).mpr ⟨kss, rfl, hk⟩,
      To.pure_iff.mpr ⟨(addNew_firstOcc _).unique ho, rfl, rfl⟩⟩

end keys

end SvelteReactivity.Pkg15Components04
