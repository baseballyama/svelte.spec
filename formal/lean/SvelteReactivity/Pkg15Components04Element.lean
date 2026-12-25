/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the statements about a
  component element as it is written, which connect the start tag to the theorems about layers.

  * `created_layers`, `element_split`: the props object of an element has one layer per attribute and
    spread attribute, in source order, then the bindings, then the content (component.props.order,
    component.props.spread). With `get_iff` and `keys_iff` this gives the precedence and the order of the
    keys of the attributes and spread attributes of the element.
  * `prop_key`, `bind_export_key`: `Object.keys` lists the key of every definition.
  * `own_keys`, `spread_own_keys`: the keys that a spread of an object that is not reactive contributes:
    its own enumerable String-keyed properties, and no other (component.props.spread).
  * `OnceSound`, `attribute_state_live`, `spread_layer`: an attribute whose value depends on reactive state
    is not evaluated once, when the implementation evaluates once only what does not depend on it
    (Annex E); so `attribute_prop` holds of it (component.props.live).
  * `padd_key_version`, `pdelete_version`, `mount_keys_live`: adding and removing a property, whether a read
    or an assignment has given its key a source or not, change what `Object.keys` depends on
    (component.props.spread, component.mount.props).

  Clause references: sec-component-props-layers, sec-createcomponentprops, sec-attributepropdefinition,
  sec-stateproxyset, sec-stateproxydelete, sec-stateproxyownkeys, sec-mount.
-/
import SvelteReactivity.Pkg15Components04Live

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt
open SvelteCore (AttrItem Attribute Directive)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### The layers of an element -/

/-- The operation `o` of a layer computes `m`: it is `m`, evaluated again at each read; or, if `m` is
  evaluated once, it returns the value that `m` gave in a run at the creation of the props object
  (sec-attributepropdefinition, Annex E). -/
def Computes (eq : Nat → SV P → SV P → Bool) (once : Bool) (m o : M P (XJ P)) : Prop :=
  (once = false ∧ o = m) ∨ (once = true ∧ ∃ v σ h σ' h', To eq m σ h v σ' h' ∧ o = M.pure v)

/-- The layer that one item of a start tag gives, if it gives one (step 2 of sec-createcomponentprops). -/
inductive Made (I : Host P) (eq : Nat → SV P → SV P → Bool) : AttrItem → List (Entry P) → Prop
  | custom (a : Attribute) : isCustom a.name = true → Made I eq (.attribute a) []
  | attribute (a : Attribute) (o : M P (XJ P)) : isCustom a.name = false →
      Computes eq (attrOnce I a.value) (attrVal I a.value) o → Made I eq (.attribute a) [.prop (keyOf a.name) ⟨o, none⟩]
  | spread (e : SvelteCore.Js) (sp : SvelteCore.Span) (o : M P (XJ P)) : Computes eq (I.once e) (I.ev e) o →
      Made I eq (.spread e sp) [.spread o]
  | attach (e : SvelteCore.Js) (sp : SvelteCore.Span) (o : M P (XJ P)) : Computes eq (I.once e) (I.ev e) o →
      Made I eq (.attach e sp) [.prop (.sym (I.att e)) ⟨o, none⟩]
  | directive (d : Directive) : Made I eq (.directive d) []

/-- The layers of the items, one item after the other in source order (sec-createcomponentprops). -/
inductive MadeAll (I : Host P) (eq : Nat → SV P → SV P → Bool) : List AttrItem → List (Entry P) → Prop
  | nil : MadeAll I eq [] []
  | cons {i is l L} : Made I eq i l → MadeAll I eq is L → MadeAll I eq (i :: is) (l ++ L)

theorem defer_made {eq : Nat → SV P → SV P → Bool} {once : Bool} {m o : M P (XJ P)} {σ σ' : Nat → SV P} {h h' : H P}
    (hd : To eq (defer once m) σ h o σ' h') : Computes eq once m o := by
  cases once with
  | false =>
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hd
    exact Or.inl ⟨rfl, rfl⟩
  | true =>
    obtain ⟨v, σ1, h1, hv, hp⟩ := To.bind_iff.mp hd
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    exact Or.inr ⟨rfl, v, _, _, _, _, hv, rfl⟩

theorem itemEntry_made (I : Host P) {eq : Nat → SV P → SV P → Bool} (i : AttrItem) {l : List (Entry P)}
    {σ σ' : Nat → SV P} {h h' : H P} (hd : To eq (itemEntry I i) σ h l σ' h') : Made I eq i l := by
  cases i with
  | «attribute» a =>
    change To eq (if isCustom a.name = true then M.pure [] else _) σ h l σ' h' at hd
    split at hd
    · rename_i hc
      obtain ⟨rfl, _⟩ := To.pure_iff.mp hd
      exact .custom a hc
    · rename_i hc
      obtain ⟨o, _, _, ho, hp⟩ := To.bind_iff.mp hd
      obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
      exact .attribute a o (by simpa using hc) (defer_made ho)
  | spread e sp =>
    obtain ⟨o, _, _, ho, hp⟩ := To.bind_iff.mp hd
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    exact .spread e sp o (defer_made ho)
  | attach e sp =>
    obtain ⟨o, _, _, ho, hp⟩ := To.bind_iff.mp hd
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    exact .attach e sp o (defer_made ho)
  | directive d =>
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hd
    exact .directive d

theorem itemEntries_made (I : Host P) {eq : Nat → SV P → SV P → Bool} : ∀ (items : List AttrItem) {L : List (Entry P)}
    {σ σ' : Nat → SV P} {h h' : H P}, To eq (itemEntries I items) σ h L σ' h' → MadeAll I eq items L
  | [], L, _, _, _, _, hd => by
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hd
    exact .nil
  | i :: is, L, _, _, _, _, hd => by
    obtain ⟨l, _, _, hl, hr⟩ := To.bind_iff.mp hd
    obtain ⟨M, _, _, hM, hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    exact .cons (itemEntry_made I i hl) (itemEntries_made I is hM)

/-- **The attributes and spread attributes of an element are applied in source order
  (component.props.order).** The layers of the props object are those of the items of the start tag, one
  item after the other, then the bindings, then the content. -/
theorem created_layers (I : Host P) {eq : Nat → SV P → SV P → Bool} (items : List AttrItem) (content L : List (Entry P))
    {σ σ' : Nat → SV P} {h h' : H P} (hc : To eq (createProps I items content) σ h L σ' h') :
    ∃ L0, L = L0 ++ items.filterMap (bindEntry I) ++ content ∧ MadeAll I eq items L0 := by
  obtain ⟨L0, _, _, h0, hp⟩ := To.bind_iff.mp hc
  obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
  exact ⟨L0, rfl, itemEntries_made I items h0⟩

theorem MadeAll.split {I : Host P} {eq : Nat → SV P → SV P → Bool} : ∀ {pre post : List AttrItem} {i : AttrItem}
    {L : List (Entry P)}, MadeAll I eq (pre ++ i :: post) L →
      ∃ A l B, L = A ++ l ++ B ∧ MadeAll I eq pre A ∧ Made I eq i l ∧ MadeAll I eq post B
  | [], _, _, _, h => by
    cases h with
    | cons h1 h2 => exact ⟨[], _, _, rfl, .nil, h1, h2⟩
  | _ :: pre, _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨A, l, B, rfl, a1, a2, a3⟩ := MadeAll.split (pre := pre) h2
      exact ⟨_ ++ A, l, B, by simp [List.append_assoc], .cons h1 a1, a2, a3⟩

/-- The position of one item: the layers of the items before it come before its layer, and those of the
  items after it, the bindings and the content after it (`get_iff` then tells which one gives a prop, and
  `keys_iff` the order of the keys) (component.props.order). -/
theorem element_split (I : Host P) {eq : Nat → SV P → SV P → Bool} (pre post : List AttrItem) (i : AttrItem)
    (content L : List (Entry P)) {σ σ' : Nat → SV P} {h h' : H P}
    (hc : To eq (createProps I (pre ++ i :: post) content) σ h L σ' h') :
    ∃ A l B, L = A ++ l ++ (B ++ (pre ++ i :: post).filterMap (bindEntry I) ++ content) ∧
      MadeAll I eq pre A ∧ Made I eq i l ∧ MadeAll I eq post B := by
  obtain ⟨L0, rfl, hm⟩ := created_layers I _ content L hc
  obtain ⟨A, l, B, rfl, h1, h2, h3⟩ := hm.split
  exact ⟨A, l, B, by simp [List.append_assoc], h1, h2, h3⟩

/-- **A spread attribute is one spread layer at its place in the start tag (component.props.spread):** the
  layer gives the value of the expression at each read, or, if the expression is evaluated once, the
  value that this evaluation gave; the properties of the value are not part of the layer. -/
theorem spread_layer (I : Host P) {eq : Nat → SV P → SV P → Bool} (pre post : List AttrItem) (e : SvelteCore.Js)
    (sp : SvelteCore.Span) (content L : List (Entry P)) {σ σ' : Nat → SV P} {h h' : H P}
    (hc : To eq (createProps I (pre ++ .spread e sp :: post) content) σ h L σ' h') :
    ∃ A B o, L = A ++ .spread o :: B ∧ MadeAll I eq pre A ∧ Computes eq (I.once e) (I.ev e) o := by
  obtain ⟨A, l, B, rfl, h1, h2, _⟩ := element_split I pre post _ content L hc
  cases h2 with
  | spread _ _ o ho => exact ⟨A, _, o, by simp [List.append_assoc]; rfl, h1, ho⟩

/-! ### Keys -/

/-- `Object.keys` lists the key of every definition (component.props.order). -/
theorem prop_key (E : Env P) {eq : Nat → SV P → SV P → Bool} {L : List (Entry P)} {k : PKey} {d : PDef P}
    (hk : k.isStr = true) (hm : Entry.prop k d ∈ L) {σ σ' : Nat → SV P} {h h' : H P} {ks : List PKey}
    (hr : To eq (propsKeys E L) σ h ks σ' h') : k ∈ ks := by
  obtain ⟨kss, hks, ho⟩ := (keys_iff E eq _ _ _ _ _ _).mp hr
  rw [ho.mem]
  clear ho hr
  induction hks with
  | nil => simp at hm
  | cons hl _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · unfold keysE at hl
      obtain ⟨rfl, _⟩ := To.pure_iff.mp hl
      simp [hk]
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (ih hm)

/-- **A binding with the name of an instance export is a prop of the props object (component.bind.export):**
  `Object.keys` lists its name. -/
theorem bind_export_key (E : Env P) (I : Host P) (pre post : List AttrItem) (d : Directive) (content : List (Entry P))
    (hk : d.kind = .bind) (ht : d.name ≠ "this") {eq : Nat → SV P → SV P → Bool} {σ σ' σ1 σ2 : Nat → SV P}
    {h h' h1 h2 : H P} {L : List (Entry P)}
    (hc : To eq (createProps I (pre ++ .directive d :: post) content) σ h L σ' h') {ks : List PKey}
    (hr : To eq (propsKeys E L) σ1 h1 ks σ2 h2) : keyOf d.name ∈ ks := by
  obtain ⟨L0, rfl, _⟩ := created_layers I _ content L hc
  refine prop_key E (d := ⟨I.bget (bindExpr d), some (I.bset (bindExpr d))⟩) (keyOf_isStr _) ?_ hr
  simp [bindEntry, hk, ht]

/-- Whether a property is enumerable (ECMA-262 6.1.7.1) (sec-component-props-layers). -/
def enumerable : Desc P → Bool
  | .data _ _ e _ => e
  | .acc _ _ e _ => e

/-- `Object.keys` lists this key of an object with the own properties `gop` (sec-component-props-layers). -/
def listed (gop : PKey → Option (Desc P)) (k : PKey) : Bool := k.isStr && (gop k).any enumerable

/-- **The keys of an object that is not reactive (component.props.spread):** `Object.keys` gives the own keys
  that are Strings and enumerable, in the order of [[OwnPropertyKeys]], and reads nothing. -/
theorem own_keys (E : Env P) (x : XJ P) (hx : Ordinary E x) (h : H P) :
    vKeys E x h = .ret (.ok ((tKeys E h.objs x).filter (listed (tGop E h.objs x))) h) := by
  have hp : proxyOf E x = none := hx
  have hgo : ∀ ks : List PKey, vKeys.go E x ks h = .ret (.ok (ks.filter (listed (tGop E h.objs x))) h) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      unfold vKeys.go
      by_cases hk : k.isStr = true
      · have hg : vGop E x k h = .ret (.ok (tGop E h.objs x k) h) := by simp [vGop, hp, M.pure]
        simp only [hk, ite_true, M.bind_eq, M.pure_eq]
        rw [bind_ok hg, bind_ok ih]
        cases hd : tGop E h.objs x k with
        | none => simp [listed, hk, hd, M.pure]
        | some d => cases d with
          | data v w e c => cases e <;> simp [listed, hk, hd, enumerable, M.pure]
          | acc a b e c => cases e <;> simp [listed, hk, hd, enumerable, M.pure]
      · rw [ite_eq_right hk, ih]
        simp [listed, hk]
  have ho : vOwnKeys E x h = .ret (.ok (tKeys E h.objs x) h) := by simp [vOwnKeys, hp, M.pure]
  unfold vKeys
  simp only [M.bind_eq]
  rw [bind_ok ho]
  exact hgo _

/-- **What a spread attribute contributes to `Object.keys` (component.props.spread).** For an object that is
  not reactive, the keys of the layer are the own properties of the object, at that moment, that are
  enumerable and have a String key: each of them, and no other; for an object outside the runtime or an
  ordinary object of the runtime (`hk`: [[OwnPropertyKeys]] lists the own properties). -/
theorem spread_own_keys (E : Env P) {eq : Nat → SV P → SV P → Bool} (o : M P (XJ P)) (x : XJ P) (hx : Ordinary E x)
    {σ σ1 σ2 : Nat → SV P} {h h1 h2 : H P} (ho : To eq o σ h x σ1 h1)
    (hk : ∀ k, k ∈ tKeys E h1.objs x ↔ (tGop E h1.objs x k).isSome = true) {ks : List PKey}
    (hr : To eq (keysE E (.spread o)) σ h ks σ2 h2) (k : PKey) :
    k ∈ ks ↔ k.isStr = true ∧ ∃ d, tGop E h1.objs x k = some d ∧ enumerable d = true := by
  obtain ⟨y, σ3, h3, hy, hr⟩ := To.bind_iff.mp hr
  obtain ⟨rfl, rfl, rfl⟩ := To.unique ho hy
  have hv := own_keys E x hx h1
  have he : ks = (tKeys E h1.objs x).filter (listed (tGop E h1.objs x)) := by
    have := hr.1
    rw [hv] at this
    simp only [Prg.exec, Res.ok.injEq] at this
    exact this.1.symm
  rw [he, List.mem_filter, hk]
  unfold listed
  cases tGop E h1.objs x k <;> simp

/-- The hypothesis `hk` of `spread_own_keys` for an object outside the runtime is a law of the oracle. -/
theorem ext_keys (E : Env P) (hT : TLaws E.T) (os : List (HObj P)) (a : Nat) (k : PKey) :
    k ∈ tKeys E os (.ext a) ↔ (tGop E os (.ext a) k).isSome = true := hT.keys_iff a k

theorem propOf_isSome : ∀ (ps : List (PKey × XJ P)) (k : PKey), (propOf ps k).isSome = true ↔ k ∈ ps.map (·.1)
  | [], k => by simp [propOf]
  | (k', v) :: ps, k => by
    unfold propOf
    split
    · rename_i he; simp [he]
    · rename_i he
      rw [propOf_isSome ps k]
      simp only [List.map_cons, List.mem_cons]
      exact ⟨Or.inr, fun h => h.resolve_left (fun h => he h.symm)⟩

/-- The hypothesis `hk` of `spread_own_keys` for an object literal of the program. -/
theorem ord_keys (E : Env P) (os : List (HObj P)) (i : Nat) (ps : List (PKey × XJ P)) (n : Nat)
    (hi : os[i]? = some (.ord false ps n)) (k : PKey) :
    k ∈ tKeys E os (.ho i) ↔ (tGop E os (.ho i) k).isSome = true := by
  have h1 : (tGop E os (.ho i) k).isSome = (propOf ps k).isSome := by simp [tGop, hi]
  rw [h1, propOf_isSome]
  simp only [tKeys, hi, Bool.false_eq_true, ite_false, List.append_nil, List.mem_append, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, ⟨hp, _⟩, rfl⟩) <;> exact ⟨p, hp, rfl⟩
  · rintro ⟨⟨k', v⟩, hp, rfl⟩
    cases k' with
    | idx n => exact Or.inl ⟨_, ⟨hp, rfl⟩, rfl⟩
    | str s => exact Or.inr ⟨_, ⟨hp, rfl⟩, rfl⟩
    | sym s => exact Or.inr ⟨_, ⟨hp, rfl⟩, rfl⟩

/-! ### What depends on reactive state is not evaluated once -/

/-- The implementation evaluates once only what does not depend on reactive state: no run of such an
  attribute or spread expression reads a source (sec-attributepropdefinition: "If the value does not depend
  on reactive state, the definition MAY be a value computed when the props object is created"; Annex E). -/
structure OnceSound (eq : Nat → SV P → SV P → Bool) (I : Host P) : Prop where
  attr : ∀ v, attrOnce I v = true → ∀ σ h, reads eq (attrVal I v) σ h = []
  spread : ∀ e, I.once e = true → ∀ σ h, reads eq (I.ev e) σ h = []

/-- **The prop of an attribute whose value depends on reactive state (component.props.live).** If some
  evaluation of the attribute reads a source, then every read of the prop is an evaluation of the
  attribute at that moment, whatever the implementation evaluates once; and an effect of the child
  that reads the prop depends on every source that this evaluation reads. -/
theorem attribute_state_live {α : Type} (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute)
    (content : List (Entry P)) (hg : Gives pre a post content) (g : Graph (SV P)) (hv : g.variant = .spec)
    (hI : OnceSound g.srcEquals I) {σs : Nat → SV P} {hs : H P} (hr : reads g.srcEquals (attrVal I a.value) σs hs ≠ [])
    (σ σ' : Nat → SV P) (h0 h0' : H P) (L : List (Entry P))
    (hcr : To g.srcEquals (createProps I (pre ++ .attribute a :: post) content) σ h0 L σ' h0') :
    propsGet E L (keyOf a.name) = attrVal I a.value ∧
    ∀ (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit),
      g.eff e = react k (M.bind before (fun _ => M.bind (propsGet E L (keyOf a.name)) rest)) →
      ∀ (st : St (SV P)) (h : H P), st.src.val cell = .mem h → ∀ (b : α) (σ1 : Nat → SV P) (h1 : H P),
        To g.srcEquals before st.src.val (startRun k h) b σ1 h1 →
        ∀ s ∈ reads g.srcEquals (attrVal I a.value) σ1 h1, Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  have ho : attrOnce I a.value = false := by
    cases ho : attrOnce I a.value with
    | false => rfl
    | true => exact absurd (hI.attr _ ho σs hs) hr
  exact ⟨attribute_prop E I pre post a content hg ho g.srcEquals σ σ' h0 h0' L hcr,
    fun e k before rest hge st h hc b σ1 h1 hp s hs =>
      attribute_live E I pre post a content hg ho σ σ' h0 h0' L g hv hcr e k before rest hge st h hc hp hs⟩

/-- **The same for a spread attribute (component.props.spread, component.props.live):** if some evaluation of
  its expression reads a source, its layer evaluates the expression each time it is consulted
  (`spread_live` then gives the dependencies). If none does, but the value is a state proxy (a state
  variable that is never assigned), `spread_live` applies to the layer that keeps the proxy. -/
theorem spread_state_layer (I : Host P) {eq : Nat → SV P → SV P → Bool} (hI : OnceSound eq I) (pre post : List AttrItem)
    (e : SvelteCore.Js) (sp : SvelteCore.Span) (content L : List (Entry P)) {σs : Nat → SV P} {hs : H P}
    (hr : reads eq (I.ev e) σs hs ≠ []) {σ σ' : Nat → SV P} {h h' : H P}
    (hc : To eq (createProps I (pre ++ .spread e sp :: post) content) σ h L σ' h') :
    ∃ A B, L = A ++ .spread (I.ev e) :: B ∧ MadeAll I eq pre A := by
  obtain ⟨A, B, o, rfl, h1, ⟨_, rfl⟩ | ⟨ho, _⟩⟩ := spread_layer I pre post e sp content L hc
  · exact ⟨A, B, rfl, h1⟩
  · exact absurd (hI.spread e ho σs hs) hr

/-! ### Adding and removing keys -/

/-- Incrementing [[Version]] always changes it. -/
theorem bump_changes (eq : Nat → SV P → SV P → Bool) (r : PR P) (σ : Nat → SV P) (h : H P) (hlt : r.version < h.nsrc)
    (hv : ∀ n v, eq r.version (.ver n) v = true → v = .ver n) : (bumpVersion r h).Changes eq r.version σ := by
  have hb : ∀ v : SV P, ∃ n, bumpV v = .ver n ∧ v ≠ .ver n := by
    intro v; cases v <;> simp [bumpV]
  simp only [bumpVersion, M.bind_eq]
  show (M.setS r.version (bumpV (M.resolve h r.version (σ r.version))) h).Changes eq r.version σ
  obtain ⟨n, h1, h2⟩ := hb (M.resolve h r.version (σ r.version))
  rw [h1]
  refine setS_changes eq _ _ σ h hlt ?_ (fun hu => ?_)
  · cases he : eq r.version (.ver n) (σ r.version) with
    | false => rfl
    | true => have := hv _ _ he; rw [this] at h2; exact absurd rfl h2
  · rw [hu] at h2; exact h2

/-- CreateStateProxy adds objects of no kind: it only adds proxies and sources. -/
theorem proxify_objs (E : Env P) (v : XJ P) (h : H P) : ∃ w h' t, proxify E v h = .ret (.ok w h') ∧
    h'.objs = h.objs ∧ h'.prx = h.prx ++ t ∧ h.nsrc ≤ h'.nsrc := by
  obtain ⟨w, h', t, hw, hp, _⟩ := proxifyO_prx E (inReaction h) v h
  have hw' : proxify E v h = .ret (.ok w h') := hw
  have hs : SameRun h h' := by
    have := keeps_proxify E v h
    rw [hw'] at this; exact this
  refine ⟨w, h', t, hw', ?_, hp, hs.nsrc⟩
  unfold proxifyO at hw
  split at hw
  · cases hw; rfl
  · have key : ∀ arr, mkProxyO E (inReaction h) v arr h = .ret (.ok w h') → h'.objs = h.objs := by
      intro arr hm
      cases arr <;> cases hi : inReaction h <;> rw [hi] at hm <;>
      · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure_eq, M.pure,
          Bool.false_eq_true, ite_false, ite_true, M.pureStd_app] at hm
        cases hm; rfl
    split at hw
    · exact key _ hw
    · exact key _ hw
    · cases hw; rfl

theorem createProp_to (i : Nat) (r : PR P) (k : PKey) (w : SV P) (h : H P)
    (hr : prxAt h i = some r) : ∃ h', createProp i k w h = .ret (.ok h.nsrc h') ∧ h'.objs = h.objs ∧
      h'.nsrc = h.nsrc + 1 ∧ prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] } := by
  have hr' : ∀ (o : List Nat), prxAt { h with nsrc := h.nsrc + 1, owned := o, inits := h.inits ++ [(h.nsrc, w)] } i =
      some r := fun _ => hr
  let h1 : H P := { h with
    nsrc := h.nsrc + 1
    owned := if ownAs h r.born then h.owned ++ [h.nsrc] else h.owned
    inits := h.inits ++ [(h.nsrc, w)]
    prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } }
  refine ⟨h1, ?_, rfl, rfl, lset_self _ _ _ r hr⟩
  simp only [createProp, M.bind, M.newSrc, Prg.bind, addSource, hr, hr', M.pure]
  rfl

/-- **Adding any property to a state proxy changes [[Version]] (component.props.spread, component.mount.props):**
  for a key that the proxy does not have, whether or not a read has given the key a source, and any
  value; the target may be an array (the key is then not `length`), it does not have the key, and no prototype of it makes the
  assignment fail. So what depends on the keys of the proxy (`keys_live`, `mount_keys_live`) is updated
  also when nothing has read the new property. -/
theorem padd_key_version (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (r : PR P) (k : PKey) (v : XJ P)
    (σ : Nat → SV P) (h : H P) (hr : prxAt h i = some r) (ha : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hp : ∀ s, srcOf r.sources k = some s → M.resolve h s (σ s) = .missing)
    (hd : tGop E h.objs r.target k = none) (hi : inhIgnored E h.objs r.target k = false)
    (hlt : r.version < h.nsrc) (hv : ∀ n v, eq r.version (.ver n) v = true → v = .ver n) :
    (pset E i k v h).Changes eq r.version σ := by
  have hc : checkMutation r.version h = .ret (.ok () h) := by simp [checkMutation, hrx]
  -- the end of the assignment, for every memory in which the proxy still has its [[Version]]
  have tail : ∀ (r' : PR P) (h' : H P) (σ' : Nat → SV P), prxAt h' i = some r' → r'.version = r.version →
      h.nsrc ≤ h'.nsrc →
      (M.bind (M.getH : M P (H P)) (fun h => match prxAt h i with
          | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
          | none => M.pure ()) h').Changes eq r.version σ' := by
    intro r' h' σ' h1 h2 h5
    have hb : ∀ σ1 : Nat → SV P, (bumpVersion r' h').Changes eq r.version σ1 := fun σ1 => by
      rw [← h2]
      exact bump_changes eq r' σ1 h' (by rw [h2]; omega) (by rw [h2]; exact hv)
    rw [bind_ok (rfl : (M.getH : M P (H P)) h' = .ret (.ok h' h'))]
    simp only [h1]
    have hn : (M.bind (M.pure ()) (fun _ => bumpVersion r') h').Changes eq r.version σ' := hb σ'
    unfold extendLen
    split
    · split
      · simp only [M.bind_eq, M_bind_assoc]
        refine peek_changes eq ?_
        split
        · exact set_then eq hb
        · exact hn
      · exact hn
    · exact hn
  simp only [pset, hr, M.bind_eq, M.pure_eq]
  rw [bind_ok hc, bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
  simp only [ha, ite_false, hd, hi, Option.isSome_none, Bool.or_self]
  have hgrow : ∀ (h1 h2 : H P) (t : List (PR P)) (q : PR P), prxAt h1 i = some q → h2.prx = h1.prx ++ t →
      prxAt h2 i = some q := by
    intro h1 h2 t q hq ht
    unfold prxAt at hq ⊢
    rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1]
    exact hq
  cases hs : srcOf r.sources k with
  | some s =>
    simp only [psetTail, hs, M.bind_eq, M.pure_eq]
    obtain ⟨w, h1, t, hw, o1, p1, n1⟩ := proxify_objs E v h
    refine peek_changes eq ?_
    rw [bind_ok hw]
    refine set_then eq (fun σ1 => ?_)
    rw [hp s hs, bind_ok (rfl : (pure (decide ((SV.missing : SV P) ≠ .missing)) : M P Bool) h1 = .ret (.ok _ h1)),
      bind_ok (rfl : (M.getH : M P (H P)) h1 = .ret (.ok h1 h1))]
    simp only [o1, hd, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ite_true]
    exact tail r h1 σ1 (hgrow h h1 t r hr p1) rfl n1
  | none =>
    simp only [psetTail, hs, M.bind_eq, M.pure_eq]
    obtain ⟨h1, hc1, o1, n1, r1⟩ := createProp_to i r k (.js .undef) h hr
    obtain ⟨w, h2, t, hw, o2, p2, n2⟩ := proxify_objs E v h1
    rw [bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
    simp only [Bool.not_false, Bool.true_or, ite_true]
    rw [bind_ok hc1, bind_ok hw]
    refine set_then eq (fun σ1 => ?_)
    rw [bind_ok (rfl : (pure false : M P Bool) h2 = .ret (.ok _ h2)),
      bind_ok (rfl : (M.getH : M P (H P)) h2 = .ret (.ok h2 h2))]
    simp only [o2.trans o1, hd, Bool.not_false, ite_true]
    exact tail _ h2 σ1 (hgrow h1 h2 t _ r1 p2) rfl (by omega)

/-- **Removing a property of a state proxy changes [[Version]] (component.props.spread, component.mount.props):**
  for a key that has a source, or that only the target has. -/
theorem pdelete_version (E : Env P) (eq : Nat → SV P → SV P → Bool) (i : Nat) (r : PR P) (k : PKey) (σ : Nat → SV P)
    (h : H P) (hr : prxAt h i = some r) (hrx : h.rx = none)
    (hk : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true)
    (hlt : r.version < h.nsrc) (hv : ∀ n v, eq r.version (.ver n) v = true → v = .ver n) :
    (pdelete E i k h).Changes eq r.version σ := by
  have hc : checkMutation r.version h = .ret (.ok () h) := by simp [checkMutation, hrx]
  simp only [pdelete, hr, M.bind_eq, M.pure_eq]
  rw [bind_ok hc]
  cases hs : srcOf r.sources k with
  | some s =>
    simp only [hs]
    exact set_then eq (fun σ1 => bind_changes eq (bump_changes eq r σ1 h hlt hv))
  | none =>
    have ht : tHas E h.objs r.target k = true := hk.resolve_left (by simp [hs])
    obtain ⟨h1, hc1, _, n1, _⟩ := createProp_to i r k .missing h hr
    simp only [hs]
    rw [bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
    simp only [ht, ite_true]
    rw [bind_ok hc1]
    exact bind_changes eq (bump_changes eq r σ h1 (by omega) hv)

/-- **`Object.keys` of the props of a mounted instance (component.mount.props).** With a state proxy as the
  `props` option, an effect of the instance that lists the keys of the props depends on [[Version]], which
  adding and removing a property change (`padd_key_version`, `pdelete_version`). -/
theorem mount_keys_live {α : Type} (E : Env P) (i : Nat) (g : Graph (SV P)) (hv : g.variant = .spec)
    (e : Nat) (k : RK) (before : M P α) (rest : List PKey → M P Unit)
    (hge : g.eff e = react k (M.bind before (fun _ => M.bind (objProps E (.prx i)).keys rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P}
    (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1) {r : PR P} (hr : prxAt h1 i = some r)
    (hu : h1.untrack = false) (hn : r.version ∉ h1.owned) :
    Sig.src r.version ∈ sigs ((runEff g e st).effDeps e) :=
  reads_are_deps g hv e k before (fun _ => (objProps E (.prx i)).keys) rest hge st h hc hp
    (keys_tracks g.srcEquals E (.prx i) i rfl r h1 σ1 hr hu hn)

end SvelteReactivity.Pkg15Components04
