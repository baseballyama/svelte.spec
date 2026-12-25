/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the requirements about the
  creation of the props object from the attributes of a component element.

  * `create_evaluates_only`: creating the props object performs the evaluations of the expressions that
    are evaluated once, and nothing else; no property of the object of a spread attribute is read
    (component.props.spread). `create_nothing`: without such expressions it performs nothing.
  * `attribute_prop`, `attribute_prop_once`, `attribute_key`, `keyOf_injective`: every attribute whose name
    does not start with `--` gives the prop of exactly that name (component.props.names);
  * `attr_boolean`, `attr_expression`, `attr_text`, `attr_concat`: its value (component.props.attribute-value);
  * `unquote_create`, `unquote_instance`: the quotes around a single expression change nothing
    (component.props.quoted-single-expression);
  * `custom_not_passed`, `custom_key`, `custom_declared`: custom property attributes
    (component.props.custom-properties);
  * `bind_export`, `bind_export_passed`: a binding whose name the child does not declare as a prop
    (component.bind.export).

  Clause references: sec-createcomponentprops, sec-attributepropdefinition,
  sec-component-custom-properties, sec-instantiatecomponentelement.
-/
import SvelteReactivity.Pkg15Components04Layers

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt
open SvelteCore (Js AttrValue Attribute AttrItem Chunk Directive DirectiveKind Quote)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### Names -/

/-- The key keeps every code point of the name. -/
theorem nameOf_keyOf (s : String) : nameOf (keyOf s) = s := by
  unfold keyOf
  split
  · split
    · assumption
    · rfl
  · rfl

/-- **Two names are two props unless they are the same String (component.props.names):** case and every
  other code point count. -/
theorem keyOf_injective {a b : String} (h : keyOf a = keyOf b) : a = b := by
  rw [← nameOf_keyOf a, ← nameOf_keyOf b, h]

theorem keyOf_isStr (s : String) : (keyOf s).isStr = true := by
  unfold keyOf
  split
  · split <;> rfl
  · rfl

theorem keyOf_ne_sym (s : String) (n : Nat) : keyOf s ≠ .sym n := by
  intro h; have := keyOf_isStr s; rw [h] at this; cases this

/-! ### Creation -/

/-- The operations that evaluate the attributes and spread attributes that are evaluated once, in source
  order. For a spread attribute it is the evaluation of the expression, and nothing about the
  properties of its value (sec-component-props-layers). -/
def onceOps (I : Host P) : List AttrItem → List (M P (XJ P))
  | [] => []
  | .attribute a :: as => if isCustom a.name = false ∧ attrOnce I a.value = true then
      attrVal I a.value :: onceOps I as else onceOps I as
  | .spread e _ :: as => if I.once e = true then I.ev e :: onceOps I as else onceOps I as
  | .attach e _ :: as => if I.once e = true then I.ev e :: onceOps I as else onceOps I as
  | .directive _ :: as => onceOps I as

/-- Performs operations in order and collects their values (sec-createcomponentprops). -/
def runAll : List (M P (XJ P)) → M P (List (XJ P))
  | [] => M.pure []
  | m :: ms => M.bind m (fun v => M.bind (runAll ms) (fun vs => M.pure (v :: vs)))

/-- The layers, given the values of the operations of `onceOps`: a layer that is evaluated once keeps its
  value, any other layer keeps its expression (sec-createcomponentprops). -/
def assemble (I : Host P) : List AttrItem → List (XJ P) → List (Entry P)
  | [], _ => []
  | .attribute a :: as, vs =>
    if isCustom a.name = true then assemble I as vs
    else if attrOnce I a.value = true then
      .prop (keyOf a.name) ⟨M.pure (vs.headD .undef), none⟩ :: assemble I as vs.tail
    else .prop (keyOf a.name) ⟨attrVal I a.value, none⟩ :: assemble I as vs
  | .spread e _ :: as, vs =>
    if I.once e = true then .spread (M.pure (vs.headD .undef)) :: assemble I as vs.tail
    else .spread (I.ev e) :: assemble I as vs
  | .attach e _ :: as, vs =>
    if I.once e = true then .prop (.sym (I.att e)) ⟨M.pure (vs.headD .undef), none⟩ :: assemble I as vs.tail
    else .prop (.sym (I.att e)) ⟨I.ev e, none⟩ :: assemble I as vs
  | .directive _ :: as, vs => assemble I as vs

theorem itemEntries_eq (I : Host P) : ∀ items : List AttrItem,
    itemEntries I items = M.bind (runAll (onceOps I items)) (fun vs => M.pure (assemble I items vs))
  | [] => rfl
  | .attribute a :: as => by
    unfold itemEntries
    rw [itemEntries_eq I as]
    by_cases hc : isCustom a.name = true
    · simp [itemEntry, onceOps, assemble, hc, M_pure_bind, M_bind_assoc]
    · by_cases ho : attrOnce I a.value = true
      · simp [itemEntry, onceOps, assemble, hc, ho, defer, runAll, M_pure_bind, M_bind_assoc]
      · simp [itemEntry, onceOps, assemble, hc, ho, defer, M_pure_bind, M_bind_assoc]
  | .spread e _ :: as => by
    unfold itemEntries
    rw [itemEntries_eq I as]
    by_cases ho : I.once e = true
    · simp [itemEntry, onceOps, assemble, ho, defer, runAll, M_pure_bind, M_bind_assoc]
    · simp [itemEntry, onceOps, assemble, ho, defer, M_pure_bind, M_bind_assoc]
  | .attach e _ :: as => by
    unfold itemEntries
    rw [itemEntries_eq I as]
    by_cases ho : I.once e = true
    · simp [itemEntry, onceOps, assemble, ho, defer, runAll, M_pure_bind, M_bind_assoc]
    · simp [itemEntry, onceOps, assemble, ho, defer, M_pure_bind, M_bind_assoc]
  | .directive d :: as => by
    unfold itemEntries
    rw [itemEntries_eq I as]
    simp [itemEntry, onceOps, assemble, M_pure_bind, M_bind_assoc]

/-- **Creating the props object reads no property of a spread object (component.props.spread).** The run
  of CreateComponentProps is the run of the evaluations of `onceOps`, in source order, followed by
  nothing: every Get, look, Set, call of an accessor, exception or change of the memory at creation
  is one of these evaluations, and for a spread attribute it is only that of its expression. -/
theorem create_evaluates_only (I : Host P) (items : List AttrItem) (content : List (Entry P)) :
    createProps I items content = M.bind (runAll (onceOps I items)) (fun vs =>
      M.pure (assemble I items vs ++ items.filterMap (bindEntry I) ++ content)) := by
  unfold createProps
  rw [itemEntries_eq, M_bind_assoc]
  rfl

/-- Without an expression that is evaluated once, creating the props object does nothing at all. -/
theorem create_nothing (I : Host P) (items : List AttrItem) (content : List (Entry P)) (hn : onceOps I items = [])
    (h : H P) : createProps I items content h =
      .ret (.ok (assemble I items [] ++ items.filterMap (bindEntry I) ++ content) h) := by
  rw [create_evaluates_only, hn]; rfl

/-! ### The prop of an attribute -/

/-- The key of the definition of a layer, if it is one (sec-createcomponentprops). -/
def Entry.key? : Entry P → Option PKey
  | .prop k _ => some k
  | .spread _ => none

/-- An item that is no spread attribute and gives no prop of the name `n` (sec-createcomponentprops). -/
def OtherName (n : String) : AttrItem → Prop
  | .attribute a => a.name ≠ n
  | .spread _ _ => False
  | .attach _ _ => True
  | .directive d => d.name ≠ n

/-- An item that gives no `bind:` definition of the name `n` (sec-createcomponentprops). -/
def NoBind (n : String) : AttrItem → Prop
  | .directive d => d.name ≠ n
  | _ => True

theorem assemble_append (I : Host P) : ∀ (as bs : List AttrItem) (vs : List (XJ P)),
    ∃ ws, assemble I (as ++ bs) vs = assemble I as vs ++ assemble I bs ws ∧
      ws = vs.drop (onceOps I as).length
  | [], bs, vs => ⟨vs, rfl, by simp [onceOps]⟩
  | .attribute a :: as, bs, vs => by
    by_cases hc : isCustom a.name = true
    · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs
      exact ⟨ws, by simp [assemble, hc, h1], by simpa [onceOps, hc] using h2⟩
    · by_cases ho : attrOnce I a.value = true
      · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs.tail
        exact ⟨ws, by simp [assemble, hc, ho, h1], by rw [h2]; simp [onceOps, hc, ho]⟩
      · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs
        exact ⟨ws, by simp [assemble, hc, ho, h1], by simpa [onceOps, hc, ho] using h2⟩
  | .spread e _ :: as, bs, vs => by
    by_cases ho : I.once e = true
    · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs.tail
      exact ⟨ws, by simp [assemble, ho, h1], by rw [h2]; simp [onceOps, ho]⟩
    · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs
      exact ⟨ws, by simp [assemble, ho, h1], by simpa [onceOps, ho] using h2⟩
  | .attach e _ :: as, bs, vs => by
    by_cases ho : I.once e = true
    · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs.tail
      exact ⟨ws, by simp [assemble, ho, h1], by rw [h2]; simp [onceOps, ho]⟩
    · obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs
      exact ⟨ws, by simp [assemble, ho, h1], by simpa [onceOps, ho] using h2⟩
  | .directive d :: as, bs, vs => by
    obtain ⟨ws, h1, h2⟩ := assemble_append I as bs vs
    exact ⟨ws, by simp [assemble, h1], by simpa [onceOps] using h2⟩

/-- Other attributes give other keys. -/
theorem assemble_other (I : Host P) (n : String) : ∀ (as : List AttrItem) (vs : List (XJ P)),
    (∀ i ∈ as, OtherName n i) → ∀ l ∈ assemble I as vs, ∃ k d, l = .prop k d ∧ k ≠ keyOf n
  | [], _, _, _, hl => by simp [assemble] at hl
  | .attribute a :: as, vs, ho, l, hl => by
    have ih := fun vs => assemble_other I n as vs (fun i hi => ho i (List.mem_cons_of_mem _ hi))
    have hn : keyOf a.name ≠ keyOf n := fun h => ho _ (List.mem_cons_self ..) (keyOf_injective h)
    unfold assemble at hl
    split at hl
    · exact ih _ l hl
    · split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨_, _, rfl, hn⟩
      · exact ih _ l hl
      · exact ⟨_, _, rfl, hn⟩
      · exact ih _ l hl
  | .spread e _ :: as, vs, ho, l, hl => (ho _ (List.mem_cons_self ..)).elim
  | .attach e _ :: as, vs, ho, l, hl => by
    have ih := fun vs => assemble_other I n as vs (fun i hi => ho i (List.mem_cons_of_mem _ hi))
    have hn : PKey.sym (I.att e) ≠ keyOf n := (keyOf_ne_sym n _).symm
    unfold assemble at hl
    split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, _, rfl, hn⟩
    · exact ih _ l hl
    · exact ⟨_, _, rfl, hn⟩
    · exact ih _ l hl
  | .directive d :: as, vs, ho, l, hl => by
    unfold assemble at hl
    exact assemble_other I n as vs (fun i hi => ho i (List.mem_cons_of_mem _ hi)) l hl

theorem binds_other (I : Host P) (n : String) (items : List AttrItem) (ho : ∀ i ∈ items, NoBind n i) :
    ∀ l ∈ items.filterMap (bindEntry I), ∃ k d, l = .prop k d ∧ k ≠ keyOf n := by
  intro l hl
  obtain ⟨i, hi, hb⟩ := List.mem_filterMap.mp hl
  cases i with
  | directive d =>
    simp only [bindEntry] at hb
    split at hb
    · cases hb; exact ⟨_, _, rfl, fun h => ho _ hi (keyOf_injective h)⟩
    · cases hb
  | _ => simp [bindEntry] at hb

/-- Layers that are definitions of other names are passed over without a read. -/
theorem getR_skip (E : Env P) (k : PKey) : ∀ (A B : List (Entry P)), (∀ l ∈ A, ∃ k' d, l = .prop k' d ∧ k' ≠ k) →
    getR E (A ++ B) k = getR E B k
  | [], _, _ => rfl
  | l :: A, B, h => by
    obtain ⟨k', d, rfl, hk⟩ := h l (List.mem_cons_self ..)
    simp only [List.cons_append, getR, prop_none E hk d, M_pure_bind]
    exact getR_skip E k A B (fun l hl => h l (List.mem_cons_of_mem _ hl))

theorem propsGet_last (E : Env P) (A B : List (Entry P)) (k : PKey) (d : PDef P)
    (hB : ∀ l ∈ B, ∃ k' d, l = .prop k' d ∧ k' ≠ k) : propsGet E (A ++ .prop k d :: B) k = d.get := by
  unfold propsGet
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, getR_skip E k _ _ (fun l hl => hB l (by simpa using hl))]
  simp only [List.singleton_append, getR, lookup, ite_true, M_bind_assoc, M_pure_bind]
  exact M_bind_pure _

/-- What the parts of a start tag around the attribute `a` must not contain, so that `a` gives its prop:
  after it no spread attribute (it could have the name too, `get_iff`) and no other definition of the
  name; no `bind:` directive and no snippet or content of the name anywhere (they come last,
  steps 3 to 5 of sec-createcomponentprops). -/
structure Gives (pre : List AttrItem) (a : Attribute) (post : List AttrItem) (content : List (Entry P)) : Prop where
  plain : isCustom a.name = false
  after : ∀ i ∈ post, OtherName a.name i
  before : ∀ i ∈ pre, NoBind a.name i
  content : ∀ l ∈ content, ∃ k d, l = .prop k d ∧ k ≠ keyOf a.name

/-- **An attribute passes the prop of its name (component.props.names, component.props.attribute-value).**
  For every name that does not start with `--` (`class`, `style`, `data-x`, `aria-label`, `onclick`,
  any code points, any case): in the props object that the element gives, reading the key of that
  name is evaluating the attribute, when the attribute is not evaluated once. The equality is of
  operations: same value, same reads (so the same dependencies), same effects, at every read. -/
theorem attribute_prop (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute) (content : List (Entry P))
    (hg : Gives pre a post content) (ho : attrOnce I a.value = false) (eq : Nat → SV P → SV P → Bool)
    (σ σ' : Nat → SV P) (h h' : H P) (L : List (Entry P))
    (hc : To eq (createProps I (pre ++ .attribute a :: post) content) σ h L σ' h') :
    propsGet E L (keyOf a.name) = attrVal I a.value := by
  rw [create_evaluates_only, To.bind_iff] at hc
  obtain ⟨vs, _, _, _, hp⟩ := hc
  obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
  obtain ⟨ws, h1, _⟩ := assemble_append I pre (.attribute a :: post) vs
  have hbs := binds_other I a.name (pre ++ .attribute a :: post) (by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hg.before i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · trivial
      · have := hg.after i hi; cases i <;> simp_all [OtherName, NoBind])
  have hpost := assemble_other I a.name post ws hg.after
  rw [h1]
  simp only [assemble, hg.plain, ho, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append]
  exact propsGet_last E _ _ _ _ (fun l hl => by
    rcases List.mem_append.mp hl with hl | hl
    · exact hpost l hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact hbs l hl
      · exact hg.content l hl)

theorem runAll_mem {eq : Nat → SV P → SV P → Bool} : ∀ (l1 : List (M P (XJ P))) (m : M P (XJ P)) (l2 : List (M P (XJ P)))
    (σ σ' : Nat → SV P) (h h' : H P) (vs : List (XJ P)), To eq (runAll (l1 ++ m :: l2)) σ h vs σ' h' →
    ∃ v σ1 h1 σ2 h2, To eq m σ1 h1 v σ2 h2 ∧ (vs.drop l1.length).headD .undef = v
  | [], m, l2, σ, σ', h, h', vs, hr => by
    obtain ⟨v, σ1, h1, hm, hr⟩ := To.bind_iff.mp hr
    obtain ⟨ws, _, _, _, hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    exact ⟨v, _, _, _, _, hm, rfl⟩
  | x :: l1, m, l2, σ, σ', h, h', vs, hr => by
    obtain ⟨v, σ1, h1, _, hr⟩ := To.bind_iff.mp hr
    obtain ⟨ws, _, _, hw, hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    obtain ⟨w, a, b, c, d, e1, e2⟩ := runAll_mem l1 m l2 _ _ _ _ ws hw
    exact ⟨w, a, b, c, d, e1, by simpa using e2⟩

theorem onceOps_append (I : Host P) : ∀ as bs : List AttrItem, onceOps I (as ++ bs) = onceOps I as ++ onceOps I bs
  | [], _ => rfl
  | .attribute a :: as, bs => by
    simp only [List.cons_append, onceOps, onceOps_append I as bs]; split <;> rfl
  | .spread _ _ :: as, bs => by
    simp only [List.cons_append, onceOps, onceOps_append I as bs]; split <;> rfl
  | .attach _ _ :: as, bs => by
    simp only [List.cons_append, onceOps, onceOps_append I as bs]; split <;> rfl
  | .directive _ :: as, bs => by
    simp only [List.cons_append, onceOps, onceOps_append I as bs]

/-- **The same for an attribute that is evaluated once** (an attribute that does not depend on reactive
  state, Annex E): every read of the prop returns the value that the evaluation of the attribute gave
  when the props object was created. -/
theorem attribute_prop_once (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute)
    (content : List (Entry P)) (hg : Gives pre a post content) (ho : attrOnce I a.value = true)
    (eq : Nat → SV P → SV P → Bool) (σ σ' : Nat → SV P) (h h' : H P) (L : List (Entry P))
    (hc : To eq (createProps I (pre ++ .attribute a :: post) content) σ h L σ' h') :
    ∃ v σ1 h1 σ2 h2, To eq (attrVal I a.value) σ1 h1 v σ2 h2 ∧ propsGet E L (keyOf a.name) = M.pure v := by
  rw [create_evaluates_only, To.bind_iff] at hc
  obtain ⟨vs, _, _, hr, hp⟩ := hc
  obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
  obtain ⟨ws, h1, hws⟩ := assemble_append I pre (.attribute a :: post) vs
  have hon : onceOps I (pre ++ .attribute a :: post) = onceOps I pre ++ attrVal I a.value :: onceOps I post := by
    rw [onceOps_append]; simp [onceOps, hg.plain, ho]
  rw [hon] at hr
  obtain ⟨v, s1, m1, s2, m2, hv, hd⟩ := runAll_mem _ _ _ _ _ _ _ _ hr
  refine ⟨v, s1, m1, s2, m2, hv, ?_⟩
  have hbs := binds_other I a.name (pre ++ .attribute a :: post) (by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hg.before i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · trivial
      · have := hg.after i hi; cases i <;> simp_all [OtherName, NoBind])
  have hpost := assemble_other I a.name post ws.tail hg.after
  rw [h1]
  simp only [assemble, hg.plain, ho, Bool.false_eq_true, ite_false, ite_true, List.append_assoc, List.cons_append]
  rw [propsGet_last E _ _ _ _ (fun l hl => by
    rcases List.mem_append.mp hl with hl | hl
    · exact hpost l hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact hbs l hl
      · exact hg.content l hl)]
  show M.pure (ws.headD .undef) = _
  rw [hws, hd]

/-- **`Object.keys` has the name of every attribute (component.props.names),** except the names that
  start with `--`. -/
theorem attribute_key (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute) (content : List (Entry P))
    (hp : isCustom a.name = false) (eq : Nat → SV P → SV P → Bool) (σ σ' σ1 σ2 : Nat → SV P) (h h' h1 h2 : H P)
    (L : List (Entry P)) (hc : To eq (createProps I (pre ++ .attribute a :: post) content) σ h L σ' h')
    (ks : List PKey) (hk : To eq (propsKeys E L) σ1 h1 ks σ2 h2) : keyOf a.name ∈ ks := by
  rw [create_evaluates_only, To.bind_iff] at hc
  obtain ⟨vs, _, _, _, hc⟩ := hc
  obtain ⟨rfl, _⟩ := To.pure_iff.mp hc
  obtain ⟨ws, e1, _⟩ := assemble_append I pre (.attribute a :: post) vs
  have hm : ∃ d, Entry.prop (keyOf a.name) d ∈ assemble I (pre ++ .attribute a :: post) vs ++
      (pre ++ .attribute a :: post).filterMap (bindEntry I) ++ content := by
    rw [e1]
    by_cases ho : attrOnce I a.value = true
    · exact ⟨⟨M.pure (ws.headD .undef), none⟩, by simp [assemble, hp, ho]⟩
    · exact ⟨⟨attrVal I a.value, none⟩, by simp [assemble, hp, ho]⟩
  obtain ⟨d, hm⟩ := hm
  obtain ⟨kss, hks, ho⟩ := (keys_iff E eq _ _ _ _ _ _).mp hk
  rw [ho.mem]
  generalize assemble I (pre ++ .attribute a :: post) vs ++ (pre ++ .attribute a :: post).filterMap (bindEntry I) ++
    content = L at hm hks
  clear ho hk
  induction hks with
  | nil => simp at hm
  | @cons l ls ks kss _ _ _ _ _ _ hl _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · unfold keysE at hl
      obtain ⟨rfl, _⟩ := To.pure_iff.mp hl
      simp [keyOf_isStr]
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (ih hm)

/-! ### The value of an attribute -/

/-- An attribute without a value passes true. -/
theorem attr_boolean (I : Host P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    To eq (attrVal I .boolean) σ h (.prim I.tt) σ h := To.pure_iff.mpr ⟨rfl, rfl, rfl⟩

/-- An expression value, quoted or not, passes the value of the expression, unconverted. -/
theorem attr_expression (I : Host P) (v : AttrValue) (e : Js) (hv : v.singleExpression? = some e) :
    attrVal I v = I.ev e := by
  unfold AttrValue.singleExpression? at hv
  split at hv
  · cases hv; rfl
  · cases hv; rfl
  · cases hv

/-- The String that the chunks give, chunk by chunk: `s` is the concatenation of the contributions, in
  source order, each evaluated once (sec-attributepropdefinition). -/
inductive Pieces (I : Host P) (eq : Nat → SV P → SV P → Bool) :
    List Chunk → (Nat → SV P) → H P → List String → (Nat → SV P) → H P → Prop
  | nil {σ h} : Pieces I eq [] σ h [] σ h
  | text {raw data sp cs σ h ss σ' h'} : Pieces I eq cs σ h ss σ' h' →
      Pieces I eq (.text raw data sp :: cs) σ h (data :: ss) σ' h'
  | nullish {e sp cs v σ h σ1 h1 ss σ' h'} : To eq (I.ev e) σ h v σ1 h1 → I.nullish v = true →
      Pieces I eq cs σ1 h1 ss σ' h' → Pieces I eq (.expression e sp :: cs) σ h ("" :: ss) σ' h'
  | value {e sp cs v s σ h σ1 h1 σ2 h2 ss σ' h'} : To eq (I.ev e) σ h v σ1 h1 → I.nullish v = false →
      To eq (I.toStr v) σ1 h1 s σ2 h2 → Pieces I eq cs σ2 h2 ss σ' h' →
      Pieces I eq (.expression e sp :: cs) σ h (s :: ss) σ' h'

theorem concat_iff (I : Host P) (eq : Nat → SV P → SV P → Bool) : ∀ (cs : List Chunk) (σ : Nat → SV P) (h : H P)
    (s : String) (σ' : Nat → SV P) (h' : H P), To eq (concat I cs) σ h s σ' h' ↔
      ∃ ss, s = ss.foldr (· ++ ·) "" ∧ Pieces I eq cs σ h ss σ' h'
  | [], σ, h, s, σ', h' => by
    unfold concat
    rw [To.pure_iff]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨[], rfl, .nil⟩
    · rintro ⟨ss, rfl, hp⟩; cases hp; exact ⟨rfl, rfl, rfl⟩
  | .text raw data sp :: cs, σ, h, s, σ', h' => by
    simp only [concat, chunkStr, M_pure_bind]
    rw [To.bind_iff]
    constructor
    · rintro ⟨t, σ1, h1, ht, hp⟩
      obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
      obtain ⟨ss, rfl, hs⟩ := (concat_iff I eq cs _ _ _ _ _).mp ht
      exact ⟨data :: ss, rfl, .text hs⟩
    · rintro ⟨ss, rfl, hp⟩
      cases hp with
      | text hp => exact ⟨_, _, _, (concat_iff I eq cs _ _ _ _ _).mpr ⟨_, rfl, hp⟩, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩
  | .expression e sp :: cs, σ, h, s, σ', h' => by
    simp only [concat, chunkStr, M_bind_assoc]
    rw [To.bind_iff]
    constructor
    · rintro ⟨v, σ1, h1, hv, hr⟩
      obtain ⟨x, σ2, h2, hx, hr⟩ := To.bind_iff.mp hr
      obtain ⟨t, σ3, h3, ht, hp⟩ := To.bind_iff.mp hr
      obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
      obtain ⟨ss, rfl, hs⟩ := (concat_iff I eq cs _ _ _ _ _).mp ht
      cases hn : I.nullish v with
      | true =>
        rw [hn, ite_eq_left rfl] at hx
        obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hx
        exact ⟨"" :: ss, rfl, .nullish hv hn hs⟩
      | false =>
        rw [hn] at hx
        exact ⟨x :: ss, rfl, .value hv hn (by simpa using hx) hs⟩
    · rintro ⟨ss, rfl, hp⟩
      cases hp with
      | nullish hv hn hs =>
        exact ⟨_, _, _, hv, To.bind_iff.mpr ⟨"", _, _, by rw [hn]; exact To.pure_iff.mpr ⟨rfl, rfl, rfl⟩,
          To.bind_iff.mpr ⟨_, _, _, (concat_iff I eq cs _ _ _ _ _).mpr ⟨_, rfl, hs⟩, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩⟩
      | value hv hn hx hs =>
        exact ⟨_, _, _, hv, To.bind_iff.mpr ⟨_, _, _, by rw [hn]; exact hx,
          To.bind_iff.mpr ⟨_, _, _, (concat_iff I eq cs _ _ _ _ _).mpr ⟨_, rfl, hs⟩, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩⟩⟩

/-- **The value of several chunks (component.props.attribute-value).** For a value that is not a single
  expression, the prop is `w` exactly when `w` is the String that joins, in source order, the decoded
  text of the text chunks, the empty String for the expressions whose value is null or undefined, and
  ToString of the values of the other expressions. -/
theorem attr_concat (I : Host P) (eq : Nat → SV P → SV P → Bool) (q : Quote) (cs : List Chunk)
    (hn : (AttrValue.chunks q cs).singleExpression? = none) (σ σ' : Nat → SV P) (h h' : H P) (w : XJ P) :
    To eq (attrVal I (.chunks q cs)) σ h w σ' h' ↔
      ∃ ss, w = .prim (I.str (ss.foldr (· ++ ·) "")) ∧ Pieces I eq cs σ h ss σ' h' := by
  have hv : attrVal I (.chunks q cs) = M.bind (concat I cs) (fun s => M.pure (.prim (I.str s))) := by
    unfold attrVal
    split
    · rename_i h; cases h
    · rename_i h; cases h
    · rename_i h; cases h; simp [AttrValue.singleExpression?] at hn
    · rename_i h; cases h; rfl
  rw [hv, To.bind_iff]
  constructor
  · rintro ⟨s, σ1, h1, hs, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
    obtain ⟨ss, rfl, hs2⟩ := (concat_iff I eq cs _ _ _ _ _).mp hs
    exact ⟨ss, rfl, hs2⟩
  · rintro ⟨ss, rfl, hs⟩
    exact ⟨_, _, _, (concat_iff I eq cs _ _ _ _ _).mpr ⟨ss, rfl, hs⟩, To.pure_iff.mpr ⟨rfl, rfl, rfl⟩⟩

/-- A text value passes the decoded text as a String. -/
theorem attr_text (I : Host P) (eq : Nat → SV P → SV P → Bool) (q : Quote) (raw data : String) (sp : SvelteCore.Span)
    (σ : Nat → SV P) (h : H P) :
    To eq (attrVal I (.chunks q [.text raw data sp])) σ h (.prim (I.str data)) σ h :=
  (attr_concat I eq q _ rfl σ σ h h _).mpr ⟨[data], by simp, .text .nil⟩

/-! ### Quotes around a single expression -/

/-- Two items that differ at most in the quotes around a single expression, and in positions (sec-createcomponentprops). -/
inductive Unquote : AttrItem → AttrItem → Prop
  | same (i : AttrItem) : Unquote i i
  | quoted (n : String) (nsp sp nsp' sp' vsp csp : SvelteCore.Span) (q : Quote) (e : Js) (b : Bool) :
      Unquote (.attribute ⟨n, nsp, .chunks q [.expression e csp], sp⟩) (.attribute ⟨n, nsp', .expression e b vsp, sp'⟩)

/-- Two start tags with the same number of items, related one by one (`Unquote`) (sec-createcomponentprops). -/
inductive UnquoteAll : List AttrItem → List AttrItem → Prop
  | nil : UnquoteAll [] []
  | cons {i j is js} : Unquote i j → UnquoteAll is js → UnquoteAll (i :: is) (j :: js)

/-- **`a="{x}"` is `a={x}` (component.props.quoted-single-expression).** For a start tag with any number of
  attributes, writing or removing the quotes around single expressions gives the same creation of
  the same props object: every getter is the same operation. -/
theorem unquote_create (I : Host P) (items items' : List AttrItem) (content : List (Entry P))
    (h : UnquoteAll items items') : createProps I items content = createProps I items' content := by
  have h1 : itemEntries I items = itemEntries I items' ∧
      items.filterMap (bindEntry I) = items'.filterMap (bindEntry I) := by
    induction h with
    | nil => exact ⟨rfl, rfl⟩
    | cons hi _ ih =>
      cases hi with
      | same i => exact ⟨by simp only [itemEntries, ih.1], by simp only [List.filterMap_cons, ih.2]⟩
      | quoted n nsp sp nsp' sp' vsp csp q e b =>
        refine ⟨?_, by simp only [List.filterMap_cons, bindEntry, ih.2]⟩
        simp only [itemEntries, ih.1, itemEntry, attrVal, attrOnce, AttrValue.chunkList]
        rfl
  unfold createProps
  rw [h1.1, h1.2]

/-- So the instance of the child is the same, whatever the child does. -/
theorem unquote_instance (E : Env P) (I : Host P) (C : Child P) (items items' : List AttrItem)
    (content : List (Entry P)) (h : UnquoteAll items items') :
    instantiate E I C items content = instantiate E I C items' content := by
  unfold instantiate; rw [unquote_create I items items' content h]

/-! ### Custom properties -/

/-- Whether an item is a custom property attribute (sec-createcomponentprops). -/
def customItem : AttrItem → Bool
  | .attribute a => isCustom a.name
  | _ => false

/-- **A custom property attribute is not passed (component.props.custom-properties).** The props object is
  the one of the element without its custom property attributes, created by the same operations: the
  attribute adds no key, changes no value, and its expression is not evaluated for the props object. -/
theorem custom_not_passed (I : Host P) (items : List AttrItem) (content : List (Entry P)) :
    createProps I items content = createProps I (items.filter (fun i => !customItem i)) content := by
  have h1 : ∀ items : List AttrItem, itemEntries I items = itemEntries I (items.filter (fun i => !customItem i)) := by
    intro items
    induction items with
    | nil => rfl
    | cons i as ih =>
      by_cases hc : customItem i = true
      · cases i with
        | «attribute» a =>
          have hc' : isCustom a.name = true := hc
          rw [List.filter_cons_of_neg (by simp [hc])]
          simp only [itemEntries, itemEntry, hc', ite_true, M_pure_bind, List.nil_append]
          rw [M_bind_pure]; exact ih
        | _ => simp [customItem] at hc
      · rw [List.filter_cons_of_pos (by simp [hc])]
        simp only [itemEntries, ih]
  have h2 : ∀ items : List AttrItem, items.filterMap (bindEntry I) =
      (items.filter (fun i => !customItem i)).filterMap (bindEntry I) := by
    intro items
    induction items with
    | nil => rfl
    | cons i as ih =>
      by_cases hc : customItem i = true
      · cases i with
        | «attribute» a => rw [List.filter_cons_of_neg (by simp [hc])]; simp only [List.filterMap_cons, bindEntry, ih]
        | _ => simp [customItem] at hc
      · rw [List.filter_cons_of_pos (by simp [hc])]
        simp only [List.filterMap_cons, ih]
  unfold createProps
  rw [h1, h2]

theorem assemble_custom (I : Host P) (n : String) (hn : isCustom n = true) : ∀ (as : List AttrItem) (vs : List (XJ P)),
    (∀ i ∈ as, ∀ e sp, i ≠ .spread e sp) → ∀ l ∈ assemble I as vs, ∃ k d, l = .prop k d ∧ k ≠ keyOf n
  | [], _, _, _, hl => by simp [assemble] at hl
  | .attribute a :: as, vs, hs, l, hl => by
    have ih := fun vs => assemble_custom I n hn as vs (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    unfold assemble at hl
    split at hl
    · exact ih _ l hl
    · rename_i hc
      have hk : keyOf a.name ≠ keyOf n := fun h => hc (by rw [keyOf_injective h]; exact hn)
      split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨_, _, rfl, hk⟩
      · exact ih _ l hl
      · exact ⟨_, _, rfl, hk⟩
      · exact ih _ l hl
  | .spread e sp :: as, vs, hs, l, hl => absurd rfl (hs _ (List.mem_cons_self ..) e sp)
  | .attach e _ :: as, vs, hs, l, hl => by
    have ih := fun vs => assemble_custom I n hn as vs (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    have hk : PKey.sym (I.att e) ≠ keyOf n := (keyOf_ne_sym n _).symm
    unfold assemble at hl
    split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, _, rfl, hk⟩
    · exact ih _ l hl
    · exact ⟨_, _, rfl, hk⟩
    · exact ih _ l hl
  | .directive d :: as, vs, hs, l, hl => by
    unfold assemble at hl
    exact assemble_custom I n hn as vs (fun i hi => hs i (List.mem_cons_of_mem _ hi)) l hl

theorem propsHas_other (E : Env P) (k : PKey) : ∀ L : List (Entry P), (∀ l ∈ L, ∃ k' d, l = .prop k' d ∧ k' ≠ k) →
    propsHas E L k = M.pure false
  | [], _ => rfl
  | l :: L, h => by
    obtain ⟨k', d, rfl, hk⟩ := h l (List.mem_cons_self ..)
    simp only [propsHas, hasE, hk, decide_false, M_pure_bind, Bool.false_eq_true, ite_false]
    exact propsHas_other E k L (fun l hl => h l (List.mem_cons_of_mem _ hl))

/-- **No prop has a name that starts with `--` (component.props.custom-properties),** when no spread
  attribute gives one: the child reads undefined, and the operator `in` gives false. -/
theorem custom_key (E : Env P) (I : Host P) (items : List AttrItem) (n : String) (hn : isCustom n = true)
    (hs : ∀ i ∈ items, ∀ e sp, i ≠ .spread e sp) (hb : ∀ i ∈ items, NoBind n i)
    (eq : Nat → SV P → SV P → Bool) (σ σ' : Nat → SV P) (h h' : H P) (L : List (Entry P))
    (hc : To eq (createProps I items []) σ h L σ' h') :
    propsGet E L (keyOf n) = M.pure .undef ∧ propsHas E L (keyOf n) = M.pure false := by
  rw [create_evaluates_only, To.bind_iff] at hc
  obtain ⟨vs, _, _, _, hp⟩ := hc
  obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
  have ho : ∀ l ∈ assemble I items vs ++ items.filterMap (bindEntry I) ++ [], ∃ k d, l = .prop k d ∧ k ≠ keyOf n := by
    intro l hl
    simp only [List.append_nil] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact assemble_custom I n hn items vs hs l hl
    · exact binds_other I n items hb l hl
  refine ⟨?_, propsHas_other E _ _ ho⟩
  have := getR_skip E (keyOf n) (assemble I items vs ++ items.filterMap (bindEntry I) ++ []).reverse []
    (fun l hl => ho l (List.mem_reverse.mp hl))
  unfold propsGet
  rw [List.append_nil] at this
  rw [this]; rfl

/-- **It sets a custom property of the wrapper element (component.props.custom-properties).** The
  declarations of the wrapper are those of the custom property attributes in source order: for each of
  them the name of the attribute with the String of its value, and none for null, undefined and the
  empty String. -/
theorem custom_declared (I : Host P) (eq : Nat → SV P → SV P → Bool) (A B : List Attribute) (a : Attribute)
    (σ σ' : Nat → SV P) (h h' : H P) (ds : List (String × String))
    (hr : To eq (wrapperDecls I (A ++ a :: B)) σ h ds σ' h') :
    ∃ d1 d2 v s σ1 h1 σ2 h2 σ3 h3, ds = d1 ++ (if s = "" then [] else [(a.name, s)]) ++ d2 ∧
      To eq (attrVal I a.value) σ1 h1 v σ2 h2 ∧
      (I.nullish v = true → s = "") ∧ (I.nullish v = false → To eq (I.toStr v) σ2 h2 s σ3 h3) ∧
      (∀ d ∈ d1, d.1 ∈ A.map (·.name)) ∧ (∀ d ∈ d2, d.1 ∈ B.map (·.name)) := by
  have names : ∀ (B : List Attribute) (σ σ' : Nat → SV P) (h h' : H P) (ds : List (String × String)),
      To eq (wrapperDecls I B) σ h ds σ' h' → ∀ d ∈ ds, d.1 ∈ B.map (·.name) := by
    intro B
    induction B with
    | nil =>
      intro σ σ' h h' ds hr
      obtain ⟨rfl, _⟩ := To.pure_iff.mp hr
      simp
    | cons b B ih =>
      intro σ σ' h h' ds hr
      obtain ⟨v, _, _, _, hr⟩ := To.bind_iff.mp hr
      obtain ⟨s, _, _, _, hr⟩ := To.bind_iff.mp hr
      obtain ⟨r, _, _, hw, hp⟩ := To.bind_iff.mp hr
      obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
      intro d hd
      split at hd
      · exact List.mem_cons_of_mem _ (ih _ _ _ _ _ hw d hd)
      · rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · exact List.mem_cons_of_mem _ (ih _ _ _ _ _ hw d hd)
  induction A generalizing σ h ds with
  | nil =>
    obtain ⟨v, σ2, h2, hv, hr⟩ := To.bind_iff.mp hr
    obtain ⟨s, σ3, h3, hs, hr⟩ := To.bind_iff.mp hr
    obtain ⟨r, _, _, hw, hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, _⟩ := To.pure_iff.mp hp
    refine ⟨[], r, v, s, σ, h, σ2, h2, σ3, h3, by split <;> simp, hv, fun hn => ?_, fun hn => ?_, by simp,
      names B _ _ _ _ _ hw⟩
    · rw [hn] at hs; exact (To.pure_iff.mp hs).1.symm
    · rw [hn] at hs; exact hs
  | cons b A ih =>
    obtain ⟨w, _, _, _, hr⟩ := To.bind_iff.mp hr
    obtain ⟨t, _, _, _, hr⟩ := To.bind_iff.mp hr
    obtain ⟨r, _, _, hw, hp⟩ := To.bind_iff.mp hr
    obtain ⟨rfl, rfl, rfl⟩ := To.pure_iff.mp hp
    obtain ⟨d1, d2, v, s, σ1, h1, σ2, h2, σ3, h3, e, a1, a2, a3, a4, a5⟩ := ih _ _ _ hw
    refine ⟨(if t = "" then [] else [(b.name, t)]) ++ d1, d2, v, s, σ1, h1, σ2, h2, σ3, h3, ?_, a1, a2, a3, ?_, a5⟩
    · rw [e]; split <;> simp
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · split at hd
        · simp at hd
        · simp only [List.mem_singleton] at hd; subst hd; simp
      · exact List.mem_cons_of_mem _ (a4 d hd)

/-- The custom property attributes are those of the element whose names start with `--`, in source order. -/
theorem customAttrs_eq (items : List AttrItem) (a : Attribute) :
    a ∈ customAttrs items ↔ AttrItem.attribute a ∈ items ∧ isCustom a.name = true := by
  unfold customAttrs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | «attribute» b =>
      simp only at h
      split at h
      · cases h; exact ⟨hi, by assumption⟩
      · cases h
    | _ => simp at h
  · rintro ⟨h1, h2⟩; exact ⟨_, h1, by simp [h2]⟩

theorem isCustom_iff (n : String) : isCustom n = true ↔ ∃ t, n.toList = '-' :: '-' :: t := by
  unfold isCustom
  split
  · rename_i t h; simp [h]
  · rename_i h; constructor
    · intro hf; cases hf
    · rintro ⟨t, ht⟩; exact absurd ht (h t)

/-! ### `bind:` with the name of an instance export -/

theorem getR_drop (E : Env P) {n k : PKey} (hk : n ≠ k) (d : PDef P) : ∀ A B : List (Entry P),
    getR E (A ++ .prop n d :: B) k = getR E (A ++ B) k
  | [], B => by simp [getR, prop_none E hk d, M_pure_bind]
  | l :: A, B => by
    simp only [List.cons_append, getR]
    congr 1; funext r; cases r with
    | some v => rfl
    | none => exact getR_drop E hk d A B

theorem setR_drop (E : Env P) {n k : PKey} (hk : n ≠ k) (d : PDef P) (v : XJ P) : ∀ A B : List (Entry P),
    setR E (A ++ .prop n d :: B) k v = setR E (A ++ B) k v
  | [], B => by
    simp only [List.nil_append, setR, hk, decide_false]
  | .prop k' d' :: A, B => by
    simp only [List.cons_append, setR, setR_drop E hk d v A B]
  | .spread o :: A, B => by
    simp only [List.cons_append, setR, setR_drop E hk d v A B]

/-- **A binding whose name is an instance export of the child, and not a prop, is harmless
  (component.bind.export).** For every runes mode child, whatever its script does with the props that it
  declares (reads, writes, exports, exceptions), and for a `bind:` directive `d` anywhere in the start
  tag whose name the child does not declare as a prop, for example because it is the name of an
  export: the instantiation is the operation that it is without the directive. So the directive
  raises no exception, its getter is not called, and its setter is not called: the binding of the
  parent is not assigned the exported value. The accessors `I.bget` and `I.bset` are arbitrary. -/
theorem bind_export (E : Env P) (I : Host P) (C : Child P) (pre post : List AttrItem) (d : Directive)
    (content : List (Entry P)) (hn : keyOf d.name ∉ C.declared) :
    instantiate E I C (pre ++ .directive d :: post) content = instantiate E I C (pre ++ post) content := by
  have hi : ∀ pre : List AttrItem, itemEntries I (pre ++ .directive d :: post) = itemEntries I (pre ++ post) := by
    intro pre
    induction pre with
    | nil =>
      simp only [List.nil_append, itemEntries, itemEntry, M_pure_bind]
      exact M_bind_pure _
    | cons i as ih => simp only [List.cons_append, itemEntries, ih]
  have hac : ∀ L : List (Entry P),
      access E C.declared (L ++ (pre ++ .directive d :: post).filterMap (bindEntry I) ++ content) =
      access E C.declared (L ++ (pre ++ post).filterMap (bindEntry I) ++ content) := by
    intro L
    simp only [List.filterMap_append, List.filterMap_cons]
    cases hb : bindEntry I (.directive d) with
    | none => rfl
    | some e =>
      have : ∃ x, e = .prop (keyOf d.name) x := by
        simp only [bindEntry] at hb; split at hb
        · cases hb; exact ⟨_, rfl⟩
        · cases hb
      obtain ⟨x, rfl⟩ := this
      have hl : L ++ (pre.filterMap (bindEntry I) ++ Entry.prop (keyOf d.name) x :: post.filterMap (bindEntry I)) ++ content =
          (L ++ pre.filterMap (bindEntry I)) ++ .prop (keyOf d.name) x :: (post.filterMap (bindEntry I) ++ content) := by simp
      have hr : L ++ (pre.filterMap (bindEntry I) ++ post.filterMap (bindEntry I)) ++ content =
          (L ++ pre.filterMap (bindEntry I)) ++ (post.filterMap (bindEntry I) ++ content) := by simp
      simp only [hl, hr]
      unfold access
      congr 1
      · funext k
        split
        · rename_i hk
          have hne : keyOf d.name ≠ k := fun h => hn (h ▸ hk)
          unfold propsGet
          simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
          simpa using getR_drop E hne x (content.reverse ++ (post.filterMap (bindEntry I)).reverse)
            ((pre.filterMap (bindEntry I)).reverse ++ L.reverse)
        · rfl
      · funext k v
        split
        · rename_i hk
          have hne : keyOf d.name ≠ k := fun h => hn (h ▸ hk)
          unfold propsSet
          simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
          simpa using setR_drop E hne x v (content.reverse ++ (post.filterMap (bindEntry I)).reverse)
            ((pre.filterMap (bindEntry I)).reverse ++ L.reverse)
        · rfl
  unfold instantiate createProps
  rw [hi]
  simp only [M_bind_assoc, M_pure_bind, hac]

/-- **It passes a prop (component.bind.export):** the props object has the name of the directive, which a
  rest property of the child would show, with the getter and the setter of the binding. -/
theorem bind_export_passed (E : Env P) (I : Host P) (pre post : List AttrItem) (d : Directive)
    (hk : d.kind = .bind) (ht : d.name ≠ "this") (hp : ∀ i ∈ post, NoBind d.name i)
    (eq : Nat → SV P → SV P → Bool) (σ σ' : Nat → SV P) (h h' : H P) (L : List (Entry P))
    (hc : To eq (createProps I (pre ++ .directive d :: post) []) σ h L σ' h') :
    propsGet E L (keyOf d.name) = I.bget (bindExpr d) := by
  rw [create_evaluates_only, To.bind_iff] at hc
  obtain ⟨vs, _, _, _, hc⟩ := hc
  obtain ⟨rfl, _⟩ := To.pure_iff.mp hc
  simp only [List.filterMap_append, List.filterMap_cons, bindEntry, hk, ht, ne_eq, not_false_eq_true, and_self,
    ite_true, List.append_nil]
  rw [← List.append_assoc]
  exact propsGet_last E _ _ _ ⟨I.bget (bindExpr d), some (I.bset (bindExpr d))⟩ (binds_other I d.name post hp)

end SvelteReactivity.Pkg15Components04
