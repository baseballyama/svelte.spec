/-
  Annex D.6 (SvelteRender), package 16-special-elements-08, part 3: the requirements
  svelte-element.ns.svg-parent, foreign-object, svg-tag, xmlns, xmlns-other, mathml and dynamic-xmlns, as
  theorems about every state of every run (`Run`) of the machine that `svelte-model element-namespaces`
  runs (`runAll_run`).

  An element is an `Occ`: it is shown in the newest state `s` of a run, below the enclosing constructs
  `o.anc`, in which every regular element stands with the namespace in which the machine created it.
  `create_element`, `create_falsy`, `update_keep` and `update_new` say what the machine makes of a
  `svelte:element` node in any scope and context; so the elements that the other theorems speak about are
  there, and the value `xv` is that of the `xmlns` expression.
-/
import SvelteRender.Pkg16SpecialElements08Proofs

namespace SvelteRender.Pkg16SpecialElements08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

/-! ## The enclosing element -/

/-- The innermost construct of `A` that decides the static namespace (sec-svelteelementnamespace step 2)
    is a regular element named `name` that was created in the namespace `ns`: between it and the place
    there are only blocks, boundaries, and `svelte:element`s without a text `xmlns` attribute, whose static
    namespace is that of their own place. -/
inductive Near : List Frame → String → Ns → Prop where
  | here (name : String) (ns : Ns) (A : List Frame) : Near (.regular name ns :: A) name ns
  | block {A : List Frame} {name : String} {ns : Ns} : Near A name ns → Near (.block :: A) name ns
  | dynamic {A : List Frame} {name : String} {ns : Ns} {x : Xm} : (∀ t, x ≠ .text t) → Near A name ns →
      Near (.dynamic x :: A) name ns

theorem near_ancNs {A : List Frame} {name : String} {ns : Ns} (h : Near A name ns) (opt : Ns) :
    ancNs opt A = if name = "foreignObject" then .html else ns := by
  induction h with
  | here => rfl
  | block _ ih => exact ih
  | @dynamic A _ _ x hx _ ih =>
    cases x with
    | text t => exact absurd rfl (hx t)
    | none => exact ih
    | expr => exact ih

/-- Steps 3 to 5 of ElementCreationNamespace (sec-elementcreationnamespace): the tag `svg` gives the SVG
    namespace, every other tag the static namespace. -/
theorem creation_uri (sns : Ns) (tag : String) :
    nsUri (creationNs sns tag) = if tag = "svg" then svgUri else nsUri sns := by
  by_cases h : tag = "svg"
  · subst h; cases sns <;> rfl
  · cases sns <;> simp only [creationNs, h, beq_iff_eq, Bool.or_eq_true, or_false, ↓reduceIte] <;> rfl

section
variable {V : Type} {E : Env} {C : RCtx V} {rc : Js → Option (String × List Js × Bool)} {d : Comp}
  {s : St V} {t : List (St V)}

/-- The namespace of every shown element whose `xmlns` attribute is not an expression, in every state of a
    run, is ElementCreationNamespace (steps 2 to 5) of SvelteElementNamespace
    (sec-elementcreationnamespace, sec-svelteelementnamespace). -/
theorem static_ns (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) (hx : o.x ≠ .expr) :
    o.ns = nsUri (creationNs (staticNs o.opt o.x o.anc) o.tag) := by
  obtain ⟨s', t', e, -, -, hc⟩ := run_inv E C rc hr
  cases e
  obtain ⟨_, _, _, _, ⟨o0, -, ⟨-, h2, h3, h4, h5, h6⟩, hm⟩, -⟩ := hc o ho
  unfold Made at hm
  rw [h2, h3, h4, h5, h6]
  split at hm
  · rename_i he
    exact absurd (h4.trans he) hx
  · exact hm

/-- **svelte-element.ns.svg-parent**: in every state of every run, the element of a `svelte:element`
    without an `xmlns` attribute whose enclosing element was created in the SVG namespace and is not a
    `foreignObject` is in the SVG namespace. -/
theorem svg_parent (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) {name : String}
    (hn : Near o.anc name .svg) (hf : name ≠ "foreignObject") (hx : o.x = .none) : o.ns = svgUri := by
  rw [static_ns hr ho (by simp [hx]), hx, creation_uri]
  simp [staticNs, near_ancNs hn, hf, nsUri]

/-- **svelte-element.ns.foreign-object**: the element of a `svelte:element` without an `xmlns` attribute
    whose enclosing element is a `foreignObject` is in the HTML namespace, unless its tag is `svg`
    (svelte-element.ns.svg-tag). -/
theorem foreign_object (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) {ns : Ns}
    (hn : Near o.anc "foreignObject" ns) (hx : o.x = .none) (ht : o.tag ≠ "svg") : o.ns = htmlUri := by
  rw [static_ns hr ho (by simp [hx]), hx, creation_uri]
  simp [staticNs, near_ancNs hn, nsUri, ht]

/-- **svelte-element.ns.svg-tag**: an element with the tag `svg` is in the SVG namespace, whatever encloses
    it, whatever the `namespace` option is, and whatever text its `xmlns` attribute has. Only an `xmlns`
    expression comes first (sec-elementcreationnamespace step 1; `dynamic_xmlns`). -/
theorem svg_tag (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) (hx : o.x ≠ .expr)
    (ht : o.tag = "svg") : o.ns = svgUri := by
  rw [static_ns hr ho hx, creation_uri, ite_eq_left ht]

/-- **svelte-element.ns.xmlns**: with a text `xmlns` attribute equal to the SVG namespace, the element is
    in the SVG namespace, whatever encloses it and whatever its tag is. -/
theorem xmlns_svg (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d)
    (hx : o.x = .text svgUri) : o.ns = svgUri := by
  rw [static_ns hr ho (by simp [hx]), hx, creation_uri]
  simp [staticNs, nsOfText, nsUri]

/-- **svelte-element.ns.xmlns-other**: with a text `xmlns` attribute that is neither the SVG nor the
    MathML namespace, the element is in the HTML namespace, whatever encloses it, unless its tag is
    `svg`. -/
theorem xmlns_other (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) {v : String}
    (hx : o.x = .text v) (h1 : v ≠ svgUri) (h2 : v ≠ mathUri) (ht : o.tag ≠ "svg") : o.ns = htmlUri := by
  rw [static_ns hr ho (by simp [hx]), hx, creation_uri]
  simp [staticNs, nsOfText, h1, h2, ht, nsUri]

/-- **svelte-element.ns.mathml**: an element whose static namespace is MathML is in the MathML namespace,
    unless its tag is `svg` (sec-elementcreationnamespace step 3). -/
theorem mathml_static (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) (hx : o.x ≠ .expr)
    (hs : staticNs o.opt o.x o.anc = .mathml) (ht : o.tag ≠ "svg") : o.ns = mathUri := by
  rw [static_ns hr ho hx, hs, creation_uri, ite_eq_right ht]
  rfl

/-- **svelte-element.ns.mathml**, below an element that was created in the MathML namespace (and is not
    named `foreignObject`). -/
theorem mathml_parent (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) {name : String}
    (hn : Near o.anc name .mathml) (hf : name ≠ "foreignObject") (hx : o.x = .none)
    (ht : o.tag ≠ "svg") : o.ns = mathUri :=
  mathml_static hr ho (by simp [hx]) (by rw [hx]; simp [staticNs, near_ancNs hn, hf]) ht

/-- **svelte-element.ns.mathml**, with a text `xmlns` attribute equal to the MathML namespace. -/
theorem mathml_xmlns (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d)
    (hx : o.x = .text mathUri) (ht : o.tag ≠ "svg") : o.ns = mathUri :=
  mathml_static hr ho (by simp [hx]) (by rw [hx]; simp [staticNs, nsOfText, mathUri, svgUri]) ht

/-- **svelte-element.ns.dynamic-xmlns**: an element whose `xmlns` attribute is an expression was created in
    some state `s0` of the run (no earlier state has an element of its identity), and its namespace in the
    newest state is given by the value `v` that the attribute had in `s0`: the HTML namespace if `v` is
    nullish, and ToString of `v` otherwise. Later values, any tag, and the enclosing elements do not matter.
    `create_element` and `update_new` say that `v` is the value of the expression in the scope in which
    the element is created. -/
theorem dynamic_xmlns (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) (hx : o.x = .expr) :
    ∃ later s0 earlier, s :: t = later ++ s0 :: earlier ∧ (∀ s' ∈ earlier, o.id ∉ idsL s'.root) ∧
      ∃ o0 ∈ s0.occs E d, o0.id = o.id ∧ ∃ v, o0.xv = some v ∧
        (C.nullish v = true → o.ns = htmlUri) ∧ (C.nullish v = false → C.text v = .ok o.ns) := by
  obtain ⟨s', t', e, -, -, hc⟩ := run_inv E C rc hr
  cases e
  obtain ⟨later, s0, earlier, h1, ⟨o0, h0, hk, hm⟩, hne⟩ := hc o ho
  refine ⟨later, s0, earlier, h1, hne, o0, h0, hk.1.symm, ?_⟩
  unfold Made at hm
  rw [hk.2.1]
  split at hm
  · exact hm
  · rename_i hno
    exact absurd (hk.2.2.2.1.symm.trans hx) hno

/-- The identities that `dynamic_xmlns` uses are those of nodes: no two elements of a state have the same
    identity. -/
theorem ids_nodup (hr : Run E C rc d (s :: t)) : (idsL s.root).Nodup := by
  obtain ⟨s', t', e, h, -, -⟩ := run_inv E C rc hr
  cases e
  exact h

end

/-! ## What the machine makes of one `svelte:element` -/

section
variable {V : Type} {E : Env} {C : RCtx V} {rc : Js → Option (String × List Js × Bool)}

theorem planOf_dyn {sc : Sc V} {f : FCtx} {fns : Ns} {e : Element} {a : AVal} {v : V} {tag : String}
    {p : Plan V} (he : e.form = .special .element) (ha : thisVal e.attributes = some a)
    (hv : attrValue C (plain sc) a = .ok v) (hc : C.truthy v = true) (hs : C.string? v = some tag)
    (h : planOf E C rc sc f fns (.element e) = .ok p) :
    ∃ sns xv f', xvOf C sc (xmlnsAttr e.attributes) = .ok xv ∧ sns = snsOf f (xmOf (xmlnsAttr e.attributes)) ∧
      p = .dyn (xmOf (xmlnsAttr e.attributes)) sns tag xv f' e.children := by
  simp only [planOf, planElement, he, planDyn, ha] at h
  obtain ⟨v', h1, h⟩ := rbind_ok h
  rw [hv] at h1
  cases h1
  simp only [hc, ↓reduceIte, hs] at h
  obtain ⟨xv, h2, h⟩ := rbind_ok h
  cases h
  exact ⟨_, _, _, h2, rfl, rfl⟩

theorem mP_dyn {n : Nat} {sc : Sc V} {f f' : FCtx} {x : Xm} {sns : Ns} {tag : String} {xv : Option V}
    {kids : List Node} {c c' : Nat} {i : Inst V}
    (h : mP E C rc n sc f (.dyn x sns tag xv f' kids) c = .ok (i, c')) :
    ∃ ns ks, createNs C sns tag xv = .ok ns ∧ i = .dyn c x ns tag xv ks := by
  cases n with
  | zero => unfold mP at h; cases h
  | succ n =>
    unfold mP at h
    dsimp only at h
    replace h := bind_ok h; obtain ⟨ns, c0, h0, h⟩ := h
    obtain ⟨hn, rfl⟩ := ev_ok h0
    replace h := bind_ok h; obtain ⟨id, c1, h1, h⟩ := h
    obtain ⟨rfl, rfl⟩ := fresh_ok h1
    replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨_, _, hn, rfl⟩

/-- **A `svelte:element` with a truthy String tag creates one new element** (sec-createdynamicelement), in
    the namespace that `createNs` gives for the tag, the static namespace and the value `xv` of the `xmlns`
    attribute in the scope `sc` in which the node is instantiated (svelte-element.ns.dynamic-xmlns: "when
    the element is created"). -/
theorem create_element {n : Nat} {sc : Sc V} {f : FCtx} {fns : Ns} {e : Element} {r : List Node} {a : AVal}
    {v : V} {tag : String} {c c' : Nat} {is : List (Inst V)} (he : e.form = .special .element)
    (ha : thisVal e.attributes = some a) (hv : attrValue C (plain sc) a = .ok v)
    (hc : C.truthy v = true) (hs : C.string? v = some tag)
    (h : mL E C rc n sc f fns (.element e :: r) c = .ok (is, c')) :
    ∃ xv ns ks rest, xvOf C sc (xmlnsAttr e.attributes) = .ok xv ∧
      createNs C (snsOf f (xmOf (xmlnsAttr e.attributes))) tag xv = .ok ns ∧
      is = .dyn c (xmOf (xmlnsAttr e.attributes)) ns tag xv ks :: rest := by
  cases n with
  | zero => unfold mL at h; cases h
  | succ n =>
    unfold mL at h
    replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
    obtain ⟨hp, rfl⟩ := ev_ok h1
    replace h := bind_ok h; obtain ⟨i, c2, h2, h⟩ := h
    replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨sns, xv, f', hx, rfl, rfl⟩ := planOf_dyn he ha hv hc hs hp
    obtain ⟨ns, ks, hn, rfl⟩ := mP_dyn h2
    exact ⟨xv, ns, ks, b, hx, hn, rfl⟩

/-- A `svelte:element` with a falsy tag shows no element (svelte-element.falsy). -/
theorem create_falsy {n : Nat} {sc : Sc V} {f : FCtx} {fns : Ns} {e : Element} {r : List Node} {a : AVal}
    {v : V} {c c' : Nat} {is : List (Inst V)} (he : e.form = .special .element)
    (ha : thisVal e.attributes = some a) (hv : attrValue C (plain sc) a = .ok v)
    (hc : C.truthy v = false) (h : mL E C rc n sc f fns (.element e :: r) c = .ok (is, c')) :
    ∃ rest, is = .none :: rest := by
  cases n with
  | zero => unfold mL at h; cases h
  | succ n =>
    unfold mL at h
    replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
    obtain ⟨hp, rfl⟩ := ev_ok h1
    replace h := bind_ok h; obtain ⟨i, c2, h2, h⟩ := h
    replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    simp only [planOf, planElement, he, planDyn, ha] at hp
    obtain ⟨v', h1, hp⟩ := rbind_ok hp
    rw [hv] at h1
    cases h1
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
    cases hp
    cases n with
    | zero => unfold mP at h2; cases h2
    | succ n =>
      unfold mP at h2
      obtain ⟨rfl, -⟩ := pure_ok h2
      exact ⟨_, rfl⟩

/-- **An update that gives the same tag keeps the element and its namespace** (svelte-element.tag-same),
    whatever value `xv` the `xmlns` attribute has now (svelte-element.ns.dynamic-xmlns: the value when the
    element is created counts). -/
theorem update_keep {n : Nat} {sc : Sc V} {f : FCtx} {fns : Ns} {e : Element} {r : List Node} {a : AVal}
    {v : V} {tag : String} {c c' id : Nat} {ns0 : String} {xv0 : Option V} {ks0 xs is : List (Inst V)}
    (he : e.form = .special .element) (ha : thisVal e.attributes = some a)
    (hv : attrValue C (plain sc) a = .ok v) (hc : C.truthy v = true) (hs : C.string? v = some tag)
    (h : uL E C rc n sc f fns (.element e :: r)
      (.dyn id (xmOf (xmlnsAttr e.attributes)) ns0 tag xv0 ks0 :: xs) c = .ok (is, c')) :
    ∃ xv ks rest, xvOf C sc (xmlnsAttr e.attributes) = .ok xv ∧
      is = .dyn id (xmOf (xmlnsAttr e.attributes)) ns0 tag xv ks :: rest := by
  cases n with
  | zero => unfold uL at h; cases h
  | succ n =>
    unfold uL at h
    replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
    obtain ⟨hp, rfl⟩ := ev_ok h1
    replace h := bind_ok h; obtain ⟨i, c2, h2, h⟩ := h
    replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨sns, xv, f', hx, rfl, rfl⟩ := planOf_dyn he ha hv hc hs hp
    cases n with
    | zero => unfold uP at h2; cases h2
    | succ n =>
      unfold uP at h2
      simp only [and_self, ↓reduceIte] at h2
      replace h2 := bind_ok h2; obtain ⟨ks, c4, h4, h2⟩ := h2
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      exact ⟨xv, ks, b, hx, rfl⟩

/-- **An update that gives another tag, or a tag where there was no element, creates a new element**
    (svelte-element.tag-change, svelte-element.tag-toggle), whose namespace is computed from the values in
    the new scope (svelte-element.ns.dynamic-xmlns, svelte-element.ns.svg-tag). -/
theorem update_new {n : Nat} {sc : Sc V} {f : FCtx} {fns : Ns} {e : Element} {r : List Node} {a : AVal}
    {v : V} {tag : String} {c c' : Nat} {x : Inst V} {xs is : List (Inst V)}
    (hx : x = .none ∨ ∃ id x0 ns0 t0 xv0 ks0, x = .dyn id x0 ns0 t0 xv0 ks0 ∧ t0 ≠ tag)
    (he : e.form = .special .element) (ha : thisVal e.attributes = some a)
    (hv : attrValue C (plain sc) a = .ok v) (hc : C.truthy v = true) (hs : C.string? v = some tag)
    (h : uL E C rc n sc f fns (.element e :: r) (x :: xs) c = .ok (is, c')) :
    ∃ xv ns ks rest, xvOf C sc (xmlnsAttr e.attributes) = .ok xv ∧
      createNs C (snsOf f (xmOf (xmlnsAttr e.attributes))) tag xv = .ok ns ∧
      is = .dyn c (xmOf (xmlnsAttr e.attributes)) ns tag xv ks :: rest := by
  cases n with
  | zero => unfold uL at h; cases h
  | succ n =>
    unfold uL at h
    replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
    obtain ⟨hp, rfl⟩ := ev_ok h1
    replace h := bind_ok h; obtain ⟨i, c2, h2, h⟩ := h
    replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    obtain ⟨sns, xv, f', hv', rfl, rfl⟩ := planOf_dyn he ha hv hc hs hp
    cases n with
    | zero => unfold uP at h2; cases h2
    | succ n =>
      unfold uP at h2
      rcases hx with rfl | ⟨id, x0, ns0, t0, xv0, ks0, rfl, hne⟩
      · obtain ⟨ns, ks, hn, rfl⟩ := mP_dyn h2
        exact ⟨xv, ns, ks, b, hv', hn, rfl⟩
      · simp only [hne, and_false, ↓reduceIte] at h2
        obtain ⟨ns, ks, hn, rfl⟩ := mP_dyn h2
        exact ⟨xv, ns, ks, b, hv', hn, rfl⟩

end

/-! ## The printed DOM -/

/-- The DOM that the command prints has every shown `svelte:element` with the identity and the namespace
    that the theorems speak about (sec-createdynamicelement step 2). -/
theorem occ_dom {V : Type} (i : Inst V) : ∀ (opt : Ns) (A : List Frame) (h : Bool), ∀ o ∈ occ opt A i,
    ∃ h', ⟨h', o.id, o.ns, localOf o.ns o.tag⟩ ∈ dom h i := by
  refine Inst.rec
    (motive_1 := fun i => ∀ opt A h, ∀ o ∈ occ opt A i, ∃ h', ⟨h', o.id, o.ns, localOf o.ns o.tag⟩ ∈ dom h i)
    (motive_2 := fun is => ∀ opt A h, ∀ o ∈ occL opt A is,
      ∃ h', ⟨h', o.id, o.ns, localOf o.ns o.tag⟩ ∈ domL h is) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · intro _ _ _ o h; cases h
  · intro id name ns kids ih opt A h o ho
    obtain ⟨h', hd⟩ := ih _ _ h o ho
    exact ⟨h', List.mem_cons_of_mem _ hd⟩
  · intro id x ns tag xv kids ih opt A h o ho
    rcases List.mem_append.mp ho with ho | ho
    · cases List.mem_singleton.mp ho
      exact ⟨h, List.mem_cons_self⟩
    · obtain ⟨h', hd⟩ := ih _ _ h o ho
      exact ⟨h', List.mem_cons_of_mem _ hd⟩
  · intro sel kids ih opt A h o ho
    cases sel <;> exact ih _ _ _ o ho
  · intro opt' kids ih opt A h o ho; exact ih _ _ _ o ho
  · intro _ _ _ o h; cases h
  · intro i is h1 h2 opt A h o ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨h', hd⟩ := h1 _ _ h o ho
      exact ⟨h', List.mem_append_left _ hd⟩
    · obtain ⟨h', hd⟩ := h2 _ _ h o ho
      exact ⟨h', List.mem_append_right _ hd⟩

/-- `occ_dom` for a state of a run. -/
theorem occs_dom {V : Type} (E : Env) (d : Comp) (s : St V) : ∀ o ∈ s.occs E d,
    ∃ h', ⟨h', o.id, o.ns, localOf o.ns o.tag⟩ ∈ domL false s.root := by
  have go : ∀ (is : List (Inst V)) (opt : Ns) (A : List Frame), ∀ o ∈ occL opt A is,
      ∃ h', ⟨h', o.id, o.ns, localOf o.ns o.tag⟩ ∈ domL false is := by
    intro is
    induction is with
    | nil => intro _ _ o h; cases h
    | cons i is ih =>
      intro opt A o ho
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨h', hd⟩ := occ_dom i _ _ false o ho
        exact ⟨h', List.mem_append_left _ hd⟩
      · obtain ⟨h', hd⟩ := ih _ _ o ho
        exact ⟨h', List.mem_append_right _ hd⟩
  exact go s.root _ _

end SvelteRender.Pkg16SpecialElements08
