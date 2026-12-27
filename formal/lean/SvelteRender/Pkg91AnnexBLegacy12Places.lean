/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: places in the instances of a run.

  * `At O P σ q path sc ns xs sc' ns' ys`: the instances `xs` of the fragment `ns` in the scope `sc` have,
    below them at `path`, the instances `ys` of the fragment `ns'` in the scope `sc'`; `q` restricts the
    nodes on the path: `inTemplate` keeps it in the template (or content, or snippet body) that it starts in,
    and `sees y` also outside of the nodes that declare the name `y`;
  * `at_lookup`: at such a place the name `y` has the binding that it has at the start;
  * `Avail`: a name is available in a fragment, with its value;
  * `CompAt`, `SlotAt`: a component element of a run with its instance, and a slot element in the template of its
    component, anywhere in it.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Values
import SvelteRender.Pkg10TemplateTags06Shows

namespace SvelteRender.Pkg91AnnexBLegacy12

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envLook bndVal)

/-- Whether the fragments below a node belong to the same template: not those below a component element, not
    what a slot element renders for its slot, and not the body of a snippet that a render tag renders. -/
def Hd.inner {V : Type} : Hd V → Bool
  | .comp | .slot true | .render => false
  | _ => true

/-- The names that a node declares for the fragments below it: those of its `let:` directives, and the context
    of an each block. -/
def binders {V : Type} : Nd V → List String
  | .el _ _ l _ _ | .slot _ l _ | .frag _ l _ => declared l
  | .each _ x _ => [x]
  | _ => []

/-- Every node. -/
def anywhere {V : Type} : Nd V → Hd V → Bool := fun _ _ => true

/-- The nodes of one template. -/
def inTemplate {V : Type} : Nd V → Hd V → Bool := fun _ hd => hd.inner

/-- The nodes of one template that do not declare `y`. -/
def sees {V : Type} (y : String) : Nd V → Hd V → Bool := fun nd hd => hd.inner && !(binders nd).contains y

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-- The fragment `ns'` with the scope `sc'` and the instances `ys` is below the fragment `ns` with the scope
    `sc` and the instances `xs`, at a path of pairs: the position of a node, and the position of a fragment
    below it (the item of an each block). All nodes on the path satisfy `q`. -/
inductive At (σ : List V) (q : Nd V → Hd V → Bool) : List (Nat × Nat) → Sc V → List (Nd V) → List (In V) →
    Sc V → List (Nd V) → List (In V) → Prop
  | here {sc : Sc V} {ns : List (Nd V)} {xs : List (In V)} : At σ q [] sc ns xs sc ns xs
  | step {path : List (Nat × Nat)} {i j : Nat} {sc sc1 sc' : Sc V} {ns ns1 ns' : List (Nd V)}
      {xs ks ys ps : List (In V)} {nd : Nd V} {id : Nat} {hd : Hd V} {own : Own}
      {parts : List (Sc V × List (Nd V))} :
      ns[i]? = some nd → xs[i]? = some (.node id hd own ps) → resolve O P σ own sc nd = .ok (hd, parts) →
      parts[j]? = some (sc1, ns1) → ps[j]? = some (.fr ks) → q nd hd = true →
      At σ q path sc1 ns1 ks sc' ns' ys → At σ q ((i, j) :: path) sc ns xs sc' ns' ys

variable {O P}

theorem shL_get {σ : List V} {sc : Sc V} : ∀ {ns : List (Nd V)} {xs : List (In V)} {i : Nat} {nd : Nd V},
    shL O P σ sc ns xs → ns[i]? = some nd → ∃ x, xs[i]? = some x ∧ shN O P σ sc nd x
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp only [shL] at h
  | n :: ns, x :: xs, 0, nd, h, hi => by simp only [shL] at h; simp at hi; subst hi; exact ⟨x, rfl, h.1⟩
  | n :: ns, x :: xs, i + 1, nd, h, hi => by
    simp only [shL] at h; simp at hi
    obtain ⟨y, h1, h2⟩ := shL_get h.2 hi
    exact ⟨y, by simpa using h1, h2⟩

theorem shPs_get {σ : List V} : ∀ {parts : List (Sc V × List (Nd V))} {ps : List (In V)} {j : Nat}
    {sc : Sc V} {ns : List (Nd V)}, shPs O P σ parts ps → parts[j]? = some (sc, ns) →
    ∃ ks, ps[j]? = some (.fr ks) ∧ shL O P σ sc ns ks
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp only [shPs] at h
  | _ :: _, .node _ _ _ _ :: _, _, _, _, h, _ => by simp only [shPs] at h
  | (s, n) :: parts, .fr ks :: ps, 0, sc, ns, h, hj => by
    simp only [shPs] at h; simp at hj; obtain ⟨rfl, rfl⟩ := hj; exact ⟨ks, rfl, h.1⟩
  | (s, n) :: parts, .fr ks :: ps, j + 1, sc, ns, h, hj => by
    simp only [shPs] at h; simp at hj
    obtain ⟨ks, h1, h2⟩ := shPs_get h.2 hj
    exact ⟨ks, by simpa using h1, h2⟩

theorem at_shows {σ : List V} {q : Nd V → Hd V → Bool} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ q path sc ns xs sc' ns' ys) (hs : shL O P σ sc ns xs) :
    shL O P σ sc' ns' ys := by
  induction h with
  | here => exact hs
  | step h1 h2 h3 h4 h5 _ _ ih =>
    obtain ⟨x, e1, e2⟩ := shL_get hs h1
    rw [h2] at e1; cases e1
    simp only [shN] at e2
    obtain ⟨⟨parts, e3, e4⟩, -⟩ := e2
    rw [h3] at e3; cases e3
    obtain ⟨ks, e5, e6⟩ := shPs_get e4 h4
    rw [h5] at e5; cases e5
    exact ih e6


/-- The fragments below a node of the same template have the received content of the node, and the binding of every
    name that the node does not declare. -/
theorem inner_parts {σ : List V} {own : Own} {sc : Sc V} {nd : Nd V} {hd : Hd V}
    {parts : List (Sc V × List (Nd V))} (h : resolve O P σ own sc nd = .ok (hd, parts))
    (hi : hd.inner = true) : ∀ p ∈ parts, p.1.up = sc.up ∧
      ∀ y, y ∉ binders nd → List.lookup y p.1.env = List.lookup y sc.env := by
  intro p hp
  have enter : ∀ (l : List (Let V)) (y : String), y ∉ declared l →
      List.lookup y (sc.enter O l).env = List.lookup y sc.env := fun l y hy =>
    lookup_skip (by rw [names_ofVals, bindLets_names]; exact hy)
  cases nd with
  | text s | snippet _ _ _ => simp only [resolve] at h; cases h; cases hp
  | expr e =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h; cases hp
  | el tag attrs lets acts kids =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    cases List.mem_singleton.1 hp; exact ⟨rfl, enter lets⟩
  | ifb t a b =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    cases List.mem_singleton.1 hp; exact ⟨rfl, fun y _ => enter [] y (by simp [declared])⟩
  | each coll ctx body =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [binders, List.mem_singleton] at hy
    simp only [itemSc, List.lookup_cons, beq_eq_false_iff_ne.2 hy]
  | comp k attrs lets kids =>
    simp only [resolve] at h
    split at h
    · split at h <;> cases h; cases hi
    · cases h
  | slot attrs lets kids =>
    simp only [resolve] at h
    split at h
    · cases h; cases hi
    · cases h; cases hi
    · cases h; cases List.mem_singleton.1 hp; exact ⟨rfl, enter lets⟩
  | frag attrs lets kids =>
    simp only [resolve] at h; cases h; cases List.mem_singleton.1 hp; exact ⟨rfl, enter lets⟩
  | render x opt args =>
    simp only [resolve] at h
    split at h
    · cases h; cases hi
    · cases h
    · obtain ⟨v, -, h⟩ := E.bind_ok h
      split at h
      · cases E.pure_ok h; cases hp
      · cases h

/-- In one template, every fragment has the same received content. -/
theorem at_up {σ : List V} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ inTemplate path sc ns xs sc' ns' ys) : sc'.up = sc.up := by
  induction h with
  | here => rfl
  | step _ _ h3 h4 _ h6 _ ih => rw [ih]; exact (inner_parts h3 h6 _ (List.mem_of_getElem? h4)).1

/-- A name has the same binding at every place of a template that no declaration on the way hides. -/
theorem at_lookup {σ : List V} {y : String} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ (sees y) path sc ns xs sc' ns' ys) :
    List.lookup y sc'.env = List.lookup y sc.env := by
  induction h with
  | here => rfl
  | step _ _ h3 h4 _ h6 _ ih =>
    simp only [sees, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h6
    rw [ih]; exact (inner_parts h3 h6.1 _ (List.mem_of_getElem? h4)).2 y h6.2

theorem look_none {σ : List V} {x : String} : ∀ {env : Sco V}, List.lookup x env = none →
    look O σ env x = .error (O.unbound x)
  | [], _ => rfl
  | (y, c) :: r, h => by
    rw [List.lookup_cons] at h
    by_cases hy : y = x
    · subst hy; simp at h
    · rw [beq_eq_false_iff_ne.2 (fun e => hy e.symm)] at h
      have := look_none (σ := σ) h
      simpa only [look, vals, List.map_cons, envLook, ite_eq_right hy] using this

/-- The value of a name depends only on its binding. -/
theorem look_of_lookup {σ : List V} {x : String} {a b : Sco V} (h : List.lookup x a = List.lookup x b) :
    look O σ a x = look O σ b x := by
  rcases e : List.lookup x b with _ | c
  · rw [look_none e, look_none (h.trans e)]
  · rw [look_lookup e, look_lookup (h.trans e)]

/-! ## Names that are available in a fragment -/

/-- An instance of an expression tag. -/
theorem expr_shown {σ : List V} {s : Sc V} {e : Rd V V} {y : In V} (h : shN O P σ s (.expr e) y) :
    ∃ id own v, y = .node id (.text (O.text v)) own [] ∧ valOf O σ (vals s.env) e = .ok v := by
  cases y with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨⟨parts, h1, h2⟩, -⟩ := h
    obtain ⟨v, h3, h1⟩ := E.bind_ok h1
    cases E.pure_ok h1
    cases ps with
    | nil => exact ⟨id, own, v, rfl, Pkg10TemplateTags06.lift_ok h3⟩
    | cons _ _ => simp only [shPs] at h2

variable (O P)

/-- The name `y` is available in the fragment `ns` with the scope `sc` and the instances `ws`, and its value (or
    the exception that reading it throws) satisfies `Q`: at every place of the fragment, at any depth, that no
    declaration of `y` on the way hides, reading `y` has a result that satisfies `Q`, and an expression tag
    `{y}` shows this value. -/
def Avail (σ : List V) (sc : Sc V) (ns : List (Nd V)) (ws : List (In V)) (y : String)
    (Q : Except V V → Prop) : Prop :=
  ∀ (path : List (Nat × Nat)) (sc1 : Sc V) (ns1 : List (Nd V)) (zs : List (In V)),
    At O P σ (sees y) path sc ns ws sc1 ns1 zs → Q (look O σ sc1.env y) ∧
      ∀ j : Nat, ns1[j]? = some (.expr (.read y .ret)) → ∃ (id : Nat) (own : Own) (u : V),
        zs[j]? = some (.node id (.text (O.text u)) own []) ∧ look O σ sc1.env y = .ok u

variable {O P}

theorem avail_of {σ : List V} {sc : Sc V} {ns : List (Nd V)} {ws : List (In V)} {y : String}
    {Q : Except V V → Prop} (h : shL O P σ sc ns ws) (hq : Q (look O σ sc.env y)) : Avail O P σ sc ns ws y Q := by
  intro path sc1 ns1 zs ha
  refine ⟨by rw [look_of_lookup (at_lookup ha)]; exact hq, fun j hj => ?_⟩
  obtain ⟨z, e1, e2⟩ := shL_get (at_shows ha h) hj
  obtain ⟨id, own, u, rfl, e3⟩ := expr_shown e2
  exact ⟨id, own, u, e1, by rw [← valOf_read]; exact e3⟩

/-! ## Component elements and slot elements of a run -/

variable (O P)

/-- In the instances `xs` of a run there is a component element with the attributes `attrs`, the directives
    `lets` and the children `kids`, in the scope `sc`; its instance has the component `C`, keeps `own`, and
    `ks` are the instances of the template. -/
inductive CompAt (props : List (Attr V)) (σ : List V) (xs : List (In V)) (sc : Sc V)
    (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V)) (C : Comp V) (own : Own)
    (ks : List (In V)) : Prop
  | mk {path : List (Nat × Nat)} {ns : List (Nd V)} {ys : List (In V)} {i id : Nat} {c : Nat} :
      At O P σ anywhere path Sc.top (root props) xs sc ns ys → ns[i]? = some (.comp c attrs lets kids) →
      ys[i]? = some (.node id .comp own [.fr ks]) → P[c]? = some C →
      CompAt props σ xs sc attrs lets kids C own ks

/-- The template of the component of such an element has a slot element with the attributes `sattrs`, the
    directives `slets` and the fallback content `fb`, in the scope `sc'`, and `x` is its instance. -/
inductive SlotAt (props : List (Attr V)) (σ : List V) (xs : List (In V)) (sc : Sc V)
    (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V)) (sc' : Sc V) (sattrs : List (Attr V))
    (slets : List (Let V)) (fb : List (Nd V)) (x : In V) : Prop
  | mk {C : Comp V} {own : Own} {ks zs : List (In V)} {path : List (Nat × Nat)} {ns : List (Nd V)}
      {j : Nat} : CompAt O P props σ xs sc attrs lets kids C own ks →
      At O P σ inTemplate path (childSc O C own sc attrs lets kids) C.tmpl ks sc' ns zs →
      ns[j]? = some (.slot sattrs slets fb) → zs[j]? = some x →
      SlotAt props σ xs sc attrs lets kids sc' sattrs slets fb x

/-- The scope of the parent for the children of a component element: that of the component element, with the
    bindings of its own directives if it has a `slot` attribute (sec-let-directive-scoping). -/
abbrev parentEnv (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V)) : Sco V :=
  (compSc O sc attrs lets).1.env

/-- The scope in which a slot element with the directives `slets` evaluates its slot props. -/
abbrev slotEnv (sc' : Sc V) (slets : List (Let V)) : Env V := vals (sc'.enter O slets).env

variable {O P}

/-- An instance with one fragment below it. -/
theorem one_part {σ : List V} {sc : Sc V} {ns : List (Nd V)} {ps : List (In V)}
    (h : shPs O P σ [(sc, ns)] ps) : ∃ ks, ps = [.fr ks] ∧ shL O P σ sc ns ks := by
  cases ps with
  | nil => simp only [shPs] at h
  | cons p ps => cases p with
    | node _ _ _ _ => simp only [shPs] at h
    | fr ks => cases ps with
      | nil => simp only [shPs, and_true] at h; exact ⟨ks, rfl, h⟩
      | cons q ps => simp only [shPs] at h; exact h.2.elim

/-- An instance of a component element. -/
theorem comp_shown {σ : List V} {sc : Sc V} {c : Nat} {attrs : List (Attr V)} {lets : List (Let V)}
    {kids : List (Nd V)} {x : In V} (h : shN O P σ sc (.comp c attrs lets kids) x) :
    ∃ C id own ks, P[c]? = some C ∧ x = .node id .comp own [.fr ks] ∧
      shL O P σ (childSc O C own sc attrs lets kids) C.tmpl ks ∧
      ∃ σ0, own.kid = kidOf O σ0 sc (.comp c attrs lets kids) := by
  cases x with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨⟨parts, h1, h2⟩, h3⟩ := h
    split at h1
    · rename_i C hC
      split at h1
      · cases h1
        obtain ⟨ks, rfl, e⟩ := one_part h2
        exact ⟨C, id, own, ks, hC, rfl, e, h3⟩
      · cases h1
    · cases h1

variable {props : List (Attr V)} {xs : List (In V)} {st : St V}

/-- The component instance at the root of a run is one, and so is that of every component element that its
    instances show. -/
theorem compAt_exists (hr : Reach O P props xs st)
    {path : List (Nat × Nat)} {sc : Sc V} {ns : List (Nd V)} {ys : List (In V)}
    (h : At O P st.cells anywhere path Sc.top (root props) xs sc ns ys) {i c : Nat} {attrs : List (Attr V)}
    {lets : List (Let V)} {kids : List (Nd V)} (hi : ns[i]? = some (.comp c attrs lets kids)) :
    ∃ C own ks, P[c]? = some C ∧ CompAt O P props st.cells xs sc attrs lets kids C own ks := by
  obtain ⟨x, e1, e2⟩ := shL_get (at_shows h (reach_shows hr)) hi
  obtain ⟨C, id, own, ks, h1, rfl, -⟩ := comp_shown e2
  exact ⟨C, own, ks, h1, .mk h hi e1 h1⟩

/-- The instance of a component element shows the template of the component in the scope `childSc`; its `kid` is
    whether `children` was truthy for some values of the state cells, those at its creation. -/
theorem CompAt.shows {ks : List (In V)} {sc : Sc V} {attrs : List (Attr V)} {lets : List (Let V)}
    {kids : List (Nd V)} {C : Comp V} {own : Own}
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (hr : Reach O P props xs st) :
    shL O P st.cells (childSc O C own sc attrs lets kids) C.tmpl ks ∧
      ∃ σ0 c, own.kid = kidOf O σ0 sc (.comp c attrs lets kids) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨x, e1, e2⟩ := shL_get (at_shows h1 (reach_shows hr)) h2
  rw [h3] at e1; cases e1
  obtain ⟨C', id, own', ks', e3, e4, e5, σ0, e6⟩ := comp_shown e2
  rw [h4] at e3; cases e3; cases e4; exact ⟨e5, σ0, _, e6⟩

/-- Every slot element that the template of a component instance shows has an instance. -/
theorem slotAt_exists {ks zs : List (In V)} (hr : Reach O P props xs st) {sc sc' : Sc V}
    {attrs sattrs : List (Attr V)} {lets slets : List (Let V)}
    {kids fb ns : List (Nd V)} {C : Comp V} {own : Own} {path : List (Nat × Nat)} {j : Nat}
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks)
    (h1 : At O P st.cells inTemplate path (childSc O C own sc attrs lets kids) C.tmpl ks sc' ns zs)
    (h2 : ns[j]? = some (.slot sattrs slets fb)) :
    ∃ x, SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x := by
  obtain ⟨x, e1, -⟩ := shL_get (at_shows h1 (h.shows hr).1) h2
  exact ⟨x, .mk h h1 h2 e1⟩

/-- **RenderSlotElement** (sec-renderslotelement) in every reachable state, for a slot element anywhere in the
    template of a component: with the slot map of the instance (`Up.fill`), it shows the content of its slot, in
    the scope of the parent; or the snippet that fills the slot, with the slot props object as its only
    argument; or its fallback content. -/
theorem slot_element (hr : Reach O P props xs st) {sc sc' : Sc V} {attrs sattrs : List (Attr V)}
    {lets slets : List (Let V)} {kids fb : List (Nd V)} {x : In V}
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) :
    ∃ id own ws, view x = viewL ws ∧ match (received O sc attrs lets kids).fill (slotName sattrs) with
      | some (.content l ns env up) => x = .node id (.slot true) own [.fr ws] ∧
          shL O P st.cells (contentSc O l env up sattrs (slotEnv O sc' slets)) ns ws
      | some (.snip ps b env up) => x = .node id (.slot true) own [.fr ws] ∧
          shL O P st.cells (snipSc O ps env up [slotObj O sattrs] (slotEnv O sc' slets)) b ws
      | none => x = .node id (.slot false) own [.fr ws] ∧ shL O P st.cells (sc'.enter O slets) fb ws := by
  obtain ⟨hc, h1, h2, h3⟩ := h
  obtain ⟨y, e1, e2⟩ := shL_get (at_shows h1 (hc.shows hr).1) h2
  rw [h3] at e1; cases e1
  have hu : sc'.up = received O sc attrs lets kids := at_up h1
  cases x with
  | fr _ => simp only [shN] at e2
  | node id hd own ps =>
    simp only [shN, resolve, hu] at e2
    obtain ⟨⟨parts, h1, h2⟩, -⟩ := e2
    split at h1 <;> rename_i hf <;> cases h1 <;> obtain ⟨ws, rfl, h4⟩ := one_part h2 <;>
      exact ⟨id, own, ws, by simp [view, Hd.html, viewL], by rw [hf]; exact ⟨rfl, h4⟩⟩

end

end SvelteRender.Pkg91AnnexBLegacy12
