/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: the requirements of slot elements and slot content
  (sec-legacy-slots) in the reachable states of a run.

  `CompAt` is a component element and its instance, anywhere in the run; `SlotAt` is a slot element in the
  template of that component, anywhere in the template (in elements, branches, items, the fallback of other
  slot elements, and the slot content that this template passes to other components), and its instance.
  `Pkg91AnnexBLegacy11Where.lean` proves that every slot element of a run is one.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11Props
import SvelteRender.Pkg10TemplateTags06Shows

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells)

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-! ## Component elements and slot elements of a run -/

/-- In the instances `xs` of a run there is a component element with the attributes `attrs`, the directives
    `lets` and the children `kids`, in the scope `sc`; its instance has the component `C`, the state cells
    `own` and the instances `ks` of the template. -/
inductive CompAt (props : List (Attr V)) (σ : List V) (xs : List (In V)) (sc : Sc V)
    (attrs : List (Attr V)) (lets : List Let) (kids : List (Nd V)) (C : Comp V) (own : List Nat)
    (ks : List (In V)) : Prop
  | mk {path : List (Nat × Nat)} {ns : List (Nd V)} {ys : List (In V)} {i id : Nat} {c : Nat} :
      At O P σ false path Sc.top (root props) xs sc ns ys → ns[i]? = some (.comp c attrs lets kids) →
      ys[i]? = some (.node id .comp own [.fr ks]) → P[c]? = some C →
      CompAt props σ xs sc attrs lets kids C own ks

/-- The nodes directly below a node in a template. -/
def kidsOf : Nd V → List (Nd V)
  | .el _ _ _ _ k | .comp _ _ _ k | .slot _ _ k | .frag _ _ k | .each _ _ k => k
  | .ifb _ a b => a ++ b
  | _ => []

/-- A node of a template, at any depth. -/
inductive Within : Nd V → List (Nd V) → Prop
  | here {k : Nd V} {ns : List (Nd V)} : k ∈ ns → Within k ns
  | deep {k m : Nd V} {ns : List (Nd V)} : Within m ns → k ∈ kidsOf m → Within k ns

/-- The template of the component `C` of such an element has a slot element with the attributes `sattrs`, the
    directives `slets` and the fallback content `fb`, and `x` is an instance of it, in the scope `sc'` of
    the component instance: the content that `sc'` has received is that of the instance. The slot element
    can be anywhere in the template, also in slot content that the template passes to another component,
    whose slot elements then render it. -/
inductive SlotAt (props : List (Attr V)) (σ : List V) (xs : List (In V)) (sc : Sc V)
    (attrs : List (Attr V)) (lets : List Let) (kids : List (Nd V)) (sc' : Sc V) (sattrs : List (Attr V))
    (slets : List Let) (fb : List (Nd V)) (x : In V) : Prop
  | mk {C : Comp V} {own : List Nat} {ks zs : List (In V)} {path : List (Nat × Nat)} {ns : List (Nd V)}
      {j : Nat} : CompAt O P props σ xs sc attrs lets kids C own ks →
      At O P σ false path Sc.top (root props) xs sc' ns zs →
      sc'.up = (childSc O C own sc attrs lets kids).up → Within (.slot sattrs slets fb) C.tmpl →
      ns[j]? = some (.slot sattrs slets fb) → zs[j]? = some x →
      SlotAt props σ xs sc attrs lets kids sc' sattrs slets fb x

/-- The scope of the parent for the children of a component element: that of the component element, with the
    bindings of its own directives if it has a `slot` attribute (sec-let-directive-scoping). -/
abbrev parentEnv (sc : Sc V) (attrs : List (Attr V)) (lets : List Let) : Env V :=
  (compSc O sc attrs lets).1.env

/-- The directives of a component element that apply to the content of its slot `n`: only the default slot has
    any (sec-let-directive-scoping). -/
def slotLets (sc : Sc V) (attrs : List (Attr V)) (lets : List Let) (n : String) : List Let :=
  if n = "default" then (compSc O sc attrs lets).2 else []

/-- The scope of slot content: that of the parent, with the slot props of the slot element `sattrs` in the
    scope `sc'`. -/
def slotSc (sc : Sc V) (attrs : List (Attr V)) (lets : List Let) (sc' : Sc V) (sattrs : List (Attr V))
    (slets : List Let) : Sc V :=
  contentSc O (slotLets O sc attrs lets (slotName sattrs)) (parentEnv O sc attrs lets) sc.up sattrs
    (sc'.enter O slets).env

variable {O P}

/-- An instance of a component element. -/
theorem comp_shown {σ : List V} {sc : Sc V} {c : Nat} {attrs : List (Attr V)} {lets : List Let}
    {kids : List (Nd V)} {x : In V} (h : shN O P σ sc (.comp c attrs lets kids) x) :
    ∃ C id own ks, P[c]? = some C ∧ x = .node id .comp own [.fr ks] ∧ own.length = C.state.length ∧
      shL O P σ (childSc O C own sc attrs lets kids) C.tmpl ks := by
  cases x with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨parts, h1, h2⟩ := h
    split at h1
    · rename_i C hC
      split at h1
      · rename_i hl
        cases h1
        obtain ⟨ks, e1, e2⟩ := shPs_get h2 (j := 0) rfl
        cases ps with
        | nil => simp at e1
        | cons p ps =>
          simp at e1; subst e1
          cases ps with
          | nil => exact ⟨C, id, own, ks, hC, rfl, hl, e2⟩
          | cons q ps => simp only [shPs] at h2; exact h2.2.elim
      · cases h1
    · cases h1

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

/-- The component instance at the root of a run is one, and so is that of every component element that its
    instances show. -/
theorem compAt_exists {props : List (Attr V)} {xs : List (In V)} {st : St V} (hr : Reach O P props xs st)
    {path : List (Nat × Nat)} {sc : Sc V} {ns : List (Nd V)} {ys : List (In V)}
    (h : At O P st.cells false path Sc.top (root props) xs sc ns ys) {i c : Nat} {attrs : List (Attr V)}
    {lets : List Let} {kids : List (Nd V)} (hi : ns[i]? = some (.comp c attrs lets kids)) :
    ∃ C own ks, P[c]? = some C ∧ CompAt O P props st.cells xs sc attrs lets kids C own ks := by
  obtain ⟨x, e1, e2⟩ := shL_get (at_shows h (reach_good hr).shows) hi
  obtain ⟨C, id, own, ks, h1, rfl, -, -⟩ := comp_shown e2
  exact ⟨C, own, ks, h1, .mk h hi e1 h1⟩

theorem CompAt.shows {props : List (Attr V)} {xs ks : List (In V)} {st : St V} {sc : Sc V}
    {attrs : List (Attr V)} {lets : List Let} {kids : List (Nd V)} {C : Comp V} {own : List Nat}
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (hr : Reach O P props xs st) :
    shL O P st.cells (childSc O C own sc attrs lets kids) C.tmpl ks := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨x, e1, e2⟩ := shL_get (at_shows h1 (reach_good hr).shows) h2
  rw [h3] at e1; cases e1
  obtain ⟨C', id, own', ks', e3, e4, -, e5⟩ := comp_shown e2
  rw [h4] at e3; cases e3; cases e4; exact e5

/-- The template of a component instance is a position of the run. -/
theorem CompAt.at {props : List (Attr V)} {xs ks : List (In V)} {st : St V} {sc : Sc V}
    {attrs : List (Attr V)} {lets : List Let} {kids : List (Nd V)} {C : Comp V} {own : List Nat}
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks) (hr : Reach O P props xs st) :
    ∃ path, At O P st.cells false path Sc.top (root props) xs (childSc O C own sc attrs lets kids)
      C.tmpl ks := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨x, e1, e2⟩ := shL_get (at_shows h1 (reach_good hr).shows) h2
  rw [h3] at e1; cases e1
  obtain ⟨C', id, own', ks', e3, e4, e5, -⟩ := comp_shown e2
  rw [h4] at e3; cases e3; cases e4
  exact ⟨_, h1.trans (.step h2 h3 (parts := [(childSc O C own sc attrs lets kids, C.tmpl)])
    (by simp only [resolve, h4, e5, ↓reduceIte]) (j := 0) rfl rfl (fun h => by cases h) .here)⟩

/-- What a node consists of: nodes directly below it, for the same component instance; or the template of a
    component; or the content of a slot, for the component instance of the parent. -/
theorem resolve_parts {σ : List V} {own : List Nat} {sc sc1 : Sc V} {nd : Nd V} {hd : Hd V}
    {parts : List (Sc V × List (Nd V))} {ns1 : List (Nd V)} {j : Nat}
    (h : resolve O P σ own sc nd = .ok (hd, parts)) (hj : parts[j]? = some (sc1, ns1)) :
    (sc1.up = sc.up ∧ ∀ k ∈ ns1, k ∈ kidsOf nd) ∨
    (∃ c attrs lets kids C, nd = .comp c attrs lets kids ∧ P[c]? = some C ∧ hd = .comp ∧ j = 0 ∧
      sc1 = childSc O C own sc attrs lets kids ∧ ns1 = C.tmpl) ∨
    (∃ l kids env up n, hd = .slot true ∧ sc.up = .some l kids env up ∧ sc1.up = up ∧
      ns1 = content n kids) := by
  have hp := List.mem_of_getElem? hj
  cases nd with
  | text s => simp only [resolve] at h; cases h; cases hp
  | comment s => simp only [resolve] at h; cases h; cases hp
  | expr e =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h; cases hp
  | el tag attrs lets acts kids =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    cases List.mem_singleton.1 hp; exact .inl ⟨rfl, fun _ h => h⟩
  | ifb t a c =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    cases List.mem_singleton.1 hp
    refine .inl ⟨rfl, fun k hk => ?_⟩
    split at hk
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ hk
  | each coll ctx body =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨k, -, e⟩ := List.mem_map.1 hp; cases e; exact .inl ⟨rfl, fun _ h => h⟩
  | comp c attrs lets kids =>
    simp only [resolve] at h
    split at h
    · rename_i C hC
      split at h
      · cases h
        cases j with
        | zero => simp at hj; obtain ⟨rfl, rfl⟩ := hj; exact .inr (.inl ⟨c, attrs, lets, kids, C, rfl, hC, rfl, rfl, rfl, rfl⟩)
        | succ j => simp at hj
      · cases h
    · cases h
  | slot attrs lets kids =>
    simp only [resolve] at h
    split at h
    · rename_i hf
      cases h; cases List.mem_singleton.1 hp
      obtain ⟨l, ks, h1, -, h2, -⟩ := fill_some hf
      exact .inr (.inr ⟨l, ks, _, _, _, rfl, h1, rfl, h2⟩)
    · cases h; cases List.mem_singleton.1 hp; exact .inl ⟨rfl, fun _ h => h⟩
  | frag attrs lets kids =>
    simp only [resolve] at h; cases h; cases List.mem_singleton.1 hp; exact .inl ⟨rfl, fun _ h => h⟩

theorem Within.trans {k : Nd V} {ns ns' : List (Nd V)} (h : Within k ns') (hs : ∀ m ∈ ns', Within m ns) :
    Within k ns := by
  induction h with
  | here h => exact hs _ h
  | deep _ h2 ih => exact .deep (ih hs) h2

/-- The fragments of the template of one component have only nodes of this template. -/
theorem at_within {σ : List V} {path : List (Nat × Nat)} {sc sc' : Sc V} {ns ns' : List (Nd V)}
    {xs ys : List (In V)} (h : At O P σ true path sc ns xs sc' ns' ys) : ∀ k ∈ ns', Within k ns := by
  induction h with
  | here => exact fun _ h => .here h
  | step h1 _ h3 h4 _ h6 _ ih =>
    intro k hk
    refine (ih k hk).trans fun m hm => ?_
    rcases resolve_parts h3 h4 with ⟨-, h⟩ | ⟨_, _, _, _, _, -, -, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩
    · exact .deep (.here (List.mem_of_getElem? h1)) (h m hm)
    · cases h6 rfl
    · cases h6 rfl

/-- Every slot element that the template of a component instance shows has an instance. -/
theorem slotAt_exists {props : List (Attr V)} {xs ks zs : List (In V)} {st : St V}
    (hr : Reach O P props xs st) {sc sc' : Sc V} {attrs sattrs : List (Attr V)} {lets slets : List Let}
    {kids fb ns : List (Nd V)} {C : Comp V} {own : List Nat} {path : List (Nat × Nat)} {j : Nat}
    (h : CompAt O P props st.cells xs sc attrs lets kids C own ks)
    (h1 : At O P st.cells true path (childSc O C own sc attrs lets kids) C.tmpl ks sc' ns zs)
    (h2 : ns[j]? = some (.slot sattrs slets fb)) :
    ∃ x, SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x := by
  obtain ⟨x, e1, -⟩ := shL_get (at_shows h1 (h.shows hr)) h2
  obtain ⟨p, h0⟩ := h.at hr
  exact ⟨x, .mk h (h0.trans h1.any) (at_up h1) (at_within h1 _ (List.mem_of_getElem? h2)) h2 e1⟩

/-- An instance of a slot element, where the enclosing component instance has received `kids`. -/
theorem slot_shown {σ : List V} {sc' : Sc V} {sattrs : List (Attr V)} {slets l : List Let}
    {kids fb : List (Nd V)} {env : Env V} {up : Up V} {x : In V}
    (h : shN O P σ sc' (.slot sattrs slets fb) x) (hu : sc'.up = .some l kids env up) :
    ∃ id own ws, x = .node id (.slot (present (slotName sattrs) kids)) own [.fr ws] ∧
      (present (slotName sattrs) kids = true → shL O P σ
        (contentSc O (if slotName sattrs = "default" then l else []) env up sattrs (sc'.enter O slets).env)
        (content (slotName sattrs) kids) ws) ∧
      (present (slotName sattrs) kids = false → shL O P σ (sc'.enter O slets) fb ws) := by
  cases x with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve, hu, Up.fill] at h
    obtain ⟨parts, h1, h2⟩ := h
    cases hp : present (slotName sattrs) kids with
    | true =>
      rw [hp] at h1
      simp only [↓reduceIte] at h1
      cases h1
      obtain ⟨ws, rfl, h4⟩ := one_part h2
      exact ⟨id, own, ws, rfl, fun _ => h4, fun h => by cases h⟩
    | false =>
      rw [hp] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      cases h1
      obtain ⟨ws, rfl, h4⟩ := one_part h2
      exact ⟨id, own, ws, rfl, (fun h => by cases h), fun _ => h4⟩

variable {props : List (Attr V)} {xs : List (In V)} {st : St V} {sc sc' : Sc V}
  {attrs sattrs : List (Attr V)} {lets slets : List Let} {kids fb : List (Nd V)} {x : In V}

/-- RenderSlotElement (sec-renderslotelement) in every reachable state, for a slot element anywhere in the
    template of a component: with content for its slot name among the children of the component element, it
    shows that content, in the scope of the parent; without, its fallback content, in its own scope. -/
theorem slot_element (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) :
    ∃ id own ws, x = .node id (.slot (present (slotName sattrs) kids)) own [.fr ws] ∧ view x = viewL ws ∧
      (present (slotName sattrs) kids = true →
        shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content (slotName sattrs) kids) ws) ∧
      (present (slotName sattrs) kids = false → shL O P st.cells (sc'.enter O slets) fb ws) := by
  obtain ⟨-, h1, hu, -, h2, h3⟩ := h
  obtain ⟨y, e1, e2⟩ := shL_get (at_shows h1 (reach_good hr).shows) h2
  rw [h3] at e1; cases e1
  obtain ⟨id, own, ws, rfl, a, b⟩ := slot_shown e2 hu
  exact ⟨id, own, ws, rfl, by simp [view, Hd.html, viewL], a, b⟩

/-! ## Which content (legacy.slot.default, legacy.slot.named, legacy.slot.attribute) -/

/-- **legacy.slot.named.** A slot element with the name `n` renders the content that the parent passes for
    `n`: the document at its place is that of the children of the component element for `n`, in order. -/
theorem named (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {n : String}
    (hn : textAttr "name" sattrs = some n) (hp : present n kids = true) :
    ∃ ws, view x = viewL ws ∧
      shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content n kids) ws := by
  obtain ⟨id, own, ws, -, h1, h2, -⟩ := slot_element hr h
  have e : slotName sattrs = n := by simp [slotName, hn]
  rw [e] at h2
  exact ⟨ws, h1, h2 hp⟩

/-- **legacy.slot.default.** A slot element without a `name` attribute renders the default slot content. -/
theorem default (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    (hn : textAttr "name" sattrs = none) (hp : present "default" kids = true) :
    ∃ ws, view x = viewL ws ∧
      shL O P st.cells (slotSc O sc attrs lets sc' sattrs slets) (content "default" kids) ws := by
  obtain ⟨id, own, ws, -, h1, h2, -⟩ := slot_element hr h
  have e : slotName sattrs = "default" := by simp [slotName, hn]
  rw [e] at h2
  exact ⟨ws, h1, h2 hp⟩

/-- A child is in the content of a slot exactly when it belongs to it, and the content is in source order. -/
theorem content_mem {n : String} {k : Nd V} : k ∈ content n kids ↔ k ∈ kids ∧ slotOf k = n := by
  simp [content, List.mem_filter]

theorem content_order (n : String) (kids : List (Nd V)) : (content n kids).Sublist kids :=
  List.filter_sublist

theorem present_iff {n : String} : present n kids = true ↔ ∃ k ∈ kids, slotOf k = n ∧ renders k = true := by
  simp [present, content]

/-- The start tag of a node that can have a `slot` attribute. -/
def tagOf : Nd V → Option (List (Attr V))
  | .el _ a _ _ _ | .comp _ a _ _ | .slot a _ _ | .frag a _ _ => some a
  | _ => none

theorem slotOf_eq (k : Nd V) :
    slotOf k = (((tagOf k).bind (textAttr "slot"))).getD "default" := by
  cases k <;> rfl

/-- **legacy.slot.attribute.** A direct child with `slot="m"` that renders something is shown by every slot
    element for `m` (`slot="default"`: by those of the default slot), in the scope of the parent, and by no
    other: what a slot element shows for a present slot are only children that belong to its slot. -/
theorem slot_attribute (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {k : Nd V} (hk : k ∈ kids)
    {a : List (Attr V)} {m : String} (ha : tagOf k = some a) (hs : textAttr "slot" a = some m)
    (hv : renders k = true) :
    (slotName sattrs = m → ∃ (ws : List (In V)) (j : Nat) (y : In V), view x = viewL ws ∧ (content m kids)[j]? = some k ∧
      ws[j]? = some y ∧ shN O P st.cells (slotSc O sc attrs lets sc' sattrs slets) k y) ∧
    (slotName sattrs ≠ m → k ∉ content (slotName sattrs) kids) := by
  have hm : slotOf k = m := by simp [slotOf_eq, ha, hs]
  refine ⟨fun e => ?_, fun e hc => e ((content_mem.1 hc).2.symm.trans hm)⟩
  obtain ⟨id, own, ws, -, h1, h2, -⟩ := slot_element hr h
  rw [e] at h2
  have hc := h2 (present_iff.2 ⟨k, hk, hm, hv⟩)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (content_mem.2 ⟨hk, hm⟩)
  obtain ⟨y, e1, e2⟩ := shL_get hc hj
  exact ⟨ws, j, y, h1, hj, e1, e2⟩

/-! ## Fallback content (legacy.slot.fallback) and comments (legacy.slot.comments) -/

/-- **legacy.slot.fallback.** A slot element renders its fallback content exactly when no child of the
    component element that belongs to its slot renders anything; then the document at its place is that of
    the fallback content, evaluated in the scope of the slot element. -/
theorem fallback (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) :
    ((∃ id own ws, x = .node id (.slot false) own [.fr ws]) ↔
        ∀ k ∈ kids, slotOf k = slotName sattrs → renders k = false) ∧
      ((∀ k ∈ kids, slotOf k = slotName sattrs → renders k = false) →
        ∃ ws, view x = viewL ws ∧ shL O P st.cells (sc'.enter O slets) fb ws) := by
  obtain ⟨id, own, ws, rfl, h1, -, h2⟩ := slot_element hr h
  have key : present (slotName sattrs) kids = false ↔
      ∀ k ∈ kids, slotOf k = slotName sattrs → renders k = false := by
    rw [← Bool.not_eq_true, present_iff]
    constructor
    · intro h k hk hs; rw [← Bool.not_eq_true]; exact fun hr => h ⟨k, hk, hs, hr⟩
    · rintro h ⟨k, hk, hs, hr⟩; rw [h k hk hs] at hr; cases hr
  refine ⟨⟨?_, fun h => ⟨id, own, ws, by rw [key.2 h]⟩⟩, fun h => ⟨ws, h1, h2 (key.2 h)⟩⟩
  rintro ⟨id', own', ws', e⟩
  simp only [In.node.injEq, Hd.slot.injEq] at e
  exact key.1 e.2.1

/-- What a source child is when it puts nothing in the default slot: white space text, a comment that is not
    preserved, or a node of another slot. -/
def Empty (preserve : Bool) : Src V → Prop
  | .text s => blank s = true
  | .comment _ => preserve = false
  | .el tag a _ _ _ => tag ≠ "svelte:fragment" ∧ ∃ m, textAttr "slot" a = some m ∧ m ≠ "default"
  | .comp _ a _ _ => ∃ m, textAttr "slot" a = some m ∧ m ≠ "default"
  | _ => False

theorem classify_append (p sh : Bool) : ∀ a b : List (Src V),
    classify p sh (a ++ b) = classify p sh a ++ classify p sh b
  | [], _ => rfl
  | x :: a, b => by simp [classify, classify_append p sh a b]

theorem mem_classify {p sh : Bool} {k : Nd V} : ∀ {l : List (Src V)},
    k ∈ classify p sh l ↔ ∃ s ∈ l, k ∈ classifyN p sh s
  | [] => by simp [classify]
  | s :: l => by simp [classify, mem_classify (l := l)]

/-- Default slot content of white space text, comments that are not preserved, and nodes of other slots is no
    content (sec-slot-attribute). -/
theorem empty_absent {p sh : Bool} {src : List (Src V)} (h : ∀ s ∈ src, Empty p s) :
    ∀ k ∈ classify p sh src, slotOf k = "default" → renders k = false := by
  intro k hk hs
  obtain ⟨s, h1, h2⟩ := mem_classify.1 hk
  have he := h s h1
  cases s with
  | text t =>
    simp only [classifyN, List.mem_singleton] at h2; subst h2
    simp only [Empty] at he; simp [renders, solid, he]
  | comment t => simp only [Empty] at he; subst he; simp [classifyN] at h2
  | el tag a l acts ks =>
    obtain ⟨h3, m, h4, h5⟩ := he
    simp only [classifyN, ite_eq_right h3] at h2
    split at h2 <;> simp only [List.mem_singleton] at h2 <;> subst h2 <;>
      simp [slotOf, h4] at hs <;> exact absurd hs h5
  | comp c a l ks =>
    obtain ⟨m, h4, h5⟩ := he
    simp only [classifyN, List.mem_singleton] at h2; subst h2
    simp [slotOf, h4] at hs; exact absurd hs h5
  | expr _ | ifb _ _ _ | each _ _ _ => exact he.elim

/-- **legacy.slot.fallback, legacy.slot.comments.** When the source children of a component element are white
    space text, comments (without `preserveComments`) and nodes of other slots, a slot element of the default
    slot renders its fallback content. -/
theorem fallback_empty (hr : Reach O P props xs st) {p sh : Bool} {src : List (Src V)}
    (h : SlotAt O P props st.cells xs sc attrs lets (classify p sh src) sc' sattrs slets fb x)
    (hn : slotName sattrs = "default") (he : ∀ s ∈ src, Empty p s) :
    ∃ id own ws, x = .node id (.slot false) own [.fr ws] ∧ view x = viewL ws ∧
      shL O P st.cells (sc'.enter O slets) fb ws := by
  obtain ⟨id, own, ws, rfl, h1, -, h2⟩ := slot_element hr h
  have hp : present (slotName sattrs) (classify p sh src) = false := by
    rw [hn, ← Bool.not_eq_true, present_iff]
    rintro ⟨k, hk, hs, hr⟩
    rw [empty_absent he k hk hs] at hr; cases hr
  exact ⟨id, own, ws, by rw [hp], h1, h2 hp⟩

/-- **legacy.slot.comments, preserved.** With `preserveComments`, a comment that is a direct child of a
    component element is a node of the default slot: a slot element of the default slot shows it, and not its
    fallback content. -/
theorem comment_preserved (hr : Reach O P props xs st) {sh : Bool} {src : List (Src V)}
    (h : SlotAt O P props st.cells xs sc attrs lets (classify true sh src) sc' sattrs slets fb x)
    (hn : slotName sattrs = "default") {t : String} (hc : .comment t ∈ src) :
    ∃ id own ws, x = .node id (.slot true) own [.fr ws] ∧ view x = viewL ws ∧
      ∃ (j : Nat) (id' : Nat) (own' : List Nat), ws[j]? = some (.node id' (.comment t) own' []) := by
  obtain ⟨id, own, ws, rfl, h1, h2, -⟩ := slot_element hr h
  have hm : (.comment t : Nd V) ∈ classify true sh src := mem_classify.2 ⟨_, hc, by simp [classifyN]⟩
  have hp : present (slotName sattrs) (classify true sh src) = true := by
    rw [hn]; exact present_iff.2 ⟨_, hm, rfl, rfl⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (content_mem.2 ⟨hm, hn ▸ rfl⟩ :
    (.comment t : Nd V) ∈ content (slotName sattrs) (classify true sh src))
  obtain ⟨y, e1, e2⟩ := shL_get (h2 hp) hj
  refine ⟨id, own, ws, by rw [hp], h1, j, ?_⟩
  cases y with
  | fr _ => simp only [shN] at e2
  | node id' hd own' ps =>
    simp only [shN, resolve] at e2
    obtain ⟨parts, e3, e4⟩ := e2
    cases e3
    cases ps with
    | nil => exact ⟨id', own', e1⟩
    | cons _ _ => simp only [shPs] at e4

/-- Whether a source node is no comment. -/
def noComment : Src V → Bool
  | .comment _ => false
  | _ => true

/-- **legacy.slot.comments, not preserved.** Without `preserveComments`, a comment among the children of a
    component element makes no difference: the children are the same as without it, so it makes no slot
    present. -/
theorem comment_dropped (sh : Bool) : ∀ src : List (Src V),
    classify false sh src = classify false sh (src.filter noComment)
  | [] => rfl
  | s :: src => by
    cases s <;> simp [classify, classifyN, noComment, List.filter_cons, comment_dropped sh src]

/-! ## The scope of slot content (legacy.slot.content-scope) -/

/-- An instance of an expression tag. -/
theorem expr_shown {σ : List V} {s : Sc V} {e : Rd V V} {y : In V} (h : shN O P σ s (.expr e) y) :
    ∃ id own v, y = .node id (.text (O.text v)) own [] ∧ valOf O σ s.env e = .ok v := by
  cases y with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨parts, h1, h2⟩ := h
    obtain ⟨v, h3, h1⟩ := E.bind_ok h1
    cases E.pure_ok h1
    cases ps with
    | nil => exact ⟨id, own, v, rfl, Pkg10TemplateTags06.lift_ok h3⟩
    | cons _ _ => simp only [shPs] at h2

theorem slotSc_look {σ : List V} {y : String}
    (hy : y ∉ (slotLets O sc attrs lets (slotName sattrs)).map (·.2)) :
    look O σ (slotSc O sc attrs lets sc' sattrs slets).env y = look O σ (parentEnv O sc attrs lets) y :=
  content_look hy _

/-- **legacy.slot.content-scope.** In every reachable state, so after every flush, an expression tag `{y}` in
    the content of a slot shows the present value that the name `y` has for the parent, when `y` is not a
    name of a `let:` directive of the component element: nothing in the scope of the child or of the slot
    element is involved. -/
theorem content_scope (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {j : Nat} {y : String}
    (hj : (content (slotName sattrs) kids)[j]? = some (.expr (.read y .ret)))
    (hy : y ∉ (slotLets O sc attrs lets (slotName sattrs)).map (·.2)) :
    ∃ (ws : List (In V)) (id : Nat) (own : List Nat) (v : V), view x = viewL ws ∧ ws[j]? = some (.node id (.text (O.text v)) own []) ∧
      look O st.cells (parentEnv O sc attrs lets) y = .ok v := by
  obtain ⟨id, own, ws, -, h1, h2, -⟩ := slot_element hr h
  have hm := content_mem.1 (List.mem_of_getElem? hj)
  obtain ⟨z, e1, e2⟩ := shL_get (h2 (present_iff.2 ⟨_, hm.1, hm.2, rfl⟩)) hj
  obtain ⟨id', own', v, rfl, e3⟩ := expr_shown e2
  rw [valOf_read, slotSc_look hy] at e3
  exact ⟨ws, id', own', v, h1, e1, e3⟩

/-- The present value of a state cell after an assignment to it and a flush. -/
theorem cell_after {n : Nat} {xs' : List (In V)} {st' : St V} (hr : Reach O P props xs st) {c : Nat} {v : V}
    (hc : c < st.cells.length)
    (hu : uL O P n Sc.top (root props) xs (st.write [(c, v)]) = .ok (xs', st')) : st'.cells[c]? = some v := by
  obtain ⟨-, w⟩ := (flush_spec n).1 _ _ _ _ _ _ (by simp [top_cells])
    (by rw [write_length]; exact (reach_good hr).own_lt) hu
  obtain ⟨vs, e⟩ := w.cells
  rw [e, List.getElem?_append_left (by rw [write_length]; exact hc)]
  simp [St.write, hc]

/-- **legacy.slot.content-scope, updates.** After an assignment of `v` to a state variable `y` of the parent
    and a flush, the content `{y}` of a slot of the child shows `v`. -/
theorem content_updates {n : Nat} {xs' : List (In V)} {st' : St V} (hr : Reach O P props xs st) {c : Nat}
    {v : V} (hc : c < st.cells.length)
    (hu : uL O P n Sc.top (root props) xs (st.write [(c, v)]) = .ok (xs', st'))
    (h : SlotAt O P props st'.cells xs' sc attrs lets kids sc' sattrs slets fb x) {j : Nat} {y : String}
    (hj : (content (slotName sattrs) kids)[j]? = some (.expr (.read y .ret)))
    (hy : y ∉ (slotLets O sc attrs lets (slotName sattrs)).map (·.2))
    (hv : (parentEnv O sc attrs lets).lookup y = some (.cell c)) :
    ∃ (ws : List (In V)) (id : Nat) (own : List Nat), view x = viewL ws ∧ ws[j]? = some (.node id (.text (O.text v)) own []) := by
  obtain ⟨ws, id, own, w, h1, h2, h3⟩ := content_scope (.flush _ hr hu) h hj hy
  rw [look_cell hv, cell_after hr hc hu] at h3
  cases h3
  exact ⟨ws, id, own, h1, h2⟩

/-! ## Slot props (legacy.slot.props, legacy.slot.props-reactive) -/

/-- **legacy.slot.props.** In every reachable state, an expression tag `{y}` in default slot content, where the
    component element has `let:p={y}`, shows the present value of the slot prop `p` of the slot element that
    renders it, evaluated in the scope of the slot element. (`slotProp_attr`, `slotProp_spread` and
    `slotProp_none` say what this value is.) -/
theorem slot_props (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {j : Nat} {p y : String}
    (hj : (content (slotName sattrs) kids)[j]? = some (.expr (.read y .ret)))
    (hy : (p, y) ∈ slotLets O sc attrs lets (slotName sattrs))
    (hn : ((slotLets O sc attrs lets (slotName sattrs)).map (·.2)).Nodup) :
    ∃ (ws : List (In V)) (id : Nat) (own : List Nat) (v : V), view x = viewL ws ∧ ws[j]? = some (.node id (.text (O.text v)) own []) ∧
      valOf O st.cells (sc'.enter O slets).env (slotProp O sattrs p) = .ok v := by
  obtain ⟨id, own, ws, -, h1, h2, -⟩ := slot_element hr h
  have hm := content_mem.1 (List.mem_of_getElem? hj)
  obtain ⟨z, e1, e2⟩ := shL_get (h2 (present_iff.2 ⟨_, hm.1, hm.2, rfl⟩)) hj
  obtain ⟨id', own', v, rfl, e3⟩ := expr_shown e2
  rw [valOf_read] at e3
  refine ⟨ws, id', own', v, h1, e1, ?_⟩
  rw [← e3]
  exact (let_value _ hy hn).symm

/-- **legacy.slot.props, anywhere in the content.** In the scope of default slot content, so in every element,
    block, attribute and component prop of it, the local name of a `let:` directive of the component element
    has the value of the slot prop. -/
theorem slotSc_let {σ : List V} {p y : String} (hy : (p, y) ∈ slotLets O sc attrs lets (slotName sattrs))
    (hn : ((slotLets O sc attrs lets (slotName sattrs)).map (·.2)).Nodup) :
    look O σ (slotSc O sc attrs lets sc' sattrs slets).env y =
      valOf O σ (sc'.enter O slets).env (slotProp O sattrs p) := let_value _ hy hn

/-- **legacy.slot.props, other slots.** An element in the content of a slot, of any name, with the directive
    `let:p={z}` shows in its content `{z}` the present value of the slot prop `p` of the slot element that
    renders it. -/
theorem slot_props_element (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {tag : String}
    {a : List (Attr V)} {l : List Let} {acts : List (String × Rd V V)} {k : List (Nd V)}
    (hk : .el tag a l acts k ∈ kids) (hm : (textAttr "slot" a).getD "default" = slotName sattrs) {i : Nat}
    {p z : String} (hi : k[i]? = some (.expr (.read z .ret))) (hz : (p, z) ∈ l)
    (hn : (l.map (·.2)).Nodup) :
    ∃ (ws : List (In V)) (j id id' : Nat) (own own' : List Nat) (as : List (String × String)) (env : Env V)
      (ks : List (In V)) (v : V), view x = viewL ws ∧
      ws[j]? = some (.node id (.el tag as env acts) own [.fr ks]) ∧
      ks[i]? = some (.node id' (.text (O.text v)) own' []) ∧
      valOf O st.cells (sc'.enter O slets).env (slotProp O sattrs p) = .ok v := by
  obtain ⟨-, -, ws, -, h1, h2, -⟩ := slot_element hr h
  have hc := content_mem.2 ⟨hk, (hm : slotOf (.el tag a l acts k) = _)⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  obtain ⟨y, e1, e2⟩ := shL_get (h2 (present_iff.2 ⟨_, hk, hm, rfl⟩)) hj
  cases y with
  | fr _ => simp only [shN] at e2
  | node id hd own ps =>
    simp only [shN, resolve] at e2
    obtain ⟨parts, e3, e4⟩ := e2
    obtain ⟨as, -, e3⟩ := E.bind_ok e3
    cases E.pure_ok e3
    obtain ⟨ks, rfl, e5⟩ := one_part e4
    obtain ⟨w, e6, e7⟩ := shL_get e5 hi
    obtain ⟨id', own', v, rfl, e8⟩ := expr_shown e7
    rw [valOf_read] at e8
    exact ⟨ws, j, id, id', own, own', as, _, ks, v, h1, e1, e6, by rw [← e8]; exact (let_value _ hz hn).symm⟩

/-- **legacy.slot.props-reactive.** After an assignment of `v` to a state variable `z` that the slot element
    `<slot p={z}>` passes, and a flush, the content `{y}` with `let:p={y}` shows `v`. -/
theorem slot_props_update {n : Nat} {xs' : List (In V)} {st' : St V} (hr : Reach O P props xs st) {c : Nat}
    {v : V} (hc : c < st.cells.length)
    (hu : uL O P n Sc.top (root props) xs (st.write [(c, v)]) = .ok (xs', st'))
    (h : SlotAt O P props st'.cells xs' sc attrs lets kids sc' sattrs slets fb x) {j : Nat} {p y z : String}
    (hj : (content (slotName sattrs) kids)[j]? = some (.expr (.read y .ret)))
    (hy : (p, y) ∈ slotLets O sc attrs lets (slotName sattrs))
    (hn : ((slotLets O sc attrs lets (slotName sattrs)).map (·.2)).Nodup)
    (ha : .named p (.expr (.read z .ret)) ∈ sattrs) (hd : (names sattrs).Nodup) (h1 : p ≠ "name")
    (h2 : p ≠ "slot") (hs : ∀ e, .spread e ∉ sattrs)
    (hv : (sc'.enter O slets).env.lookup z = some (.cell c)) :
    ∃ (ws : List (In V)) (id : Nat) (own : List Nat), view x = viewL ws ∧ ws[j]? = some (.node id (.text (O.text v)) own []) := by
  obtain ⟨ws, id, own, w, e1, e2, e3⟩ := slot_props (.flush _ hr hu) h hj hy hn
  rw [slotProp_attr hd ha h1 h2 (fun e he => absurd he (hs e))] at e3
  simp only [avRd] at e3
  rw [valOf_read, look_cell hv, cell_after hr hc hu] at e3
  cases e3
  exact ⟨ws, id, own, e1, e2⟩

/-! ## Instances (legacy.slot.multiple) -/

/-- **legacy.slot.multiple, own instances.** Two instances of nodes of one fragment, or of two items of an each
    block, with everything below them share no node and no state cell; two slot elements at different places
    that are not one in the other are below two such instances, or are them. -/
theorem instances_distinct (hr : Reach O P props xs st) {path : List (Nat × Nat)} {ns : List (Nd V)}
    {ys : List (In V)} (h : At O P st.cells false path Sc.top (root props) xs sc ns ys) :
    (∀ (i j : Nat) (y z : In V), i ≠ j → ys[i]? = some y → ys[j]? = some z →
      (∀ c ∈ ids y, c ∉ ids z) ∧ ∀ c ∈ owned y, c ∉ owned z) ∧
    (∀ (k id : Nat) (hd : Hd V) (own : List Nat) (ps : List (In V)) (i j : Nat) (y z : In V),
      ys[k]? = some (.node id hd own ps) → i ≠ j → ps[i]? = some y → ps[j]? = some z →
      (∀ c ∈ ids y, c ∉ ids z) ∧ ∀ c ∈ owned y, c ∉ owned z) := by
  have g := reach_good hr
  have n1 := (at_ids h).nodup g.ids_nodup
  have n2 := (at_apart h ⟨by simp [top_cells], g.own_nodup⟩).1.nodup
  refine ⟨fun i j y z hij h1 h2 => ⟨ids_disjoint n1 hij h1 h2, owned_disjoint n2 hij h1 h2⟩,
    fun k id hd own ps i j y z hk hij h1 h2 => ?_⟩
  have m1 := (ids_get hk).nodup n1
  have m2 := (owned_get hk).nodup n2
  simp only [ids, List.nodup_cons, owned, List.nodup_append] at m1 m2
  exact ⟨ids_disjoint m1.2 hij h1 h2, owned_disjoint m2.2.1 hij h1 h2⟩

/-- **legacy.slot.multiple, independent updates.** An assignment to state cells of the component instances
    below one instance `y` of a fragment (the variables of components in the content that one slot element
    renders) and a flush leave every other instance `z` of the fragment, with everything below it, as it is.
    The same holds for two items `y` and `z` of an each block. -/
theorem instances_independent (hr : Reach O P props xs st) {path : List (Nat × Nat)} {ns : List (Nd V)}
    {ys : List (In V)} (h : At O P st.cells false path Sc.top (root props) xs sc ns ys)
    {ws : List (Nat × V)} {n : Nat} {xs' : List (In V)} {st' : St V}
    (hu : uL O P n Sc.top (root props) xs (st.write ws) = .ok (xs', st')) :
    (∀ (i j : Nat) (y z : In V), i ≠ j → ys[i]? = some y → ys[j]? = some z → (∀ w ∈ ws, w.1 ∈ owned y) →
      ∃ ys', At O P st'.cells false path Sc.top (root props) xs' sc ns ys' ∧ ys'[j]? = some z) ∧
    (∀ (k id : Nat) (hd : Hd V) (own : List Nat) (ps : List (In V)) (i j : Nat) (y z : In V),
      ys[k]? = some (.node id hd own ps) → i ≠ j → ps[i]? = some y → ps[j]? = some z →
      (∀ w ∈ ws, w.1 ∈ owned y) →
      ∃ ys' ps', At O P st'.cells false path Sc.top (root props) xs' sc ns ys' ∧
        ys'[k]? = some (.node id hd own ps') ∧ ps'[j]? = some z) := by
  have g := reach_good hr
  have ha : Apart Sc.top xs := ⟨by simp [top_cells], g.own_nodup⟩
  have hL : st.cells.length ≤ (st.write ws).cells.length := by rw [write_length]; exact Nat.le_refl _
  have hw : ∀ y : In V, (∀ w ∈ ws, w.1 ∈ owned y) → ∀ c, c < st.cells.length → c ∉ owned y →
      st.cells[c]? = (st.write ws).cells[c]? := fun y hy c _ hc =>
    (write_other st ws (fun hm => by
      obtain ⟨w, h1, rfl⟩ := List.mem_map.1 hm; exact hc (hy w h1))).symm
  exact ⟨fun i j y z hij h1 h2 hy => sibling_kept h g.shows ha hL (by simp [top_cells]) g.own_lt h1 h2 hij
      (hw y hy) hu,
    fun k id hd own ps i j y z hk hij h1 h2 hy => part_kept h g.shows ha hL (by simp [top_cells]) g.own_lt
      hk h1 h2 hij (hw y hy) hu⟩

/-! ## Forwarding (legacy.slot.forward) -/

/-- **legacy.slot.forward.** `D` is a component element in the scope `sc1` of an instance of a component `C`
    that has received `kids`, and a slot element `f` with a text `slot` attribute is a direct child of it. A
    slot element of `D` for this name renders `f`: the content that `C` received for the own slot name of
    `f`, in the scope of the parent of `C`, or the fallback content of `f` when there is none.
    (`forward_everywhere` finds `C` for every `D`.) -/
theorem forward (hr : Reach O P props xs st) {C : Comp V} {own : List Nat}
    {sc1 sc2 : Sc V} (hD : sc1.up = (childSc O C own sc attrs lets kids).up)
    {dattrs fattrs : List (Attr V)} {dlets flets : List Let} {dkids ffb : List (Nd V)}
    (h : SlotAt O P props st.cells xs sc1 dattrs dlets dkids sc2 sattrs slets fb x)
    (hf : .slot fattrs flets ffb ∈ dkids) (hs : textAttr "slot" fattrs = some (slotName sattrs)) :
    ∃ (ws : List (In V)) (j id : Nat) (own' : List Nat) (vs : List (In V)), view x = viewL ws ∧
      ws[j]? = some (.node id (.slot (present (slotName fattrs) kids)) own' [.fr vs]) ∧
      (present (slotName fattrs) kids = true →
        shL O P st.cells (slotSc O sc attrs lets (slotSc O sc1 dattrs dlets sc2 sattrs slets) fattrs flets)
          (content (slotName fattrs) kids) vs) ∧
      (present (slotName fattrs) kids = false →
        shL O P st.cells ((slotSc O sc1 dattrs dlets sc2 sattrs slets).enter O flets) ffb vs) := by
  obtain ⟨id, own1, ws, -, h1, h2, -⟩ := slot_element hr h
  have hm : slotOf (.slot fattrs flets ffb : Nd V) = slotName sattrs := by simp [slotOf, hs]
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (content_mem.2 ⟨hf, hm⟩)
  obtain ⟨y, e1, e2⟩ := shL_get (h2 (present_iff.2 ⟨_, hf, hm, rfl⟩)) hj
  have hu : (slotSc O sc1 dattrs dlets sc2 sattrs slets).up = .some (compSc O sc attrs lets).2 kids
      (compSc O sc attrs lets).1.env sc.up := hD
  obtain ⟨id', own', vs, rfl, a, b⟩ := slot_shown e2 hu
  exact ⟨ws, j, id', own', vs, h1, e1, a, b⟩

/-! ## Elements, components and fragments in slot content -/

/-- What the model needs of the values of text attributes: such a value is not nullish, and its text is the
    text. -/
def Ops.LawfulText (O : Ops V) : Prop := ∀ s, O.nullish (O.ofText s) = false ∧ O.text (O.ofText s) = s

/-- An instance of a regular element: one element, with the attributes and the content. -/
theorem el_shown {σ : List V} {s : Sc V} {tag : String} {a : List (Attr V)} {l : List Let}
    {acts : List (String × Rd V V)} {k : List (Nd V)} {y : In V} (h : shN O P σ s (.el tag a l acts k) y) :
    ∃ as ks, view y = [.el tag as (viewL ks)] ∧ evAttrs O σ (s.enter O l).env a = .ok as ∧
      shL O P σ (s.enter O l) k ks := by
  cases y with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨parts, h1, h2⟩ := h
    obtain ⟨as, h3, h1⟩ := E.bind_ok h1
    cases E.pure_ok h1
    obtain ⟨ks, rfl, h4⟩ := one_part h2
    exact ⟨as, ks, by simp [view, viewL, Hd.html], h3, h4⟩

/-- An attribute with a text value is rendered with that text. -/
theorem text_rendered (hO : O.LawfulText) {σ : List V} {env : Env V} {n s : String} :
    ∀ {a : List (Attr V)} {as : List (String × String)}, evAttrs O σ env a = .ok as →
      .named n (.text s) ∈ a → (n, s) ∈ as
  | [], _, _, h => by cases h
  | .spread _ :: _, _, h, _ => by simp only [evAttrs] at h; cases h
  | .named m v :: r, as, h, hm => by
    simp only [evAttrs] at h
    obtain ⟨w, h1, h⟩ := E.bind_ok h
    obtain ⟨as', h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      have := Pkg10TemplateTags06.lift_ok h1
      simp only [avRd, eval, Rd.run, Except.ok.injEq] at this
      subst this
      simp [hO s]
    · have := text_rendered hO h2 hm
      split
      · exact this
      · exact .tail _ this

theorem textAttr_mem {n s : String} : ∀ {a : List (Attr V)}, textAttr n a = some s → .named n (.text s) ∈ a
  | [], h => by simp [textAttr] at h
  | .spread _ :: r, h => by simp only [textAttr] at h; exact .tail _ (textAttr_mem h)
  | .named m v :: r, h => by
    simp only [textAttr] at h
    split at h
    · rename_i e; subst e
      cases v with
      | text t => simp at h; subst h; exact .head _
      | expr e => simp at h
    · exact .tail _ (textAttr_mem h)

/-- **legacy.slot-attr.rendered.** A regular element with `slot="m"` among the children of a component element is
    rendered by a slot element for `m` as this element, with the attribute `slot="m"` and its other text
    attributes. -/
theorem slot_attr_rendered (hO : O.LawfulText) (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {tag m : String}
    {a : List (Attr V)} {l : List Let} {acts : List (String × Rd V V)} {k : List (Nd V)}
    (hk : .el tag a l acts k ∈ kids) (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m) :
    ∃ (ws : List (In V)) (j : Nat) (y : In V) (as : List (String × String)) (ks : List (In V)), view x = viewL ws ∧ ws[j]? = some y ∧ view y = [.el tag as (viewL ks)] ∧
      ("slot", m) ∈ as ∧ ∀ n s, .named n (.text s) ∈ a → (n, s) ∈ as := by
  obtain ⟨ws, j, y, h1, -, h2, h3⟩ := (slot_attribute hr h hk rfl hs rfl).1 hm
  obtain ⟨as, ks, h4, h5, -⟩ := el_shown h3
  exact ⟨ws, j, y, as, ks, h1, h2, h4, text_rendered hO h5 (textAttr_mem hs),
    fun n s hn => text_rendered hO h5 hn⟩

/-- **legacy.slot.attribute-component.** A component element `d` with `slot="m"` among the children of a component
    element is rendered by a slot element for `m`, and its component `D` gets the attribute as a prop: the
    name `slot` in its props has the value `m`, unless a spread attribute has a property `slot`. -/
theorem slot_attribute_component (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {d : Nat} {m : String}
    {a : List (Attr V)} {l : List Let} {k : List (Nd V)} (hk : .comp d a l k ∈ kids)
    (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m) (hn : (names a).Nodup)
    (hp : ∀ e, .spread e ∈ a → Skips O st.cells
      (parentEnv O (slotSc O sc attrs lets sc' sattrs slets) a l) "slot" (.spread e)) :
    ∃ (ws : List (In V)) (j id : Nat) (own : List Nat) (ks : List (In V)) (D : Comp V), view x = viewL ws ∧ ws[j]? = some (.node id .comp own [.fr ks]) ∧
      P[d]? = some D ∧
      shL O P st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l k) D.tmpl ks ∧
      ("slot" ∈ D.props → "slot" ∉ D.state.map (·.1) →
        look O st.cells (childSc O D own (slotSc O sc attrs lets sc' sattrs slets) a l k).env "slot" =
          .ok (O.ofText m)) := by
  obtain ⟨ws, j, y, h1, -, h2, h3⟩ := (slot_attribute hr h hk rfl hs rfl).1 hm
  obtain ⟨D, id, own, ks, e1, rfl, -, e2⟩ := comp_shown h3
  refine ⟨ws, j, id, own, ks, D, h1, h2, e1, e2, fun hd hst => ?_⟩
  simp only [childSc]
  rw [stateEnv_look hst, propEnv_look hd]
  obtain ⟨u, w, e, hu⟩ := reverse_split hn (textAttr_mem hs)
  rw [e, propOf_skip, propOf_named]
  · rfl
  · intro z hz
    cases z with
    | named n v => exact hu _ hz n v rfl
    | spread e' =>
      exact hp e' (List.mem_reverse.1 (e ▸ List.mem_append_left _ hz))

/-- An instance of a `svelte:fragment`: only the content. -/
theorem frag_shown {σ : List V} {s : Sc V} {a : List (Attr V)} {l : List Let} {k : List (Nd V)} {y : In V}
    (h : shN O P σ s (.frag a l k) y) : ∃ ks, view y = viewL ks ∧ shL O P σ (s.enter O l) k ks := by
  cases y with
  | fr _ => simp only [shN] at h
  | node id hd own ps =>
    simp only [shN, resolve] at h
    obtain ⟨parts, h1, h2⟩ := h
    cases h1
    obtain ⟨ks, rfl, h4⟩ := one_part h2
    exact ⟨ks, by simp [view, viewL, Hd.html], h4⟩

/-- **legacy.fragment.slot.** A `svelte:fragment` with `slot="m"` among the children of a component element is
    rendered by a slot element for `m` as its content, in the scope of the parent: the document at its place
    is that of the content, without an element. -/
theorem fragment_slot (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x) {m : String}
    {a : List (Attr V)} {l : List Let} {k : List (Nd V)} (hk : .frag a l k ∈ kids)
    (hs : textAttr "slot" a = some m) (hm : slotName sattrs = m) (hv : renders (.frag a l k) = true) :
    ∃ (ws : List (In V)) (j : Nat) (y : In V) (ks : List (In V)), view x = viewL ws ∧ ws[j]? = some y ∧ view y = viewL ks ∧
      shL O P st.cells ((slotSc O sc attrs lets sc' sattrs slets).enter O l) k ks := by
  obtain ⟨ws, j, y, h1, -, h2, h3⟩ := (slot_attribute hr h hk rfl hs hv).1 hm
  obtain ⟨ks, h4, h5⟩ := frag_shown h3
  exact ⟨ws, j, y, ks, h1, h2, h4, h5⟩

/-- **legacy.fragment.default.** A `svelte:fragment` without a `slot` attribute is shown by the slot elements of
    the default slot, as its content; an expression tag `{y}` in it, where the fragment has `let:p={y}`, shows
    the present value of the slot prop `p` of the slot element that renders it. -/
theorem fragment_default (hr : Reach O P props xs st)
    (h : SlotAt O P props st.cells xs sc attrs lets kids sc' sattrs slets fb x)
    {a : List (Attr V)} {l : List Let} {k : List (Nd V)} (hk : .frag a l k ∈ kids)
    (hs : textAttr "slot" a = none) (hm : slotName sattrs = "default")
    (hv : present "default" kids = true) :
    ∃ (ws : List (In V)) (j : Nat) (y : In V) (ks : List (In V)), view x = viewL ws ∧ ws[j]? = some y ∧ view y = viewL ks ∧
      shL O P st.cells ((slotSc O sc attrs lets sc' sattrs slets).enter O l) k ks ∧
      ∀ (i : Nat) (p z : String), k[i]? = some (.expr (.read z .ret)) → (p, z) ∈ l → (l.map (·.2)).Nodup →
        ∃ id own v, ks[i]? = some (.node id (.text (O.text v)) own []) ∧
          valOf O st.cells (sc'.enter O slets).env (slotProp O sattrs p) = .ok v := by
  obtain ⟨id, own, ws, -, h1, h2, -⟩ := slot_element hr h
  rw [hm] at h2
  have ho : slotOf (.frag a l k : Nd V) = "default" := by simp [slotOf, hs]
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (content_mem.2 ⟨hk, ho⟩)
  obtain ⟨y, e1, e2⟩ := shL_get (h2 hv) hj
  obtain ⟨ks, h4, h5⟩ := frag_shown e2
  refine ⟨ws, j, y, ks, h1, e1, h4, h5, fun i p z hi hp hn => ?_⟩
  obtain ⟨w, e3, e4⟩ := shL_get h5 hi
  obtain ⟨id', own', v, rfl, e5⟩ := expr_shown e4
  rw [valOf_read] at e5
  exact ⟨id', own', v, e3, by rw [← e5]; exact (let_value _ hp hn).symm⟩

/-! ## Slot elements in a shadow root (legacy.slot.shadowroot) -/

mutual
/-- Whether there is no slot element in a node. -/
def slotFree : Nd V → Bool
  | .slot _ _ _ => false
  | .el _ _ _ _ k | .comp _ _ _ k | .frag _ _ k | .each _ _ k => slotFreeL k
  | .ifb _ a b => slotFreeL a && slotFreeL b
  | _ => true
/-- `slotFree` for a list. -/
def slotFreeL : List (Nd V) → Bool
  | [] => true
  | k :: ks => slotFree k && slotFreeL ks
end

theorem slotFreeL_append : ∀ a b : List (Nd V), slotFreeL (a ++ b) = (slotFreeL a && slotFreeL b)
  | [], _ => by simp [slotFreeL]
  | x :: a, b => by simp [slotFreeL, slotFreeL_append a b, Bool.and_assoc]

mutual
/-- No node inside a regular element with `shadowrootmode` is a slot element, at any depth. -/
theorem shadow_free (p : Bool) : ∀ l : List (Src V), slotFreeL (classify p true l) = true
  | [] => by simp [classify, slotFreeL]
  | x :: l => by simp [classify, slotFreeL_append, shadow_freeN p x, shadow_free p l]
theorem shadow_freeN (p : Bool) : ∀ x : Src V, slotFreeL (classifyN p true x) = true
  | .text s | .expr e => by simp [classifyN, slotFreeL, slotFree]
  | .comment s => by cases p <;> simp [classifyN, slotFreeL, slotFree]
  | .el tag a l acts k => by
    have := shadow_free p k
    simp only [classifyN]
    split
    · simp [slotFreeL, slotFree, this]
    · split
      · rename_i h; cases h.2
      · simp [slotFreeL, slotFree, this]
  | .comp c a l k => by simp [classifyN, slotFreeL, slotFree, shadow_free p k]
  | .ifb t a b => by simp [classifyN, slotFreeL, slotFree, shadow_free p a, shadow_free p b]
  | .each e x b => by simp [classifyN, slotFreeL, slotFree, shadow_free p b]
end

/-- **legacy.slot.shadowroot, classification.** The content of a regular element with an attribute
    `shadowrootmode` has no slot element at any depth, and a `slot` element there is a regular element with
    its attributes and content; elsewhere it is a slot element. -/
theorem shadowroot (p sh : Bool) {tag : String} {a : List (Attr V)} (l : List Let)
    (acts : List (String × Rd V V)) (k : List (Src V)) :
    (tag ≠ "svelte:fragment" → tag ≠ "slot" → hasAttr "shadowrootmode" a = true →
      classifyN p sh (.el tag a l acts k) = [.el tag a l acts (classify p true k)] ∧
        slotFreeL (classify p true k) = true) ∧
    classifyN p true (.el "slot" a l acts k) = [.el "slot" a l acts (classify p true k)] ∧
    classifyN p false (.el "slot" a l acts k) = [.slot a l (classify p false k)] := by
  refine ⟨fun h1 h2 h3 => ⟨?_, shadow_free p k⟩, ?_, ?_⟩
  · simp [classifyN, h1, h2, h3]
  · simp [classifyN]
  · simp [classifyN]

/-- **legacy.slot.shadowroot, rendering.** Such an element is rendered as an element `slot` with its attributes
    and its own content, whatever the component instance has received for a slot of its name. -/
theorem shadowroot_rendered (hr : Reach O P props xs st) {path : List (Nat × Nat)} {ns : List (Nd V)}
    {ys : List (In V)} (h : At O P st.cells false path Sc.top (root props) xs sc ns ys) {i : Nat}
    {a : List (Attr V)} {l : List Let} {acts : List (String × Rd V V)} {k : List (Nd V)}
    (hi : ns[i]? = some (.el "slot" a l acts k)) :
    ∃ y as ks, ys[i]? = some y ∧ view y = [.el "slot" as (viewL ks)] ∧
      evAttrs O st.cells (sc.enter O l).env a = .ok as ∧ shL O P st.cells (sc.enter O l) k ks := by
  obtain ⟨y, e1, e2⟩ := shL_get (at_shows h (reach_good hr).shows) hi
  obtain ⟨as, ks, h1, h2, h3⟩ := el_shown e2
  exact ⟨y, as, ks, e1, h1, h2, h3⟩

end

end SvelteRender.Pkg91AnnexBLegacy11
