/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: the references of a component whose
  shorthand bind directives are written with their value (bind.syntax.shorthand).

  `bind:x` has the reference `x` as a name of the template (`nameRefs`), `bind:x={x}` has it in the
  expression of its value. `refs_long` says that the references of the two components are the same
  up to their order and up to the role of the fragment, which `normRole` forgets for every binding
  name but `this`; `frags_long` says that the fragments of the longhand are those of the component
  and expressions that are only an identifier reference.
-/
import SvelteStatic.Pkg11Bindings01

namespace SvelteStatic.Pkg11Bindings01

open SvelteCore Ctx

/-- What every ECMAScript parser answers for an expression fragment whose whole text is one
    identifier reference: it contains that reference and nothing else, and `this` is not one. The
    rewriting `longhand` asks the oracles about such fragments (sec-bind-directive-syntax). -/
structure IdentAnswers (syn : JsSyntax) (st : JsStatic) : Prop where
  this : ∀ e, syn.shape e ≠ .identifier "this"
  references : ∀ e, e.kind = .expression → syn.shape e = .identifier e.text →
    syn.references e = [⟨e.text, e.span, .read, 0, false⟩]
  declarations : ∀ e, e.kind = .expression → syn.shape e = .identifier e.text →
    syn.declarations e = []
  await : ∀ e, e.kind = .expression → syn.shape e = .identifier e.text →
    syn.topLevelAwait e = false
  classes : ∀ e, e.kind = .expression → syn.shape e = .identifier e.text → st.classNames e = []
  labels : ∀ e, e.kind = .expression → syn.shape e = .identifier e.text → st.dollarLabels e = []

/-- The fragment of the value of a longhand: an expression that is only an identifier reference, in
    a `bind:` directive with that name. -/
def Bare (syn : JsSyntax) (f : FragOcc) : Prop :=
  f.js.kind = .expression ∧ syn.shape f.js = .identifier f.js.text ∧
    f.role = .directive .bind f.js.text ∧ f.place = .template

/-- The role of a fragment without the distinction between the value of a `bind:` directive and
    another expression, except for `bind:this`. -/
def normRole : Role → Role
  | .directive .bind n => if n = "this" then .directive .bind n else .expression
  | r => r

/-- A fragment with the role `normRole`. -/
def normOcc (f : FragOcc) : FragOcc := { f with role := normRole f.role }

/-- A reference with the role `normRole` of its fragment. -/
def norm (r : RefOcc) : RefOcc := { r with occ := normOcc r.occ }

/-- The same references up to their order and the role of their fragments (`normRole`). -/
def SameRefs (l l' : List RefOcc) : Prop := (l.map norm).Perm (l'.map norm)

/-! ## Lists -/

theorem flatMap_append_perm {α β : Type} (g h : α → List β) : ∀ l : List α,
    (l.flatMap g ++ l.flatMap h).Perm (l.flatMap (fun a => g a ++ h a))
  | [] => .refl _
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine .append_left _ ?_
    refine List.Perm.trans ?_ (.append_left _ (flatMap_append_perm g h l))
    rw [← List.append_assoc, ← List.append_assoc]
    exact .append_right _ List.perm_append_comm

theorem flatMap_perm {α β : Type} {g h : α → List β} : ∀ l : List α,
    (∀ a ∈ l, (g a).Perm (h a)) → (l.flatMap g).Perm (l.flatMap h)
  | [], _ => .refl _
  | a :: l, H => by
    simp only [List.flatMap_cons]
    exact .append (H a (List.mem_cons_self ..))
      (flatMap_perm l (fun b hb => H b (List.mem_cons_of_mem _ hb)))

theorem flatMap_flatMap {α β γ : Type} (g : α → List β) (h : β → List γ) (l : List α) :
    (l.flatMap g).flatMap h = l.flatMap (fun a => (g a).flatMap h) := List.flatMap_assoc

theorem sameRefs_append {a a' l l' : List RefOcc} (ha : a = a') (h : SameRefs l l') :
    SameRefs (a ++ l) (a' ++ l') := by
  subst ha
  unfold SameRefs at *
  rw [List.map_append, List.map_append]
  exact .append_left _ h

/-! ## Items, nodes and the walk -/

section
variable {syn : JsSyntax}

theorem longhand_name (d : Directive) : (longhand syn d).name = d.name := by
  rcases longhand_cases syn d with h | ⟨_, _, _, h⟩ <;> rw [h]

theorem longhand_kind (d : Directive) : (longhand syn d).kind = d.kind := by
  rcases longhand_cases syn d with h | ⟨_, _, _, h⟩ <;> rw [h]

theorem longhand_nameSpan (d : Directive) : (longhand syn d).nameSpan = d.nameSpan := by
  rcases longhand_cases syn d with h | ⟨_, _, _, h⟩ <;> rw [h]

theorem longhand_keeps : KeepsName (longhand syn) where
  kind d h := by rw [longhand_kind]; exact h
  name d _ := longhand_name d
  nameSpan d _ := longhand_nameSpan d
  span d _ := by rcases longhand_cases syn d with h | ⟨_, _, _, h⟩ <;> rw [h]

/-- A function that gives nothing for the fragments of a longhand gives the same for the fragments
    of an item and of the item with its shorthand written out. -/
theorem attrFrags_long {β : Type} {G : FragOcc → List β} (hG : ∀ f, Bare syn f → G f = [])
    (env : Env) (anc : List Anc) (a : AttrItem) :
    (attrFrags env anc (mapItem (longhand syn) a)).flatMap G = (attrFrags env anc a).flatMap G := by
  cases a with
  | directive d =>
    by_cases hd : d.kind = .bind
    · rw [show mapItem (longhand syn) (.directive d) = .directive (longhand syn d) from
        congrArg _ (ite_eq_left hd)]
      rcases longhand_cases syn d with h | ⟨hv, hs, _, h⟩ <;> rw [h]
      have hb := hG ⟨nameJs d, env, .template, .directive .bind d.name, anc⟩ ⟨rfl, hs, rfl, rfl⟩
      simp only [attrFrags, hd, hv, Option.elim_some, Option.elim_none, valueExprs,
        AttrValue.chunkList, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil]
      show List.flatMap G (if false = true then _ else _) = List.flatMap G (if false = true then _ else _)
      simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil, hb,
        List.append_nil]
    · rw [show mapItem (longhand syn) (.directive d) = .directive d from congrArg _ (ite_eq_right hd)]
  | _ => rfl

/-- The fragments of a node that is not an element are those of the rewritten node. -/
theorem nodeFrags_other {f : Directive → Directive} (st : JsStatic) (env : Env) (anc : List Anc)
    (n : Node) (hn : ∀ e, n ≠ .element e) :
    nodeFrags st env anc (mapNode f n) = nodeFrags st env anc n := by
  cases n with
  | element e => exact absurd rfl (hn e)
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    simp only [mapNode, mapIf, nodeFrags, mapBranches_eq, List.map_map]
    congr 1
    funext br
    cases br; rfl
  | eachBlock b =>
    have he := eachFrame_map (f := f) st b
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [mapNode, nodeFrags, he]
    rfl
  | awaitBlock b =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    rcases th with _ | ⟨p1, b1, i1, s1⟩ <;> rcases ca with _ | ⟨p2, b2, i2, s2⟩ <;>
      simp only [mapNode, mapAwait, mapClause, nodeFrags, Option.elim_some,
        Option.elim_none] <;> rfl
  | snippetBlock b =>
    cases b; rfl
  | keyBlock b => cases b; rfl
  | _ => rfl

theorem nodeFrags_long {β : Type} {G : FragOcc → List β} (hG : ∀ f, Bare syn f → G f = [])
    (st : JsStatic) (env : Env) (anc : List Anc) (n : Node) :
    (nodeFrags st env anc (mapNode (longhand syn) n)).flatMap G =
      (nodeFrags st env anc n).flatMap G := by
  by_cases h : ∃ e, n = .element e
  · obtain ⟨e, rfl⟩ := h
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [mapNode, mapElement, nodeFrags, List.flatMap_map, flatMap_flatMap]
    congr 1
    funext a
    exact attrFrags_long hG env anc a
  · rw [nodeFrags_other st env anc n (fun e he => h ⟨e, he⟩)]

theorem instanceEnv_map {f : Directive → Directive} (st : JsStatic) (c : Component) :
    instanceEnv st (mapBind f c) = instanceEnv st c := by
  unfold instanceEnv; rw [topSnippetFrame_map, instanceFrame_map]; rfl

/-- **The fragments of the longhand** (sec-template-expressions): a function that gives nothing for
    an expression that is only an identifier reference gives the same for both components. -/
theorem frags_long {β : Type} {G : FragOcc → List β} (hG : ∀ f, Bare syn f → G f = [])
    (st : JsStatic) (c : Component) :
    (fragOccs st (mapBind (longhand syn) c)).flatMap G = (fragOccs st c).flatMap G := by
  unfold fragOccs
  rw [fragVisits_map longhand_keeps, instanceEnv_map]
  simp only [List.flatMap_append, flatMap_flatMap]
  refine congrArg _ ?_
  refine flatMap_visits (fun v => ?_) _
  exact flatMap_nodes (fun n => nodeFrags_long hG st v.env v.ancestors n) v.nodes

/-! ## The references -/

/-- The references outside fragments that an item gives (`nameRefs`). -/
def itemNames (env : Env) (anc : List Anc) : AttrItem → List RefOcc
  | .directive d =>
    match d.kind with
    | .use | .transition | .in_ | .out | .animate =>
      [⟨⟨firstSegment d.name, d.nameSpan, .read, 0, false⟩,
        ⟨⟨.expression, d.nameSpan, firstSegment d.name⟩, env, .template, .expression, anc⟩⟩]
    | .bind | .class_ | .style => if d.value.isNone then
        [⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
          ⟨⟨.expression, d.nameSpan, d.name⟩, env, .template, .expression, anc⟩⟩] else []
    | _ => []
  | _ => []

/-- The reference of the tag name of a component (`nameRefs`). -/
def tagName (env : Env) (anc : List Anc) (e : Element) : List RefOcc :=
  if e.form == .component then
    [⟨⟨firstSegment e.name, e.nameSpan, .read, 0, false⟩,
      ⟨⟨.expression, e.nameSpan, firstSegment e.name⟩, env, .template, .expression, anc⟩⟩] else []

/-- The references outside fragments that a node gives (`nameRefs`). -/
def nodeNames (env : Env) (anc : List Anc) : Node → List RefOcc
  | .element e => tagName env anc e ++ e.attributes.flatMap (itemNames env anc)
  | _ => []

theorem nameRefs_eq (v : FragVisit) :
    nameRefs v = v.nodes.flatMap (nodeNames v.env v.ancestors) := by
  unfold nameRefs
  rfl

variable {st : JsStatic}

/-- One item: the reference of a shorthand moves into the expression of the longhand. -/
theorem item_long (ho : IdentAnswers syn st) {S : FragOcc → List RefOcc}
    (hS : ∀ f, f.place = .template → S f = (syn.references f.js).map (⟨·, f⟩))
    (env : Env) (anc : List Anc) (a : AttrItem) :
    ((attrFrags env anc (mapItem (longhand syn) a)).flatMap S ++
      itemNames env anc (mapItem (longhand syn) a)).map norm =
    ((attrFrags env anc a).flatMap S ++ itemNames env anc a).map norm := by
  cases a with
  | directive d =>
    by_cases hd : d.kind = .bind
    · rw [show mapItem (longhand syn) (.directive d) = .directive (longhand syn d) from
        congrArg _ (ite_eq_left hd)]
      rcases longhand_cases syn d with h | ⟨hv, hs, _, h⟩ <;> rw [h]
      have hr := ho.references (nameJs d) rfl hs
      have hn : d.name ≠ "this" := fun e => ho.this (nameJs d) (by rw [hs, e])
      have hSd := hS ⟨nameJs d, env, .template, .directive .bind d.name, anc⟩ rfl
      dsimp only at hSd
      rw [hr] at hSd
      simp only [attrFrags, itemNames, hd, hv, Option.elim_some, Option.elim_none, valueExprs,
        AttrValue.chunkList, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        Option.isNone_none, Option.isNone_some]
      show List.map norm (List.flatMap S (if false = true then _ else _) ++ _) =
        List.map norm (List.flatMap S (if false = true then _ else _) ++ _)
      simp only [Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hSd]
      simp only [List.nil_append, List.map_cons, List.map_nil, norm, normOcc, normRole,
        ite_eq_right hn, nameJs]
    · rw [show mapItem (longhand syn) (.directive d) = .directive d from congrArg _ (ite_eq_right hd)]
  | _ => rfl

theorem node_long (ho : IdentAnswers syn st) {S : FragOcc → List RefOcc}
    (hS : ∀ f, f.place = .template → S f = (syn.references f.js).map (⟨·, f⟩))
    (env : Env) (anc : List Anc) (n : Node) :
    SameRefs ((nodeFrags st env anc (mapNode (longhand syn) n)).flatMap S ++
      nodeNames env anc (mapNode (longhand syn) n))
    ((nodeFrags st env anc n).flatMap S ++ nodeNames env anc n) := by
  by_cases h : ∃ e, n = .element e
  · obtain ⟨e, rfl⟩ := h
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    have key : ∀ (T : List RefOcc) (as : List AttrItem),
        (as.flatMap (fun a => (attrFrags env anc a).flatMap S) ++
          (T ++ as.flatMap (itemNames env anc))).Perm
        (T ++ as.flatMap (fun a => (attrFrags env anc a).flatMap S ++ itemNames env anc a)) := by
      intro T as
      refine (List.perm_append_comm_assoc _ _ _).trans (.append_left _ ?_)
      exact flatMap_append_perm _ _ as
    simp only [SameRefs, mapNode, mapElement, nodeFrags, nodeNames, flatMap_flatMap]
    refine ((key _ _).map norm).trans (List.Perm.trans ?_ ((key _ _).map norm).symm)
    rw [List.flatMap_map, List.map_append, List.map_append, List.map_flatMap, List.map_flatMap]
    refine .of_eq (congr (congrArg _ rfl) ?_)
    congr 1
    funext a
    exact item_long ho hS env anc a
  · rw [nodeFrags_other st env anc n (fun e he => h ⟨e, he⟩)]
    have : nodeNames env anc (mapNode (longhand syn) n) = nodeNames env anc n := by
      cases n with
      | element e => exact absurd ⟨e, rfl⟩ h
      | _ => rfl
    rw [this]
    exact .refl _

/-- **The references of the longhand** (sec-identifier-resolution): those of the component, up to
    their order and the role of their fragments. `S` gives the references of a fragment. -/
theorem refs_long (ho : IdentAnswers syn st) {S : FragOcc → List RefOcc}
    (hS : ∀ f, f.place = .template → S f = (syn.references f.js).map (⟨·, f⟩)) (c : Component) :
    SameRefs ((fragOccs st (mapBind (longhand syn) c)).flatMap S ++
        (fragVisits st (mapBind (longhand syn) c)).flatMap nameRefs)
      ((fragOccs st c).flatMap S ++ (fragVisits st c).flatMap nameRefs) := by
  unfold fragOccs
  rw [fragVisits_map longhand_keeps, instanceEnv_map]
  simp only [List.flatMap_append, flatMap_flatMap, List.append_assoc]
  refine sameRefs_append rfl (sameRefs_append rfl ?_)
  unfold SameRefs
  rw [List.flatMap_map, List.flatMap_map]
  refine ((flatMap_append_perm _ _ _).map norm).trans
    (List.Perm.trans ?_ ((flatMap_append_perm _ _ _).map norm).symm)
  rw [List.map_flatMap, List.map_flatMap]
  refine flatMap_perm _ (fun v _ => ?_)
  rw [nameRefs_eq, nameRefs_eq]
  refine ((flatMap_append_perm _ _ _).map norm).trans
    (List.Perm.trans ?_ ((flatMap_append_perm _ _ _).map norm).symm)
  simp only [mapVisit, mapNodes_eq, List.flatMap_map]
  rw [List.map_flatMap, List.map_flatMap]
  exact flatMap_perm _ (fun n _ => node_long ho hS v.env v.ancestors n)

/-- The references of the scripts are the same list. -/
theorem script_refs_long {S : FragOcc → List RefOcc} (hS : ∀ f r, r ∈ S f → r.occ.place = f.place)
    (c : Component) :
    ((fragOccs st (mapBind (longhand syn) c)).flatMap S ++
        (fragVisits st (mapBind (longhand syn) c)).flatMap nameRefs).filter
          (fun r => r.occ.place != .template) =
      ((fragOccs st c).flatMap S ++ (fragVisits st c).flatMap nameRefs).filter
          (fun r => r.occ.place != .template) := by
  have hn : ∀ vs : List FragVisit, (vs.flatMap nameRefs).filter
      (fun r => r.occ.place != .template) = [] := by
    intro vs
    rw [List.filter_eq_nil_iff]
    intro r hr
    have : r.occ.place = .template := by
      obtain ⟨v, _, hr⟩ := List.mem_flatMap.1 hr
      rw [nameRefs_eq] at hr
      obtain ⟨n, _, hr⟩ := List.mem_flatMap.1 hr
      cases n with
      | element e =>
        rcases List.mem_append.1 hr with hr | hr
        · unfold tagName at hr
          split at hr
          · rw [List.mem_singleton.1 hr]
          · cases hr
        · obtain ⟨a, _, hr⟩ := List.mem_flatMap.1 hr
          unfold itemNames at hr
          repeat' split at hr
          all_goals first
            | cases hr; done
            | rw [List.mem_singleton.1 hr]
      | _ => cases hr
    rw [this]; decide
  rw [List.filter_append, List.filter_append, hn, hn, List.filter_flatMap, List.filter_flatMap,
    frags_long (G := fun f => (S f).filter (fun r => r.occ.place != .template))]
  intro f hf
  rw [List.filter_eq_nil_iff]
  intro r hr
  rw [hS f r hr, hf.2.2.2]; decide

end

end SvelteStatic.Pkg11Bindings01
