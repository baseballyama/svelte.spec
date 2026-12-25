/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): what the child sees
  of the snippet blocks and the content of its component element, and where its instance is.

  * `propScope_lookup`: the binding that a declared prop of the child has (sec-props-rune);
  * `child_snippet`, `child_content`, `child_attribute`, `child_absent`: the same for the props of
    `CompProps`, for every program (component.props.snippets, component.props.children,
    component.props.children-preserve-whitespace, component.props.children-attribute,
    component.props.children-absent);
  * `child_text_preserved`, `child_absent_default`: the two white space cases from the options and the
    place of the element (component.props.children-preserve-whitespace, component.props.children-absent);
  * `content_rendered`, `content_times`: a render tag of the prop renders the content in the scope of
    the component element, for every number of render tags, and `instance_content`, `updated_content`
    say the same for the DOM of an instance after its creation and after an update of the parent;
  * `in_place`, `mount_in_place`, `update_in_place`: the DOM of a fragment is that of the nodes before
    the component element, then the DOM of the template of the child, then that of the nodes after it,
    with nothing around it (component.instance.in-place);
  * `lowered_in_place`: the lowering keeps the place of the element in its fragment.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05Props
import SvelteRender.WFProofs
import SvelteRender.UpdateProofs
import SvelteRender.Events

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteRender.Rows (ChildFrag RChild CompileRun)

variable {V : Type}

/-! ## The scope of the child -/

/-- The value of a prop that is absent or undefined (props.fallback.undefined): its default value if
    it declares one, else undefined. -/
def Fallback (C : RCtx V) (dflt : Option Js) (b : Bind V) : Prop :=
  match dflt with
  | none => b = .val C.undefined
  | some e => ∃ v, C.eval [] e = .ok v ∧ b = .val v

/-- What a declared prop of the child is bound to (sec-props-rune), from the values `vals` of the
    attributes and the snippet props `snips` of an element in the scope `sc`. -/
def PropBind (C : RCtx V) (sc : Scope V) (vals : List (String × V)) (snips : List (String × Nat))
    (n : String) (dflt : Option Js) (b : Bind V) : Prop :=
  match vals.lookup n with
  | some v => if C.isUndefined v then Fallback C dflt b else b = .val v
  | none => match snips.lookup n with
    | some sid => b = .snip sid sc
    | none => Fallback C dflt b

theorem fallback_ok {C : RCtx V} {n : String} {dflt : Option Js} {p : String × Bind V}
    (h : (match dflt with
      | some e => do
        let v ← C.eval [] e
        pure (n, Bind.val v)
      | none => pure (n, Bind.val C.undefined) : R V (String × Bind V)) = .ok p) :
    p.1 = n ∧ Fallback C dflt p.2 := by
  cases dflt with
  | none => cases h; exact ⟨rfl, rfl⟩
  | some e =>
    cases he : C.eval [] e with
    | error x => simp only [he, bind, Except.bind] at h; cases h
    | ok v => simp only [he, bind, Except.bind, pure, Except.pure] at h; cases h; exact ⟨rfl, v, he, rfl⟩

/-- **The binding of a declared prop** in the scope of the template of the child. -/
theorem propScope_lookup {C : RCtx V} {sc : Scope V} {d : CompDef} {vals : List (String × V)}
    {snips : List (String × Nat)} {s : Scope V} (h : propScope C sc d vals snips = .ok s)
    {n : String} {dflt : Option Js} (hd : d.props.lookup n = some dflt) :
    ∃ b, s.lookup n = some b ∧ PropBind C sc vals snips n dflt b := by
  unfold propScope at h
  generalize d.props = l at h hd
  induction l generalizing s with
  | nil => cases hd
  | cons p l ih =>
    obtain ⟨m, df⟩ := p
    rw [List.mapM_cons] at h
    obtain ⟨b1, h1, h⟩ := E.bind_ok h
    obtain ⟨s1, h2, h⟩ := E.bind_ok h
    cases h
    have hb1 : b1.1 = m ∧ PropBind C sc vals snips m df b1.2 := by
      simp only at h1
      unfold PropBind
      split at h1
      · rename_i v hv
        rw [hv]
        simp only
        split at h1
        · rename_i hu; rw [ite_eq_left hu]; exact fallback_ok h1
        · rename_i hu; rw [ite_eq_right hu]; cases h1; exact ⟨rfl, rfl⟩
      · rename_i hv
        rw [hv]
        simp only
        split at h1
        · rename_i sid hs; rw [hs]; cases h1; exact ⟨rfl, rfl⟩
        · rename_i hs; rw [hs]; exact fallback_ok h1
    obtain ⟨k, b⟩ := b1
    simp only at hb1
    obtain ⟨rfl, hb⟩ := hb1
    rw [List.lookup_cons] at hd ⊢
    split at hd
    · rename_i he
      cases hd
      rw [beq_iff_eq] at he
      subst he
      exact ⟨b, rfl, hb⟩
    · rename_i he
      exact ih h2 hd

/-! ## The props that the child sees -/

section
variable {co : CompileRun} {rc : Js → Option (String × List Js × Bool)} {src : List CompSrc}
  {P : Prog} {name : String} {props : List (String × AVal)} {snips : List (String × Nat)}

/-- An instantiation of a component node: the node is in the program, `vals` are the values of its
    attributes in the scope `sc` of the element, the child is `d`, and `s` is the scope of its
    template (sec-instantiatecomponent). -/
structure Instantiated (C : RCtx V) (P : Prog) (name : String) (props : List (String × AVal))
    (snips : List (String × Nat)) (sc : Scope V) (d : CompDef) (vals : List (String × V))
    (s : Scope V) : Prop where
  node : InProgram P (.comp name props snips)
  child : P.comp name = some d
  values : props.mapM (fun (n, a) => do
    let v ← attrValue C sc a
    pure (n, v)) = .ok vals
  scope : propScope C sc d vals snips = .ok s

/-- The element that a component node comes from, with its place (sec-component-instantiation): it is
    in the template of the component `c`, and `pw` says whether white space is preserved there. -/
structure FromElement (co : CompileRun) (rc : Js → Option (String × List Js × Bool))
    (src : List CompSrc) (P : Prog) (name : String) (props : List (String × AVal))
    (snips : List (String × Nat)) (e : Element) (pw : Bool) (f : FCtx)
    (group : List (String × Nat)) : Prop where
  place : ∃ c ∈ src, At (optOf co c) c.fragment pw (.element e)
  form : e.form = .component
  name : e.name = name
  preserve : f.preserve = pw
  props : CompProps (src.map (·.name)) rc P.snippets e f group props snips

/-- Every component node of a program comes from an element (`program_component`). -/
theorem element_of (hP : progOf co rc src = .ok P) (h : InProgram P (.comp name props snips)) :
    ∃ e pw f group, FromElement co rc src P name props snips e pw f group := by
  obtain ⟨c, hc, e, b, f, group, hat, hf, hn, hp, hcp⟩ := program_component hP h
  exact ⟨e, b, f, group, ⟨c, hc, hat⟩, hf, hn, hp, hcp⟩

variable {C : RCtx V} {sc : Scope V} {d : CompDef} {vals : List (String × V)} {s : Scope V}
  {e : Element} {pw : Bool} {f : FCtx} {group : List (String × Nat)}

theorem values_lookup {C : RCtx V} {sc : Scope V} (n : String) :
    ∀ {props : List (String × AVal)} {vals : List (String × V)},
      props.mapM (fun (n, a) => do
        let v ← attrValue C sc a
        pure (n, v) : String × AVal → R V (String × V)) = .ok vals →
      match props.lookup n with
      | some a => ∃ v, attrValue C sc a = .ok v ∧ vals.lookup n = some v
      | none => vals.lookup n = none := by
  intro props
  induction props with
  | nil => intro vals h; cases h; rfl
  | cons p props ih =>
    intro vals h
    obtain ⟨m, a⟩ := p
    rw [List.mapM_cons] at h
    obtain ⟨q, h1, h⟩ := E.bind_ok h
    obtain ⟨v, hv, h1⟩ := E.bind_ok h1
    cases h1
    obtain ⟨vs, h2, h⟩ := E.bind_ok h
    cases h
    have := ih h2
    simp only [List.lookup_cons]
    split
    · rename_i a' he
      split at he
      · cases he; exact ⟨v, hv, rfl⟩
      · rw [he] at this; exact this
    · rename_i he
      split at he
      · cases he
      · rw [he] at this; exact this

theorem lookup_none_iff {β : Type} {l : List (String × β)} {m : String} :
    l.lookup m = none ↔ m ∉ l.map (·.1) := by
  rw [← lookup_isSome_iff]
  cases l.lookup m <;> simp

/-- **component.props.snippets for the child.** The prop that a child declares under the name of a
    direct snippet block of the element is bound to the snippet of this block: its parameters, its
    body, and the scope of the element, with the other snippet blocks of the element. The start tag
    has no attribute of this name (snippet.props.shadowing), and names are distinct
    (snippet.duplicate). -/
theorem child_snippet (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (hnd : (snippetNames e.children).Nodup) {b : SnippetBlock} (hb : .snippetBlock b ∈ e.children)
    (hn : b.name.name ≠ "children" ∨ passesContent pw e.attributes e.children = false)
    (ha : ¬ HasAttr b.name.name e.attributes) {dflt : Option Js}
    (hd : d.props.lookup b.name.name = some dflt) :
    ∃ sid def_, s.lookup b.name.name = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry (src.map (·.name)) rc f (paramsOf b.parameters) group b.body def_ := by
  obtain ⟨b', hs, hpb⟩ := propScope_lookup hi.scope hd
  obtain ⟨sid, def_, h1, h2, h3⟩ := snippet_prop he.props hnd hb (by rw [he.preserve]; exact hn)
  have hv := values_lookup (C := C) (sc := sc) b.name.name hi.values
  rw [lookup_none_iff.mpr (fun h => ha ((compProps_mem he.props.attrs _).mp h))] at hv
  unfold PropBind at hpb
  rw [hv, h1] at hpb
  exact ⟨sid, def_, hpb ▸ hs, h2, h3⟩

/-- **component.props.children and component.props.children-preserve-whitespace for the child.** When
    a direct child of the element counts as content (`Counts`: with white space preserved, every text
    node does) and the element has no attribute `children`, the prop `children` of the child is a
    snippet without parameters whose body is the content of the element, in the scope of the element.
    This holds also when a snippet block of the element is named `children`. -/
theorem child_content (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (hc : ∃ nd ∈ e.children, Counts pw nd) (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    ∃ sid def_, s.lookup "children" = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry (src.map (·.name)) rc f none group (contentOf e.children) def_ := by
  obtain ⟨b', hs, hpb⟩ := propScope_lookup hi.scope hd
  obtain ⟨sid, def_, _, h1, h2, h3⟩ := content_prop he.props (by rw [he.preserve]; exact hc) ha
  have hv := values_lookup (C := C) (sc := sc) "children" hi.values
  rw [lookup_none_iff.mpr (fun h => ha ((compProps_mem he.props.attrs _).mp h))] at hv
  unfold PropBind at hpb
  rw [hv, h1] at hpb
  exact ⟨sid, def_, hpb ▸ hs, h2, h3⟩

/-- **component.props.children-attribute for the child.** When the element has an attribute
    `children`, the prop is the value of the attribute in the scope of the element, whatever the
    content is; when this value is undefined, the prop is undefined, or the default value that the
    child declares (props.fallback.undefined), and not the content. -/
theorem child_attribute (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (ha : HasAttr "children" e.attributes) {dflt : Option Js}
    (hd : d.props.lookup "children" = some dflt) :
    ∃ a v b, .attribute a ∈ e.attributes ∧ a.name = "children" ∧
      attrValue C sc (avalOf a.value) = .ok v ∧ s.lookup "children" = some b ∧
      (if C.isUndefined v then Fallback C dflt b else b = .val v) := by
  obtain ⟨b, hs, hpb⟩ := propScope_lookup hi.scope hd
  obtain ⟨⟨a, h1, h2, h3⟩, _⟩ := attribute_prop he.props ha
  have hv := values_lookup (C := C) (sc := sc) "children" hi.values
  rw [h3] at hv
  obtain ⟨v, h4, h5⟩ := hv
  unfold PropBind at hpb
  rw [h5] at hpb
  exact ⟨a, v, b, h1, h2, h4, hs, hpb⟩

/-- **component.props.children-absent for the child.** When every direct child of the element is a
    comment, a text of children white space where white space is not preserved, or a snippet block
    that is not named `children`, and there is no attribute `children`, the element gives no prop
    `children`: the child sees undefined, or the default value that it declares. -/
theorem child_absent (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (hc : ∀ nd ∈ e.children, ¬ Counts pw nd)
    (hb : ∀ b, .snippetBlock b ∈ e.children → b.name.name ≠ "children")
    (ha : ¬ HasAttr "children" e.attributes) {dflt : Option Js}
    (hd : d.props.lookup "children" = some dflt) :
    ("children" ∉ props.map (·.1) ∧ "children" ∉ snips.map (·.1)) ∧
      ∃ b, s.lookup "children" = some b ∧ Fallback C dflt b := by
  have hno : ¬ ("children" ∈ props.map (·.1) ∨ "children" ∈ snips.map (·.1)) := by
    rw [children_iff he.props, he.preserve]
    rintro (h | ⟨b, h1, h2⟩ | ⟨nd, h1, h2⟩)
    · exact ha h
    · exact hb b h1 h2
    · exact hc nd h1 h2
  have h1 : "children" ∉ props.map (·.1) := fun h => hno (.inl h)
  have h2 : "children" ∉ snips.map (·.1) := fun h => hno (.inr h)
  refine ⟨⟨h1, h2⟩, ?_⟩
  obtain ⟨b, hs, hpb⟩ := propScope_lookup hi.scope hd
  have hv := values_lookup (C := C) (sc := sc) "children" hi.values
  rw [lookup_none_iff.mpr h1] at hv
  unfold PropBind at hpb
  rw [hv, lookup_none_iff.mpr h2] at hpb
  exact ⟨b, hs, hpb⟩

end

/-! ## The two cases of white space in words of the options and the template -/

section
variable {V : Type} {co : CompileRun} {rc : Js → Option (String × List Js × Bool)} {src : List CompSrc}
  {P : Prog} {name : String} {props : List (String × AVal)} {snips : List (String × Nat)}
  {C : RCtx V} {sc : Scope V} {d : CompDef} {vals : List (String × V)} {s : Scope V}
  {e : Element} {pw : Bool} {f : FCtx} {group : List (String × Nat)}

/-- The compile option `preserveWhitespace` is that of every component that has no attribute of this
    name on `<svelte:options>` (sec-resolvecomponentoptions). -/
theorem optOf_compile {c : CompSrc} (h : (Rows.recordOpts c.fragment).preserveWhitespace = none) :
    optOf co c = co.preserveWhitespace.getD false := Rows.resolveRun_pw_compile co _ h

/-- **component.props.children-preserve-whitespace, from the option.** When the components are compiled
    with `preserveWhitespace` (`optOf`: the compile option, or `<svelte:options>`), and the content of
    the element has a text node, whatever its text is, the prop `children` of the child is the content,
    at any place in the template and also when a snippet block is named `children`. -/
theorem child_text_preserved (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (ho : ∀ c ∈ src, optOf co c = true) {t : Text} (ht : .text t ∈ e.children)
    (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hd : d.props.lookup "children" = some dflt) :
    ∃ sid def_, s.lookup "children" = some (.snip sid sc) ∧ P.snip sid = some def_ ∧
      Entry (src.map (·.name)) rc f none group (contentOf e.children) def_ := by
  obtain ⟨c, hc, hat⟩ := he.place
  rw [ho c hc] at hat
  obtain rfl := at_preserved hat
  exact child_content hi he ⟨_, ht, .inl ⟨t, rfl, .inl rfl⟩⟩ ha hd

/-- **component.props.children-absent, in the words of the clause.** Without the option, and for an
    element that is not below a `pre` or `textarea` element, content of children white space, comments
    and snippet blocks with other names gives no prop `children`, unless there is an attribute. -/
theorem child_absent_default (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (ho : ∀ c ∈ src, optOf co c = false)
    (hpre : ∀ c ∈ src, ¬ BelowPre c.fragment (.element e))
    (hc : ∀ nd ∈ e.children, (∃ t, nd = .text t ∧ ∀ ch ∈ t.data.toList, IsChildWs ch) ∨
      (∃ x, nd = .comment x) ∨ ∃ b, nd = .snippetBlock b ∧ b.name.name ≠ "children")
    (ha : ¬ HasAttr "children" e.attributes) {dflt : Option Js}
    (hd : d.props.lookup "children" = some dflt) :
    ("children" ∉ props.map (·.1) ∧ "children" ∉ snips.map (·.1)) ∧
      ∃ b, s.lookup "children" = some b ∧ Fallback C dflt b := by
  obtain ⟨c, hcs, hat⟩ := he.place
  rw [ho c hcs] at hat
  have hpw : pw = false := by
    cases pw with
    | false => rfl
    | true => exact absurd (at_preserved_only hat) (hpre c hcs)
  subst hpw
  refine child_absent hi he (fun nd hnd hct => ?_) (fun b hb hn => ?_) ha hd
  · rcases hc nd hnd with ⟨t, rfl, h⟩ | ⟨x, rfl⟩ | ⟨b, rfl, _⟩
    · rcases hct with ⟨t', h1, h2 | ⟨ch, h2, h3⟩⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1; exact h3 (h ch h2)
      · exact h1 t rfl
    · rcases hct with ⟨_, h1, _⟩ | ⟨_, _, h1⟩
      · cases h1
      · exact h1 x rfl
    · rcases hct with ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · cases h1
      · exact h1 b rfl
  · rcases hc _ hb with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨b', h, hne⟩
    · cases h
    · cases h
    · cases h; exact hne hn

end

/-! ## Rendering the content -/

/-- The scope of the content of a component element in the scope `sc`: with the snippet blocks of the
    element (snippet.props.named-scope). -/
def contentScope (group : List (String × Nat)) (sc : Scope V) : Scope V :=
  group.map (fun (n, i) => (n, Bind.snip i sc)) ++ sc

/-- **A render tag of a snippet without parameters** (component.props.children, sec-render-tag): it
    renders the body in the scope `sc` over which the snippet closes, whatever the scope `s` of the
    render tag is. -/
theorem content_rendered (P : Prog) (C : RCtx V) (call : Scope V → List RNode → R V (List (Tree V)))
    {s sc : Scope V} {n : String} {sid : Nat} {def_ : SnipDef} (hs : s.lookup n = some (.snip sid sc))
    (hd : P.snip sid = some def_) (hp : def_.params = none) (opt : Bool) :
    rNode P C call s (.render n [] opt) = call (contentScope def_.group sc) def_.body := by
  simp only [rNode, hs, hd]
  simp [snippetScope, hp, valBinds, contentScope, bind, Except.bind, pure, Except.pure]

/-- **Any number of render tags** (component.props.children: "It may be rendered any number of times"):
    `k` render tags of the content render it `k` times, each time as it renders in the scope of the
    element. -/
theorem content_times (P : Prog) (C : RCtx V) (call : Scope V → List RNode → R V (List (Tree V)))
    {s sc : Scope V} {n : String} {sid : Nat} {def_ : SnipDef} (hs : s.lookup n = some (.snip sid sc))
    (hd : P.snip sid = some def_) (hp : def_.params = none) (opt : Bool) {ts : List (Tree V)}
    (hc : call (contentScope def_.group sc) def_.body = .ok ts) (k : Nat) :
    rList P C call s (List.replicate k (.render n [] opt)) = .ok (List.replicate k ts).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, rList, content_rendered P C call hs hd hp opt, hc, ih]
    rfl

/-! ## The place of an instance -/

theorem rList_append (P : Prog) (C : RCtx V) (call : Scope V → List RNode → R V (List (Tree V)))
    (s : Scope V) (a b : List RNode) :
    rList P C call s (a ++ b) = (do
      let x ← rList P C call s a
      let y ← rList P C call s b
      pure (x ++ y)) := by
  induction a with
  | nil =>
    simp only [List.nil_append, rList]
    cases rList P C call s b <;> rfl
  | cons n a ih =>
    simp only [List.cons_append, rList, ih]
    cases rNode P C call s n with
    | error e => rfl
    | ok x =>
      cases rList P C call s a with
      | error e => rfl
      | ok y =>
        cases rList P C call s b with
        | error e => rfl
        | ok z => simp [bind, Except.bind, pure, Except.pure]

/-- The DOM of an instance of the component `d` (sec-instantiatecomponent): the values of the
    attributes and the snippet props give the scope of the child, in which its template is rendered. -/
def instanceDom (P : Prog) (C : RCtx V) (n : Nat) (sc : Scope V) (d : CompDef)
    (props : List (String × AVal)) (snips : List (String × Nat)) : R V (List (Tree V)) := do
  let vals ← props.mapM (fun (n, a) => do
    let v ← attrValue C sc a
    pure (n, v))
  let s ← propScope C sc d vals snips
  render P C n s d.body

/-- **component.instance.in-place.** In every fragment with a component element, the DOM is the DOM of
    the nodes before the element, then exactly the DOM of the template of the child in the scope of
    its props, then the DOM of the nodes after the element; there is no node around the instance and
    none is moved. `s` is the scope of the fragment, whose DOM nodes are `rList` in every element,
    block and component root (sec-instantiatefragment). -/
theorem in_place (P : Prog) (C : RCtx V) (n : Nat) (s : Scope V) (pre post : List RNode)
    {name : String} {props : List (String × AVal)} {snips : List (String × Nat)} {d : CompDef}
    (hd : P.comp name = some d) :
    rList P C (render P C n) s (pre ++ .comp name props snips :: post) = (do
      let a ← rList P C (render P C n) s pre
      let c ← instanceDom P C n s d props snips
      let b ← rList P C (render P C n) s post
      pure (a ++ c ++ b)) := by
  rw [rList_append]
  have hc : rNode P C (render P C n) s (.comp name props snips) =
      instanceDom P C n s d props snips := by
    simp only [rNode, instanceDom, hd]
  simp only [rList, hc]
  cases rList P C (render P C n) s pre with
  | error e => rfl
  | ok a =>
    cases instanceDom P C n s d props snips with
    | error e => rfl
    | ok c =>
      cases rList P C (render P C n) s post with
      | error e => rfl
      | ok b => simp [bind, Except.bind, pure, Except.pure]

/-- component.instance.in-place for the DOM that instantiation creates (`mountIn` is the fragment part
    of `mount`: the root of a component, and by `mList` every element and block content). -/
theorem mount_in_place (P : Prog) (C : RCtx V) (g n : Nat) (p : List Nat) (i : Nat) (s : Scope V)
    (pre post : List RNode) {name : String} {props : List (String × AVal)}
    {snips : List (String × Nat)} {d : CompDef} (hd : P.comp name = some d) :
    (mList P C g (mount P C g n) p i s (pre ++ .comp name props snips :: post)).map Inst.viewL = (do
      let a ← rList P C (render P C n) s pre
      let c ← instanceDom P C n s d props snips
      let b ← rList P C (render P C n) s post
      pure (a ++ c ++ b)) := by
  rw [mList_view P C (render P C n) (mount P C g n) (mount_view P C g n), in_place P C n s pre post hd]

/-- component.instance.in-place and component.props.children ("stay live") for the DOM after an update
    in the new scope `s` of the fragment: the instance is still at its place, with the DOM that its
    template has for the props and the content of the new scope. `is` is any well-formed instance of
    the fragment in which no boundary shows its `failed` snippet (`mount_wf`, `update_wf`). -/
theorem update_in_place (P : Prog) (C : RCtx V) (g n : Nat) (p : List Nat) (i : Nat) (s : Scope V)
    (pre post : List RNode) {name : String} {props : List (String × AVal)}
    {snips : List (String × Nat)} {d : CompDef} (hd : P.comp name = some d) (is : List (Inst V))
    (hw : WFs P (pre ++ .comp name props snips :: post) is) (hh : Inst.healthyL is = true) :
    (uList P C g (mount P C g n) (update P C g n) p i s (pre ++ .comp name props snips :: post)
        is).map Inst.viewL = (do
      let a ← rList P C (render P C n) s pre
      let c ← instanceDom P C n s d props snips
      let b ← rList P C (render P C n) s post
      pure (a ++ c ++ b)) := by
  rw [uList_view P C (render P C n) (mount P C g n) (update P C g n) (mount_view P C g n)
    (update_view P C g n) g _ p i s is hw hh, in_place P C n s pre post hd]

/-! ## The content in the DOM of the child, after a mount and after an update -/

section
variable {P : Prog} {C : RCtx V} {n : Nat} {sc : Scope V} {d : CompDef}
  {props : List (String × AVal)} {snips : List (String × Nat)} {sid : Nat} {def_ : SnipDef}

/-- The instance of a child whose template is `k` render tags of a prop that is bound to the content
    shows the content `k` times, rendered in the scope of the element. -/
theorem instance_content {vals : List (String × V)} {s : Scope V} {m : String} {o : Bool} {k : Nat}
    (hb : d.body = List.replicate k (.render m [] o))
    (hv : props.mapM (fun (n, a) => do
      let v ← attrValue C sc a
      pure (n, v) : String × AVal → R V (String × V)) = .ok vals)
    (hs : propScope C sc d vals snips = .ok s) (hl : s.lookup m = some (.snip sid sc))
    (hd : P.snip sid = some def_) (hp : def_.params = none) {ts : List (Tree V)}
    (hc : render P C n (contentScope def_.group sc) def_.body = .ok ts) :
    instanceDom P C (n + 1) sc d props snips = .ok (List.replicate k ts).flatten := by
  have hf : fragScope C s d.body = .ok s := by
    have h1 : ∀ k, constBinds C s (List.replicate k (.render m [] o)) = .ok s := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, constBinds] using ih
    have h2 : ∀ k, snippetBinds s (List.replicate k (.render m [] o)) = [] := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, snippetBinds] using ih
    rw [hb]
    simp only [fragScope, h1, h2, bind, Except.bind, pure, Except.pure, List.nil_append]
  unfold instanceDom
  rw [hv]
  simp only [bind, Except.bind, hs, render, hf]
  rw [hb]
  exact content_times P C (render P C n) hl hd hp o hc k

end

/-- **component.props.children in the DOM, after every update of the parent.** A child whose template
    renders the prop `children` `k` times (`k` render tags; other nodes of the child do not change
    what a render tag gives, `content_rendered`), in an element whose content counts: whatever the
    scope of the parent was when the instance was created, after an update in the scope `sc` the DOM
    of the instance is `k` copies of the DOM of the content in the scope `sc` of the element. -/
theorem updated_content {co : CompileRun} {rc : Js → Option (String × List Js × Bool)}
    {src : List CompSrc} {P : Prog} {C : RCtx V} {name : String} {props : List (String × AVal)}
    {snips : List (String × Nat)} {sc : Scope V} {d : CompDef} {vals : List (String × V)}
    {s : Scope V} {e : Element} {pw : Bool} {f : FCtx} {group : List (String × Nat)}
    (hi : Instantiated C P name props snips sc d vals s)
    (he : FromElement co rc src P name props snips e pw f group)
    (hc : ∃ nd ∈ e.children, Counts pw nd) (ha : ¬ HasAttr "children" e.attributes)
    {dflt : Option Js} (hdp : d.props.lookup "children" = some dflt) {o : Bool} {k : Nat}
    (hb : d.body = List.replicate k (.render "children" [] o)) :
    ∃ body, (∃ m s₁ s₂, lowerFragU (src.map (·.name)) rc m f .rootLike (contentOf e.children) s₁ =
        .ok (body, s₂)) ∧
      ∀ (n g : Nat) (p : List Nat) (i : Nat) (ts : List (Tree V)),
        render P C n (contentScope group sc) body = .ok ts →
        (mList P C g (mount P C g (n + 1)) p i sc [.comp name props snips]).map Inst.viewL =
          .ok (List.replicate k ts).flatten ∧
        ∀ is, WFs P [.comp name props snips] is → Inst.healthyL is = true →
          (uList P C g (mount P C g (n + 1)) (update P C g (n + 1)) p i sc [.comp name props snips]
            is).map Inst.viewL = .ok (List.replicate k ts).flatten := by
  obtain ⟨sid, def_, h1, h2, hp, hg, m, s₁, s₂, hl⟩ := child_content hi he hc ha hdp
  refine ⟨def_.body, ⟨m, s₁, s₂, hl⟩, fun n g p i ts hts => ?_⟩
  have hdom := instance_content (n := n) hb hi.values hi.scope h1 h2 hp (by rw [hg]; exact hts)
  constructor
  · have := mount_in_place P C g (n + 1) p i sc [] [] (props := props) (snips := snips) hi.child
    simp only [List.nil_append] at this
    rw [this, hdom]
    simp [rList, bind, Except.bind, pure, Except.pure]
  · intro is hw hh
    have := update_in_place P C g (n + 1) p i sc [] [] (props := props) (snips := snips) hi.child is
      hw hh
    simp only [List.nil_append] at this
    rw [this, hdom]
    simp [rList, bind, Except.bind, pure, Except.pure]

/-! ## The lowering keeps the place of a component element -/

section
variable {comps : List String} {rc : Js → Option (String × List Js × Bool)}

/-- Whether a node is part of a text run (sec-expression-tag-runtime). -/
def isRun : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

/-- The part of a text run that a node gives (sec-expression-tag-runtime). -/
def runPart : Node → Option TPart
  | .text t => some (TPart.text t.data)
  | .expressionTag t => some (TPart.expr t.expr)
  | _ => none

theorem runs_run (n : Nat) (f : FCtx) (fns : Ns) (nd : Node) (rest : List Node) (h : isRun nd = true) :
    lowerRunsU comps rc (n + 1) f fns (nd :: rest) = (do
      let tail ← lowerRunsU comps rc n f fns
        ((nd :: rest).drop ((nd :: rest).takeWhile isRun).length)
      pure (.text (((nd :: rest).takeWhile isRun).filterMap runPart) :: tail)) := by
  have hq : (fun x : Node => match x with | .text _ | .expressionTag _ => true | _ => false) = isRun := by
    funext x; cases x <;> rfl
  cases nd <;> simp only [isRun, Bool.false_eq_true] at h <;> simp only [lowerRunsU, ← hq] <;> rfl

theorem runs_node (n : Nat) (f : FCtx) (fns : Ns) (nd : Node) (rest : List Node) (h : isRun nd = false) :
    lowerRunsU comps rc (n + 1) f fns (nd :: rest) = (do
      let r ← lowerNodeU comps rc n f fns nd
      let tail ← lowerRunsU comps rc n f fns rest
      pure (r ++ tail)) := by
  cases nd <;> simp only [isRun, Bool.true_eq_false] at h <;> simp only [lowerRunsU]

theorem take_split (l : List Node) (nd : Node) (post : List Node) (h : isRun nd = false) :
    (l ++ nd :: post).takeWhile isRun = l.takeWhile isRun ∧
      (l ++ nd :: post).drop ((l.takeWhile isRun).length) =
        l.drop ((l.takeWhile isRun).length) ++ nd :: post := by
  constructor
  · induction l with
    | nil => simp [h]
    | cons a l ih => simp only [List.cons_append, List.takeWhile_cons, ih]
  · rw [List.drop_append_of_le_length (List.takeWhile_sublist _).length_le]

/-- The nodes before a node that is not part of a text run, the node, and the nodes after it are lowered
    one after the other. -/
theorem runs_split {f : FCtx} {fns : Ns} {nd : Node} {post : List Node} (hnd : isRun nd = false) :
    ∀ (n : Nat) (pre : List Node) (s : LState) (out : List RNode) (s' : LState),
      lowerRunsU comps rc n f fns (pre ++ nd :: post) s = .ok (out, s') →
      ∃ m a s1 r s2 b, lowerRunsU comps rc n f fns pre s = .ok (a, s1) ∧
        lowerNodeU comps rc m f fns nd s1 = .ok (r, s2) ∧
        lowerRunsU comps rc m f fns post s2 = .ok (b, s') ∧ out = a ++ r ++ b
  | 0, pre, s, out, s', h => by
    simp only [lowerRunsU] at h; exact (throw_ok h).elim
  | n + 1, [], s, out, s', h => by
    rw [List.nil_append, runs_node n f fns nd post hnd] at h
    obtain ⟨r, s1, h1, h⟩ := bind_ok.mp h
    obtain ⟨b, s2, h2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨n, [], s, r, s1, b, by simp only [lowerRunsU]; rfl, h1, h2, rfl⟩
  | n + 1, x :: pre, s, out, s', h => by
    cases hx : isRun x with
    | true =>
      rw [List.cons_append, runs_run n f fns x _ hx, ← List.cons_append,
        (take_split (x :: pre) nd post hnd).1, (take_split (x :: pre) nd post hnd).2] at h
      obtain ⟨tail, s1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      obtain ⟨m, a, s1, r, s2, b, h3, h4, h5, rfl⟩ := runs_split hnd n _ _ _ _ h1
      refine ⟨m, RNode.text (((x :: pre).takeWhile isRun).filterMap runPart) :: a, s1, r, s2, b, ?_,
        h4, h5, by simp⟩
      · rw [runs_run n f fns x pre hx]
        exact bind_ok.mpr ⟨a, s1, h3, pure_ok.mpr ⟨rfl, rfl⟩⟩
    | false =>
      rw [List.cons_append, runs_node n f fns x _ hx] at h
      obtain ⟨r0, s0, h0, h⟩ := bind_ok.mp h
      obtain ⟨tail, s1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      obtain ⟨m, a, s1, r, s2, b, h3, h4, h5, rfl⟩ := runs_split hnd n _ _ _ _ h1
      refine ⟨m, r0 ++ a, s1, r, s2, b, ?_, h4, h5, by simp⟩
      rw [runs_node n f fns x pre hx]
      exact bind_ok.mpr ⟨r0, s0, h0, bind_ok.mpr ⟨a, s1, h3, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

/-- What white space processing must keep of a node, with the node itself: the code points of a text node
    that are not white space, and any other node (sec-cleanfragmentnodes). -/
def mark (n : Node) : List (Sum Char Node) :=
  match n with
  | .text t => (t.data.toList.filter (fun c => !BindEventsExt.Markup.isWs c)).map Sum.inl
  | n => [Sum.inr n]

theorem mark_setText (n : Node) (s : List Char) (h : isTextN n = true) :
    mark (setText n s) = (s.filter (fun c => !BindEventsExt.Markup.isWs c)).map Sum.inl := by
  cases n <;> first | (simp [setText, mark]; done) | simp [isTextN] at h

theorem mark_text {n : Node} {s : List Char} (h : proj n = .text s) :
    mark n = (s.filter (fun c => !BindEventsExt.Markup.isWs c)).map Sum.inl := by
  obtain ⟨t, rfl, rfl⟩ := proj_text n s h
  rfl

theorem mark_wsOnly {n : Node} (h : wsOnlyN n = true) : mark n = [] := by
  cases hp : proj n with
  | text s =>
    unfold wsOnlyN at h
    rw [hp] at h
    rw [mark_text hp, BindEventsExt.Markup.all_ws_filter s h]; rfl
  | _ => unfold wsOnlyN at h; rw [hp] at h; simp [BindEventsExt.Markup.wsOnly] at h

theorem lead_mark (ns : List Node) : (trimLeadN ns).flatMap mark = ns.flatMap mark := by
  have h : (ns.dropWhile wsOnlyN).flatMap mark = ns.flatMap mark := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      by_cases h : wsOnlyN n = true
      · simp [h, ih, mark_wsOnly h]
      · simp [h]
  rw [← h]
  unfold trimLeadN
  generalize ns.dropWhile wsOnlyN = l
  cases l with
  | nil => rfl
  | cons n rest =>
    cases hp : proj n with
    | text s =>
      simp only [hp, List.flatMap_cons, mark_setText n _ (proj_text_isText n s hp), mark_text hp,
        BindEventsExt.Markup.filter_trimStart]
    | _ => simp only [hp]

theorem trail_mark : ∀ ns : List Node, (trimTrailN ns).flatMap mark = ns.flatMap mark
  | [] => rfl
  | n :: rest => by
    have ih := trail_mark rest
    simp only [trimTrailN]
    split
    · rename_i h0
      rw [h0] at ih
      rw [List.flatMap_cons, ← ih]
      split
      · rename_i h; simp [mark_wsOnly h]
      · cases hp : proj n with
        | text s =>
          simp [mark_setText n _ (proj_text_isText n s hp), mark_text hp,
            BindEventsExt.Markup.filter_trimEnd]
        | _ => simp
    · rw [List.flatMap_cons, List.flatMap_cons, ih]

theorem collapse_mark (r : Bool) : ∀ (p : Option BindEventsExt.Markup.WNode) (ns : List Node),
    (step5N r p ns).flatMap mark = ns.flatMap mark
  | _, [] => rfl
  | p, n :: rest => by
    simp only [step5N]
    cases hp : proj n with
    | text s =>
      simp only [List.flatMap_append, List.flatMap_cons, collapse_mark r _ rest]
      have hf : (BindEventsExt.Markup.fixEnd (rest.head?.map proj) (BindEventsExt.Markup.fixStart p s)).filter
          (fun c => !BindEventsExt.Markup.isWs c) = s.filter (fun c => !BindEventsExt.Markup.isWs c) := by
        rw [BindEventsExt.Markup.filter_fixEnd, BindEventsExt.Markup.filter_fixStart]
      generalize BindEventsExt.Markup.fixEnd (rest.head?.map proj) (BindEventsExt.Markup.fixStart p s) = s' at *
      congr 1
      rw [mark_text hp, ← hf]
      split
      · simp [mark_setText n _ (proj_text_isText n s hp)]
      · rename_i hk
        have hk : s' = [] ∨ s' = [' '] := by
          simp only [BindEventsExt.Markup.keepText, Bool.not_eq_true, Bool.not_eq_false', Bool.or_eq_true,
            Bool.and_eq_true, beq_iff_eq] at hk
          exact hk.imp id And.right
        rcases hk with rfl | rfl <;> rfl
    | _ => simp only [List.flatMap_cons, collapse_mark r _ rest]

theorem pre_mark (c : BindEventsExt.Markup.WCtx) (ns : List Node) :
    (step7N c ns).flatMap mark = ns.flatMap mark := by
  cases ns with
  | nil => rfl
  | cons n rest =>
    simp only [step7N]
    cases hp : proj n with
    | text s =>
      simp only
      split
      · have hs : (stripNl s).filter (fun c => !BindEventsExt.Markup.isWs c) =
            s.filter (fun c => !BindEventsExt.Markup.isWs c) := by
          unfold stripNl
          split <;> simp [BindEventsExt.Markup.isWs]
        split
        · rename_i h0
          rw [h0] at hs
          simp [mark_text hp, ← hs]
        · simp only [List.flatMap_cons, mark_setText n _ (proj_text_isText n s hp), mark_text hp, hs]
      · rfl
    | _ => rfl

/-- **White space processing keeps every node and every code point that is not white space, in order**
    (sec-cleanfragmentnodes). -/
theorem cleanN_mark (c : BindEventsExt.Markup.WCtx) (ns : List Node) :
    (cleanN c ns).flatMap mark = (step1N c ns).flatMap mark := by
  unfold cleanN
  split
  · exact pre_mark c _
  · rw [collapse_mark, trail_mark, lead_mark]

theorem mark_split {x : Node} {b : List (Sum Char Node)} : ∀ (l : List Node) (a : List (Sum Char Node)),
    l.flatMap mark = a ++ .inr x :: b →
      ∃ l1 l2, l = l1 ++ x :: l2 ∧ l1.flatMap mark = a ∧ l2.flatMap mark = b
  | [], a, h => by simp at h
  | y :: l, a, h => by
    rw [List.flatMap_cons] at h
    cases hy : isTextN y with
    | true =>
      obtain ⟨cs, hm⟩ : ∃ cs : List Char, mark y = cs.map Sum.inl := by
        cases y <;> first | exact ⟨_, rfl⟩ | simp [isTextN] at hy
      have hsplit : ∀ (cs : List Char) (a : List (Sum Char Node)),
          cs.map Sum.inl ++ l.flatMap mark = a ++ .inr x :: b →
            ∃ a', a = cs.map Sum.inl ++ a' ∧ l.flatMap mark = a' ++ .inr x :: b := by
        intro cs
        induction cs with
        | nil => intro a h; exact ⟨a, rfl, h⟩
        | cons c cs ih =>
          intro a h
          cases a with
          | nil => simp at h
          | cons a0 a =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            obtain ⟨a', rfl, h2⟩ := ih a h
            exact ⟨a', rfl, h2⟩
      rw [hm] at h
      obtain ⟨a', rfl, h2⟩ := hsplit cs a h
      obtain ⟨l1, l2, rfl, h3, h4⟩ := mark_split l a' h2
      exact ⟨y :: l1, l2, rfl, by rw [List.flatMap_cons, hm, h3], h4⟩
    | false =>
      have hm : mark y = [.inr y] := by cases y <;> first | rfl | simp [isTextN] at hy
      rw [hm] at h
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨[], l, rfl, rfl, h⟩
      | cons a0 a =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨l1, l2, rfl, h3, h4⟩ := mark_split l a h
        exact ⟨y :: l1, l2, rfl, by rw [List.flatMap_cons, hm, h3]; rfl, h4⟩

/-- White space processing keeps a component element, and the other nodes and the code points that are
    not white space on each side of it on their side, in their order. -/
theorem clean_split (c : BindEventsExt.Markup.WCtx) (pre post : List Node) {e : Element}
    (hform : e.form = .component) :
    ∃ pre' post', cleanN c (pre ++ .element e :: post) = pre' ++ .element e :: post' ∧
      pre'.flatMap mark = (step1N c pre).flatMap mark ∧
      post'.flatMap mark = (step1N c post).flatMap mark := by
  have h := cleanN_mark c (pre ++ .element e :: post)
  have hp : proj (.element e) = .other 0 := by
    have : inPlace (.element e) = true := by simp [inPlace, rendersInPlace, hform]; rfl
    simp [proj, this]
  have h1 : (step1N c (pre ++ .element e :: post)).flatMap mark =
      (step1N c pre).flatMap mark ++ .inr (.element e) :: (step1N c post).flatMap mark := by
    simp [step1N, hp, mark]
  rw [h1] at h
  exact mark_split _ _ h

/-- A node of the lowering that is not in the DOM of its fragment: a const tag, a snippet block, or one
    of the special elements `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head`, which
    `stripL` removes. -/
def OffPlace : RNode → Prop
  | .constTag _ _ | .snippet _ _ => True
  | .element _ t _ _ => isSpecialTag t = true
  | _ => False

theorem decls_offPlace {group : List (String × Nat)} {f : FCtx} : ∀ (n : Nat) (nodes : List Node)
    (s : LState) (a : List RNode) (s' : LState),
    lowerDeclsU comps rc n f group nodes s = .ok (a, s') → ∀ r ∈ a, OffPlace r
  | 0, nodes, s, a, s', h => by simp only [lowerDeclsU] at h; exact (throw_ok h).elim
  | n + 1, [], s, a, s', h => by
    simp only [lowerDeclsU] at h
    obtain ⟨rfl, _⟩ := pure_ok.mp h
    intro r hr; cases hr
  | n + 1, nd :: rest, s, a, s', h => by
    simp only [lowerDeclsU] at h
    obtain ⟨tail, s1, h1, h2⟩ := bind_ok.mp h
    have ih := decls_offPlace n rest s tail s1 h1
    clear h
    split at h2
    · obtain ⟨rfl, _⟩ := pure_ok.mp h2
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · trivial
      · exact ih r hr
    · obtain ⟨_, _, _, h2⟩ := bind_ok.mp h2
      obtain ⟨_, _, _, h2⟩ := bind_ok.mp h2
      obtain ⟨rfl, _⟩ := pure_ok.mp h2
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · trivial
      · exact ih r hr
    · obtain ⟨rfl, _⟩ := pure_ok.mp h2
      exact ih

theorem specials_offPlace {f : FCtx} : ∀ (n : Nat) (nodes : List Node)
    (s : LState) (a : List RNode) (s' : LState),
    lowerSpecialsU comps rc n f nodes s = .ok (a, s') → ∀ r ∈ a, OffPlace r
  | 0, nodes, s, a, s', h => by simp only [lowerSpecialsU] at h; exact (throw_ok h).elim
  | n + 1, [], s, a, s', h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨rfl, _⟩ := pure_ok.mp h
    intro r hr; cases hr
  | n + 1, nd :: rest, s, a, s', h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨tail, s1, h1, h2⟩ := bind_ok.mp h
    have ih := specials_offPlace n rest s tail s1 h1
    have hcons : ∀ (t : String) (as : List RAttr) (kids : List RNode), isSpecialTag t = true →
        ∀ r ∈ RNode.element .html t as kids :: tail, OffPlace r := by
      intro t as kids ht r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ht
      · exact ih r hr
    clear h
    split at h2
    · rename_i e
      cases hfm : e.form with
      | special k =>
        cases k <;> simp only [hfm] at h2 <;> first
          | (obtain ⟨rfl, _⟩ := pure_ok.mp h2; exact ih)
          | (obtain ⟨_, _, _, h2⟩ := bind_ok.mp h2
             obtain ⟨rfl, _⟩ := pure_ok.mp h2; exact hcons _ _ _ (by decide))
          | (obtain ⟨_, _, _, h2⟩ := bind_ok.mp h2
             obtain ⟨_, _, _, h2⟩ := bind_ok.mp h2
             obtain ⟨rfl, _⟩ := pure_ok.mp h2; exact hcons _ _ _ (by decide))
      | _ => simp only [hfm] at h2; obtain ⟨rfl, _⟩ := pure_ok.mp h2; exact ih
    · obtain ⟨rfl, _⟩ := pure_ok.mp h2; exact ih

/-- **The lowering keeps the place of a component element** (component.instance.in-place): the lowered
    fragment is a list of nodes that are not in its DOM (`OffPlace`), then the lowered nodes before the
    element, the component node, and the lowered nodes after it, where the nodes and the code points of
    text on each side are those of the template on this side, in order, after white space processing
    (`mark`: only white space can change). With `in_place`, the DOM of the instance
    is where the element is. -/
theorem lowered_in_place {n : Nat} {f : FCtx} {p : PKind} {pre post : List Node} {e : Element}
    (hform : e.form = .component) {s s' : LState} {out : List RNode}
    (h : lowerFragU comps rc (n + 1) f p (pre ++ .element e :: post) s = .ok (out, s'))
    (hf : Fresh s) :
    ∃ off pre' post' a b props snips m m' s1 s2 s3 fns,
      out = off ++ a ++ .comp e.name props snips :: b ∧ (∀ r ∈ off, OffPlace r) ∧
      lowerRunsU comps rc m (f.below fns) fns pre' s1 = .ok (a, s2) ∧
      lowerRunsU comps rc m' (f.below fns) fns post' s3 = .ok (b, s') ∧
      pre'.flatMap mark = (step1N (wctx f fns) pre).flatMap mark ∧
      post'.flatMap mark = (step1N (wctx f fns) post).flatMap mark ∧
      ∃ group, CompProps comps rc s'.snippets e ((f.below fns).resetC fns) group props snips := by
  have hk := keep_all (comps := comps) (rc := rc) n
  simp only [lowerFragU] at h
  obtain ⟨g, t1, h1, hr1⟩ := bind_ok.mp h
  replace h1 := (group_ok (blocksOf (pre ++ .element e :: post)) [] s).symm.trans h1
  simp only [List.nil_append, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨dc, t2, h2, hr2⟩ := bind_ok.mp hr1
  obtain ⟨sp, t3, h3, hr3⟩ := bind_ok.mp hr2
  obtain ⟨body, t4, h4, hr4⟩ := bind_ok.mp hr3
  obtain ⟨rfl, rfl⟩ := pure_ok.mp hr4
  have f2 : Fresh t2 := (group_decls (s := s) rfl (hk.decls _ _ _ _ _ _ h2)).fresh hf
  have f3 := (hk.spec _ _ _ _ _ h3).fresh f2
  obtain ⟨pre', post', hcl, hpre, hpost⟩ := clean_split
    (wctx f (fragNs f.cls f.inh p (pre ++ .element e :: post))) pre post hform
  rw [hcl] at h4
  obtain ⟨m, a, s1, r, s2, b, h5, h6, h7, rfl⟩ := runs_split (by rfl) n pre' t3 _ _ h4
  have f4 := (hk.runs _ _ _ _ _ _ h5).fresh f3
  cases m with
  | zero => simp only [lowerNodeU] at h6; exact (throw_ok h6).elim
  | succ m =>
    obtain ⟨group, props, snips, rfl, hcp⟩ := component_node (T := t4.snippets) hform h6 f4
      ((keep_all (m + 1)).runs _ _ _ _ _ _ h7).prefix
    refine ⟨dc ++ sp, pre', post', a, b, props, snips, n, m + 1, t3, s1, s2, _, by simp, ?_, h5, h7,
      hpre, hpost, group, hcp⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact decls_offPlace _ _ _ _ _ h2 r hr
    · exact specials_offPlace _ _ _ _ _ h3 r hr

end

end SvelteRender.Pkg15Components05
