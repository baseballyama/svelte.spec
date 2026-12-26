/-
  Annex D.6 (SvelteRender), work package 12-events-06: **event.component.no-listener** for components
  that do use the prop, one call at a time.

  `never_called` (Pkg12Events06Reqs.lean) is about a component that does not use a prop at all. A
  component that uses it somewhere is still not allowed to get the function called by other events:
  a prop `onclick` that is the handler of `ping` on one element is not called by a click, and not by
  a `ping` on another element. `call_has_use` names, for everything that a dispatch does, the element
  on the path of the event, the component instance that has this element in its template, and the
  attribute for the type of the event that does it: by code written in the component, by a use of a
  prop in this attribute, or by spread rest props. `other_type_never_called` is a consequence that
  only looks at the text of the program.
-/
import SvelteRender.Pkg12Events06Reqs

namespace SvelteRender.Pkg12Events06

open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)

/-- The template node `n` stands in the fragment `ns`, at any depth. -/
inductive Within (n : Tpl) : List Tpl → Prop
  | here {ns : List Tpl} : n ∈ ns → Within n ns
  | kid {ns : List Tpl} {i : String} {attrs : List Attr} {kids : List Tpl} :
      .el i attrs kids ∈ ns → Within n kids → Within n ns
  | yes {ns : List Tpl} {g : Nat} {a b : List Tpl} : .ifb g a b ∈ ns → Within n a → Within n ns
  | no {ns : List Tpl} {g : Nat} {a b : List Tpl} : .ifb g a b ∈ ns → Within n b → Within n ns

/-- A component of the name `K` gets the props `env`: it is the root, without props, or an element of
    `K` stands in the template of such a component, and `env` are the values of its attributes there. -/
inductive Instance (P : Program) (root : String) : String → Env → Prop
  | root : Instance P root root []
  | child {K C : String} {d : Def} {env : Env} {props : List (String × Src)} :
      Instance P root K env → P.lookup K = some d → Within (.comp C props) d.body →
      Instance P root C (props.map fun q => (q.1, evalSrc d.declared env q.2))

/-- The function `s`, written in the component itself, does `e` with a statement of its own. -/
def Src.does (e : Ev) : Src → Prop
  | .fn acts => match e with
    | .log l => .log l ∈ acts
    | .toggle g => .toggle g ∈ acts
  | _ => False

/-- **The component itself makes the event do `e`** (event.component.no-listener), with an attribute
    `n` of an element with the attributes `attrs`, in an instance with the props `env`:
    the value of the attribute does it with a statement of its own; or the value uses a prop (is this
    prop, calls it, or passes it to other code) and the value of this prop does `e`; or the element has
    the spread attribute `{...rest}`, and the rest props contain `n` with a function that does `e`. -/
def Makes (ds : List String) (env : Env) (attrs : List Attr) (n : String) (e : Ev) : Prop :=
  (∃ s, .attr n s ∈ attrs ∧
    (s.does e ∨ ∃ p, s.uses p = true ∧ e ∈ callValue (readProp ds env p))) ∨
  (.rest ∈ attrs ∧ ∃ v, (n, v) ∈ restProps ds env ∧ e ∈ callValue v)

theorem src_makes {ds : List String} {env : Env} {s : Src} {e : Ev}
    (h : e ∈ callValue (evalSrc ds env s)) :
    s.does e ∨ ∃ p, s.uses p = true ∧ e ∈ callValue (readProp ds env p) := by
  cases s with
  | text => cases h
  | prop p => exact .inr ⟨p, by simp [Src.uses], h⟩
  | fn acts =>
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    cases a with
    | log l => rw [List.mem_singleton] at h; subst h; exact .inl ha
    | toggle g => rw [List.mem_singleton] at h; subst h; exact .inl ha
    | call p | pass p =>
      exact .inr ⟨p, List.any_eq_true.mpr ⟨_, ha, by simp [Act.uses]⟩, h⟩

theorem lastWins_sub : ∀ (e : Env), ∀ q ∈ lastWins e, q ∈ e
  | [], _, h => h
  | r :: l, q, h => by
    unfold lastWins at h
    split at h
    · exact List.mem_cons_of_mem _ (lastWins_sub l q h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lastWins_sub l q h)

theorem handler_makes {ds : List String} {env : Env} {attrs : List Attr} {q : String × Value}
    {e : Ev} (hq : q ∈ handlers ds env attrs) (h : e ∈ callValue q.2) :
    startsWithOn q.1 = true ∧ Makes ds env attrs q.1 e := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
  refine ⟨(Bool.and_eq_true_iff.mp h2).1, ?_⟩
  obtain ⟨a, ha, h3⟩ := List.mem_flatMap.mp (lastWins_sub _ _ h1)
  cases a with
  | attr n s =>
    rw [List.mem_singleton] at h3; subst h3
    exact .inl ⟨s, ha, src_makes h⟩
  | rest => exact .inr ⟨ha, q.2, h3, h⟩

/-- The handlers `hs` are those of an element in the template of a component instance. -/
def FromElement (P : Program) (root : String) (hs : Env) : Prop :=
  ∃ K d env i attrs kids, Instance P root K env ∧ P.lookup K = some d ∧
    Within (.el i attrs kids) d.body ∧ hs = handlers d.declared env attrs

mutual

/-- All elements of a rendered node have handlers with the property `Q`. -/
def AllOut (Q : Env → Prop) : Out → Prop
  | .el _ hs kids => Q hs ∧ AllOuts Q kids
  | .text _ => True

/-- The same for a list of nodes. -/
def AllOuts (Q : Env → Prop) : List Out → Prop
  | [] => True
  | n :: ns => AllOut Q n ∧ AllOuts Q ns

end

theorem allOuts_append {Q : Env → Prop} : ∀ {a b : List Out}, AllOuts Q a → AllOuts Q b →
    AllOuts Q (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, allOuts_append h.2 h'⟩

section
variable {P : Program} {root : String} {rc : String → Env → List Out} {fl : Nat → Bool}
  {K : String} {d : Def} {env : Env}

mutual

theorem outNode_from (hr : ∀ C env, Instance P root C env → AllOuts (FromElement P root) (rc C env))
    (hi : Instance P root K env) (hk : P.lookup K = some d) : ∀ (n : Tpl),
    (∀ m, Within m [n] → Within m d.body) →
      AllOuts (FromElement P root) (outNode rc fl d.declared env n)
  | .el i attrs kids, h =>
    ⟨⟨⟨K, d, env, i, attrs, kids, hi, hk, h _ (.here (List.mem_singleton.mpr rfl)), rfl⟩,
      outNodes_from hr hi hk kids (fun _ hm => h _ (.kid (List.mem_singleton.mpr rfl) hm))⟩, trivial⟩
  | .comp _ _, h => hr _ _ (.child hi hk (h _ (.here (List.mem_singleton.mpr rfl))))
  | .show _, _ => ⟨trivial, trivial⟩
  | .ifb g yes no, h => by
    simp only [outNode]
    split
    · exact outNodes_from hr hi hk yes (fun _ hm => h _ (.yes (List.mem_singleton.mpr rfl) hm))
    · exact outNodes_from hr hi hk no (fun _ hm => h _ (.no (List.mem_singleton.mpr rfl) hm))

theorem outNodes_from (hr : ∀ C env, Instance P root C env → AllOuts (FromElement P root) (rc C env))
    (hi : Instance P root K env) (hk : P.lookup K = some d) : ∀ (ns : List Tpl),
    (∀ m, Within m ns → Within m d.body) →
      AllOuts (FromElement P root) (outNodes rc fl d.declared env ns)
  | [], _ => trivial
  | n :: ns, h => allOuts_append
      (outNode_from hr hi hk n (fun m hm => h m (within_mono (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self) hm)))
      (outNodes_from hr hi hk ns (fun m hm => h m (within_mono (fun _ hx =>
        List.mem_cons_of_mem _ hx) hm)))
where
  /-- A larger fragment contains what a fragment contains. -/
  within_mono {m : Tpl} {a b : List Tpl} (hs : ∀ x ∈ a, x ∈ b) : Within m a → Within m b
    | .here h => .here (hs _ h)
    | .kid h h' => .kid (hs _ h) h'
    | .yes h h' => .yes (hs _ h) h'
    | .no h h' => .no (hs _ h) h'

end

end

/-- Every rendered element is an element of the template of a component instance. -/
theorem renderComp_from (P : Program) (root : String) (fl : Nat → Bool) (n : Nat) : ∀ C env,
    Instance P root C env → AllOuts (FromElement P root) (renderComp P fl n C env) := by
  induction n with
  | zero => intro _ _ _; trivial
  | succ n ih =>
    intro C env hi
    simp only [renderComp]
    split
    · rename_i d hd; exact outNodes_from ih hi hd d.body (fun _ h => h)
    · trivial

mutual

theorem pathNode_all {Q : Env → Prop} {id : String} : ∀ (o : Out), AllOut Q o → ∀ path,
    pathNode id o = some path → ∀ hs ∈ path, Q hs
  | .el i hs kids, h, path, hp => by
    simp only [pathNode] at hp
    split at hp
    · cases hp; intro hs' h'; rw [List.mem_singleton] at h'; subst h'; exact h.1
    · rw [Option.map_eq_some_iff] at hp
      obtain ⟨path', hp, rfl⟩ := hp
      intro hs' h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact h.1
      · exact pathNodes_all kids h.2 _ hp _ h'
  | .text _, _, _, hp => by cases hp

theorem pathNodes_all {Q : Env → Prop} {id : String} : ∀ (os : List Out), AllOuts Q os → ∀ path,
    pathNodes id os = some path → ∀ hs ∈ path, Q hs
  | [], _, _, hp => by cases hp
  | o :: os, h, path, hp => by
    simp only [pathNodes] at hp
    cases h1 : pathNode id o with
    | some q => rw [h1] at hp; cases hp; exact pathNode_all o h.1 _ h1
    | none => rw [h1] at hp; exact pathNodes_all os h.2 _ hp

end

/-- **event.component.no-listener, call by call**: everything that an event of the type `type` on the
    element `id` does (the call of a function that records a label, the change of a flag) is done by an
    element on the path of the event. This element stands in the template of a component `K`, and it is
    `K` that makes the event do it (`Makes`), with an attribute of this element whose name starts with
    `on` and gives the type of the event. So a function that is passed to `K` is called by no event
    but those of the elements and types for which `K` uses it, whatever else `K` does with it. -/
theorem call_has_use {P : Program} {fl : Nat → Bool} {depth : Nat} {root id type : String} {e : Ev}
    (h : e ∈ dispatch (renderComp P fl depth root []) id type) :
    ∃ path, pathNodes id (renderComp P fl depth root []) = some path ∧
      ∃ K d env i attrs kids, Instance P root K env ∧ P.lookup K = some d ∧
        Within (.el i attrs kids) d.body ∧ handlers d.declared env attrs ∈ path ∧
        ∃ n, startsWithOn n = true ∧ (eventAttributeTarget n).type = type ∧
          Makes d.declared env attrs n e := by
  unfold dispatch at h
  split at h
  · cases h
  · rename_i path hp
    refine ⟨path, hp, ?_⟩
    have key : ∃ hs ∈ path, ∃ c, e ∈ phaseEvs type c hs := by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨hs, h1, h2⟩ := List.mem_flatMap.mp h; exact ⟨hs, h1, _, h2⟩
      · obtain ⟨hs, h1, h2⟩ := List.mem_flatMap.mp h; exact ⟨hs, List.mem_reverse.mp h1, _, h2⟩
    obtain ⟨hs, h1, c, h2⟩ := key
    obtain ⟨K, d, env, i, attrs, kids, hi, hk, hw, rfl⟩ :=
      pathNodes_all _ (renderComp_from P root fl depth root [] .root) path hp hs h1
    obtain ⟨q, hq, h2⟩ := List.mem_flatMap.mp h2
    split at h2
    · rename_i hc
      obtain ⟨h3, h4⟩ := handler_makes hq h2
      exact ⟨K, d, env, i, attrs, kids, hi, hk, hw, h1, q.1, h3,
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1, h4⟩
    · cases h2

/-- The text of the program lets events of the type `type` do nothing but what is written in the
    attribute itself, and `l` is not written there: no element has a spread attribute, and an event
    attribute for this type uses no prop and does not record `l`. -/
def NoUseFor (P : Program) (type l : String) : Prop :=
  ∀ K d i attrs kids, P.lookup K = some d → Within (.el i attrs kids) d.body →
    .rest ∉ attrs ∧ ∀ n s, .attr n s ∈ attrs → (eventAttributeTarget n).type = type →
      ¬ s.does (.log l) ∧ ∀ p, s.uses p = false

/-- **event.component.no-listener**, for a prop that is used, but only for other types of events: a
    function with the label `l` that is passed to a component is called by no event of the type
    `type`, even if components use the prop as the handler of other types. -/
theorem other_type_never_called {P : Program} {type l : String} (h : NoUseFor P type l)
    (fl : Nat → Bool) (depth : Nat) (root id : String) :
    l ∉ labelsOf (dispatch (renderComp P fl depth root []) id type) := by
  intro hl
  obtain ⟨e, he, hl⟩ := List.mem_filterMap.mp hl
  cases e with
  | toggle => cases hl
  | log m =>
    cases hl
    obtain ⟨_, _, K, d, env, i, attrs, kids, _, hk, hw, _, n, _, ht, hm⟩ := call_has_use he
    obtain ⟨h1, h2⟩ := h K d i attrs kids hk hw
    rcases hm with ⟨s, hs, h3 | ⟨p, h3, _⟩⟩ | ⟨h3, _⟩
    · exact (h2 n s hs ht).1 h3
    · rw [(h2 n s hs ht).2 p] at h3; cases h3
    · exact h1 h3

end SvelteRender.Pkg12Events06
