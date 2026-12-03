/-
  Annex D.6 (SvelteRender), render integration: the effect tree of element directives, derived
  step by step from the algorithms that create it instead of being defined from the prose of
  sec-element-directive-application-order (compare `DTree.effects` of
  `SvelteRender/BindEventsDirectives.lean`).

  * InstantiateRegularElement (sec-instantiateregularelement): step 5 applies the attributes with
    the directives other than `use:` and attach tags, step 6 instantiates the content, step 7
    applies the `use:` directives and attach tags in source order.
  * CreateDynamicElement (sec-createdynamicelement): step 3 applies the attributes, directives
    and attachments, step 4 instantiates the content.
  * InstantiateComponent (sec-instantiatecomponent): the instance script (a `$effect.pre` runs
    when it is created, sec-createpreeffect), then the template (step 4.b), then the deferred user
    effects (step 4.c).
  * CreateEffect (sec-createeffect): a new effect is appended to the [[Children]] of the current
    effect; ApplyAction (sec-applyaction) creates a `user` effect (with a `render` child for
    `update`), ApplyAttachment (sec-applyattachment) a `block` effect whose `branch` child holds the
    `user` effect, BindThis (sec-bindthis) a `user` effect with a `render` child,
    CreateTransitionManager and MaybeScheduleIntro (sec-createtransitionmanager,
    sec-maybescheduleintro) an effect that performs TransitionIn, which calls the transition
    function (sec-transitionin step 5, sec-gettransitionconfiguration).
  * The flush after the mount runs the user effects in tree order (sec-traverseeffecttree,
    sec-runusereffects); DestroyEffect tears an effect's children down before the effect
    (sec-destroyeffect, sec-destroyeffectchildren).

  The kinds of effects are those of the reactivity model (`SvelteReactivity.Kind`).

  Two placements are modelled (`Place`): the algorithms as written before the correction of step 5
  (`spec`), where `bind:this` and transition directives are among the directives of step 5, applied
  in source order before the content; and the placement of the reference implementation (`ref`),
  which the corrected steps 7 and 8 admit, where `bind:this` is applied
  after the content together with the actions and attachments, in source order, and the transition
  managers of a fragment are created after all its elements, children before parents. The theorems
  show what both give for actions and attachments, and where they differ.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
import SvelteReactivity.Basic
import SvelteRender.BindEventsDirectives

namespace SvelteRender.Integ

open SvelteReactivity (Kind)
open SvelteRender.BindEvents (DTree ETree applyOrder destroyOrder preL_append preL_leaves)

/-- Where `bind:this` (sec-bindthis) and transition directives (sec-createtransitionmanager,
    sec-maybescheduleintro) are applied: `spec` is step 5 of InstantiateRegularElement
    (sec-instantiateregularelement) read with the directives in source order; `ref` is the
    reference implementation (`bind:this` with step 7, intros at the end of the fragment,
    sec-instantiatefragment). -/
inductive Place where
  | spec
  | ref
deriving DecidableEq, Repr

/-- A start tag item, as far as the effects of the element are concerned
    (sec-instantiateregularelement):
    * `attr`: an attribute whose value is an expression: a `render` effect that applies it
      (sec-attribute-runtime-client);
    * `event type l`: an event attribute (AttachEventAttribute, sec-event-attributes): a listener
      added synchronously;
    * `bindThis l`: `bind:this` (sec-bindthis);
    * `trans l intro`: a transition directive (sec-createtransitionmanager), `intro` for
      `transition:` and `in:`;
    * `use l`: a `use:` directive (sec-applyaction), `param` when it has a parameter expression;
    * `attach l`: an attach tag (sec-applyattachment). -/
inductive Item where
  | attr
  | event (type l : String)
  | bindThis (l : String)
  | trans (l : String) (intro : Bool)
  | use (l : String) (param : Bool)
  | attach (l : String)
deriving DecidableEq, Repr

/-- A template: regular elements and `svelte:element` (`dyn`) with their items and content, and
    component elements (`comp pre body effs`: the instance script has the `$effect.pre` calls `pre`
    and the top-level `$effect` calls `effs`; `body` is its template). (sec-instantiateregularelement, sec-createdynamicelement, sec-instantiatecomponent) -/
inductive T where
  | el (items : List Item) (dyn : Bool) (cs : List T)
  | comp (pre : List String) (cs : List T) (effs : List String)

/-- What the function of a user effect calls when it runs (sec-runusereffects): an action
    (sec-applyaction step 1.a), an attachment (sec-applyattachment step 3.e.i), the assignment of
    BindThis (sec-bindthis step 2.a), the transition function of an intro (sec-transitionin step 5),
    or a top-level `$effect` callback (sec-createusereffect). -/
inductive Run where
  | action (l : String)
  | attach (l : String)
  | bindThis (l : String)
  | intro (l : String)
  | effect (l : String)
deriving DecidableEq, Repr

/-- The label of a run, as `DTree` names actions, attachments and `$effect`s. (sec-element-directive-application-order) -/
def Run.label : Run → String
  | .action l | .attach l | .bindThis l | .intro l | .effect l => l

/-- An effect created by CreateEffect (sec-createeffect, sec-reactivity-effect-records): its kind,
    the user code its function calls (for a `user` effect), and its [[Children]]. -/
inductive EN where
  | mk (kind : Kind) (run : Option Run) (kids : List EN)

/-- What happens synchronously while a template is instantiated: an event attribute adds its
    listener (AttachEventAttribute, sec-event-attributes), a `$effect.pre` callback runs
    (sec-createpreeffect, reactivity.effect.pre-during-init). -/
inductive Sync where
  | listen (type l : String)
  | pre (l : String)
deriving DecidableEq, Repr

/-- The result of instantiating a node: the effects appended to the current effect, the
    synchronous events, and (for `ref`) the intro effects whose creation the fragment defers. (sec-instantiatefragment) -/
structure Out where
  effs : List EN
  sync : List Sync
  intros : List EN

/-- ApplyAction (sec-applyaction step 1): a `user` effect, with the `render` effect of step 1.c.iii
    as its child when the directive has a parameter (whether `update` exists is a property of the
    returned object; the child is created in either case here, it has no run of its own). -/
def actionEff (l : String) (param : Bool) : EN :=
  .mk .user (some (.action l)) (if param then [.mk .render none []] else [])

/-- ApplyAttachment (sec-applyattachment step 3): a `block` effect whose `branch` child holds the
    `user` effect that calls the attachment (step 3.e.i). -/
def attachEff (l : String) : EN :=
  .mk .block none [.mk .branch none [.mk .user (some (.attach l)) []]]

/-- BindThis (sec-bindthis step 2): a `user` effect with a `render` child (step 2.a). -/
def bindThisEff (l : String) : EN :=
  .mk .user (some (.bindThis l)) [.mk .render none []]

/-- MaybeScheduleIntro step 3 (sec-maybescheduleintro): the effect that performs TransitionIn. -/
def introEff (l : String) : EN := .mk .user (some (.intro l)) []

/-- The effect of an item applied in step 5 of InstantiateRegularElement (with the other
    attributes and directives), for the placement `pl`. (sec-instantiateregularelement) -/
def step5Eff (pl : Place) : Item → List EN
  | .attr => [.mk .render none []]
  | .bindThis l => if pl = .spec then [bindThisEff l] else []
  | .trans l true => if pl = .spec then [introEff l] else []
  | _ => []

/-- The effect of an item applied after the content, in step 7 of InstantiateRegularElement
    (`use:` directives and attach tags, and for `ref` also `bind:this`), in source order. (sec-instantiateregularelement) -/
def step7Eff (pl : Place) : Item → List EN
  | .use l p => [actionEff l p]
  | .attach l => [attachEff l]
  | .bindThis l => if pl = .ref then [bindThisEff l] else []
  | _ => []

/-- The intro effects whose creation `ref` defers to the end of the fragment. (sec-maybescheduleintro) -/
def deferredIntro (pl : Place) : Item → List EN
  | .trans l true => if pl = .ref then [introEff l] else []
  | _ => []

/-- The synchronous events of the items of an element (AttachEventAttribute). (sec-event-attributes) -/
def syncOf : Item → List Sync
  | .event ty l => [.listen ty l]
  | _ => []

mutual
/-- The instantiation of a node (sec-instantiateregularelement, sec-createdynamicelement,
    sec-instantiatecomponent), for the placement `pl`. -/
def inst (pl : Place) : T → Out
  | .el items false cs =>
    let c := instL pl cs
    { effs := items.flatMap (step5Eff pl) ++ c.effs ++ items.flatMap (step7Eff pl)
      sync := items.flatMap syncOf ++ c.sync
      intros := c.intros ++ items.flatMap (deferredIntro pl) }
  | .el items true cs =>
    -- CreateDynamicElement step 3 (all items) before step 4 (the content)
    let c := instL pl cs
    { effs := items.flatMap (step5Eff pl) ++ items.flatMap (step7Eff pl) ++ c.effs
      sync := items.flatMap syncOf ++ c.sync
      intros := items.flatMap (deferredIntro pl) ++ c.intros }
  | .comp pre cs effs =>
    -- InstantiateComponent: step 4.a (pre effects run), 4.b (template; `ref` creates the
    -- deferred intro effects of the template at its end), 4.c (deferred user effects)
    let c := instL pl cs
    { effs := c.effs ++ c.intros ++ effs.map (fun e => .mk .user (some (.effect e)) [])
      sync := pre.map .pre ++ c.sync
      intros := [] }

/-- The nodes of a fragment, in order (sec-instantiatefragment). -/
def instL (pl : Place) : List T → Out
  | [] => ⟨[], [], []⟩
  | t :: ts =>
    let a := inst pl t
    let b := instL pl ts
    ⟨a.effs ++ b.effs, a.sync ++ b.sync, a.intros ++ b.intros⟩
end

/-- The effects of a mounted template: those of its nodes, then the intro effects that `ref`
    defers to the end of the root fragment. (sec-mount) -/
def mountEffs (pl : Place) (ts : List T) : List EN :=
  (instL pl ts).effs ++ (instL pl ts).intros

mutual
/-- The user effects of an effect tree in tree order, which is the order in which the flush after
    the mount runs them (sec-traverseeffecttree, sec-runusereffects). -/
def EN.runs : EN → List Run
  | .mk _ r kids => r.toList ++ EN.runsL kids
/-- `runs` of a forest (sec-effect-ordering). -/
def EN.runsL : List EN → List Run
  | [] => []
  | e :: es => e.runs ++ EN.runsL es
end

mutual
/-- The teardowns of DestroyEffect (sec-destroyeffect steps 2 and 5,
    sec-destroyeffectchildren): the children of an effect, in order, before the effect itself. A
    run of an action or attachment returns the teardown that calls `destroy` or the cleanup
    (sec-applyaction step 1.d, sec-applyattachment). -/
def EN.tds : EN → List Run
  | .mk _ r kids => EN.tdsL kids ++ r.toList
/-- `tds` of a forest (sec-destroyeffectchildren). -/
def EN.tdsL : List EN → List Run
  | [] => []
  | e :: es => e.tds ++ EN.tdsL es
end

/-! ## Lemmas -/

theorem runsL_append (a b : List EN) : EN.runsL (a ++ b) = EN.runsL a ++ EN.runsL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [EN.runsL, ih, List.append_assoc]

theorem tdsL_append (a b : List EN) : EN.tdsL (a ++ b) = EN.tdsL a ++ EN.tdsL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [EN.tdsL, ih, List.append_assoc]

theorem runsL_flatMap {α : Type} (f : α → List EN) (l : List α) :
    EN.runsL (l.flatMap f) = l.flatMap (fun a => EN.runsL (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, runsL_append, ih]

theorem tdsL_flatMap {α : Type} (f : α → List EN) (l : List α) :
    EN.tdsL (l.flatMap f) = l.flatMap (fun a => EN.tdsL (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, tdsL_append, ih]

/-! ## No user effect of a template has a user effect below it -/

mutual
/-- Whether no effect of the tree with a run has a descendant with a run: the effects that
    ApplyAction, ApplyAttachment, BindThis and MaybeScheduleIntro create only have `render`
    children (sec-applyaction step 1.c.iii, sec-applyattachment step 3, sec-bindthis step 2,
    sec-maybescheduleintro step 3, sec-createeffect). -/
def EN.flat : EN → Prop
  | .mk _ (some _) kids => EN.runsL kids = []
  | .mk _ none kids => EN.flatL kids
/-- `flat` for a forest. (sec-createeffect) -/
def EN.flatL : List EN → Prop
  | [] => True
  | e :: es => e.flat ∧ EN.flatL es
end

mutual
theorem tds_nil_of_runs_nil : ∀ e : EN, e.runs = [] → e.tds = []
  | .mk k r kids, h => by
    cases r with
    | some x => simp [EN.runs] at h
    | none =>
      simp only [EN.runs, Option.toList, List.nil_append] at h
      simp only [EN.tds, Option.toList, List.append_nil]
      exact tdsL_nil_of_runsL_nil kids h
theorem tdsL_nil_of_runsL_nil : ∀ es : List EN, EN.runsL es = [] → EN.tdsL es = []
  | [], _ => rfl
  | e :: es, h => by
    simp only [EN.runsL, List.append_eq_nil_iff] at h
    simp only [EN.tdsL, tds_nil_of_runs_nil e h.1, tdsL_nil_of_runsL_nil es h.2, List.nil_append]
end

mutual
theorem tds_eq_runs_of_flat : ∀ e : EN, e.flat → e.tds = e.runs
  | .mk k (some x) kids, h => by
    simp only [EN.flat] at h
    simp only [EN.tds, EN.runs, h, tdsL_nil_of_runsL_nil kids h, List.nil_append, Option.toList,
      List.append_nil]
  | .mk k none kids, h => by
    simp only [EN.flat] at h
    simp only [EN.tds, EN.runs, Option.toList, List.append_nil, List.nil_append]
    exact tdsL_eq_runsL_of_flat kids h
theorem tdsL_eq_runsL_of_flat : ∀ es : List EN, EN.flatL es → EN.tdsL es = EN.runsL es
  | [], _ => rfl
  | e :: es, h => by
    simp only [EN.flatL] at h
    simp only [EN.tdsL, EN.runsL, tds_eq_runs_of_flat e h.1, tdsL_eq_runsL_of_flat es h.2]
end

theorem flatL_append : ∀ (a b : List EN), EN.flatL a → EN.flatL b → EN.flatL (a ++ b)
  | [], _, _, hb => hb
  | _ :: es, b, ha, hb => ⟨ha.1, flatL_append es b ha.2 hb⟩

theorem flatL_flatMap {α : Type} (f : α → List EN) (hf : ∀ a, EN.flatL (f a)) :
    ∀ l : List α, EN.flatL (l.flatMap f)
  | [] => trivial
  | a :: l => by rw [List.flatMap_cons]; exact flatL_append _ _ (hf a) (flatL_flatMap f hf l)

theorem flatL_step5 (pl : Place) (i : Item) : EN.flatL (step5Eff pl i) := by
  cases i with
  | attr => simp [step5Eff, EN.flatL, EN.flat]
  | event => simp [step5Eff, EN.flatL]
  | bindThis l => cases pl <;> simp [step5Eff, bindThisEff, EN.flatL, EN.flat, EN.runsL, EN.runs]
  | trans l intro =>
    cases intro <;> cases pl <;> simp [step5Eff, introEff, EN.flatL, EN.flat, EN.runsL]
  | use => simp [step5Eff, EN.flatL]
  | attach => simp [step5Eff, EN.flatL]

theorem flatL_step7 (pl : Place) (i : Item) : EN.flatL (step7Eff pl i) := by
  cases i with
  | attr => simp [step7Eff, EN.flatL]
  | event => simp [step7Eff, EN.flatL]
  | bindThis l => cases pl <;> simp [step7Eff, bindThisEff, EN.flatL, EN.flat, EN.runsL, EN.runs]
  | trans => simp [step7Eff, EN.flatL]
  | use l p =>
    cases p <;> simp [step7Eff, actionEff, EN.flatL, EN.flat, EN.runsL, EN.runs]
  | attach l => simp [step7Eff, attachEff, EN.flatL, EN.flat, EN.runsL]

theorem flatL_deferred (pl : Place) (i : Item) : EN.flatL (deferredIntro pl i) := by
  cases i with
  | trans l intro =>
    cases intro <;> cases pl <;> simp [deferredIntro, introEff, EN.flatL, EN.flat, EN.runsL]
  | _ => simp [deferredIntro, EN.flatL]

theorem flatL_effects (es : List String) :
    EN.flatL (es.map (fun e => EN.mk .user (some (.effect e)) [])) := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨rfl, ih⟩

mutual
/-- The effects of every template are flat. -/
theorem inst_flat (pl : Place) : ∀ t : T, EN.flatL (inst pl t).effs ∧ EN.flatL (inst pl t).intros
  | .el items false cs => by
    have h := instL_flat pl cs
    simp only [inst]
    exact ⟨flatL_append _ _ (flatL_append _ _ (flatL_flatMap _ (flatL_step5 pl) items) h.1)
        (flatL_flatMap _ (flatL_step7 pl) items),
      flatL_append _ _ h.2 (flatL_flatMap _ (flatL_deferred pl) items)⟩
  | .el items true cs => by
    have h := instL_flat pl cs
    simp only [inst]
    exact ⟨flatL_append _ _ (flatL_append _ _ (flatL_flatMap _ (flatL_step5 pl) items)
        (flatL_flatMap _ (flatL_step7 pl) items)) h.1,
      flatL_append _ _ (flatL_flatMap _ (flatL_deferred pl) items) h.2⟩
  | .comp pre cs effs => by
    have h := instL_flat pl cs
    simp only [inst]
    exact ⟨flatL_append _ _ (flatL_append _ _ h.1 h.2) (flatL_effects effs), trivial⟩
theorem instL_flat (pl : Place) : ∀ ts : List T,
    EN.flatL (instL pl ts).effs ∧ EN.flatL (instL pl ts).intros
  | [] => ⟨trivial, trivial⟩
  | t :: ts => by
    have a := inst_flat pl t
    have b := instL_flat pl ts
    simp only [instL]
    exact ⟨flatL_append _ _ a.1 b.1, flatL_append _ _ a.2 b.2⟩
end

/-- **Teardowns in the order of the runs** (use.order.destroy, sec-destroyeffect): when a mounted
    template is destroyed, the teardowns of its actions, attachments, `bind:this` and `$effect`s
    run in the order in which the flush after the mount ran them, although the derived tree has
    nested effects (the `block` and `branch` effects of attachments, the `render` children of
    actions and of `bind:this`). Derived from DestroyEffect's children-first order and the shape of
    the effects that the algorithms create, for both placements. -/
theorem destroy_order_derived (pl : Place) (ts : List T) :
    EN.tdsL (mountEffs pl ts) = EN.runsL (mountEffs pl ts) := by
  have h := instL_flat pl ts
  exact tdsL_eq_runsL_of_flat _ (flatL_append _ _ h.1 h.2)

/-! ## Agreement with the effect tree of `DTree` -/

/-- The `use:` directives and attach tags of an element in source order, as `DTree` names them. (sec-element-directive-application-order) -/
def dirsOf (items : List Item) : List String :=
  items.flatMap fun
    | .use l _ => [l]
    | .attach l => [l]
    | _ => []

/-- Whether the items are only actions and attachments (and attributes and event attributes),
    which is what `DTree` describes. (sec-element-directive-application-order) -/
def plainItem : Item → Bool
  | .bindThis _ => false
  | .trans _ _ => false
  | _ => true

mutual
/-- Templates without `bind:this` and transition directives. (sec-element-directive-application-order) -/
def T.plain : T → Bool
  | .el items _ cs => items.all plainItem && T.plainL cs
  | .comp _ cs _ => T.plainL cs
/-- `plain` of a fragment. (sec-element-directive-application-order) -/
def T.plainL : List T → Bool
  | [] => true
  | t :: ts => t.plain && T.plainL ts
end

mutual
/-- The `DTree` of a template (`SvelteRender/BindEventsDirectives.lean`). (sec-element-directive-application-order) -/
def T.toD : T → DTree
  | .el items dyn cs => .el (dirsOf items) dyn (T.toDL cs)
  | .comp _ cs effs => .comp (T.toDL cs) effs
/-- `toD` of a fragment. (sec-element-directive-application-order) -/
def T.toDL : List T → List DTree
  | [] => []
  | t :: ts => t.toD :: T.toDL ts
end

theorem step5_plain (pl : Place) (i : Item) (h : plainItem i = true) :
    EN.runsL (step5Eff pl i) = [] := by
  cases i <;> simp_all [plainItem, step5Eff, EN.runsL, EN.runs]

theorem step7_plain (pl : Place) (i : Item) (h : plainItem i = true) :
    (EN.runsL (step7Eff pl i)).map Run.label = dirsOf [i] := by
  cases i with
  | use l p => cases p <;> simp [step7Eff, actionEff, EN.runsL, EN.runs, dirsOf, Run.label]
  | attach l => simp [step7Eff, attachEff, EN.runsL, EN.runs, dirsOf, Run.label]
  | _ => simp_all [plainItem, step7Eff, EN.runsL, dirsOf]

theorem deferred_plain (pl : Place) (i : Item) (h : plainItem i = true) :
    deferredIntro pl i = [] := by
  cases i <;> simp_all [plainItem, deferredIntro]

theorem dirsOf_cons (i : Item) (items : List Item) :
    dirsOf (i :: items) = dirsOf [i] ++ dirsOf items := by
  simp [dirsOf, List.flatMap_cons]

theorem step7_items (pl : Place) : ∀ items : List Item, items.all plainItem = true →
    (EN.runsL (items.flatMap (step7Eff pl))).map Run.label = dirsOf items
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, runsL_append, List.map_append, step7_plain pl i h.1,
      step7_items pl is h.2, ← dirsOf_cons]

theorem step5_items (pl : Place) : ∀ items : List Item, items.all plainItem = true →
    EN.runsL (items.flatMap (step5Eff pl)) = []
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, runsL_append, step5_plain pl i h.1, step5_items pl is h.2]; rfl

theorem deferred_items (pl : Place) : ∀ items : List Item, items.all plainItem = true →
    items.flatMap (deferredIntro pl) = []
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, deferred_plain pl i h.1, deferred_items pl is h.2]; rfl

theorem effects_runs (effs : List String) :
    (EN.runsL (effs.map (fun e => EN.mk .user (some (.effect e)) []))).map Run.label = effs := by
  induction effs with
  | nil => rfl
  | cons e es ih => simp [EN.runsL, EN.runs, Run.label] at ih ⊢; exact ih

mutual
/-- **The effect tree of `DTree` is derived** (sec-element-directive-application-order): for a
    template of elements with actions and attachments, `svelte:element` and components with
    `$effect`s, the user effects that InstantiateRegularElement, CreateDynamicElement,
    InstantiateComponent, ApplyAction and ApplyAttachment create, run in tree order, are
    `applyOrder` of its `DTree`, for both placements. So `children_first` and
    `svelte_element_first` (use.order.element, use.order.tree, use.order.svelte-element), and
    `destroy_order_eq`, which were stated of a tree defined from the prose, hold of the tree that
    the algorithms build. -/
theorem inst_runs (pl : Place) : ∀ t : T, t.plain = true →
    (EN.runsL (inst pl t).effs).map Run.label = ETree.pre t.toD.effects ∧ (inst pl t).intros = []
  | .el items false cs, h => by
    simp only [T.plain, Bool.and_eq_true] at h
    have ih := instL_runs pl cs h.2
    simp only [inst, T.toD, DTree.effects, ETree.pre, preL_append, runsL_append, List.map_append,
      step5_items pl items h.1, step7_items pl items h.1, ih.1, ih.2, deferred_items pl items h.1,
      List.nil_append, List.append_nil, preL_leaves, dirsOf]
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl
  | .el items true cs, h => by
    simp only [T.plain, Bool.and_eq_true] at h
    have ih := instL_runs pl cs h.2
    simp only [inst, T.toD, DTree.effects, ETree.pre, preL_append, runsL_append, List.map_append,
      step5_items pl items h.1, step7_items pl items h.1, ih.1, ih.2, deferred_items pl items h.1,
      List.nil_append, List.append_nil, preL_leaves, dirsOf]
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl
  | .comp pre cs effs, h => by
    simp only [T.plain] at h
    have ih := instL_runs pl cs h
    simp only [inst, T.toD, DTree.effects, ETree.pre, preL_append, runsL_append, List.map_append,
      ih.1, ih.2, effects_runs, preL_leaves, List.append_nil]
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl
theorem instL_runs (pl : Place) : ∀ ts : List T, T.plainL ts = true →
    (EN.runsL (instL pl ts).effs).map Run.label = ETree.preL (DTree.effectsL (T.toDL ts)) ∧
      (instL pl ts).intros = []
  | [], _ => ⟨rfl, rfl⟩
  | t :: ts, h => by
    simp only [T.plainL, Bool.and_eq_true] at h
    have a := inst_runs pl t h.1
    have b := instL_runs pl ts h.2
    simp only [instL, runsL_append, List.map_append, a.1, b.1, a.2, b.2, T.toDL, DTree.effectsL,
      ETree.preL, List.append_nil]
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl
end

/-! ## Where the placements differ -/

/-- `InFrag t items`: an element of the fragment `t` with the items `items`, not inside a component
    (the elements whose transition managers `ref` creates at the end of that fragment). (sec-instantiatefragment) -/
inductive InFrag : T → List Item → Prop
  | here (items : List Item) (dyn : Bool) (cs : List T) : InFrag (.el items dyn cs) items
  | child (items : List Item) (dyn : Bool) (cs : List T) (t : T) (is : List Item) :
      t ∈ cs → InFrag t is → InFrag (.el items dyn cs) is

theorem mem_runsL_flatMap {α : Type} (f : α → List EN) {l : List α} {a : α} {r : Run}
    (ha : a ∈ l) (hr : r ∈ EN.runsL (f a)) : r ∈ EN.runsL (l.flatMap f) := by
  rw [runsL_flatMap]; exact List.mem_flatMap.mpr ⟨a, ha, hr⟩

theorem mem_runsL_instL {pl : Place} {t : T} {ts : List T} {r : Run} (ht : t ∈ ts)
    (sel : Out → List EN) (hsel : ∀ ts : List T, sel (instL pl ts) =
      match ts with | [] => [] | t :: ts => sel (inst pl t) ++ sel (instL pl ts))
    (hr : r ∈ EN.runsL (sel (inst pl t))) : r ∈ EN.runsL (sel (instL pl ts)) := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    rw [hsel (u :: us), runsL_append, List.mem_append]
    rcases List.mem_cons.mp ht with rfl | h
    · exact .inl hr
    · exact .inr (ih h)

theorem effs_instL (pl : Place) (ts : List T) : (instL pl ts).effs =
    match ts with | [] => [] | t :: ts => (inst pl t).effs ++ (instL pl ts).effs := by
  cases ts <;> rfl

theorem intros_instL (pl : Place) (ts : List T) : (instL pl ts).intros =
    match ts with | [] => [] | t :: ts => (inst pl t).intros ++ (instL pl ts).intros := by
  cases ts <;> rfl

/-- With the placement of the reference, the `bind:this` of an element of a fragment is applied by
    an effect of the fragment's nodes. -/
theorem ref_bindThis_mem {t : T} {items : List Item} (h : InFrag t items) {x : String}
    (hx : Item.bindThis x ∈ items) : Run.bindThis x ∈ EN.runsL (inst .ref t).effs := by
  induction h with
  | here items dyn cs =>
    cases dyn <;> simp only [inst, runsL_append, List.mem_append]
    · exact .inr (mem_runsL_flatMap _ hx (by simp [step7Eff, bindThisEff, EN.runsL, EN.runs]))
    · exact .inl (.inr (mem_runsL_flatMap _ hx (by simp [step7Eff, bindThisEff, EN.runsL, EN.runs])))
  | child items dyn cs t is hm _ ih =>
    have := mem_runsL_instL hm Out.effs (effs_instL .ref) (ih hx)
    cases dyn <;> simp only [inst, runsL_append, List.mem_append]
    · exact .inl (.inr this)
    · exact .inr this

/-- With the placement of the reference, the intro of an element of a fragment is one of the
    intro effects that the fragment creates at its end. -/
theorem ref_intro_mem {t : T} {items : List Item} (h : InFrag t items) {l : String}
    (hl : Item.trans l true ∈ items) : Run.intro l ∈ EN.runsL (inst .ref t).intros := by
  induction h with
  | here items dyn cs =>
    cases dyn <;> simp only [inst, runsL_append, List.mem_append]
    · exact .inr (mem_runsL_flatMap _ hl (by simp [deferredIntro, introEff, EN.runsL, EN.runs]))
    · exact .inl (mem_runsL_flatMap _ hl (by simp [deferredIntro, introEff, EN.runsL, EN.runs]))
  | child items dyn cs t is hm _ ih =>
    have := mem_runsL_instL hm Out.intros (intros_instL .ref) (ih hl)
    cases dyn <;> simp only [inst, runsL_append, List.mem_append]
    · exact .inl this
    · exact .inr this

theorem deferred_only (pl : Place) (i : Item) : ∀ r ∈ EN.runsL (deferredIntro pl i), ∃ l, r = .intro l := by
  cases i with
  | trans l intro =>
    cases intro <;> cases pl <;> simp [deferredIntro, introEff, EN.runsL, EN.runs]
  | _ => simp [deferredIntro, EN.runsL]

mutual
/-- The deferred effects of a fragment are intros only. -/
theorem intros_only (pl : Place) : ∀ t : T, ∀ r ∈ EN.runsL (inst pl t).intros, ∃ l, r = .intro l
  | .el items false cs, r, h => by
    simp only [inst, runsL_append, List.mem_append, runsL_flatMap, List.mem_flatMap] at h
    rcases h with h | ⟨i, _, h⟩
    · exact introsL_only pl cs r h
    · exact deferred_only pl i r h
  | .el items true cs, r, h => by
    simp only [inst, runsL_append, List.mem_append, runsL_flatMap, List.mem_flatMap] at h
    rcases h with ⟨i, _, h⟩ | h
    · exact deferred_only pl i r h
    · exact introsL_only pl cs r h
  | .comp _ _ _, r, h => by simp [inst, EN.runsL] at h
theorem introsL_only (pl : Place) : ∀ ts : List T, ∀ r ∈ EN.runsL (instL pl ts).intros,
    ∃ l, r = .intro l
  | [], r, h => by simp [instL, EN.runsL] at h
  | t :: ts, r, h => by
    simp only [instL, runsL_append, List.mem_append] at h
    rcases h with h | h
    · exact intros_only pl t r h
    · exact introsL_only pl ts r h
end

/-- **`bind:this` before the first intro** (transition.params.bind-this), for the placement of
    the reference: for an element of the root fragment with `bind:this` and an intro, the flush after
    the mount runs the effect of `bind:this` (which assigns the element) in a first part of its user
    effects, and the intro (whose TransitionIn evaluates the function reference and the parameters)
    in a second part, which consists of intros only. -/
theorem ref_bindThis_before_intro {ts : List T} {t : T} (ht : t ∈ ts) {items : List Item}
    (h : InFrag t items) {x l : String} (hx : Item.bindThis x ∈ items)
    (hl : Item.trans l true ∈ items) :
    ∃ A B, EN.runsL (mountEffs .ref ts) = A ++ B ∧ Run.bindThis x ∈ A ∧ Run.intro l ∈ B ∧
      ∀ r ∈ B, ∃ l', r = .intro l' :=
  ⟨_, _, runsL_append _ _, mem_runsL_instL ht Out.effs (effs_instL .ref) (ref_bindThis_mem h hx),
    mem_runsL_instL ht Out.intros (intros_instL .ref) (ref_intro_mem h hl), introsL_only .ref ts⟩

/-- **Step 5 as written can call a transition function before `bind:this`**: if step 5 of
    InstantiateRegularElement applies the directives of an element in source order, the intro of
    `<div in:t bind:this={x}>` (created by CreateTransitionManager and MaybeScheduleIntro) runs
    before the effect of BindThis, so the function reference and parameters of `t` cannot read the
    element through `x`, contradicting transition.params.bind-this. (The reference applies
    `bind:this` after the content and creates the transition managers at the end of the fragment,
    `ref_bindThis_before_intro`.) -/
theorem spec_intro_before_bindThis :
    EN.runsL (mountEffs .spec [.el [.trans "t" true, .bindThis "x"] false []]) =
      [.intro "t", .bindThis "x"] := rfl

/-- The runs of a regular element: those of step 5, then those of its content, then those of
    step 7 (sec-instantiateregularelement). -/
theorem runs_el (pl : Place) (items : List Item) (cs : List T) :
    EN.runsL (inst pl (.el items false cs)).effs =
      EN.runsL (items.flatMap (step5Eff pl)) ++ EN.runsL (instL pl cs).effs ++
        EN.runsL (items.flatMap (step7Eff pl)) := by
  simp only [inst, runsL_append]

/-- **Where `bind:this` runs** (sec-bindthis, bind.this.timing): as written, the effect of
    `bind:this` of a regular element is created in step 5, before the content, so it runs before
    every action, attachment and `$effect` of the content; with the placement of the reference it
    is created after the content, so it runs after them. A test that reads the variable of
    `bind:this` of an element in an action of an element inside it distinguishes the two
    (the reference gives the second, see sec-annex-d-render-integration). -/
theorem bindThis_placement (items : List Item) (cs : List T) (x : String)
    (hx : Item.bindThis x ∈ items) :
    (∃ A, EN.runsL (inst .spec (.el items false cs)).effs =
        A ++ EN.runsL (instL .spec cs).effs ++ EN.runsL (items.flatMap (step7Eff .spec)) ∧
        Run.bindThis x ∈ A) ∧
    (∃ B, EN.runsL (inst .ref (.el items false cs)).effs =
        EN.runsL (items.flatMap (step5Eff .ref)) ++ EN.runsL (instL .ref cs).effs ++ B ∧
        Run.bindThis x ∈ B) :=
  ⟨⟨_, runs_el .spec items cs,
      mem_runsL_flatMap _ hx (by simp [step5Eff, bindThisEff, EN.runsL, EN.runs])⟩,
   ⟨_, runs_el .ref items cs,
      mem_runsL_flatMap _ hx (by simp [step7Eff, bindThisEff, EN.runsL, EN.runs])⟩⟩

/-! ## Listeners of bindings and event attributes -/

/-- A listener of one element for one event type: that of an event attribute or that of a binding
    (sec-bind-runtime-events, sec-event-attributes). -/
inductive LKind where
  | eventAttr
  | binding
deriving DecidableEq, Repr

/-- The order in which the listeners of the element run for a non-delegated event type: the order
    in which they were added (DOM, "inner invoke"). (sec-event-attributes, sec-bind-runtime-events) -/
def runOrder (added : List LKind) : List LKind := added

/-- event.attach.after-bindings: the handler of the event attribute is called after the listener of
    the binding. (sec-event-attributes) -/
def AfterBindings (added : List LKind) : Prop :=
  ∃ A B, runOrder added = A ++ B ∧ LKind.binding ∈ A ∧ LKind.eventAttr ∈ B ∧ LKind.eventAttr ∉ A

/-- bind.runtime.handler-order-direct as it was written before its correction: for a non-delegated
    type, the listener of the event attribute is added before the listener of the binding.
    (sec-bind-runtime-events) -/
def AddedFirst (added : List LKind) : Prop :=
  ∃ A B, added = A ++ B ∧ LKind.eventAttr ∈ A ∧ LKind.binding ∈ B ∧ LKind.binding ∉ A

/-- **The two requirements on the order of the listeners of a non-delegated event type conflict**:
    no order of one event attribute listener and one binding listener on an element satisfies both
    event.attach.after-bindings and bind.runtime.handler-order-direct as it was written before its
    correction (for example `ontoggle` with `bind:open` on a `details` element). The requirement now
    agrees with event.attach.after-bindings. -/
theorem listener_requirements_conflict (added : List LKind) :
    ¬ (AfterBindings added ∧ AddedFirst added) := by
  rintro ⟨⟨A, B, h1, hb, _, hne⟩, ⟨C, D, h2, he', _, hnb⟩⟩
  simp only [runOrder] at h1
  rw [h1] at h2
  rcases List.append_eq_append_iff.mp h2 with ⟨m, hC, _⟩ | ⟨m, hA, _⟩
  · exact hnb (hC ▸ List.mem_append_left _ hb)
  · exact hne (hA ▸ List.mem_append_left _ he')

/-! ## Event attributes and `$effect.pre` before the user effects -/

/-- What a mount does that can be observed, in order (sec-mount): the synchronous events of the
    instantiation (step 2.d: AttachEventAttribute in step 5 of InstantiateRegularElement and step 3
    of CreateDynamicElement, `$effect.pre` callbacks run by CreatePreEffect during the
    initialization, sec-createpreeffect), then the runs of the user effects by the flush that
    follows (sec-flush, sec-runusereffects). -/
inductive Obs where
  | sync (e : Sync)
  | run (r : Run)
deriving DecidableEq, Repr

/-- The observations of a mount, for the placement `pl` (sec-mount, sec-flush). -/
def mountTrace (pl : Place) (ts : List T) : List Obs :=
  (instL pl ts).sync.map .sync ++ (EN.runsL (mountEffs pl ts)).map .run

/-- `InTree t items`: an element with the items `items` anywhere in the template `t`, also inside
    the template of a component element (sec-instantiatefragment, sec-instantiatecomponent). -/
inductive InTree : T → List Item → Prop
  | here (items : List Item) (dyn : Bool) (cs : List T) : InTree (.el items dyn cs) items
  | el (items : List Item) (dyn : Bool) (cs : List T) (t : T) (is : List Item) :
      t ∈ cs → InTree t is → InTree (.el items dyn cs) is
  | comp (pre : List String) (cs : List T) (effs : List String) (t : T) (is : List Item) :
      t ∈ cs → InTree t is → InTree (.comp pre cs effs) is

theorem mem_sync_instL {pl : Place} {t : T} {ts : List T} {e : Sync} (ht : t ∈ ts)
    (he : e ∈ (inst pl t).sync) : e ∈ (instL pl ts).sync := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    simp only [instL, List.mem_append]
    rcases List.mem_cons.mp ht with rfl | h
    · exact .inl he
    · exact .inr (ih h)

theorem listen_mem {pl : Place} {t : T} {items : List Item} (h : InTree t items) {ty l : String}
    (he : Item.event ty l ∈ items) : Sync.listen ty l ∈ (inst pl t).sync := by
  have hs : Sync.listen ty l ∈ items.flatMap syncOf := List.mem_flatMap.mpr ⟨_, he, by simp [syncOf]⟩
  induction h with
  | here items dyn cs => cases dyn <;> simp only [inst, List.mem_append] <;> exact .inl hs
  | el items dyn cs t is hm _ ih =>
    cases dyn <;> simp only [inst, List.mem_append] <;> exact .inr (mem_sync_instL hm (ih he hs))
  | comp pre cs effs t is hm _ ih =>
    simp only [inst, List.mem_append]; exact .inr (mem_sync_instL hm (ih he hs))

/-- The run of a `use:` directive or attach tag of an element, with label `a`. (sec-applyaction, sec-applyattachment) -/
def dirRun : Item → Option Run
  | .use a _ => some (.action a)
  | .attach a => some (.attach a)
  | _ => none

theorem dirRun_mem (pl : Place) {i : Item} {r : Run} (hi : dirRun i = some r) :
    r ∈ EN.runsL (step7Eff pl i) := by
  cases i with
  | use a p => cases p <;> simp_all [dirRun, step7Eff, actionEff, EN.runsL, EN.runs]
  | attach a => simp_all [dirRun, step7Eff, attachEff, EN.runsL, EN.runs]
  | _ => simp [dirRun] at hi

theorem dir_mem {pl : Place} {t : T} {items : List Item} (h : InTree t items) {i : Item} {r : Run}
    (hi : i ∈ items) (hr : dirRun i = some r) : r ∈ EN.runsL (inst pl t).effs := by
  have h7 : r ∈ EN.runsL (items.flatMap (step7Eff pl)) := mem_runsL_flatMap _ hi (dirRun_mem pl hr)
  induction h with
  | here items dyn cs =>
    cases dyn <;> simp only [inst, runsL_append, List.mem_append]
    · exact .inr h7
    · exact .inl (.inr h7)
  | el items dyn cs t is hm _ ih =>
    have := mem_runsL_instL hm Out.effs (effs_instL pl) (ih hi h7)
    cases dyn <;> simp only [inst, runsL_append, List.mem_append]
    · exact .inl (.inr this)
    · exact .inr this
  | comp pre cs effs t is hm _ ih =>
    have := mem_runsL_instL hm Out.effs (effs_instL pl) (ih hi h7)
    simp only [inst, runsL_append, List.mem_append]
    exact .inl (.inl this)

/-- **Event attributes are attached before the actions and attachments run**
    (event.attach.before-actions): for an element anywhere in a mounted template (also inside a
    component) with an event attribute and a `use:` directive or attach tag, the listener of the
    event attribute is added by the instantiation (AttachEventAttribute, a synchronous step of step
    5 of InstantiateRegularElement or step 3 of CreateDynamicElement), and the action or attachment
    runs in the flush that follows (its `user` effect, sec-applyaction, sec-applyattachment), for
    both placements. The order of the two phases is that of `mount` followed by the flush
    (`mountTrace`). -/
theorem listen_before_dirs (pl : Place) {ts : List T} {t : T} (ht : t ∈ ts) {items : List Item}
    (h : InTree t items) {ty l : String} (he : Item.event ty l ∈ items) {i : Item} {r : Run}
    (hi : i ∈ items) (hr : dirRun i = some r) :
    ∃ A B, mountTrace pl ts = A ++ B ∧ Obs.sync (.listen ty l) ∈ A ∧ Obs.run r ∈ B ∧
      ∀ o ∈ B, ∃ r', o = .run r' := by
  refine ⟨_, _, rfl, List.mem_map.mpr ⟨_, mem_sync_instL ht (listen_mem h he), rfl⟩,
    List.mem_map.mpr ⟨r, ?_, rfl⟩, fun o ho => ?_⟩
  · simp only [mountEffs, runsL_append, List.mem_append]
    exact .inl (mem_runsL_instL ht Out.effs (effs_instL pl) (dir_mem h hi hr))
  · obtain ⟨r', _, rfl⟩ := List.mem_map.mp ho
    exact ⟨r', rfl⟩

/-- **`$effect.pre` callbacks of a component run before the actions and attachments of its
    template** (use.order.effects, reactivity.effect.pre-during-init): the callbacks of the
    `$effect.pre` calls of a component's script run when they are created, during the
    instantiation, and every action and attachment of an element of its template runs in the flush
    that follows. -/
theorem pre_before_dirs (pl : Place) {ts : List T} {pre : List String} {cs : List T}
    {effs : List String} (ht : T.comp pre cs effs ∈ ts) {p : String} (hp : p ∈ pre) {t : T}
    (hc : t ∈ cs) {items : List Item} (h : InTree t items) {i : Item} {r : Run} (hi : i ∈ items)
    (hr : dirRun i = some r) :
    ∃ A B, mountTrace pl ts = A ++ B ∧ Obs.sync (.pre p) ∈ A ∧ Obs.run r ∈ B ∧
      ∀ o ∈ B, ∃ r', o = .run r' := by
  have hs : Sync.pre p ∈ (inst pl (.comp pre cs effs)).sync := by
    simp only [inst, List.mem_append]; exact .inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨_, _, rfl, List.mem_map.mpr ⟨_, mem_sync_instL ht hs, rfl⟩,
    List.mem_map.mpr ⟨r, ?_, rfl⟩, fun o ho => ?_⟩
  · simp only [mountEffs, runsL_append, List.mem_append]
    exact .inl (mem_runsL_instL ht Out.effs (effs_instL pl)
      (dir_mem (InTree.comp pre cs effs t items hc h) hi hr))
  · obtain ⟨r', _, rfl⟩ := List.mem_map.mp ho
    exact ⟨r', rfl⟩

end SvelteRender.Integ
