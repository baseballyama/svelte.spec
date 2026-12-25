/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): the component nodes
  of a lowered program are the component elements of its templates.

  `lower_comps`: every component node that the lowering of a template creates, at any depth and in
  every snippet body that it registers, comes from a component element `e` of the template
  (`CompOf`): its attribute props are the attributes of `e`, and its snippet props are the direct
  snippet blocks of `e` and, when `e` passes its content, the prop `children`. The number of each
  snippet prop finds, in the table of the program, the lowered body of its own block or content.

  Requirements: component.props.snippets, component.props.children, component.props.children-absent,
  component.props.children-preserve-whitespace, component.props.children-attribute. See
  spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05
import SvelteRender.RowsOptionsLower

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteRender.Rows (ChildFrag RChild)

/-! ## Places in the template -/

/-- Whether a node is a `pre` or `textarea` element, whose content keeps its white space
    (sec-cleanfragmentnodes). -/
def isPre : Node → Bool
  | .element e => match e.form with
    | .regular => e.name == "pre" || e.name == "textarea"
    | _ => false
  | _ => false

/-- `At b l b' n`: the node `n` occurs in the fragment `l` at some depth; white space is preserved
    in `l` when `b` holds, and in the fragment that directly contains `n` when `b'` holds
    (sec-cleanfragmentnodes: with the option, and below `pre` and `textarea`). -/
inductive At : Bool → List Node → Bool → Node → Prop where
  | mem {b : Bool} {l : List Node} {n : Node} : n ∈ l → At b l b n
  | sub {b b' : Bool} {l : List Node} {m : Node} {c : List Node} {n : Node} :
      m ∈ l → ChildFrag m c → At (b || isPre m) c b' n → At b l b' n

theorem at_trans {o b : Bool} {l : List Node} {m : Node} (h : At o l b m) :
    ∀ {c : List Node}, ChildFrag m c → ∀ {b' : Bool} {n : Node}, At (b || isPre m) c b' n →
      At o l b' n := by
  induction h with
  | mem hm => exact fun hc _ _ hn => .sub hm hc hn
  | sub hm hc' _ ih => exact fun hc _ _ hn => .sub hm hc' (ih hc hn)

theorem at_mono {b b' : Bool} {l l' : List Node} (hs : ∀ x ∈ l, x ∈ l') {n : Node}
    (h : At b l b' n) : At b l' b' n := by
  cases h with
  | mem hm => exact .mem (hs _ hm)
  | sub hm hc hd => exact .sub (hs _ hm) hc hd

/-- With the option, white space is preserved at every place
    (component.props.children-preserve-whitespace). -/
theorem at_preserved {l : List Node} {b' : Bool} {n : Node} (h : At true l b' n) : b' = true := by
  have key : ∀ {b b' : Bool} {l : List Node} {n : Node}, At b l b' n → b = true → b' = true := by
    intro b b' l n h
    induction h with
    | mem _ => exact id
    | sub _ _ _ ih => intro h; subst h; exact ih rfl
  exact key h rfl

/-- The node `n` occurs in the fragment `l` below a `pre` or `textarea` element. -/
def BelowPre (l : List Node) (n : Node) : Prop :=
  ∃ m b c b', At false l b m ∧ isPre m = true ∧ ChildFrag m c ∧ At true c b' n

/-- Without the option, white space is preserved only below `pre` and `textarea` elements
    (component.props.children-absent). -/
theorem at_preserved_only {l : List Node} {n : Node} (h : At false l true n) : BelowPre l n := by
  have key : ∀ {b b' : Bool} {l : List Node} {n : Node}, At b l b' n → b = false → b' = true →
      BelowPre l n := by
    intro b b' l n h
    induction h with
    | mem _ => intro h1 h2; rw [h1] at h2; cases h2
    | @sub b b' l m c n hm hc hd ih =>
      intro h1 h2
      subst h1
      cases hp : isPre m with
      | true => rw [hp] at hd; exact ⟨m, false, c, b', .mem hm, hp, hc, hd⟩
      | false =>
        obtain ⟨m', b1, c', b2, h3, h4, h5, h6⟩ := ih (by rw [hp]; rfl) h2
        exact ⟨m', b1, c', b2, .sub hm hc (by rw [hp]; exact h3), h4, h5, h6⟩
  exact key h rfl rfl

/-- A node of the lowering occurs in a list at some depth (sec-annex-d-render-core). -/
inductive NodeIn : List RNode → RNode → Prop where
  | mem {l : List RNode} {n : RNode} : n ∈ l → NodeIn l n
  | sub {l : List RNode} {m : RNode} {c : List RNode} {n : RNode} :
      m ∈ l → RChild m c → NodeIn c n → NodeIn l n

theorem nodeIn_append {a b : List RNode} {n : RNode} (h : NodeIn (a ++ b) n) :
    NodeIn a n ∨ NodeIn b n := by
  cases h with
  | mem hm => exact (List.mem_append.mp hm).imp .mem .mem
  | sub hm hc hd => exact (List.mem_append.mp hm).imp (.sub · hc hd) (.sub · hc hd)

/-- The nodes of a component element that are not snippet blocks: its content
    (sec-createcomponentprops step 5). -/
def contentOf (ns : List Node) : List Node :=
  ns.filter fun nd => match nd with
    | .snippetBlock _ => false
    | _ => true

/-! ## What a component node of the program is -/

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

/-- The props of a component node, from its element `e` (sec-createcomponentprops steps 2.b, 4 and
    5), with the snippet table `T` of the program; `f` is the context in which the snippet blocks and
    the content are lowered:

    * the attribute props are those of the attributes of `e`;
    * the snippet blocks of `e` are declared together as `group`, one for each direct snippet block, in
      source order; the number of each finds the lowered body of its block;
    * when `e` passes its content, the snippet props are the group without `children` and the prop
      `children`, whose number finds the lowered content;
    * otherwise they are the group. -/
structure CompProps (T : List (Nat × SnipDef)) (e : Element) (f : FCtx)
    (group : List (String × Nat)) (props : List (String × AVal)) (snips : List (String × Nat)) :
    Prop where
  attrs : compProps e.attributes = .ok props
  names : group.map (·.1) = snippetNames e.children
  blocks : (snippetNames e.children).Nodup → ∀ b ∈ blocksOf e.children, ∃ i d,
    group.lookup b.name.name = some i ∧ T.lookup i = some d ∧
      Entry comps rc f (paramsOf b.parameters) group b.body d
  content : passesContent f.preserve e.attributes e.children = true → ∃ i d,
    snips = group.filter (fun g => g.1 != "children") ++ [("children", i)] ∧
      T.lookup i = some d ∧ Entry comps rc f none group (contentOf e.children) d
  noContent : passesContent f.preserve e.attributes e.children = false → snips = group

/-- The component node `comp name props snips` comes from a component element of the template `tmpl`,
    compiled with the option `preserveWhitespace` when `opt` holds (sec-component-instantiation). -/
def CompOf (opt : Bool) (tmpl : List Node) (T : List (Nat × SnipDef)) (name : String)
    (props : List (String × AVal)) (snips : List (String × Nat)) : Prop :=
  ∃ e b f group, At opt tmpl b (.element e) ∧ e.form = .component ∧ e.name = name ∧
    f.preserve = b ∧ CompProps comps rc T e f group props snips

end

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))
  (opt : Bool) (tmpl : List Node) (T : List (Nat × SnipDef))

/-- Every component node of a list, at any depth, comes from an element of the template. -/
def AllC (out : List RNode) : Prop := ∀ name props snips, NodeIn out (.comp name props snips) →
  CompOf comps rc opt tmpl T name props snips

/-- A run extends the state; and under `H`, from a state with fresh numbers whose final table is part
    of `T`, the bodies that it adds satisfy `AllC`, and its result satisfies `F`. -/
def Gd {α : Type} (H : Prop) (m : LM α) (F : α → Prop) : Prop :=
  Keeps m ∧ (H → ∀ s a s', m s = .ok (a, s') → Fresh s → s'.snippets <+: T →
    (∀ p ∈ s'.snippets, p ∈ s.snippets ∨ AllC comps rc opt tmpl T p.2.body) ∧ F a)

/-- The nodes of a fragment in the context `f` are nodes of the template, with the same
    preservation of white space. -/
def InT (f : FCtx) (nodes : List Node) : Prop :=
  ∀ b n, At f.preserve nodes b n → At opt tmpl b n

/-- The nodes that white space processing leaves: text, or a node of the template. -/
def RunsT (f : FCtx) (nodes : List Node) : Prop :=
  ∀ m ∈ nodes, isTextN m = true ∨ At opt tmpl f.preserve m

end

section
variable {comps : List String} {rc : Js → Option (String × List Js × Bool)}
  {opt : Bool} {tmpl : List Node} {T : List (Nat × SnipDef)} {α β : Type}

theorem gd_bind {H : Prop} {m : LM α} {k : α → LM β} {F : α → Prop} {G : β → Prop}
    (h1 : Gd comps rc opt tmpl T H m F)
    (h2 : ∀ a, Gd comps rc opt tmpl T (H ∧ F a) (k a) G) :
    Gd comps rc opt tmpl T H (m >>= k) G := by
  refine ⟨keeps_bind h1.1 (fun a => (h2 a).1), fun hH s b s' h hf hT => ?_⟩
  obtain ⟨a, s1, hm, hk⟩ := bind_ok.mp h
  have e2 := (h2 a).1 _ _ _ hk
  obtain ⟨r1, fa⟩ := h1.2 hH s a s1 hm hf (e2.prefix.trans hT)
  obtain ⟨r2, gb⟩ := (h2 a).2 ⟨hH, fa⟩ s1 b s' hk ((h1.1 _ _ _ hm).fresh hf) hT
  exact ⟨fun p hp => (r2 p hp).elim (r1 p) .inr, gb⟩

theorem gd_pure {H : Prop} {a : α} {F : α → Prop} (h : H → F a) :
    Gd comps rc opt tmpl T H (pure a) F := by
  refine ⟨keeps_pure a, fun hH s b s' hr _ _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
  exact ⟨fun p hp => .inl hp, h hH⟩

theorem gd_throw {H : Prop} {e : String} {F : α → Prop} :
    Gd comps rc opt tmpl T H (throw e : LM α) F :=
  ⟨keeps_throw e, fun _ _ _ _ h => (throw_ok h).elim⟩

theorem gd_lift {H : Prop} {x : Except String α} {F : α → Prop} (h : ∀ a, x = .ok a → F a) :
    Gd comps rc opt tmpl T H (liftM x : LM α) F := by
  refine ⟨keeps_lift x, fun _ s b s' hr _ _ => ?_⟩
  obtain ⟨hx, rfl⟩ := lift_ok.mp hr
  exact ⟨fun p hp => .inl hp, h _ hx⟩

theorem gd_weaken {H H' : Prop} {m : LM α} {F : α → Prop} (hw : H' → H)
    (h : Gd comps rc opt tmpl T H m F) : Gd comps rc opt tmpl T H' m F :=
  ⟨h.1, fun hH => h.2 (hw hH)⟩

theorem gd_foldrM {H : Prop} {F : α → Prop} (g : β → α → LM α) :
    ∀ (l : List β) (init : α), (H → F init) →
      (∀ b ∈ l, ∀ a, Gd comps rc opt tmpl T (H ∧ F a) (g b a) F) →
      Gd comps rc opt tmpl T H (l.foldrM g init) F
  | [], init, hi, _ => gd_pure hi
  | b :: l, init, hi, hg => by
    rw [List.foldrM_cons]
    exact gd_bind (gd_foldrM g l init hi (fun b' hb => hg b' (List.mem_cons_of_mem _ hb)))
      (fun a => hg b List.mem_cons_self a)

/-! ### Lists of nodes -/

theorem allC_nil : AllC comps rc opt tmpl T [] := by
  intro _ _ _ h; cases h with
  | mem h => cases h
  | sub h _ _ => cases h

theorem allC_append {a b : List RNode} (ha : AllC comps rc opt tmpl T a)
    (hb : AllC comps rc opt tmpl T b) : AllC comps rc opt tmpl T (a ++ b) :=
  fun n p s h => (nodeIn_append h).elim (ha n p s) (hb n p s)

/-- A node that is not a component node and whose lists below satisfy `AllC`. -/
theorem allC_node {r : RNode} (hr : ∀ n p s, r ≠ .comp n p s)
    (hc : ∀ c, RChild r c → AllC comps rc opt tmpl T c) : AllC comps rc opt tmpl T [r] := by
  intro n p s h
  cases h with
  | mem h => simp only [List.mem_singleton] at h; exact (hr n p s h.symm).elim
  | sub h hch hin =>
    simp only [List.mem_singleton] at h; subst h
    exact hc _ hch n p s hin

theorem allC_cons {r : RNode} {l : List RNode} (h1 : AllC comps rc opt tmpl T [r])
    (h2 : AllC comps rc opt tmpl T l) : AllC comps rc opt tmpl T (r :: l) :=
  allC_append (a := [r]) h1 h2

theorem allC_leaf {r : RNode} (hr : ∀ n p s, r ≠ .comp n p s) (hc : ∀ c, ¬ RChild r c) :
    AllC comps rc opt tmpl T [r] := allC_node hr (fun c h => (hc c h).elim)

theorem inT_mem {f : FCtx} {nodes : List Node} (h : InT opt tmpl f nodes) {m : Node}
    (hm : m ∈ nodes) : At opt tmpl f.preserve m := h _ _ (.mem hm)

theorem inT_child {f f' : FCtx} {m : Node} (h : At opt tmpl f.preserve m) {c : List Node}
    (hc : ChildFrag m c) (hp : f'.preserve = (f.preserve || isPre m)) : InT opt tmpl f' c :=
  fun _ _ hn => at_trans h hc (hp ▸ hn)

theorem inT_sub {f : FCtx} {l l' : List Node} (h : InT opt tmpl f l') (hs : ∀ x ∈ l, x ∈ l') :
    InT opt tmpl f l := fun _ _ hn => h _ _ (at_mono hs hn)

theorem runsT_clean {f : FCtx} {nodes : List Node} (h : InT opt tmpl f nodes)
    (c : BindEventsExt.Markup.WCtx) : RunsT opt tmpl f (cleanN c nodes) := by
  intro m hm
  rcases cleanN_from c nodes m hm with ⟨hmn, _⟩ | ⟨t, _, s, rfl, ht⟩
  · exact .inr (inT_mem h hmn)
  · exact .inl (by rw [isTextN_setText]; exact ht)

/-- The snippet blocks of the nodes have numbers that were allocated. -/
def Numbered (group : List (String × Nat)) (nodes : List Node) (s : LState) : Prop :=
  ∀ b ∈ blocksOf nodes, (group.lookup b.name.name).getD 0 < s.next

theorem DeclExt.fresh {group : List (String × Nat)} {nodes : List Node} {s s' : LState}
    (h : DeclExt group nodes s s') (hf : Fresh s) (hg : Numbered group nodes s) : Fresh s' := by
  obtain ⟨n, l, e, r⟩ := h
  intro p hp
  rw [e] at hp
  rcases List.mem_append.mp hp with hp | hp
  · have := hf p hp; omega
  · rcases r p hp with h | ⟨b, hb, h⟩
    · exact h.2
    · have := hg b hb; omega

theorem numbered_ok (nodes : List Node) (s : LState) :
    Numbered (numbered s.next (snippetNames nodes)) nodes
      { s with next := s.next + (blocksOf nodes).length } := by
  intro b hb
  obtain ⟨i, h1, _, h3, _⟩ := numbered_lookup (k := s.next) (ns := snippetNames nodes)
    (n := b.name.name) (List.mem_map_of_mem hb)
  rw [h1]
  simpa [snippetNames] using h3

theorem blocks_cons {nd : Node} {rest : List Node} {b : SnippetBlock} (h : b ∈ blocksOf rest) :
    b ∈ blocksOf (nd :: rest) := by
  unfold blocksOf at h ⊢
  rw [List.filterMap_cons]
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-! ## The induction over the lowering -/

variable (comps rc opt tmpl T) in
/-- The statement for the five functions of the lowering at one bound. -/
structure AllG (n : Nat) : Prop where
  frag : ∀ (H : Prop) f p nodes, (H → InT opt tmpl f nodes) →
    Gd comps rc opt tmpl T H (lowerFragU comps rc n f p nodes) (AllC comps rc opt tmpl T)
  spec : ∀ (H : Prop) f nodes, (H → InT opt tmpl f nodes) →
    Gd comps rc opt tmpl T H (lowerSpecialsU comps rc n f nodes) (AllC comps rc opt tmpl T)
  decls : ∀ f group nodes, InT opt tmpl f nodes → ∀ s a s',
    lowerDeclsU comps rc n f group nodes s = .ok (a, s') → Fresh s → Numbered group nodes s →
    s'.snippets <+: T →
    (∀ p ∈ s'.snippets, p ∈ s.snippets ∨ AllC comps rc opt tmpl T p.2.body) ∧
      AllC comps rc opt tmpl T a
  runs : ∀ (H : Prop) f fns nodes, (H → RunsT opt tmpl f nodes) →
    Gd comps rc opt tmpl T H (lowerRunsU comps rc n f fns nodes) (AllC comps rc opt tmpl T)
  node : ∀ (H : Prop) f fns nd, (H → At opt tmpl f.preserve nd) →
    Gd comps rc opt tmpl T H (lowerNodeU comps rc n f fns nd) (AllC comps rc opt tmpl T)

/-- The start of a fragment and of a boundary: number the snippet blocks, then lower them. -/
theorem gd_group {H : Prop} {n : Nat} (h : AllG comps rc opt tmpl T n) (f : FCtx)
    (nodes : List Node) (hin : H → InT opt tmpl f nodes)
    {k : List (String × Nat) → List RNode → LM β} {G : β → Prop}
    (hk : ∀ g d, Gd comps rc opt tmpl T (H ∧ AllC comps rc opt tmpl T d) (k g d) G) :
    Gd comps rc opt tmpl T H (do
      let g ← (forIn (blocksOf nodes) [] (fun b g => do
        let sid ← alloc
        pure (ForInStep.yield (g ++ [(b.name.name, sid)]))) : LM (List (String × Nat)))
      let d ← lowerDeclsU comps rc n f g nodes
      k g d) G := by
  refine ⟨keeps_group (keep_all n) f nodes (fun g d => (hk g d).1),
    fun hH s b s' hr hf hT => ?_⟩
  obtain ⟨g, s1, h1, hr1⟩ := bind_ok.mp hr
  obtain ⟨d, s2, h2, hr2⟩ := bind_ok.mp hr1
  rw [group_ok] at h1
  simp only [List.nil_append, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have x2 := (hk _ d).1 _ _ _ hr2
  have x1 := group_decls (s := s) rfl ((keep_all n).decls _ _ _ _ _ _ h2)
  have hf1 : Fresh { s with next := s.next + (blocksOf nodes).length } := fun p hp => by
    have := hf p hp; simp only; omega
  obtain ⟨r1, fd⟩ := h.decls _ _ _ (hin hH) _ _ _ h2 hf1 (numbered_ok nodes s)
    (x2.prefix.trans hT)
  obtain ⟨r2, gb⟩ := (hk _ d).2 ⟨hH, fd⟩ _ _ _ hr2 (x1.fresh hf) hT
  exact ⟨fun p hp => (r2 p hp).elim (r1 p) .inr, gb⟩

theorem g_frag {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx) (p : PKind)
    (nodes : List Node) (hin : H → InT opt tmpl f nodes) :
    Gd comps rc opt tmpl T H (lowerFragU comps rc (n + 1) f p nodes)
      (AllC comps rc opt tmpl T) := by
  simp only [lowerFragU]
  refine gd_group h (f.resetC _) nodes hin fun g d => ?_
  refine gd_bind (h.spec _ _ _ (fun hH => hin hH.1)) fun sp => ?_
  refine gd_bind (h.runs _ _ _ _ (fun hH => runsT_clean (hin hH.1.1) _)) fun body => ?_
  exact gd_pure fun hH => allC_append (allC_append hH.1.1.2 hH.1.2) hH.2

/-- The context of the content of `svelte:head`, as `lowerSpecialsU` creates it. -/
def headCtx (f : FCtx) : FCtx :=
  { cls := { seCls := clsOfNs f.optNs }, optNs := f.optNs, seNs := f.optNs, preserve := f.preserve }

theorem allC_element {ns : Ns} {tag : String} {as : List RAttr} {kids : List RNode}
    (h : AllC comps rc opt tmpl T kids) : AllC comps rc opt tmpl T [.element ns tag as kids] :=
  allC_node (fun _ _ _ e => by cases e) (fun c hc => by cases hc; exact h)

theorem g_spec {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx)
    (nodes : List Node) (hin : H → InT opt tmpl f nodes) :
    Gd comps rc opt tmpl T H (lowerSpecialsU comps rc (n + 1) f nodes)
      (AllC comps rc opt tmpl T) := by
  cases nodes with
  | nil => simp only [lowerSpecialsU]; exact gd_pure fun _ => allC_nil
  | cons nd rest =>
    simp only [lowerSpecialsU]
    refine gd_bind (h.spec _ _ _
      (fun hH => inT_sub (hin hH) (fun x hx => List.mem_cons_of_mem _ hx))) fun tail => ?_
    split
    · rename_i e
      split
      · exact gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ =>
          gd_pure fun hH => allC_cons (allC_element allC_nil) hH.1.2
      · exact gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ =>
          gd_pure fun hH => allC_cons (allC_element allC_nil) hH.1.2
      · exact gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ =>
          gd_pure fun hH => allC_cons (allC_element allC_nil) hH.1.2
      · rename_i hform
        have hp : (f.preserve || isPre (.element e)) = f.preserve := by simp [isPre, hform]
        have hc : H → InT opt tmpl (headCtx f) e.children := fun hH =>
          inT_child (f := f) (inT_mem (hin hH) List.mem_cons_self) (.element e) hp.symm
        refine gd_bind (h.frag _ (headCtx f) _ _
          (fun hH => inT_sub (hc hH.1) (fun x hx => (List.mem_filter.mp hx).1))) fun kids => ?_
        refine gd_bind (h.runs _ (headCtx f) _ _ (fun hH m hm =>
          .inr (inT_mem (hc hH.1.1) (List.mem_filter.mp hm).1))) fun titles => ?_
        exact gd_pure fun hH =>
          allC_cons (allC_element (allC_append hH.1.2 hH.2)) hH.1.1.2
      · exact gd_pure fun hH => hH.2
    · exact gd_pure fun hH => hH.2

theorem g_runs {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx) (fns : Ns)
    (nodes : List Node) (hin : H → RunsT opt tmpl f nodes) :
    Gd comps rc opt tmpl T H (lowerRunsU comps rc (n + 1) f fns nodes)
      (AllC comps rc opt tmpl T) := by
  have hd : ∀ k, H → RunsT opt tmpl f (nodes.drop k) := fun k hH m hm =>
    hin hH m (List.mem_of_mem_drop hm)
  have htext : ∀ ps, AllC comps rc opt tmpl T [.text ps] := fun ps =>
    allC_leaf (fun _ _ _ e => by cases e) (fun c hc => by cases hc)
  cases nodes with
  | nil => simp only [lowerRunsU]; exact gd_pure fun _ => allC_nil
  | cons nd rest =>
    simp only [lowerRunsU]
    split
    · exact gd_bind (h.runs _ _ _ _ (hd _)) fun _ => gd_pure fun hH => allC_cons (htext _) hH.2
    · exact gd_bind (h.runs _ _ _ _ (hd _)) fun _ => gd_pure fun hH => allC_cons (htext _) hH.2
    · rename_i hnt _
      refine gd_bind (h.node _ _ _ _ (fun hH => ?_)) fun r => ?_
      · rcases hin hH nd List.mem_cons_self with ht | hd
        · cases nd <;> first | exact (hnt _ rfl rfl HEq.rfl).elim | cases ht
        · exact hd
      · exact gd_bind (h.runs _ _ _ _ (fun hH m hm => hin hH.1 m (List.mem_cons_of_mem _ hm)))
          fun _ => gd_pure fun hH => allC_append hH.1.2 hH.2

theorem g_decls {n : Nat} (h : AllG comps rc opt tmpl T n) (f : FCtx)
    (group : List (String × Nat)) (nodes : List Node) (hin : InT opt tmpl f nodes) (s : LState)
    (a : List RNode) (s' : LState)
    (hr : lowerDeclsU comps rc (n + 1) f group nodes s = .ok (a, s')) (hf : Fresh s)
    (hg : Numbered group nodes s)
    (hT : s'.snippets <+: T) :
    (∀ p ∈ s'.snippets, p ∈ s.snippets ∨ AllC comps rc opt tmpl T p.2.body) ∧
      AllC comps rc opt tmpl T a := by
  cases nodes with
  | nil =>
    simp only [lowerDeclsU] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr
    exact ⟨fun p hp => .inl hp, allC_nil⟩
  | cons nd rest =>
    simp only [lowerDeclsU] at hr
    obtain ⟨tail, s1, h1, hr1⟩ := bind_ok.mp hr
    clear hr
    have hrest : InT opt tmpl f rest := inT_sub hin (fun x hx => List.mem_cons_of_mem _ hx)
    have hgr : Numbered group rest s := fun b hb => hg b (blocks_cons hb)
    have ih := h.decls f group rest hrest s tail s1 h1 hf hgr
    split at hr1
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp hr1
      obtain ⟨r1, ht⟩ := ih hT
      exact ⟨r1, allC_cons (allC_leaf (fun _ _ _ e => by cases e) (fun c hc => by cases hc)) ht⟩
    · rename_i b
      obtain ⟨body, s2, h2, hr2⟩ := bind_ok.mp hr1
      obtain ⟨_, s3, h3, hr3⟩ := bind_ok.mp hr2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp hr3
      obtain rfl := register_ok.mp h3
      have x2 := (keep_all n).frag _ _ _ _ _ _ h2
      have hT2 : s2.snippets <+: T := List.IsPrefix.trans ⟨_, rfl⟩ hT
      obtain ⟨r1, ht⟩ := ih (x2.prefix.trans hT2)
      have hf1 := ((keep_all n).decls _ _ _ _ _ _ h1).fresh hf hgr
      obtain ⟨r2, hb⟩ := (h.frag True f .rootLike b.body (fun _ => inT_child (f := f)
        (inT_mem hin List.mem_cons_self) (.snippetBody b) (by simp [isPre]))).2 trivial
        _ _ _ h2 hf1 hT2
      refine ⟨fun p hp => ?_, allC_cons (allC_leaf (fun _ _ _ e => by cases e)
        (fun c hc => by cases hc)) ht⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact (r2 p hp).elim (r1 p) .inr
      · simp only [List.mem_singleton] at hp; subst hp; exact .inr hb
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp hr1
      exact ih hT

/-- **One component element** (component.props.snippets, component.props.children): the node that
    the lowering creates for it has the props that `CompProps` describes. -/
theorem component_node {n : Nat} {f : FCtx} {fns : Ns} {e : Element}
    (hform : e.form = .component) {s s' : LState} {out : List RNode}
    (hr : lowerNodeU comps rc (n + 1) f fns (.element e) s = .ok (out, s')) (hf : Fresh s)
    (hT : s'.snippets <+: T) :
    ∃ group props snips, out = [.comp e.name props snips] ∧
      CompProps comps rc T e (f.resetC fns) group props snips := by
  simp only [lowerNodeU, hform] at hr
  obtain ⟨_, _, h1, hr1⟩ := bind_ok.mp hr
  obtain ⟨_, rfl⟩ := lift_ok.mp h1
  obtain ⟨props, _, h2, hr2⟩ := bind_ok.mp hr1
  obtain ⟨hprops, rfl⟩ := lift_ok.mp h2
  obtain ⟨g, s1, h3, hr3⟩ := bind_ok.mp hr2
  replace h3 := (group_ok (blocksOf e.children) [] s).symm.trans h3
  simp only [List.nil_append, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨d, s2, h4, hr4⟩ := bind_ok.mp hr3
  clear hr hr1 hr2 hr3 h1 h2
  have hfn : ∀ q ∈ s.snippets, q.1 < s.next := hf
  have hdecls := decls_lookup (f := f.resetC fns)
    (fun _ _ _ h1 h2 => numbered_inj h1 h2) e.children n _ d s2 h4
    (fun p hp => by have := hf p hp; simp only; omega)
  have hf2 : Fresh s2 := ((keep_all n).decls _ _ _ _ _ _ h4).fresh
    (fun p hp => by have := hf p hp; simp only; omega) (numbered_ok e.children s)
  have hbl : ∀ (hT2 : s2.snippets <+: T), (snippetNames e.children).Nodup →
      ∀ b ∈ blocksOf e.children, ∃ i d,
      (numbered s.next (snippetNames e.children)).lookup b.name.name = some i ∧
        T.lookup i = some d ∧ Entry comps rc (f.resetC fns) (paramsOf b.parameters)
          (numbered s.next (snippetNames e.children)) b.body d := by
    intro hT2 hnd b hb
    obtain ⟨i, d, _, h6, h7, h8⟩ := hdecls hnd
      (fun m hm => by
        obtain ⟨i, h1, _, _, h2⟩ := numbered_lookup (k := s.next) hm
        exact ⟨i, h1, h2⟩)
      (fun p hp => by
        have := numbered_range hp
        simp only [List.length_map] at this ⊢
        exact ⟨this.2, fun q hq => by have := hfn q hq; omega⟩) b hb
    exact ⟨i, d, h6, lookup_prefix hT2 h7, h8⟩
  split at hr4
  · rename_i hpc
    obtain ⟨sid, s3, h5, hr5⟩ := bind_ok.mp hr4
    obtain ⟨rfl, rfl⟩ := alloc_ok.mp h5
    obtain ⟨body, s4, h6, hr6⟩ := bind_ok.mp hr5
    obtain ⟨_, s5, h7, hr7⟩ := bind_ok.mp hr6
    obtain rfl := register_ok.mp h7
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr7
    have x4 := (keep_all n).frag _ _ _ _ _ _ h6
    refine ⟨_, _, _, rfl, hprops, numbered_names _ _,
      hbl (x4.prefix.trans (List.IsPrefix.trans ⟨_, rfl⟩ hT)), fun _ => ?_, fun h => ?_⟩
    · refine ⟨s2.next, { params := none, body := body, group := numbered s.next (snippetNames e.children) },
        rfl, lookup_prefix hT ?_, ⟨rfl, rfl, n, _, s4, h6⟩⟩
      have hn : ∀ q ∈ s4.snippets, q.1 ≠ s2.next := by
        intro q hq
        obtain ⟨_, l, el, rl⟩ := x4
        rw [el] at hq
        rcases List.mem_append.mp hq with hq | hq
        · have := hf2 q hq; omega
        · have := rl q hq; simp only at this; omega
      simp only [List.lookup_append, lookup_none_of hn, Option.none_or]
      simp [snippetNames]
    · have h' : passesContent f.preserve e.attributes e.children = false := h
      rw [h'] at hpc; cases hpc
  · rename_i hpc
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hr4
    exact ⟨_, _, _, rfl, hprops, numbered_names _ _, hbl hT, fun h => absurd h hpc, fun _ => rfl⟩

/-- Allocate a number, lower the content, and register it. -/
theorem gd_reg {H : Prop} {m : LM (List RNode)} {k : List RNode → SnipDef}
    (hk : ∀ b, (k b).body = b) {r : Nat → β}
    (h : Gd comps rc opt tmpl T H m (AllC comps rc opt tmpl T)) :
    Gd comps rc opt tmpl T H
      (do let sid ← alloc; let body ← m; register sid (k body); pure (r sid)) (fun _ => True) := by
  refine ⟨keeps_reg (k := fun _ => k) h.1 (fun _ _ => keeps_pure _), fun hH s b s' hr hf hT => ?_⟩
  obtain ⟨sid, s1, h1, hr1⟩ := bind_ok.mp hr
  obtain ⟨body, s2, h2, hr2⟩ := bind_ok.mp hr1
  obtain ⟨_, s3, h3, hr3⟩ := bind_ok.mp hr2
  obtain ⟨rfl, rfl⟩ := pure_ok.mp hr3
  obtain ⟨rfl, rfl⟩ := alloc_ok.mp h1
  obtain rfl := register_ok.mp h3
  obtain ⟨r2, hb⟩ := h.2 hH _ _ _ h2 (fun p hp => by have := hf p hp; simp only; omega)
    (List.IsPrefix.trans ⟨_, rfl⟩ hT)
  refine ⟨fun p hp => ?_, trivial⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact r2 p hp
  · simp only [List.mem_singleton] at hp; subst hp; exact .inr (by rw [hk]; exact hb)

theorem g_component {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx) (fns : Ns)
    (e : Element) (hform : e.form = .component)
    (hd : H → At opt tmpl f.preserve (.element e)) :
    Gd comps rc opt tmpl T H (lowerNodeU comps rc (n + 1) f fns (.element e))
      (AllC comps rc opt tmpl T) := by
  have hp : (f.resetC fns).preserve = (f.preserve || isPre (.element e)) := by
    simp [isPre, hform, FCtx.resetC, FCtx.below]
  have hch : H → InT opt tmpl (f.resetC fns) e.children := fun hH =>
    inT_child (hd hH) (.element e) hp
  have h0 : Gd comps rc opt tmpl T H (lowerNodeU comps rc (n + 1) f fns (.element e))
      (fun _ => True) := by
    simp only [lowerNodeU, hform]
    refine gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ => ?_
    refine gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ => ?_
    refine gd_group h _ e.children (fun hH => hch hH.1.1) fun g d => ?_
    split
    · exact gd_reg (k := fun b => { params := none, body := b, group := g }) (fun _ => rfl)
        (h.frag _ _ _ _ fun hH => inT_sub (hch hH.1.1.1) (fun x hx => (List.mem_filter.mp hx).1))
    · exact gd_pure fun _ => trivial
  refine ⟨h0.1, fun hH s out s' hr hf hT => ⟨(h0.2 hH s out s' hr hf hT).1, ?_⟩⟩
  obtain ⟨group, props, snips, rfl, hc⟩ := component_node hform hr hf hT
  intro name ps sn hin
  cases hin with
  | mem hm =>
    simp only [List.mem_singleton, RNode.comp.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨e, _, f.resetC fns, group, hd hH, hform, rfl, rfl, hc⟩
  | sub hm hch _ =>
    simp only [List.mem_singleton] at hm; subst hm; cases hch

theorem allC_renders {test : Js} {args : List Js} {o : Bool} {a b : Option String}
    {out : List RNode} (h : condNodes test a b args o = .ok out) :
    AllC comps rc opt tmpl T out := by
  have hl : ∀ {f : String}, AllC comps rc opt tmpl T [.render f args o] := fun {f} =>
    allC_leaf (fun _ _ _ e => by cases e) (fun c hc => by cases hc)
  have hi : ∀ {x y : List RNode}, AllC comps rc opt tmpl T x → AllC comps rc opt tmpl T y →
      AllC comps rc opt tmpl T [.ifb test x y] := fun hx hy =>
    allC_node (fun _ _ _ e => by cases e) (fun c hc => by
      cases hc
      · exact hx
      · exact hy)
  unfold condNodes at h
  cases a <;> cases b <;> cases o <;> simp only at h <;> (try split at h) <;> cases h <;>
    first
    | exact allC_nil
    | exact hl
    | exact hi allC_nil allC_nil
    | exact hi hl allC_nil
    | exact hi allC_nil hl
    | exact hi hl hl

theorem g_await {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx) (fns : Ns)
    (b : AwaitBlock) (hd : H → At opt tmpl f.preserve (.awaitBlock b)) :
    Gd comps rc opt tmpl T H (lowerNodeU comps rc (n + 1) f fns (.awaitBlock b))
      (AllC comps rc opt tmpl T) := by
  have hch : ∀ c, ChildFrag (.awaitBlock b) c → isPre (.awaitBlock b) = false → H →
      InT opt tmpl f c := fun c hc hp hH => inT_child (hd hH) hc (by simp [hp])
  simp only [lowerNodeU]
  have h3 : ∀ (H' : Prop) (pend tb : List RNode) (tp : Option Js),
      (H' → AllC comps rc opt tmpl T pend ∧ AllC comps rc opt tmpl T tb) → ∀ (y : Option Js × List RNode × Bool),
      Gd comps rc opt tmpl T (H' ∧ AllC comps rc opt tmpl T y.2.1)
        (pure [RNode.await b.expression pend tp tb y.1 y.2.1 y.2.2])
        (AllC comps rc opt tmpl T) := by
    intro H' pend tb tp hpt y
    refine gd_pure fun hH => allC_node (fun _ _ _ e => by cases e) (fun c hc => ?_)
    have := hpt hH.1
    cases hc
    · exact this.1
    · exact this.2
    · exact hH.2
  have h2 : ∀ (pend : List RNode) (x : Option Js × List RNode),
      Gd comps rc opt tmpl T ((H ∧ AllC comps rc opt tmpl T pend) ∧ AllC comps rc opt tmpl T x.2)
        (match b.catchClause with
          | some c => do
            let r ← lowerFragU comps rc n f .block c.body
            let y ← (pure (c.pattern, r, true) : LM (Option Js × List RNode × Bool))
            pure [RNode.await b.expression pend x.1 x.2 y.1 y.2.1 y.2.2]
          | none => do
            let y ← (pure (none, [], false) : LM (Option Js × List RNode × Bool))
            pure [RNode.await b.expression pend x.1 x.2 y.1 y.2.1 y.2.2])
        (AllC comps rc opt tmpl T) := by
    intro pend x
    split
    · rename_i c hc
      refine gd_bind (h.frag _ _ _ _ (fun hH => hch _ (.catchBody b c hc) rfl hH.1.1)) fun r => ?_
      refine gd_bind (F := fun y : Option Js × List RNode × Bool => AllC comps rc opt tmpl T y.2.1)
        (gd_pure fun hH => hH.2) (h3 _ _ _ _ fun hH => ⟨hH.1.1.2, hH.1.2⟩)
    · exact gd_bind (F := fun y : Option Js × List RNode × Bool => AllC comps rc opt tmpl T y.2.1)
        (gd_pure fun _ => allC_nil) (h3 _ _ _ _ fun hH => ⟨hH.1.2, hH.2⟩)
  have h1 : ∀ (pend : List RNode), Gd comps rc opt tmpl T (H ∧ AllC comps rc opt tmpl T pend)
      (match b.thenClause with
        | some c => do
          let r ← lowerFragU comps rc n f .block c.body
          let x ← (pure (c.pattern, r) : LM (Option Js × List RNode))
          match b.catchClause with
            | some c => do
              let r ← lowerFragU comps rc n f .block c.body
              let y ← (pure (c.pattern, r, true) : LM (Option Js × List RNode × Bool))
              pure [RNode.await b.expression pend x.1 x.2 y.1 y.2.1 y.2.2]
            | none => do
              let y ← (pure (none, [], false) : LM (Option Js × List RNode × Bool))
              pure [RNode.await b.expression pend x.1 x.2 y.1 y.2.1 y.2.2]
        | none => do
          let x ← (pure (none, []) : LM (Option Js × List RNode))
          match b.catchClause with
            | some c => do
              let r ← lowerFragU comps rc n f .block c.body
              let y ← (pure (c.pattern, r, true) : LM (Option Js × List RNode × Bool))
              pure [RNode.await b.expression pend x.1 x.2 y.1 y.2.1 y.2.2]
            | none => do
              let y ← (pure (none, [], false) : LM (Option Js × List RNode × Bool))
              pure [RNode.await b.expression pend x.1 x.2 y.1 y.2.1 y.2.2])
      (AllC comps rc opt tmpl T) := by
    intro pend
    split
    · rename_i c hc
      refine gd_bind (h.frag _ _ _ _ (fun hH => hch _ (.thenBody b c hc) rfl hH.1)) fun r => ?_
      exact gd_bind (F := fun x : Option Js × List RNode => AllC comps rc opt tmpl T x.2)
        (gd_pure fun hH => hH.2) fun x => gd_weaken (fun hH => ⟨hH.1.1, hH.2⟩) (h2 pend x)
    · exact gd_bind (F := fun x : Option Js × List RNode => AllC comps rc opt tmpl T x.2)
        (gd_pure fun _ => allC_nil) (h2 pend)
  split
  · rename_i p hp
    exact gd_bind (h.frag _ _ _ _ (hch _ (.pending b p hp) rfl)) h1
  · exact gd_bind (gd_pure fun _ => allC_nil) h1

theorem g_dynamic {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx) (fns : Ns)
    (e : Element) (hs : e.form = .special .element)
    (hd : H → At opt tmpl f.preserve (.element e)) :
    Gd comps rc opt tmpl T H (lowerNodeU comps rc (n + 1) f fns (.element e))
      (AllC comps rc opt tmpl T) := by
  have hdyn : ∀ {ns : Ns} {t : Js} {as : List RAttr} {kids : List RNode},
      AllC comps rc opt tmpl T kids → AllC comps rc opt tmpl T [.dynamic ns t as kids] :=
    fun hk => allC_node (fun _ _ _ e => by cases e) (fun c hc => by cases hc; exact hk)
  have hpre : isPre (.element e) = false := by simp [isPre, hs]
  have hk : ∀ f' : FCtx, f'.preserve = f.preserve → H → InT opt tmpl f' e.children :=
    fun f' hp hH => inT_child (hd hH) (.element e) (by simp [hpre, hp])
  simp only [lowerNodeU, hs]
  have hend : ∀ (H' : Prop) (t : Js) (sns : Ns) (as : List AttrItem), (H' → H) →
      Gd comps rc opt tmpl T H' (do
        liftM (checkBindings "svelte:element" e.attributes)
        let attrs ← liftM (lowerAttrs as)
        let kids ← lowerFragU comps rc n { f.resetC sns with seNs := sns } (.fixed sns) e.children
        pure [RNode.dynamic sns t attrs kids]) (AllC comps rc opt tmpl T) := by
    intro H' t sns as hH'
    refine gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ => ?_
    refine gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ => ?_
    exact gd_bind (h.frag _ _ _ _ (fun hH => hk _ rfl (hH' hH.1.1))) fun _ =>
      gd_pure fun hH => hdyn hH.2
  have hns : ∀ (H' : Prop) (t : Js) (x : Option AttrValue) (as : List AttrItem), (H' → H) →
      Gd comps rc opt tmpl T H' (match x with
        | none => do
          let sns ← pure f.seNs
          liftM (checkBindings "svelte:element" e.attributes)
          let attrs ← liftM (lowerAttrs as)
          let kids ← lowerFragU comps rc n { f.resetC sns with seNs := sns } (.fixed sns) e.children
          pure [RNode.dynamic sns t attrs kids]
        | some v => match avalOf v with
          | .text u => do
            let sns ← pure (if u == "http://www.w3.org/2000/svg" then Ns.svg
              else if u == "http://www.w3.org/1998/Math/MathML" then Ns.mathml else Ns.html)
            liftM (checkBindings "svelte:element" e.attributes)
            let attrs ← liftM (lowerAttrs as)
            let kids ← lowerFragU comps rc n { f.resetC sns with seNs := sns } (.fixed sns) e.children
            pure [RNode.dynamic sns t attrs kids]
          | _ => do
            let sns ← throw "unsupported: an xmlns expression on svelte:element"
            liftM (checkBindings "svelte:element" e.attributes)
            let attrs ← liftM (lowerAttrs as)
            let kids ← lowerFragU comps rc n { f.resetC sns with seNs := sns } (.fixed sns) e.children
            pure [RNode.dynamic sns t attrs kids]) (AllC comps rc opt tmpl T) := by
    intro H' t x as hH'
    split
    · exact gd_bind (gd_pure (F := fun _ => True) fun _ => trivial)
        fun _ => hend _ _ _ _ fun hH => hH' hH.1
    · split
      · exact gd_bind (gd_pure (F := fun _ => True) fun _ => trivial)
          fun _ => hend _ _ _ _ fun hH => hH' hH.1
      · exact gd_bind (gd_throw (F := fun _ => True)) fun _ => hend _ _ _ _ fun hH => hH' hH.1
  split
  · exact gd_bind (gd_pure (F := fun _ => True) fun _ => trivial)
      fun _ => hns _ _ _ _ fun hH => hH.1
  · exact gd_bind (gd_throw (F := fun _ => True)) fun _ => hns _ _ _ _ fun hH => hH.1

theorem g_node {n : Nat} (h : AllG comps rc opt tmpl T n) (H : Prop) (f : FCtx) (fns : Ns)
    (nd : Node) (hd : H → At opt tmpl f.preserve nd) :
    Gd comps rc opt tmpl T H (lowerNodeU comps rc (n + 1) f fns nd)
      (AllC comps rc opt tmpl T) := by
  have hch : ∀ c, ChildFrag nd c → isPre nd = false → H → InT opt tmpl f c :=
    fun c hc hp hH => inT_child (hd hH) hc (by simp [hp])
  cases nd with
  | htmlTag t =>
    simp only [lowerNodeU]
    exact gd_pure fun _ => allC_leaf (fun _ _ _ e => by cases e) (fun c hc => by cases hc)
  | renderTag t =>
    simp only [lowerNodeU]
    split
    · exact gd_pure fun _ => allC_leaf (fun _ _ _ e => by cases e) (fun c hc => by cases hc)
    · split
      · rename_i hr
        exact gd_pure fun _ => allC_renders hr
      · exact gd_throw
    · exact gd_throw
  | ifBlock b =>
    simp only [lowerNodeU]
    have hf : ∀ alt, Gd comps rc opt tmpl T (H ∧ AllC comps rc opt tmpl T alt)
        (b.branches.foldrM (fun br acc => do
          let body ← lowerFragU comps rc n f .block br.body
          pure [RNode.ifb br.test body acc]) alt) (AllC comps rc opt tmpl T) := by
      intro alt
      refine gd_foldrM _ _ _ (fun hH => hH.2) fun br hbr acc => ?_
      refine gd_bind (h.frag _ _ _ _ (fun hH => hch _ (.ifBranch b br hbr) rfl hH.1.1)) fun _ => ?_
      exact gd_pure fun hH => allC_node (fun _ _ _ e => by cases e) (fun c hc => by
        cases hc
        · exact hH.2
        · exact hH.1.2)
    split
    · rename_i a ha
      exact gd_bind (h.frag _ _ _ _ (hch _ (.ifElse b a ha) rfl)) hf
    · exact gd_bind (gd_pure fun _ => allC_nil) hf
  | eachBlock b =>
    simp only [lowerNodeU]
    refine gd_bind (h.frag _ _ _ _ (hch _ (.eachBody b) rfl)) fun body => ?_
    split
    · rename_i x hx
      refine gd_bind (h.frag _ _ _ _ (fun hH => hch _ (.eachElse b x hx) rfl hH.1)) fun fb => ?_
      exact gd_pure fun hH => allC_node (fun _ _ _ e => by cases e) (fun c hc => by
        cases hc
        · exact hH.1.2
        · exact hH.2)
    · refine gd_bind (F := AllC comps rc opt tmpl T) (gd_pure fun _ => allC_nil) fun fb => ?_
      exact gd_pure fun hH => allC_node (fun _ _ _ e => by cases e) (fun c hc => by
        cases hc
        · exact hH.1.2
        · exact hH.2)
  | keyBlock b =>
    simp only [lowerNodeU]
    refine gd_bind (h.frag _ _ _ _ (hch _ (.keyBody b) rfl)) fun body => ?_
    exact gd_pure fun hH => allC_node (fun _ _ _ e => by cases e) (fun c hc => by
      cases hc; exact hH.2)
  | awaitBlock b => exact g_await h H f fns b hd
  | element e =>
    by_cases hform : e.form = .component
    · exact g_component h H f fns e hform hd
    by_cases hdy : e.form = .special .element
    · exact g_dynamic h H f fns e hdy hd
    simp only [lowerNodeU]
    split
    · rename_i hreg
      refine gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ => ?_
      refine gd_bind (gd_lift (F := fun _ => True) fun _ _ => trivial) fun _ => ?_
      refine gd_bind (h.frag _ _ _ _ (fun hH => inT_child (hd hH.1.1) (.element e) ?_)) fun _ => ?_
      · simp [FCtx.inside, isPre, hreg, Bool.or_assoc]
      · exact gd_pure fun hH => allC_element hH.2
    · rename_i hc; exact (hform hc).elim
    · rename_i hs; exact (hdy hs).elim
    · rename_i hs
      have hpre : isPre (.element e) = false := by simp [isPre, hs]
      split
      · exact gd_throw
      · refine gd_group h _ e.children
          (fun hH => inT_child (hd hH) (.element e) (by simp [hpre]; rfl)) fun g d => ?_
        refine gd_bind (h.frag _ _ _ _ (fun hH => inT_sub
          (inT_child (hd hH.1) (.element e) (by simp [hpre]))
          (fun x hx => (List.mem_filter.mp hx).1))) fun _ => ?_
        exact gd_pure fun hH => allC_node (fun _ _ _ e => by cases e) (fun c hc => by
          cases hc; exact hH.2)
    · exact gd_throw
  | _ => simp only [lowerNodeU]; exact gd_throw

theorem g_all : ∀ n, AllG comps rc opt tmpl T n
  | 0 =>
    ⟨fun _ _ _ _ _ => by simp only [lowerFragU]; exact gd_throw,
      fun _ _ _ _ => by simp only [lowerSpecialsU]; exact gd_throw,
      fun _ _ _ _ _ _ _ h => by simp only [lowerDeclsU] at h; exact (throw_ok h).elim,
      fun _ _ _ _ _ => by simp only [lowerRunsU]; exact gd_throw,
      fun _ _ _ _ _ => by simp only [lowerNodeU]; exact gd_throw⟩
  | n + 1 =>
    let h := g_all n
    ⟨g_frag h, g_spec h, g_decls h, g_runs h, g_node h⟩

end

end SvelteRender.Pkg15Components05
