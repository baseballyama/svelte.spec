/-
  Annex D.6 (SvelteRender), row 01 (sec-compile-options): the compile options `namespace` and
  `preserveWhitespace` proved on the output of the lowering that `render` uses (`lowerFragU` of
  `SvelteRender/UnifyLower.lean`), not on a relation written beside it.

  `SvelteRender/RowsOptions.lean` resolves the two options (ResolveComponentOptions step 2,
  `resolveRun`) and starts the lowering of `render` from the resolved root context
  (`lowerComponentCo`; `lowerComponentCo_default`: with no compile option it is `lowerComponent`,
  which `render` runs). This file proves, by induction on the bound of the lowering over its five
  mutually recursive functions, two properties of every DOM that the lowering produces from that
  root context, for the nodes it returns and for every snippet body it registers (the bodies of
  snippet blocks and the implicit `children` of components, sec-annex-d-render-core):

  * `lowerCo_preserve` (options.preserve-whitespace, markup.whitespace.preserve-option): when the
    resolved `preserveWhitespace` is true, every text of the created DOM is, as written, the data
    of a text node of the template, or that data without the leading line feed that step 7 of
    CleanFragmentNodes removes in `pre` (markup.whitespace.pre-newline). No white space is
    collapsed, trimmed or removed from inside a text node, at any depth.
  * `lowerCo_namespace` (options.namespace, ns.option, sec-svelteelementnamespace step 3): every
    `svelte:element` that the lowering creates outside the content of an element (in the root
    fragment, in blocks, in boundaries, in snippet bodies and component children, at any depth
    of blocks) is created in the resolved namespace, unless its tag expression is that of a
    `svelte:element` of the template with an `xmlns` attribute (step 1).

  The induction uses only the definitions of the lowering; the contexts of the nested fragments
  are those that `lowerFragU` computes (`FCtx.below`, `FCtx.resetC`, `FCtx.inside`, the context of
  `svelte:head` and the context of the content of `svelte:element`), so the relation `CtxStep` of
  RowsOptions.lean is not used.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-options).
-/
import SvelteRender.RowsOptions

namespace SvelteRender.Rows

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower

/-! ## Occurrences in the template -/

/-- The fragments directly below a node of the template (sec-fragments-syntax): the content of an
    element, the branches and the else fragment of an if block, the body and the else fragment
    of an each block, the body of a key block, the pending, then and catch fragments of an await
    block, and the body of a snippet block. -/
inductive ChildFrag : Node → List Node → Prop where
  | element (e : Element) : ChildFrag (.element e) e.children
  | ifBranch (b : IfBlock) (br : IfBranch) : br ∈ b.branches → ChildFrag (.ifBlock b) br.body
  | ifElse (b : IfBlock) (a : List Node) : b.alternate = some a → ChildFrag (.ifBlock b) a
  | eachBody (b : EachBlock) : ChildFrag (.eachBlock b) b.body
  | eachElse (b : EachBlock) (x : List Node) : b.fallback = some x → ChildFrag (.eachBlock b) x
  | keyBody (b : KeyBlock) : ChildFrag (.keyBlock b) b.body
  | pending (b : AwaitBlock) (p : List Node) : b.pending = some p → ChildFrag (.awaitBlock b) p
  | thenBody (b : AwaitBlock) (c : AwaitClause) : b.thenClause = some c →
      ChildFrag (.awaitBlock b) c.body
  | catchBody (b : AwaitBlock) (c : AwaitClause) : b.catchClause = some c →
      ChildFrag (.awaitBlock b) c.body
  | snippetBody (b : SnippetBlock) : ChildFrag (.snippetBlock b) b.body

/-- A node occurs in a fragment at any depth (sec-fragments-syntax). -/
inductive Deep : List Node → Node → Prop where
  | mem {l : List Node} {n : Node} : n ∈ l → Deep l n
  | sub {l : List Node} {m : Node} {c : List Node} {n : Node} :
      m ∈ l → ChildFrag m c → Deep c n → Deep l n

theorem deep_trans {l : List Node} {m : Node} (h : Deep l m) :
    ∀ {c : List Node}, ChildFrag m c → ∀ {n : Node}, Deep c n → Deep l n := by
  induction h with
  | mem hm => exact fun hc _ hn => .sub hm hc hn
  | sub hm hc' _ ih => exact fun hc _ hn => .sub hm hc' (ih hc hn)

theorem deep_mono {l l' : List Node} (hs : ∀ x ∈ l, x ∈ l') {n : Node} (h : Deep l n) :
    Deep l' n := by
  cases h with
  | mem hm => exact .mem (hs _ hm)
  | sub hm hc hd => exact .sub (hs _ hm) hc hd

/-! ## Texts and `svelte:element` nodes of the created DOM -/

/-- The node lists directly below a node of the lowering (sec-annex-d-render-core). -/
inductive RChild : RNode → List RNode → Prop where
  | element (ns : Ns) (tag : String) (attrs : List RAttr) (kids : List RNode) :
      RChild (.element ns tag attrs kids) kids
  | dynamic (ns : Ns) (tag : Js) (attrs : List RAttr) (kids : List RNode) :
      RChild (.dynamic ns tag attrs kids) kids
  | ifCons (test : Js) (c a : List RNode) : RChild (.ifb test c a) c
  | ifAlt (test : Js) (c a : List RNode) : RChild (.ifb test c a) a
  | eachBody (coll : Js) (ctx : Option Js) (idx : Option String) (key : Option Js)
      (body fb : List RNode) : RChild (.each coll ctx idx key body fb) body
  | eachElse (coll : Js) (ctx : Option Js) (idx : Option String) (key : Option Js)
      (body fb : List RNode) : RChild (.each coll ctx idx key body fb) fb
  | key (e : Js) (body : List RNode) : RChild (.key e body) body
  | pending (e : Js) (p : List RNode) (tp : Option Js) (tb : List RNode) (cp : Option Js)
      (cb : List RNode) (h : Bool) : RChild (.await e p tp tb cp cb h) p
  | thenBody (e : Js) (p : List RNode) (tp : Option Js) (tb : List RNode) (cp : Option Js)
      (cb : List RNode) (h : Bool) : RChild (.await e p tp tb cp cb h) tb
  | catchBody (e : Js) (p : List RNode) (tp : Option Js) (tb : List RNode) (cp : Option Js)
      (cb : List RNode) (h : Bool) : RChild (.await e p tp tb cp cb h) cb
  | boundary (fl : Option Nat) (kids : List RNode) : RChild (.boundary fl kids) kids

/-- A text of the created DOM at any depth (sec-expression-tag-runtime: the text parts of a text
    node). -/
inductive PartIn : List RNode → String → Prop where
  | here {out : List RNode} {ps : List TPart} {d : String} :
      RNode.text ps ∈ out → TPart.text d ∈ ps → PartIn out d
  | sub {out : List RNode} {r : RNode} {c : List RNode} {d : String} :
      r ∈ out → RChild r c → PartIn c d → PartIn out d

/-- Whether a node of the lowering creates an element (whose content is an element content,
    sec-svelteelementnamespace step 2). -/
def isMarkup : RNode → Bool
  | .element .. | .dynamic .. => true
  | _ => false

/-- A node of the created DOM outside the content of every element: in the list, or below blocks
    and boundaries only (sec-svelteelementnamespace step 2 finds no enclosing element). -/
inductive TopIn : List RNode → RNode → Prop where
  | here {out : List RNode} {r : RNode} : r ∈ out → TopIn out r
  | sub {out : List RNode} {r : RNode} {c : List RNode} {r' : RNode} :
      r ∈ out → RChild r c → isMarkup r = false → TopIn c r' → TopIn out r'

section
variable (tmpl : List Node)

/-- A text of the template as written: the data of a text node at any depth, or that data without
    its leading line feed (sec-cleanfragmentnodes step 7, markup.whitespace.pre-newline). -/
def SrcText (d : String) : Prop :=
  ∃ t, Deep tmpl (.text t) ∧ (d = t.data ∨ d = String.ofList (stripNl t.data.toList))

/-- The tag expression of a `svelte:element` of the template that has an `xmlns` attribute
    (sec-svelteelementnamespace step 1). -/
def XmlnsTag (tag : Js) : Prop :=
  ∃ e, Deep tmpl (.element e) ∧ e.form = .special .element ∧
    (∃ a, AttrItem.attribute a ∈ e.attributes ∧ a.name = "xmlns") ∧
    (∃ a, AttrItem.attribute a ∈ e.attributes ∧ a.name = "this" ∧
      a.value.singleExpression? = some tag)

/-- Every text of a created DOM is a text of the template as written
    (markup.whitespace.preserve-option). -/
def OutText (out : List RNode) : Prop := ∀ d, PartIn out d → SrcText tmpl d

/-- Every `svelte:element` created outside element content has the namespace `N`, unless its tag
    is that of a `svelte:element` with an `xmlns` attribute (sec-svelteelementnamespace steps 1
    and 3, ns.option). -/
def TopNs (N : Ns) (out : List RNode) : Prop :=
  ∀ sns tag attrs kids, TopIn out (.dynamic sns tag attrs kids) → sns = N ∨ XmlnsTag tmpl tag

end

/-! ## Composition -/

theorem partIn_append {a b : List RNode} {d : String} (h : PartIn (a ++ b) d) :
    PartIn a d ∨ PartIn b d := by
  cases h with
  | here hm hp =>
    rcases List.mem_append.mp hm with h | h
    · exact .inl (.here h hp)
    · exact .inr (.here h hp)
  | sub hm hc hd =>
    rcases List.mem_append.mp hm with h | h
    · exact .inl (.sub h hc hd)
    · exact .inr (.sub h hc hd)

theorem topIn_append {a b : List RNode} {r : RNode} (h : TopIn (a ++ b) r) :
    TopIn a r ∨ TopIn b r := by
  cases h with
  | here hm =>
    rcases List.mem_append.mp hm with h | h
    · exact .inl (.here h)
    · exact .inr (.here h)
  | sub hm hc hk hd =>
    rcases List.mem_append.mp hm with h | h
    · exact .inl (.sub h hc hk hd)
    · exact .inr (.sub h hc hk hd)

theorem outText_append {tmpl : List Node} {a b : List RNode} (ha : OutText tmpl a)
    (hb : OutText tmpl b) : OutText tmpl (a ++ b) := fun d h =>
  (partIn_append h).elim (ha d) (hb d)

theorem topNs_append {tmpl : List Node} {N : Ns} {a b : List RNode} (ha : TopNs tmpl N a)
    (hb : TopNs tmpl N b) : TopNs tmpl N (a ++ b) := fun sns tag attrs kids h =>
  (topIn_append h).elim (ha sns tag attrs kids) (hb sns tag attrs kids)

theorem outText_nil {tmpl : List Node} : OutText tmpl [] := fun _ h => by
  cases h with
  | here hm => cases hm
  | sub hm => cases hm

theorem topNs_nil {tmpl : List Node} {N : Ns} : TopNs tmpl N [] := fun _ _ _ _ h => by
  cases h with
  | here hm => cases hm
  | sub hm => cases hm

/-- A single node whose own texts are texts of the template and whose lists below are. -/
theorem outText_single {tmpl : List Node} {r : RNode}
    (ht : ∀ ps, r = .text ps → ∀ d, TPart.text d ∈ ps → SrcText tmpl d)
    (hc : ∀ c, RChild r c → OutText tmpl c) : OutText tmpl [r] := fun d h => by
  cases h with
  | here hm hp => exact ht _ (List.mem_singleton.mp hm).symm d hp
  | sub hm hr hd => obtain rfl := List.mem_singleton.mp hm; exact hc _ hr d hd

theorem topNs_single {tmpl : List Node} {N : Ns} {r : RNode}
    (hd : ∀ sns tag attrs kids, r = .dynamic sns tag attrs kids → sns = N ∨ XmlnsTag tmpl tag)
    (hc : ∀ c, RChild r c → isMarkup r = false → TopNs tmpl N c) : TopNs tmpl N [r] :=
  fun sns tag attrs kids h => by
  cases h with
  | here hm => exact hd _ _ _ _ (List.mem_singleton.mp hm).symm
  | sub hm hr hk hdp => obtain rfl := List.mem_singleton.mp hm; exact hc _ hr hk _ _ _ _ hdp

/-- A node without text and without lists below. -/
theorem outText_leaf {tmpl : List Node} {r : RNode} (ht : ∀ ps, r ≠ .text ps)
    (hc : ∀ c, ¬ RChild r c) : OutText tmpl [r] :=
  outText_single (fun ps h => absurd h (ht ps)) (fun c h => absurd h (hc c))

theorem topNs_leaf {tmpl : List Node} {N : Ns} {r : RNode} (hd : isMarkup r = true ∨ ∀ c, ¬ RChild r c)
    (hn : ∀ sns tag attrs kids, r ≠ .dynamic sns tag attrs kids) : TopNs tmpl N [r] :=
  topNs_single (fun _ _ _ _ h => absurd h (hn _ _ _ _)) (fun c h hk => by
    rcases hd with hd | hd
    · rw [hd] at hk; cases hk
    · exact absurd h (hd c))

/-- The nodes of an element are below an element: nothing is outside element content. -/
theorem topNs_markup {tmpl : List Node} {N : Ns} {r : RNode} (hm : isMarkup r = true)
    (hn : ∀ sns tag attrs kids, r ≠ .dynamic sns tag attrs kids) : TopNs tmpl N [r] :=
  topNs_leaf (.inl hm) hn

/-! ## Triples over the monad of the lowering -/

/-- A Hoare triple over the monad of the lowering (sec-annex-d-render-core): from a state that
    satisfies `P`, a successful run returns a value and a state that satisfy `Q`. -/
def Tri {α : Type} (P : LState → Prop) (m : LM α) (Q : α → LState → Prop) : Prop :=
  ∀ s, P s → ∀ a s', m s = .ok (a, s') → Q a s'

theorem tri_bind {α β : Type} {P : LState → Prop} {R : α → LState → Prop}
    {Q : β → LState → Prop} {m : LM α} {k : α → LM β} (h1 : Tri P m R)
    (h2 : ∀ a, Tri (R a) (k a) Q) : Tri P (m >>= k) Q := by
  intro s hs b s' h
  change (StateT.bind m k) s = _ at h
  simp only [StateT.bind] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; obtain ⟨a, s1⟩ := p; exact h2 a s1 (h1 s hs a s1 hm) b s' h

theorem tri_pure {α : Type} {P : LState → Prop} {Q : α → LState → Prop} {a : α}
    (h : ∀ s, P s → Q a s) : Tri P (pure a) Q := by
  intro s hs b s' hh
  cases hh
  exact h s hs

theorem tri_throw {α : Type} {P : LState → Prop} {Q : α → LState → Prop} {e : String} :
    Tri P (throw e : LM α) Q := by
  intro s _ b s' h
  cases h

theorem tri_lift {α : Type} {P : LState → Prop} {Q : α → LState → Prop} {x : Except String α}
    (h : ∀ a s, P s → Q a s) : Tri P (liftM x : LM α) Q := by
  intro s hs b s' hh
  cases hx : x with
  | error e => rw [hx] at hh; cases hh
  | ok a => rw [hx] at hh; cases hh; exact h _ _ hs

theorem tri_weaken {α : Type} {P : LState → Prop} {Q Q' : α → LState → Prop} {m : LM α}
    (h : Tri P m Q) (hq : ∀ a s, Q a s → Q' a s) : Tri P m Q' :=
  fun s hs a s' he => hq a s' (h s hs a s' he)

theorem tri_forIn {β γ : Type} {P : LState → Prop} (l : List β) (init : γ)
    (body : β → γ → LM (ForInStep γ)) (hb : ∀ b acc, Tri P (body b acc) (fun _ => P)) :
    Tri P (forIn l init body) (fun _ => P) := by
  induction l generalizing init with
  | nil => intro s hs a s' h; cases h; exact hs
  | cons x l ih =>
    intro s hs a s' h
    rw [List.forIn_cons] at h
    change (StateT.bind _ _) s = _ at h
    simp only [StateT.bind] at h
    cases hm : body x init s with
    | error e => rw [hm] at h; cases h
    | ok p =>
      rw [hm] at h; obtain ⟨st, s1⟩ := p
      have h1 := hb x init s hs st s1 hm
      cases st with
      | done c => cases h; exact h1
      | yield c => exact ih c s1 h1 a s' h

theorem tri_foldrM {β γ : Type} {P : LState → Prop} {I : γ → Prop} (g : β → γ → LM γ) :
    ∀ (l : List β) (init : γ), I init →
      (∀ b ∈ l, ∀ acc, I acc → Tri P (g b acc) (fun r s => I r ∧ P s)) →
      Tri P (l.foldrM g init) (fun r s => I r ∧ P s)
  | [], init, hi, _ => tri_pure (fun _ hs => ⟨hi, hs⟩)
  | x :: l, init, hi, hg => by
    rw [List.foldrM_cons]
    refine tri_bind (tri_foldrM g l init hi (fun b hb => hg b (List.mem_cons_of_mem _ hb)))
      (fun acc => ?_)
    intro s hs a s' h
    exact hg x (List.mem_cons_self) acc hs.1 s hs.2 a s' h

theorem tri_filterMapM_loop {β γ : Type} {P : LState → Prop} (g : β → LM (Option γ))
    (hg : ∀ b, Tri P (g b) (fun _ => P)) :
    ∀ (l : List β) (acc : List γ), Tri P (List.filterMapM.loop g l acc) (fun _ => P)
  | [], acc => by
    unfold List.filterMapM.loop
    exact tri_pure (fun _ hs => hs)
  | x :: l, acc => by
    unfold List.filterMapM.loop
    refine tri_bind (hg x) (fun o => ?_)
    cases o with
    | none => exact tri_filterMapM_loop g hg l acc
    | some b => exact tri_filterMapM_loop g hg l (b :: acc)

theorem tri_filterMapM {β γ : Type} {P : LState → Prop} (g : β → LM (Option γ))
    (hg : ∀ b, Tri P (g b) (fun _ => P)) (l : List β) :
    Tri P (List.filterMapM g l) (fun _ => P) :=
  tri_filterMapM_loop g hg l []

/-! ## The invariant of the lowering -/

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
  (tmpl : List Node) (N : Ns) (Pw : Prop) (base : List (Nat × SnipDef))

/-- A snippet body that satisfies both properties (sec-annex-d-render-core: the bodies of the
    snippet table): texts as written when `Pw` holds (markup.whitespace.preserve-option), and the
    namespace `N` for `svelte:element` outside element content (ns.option). -/
def BodyOK (out : List RNode) : Prop := (Pw → OutText tmpl out) ∧ TopNs tmpl N out

/-- The snippet table: every snippet registered after the table `base` has a body that satisfies
    `BodyOK` (sec-annex-d-render-core: `register`). -/
def SInv (s : LState) : Prop := ∀ p ∈ s.snippets, p ∈ base ∨ BodyOK tmpl N Pw p.2.body

/-- The contexts of the fragments: white space is preserved when `Pw` holds, and the namespace of
    the `namespace` option is `N` (sec-annex-d-render-unify). -/
def CtxOK (f : FCtx) : Prop := (Pw → f.preserve = true) ∧ f.optNs = N

/-- What a lowering of a fragment in context `f` returns (sec-instantiatefragment,
    sec-annex-d-render-unify): texts as written when `Pw` holds, the namespace `N` for
    `svelte:element` outside element content when the static namespace of `svelte:element` in
    `f` is `N` (sec-svelteelementnamespace step 2), and a snippet table that keeps `SInv`. -/
def Post (f : FCtx) (out : List RNode) (s : LState) : Prop :=
  (Pw → OutText tmpl out) ∧ (f.seNs = N → TopNs tmpl N out) ∧ SInv tmpl N Pw base s

/-- The nodes that `lowerRunsU` receives after CleanFragmentNodes (sec-cleanfragmentnodes): text
    nodes whose data is a text of the template as written when `Pw` holds, and nodes of the
    template. -/
def RunsHyp (nodes : List Node) : Prop :=
  ∀ m ∈ nodes, (∃ t, m = .text t ∧ (Pw → SrcText tmpl t.data)) ∨ Deep tmpl m

/-- Every node of a fragment, at any depth, is a node of the template (sec-fragments-syntax). -/
def InT (nodes : List Node) : Prop := ∀ n, Deep nodes n → Deep tmpl n

end

theorem inT_mem {tmpl nodes : List Node} (h : InT tmpl nodes) {m : Node} (hm : m ∈ nodes) :
    Deep tmpl m := h m (.mem hm)

theorem inT_child {tmpl : List Node} {m : Node} (h : Deep tmpl m) {c : List Node}
    (hc : ChildFrag m c) : InT tmpl c := fun _ hn => deep_trans h hc hn

theorem inT_sub {tmpl l l' : List Node} (h : InT tmpl l') (hs : ∀ x ∈ l, x ∈ l') : InT tmpl l :=
  fun _ hn => h _ (deep_mono hs hn)

theorem sInv_alloc {tmpl : List Node} {N : Ns} {Pw : Prop} {base : List (Nat × SnipDef)}
    (s : LState) (h : SInv tmpl N Pw base s) : SInv tmpl N Pw base { s with next := s.next + 1 } :=
  h

theorem tri_alloc {tmpl : List Node} {N : Ns} {Pw : Prop} {base : List (Nat × SnipDef)} :
    Tri (SInv tmpl N Pw base) alloc (fun _ => SInv tmpl N Pw base) := by
  intro s hs a s' h
  cases h
  exact hs

theorem tri_register {tmpl : List Node} {N : Ns} {Pw : Prop} {base : List (Nat × SnipDef)}
    {sid : Nat} {d : SnipDef} (hd : BodyOK tmpl N Pw d.body) :
    Tri (SInv tmpl N Pw base) (register sid d) (fun _ => SInv tmpl N Pw base) := by
  intro s hs a s' h
  cases h
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hs p hp
  · rw [List.mem_singleton.mp hp]; exact .inr hd

/-- The loop that allocates the ids of a group of snippets keeps the invariant. -/
theorem tri_group {tmpl : List Node} {N : Ns} {Pw : Prop} {base : List (Nat × SnipDef)}
    (l : List SnippetBlock) (init : List (String × Nat)) :
    Tri (SInv tmpl N Pw base)
      (forIn l init (fun b r => do
        let sid ← alloc
        pure (ForInStep.yield (r ++ [(b.name.name, sid)]))))
      (fun _ => SInv tmpl N Pw base) :=
  tri_forIn l init _ (fun _ _ => tri_bind tri_alloc (fun _ => tri_pure (fun _ hs => hs)))

/-- CleanFragmentNodes with white space preserved (sec-cleanfragmentnodes steps 1 and 7) keeps
    the nodes of the fragment, but for the leading line feed of a first text in `pre`. -/
theorem runsHyp_clean_pre {tmpl nodes : List Node} (h : InT tmpl nodes)
    (c : BindEventsExt.Markup.WCtx) (hp : c.preserved = true) :
    ∀ m ∈ cleanN c nodes, (∃ t, m = .text t ∧ SrcText tmpl t.data) ∨ Deep tmpl m := by
  have h1 : ∀ m ∈ step1N c nodes, Deep tmpl m := fun m hm =>
    inT_mem h (List.mem_filter.mp hm).1
  unfold cleanN
  simp only [hp, ↓reduceIte]
  unfold step7N
  split
  · rename_i n rest heq
    split
    · rename_i s hs
      split
      · split
        · intro m hm
          exact .inr (h1 m (by rw [heq]; exact List.mem_cons_of_mem _ hm))
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · obtain ⟨t, rfl, ht⟩ := proj_text n s hs
            have hd := h1 _ (by rw [heq]; exact List.mem_cons_self)
            refine .inl ⟨{ t with data := String.ofList (stripNl s) }, rfl, t, hd, .inr ?_⟩
            rw [ht]
          · exact .inr (h1 m (by rw [heq]; exact List.mem_cons_of_mem _ hm))
      · intro m hm; exact .inr (h1 m hm)
    · intro m hm; exact .inr (h1 m hm)
  · intro m hm; simp at hm

/-- CleanFragmentNodes keeps the other nodes and changes only texts (`cleanN_from`); with white
    space preserved, the texts are as written (`runsHyp_clean_pre`). -/
theorem runsHyp_clean {tmpl nodes : List Node} {Pw : Prop} (h : InT tmpl nodes)
    (c : BindEventsExt.Markup.WCtx) (hp : Pw → c.preserved = true) :
    RunsHyp tmpl Pw (cleanN c nodes) := by
  intro m hm
  rcases cleanN_from c nodes m hm with ⟨hmn, _⟩ | ⟨t, _, s, rfl, ht⟩
  · exact .inr (inT_mem h hmn)
  · cases t with
    | text tt =>
      refine .inl ⟨{ tt with data := String.ofList s }, rfl, fun hpw => ?_⟩
      rcases runsHyp_clean_pre h c (hp hpw) _ hm with ⟨t', he, hs⟩ | hd
      · cases he; exact hs
      · exact ⟨_, hd, .inl rfl⟩
    | _ => simp [isTextN] at ht

/-- Render tags and if blocks of render tags have no text and no `svelte:element`. -/
theorem renders_ok {tmpl : List Node} {N : Ns} {test : Js} {args : List Js} {opt : Bool}
    {r : List RNode}
    (hr : ∀ x ∈ r, (∃ f, x = .render f args opt) ∨
      ∃ ca cb, x = .ifb test ca cb ∧ ∀ y ∈ ca ++ cb, ∃ f, y = .render f args opt) :
    OutText tmpl r ∧ TopNs tmpl N r := by
  have leafT : ∀ (c : List RNode), (∀ y ∈ c, ∃ f, y = .render f args opt) →
      ∀ d, ¬ PartIn c d := by
    intro c hc d h
    cases h with
    | here hm => obtain ⟨_, he⟩ := hc _ hm; cases he
    | sub hm hrc => obtain ⟨_, he⟩ := hc _ hm; subst he; cases hrc
  have leafN : ∀ (c : List RNode), (∀ y ∈ c, ∃ f, y = .render f args opt) →
      ∀ sns tag attrs kids, ¬ TopIn c (.dynamic sns tag attrs kids) := by
    intro c hc sns tag attrs kids h
    cases h with
    | here hm => obtain ⟨_, he⟩ := hc _ hm; cases he
    | sub hm hrc => obtain ⟨_, he⟩ := hc _ hm; subst he; cases hrc
  refine ⟨fun d h => ?_, fun sns tag attrs kids h => ?_⟩
  · cases h with
    | here hm =>
      rcases hr _ hm with ⟨_, he⟩ | ⟨_, _, he, _⟩ <;> cases he
    | sub hm hrc hd =>
      rcases hr _ hm with ⟨_, he⟩ | ⟨ca, cb, he, hall⟩
      · subst he; cases hrc
      · subst he
        cases hrc
        · exact absurd hd (leafT _ (fun y hy => hall y (List.mem_append_left _ hy)) d)
        · exact absurd hd (leafT _ (fun y hy => hall y (List.mem_append_right _ hy)) d)
  · cases h with
    | here hm =>
      rcases hr _ hm with ⟨_, he⟩ | ⟨_, _, he, _⟩ <;> cases he
    | sub hm hrc _ hd =>
      rcases hr _ hm with ⟨_, he⟩ | ⟨ca, cb, he, hall⟩
      · subst he; cases hrc
      · subst he
        cases hrc
        · exact absurd hd (leafN _ (fun y hy => hall y (List.mem_append_left _ hy)) _ _ _ _)
        · exact absurd hd (leafN _ (fun y hy => hall y (List.mem_append_right _ hy)) _ _ _ _)

/-- The output of `condNodes` has no text and no `svelte:element` (sec-renderrendertag). -/
theorem condNodes_ok {tmpl : List Node} {N : Ns} {test : Js} {a b : Option String}
    {args : List Js} {opt : Bool} {r : List RNode} (h : condNodes test a b args opt = .ok r) :
    OutText tmpl r ∧ TopNs tmpl N r := by
  apply renders_ok (test := test) (args := args) (opt := opt)
  unfold condNodes at h
  cases a <;> cases b <;> cases opt <;>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  all_goals (try split at h)
  all_goals (first | (cases h; done) | (injection h with h; subst h) | subst h)
  all_goals (simp; try exact ⟨_, _, ⟨rfl, rfl⟩, by simp⟩)

/-! ## Facts about the returned nodes -/

section
variable {tmpl : List Node} {N : Ns} {Pw : Prop} {base : List (Nat × SnipDef)}

/-- The facts that `Post` states about the returned nodes (markup.whitespace.preserve-option,
    ns.option). -/
def Facts (tmpl : List Node) (N : Ns) (Pw : Prop) (f : FCtx) (out : List RNode) : Prop :=
  (Pw → OutText tmpl out) ∧ (f.seNs = N → TopNs tmpl N out)

theorem post_iff {f : FCtx} {out : List RNode} {s : LState} :
    Post tmpl N Pw base f out s ↔ Facts tmpl N Pw f out ∧ SInv tmpl N Pw base s :=
  ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem facts_nil {f : FCtx} : Facts tmpl N Pw f [] := ⟨fun _ => outText_nil, fun _ => topNs_nil⟩

theorem facts_append {f : FCtx} {a b : List RNode} (ha : Facts tmpl N Pw f a)
    (hb : Facts tmpl N Pw f b) : Facts tmpl N Pw f (a ++ b) :=
  ⟨fun h => outText_append (ha.1 h) (hb.1 h), fun h => topNs_append (ha.2 h) (hb.2 h)⟩

theorem facts_cons {f : FCtx} {r : RNode} {b : List RNode} (ha : Facts tmpl N Pw f [r])
    (hb : Facts tmpl N Pw f b) : Facts tmpl N Pw f (r :: b) :=
  facts_append (a := [r]) ha hb

/-- A node that is not a text, an element or a `svelte:element`, whose lists below satisfy the
    facts. -/
theorem facts_block {f : FCtx} {r : RNode} (ht : ∀ ps, r ≠ .text ps) (hm : isMarkup r = false)
    (hc : ∀ c, RChild r c → Facts tmpl N Pw f c) : Facts tmpl N Pw f [r] := by
  refine ⟨fun h => outText_single (fun ps e => absurd e (ht ps)) (fun c hr => (hc c hr).1 h),
    fun h => topNs_single (fun sns tag attrs kids e => ?_) (fun c hr _ => (hc c hr).2 h)⟩
  subst e; cases hm

/-- A node without text and without lists below. -/
theorem facts_leaf {f : FCtx} {r : RNode} (ht : ∀ ps, r ≠ .text ps) (hm : isMarkup r = false)
    (hc : ∀ c, ¬ RChild r c) : Facts tmpl N Pw f [r] :=
  facts_block ht hm (fun c h => absurd h (hc c))

/-- An element: its content satisfies the facts about texts. -/
theorem facts_element {f : FCtx} {ns : Ns} {tag : String} {attrs : List RAttr} {kids : List RNode}
    (hk : Pw → OutText tmpl kids) : Facts tmpl N Pw f [.element ns tag attrs kids] :=
  ⟨fun h => outText_single (fun _ e => by cases e) (fun c hr => by cases hr; exact hk h),
    fun _ => topNs_markup rfl (fun _ _ _ _ e => by cases e)⟩

/-- A `svelte:element`: its content satisfies the facts about texts, and its namespace is `N`
    or its tag has an `xmlns` attribute when the static namespace of the context is `N`. -/
theorem facts_dyn {f : FCtx} {sns : Ns} {tag : Js} {attrs : List RAttr} {kids : List RNode}
    (hk : Pw → OutText tmpl kids) (hns : f.seNs = N → sns = N ∨ XmlnsTag tmpl tag) :
    Facts tmpl N Pw f [.dynamic sns tag attrs kids] :=
  ⟨fun h => outText_single (fun _ e => by cases e) (fun c hr => by cases hr; exact hk h),
    fun hse => topNs_single (fun _ _ _ _ e => by cases e; exact hns hse)
      (fun c hr hm => by cases hr; cases hm)⟩

/-- Sequencing in the lowering with facts about the first result. -/
theorem tri_then {α β : Type} {P : LState → Prop} {F : α → Prop} {Q : β → LState → Prop}
    {m : LM α} {k : α → LM β} (h1 : Tri P m (fun a s => F a ∧ P s))
    (h2 : ∀ a, F a → Tri P (k a) Q) : Tri P (m >>= k) Q :=
  tri_bind h1 (fun a s hs b s' h => h2 a hs.1 s hs.2 b s' h)

/-- Sequencing in the lowering with a first step that keeps the invariant. -/
theorem tri_seq {α β : Type} {P : LState → Prop} {Q : β → LState → Prop}
    {m : LM α} {k : α → LM β} (h1 : Tri P m (fun _ => P))
    (h2 : ∀ a, Tri P (k a) Q) : Tri P (m >>= k) Q :=
  tri_bind h1 h2

/-- A lowering whose result satisfies `Post` gives its facts to the rest of the lowering. -/
theorem tri_post {α : Type} {f : FCtx} {m : LM (List RNode)} {k : List RNode → LM α}
    {Q : α → LState → Prop} (h1 : Tri (SInv tmpl N Pw base) m (Post tmpl N Pw base f))
    (h2 : ∀ a, Facts tmpl N Pw f a → Tri (SInv tmpl N Pw base) (k a) Q) :
    Tri (SInv tmpl N Pw base) (m >>= k) Q :=
  tri_then (F := Facts tmpl N Pw f) (tri_weaken h1 (fun _ _ h => post_iff.mp h)) h2

theorem tri_done {f : FCtx} {out : List RNode} (h : Facts tmpl N Pw f out) :
    Tri (SInv tmpl N Pw base) (pure out) (Post tmpl N Pw base f) :=
  tri_pure (fun _ hs => post_iff.mpr ⟨h, hs⟩)

end

/-! ## The induction over the lowering -/

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
  (tmpl : List Node) (N : Ns) (Pw : Prop) (base : List (Nat × SnipDef))

/-- The statement for `lowerFragU` with bound `n` (sec-instantiatefragment). -/
def PFrag (n : Nat) : Prop := ∀ f p nodes, CtxOK N Pw f → InT tmpl nodes →
  Tri (SInv tmpl N Pw base) (lowerFragU comps renderCall n f p nodes) (Post tmpl N Pw base f)

/-- The statement for `lowerSpecialsU` with bound `n` (sec-svelte-head). -/
def PSpec (n : Nat) : Prop := ∀ f nodes, CtxOK N Pw f → InT tmpl nodes →
  Tri (SInv tmpl N Pw base) (lowerSpecialsU comps renderCall n f nodes) (Post tmpl N Pw base f)

/-- The statement for `lowerDeclsU` with bound `n` (sec-snippet-block): its contexts are those of
    a snippet body, in which a `svelte:element` takes the namespace option (`FCtx.resetC`,
    sec-svelteelementnamespace step 2.a). -/
def PDecls (n : Nat) : Prop := ∀ f group nodes, CtxOK N Pw f → f.seNs = N → InT tmpl nodes →
  Tri (SInv tmpl N Pw base) (lowerDeclsU comps renderCall n f group nodes)
    (Post tmpl N Pw base f)

/-- The statement for `lowerRunsU` with bound `n` (sec-expression-tag-runtime). -/
def PRuns (n : Nat) : Prop := ∀ f fns nodes, CtxOK N Pw f → RunsHyp tmpl Pw nodes →
  Tri (SInv tmpl N Pw base) (lowerRunsU comps renderCall n f fns nodes) (Post tmpl N Pw base f)

/-- The statement for `lowerNodeU` with bound `n` (sec-annex-d-render-core). -/
def PNode (n : Nat) : Prop := ∀ f fns nd, CtxOK N Pw f → Deep tmpl nd →
  Tri (SInv tmpl N Pw base) (lowerNodeU comps renderCall n f fns nd) (Post tmpl N Pw base f)

end

theorem ctxOK_below {N : Ns} {Pw : Prop} {f : FCtx} (h : CtxOK N Pw f) (fns : Ns) :
    CtxOK N Pw (f.below fns) := h

theorem ctxOK_resetC {N : Ns} {Pw : Prop} {f : FCtx} (h : CtxOK N Pw f) (fns : Ns) :
    CtxOK N Pw (f.resetC fns) := h

theorem ctxOK_inside {N : Ns} {Pw : Prop} {f : FCtx} (h : CtxOK N Pw f) (name : String)
    (ens fns : Ns) : CtxOK N Pw (f.inside name ens fns) :=
  ⟨fun hp => by simp [FCtx.inside, h.1 hp], h.2⟩

section
variable {comps : List String} {renderCall : Js → Option (String × List Js × Bool)}
  {tmpl : List Node} {N : Ns} {Pw : Prop} {base : List (Nat × SnipDef)}

theorem step_frag {n : Nat} (hD : PDecls comps renderCall tmpl N Pw base n)
    (hS : PSpec comps renderCall tmpl N Pw base n) (hR : PRuns comps renderCall tmpl N Pw base n) :
    PFrag comps renderCall tmpl N Pw base (n + 1) := by
  intro f p nodes hc hin
  simp only [lowerFragU]
  refine tri_seq (tri_group _ _) (fun grp => ?_)
  refine tri_post (hD _ grp nodes (ctxOK_resetC hc _) hc.2 hin) (fun decls hdecls => ?_)
  refine tri_post (hS f nodes hc hin) (fun specials hspec => ?_)
  refine tri_post (hR _ _ _ (ctxOK_below hc _) (runsHyp_clean hin _ hc.1)) (fun body hbody => ?_)
  refine tri_done (facts_append (facts_append ⟨hdecls.1, fun _ => hdecls.2 hc.2⟩ hspec) hbody)

theorem step_decls {n : Nat} (hF : PFrag comps renderCall tmpl N Pw base n)
    (hD : PDecls comps renderCall tmpl N Pw base n) :
    PDecls comps renderCall tmpl N Pw base (n + 1) := by
  intro f group nodes hc hse hin
  cases nodes with
  | nil => simp only [lowerDeclsU]; exact tri_done facts_nil
  | cons nd rest =>
    simp only [lowerDeclsU]
    refine tri_post (hD f group rest hc hse (inT_sub hin (fun x hx => List.mem_cons_of_mem _ hx)))
      (fun tail htail => ?_)
    split
    · exact tri_done (facts_cons (facts_leaf (fun _ e => by cases e) rfl (fun _ h => by cases h))
        htail)
    · rename_i b
      refine tri_post (hF f .rootLike b.body hc
        (inT_child (inT_mem hin List.mem_cons_self) (.snippetBody b))) (fun body hbody => ?_)
      refine tri_seq (tri_register ⟨hbody.1, hbody.2 hse⟩) (fun _ => ?_)
      exact tri_done (facts_cons (facts_leaf (fun _ e => by cases e) rfl (fun _ h => by cases h))
        htail)
    · exact tri_done htail

/-- A run of text and expression tags (sec-expression-tag-runtime): its texts are those of the
    text nodes of the run. -/
theorem run_case {n : Nat} (hR : PRuns comps renderCall tmpl N Pw base n) {f : FCtx} {fns : Ns}
    (hc : CtxOK N Pw f) (P : Node → Bool) (G : Node → Option TPart)
    (hG : ∀ x d, G x = some (TPart.text d) → ∃ t, x = .text t ∧ t.data = d)
    (L : List Node) (hr : RunsHyp tmpl Pw L) :
    Tri (SInv tmpl N Pw base)
      (do
        let tail ← lowerRunsU comps renderCall n f fns (List.drop (List.takeWhile P L).length L)
        pure (RNode.text (List.filterMap G (List.takeWhile P L)) :: tail))
      (Post tmpl N Pw base f) := by
  refine tri_post (hR f fns _ hc (fun m hm => hr m (List.mem_of_mem_drop hm))) (fun tail ht => ?_)
  refine tri_done (facts_cons ⟨fun hpw => outText_single (fun ps e d hd => ?_)
    (fun c h => by cases h), fun _ => topNs_leaf (.inr (fun c h => by cases h))
      (fun _ _ _ _ e => by cases e)⟩ ht)
  cases e
  obtain ⟨x, hx, hgx⟩ := List.mem_filterMap.mp hd
  obtain ⟨t, rfl, rfl⟩ := hG x d hgx
  rcases hr _ ((List.takeWhile_sublist _).subset hx) with ⟨t', he, hs⟩ | hdp
  · cases he; exact hs hpw
  · exact ⟨t, hdp, .inl rfl⟩

theorem step_runs {n : Nat} (hR : PRuns comps renderCall tmpl N Pw base n)
    (hN : PNode comps renderCall tmpl N Pw base n) :
    PRuns comps renderCall tmpl N Pw base (n + 1) := by
  intro f fns nodes hc hr
  cases nodes with
  | nil => simp only [lowerRunsU]; exact tri_done facts_nil
  | cons nd rest =>
    simp only [lowerRunsU]
    split
    · exact run_case hR hc _ _ (fun x d h => by cases x <;> simp at h; exact ⟨_, rfl, h⟩) _ hr
    · exact run_case hR hc _ _ (fun x d h => by cases x <;> simp at h; exact ⟨_, rfl, h⟩) _ hr
    · rename_i hnt _
      have hd : Deep tmpl nd := by
        rcases hr nd List.mem_cons_self with ⟨t, rfl, _⟩ | hd
        · exact (hnt t rfl rfl HEq.rfl).elim
        · exact hd
      refine tri_post (hN f fns nd hc hd) (fun r hrr => ?_)
      refine tri_post (hR f fns rest hc (fun m hm => hr m (List.mem_cons_of_mem _ hm)))
        (fun tail ht => ?_)
      exact tri_done (facts_append hrr ht)

theorem step_spec {n : Nat} (hF : PFrag comps renderCall tmpl N Pw base n)
    (hS : PSpec comps renderCall tmpl N Pw base n) (hR : PRuns comps renderCall tmpl N Pw base n) :
    PSpec comps renderCall tmpl N Pw base (n + 1) := by
  intro f nodes hc hin
  cases nodes with
  | nil => simp only [lowerSpecialsU]; exact tri_done facts_nil
  | cons nd rest =>
    simp only [lowerSpecialsU]
    refine tri_post (hS f rest hc (inT_sub hin (fun x hx => List.mem_cons_of_mem _ hx)))
      (fun tail htail => ?_)
    split
    · rename_i e
      have hde : Deep tmpl (.element e) := inT_mem hin List.mem_cons_self
      have hch : InT tmpl e.children := inT_child hde (.element e)
      split
      · exact tri_seq (tri_lift (fun _ _ hs => hs))
          (fun _ => tri_done (facts_cons (facts_element (fun _ => outText_nil)) htail))
      · exact tri_seq (tri_lift (fun _ _ hs => hs))
          (fun _ => tri_done (facts_cons (facts_element (fun _ => outText_nil)) htail))
      · exact tri_seq (tri_lift (fun _ _ hs => hs))
          (fun _ => tri_done (facts_cons (facts_element (fun _ => outText_nil)) htail))
      · have hhc : CtxOK N Pw { seNs := f.optNs, optNs := f.optNs, preserve := f.preserve } :=
          ⟨hc.1, hc.2⟩
        refine tri_post (hF _ _ _ hhc (inT_sub hch (fun x hx => (List.mem_filter.mp hx).1)))
          (fun kids hkids => ?_)
        refine tri_post (hR _ _ _ hhc (fun m hm => .inr (inT_mem hch (List.mem_filter.mp hm).1)))
          (fun titles htitles => ?_)
        exact tri_done (facts_cons (facts_element (fun hpw =>
          outText_append (hkids.1 hpw) (htitles.1 hpw))) htail)
      · exact tri_done htail
    · exact tri_done htail

theorem step_node {n : Nat} (hF : PFrag comps renderCall tmpl N Pw base n)
    (hD : PDecls comps renderCall tmpl N Pw base n) :
    PNode comps renderCall tmpl N Pw base (n + 1) := by
  intro f fns nd hc hd
  have hch : ∀ c, ChildFrag nd c → InT tmpl c := fun c h => inT_child hd h
  cases nd with
  | htmlTag t =>
    simp only [lowerNodeU]
    exact tri_done (facts_leaf (fun _ e => by cases e) rfl (fun _ h => by cases h))
  | renderTag t =>
    simp only [lowerNodeU]
    split
    · exact tri_done (facts_leaf (fun _ e => by cases e) rfl (fun _ h => by cases h))
    · split
      · rename_i r hr
        have := condNodes_ok (tmpl := tmpl) (N := N) hr
        exact tri_done ⟨fun _ => this.1, fun _ => this.2⟩
      · exact tri_throw
    · exact tri_throw
  | ifBlock b =>
    simp only [lowerNodeU]
    split
    · rename_i a ha
      refine tri_post (hF f .block a hc (hch _ (.ifElse b a ha))) (fun alt halt => ?_)
      refine tri_weaken (tri_foldrM (I := Facts tmpl N Pw f) _ _ _ halt
        (fun br hbr acc hacc => ?_)) (fun r s h => post_iff.mpr h)
      exact tri_post (hF f .block br.body hc (hch _ (.ifBranch b br hbr))) (fun body hbody =>
        tri_pure (fun s hs => ⟨facts_block (fun _ e => by cases e) rfl
          (fun c h => by cases h <;> assumption), hs⟩))
    · refine tri_then (F := Facts tmpl N Pw f) (tri_pure (fun s hs => ⟨facts_nil, hs⟩))
        (fun alt halt => ?_)
      refine tri_weaken (tri_foldrM (I := Facts tmpl N Pw f) _ _ _ halt
        (fun br hbr acc hacc => ?_)) (fun r s h => post_iff.mpr h)
      exact tri_post (hF f .block br.body hc (hch _ (.ifBranch b br hbr))) (fun body hbody =>
        tri_pure (fun s hs => ⟨facts_block (fun _ e => by cases e) rfl
          (fun c h => by cases h <;> assumption), hs⟩))
  | eachBlock b =>
    simp only [lowerNodeU]
    refine tri_post (hF f .block b.body hc (hch _ (.eachBody b))) (fun body hbody => ?_)
    split
    · rename_i x hx
      refine tri_post (hF f .block x hc (hch _ (.eachElse b x hx))) (fun fb hfb => ?_)
      exact tri_done (facts_block (fun _ e => by cases e) rfl (fun c h => by cases h <;> assumption))
    · refine tri_then (F := Facts tmpl N Pw f) (tri_pure (fun s hs => ⟨facts_nil, hs⟩))
        (fun fb hfb => ?_)
      exact tri_done (facts_block (fun _ e => by cases e) rfl (fun c h => by cases h <;> assumption))
  | awaitBlock b =>
    simp only [lowerNodeU]
    split
    · rename_i p hp
      refine tri_post (hF f .block p hc (hch _ (.pending b p hp))) (fun pend hpend => ?_)
      split
      · rename_i c hcl
        refine tri_post (hF f .block c.body hc (hch _ (.thenBody b c hcl))) (fun tb htb => ?_)
        refine tri_then (F := fun x : Option Js × List RNode => Facts tmpl N Pw f x.2)
          (tri_pure (fun s hs => ⟨htb, hs⟩)) (fun x hx => ?_)
        split
        · rename_i c' hcl'
          refine tri_post (hF f .block c'.body hc (hch _ (.catchBody b c' hcl'))) (fun cb hcb => ?_)
          refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨hcb, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
        · refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨facts_nil, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
      · refine tri_then (F := fun x : Option Js × List RNode => Facts tmpl N Pw f x.2)
          (tri_pure (fun s hs => ⟨facts_nil, hs⟩)) (fun x hx => ?_)
        split
        · rename_i c' hcl'
          refine tri_post (hF f .block c'.body hc (hch _ (.catchBody b c' hcl'))) (fun cb hcb => ?_)
          refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨hcb, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
        · refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨facts_nil, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
    · refine tri_then (F := Facts tmpl N Pw f) (tri_pure (fun s hs => ⟨facts_nil, hs⟩))
        (fun pend hpend => ?_)
      split
      · rename_i c hcl
        refine tri_post (hF f .block c.body hc (hch _ (.thenBody b c hcl))) (fun tb htb => ?_)
        refine tri_then (F := fun x : Option Js × List RNode => Facts tmpl N Pw f x.2)
          (tri_pure (fun s hs => ⟨htb, hs⟩)) (fun x hx => ?_)
        split
        · rename_i c' hcl'
          refine tri_post (hF f .block c'.body hc (hch _ (.catchBody b c' hcl'))) (fun cb hcb => ?_)
          refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨hcb, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
        · refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨facts_nil, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
      · refine tri_then (F := fun x : Option Js × List RNode => Facts tmpl N Pw f x.2)
          (tri_pure (fun s hs => ⟨facts_nil, hs⟩)) (fun x hx => ?_)
        split
        · rename_i c' hcl'
          refine tri_post (hF f .block c'.body hc (hch _ (.catchBody b c' hcl'))) (fun cb hcb => ?_)
          refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨hcb, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
        · refine tri_then (F := fun y : Option Js × List RNode × Bool => Facts tmpl N Pw f y.2.1)
            (tri_pure (fun s hs => ⟨facts_nil, hs⟩)) (fun y hy => ?_)
          exact tri_done (facts_block (fun _ e => by cases e) rfl
            (fun c h => by cases h <;> assumption))
  | keyBlock b =>
    simp only [lowerNodeU]
    refine tri_post (hF f .block b.body hc (hch _ (.keyBody b))) (fun body hb => ?_)
    exact tri_done (facts_block (fun _ e => by cases e) rfl (fun c h => by cases h; exact hb))
  | element e =>
    simp only [lowerNodeU]
    split
    · refine tri_seq (tri_lift (fun _ _ hs => hs)) (fun _ => ?_)
      refine tri_seq (tri_lift (fun _ _ hs => hs)) (fun attrs => ?_)
      refine tri_post (hF _ _ _ (ctxOK_inside hc _ _ _) (hch _ (.element e))) (fun kids hk => ?_)
      exact tri_done (facts_element hk.1)
    · split
      · exact tri_bind (R := fun _ _ => False) tri_throw (fun _ _ hs => hs.elim)
      · refine tri_seq (tri_filterMapM _ (fun a => ?_) _) (fun props => ?_)
        · cases a <;> first | exact tri_pure (fun _ hs => hs) | exact tri_throw
        refine tri_seq (tri_group _ _) (fun grp => ?_)
        refine tri_seq (tri_weaken (hD _ grp e.children (ctxOK_resetC hc _) hc.2
          (hch _ (.element e))) (fun _ _ h => h.2.2)) (fun _ => ?_)
        split
        · refine tri_seq (tri_pure (fun s hs => hs)) (fun _ => ?_)
          exact tri_done (facts_leaf (fun _ e => by cases e) rfl (fun _ h => by cases h))
        · refine tri_seq tri_alloc (fun sid => ?_)
          refine tri_post (hF _ _ _ (ctxOK_resetC hc _)
            (inT_sub (hch _ (.element e)) (fun x hx => (List.mem_filter.mp hx).1)))
            (fun body hb => ?_)
          refine tri_seq (tri_register ⟨hb.1, hb.2 hc.2⟩) (fun _ => ?_)
          refine tri_seq (tri_pure (fun s hs => hs)) (fun _ => ?_)
          exact tri_done (facts_leaf (fun _ e => by cases e) rfl (fun _ h => by cases h))
    · rename_i hform
      split
      · rename_i t ht
        refine tri_then (F := fun x => x = t) (tri_pure (fun s hs => ⟨rfl, hs⟩))
          (fun tagE htag => ?_)
        split
        · refine tri_then (F := fun x => x = f.seNs) (tri_pure (fun s hs => ⟨rfl, hs⟩))
            (fun sns hsns => ?_)
          refine tri_seq (tri_lift (fun _ _ hs => hs)) (fun _ => ?_)
          refine tri_seq (tri_lift (fun _ _ hs => hs)) (fun attrs => ?_)
          refine tri_post (hF _ _ _ ⟨hc.1, hc.2⟩ (hch _ (.element e))) (fun kids hk => ?_)
          exact tri_done (facts_dyn hk.1 (fun hse => .inl (hsns.trans hse)))
        · rename_i v hv
          split
          · refine tri_seq (tri_pure (fun s hs => hs)) (fun sns => ?_)
            refine tri_seq (tri_lift (fun _ _ hs => hs)) (fun _ => ?_)
            refine tri_seq (tri_lift (fun _ _ hs => hs)) (fun attrs => ?_)
            refine tri_post (hF _ _ _ ⟨hc.1, hc.2⟩ (hch _ (.element e))) (fun kids hk => ?_)
            refine tri_done (facts_dyn hk.1 (fun _ => .inr ⟨e, hd, hform, ?_, ?_⟩))
            · obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hv
              cases a with
              | «attribute» a =>
                simp only at hfa
                split at hfa
                · rename_i hn; exact ⟨a, ha, by simpa using hn⟩
                · cases hfa
              | _ => cases hfa
            · obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some ht
              cases a with
              | «attribute» a =>
                simp only at hfa
                split at hfa
                · rename_i hn; subst htag; exact ⟨a, ha, by simpa using hn, hfa⟩
                · cases hfa
              | _ => cases hfa
          · exact tri_bind (R := fun _ _ => False) tri_throw (fun _ _ hs => hs.elim)
      · exact tri_throw
    · split
      · exact tri_bind (R := fun _ _ => False) tri_throw (fun _ _ hs => hs.elim)
      · refine tri_seq (tri_group _ _) (fun grp => ?_)
        refine tri_seq (tri_weaken (hD _ grp e.children (ctxOK_resetC hc _) hc.2
          (hch _ (.element e))) (fun _ _ h => h.2.2)) (fun _ => ?_)
        refine tri_post (hF f .block _ hc
          (inT_sub (hch _ (.element e)) (fun x hx => (List.mem_filter.mp hx).1)))
          (fun kids hk => ?_)
        exact tri_done (facts_block (fun _ e => by cases e) rfl (fun c h => by cases h; exact hk))
    · exact tri_throw
  | _ => simp only [lowerNodeU]; exact tri_throw

/-- **The invariant holds for every bound of the lowering**, by induction on the bound: each of
    the five functions with bound `n + 1` calls the functions with bound `n` (or throws when the
    bound is exhausted). -/
theorem lower_all : ∀ n, PFrag comps renderCall tmpl N Pw base n ∧
    PSpec comps renderCall tmpl N Pw base n ∧ PDecls comps renderCall tmpl N Pw base n ∧
    PRuns comps renderCall tmpl N Pw base n ∧ PNode comps renderCall tmpl N Pw base n
  | 0 => ⟨fun _ _ _ _ _ => by simp only [lowerFragU]; exact tri_throw,
      fun _ _ _ _ => by simp only [lowerSpecialsU]; exact tri_throw,
      fun _ _ _ _ _ _ => by simp only [lowerDeclsU]; exact tri_throw,
      fun _ _ _ _ _ => by simp only [lowerRunsU]; exact tri_throw,
      fun _ _ _ _ _ => by simp only [lowerNodeU]; exact tri_throw⟩
  | n + 1 =>
    let ⟨hF, hS, hD, hR, hN⟩ := lower_all n
    ⟨step_frag hD hS hR, step_spec hF hS hR, step_decls hF hD, step_runs hR hN, step_node hF hD⟩

end

/-! ## The compile options on the created DOM -/

theorem root_ctxOK (co : CompileRun) (fragment : List Node) :
    CtxOK (resolveRun co fragment).ns ((resolveRun co fragment).preserveWhitespace = true)
      (rootCtxCo co fragment) := ⟨fun h => h, rfl⟩

/-- The lowering from the resolved root context (`lowerComponentCo`), from any state: the facts
    hold for the returned nodes and for every snippet it registers. -/
theorem lowerCo_post (co : CompileRun) (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node) (s₀ : LState)
    {out : List RNode} {s : LState}
    (h : lowerComponentCo co comps renderCall fragment s₀ = .ok (out, s)) :
    Post fragment (resolveRun co fragment).ns ((resolveRun co fragment).preserveWhitespace = true)
      s₀.snippets (rootCtxCo co fragment) out s :=
  (lower_all (comps := comps) (renderCall := renderCall) (tmpl := fragment)
    (N := (resolveRun co fragment).ns) (Pw := (resolveRun co fragment).preserveWhitespace = true)
    (base := s₀.snippets) 100000).1 _ .rootLike fragment
    (root_ctxOK co fragment) (fun _ h => h) s₀ (fun _ hp => .inl hp) out s h

/-- **options.preserve-whitespace and markup.whitespace.preserve-option on the created DOM.**
    When the resolved `preserveWhitespace` is true (the attribute of `<svelte:options>`, else the
    compile option, ResolveComponentOptions step 2), every text of the DOM that the lowering
    creates, at any depth of elements, blocks and boundaries, and in every snippet body and
    component content it registers, is the data of a text node of the template as written, or
    that data without the leading line feed of a `pre` element (markup.whitespace.pre-newline). -/
theorem lowerCo_preserve (co : CompileRun) (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node)
    (hp : (resolveRun co fragment).preserveWhitespace = true) (s₀ : LState)
    {out : List RNode} {s : LState}
    (h : lowerComponentCo co comps renderCall fragment s₀ = .ok (out, s)) :
    OutText fragment out ∧
      ∀ p ∈ s.snippets, p ∈ s₀.snippets ∨ OutText fragment p.2.body := by
  obtain ⟨ht, _, hs⟩ := lowerCo_post co comps renderCall fragment s₀ h
  exact ⟨ht hp, fun p hpm => (hs p hpm).imp id (fun hb => hb.1 hp)⟩

/-- options.preserve-whitespace: the compile option `preserveWhitespace: true` and no
    `preserveWhitespace` attribute of `<svelte:options>` keep every text as written. -/
theorem lowerCo_preserve_compile (co : CompileRun) (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node)
    (hco : co.preserveWhitespace = some true)
    (hrec : (recordOpts fragment).preserveWhitespace = none) (s₀ : LState)
    {out : List RNode} {s : LState}
    (h : lowerComponentCo co comps renderCall fragment s₀ = .ok (out, s)) :
    OutText fragment out ∧
      ∀ p ∈ s.snippets, p ∈ s₀.snippets ∨ OutText fragment p.2.body :=
  lowerCo_preserve co comps renderCall fragment
    (by rw [resolveRun_pw_compile co fragment hrec, hco]; rfl) s₀ h

/-- **options.namespace and ns.option on the created DOM.** Every `svelte:element` that the
    lowering creates outside the content of an element (at the root, below blocks and
    boundaries, in every snippet body and component content it registers) is created in the
    resolved namespace (sec-svelteelementnamespace step 3), unless its tag expression is that of
    a `svelte:element` of the template with an `xmlns` attribute (step 1). -/
theorem lowerCo_namespace (co : CompileRun) (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node) (s₀ : LState)
    {out : List RNode} {s : LState}
    (h : lowerComponentCo co comps renderCall fragment s₀ = .ok (out, s)) :
    TopNs fragment (resolveRun co fragment).ns out ∧
      ∀ p ∈ s.snippets, p ∈ s₀.snippets ∨ TopNs fragment (resolveRun co fragment).ns p.2.body := by
  obtain ⟨_, hn, hs⟩ := lowerCo_post co comps renderCall fragment s₀ h
  exact ⟨hn rfl, fun p hpm => (hs p hpm).imp id (fun hb => hb.2)⟩

/-- options.namespace: without a `namespace` attribute of `<svelte:options>`, the namespace is the
    compile option (or `"html"`). -/
theorem lowerCo_namespace_compile (co : CompileRun) (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node)
    (hrec : (recordOpts fragment).ns = none) (s₀ : LState) {out : List RNode} {s : LState}
    (h : lowerComponentCo co comps renderCall fragment s₀ = .ok (out, s)) :
    TopNs fragment (co.ns.getD .html) out ∧
      ∀ p ∈ s.snippets, p ∈ s₀.snippets ∨ TopNs fragment (co.ns.getD .html) p.2.body := by
  have := lowerCo_namespace co comps renderCall fragment s₀ h
  rwa [resolveRun_ns_compile co fragment hrec] at this

/-- The lowering that `render` runs (`lowerComponent`, the default compile options): its
    `svelte:element` nodes outside element content take the namespace of `<svelte:options>`
    (ns.option). -/
theorem lower_namespace_render (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node) (s₀ : LState)
    {out : List RNode} {s : LState}
    (h : Unify.lowerComponent comps renderCall fragment s₀ = .ok (out, s)) :
    TopNs fragment (runOptions fragment).ns out ∧
      ∀ p ∈ s.snippets, p ∈ s₀.snippets ∨ TopNs fragment (runOptions fragment).ns p.2.body := by
  rw [← lowerComponentCo_default] at h
  have := lowerCo_namespace {} comps renderCall fragment s₀ h
  rwa [resolveRun_default] at this

/-- The lowering that `render` runs, with `<svelte:options preserveWhitespace>`: every text is as
    written (markup.whitespace.preserve-option). -/
theorem lower_preserve_render (comps : List String)
    (renderCall : Js → Option (String × List Js × Bool)) (fragment : List Node)
    (hp : (runOptions fragment).preserveWhitespace = true) (s₀ : LState)
    {out : List RNode} {s : LState}
    (h : Unify.lowerComponent comps renderCall fragment s₀ = .ok (out, s)) :
    OutText fragment out ∧
      ∀ p ∈ s.snippets, p ∈ s₀.snippets ∨ OutText fragment p.2.body := by
  rw [← lowerComponentCo_default] at h
  exact lowerCo_preserve {} comps renderCall fragment (by rw [resolveRun_default]; exact hp) s₀ h

end SvelteRender.Rows
