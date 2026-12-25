/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the tree of a template and the markup.

  `Shows S ns es` says, without the evaluation functions, which elements and comments (`es`) a fragment
  `ns` may show, in document order: each element of the markup once under its name as written with the
  attribute items of its start tag, each `svelte:element` under the value of its `this` expression or
  nothing, each comment when `preserveComments` is true, and for a block the content of its parts.
  `ev_shows` proves it of every tree that `evFrag` computes, for every template, scope and oracle.
  `ev_keyed` and `ev_sep` are the two facts about the trees that the update needs.
-/
import SvelteElements.Pkg22CustomRenderers03Calls
import SvelteRender.RowsOptionsLower
import SvelteRender.Identity

namespace SvelteElements.Pkg22CustomRenderers03

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender.Rows (Deep ChildFrag deep_trans)
open SvelteElements (NewKind Prog Store Rec Kind)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf otherCaseOn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V)

/-! ## The markup -/

/-- The sources of the templates that a component can render: its own and those of the components it
    knows. -/
def sources (root : List Node) : List (List Node) := root :: cfg.comps.map fun c => c.2.body

/-- Whether a node occurs in one of the sources, at any depth. -/
def InSrc (S : List (List Node)) (n : Node) : Prop := ∃ b ∈ S, Deep b n

/-- Whether a node shows something other than text: a comment only with `preserveComments`, and no node
    that does not render in place (sec-cleanfragmentnodes step 1). -/
def sg (pc : Bool) : Node → Bool
  | .text _ | .expressionTag _ => false
  | .comment _ => pc
  | n => inPlace n

/-- The body of a snippet: that of a snippet block, or the content of a component element
    (component.props.children). -/
def SnipBody (S : List (List Node)) (b : List Node) : Prop :=
  (∃ s, InSrc S (.snippetBlock s) ∧ b = s.body) ∨
    ∃ e : Element, InSrc S (.element e) ∧ e.form = .component ∧ b = implicitChildren e

/-- The fragments that a block, a render tag, a component or a boundary renders. -/
inductive PartBody (S : List (List Node)) : Node → List Node → Prop where
  | ifThen (b : IfBlock) (br : IfBranch) : br ∈ b.branches → PartBody S (.ifBlock b) br.body
  | ifElse (b : IfBlock) : PartBody S (.ifBlock b) (b.alternate.getD [])
  | eachBody (b : EachBlock) : PartBody S (.eachBlock b) b.body
  | eachElse (b : EachBlock) : PartBody S (.eachBlock b) (b.fallback.getD [])
  | key (b : KeyBlock) : PartBody S (.keyBlock b) b.body
  | pending (b : AwaitBlock) : PartBody S (.awaitBlock b) (b.pending.getD [])
  | then_ (b : AwaitBlock) (c : AwaitClause) : b.thenClause = some c → PartBody S (.awaitBlock b) c.body
  | catch_ (b : AwaitBlock) (c : AwaitClause) : b.catchClause = some c → PartBody S (.awaitBlock b) c.body
  | render (t : RenderTag) (b : List Node) : SnipBody S b → PartBody S (.renderTag t) b
  | comp (e : Element) (c : CompSrc) : e.form = .component → cfg.comps.lookup e.name = some c →
      PartBody S (.element e) c.body
  | boundary (e : Element) : e.form = .special .boundary → PartBody S (.element e) e.children

/-- Whether a node is a block, a render tag, a component or a boundary. -/
def isBlk : Node → Bool
  | .ifBlock _ | .eachBlock _ | .keyBlock _ | .awaitBlock _ | .renderTag _ => true
  | .element e => e.form == .component || e.form == .special .boundary
  | _ => false

mutual
/-- **What a fragment shows** (renderer.tree.elements, renderer.tree.comments,
    renderer.construct.svelte-element): the elements and comments, in document order. -/
inductive Shows (S : List (List Node)) : List Node → List (Entry V) → Prop where
  | nil : Shows S [] []
  | skip (n : Node) (ns : List Node) (es : List (Entry V)) : sg cfg.preserveComments n = false →
      Shows S ns es → Shows S (n :: ns) es
  | comment (c : Comment) (ns : List Node) (es : List (Entry V)) : cfg.preserveComments = true →
      Shows S ns es → Shows S (.comment c :: ns) (.comment c.data :: es)
  | elem (e : Element) (ns : List Node) (sc : EScope V) (items : List (String × V)) (a b : List (Entry V)) :
      e.form = .regular → elemItems cfg false sc e.attributes = .ok items → Shows S e.children a →
      Shows S ns b → Shows S (.element e :: ns) (.elem e.name items :: (a ++ b))
  | dyn (e : Element) (ns : List Node) (sc : EScope V) (v : V) (t : String)
      (items : List (String × V)) (a b : List (Entry V)) :
      e.form = .special .element → dynTag cfg sc e.attributes = .ok v → cfg.C.truthy v = true → cfg.C.string? v = some t →
      elemItems cfg true sc (e.attributes.filter notThis) = .ok items → Shows S e.children a →
      Shows S ns b → Shows S (.element e :: ns) (.elem t items :: (a ++ b))
  | dynNone (e : Element) (ns : List Node) (sc : EScope V) (v : V) (b : List (Entry V)) :
      e.form = .special .element → dynTag cfg sc e.attributes = .ok v → cfg.C.truthy v = false → Shows S ns b → Shows S (.element e :: ns) b
  | parts (n : Node) (ns : List Node) (bs : List (List Node)) (a b : List (Entry V)) : isBlk n = true →
      (∀ x ∈ bs, PartBody cfg S n x) → ShowsL S bs a → Shows S ns b → Shows S (n :: ns) (a ++ b)
/-- `Shows` for each fragment of a list. -/
inductive ShowsL (S : List (List Node)) : List (List Node) → List (Entry V) → Prop where
  | nil : ShowsL S [] []
  | cons (b : List Node) (bs : List (List Node)) (a c : List (Entry V)) : Shows S b a → ShowsL S bs c →
      ShowsL S (b :: bs) (a ++ c)
end

/-! ## White space processing changes only texts -/

theorem isBlk_sg {n : Node} (pc : Bool) (h : isBlk n = true) : sg pc n = true := by
  cases n with
  | element e =>
    simp only [isBlk, Bool.or_eq_true] at h
    cases hf : e.form with
    | special k => cases k <;> first | (simp [sg, inPlace, Lower.rendersInPlace, hf]; rfl) | (exfalso; rw [hf] at h; revert h; decide)
    | _ => first | (simp [sg, inPlace, Lower.rendersInPlace, hf]; rfl) | (exfalso; rw [hf] at h; revert h; decide)
  | _ => first | (simp [isBlk] at h; done) | rfl

theorem shows_filter (S : List (List Node)) : ∀ (ns : List Node) (es : List (Entry V)),
    Shows cfg S (ns.filter (sg cfg.preserveComments)) es → Shows cfg S ns es
  | [], es, h => h
  | n :: ns, es, h => by
    by_cases hn : sg cfg.preserveComments n = true
    · rw [List.filter_cons_of_pos hn] at h
      cases h with
      | skip _ _ _ h1 h2 => rw [hn] at h1; cases h1
      | comment c _ _ h1 h2 => exact .comment c ns _ h1 (shows_filter S ns _ h2)
      | elem e _ sc items a b h1 h2 h3 h4 => exact .elem e ns sc items a b h1 h2 h3 (shows_filter S ns _ h4)
      | dyn e _ sc v t items a b h1 h2 h3 h4 h5 h6 h7 =>
        exact .dyn e ns sc v t items a b h1 h2 h3 h4 h5 h6 (shows_filter S ns _ h7)
      | dynNone e _ sc v _ h1 h2 h3 h4 => exact .dynNone e ns sc v _ h1 h2 h3 (shows_filter S ns _ h4)
      | parts _ _ bs a b h1 h2 h3 h4 => exact .parts n ns bs a b h1 h2 h3 (shows_filter S ns _ h4)
    · rw [List.filter_cons_of_neg hn] at h
      exact .skip n ns es (by simpa using hn) (shows_filter S ns es h)

theorem filter_shows (S : List (List Node)) : ∀ (ns : List Node) (es : List (Entry V)),
    Shows cfg S ns es → Shows cfg S (ns.filter (sg cfg.preserveComments)) es
  | [], es, h => h
  | n :: ns, es, h => by
    cases h with
    | skip _ _ _ h1 h2 => rw [List.filter_cons_of_neg (by simp [h1])]; exact filter_shows S ns es h2
    | comment c _ _ h1 h2 =>
      rw [List.filter_cons_of_pos (by simp [sg, h1])]; exact .comment c _ _ h1 (filter_shows S ns _ h2)
    | elem e _ sc items a b h1 h2 h3 h4 =>
      rw [List.filter_cons_of_pos (by simp [sg, inPlace, Lower.rendersInPlace, h1]; rfl)]
      exact .elem e _ sc items a b h1 h2 h3 (filter_shows S ns _ h4)
    | dyn e _ sc v t items a b h1 h2 h3 h4 h5 h6 h7 =>
      rw [List.filter_cons_of_pos (by simp [sg, inPlace, Lower.rendersInPlace, h1]; rfl)]
      exact .dyn e _ sc v t items a b h1 h2 h3 h4 h5 h6 (filter_shows S ns _ h7)
    | dynNone e _ sc v _ h1 h2 h3 h4 =>
      rw [List.filter_cons_of_pos (by simp [sg, inPlace, Lower.rendersInPlace, h1]; rfl)]
      exact .dynNone e _ sc v _ h1 h2 h3 (filter_shows S ns _ h4)
    | parts _ _ bs a b h1 h2 h3 h4 =>
      rw [List.filter_cons_of_pos (isBlk_sg _ h1)]; exact .parts n _ bs a b h1 h2 h3 (filter_shows S ns _ h4)

theorem sg_text {pc : Bool} {n : Node} (h : sg pc n = true) : isTextN n = false := by
  cases n <;> first | rfl | (simp [sg] at h)

theorem clean_filter (f : FCtx) (fns : Ns) (ns : List Node) :
    (cleanC cfg f fns ns).filter (sg cfg.preserveComments) = ns.filter (sg cfg.preserveComments) := by
  have key : ∀ l : List Node, (l.filter fun n => !isTextN n).filter (sg cfg.preserveComments) =
      l.filter (sg cfg.preserveComments) := by
    intro l
    rw [List.filter_filter]
    apply List.filter_congr
    intro n _
    cases h : sg cfg.preserveComments n with
    | false => rfl
    | true => simp [sg_text h]
  unfold cleanC
  rw [← key, cleanN_others, key]
  unfold step1N
  rw [List.filter_filter]
  apply List.filter_congr
  intro n _
  cases h : sg cfg.preserveComments n with
  | false => rfl
  | true =>
    cases n with
    | text t => simp [sg] at h
    | expressionTag t => simp [sg] at h
    | comment c => simpa [proj, sg] using h
    | _ => simp only [sg] at h; simp [proj, h]

/-- A fragment shows what it shows after white space processing. -/
theorem shows_clean {S : List (List Node)} {f : FCtx} {fns : Ns} {ns : List Node} {es : List (Entry V)}
    (h : Shows cfg S (cleanC cfg f fns ns) es) : Shows cfg S ns es := by
  have := filter_shows cfg S _ _ h
  rw [clean_filter] at this
  exact shows_filter cfg S ns es this

/-- The nodes that remain after white space processing. -/
theorem clean_mem {f : FCtx} {fns : Ns} {ns : List Node} {n : Node} (h : n ∈ cleanC cfg f fns ns) :
    isTextN n = true ∨ (n ∈ ns ∧ (isRun n = true ∨ sg cfg.preserveComments n = true)) := by
  by_cases ht : isTextN n = true
  · exact .inl ht
  · right
    have ht : isTextN n = false := by simpa using ht
    have hm : n ∈ (cleanC cfg f fns ns).filter fun n => !isTextN n := List.mem_filter.mpr ⟨h, by simp [ht]⟩
    unfold cleanC at hm
    rw [cleanN_others] at hm
    obtain ⟨hm, _⟩ := List.mem_filter.mp hm
    unfold step1N at hm
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hm
    refine ⟨hm, ?_⟩
    cases n with
    | text t => exact .inl rfl
    | expressionTag t => exact .inl rfl
    | comment c => exact .inr (by simpa [proj, sg] using hp)
    | _ =>
      right
      simp only [sg]
      simp only [proj] at hp
      split at hp
      · rename_i hh; split at hh <;> cases hh
      · cases hp
      · rename_i h1 h2
        cases hi : inPlace _ with
        | true => rfl
        | false => rw [hi] at h2; exact absurd rfl h2

/-! ## Scopes -/

/-- A fragment of the sources: every node in it, except the texts that white space processing changed,
    occurs in the sources. -/
def FragOK (S : List (List Node)) (ns : List Node) : Prop := ∀ n ∈ ns, isTextN n = false → InSrc S n

/-- The snippets of a binding have bodies of the sources. -/
inductive BindOK (S : List (List Node)) : EBind V → Prop where
  | val (v : V) : BindOK S (.val v)
  | snip (sid : Nat) (ps : Option Js) (body : List Node) (group : List SnippetBlock) (f : FCtx)
      (clo : List (String × EBind V)) : SnipBody S body → (∀ g ∈ group, InSrc S (.snippetBlock g)) →
      (∀ p ∈ clo, BindOK S p.2) → BindOK S (.snip sid ps body group f clo)

/-- The snippets of a scope have bodies of the sources. -/
def ScOK (S : List (List Node)) (sc : EScope V) : Prop := ∀ p ∈ sc, BindOK S p.2

theorem scOK_append {S : List (List Node)} {a b : EScope V} (ha : ScOK S a) (hb : ScOK S b) :
    ScOK S (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem scOK_vb {S : List (List Node)} (bs : List (String × V)) : ScOK S (vb bs) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact .val _

theorem scOK_group {S : List (List Node)} {f : FCtx} {clo : EScope V} (hc : ScOK S clo)
    {all gs : List SnippetBlock} (ha : ∀ g ∈ all, InSrc S (.snippetBlock g))
    (hg : ∀ g ∈ gs, InSrc S (.snippetBlock g)) : ScOK S (bindGroup f clo all gs) := by
  intro p hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  exact .snip _ _ _ _ _ _ (.inl ⟨b, hg b hb, rfl⟩) ha hc

theorem mem_snipsOf {b : SnippetBlock} : ∀ {ns : List Node}, b ∈ snipsOf ns → Node.snippetBlock b ∈ ns
  | [], h => by simp [snipsOf] at h
  | n :: ns, h => by
    cases n with
    | snippetBlock s =>
      simp only [snipsOf, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_snipsOf h)
    | _ => simp only [snipsOf] at h; exact List.mem_cons_of_mem _ (mem_snipsOf h)

theorem snips_src {S : List (List Node)} {ns : List Node} (h : FragOK S ns) :
    ∀ g ∈ snipsOf ns, InSrc S (.snippetBlock g) := fun _ hg => h _ (mem_snipsOf hg) rfl

theorem child_ok {S : List (List Node)} {n : Node} {b : List Node} (h : InSrc S n) (hc : ChildFrag n b) :
    FragOK S b := by
  obtain ⟨r, hr, hd⟩ := h
  exact fun m hm _ => ⟨r, hr, deep_trans hd hc (.mem hm)⟩

theorem fragOK_nil {S : List (List Node)} : FragOK S [] := fun _ h => by simp at h

theorem implicit_ok {S : List (List Node)} {e : Element} (h : InSrc S (.element e)) :
    FragOK S (implicitChildren e) := by
  intro n hn ht
  have : n ∈ e.children := by
    unfold implicitChildren at hn
    simp only at hn
    split at hn
    · simp at hn
    · exact (List.mem_filter.mp hn).1
  exact child_ok h (.element e) n this ht

theorem snipBody_ok {S : List (List Node)} {b : List Node} (h : SnipBody S b) : FragOK S b := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨e, he, _, rfl⟩
  · exact child_ok hs (.snippetBody s)
  · exact implicit_ok he

theorem lookup_mem {α : Type} {k : String} {v : α} : ∀ {l : List (String × α)}, l.lookup k = some v →
    ∃ k', (k', v) ∈ l
  | [], h => by simp at h
  | (k', v') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k', List.mem_cons_self⟩
    · obtain ⟨k'', h⟩ := lookup_mem h; exact ⟨k'', List.mem_cons_of_mem _ h⟩

theorem partBody_ok {root : List Node} {n : Node} {b : List Node} (h : InSrc (sources cfg root) n)
    (hb : PartBody cfg (sources cfg root) n b) : FragOK (sources cfg root) b := by
  cases hb with
  | ifThen b br hbr => exact child_ok h (.ifBranch b br hbr)
  | ifElse b =>
    cases ha : b.alternate with
    | none => exact fragOK_nil
    | some a => exact child_ok h (.ifElse b a ha)
  | eachBody b => exact child_ok h (.eachBody b)
  | eachElse b =>
    cases ha : b.fallback with
    | none => exact fragOK_nil
    | some a => exact child_ok h (.eachElse b a ha)
  | key b => exact child_ok h (.keyBody b)
  | pending b =>
    cases ha : b.pending with
    | none => exact fragOK_nil
    | some a => exact child_ok h (.pending b a ha)
  | then_ b c hc => exact child_ok h (.thenBody b c hc)
  | catch_ b c hc => exact child_ok h (.catchBody b c hc)
  | render t b hs => exact snipBody_ok hs
  | comp e c _ hl =>
    obtain ⟨k, hm⟩ := lookup_mem hl
    exact fun m hm' _ => ⟨c.body, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm, rfl⟩), .mem hm'⟩
  | boundary e _ => exact child_ok h (.element e)

theorem constScope_ok {S : List (List Node)} : ∀ (ns : List Node) (sc sc' : EScope V), ScOK S sc →
    constScope cfg sc ns = .ok sc' → ScOK S sc'
  | [], sc, sc', h, he => by cases E.pure_ok he; exact h
  | n :: ns, sc, sc', h, he => by
    cases n with
    | constTag t =>
      obtain ⟨v, _, he⟩ := E.bind_ok he
      obtain ⟨bs, _, he⟩ := E.bind_ok he
      exact constScope_ok ns _ _ (scOK_append (scOK_vb bs) h) he
    | declarationTag t => cases he
    | _ => exact constScope_ok ns _ _ h he

theorem fragSc_ok {S : List (List Node)} {f : FCtx} {sc sc' : EScope V} {ns : List Node} (hn : FragOK S ns)
    (h : ScOK S sc) (he : fragSc cfg f sc ns = .ok sc') : ScOK S sc' := by
  obtain ⟨sc1, h1, he⟩ := E.bind_ok he
  cases E.pure_ok he
  have := constScope_ok cfg ns sc sc1 h h1
  exact scOK_append (scOK_group this (snips_src hn) (snips_src hn)) this

theorem eachScopes_ok {S : List (List Node)} {sc : EScope V} (b : EachBlock) (h : ScOK S sc) :
    ∀ (xs : List V) (i : Nat) (scs : List (EScope V)), eachScopes cfg sc b xs i = .ok scs →
      ∀ s ∈ scs, ScOK S s
  | [], i, scs, he => by cases E.pure_ok he; simp
  | x :: xs, i, scs, he => by
    obtain ⟨bs, _, he⟩ := E.bind_ok he
    obtain ⟨r, hr, he⟩ := E.bind_ok he
    cases E.pure_ok he
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · refine scOK_append (scOK_append (scOK_vb bs) ?_) h
      unfold idxBind
      split
      · intro p hp; simp at hp
      · intro p hp; simp at hp; subst hp; exact .val _
    · exact eachScopes_ok b h xs _ r hr s hs

theorem selBranch_ok (sc : EScope V) (alt : List Node) : ∀ (bs : List IfBranch) (i : Nat) (r : Nat × List Node),
    selBranch cfg sc alt bs i = .ok r → r.2 = alt ∨ ∃ br ∈ bs, r.2 = br.body
  | [], i, r, he => by cases E.pure_ok he; exact .inl rfl
  | b :: bs, i, r, he => by
    obtain ⟨v, _, he⟩ := E.bind_ok he
    split at he
    · cases E.pure_ok he; exact .inr ⟨b, List.mem_cons_self, rfl⟩
    · rcases selBranch_ok sc alt bs _ r he with h | ⟨br, hb, h⟩
      · exact .inl h
      · exact .inr ⟨br, List.mem_cons_of_mem _ hb, h⟩

theorem propDflt_ok {S : List (List Node)} {d : Option Js} {b : EBind V} (h : propDflt cfg d = .ok b) :
    BindOK S b := by
  unfold propDflt at h
  split at h
  · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; exact .val _
  · cases E.pure_ok h; exact .val _

theorem propBind_ok {S : List (List Node)} {vs : List (String × V)} {sn : EScope V} (hn : ScOK S sn)
    {n : String} {d : Option Js} {b : EBind V} (h : propBind cfg vs sn n d = .ok b) : BindOK S b := by
  unfold propBind at h
  split at h
  · split at h
    · exact propDflt_ok cfg h
    · cases E.pure_ok h; exact .val _
  · split at h
    · rename_i hl
      cases E.pure_ok h
      obtain ⟨k, hm⟩ := lookup_mem hl
      exact hn _ hm
    · exact propDflt_ok cfg h

theorem compScope_ok {S : List (List Node)} (vs : List (String × V)) {sn : EScope V} (hn : ScOK S sn) :
    ∀ (ps : List (String × Option Js)) (s : EScope V), compScope cfg vs sn ps = .ok s → ScOK S s
  | [], s, he => by cases E.pure_ok he; intro p hp; simp at hp
  | (n, d) :: ps, s, he => by
    simp only [compScope] at he
    obtain ⟨b, hb, he⟩ := E.bind_ok he
    obtain ⟨r, hr, he⟩ := E.bind_ok he
    cases E.pure_ok he
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact propBind_ok cfg hn hb
    · exact compScope_ok vs hn ps r hr p hp

theorem compSnips_ok {S : List (List Node)} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element}
    (hn : InSrc S (.element e)) (hf : e.form = .component) (h : ScOK S sc) : ScOK S (compSnips f fns sc e) := by
  have hg : ∀ g ∈ snipsOf e.children, InSrc S (.snippetBlock g) := snips_src (child_ok hn (.element e))
  refine scOK_append (scOK_group h hg hg) ?_
  split
  · intro p hp; simp at hp
  · intro p hp
    simp only [List.mem_singleton] at hp; subst hp
    exact .snip _ _ _ _ _ _ (.inr ⟨e, hn, hf, rfl⟩) hg h

/-! ## The parts of blocks -/

/-- The parts of a block are fragments of the block, in scopes with snippets of the sources. -/
theorem plan_ok {root : List Node} {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} {ps : List (Part V)}
    (hn : InSrc (sources cfg root) n) (h : ScOK (sources cfg root) sc) (he : plan cfg f fns sc n = .ok ps) :
    isBlk n = true ∧ ∀ q ∈ ps, PartBody cfg (sources cfg root) n q.body ∧ ScOK (sources cfg root) q.sc := by
  cases n with
  | ifBlock b =>
    obtain ⟨r, h1, he⟩ := E.bind_ok he
    cases E.pure_ok he
    refine ⟨rfl, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; subst hq
    refine ⟨?_, h⟩
    rcases selBranch_ok cfg sc _ _ _ _ h1 with h | ⟨br, hb, h⟩
    · simp only [h]; exact .ifElse b
    · simp only [h]; exact .ifThen b br hb
  | eachBlock b =>
    obtain ⟨v, _, he⟩ := E.bind_ok he
    obtain ⟨xs, _, he⟩ := E.bind_ok he
    split at he
    · cases E.pure_ok he
      refine ⟨rfl, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨.eachElse b, h⟩
    · obtain ⟨scs, h1, he⟩ := E.bind_ok he
      obtain ⟨ks, _, he⟩ := E.bind_ok he
      split at he
      · cases he
      · cases E.pure_ok he
        refine ⟨rfl, fun q hq => ?_⟩
        obtain ⟨⟨k, s⟩, hz, rfl⟩ := List.mem_map.mp hq
        exact ⟨.eachBody b, eachScopes_ok cfg b h xs 0 scs h1 s (List.of_mem_zip hz).2⟩
  | keyBlock b =>
    obtain ⟨v, _, he⟩ := E.bind_ok he
    cases E.pure_ok he
    refine ⟨rfl, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨.key b, h⟩
  | awaitBlock b =>
    refine ⟨rfl, ?_⟩
    obtain ⟨v, _, he⟩ := E.bind_ok he
    obtain ⟨st, _, he⟩ := E.bind_ok he
    split at he
    · cases E.pure_ok he
      intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨.pending b, h⟩
    · split at he
      · rename_i c hc
        obtain ⟨bs, _, he⟩ := E.bind_ok he
        cases E.pure_ok he
        intro q hq
        simp only [List.mem_singleton] at hq; subst hq
        exact ⟨.then_ b c hc, scOK_append (scOK_vb bs) h⟩
      · cases E.pure_ok he; intro q hq; simp at hq
    · split at he
      · rename_i c hc
        obtain ⟨bs, _, he⟩ := E.bind_ok he
        cases E.pure_ok he
        intro q hq
        simp only [List.mem_singleton] at hq; subst hq
        exact ⟨.catch_ b c hc, scOK_append (scOK_vb bs) h⟩
      · cases he
  | renderTag t =>
    refine ⟨rfl, ?_⟩
    simp only [plan] at he
    split at he
    · cases he
    · split at he
      · rename_i sid ps' body group sf clo hl
        obtain ⟨k, hm⟩ := lookup_mem hl
        obtain ⟨vs, _, he⟩ := E.bind_ok he
        obtain ⟨bs, _, he⟩ := E.bind_ok he
        cases E.pure_ok he
        intro q hq
        simp only [List.mem_singleton] at hq; subst hq
        cases h _ hm with
        | snip _ _ _ _ _ _ h1 h2 h3 =>
          exact ⟨.render t body h1, scOK_append (scOK_vb bs) (scOK_append (scOK_group h3 h2 h2) h3)⟩
      · split at he
        · cases E.pure_ok he; intro q hq; simp at hq
        · cases he
      · cases he
  | element e =>
    simp only [plan] at he
    split at he
    · rename_i hf
      refine ⟨by simp only [isBlk, hf]; rfl, ?_⟩
      split at he
      · cases he
      · rename_i c hl
        obtain ⟨vs, _, he⟩ := E.bind_ok he
        obtain ⟨s, h1, he⟩ := E.bind_ok he
        cases E.pure_ok he
        intro q hq
        simp only [List.mem_singleton] at hq; subst hq
        exact ⟨.comp e c hf hl, compScope_ok cfg vs (compSnips_ok hn hf h) _ _ h1⟩
    · rename_i hf
      cases E.pure_ok he
      refine ⟨by simp only [isBlk, hf]; rfl, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨.boundary e hf, h⟩
    · cases he
  | _ => cases he

/-! ## The entries of the trees -/

section entries
variable {P : Type}

theorem entL_append (a b : List (T V P)) : entL (a ++ b) = entL a ++ entL b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [entL, ih]

theorem entT_pre (k : KS V) (t : T V P) : entT (T.pre k t) = entT t := by cases t <;> rfl

theorem entL_pre (k : KS V) (a : List (T V P)) : entL (a.map (T.pre k)) = entL a := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [entL, ih, entT_pre]

end entries

theorem shows_dropRun {S : List (List Node)} : ∀ {l : List Node} {es : List (Entry V)},
    Shows cfg S (l.dropWhile isRun) es → Shows cfg S l es
  | [], _, h => h
  | n :: l, es, h => by
    by_cases hn : isRun n = true
    · rw [List.dropWhile_cons_of_pos hn] at h
      refine .skip n l es ?_ (shows_dropRun h)
      cases n <;> first | rfl | (simp [isRun] at hn)
    · rw [List.dropWhile_cons_of_neg hn] at h; exact h

/-- The node list that `evRuns` gets: nodes of the sources, texts, and only nodes that render. -/
def RunOK (S : List (List Node)) (ns : List Node) : Prop :=
  FragOK S ns ∧ ∀ n ∈ ns, isRun n = true ∨ sg cfg.preserveComments n = true

theorem parts_shows {S : List (List Node)} (ev : Part V → R V (List (T V Unit))) :
    ∀ (qs : List (Part V)) (ts : List (T V Unit)),
      (∀ q ∈ qs, ∀ t, ev q = .ok t → Shows cfg S q.body (entL t)) → evParts ev qs = .ok ts →
      ShowsL cfg S (qs.map (·.body)) (entL ts)
  | [], ts, _, he => by cases E.pure_ok he; exact .nil
  | q :: qs, ts, h, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    rw [entL_append, entL_pre]
    exact .cons _ _ _ _ (h q List.mem_cons_self a h1)
      (parts_shows ev qs b (fun q hq => h q (List.mem_cons_of_mem _ hq)) h2)

theorem ev_all (root : List Node) : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), FragOK (sources cfg root) q.body → ScOK (sources cfg root) q.sc →
      evFrag cfg n q = .ok ts → Shows cfg (sources cfg root) q.body (entL ts)) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      RunOK cfg (sources cfg root) ns → ScOK (sources cfg root) sc → evRuns cfg n f fns sc i ns = .ok ts →
      Shows cfg (sources cfg root) ns (entL ts)) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (ts : List (T V Unit)),
      InSrc (sources cfg root) nd → sg cfg.preserveComments nd = true → ScOK (sources cfg root) sc →
      evNode cfg n f fns sc nd = .ok ts →
      ∀ (ns : List Node) (es : List (Entry V)), Shows cfg (sources cfg root) ns es →
        Shows cfg (sources cfg root) (nd :: ns) (entL ts ++ es)
  | 0 => by
    refine ⟨fun q ts _ _ h => ?_, fun f fns sc i ns ts _ _ h => ?_, fun f fns sc nd ts _ _ _ h => ?_⟩ <;> cases h
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := ev_all root n
    refine ⟨fun q ts hq hs he => ?_, fun f fns sc i ns ts hr hs he => ?_, fun f fns sc nd ts hn hg hs he ns es hrest => ?_⟩
    · simp only [evFrag] at he
      obtain ⟨sc, h1, he⟩ := E.bind_ok he
      refine shows_clean cfg (ihR _ _ _ _ _ _ ⟨fun m hm ht => ?_, fun m hm => ?_⟩ (fragSc_ok cfg hq hs h1) he)
      · rcases clean_mem cfg hm with h | ⟨h, _⟩
        · rw [ht] at h; cases h
        · exact hq m h ht
      · rcases clean_mem cfg hm with h | ⟨_, h⟩
        · cases m <;> first | exact .inl rfl | (simp [isTextN] at h)
        · exact h
    · cases ns with
      | nil => cases E.pure_ok he; exact .nil
      | cons nd rest =>
        simp only [evRuns] at he
        split at he
        · obtain ⟨s, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h1, he⟩ := E.bind_ok he
          cases E.pure_ok he
          have hsub : ∀ m ∈ (nd :: rest).dropWhile isRun, m ∈ nd :: rest := fun m hm =>
            (List.dropWhile_sublist _).subset hm
          have := ihR _ _ _ _ _ _ ⟨fun m hm => hr.1 m (hsub m hm), fun m hm => hr.2 m (hsub m hm)⟩ hs h1
          simpa [entL, entT] using shows_dropRun cfg this
        · rename_i hrun
          obtain ⟨a, h1, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          have hg : sg cfg.preserveComments nd = true := (hr.2 nd List.mem_cons_self).resolve_left hrun
          rw [entL_append, entL_pre]
          exact ihN _ _ _ _ _ (hr.1 nd List.mem_cons_self (sg_text hg)) hg hs h1 _ _
            (ihR _ _ _ _ _ _ ⟨fun m hm => hr.1 m (List.mem_cons_of_mem _ hm),
              fun m hm => hr.2 m (List.mem_cons_of_mem _ hm)⟩ hs h2)
    · have hparts : ∀ (ps : List (Part V)) (ts : List (T V Unit)), plan cfg f fns sc nd = .ok ps →
          evParts (evFrag cfg n) ps = .ok ts →
          Shows cfg (sources cfg root) (nd :: ns) (entL (ts ++ [marker cfg]) ++ es) := by
        intro ps ts h1 h2
        obtain ⟨hb, hq⟩ := plan_ok cfg hn hs h1
        have := parts_shows cfg (S := sources cfg root) (evFrag cfg n) ps ts
          (fun q hm t ht => ihF q t (partBody_ok cfg hn (hq q hm).1) (hq q hm).2 ht) h2
        rw [entL_append]
        simp only [marker, entL, entT, ite_true, List.append_nil]
        refine .parts nd ns _ _ es hb (fun x hx => ?_) this hrest
        obtain ⟨q, hm, rfl⟩ := List.mem_map.mp hx
        exact (hq q hm).1
      simp only [evNode] at he
      split at he
      · rename_i c
        cases E.pure_ok he
        exact .comment c ns es hg hrest
      · rename_i e
        have hkids := child_ok hn (.element e)
        split at he
        · rename_i hf
          obtain ⟨items, h1, he⟩ := E.bind_ok he
          obtain ⟨kids, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          simpa [entL, entT] using Shows.elem e ns sc items (entL kids) es hf h1 (ihF _ _ hkids hs h2) hrest
        · rename_i hf
          obtain ⟨v, h1, he⟩ := E.bind_ok he
          split at he
          · rename_i hv
            split at he
            · cases he
            · rename_i t ht
              obtain ⟨items, h2, he⟩ := E.bind_ok he
              obtain ⟨kids, h3, he⟩ := E.bind_ok he
              cases E.pure_ok he
              simpa [entL, entT, marker] using
                Shows.dyn e ns sc v t items (entL kids) es hf h1 hv ht h2 (ihF _ _ hkids hs h3) hrest
          · rename_i hv
            cases E.pure_ok he
            simpa [entL, entT, marker] using
              Shows.dynNone e ns sc v es hf h1 (by simpa using hv) hrest
        · obtain ⟨ps, h1, he⟩ := E.bind_ok he
          obtain ⟨ts', h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact hparts ps ts' h1 h2
      · obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨ts', h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        exact hparts ps ts' h1 h2

/-- **The tree of a component shows its markup** (renderer.tree.elements, renderer.tree.comments,
    renderer.construct.svelte-element): in every scope of values, for every template and oracle. -/
theorem ev_shows (n : Nat) (root : List Node) (sc : EScope V) (ts : List (T V Unit))
    (hs : ∀ p ∈ sc, ∃ v, p.2 = .val v) (he : evRoot cfg n root sc = .ok ts) :
    Shows cfg (sources cfg root) root (entL ts) :=
  (ev_all cfg root n).1 ⟨.br 0, {}, .rootLike, sc, root⟩ ts
    (fun m hm _ => ⟨root, List.mem_cons_self, .mem hm⟩)
    (fun p hp => by obtain ⟨v, h⟩ := hs p hp; rw [h]; exact .val v) he

/-! ## The items have distinct names -/

theorem merge_keyed (l : List (String × V)) : Keyed (merge l) := SvelteRender.Unify.Spread.keyed_merge l

theorem elemItems_keyed {dyn : Bool} {sc : EScope V} {its : List AttrItem} {items : List (String × V)}
    (h : elemItems cfg dyn sc its = .ok items) : Keyed items := by
  unfold elemItems at h
  obtain ⟨raw, _, h⟩ := E.bind_ok h
  obtain ⟨sp, _, h⟩ := E.bind_ok h
  obtain ⟨c, _, h⟩ := E.bind_ok h
  obtain ⟨s, _, h⟩ := E.bind_ok h
  have h := E.pure_ok h
  subst h
  split
  · have hk := merge_keyed (raw ++ (c ++ s))
    unfold Keyed at hk ⊢
    rw [List.map_map]
    have : (((·.1) : String × V → String) ∘ fixAuto cfg) = (·.1) := by
      funext p; simp only [Function.comp, fixAuto]; split <;> rfl
    rw [this]
    exact hk.sublist (List.filter_sublist.map _)
  · exact merge_keyed _

mutual
theorem shows_keyed {S : List (List Node)} : ∀ {ns : List Node} {es : List (Entry V)}, Shows cfg S ns es →
    ∀ n as, Entry.elem n as ∈ es → Keyed as
  | _, _, .nil, n, as, h => by simp at h
  | _, _, .skip _ _ _ _ h1, n, as, h => shows_keyed h1 n as h
  | _, _, .comment _ _ _ _ h1, n, as, h => by simp at h; exact shows_keyed h1 n as h
  | _, _, .elem _ _ _ _ _ _ _ hi h1 h2, n, as, h => by
    simp only [List.mem_cons, Entry.elem.injEq, List.mem_append] at h
    rcases h with ⟨_, rfl⟩ | h | h
    · exact elemItems_keyed cfg hi
    · exact shows_keyed h1 n as h
    · exact shows_keyed h2 n as h
  | _, _, .dyn _ _ _ _ _ _ _ _ _ _ _ _ hi h1 h2, n, as, h => by
    simp only [List.mem_cons, Entry.elem.injEq, List.mem_append] at h
    rcases h with ⟨_, rfl⟩ | h | h
    · exact elemItems_keyed cfg hi
    · exact shows_keyed h1 n as h
    · exact shows_keyed h2 n as h
  | _, _, .dynNone _ _ _ _ _ _ _ _ h1, n, as, h => shows_keyed h1 n as h
  | _, _, .parts _ _ _ _ _ _ _ h1 h2, n, as, h => by
    rcases List.mem_append.mp h with h | h
    · exact showsL_keyed h1 n as h
    · exact shows_keyed h2 n as h
theorem showsL_keyed {S : List (List Node)} : ∀ {bs : List (List Node)} {es : List (Entry V)}, ShowsL cfg S bs es →
    ∀ n as, Entry.elem n as ∈ es → Keyed as
  | _, _, .nil, n, as, h => by simp at h
  | _, _, .cons _ _ _ _ h1 h2, n, as, h => by
    rcases List.mem_append.mp h with h | h
    · exact shows_keyed h1 n as h
    · exact showsL_keyed h2 n as h
end

mutual
theorem wfT_iff {P : Type} : ∀ (t : T V P), (∀ n as, Entry.elem n as ∈ entT t → Keyed as) → Wf t
  | .text _ _ _, _ => trivial
  | .comment _ _ _ _, _ => trivial
  | .elem _ _ n as cs, h =>
    ⟨h n as (by simp [entT]), wfL_iff cs fun n' as' hm => h n' as' (by simp [entT, hm])⟩
theorem wfL_iff {P : Type} : ∀ (ts : List (T V P)), (∀ n as, Entry.elem n as ∈ entL ts → Keyed as) → WfL ts
  | [], _ => trivial
  | t :: ts, h =>
    ⟨wfT_iff t fun n as hm => h n as (by simp [entL, hm]), wfL_iff ts fun n as hm => h n as (by simp [entL, hm])⟩
end

/-- The items of every element of the tree of a component have distinct names. -/
theorem ev_keyed (n : Nat) (root : List Node) (sc : EScope V) (ts : List (T V Unit))
    (hs : ∀ p ∈ sc, ∃ v, p.2 = .val v) (he : evRoot cfg n root sc = .ok ts) : WfL ts :=
  wfL_iff ts (shows_keyed cfg (ev_shows cfg n root sc ts hs he))

/-! ## The nodes of a fragment have distinct keys -/

/-- SameValueZero is an equivalence on keys (ECMA-262 SameValueZero). -/
structure KeyLaw : Prop where
  symm : ∀ a b, cfg.C.sameValueZero a b = true → cfg.C.sameValueZero b a = true
  trans : ∀ a b c, cfg.C.sameValueZero a b = true → cfg.C.sameValueZero b c = true →
    cfg.C.sameValueZero a c = true

/-- Equality of key steps, except that all tags of `svelte:element` are equal: whether two steps are the
    same place of the template. -/
def ksPl : KS V → KS V → Bool
  | .tag _, .tag _ => true
  | a, b => ksEq cfg a b

/-- `ksPl` step by step: two nodes at the same place, whatever the tags of `svelte:element` are. -/
def samePl : List (KS V) → List (KS V) → Bool
  | [], [] => true
  | a :: as, b :: bs => ksPl cfg a b && samePl as bs
  | _, _ => false

theorem ks_pl {a b : KS V} (h : ksEq cfg a b = true) : ksPl cfg a b = true := by
  cases a <;> cases b <;> simp_all [ksPl, ksEq]

theorem key_pl : ∀ {a b : List (KS V)}, keyEq cfg a b = true → samePl cfg a b = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [keyEq, samePl, Bool.and_eq_true] at h ⊢
    exact ⟨ks_pl cfg h.1, key_pl h.2⟩
  | [], _ :: _, h => by simp [keyEq] at h
  | _ :: _, [], h => by simp [keyEq] at h

theorem ks_symm (L : KeyLaw cfg) (a b : KS V) (h : ksPl cfg a b = true) : ksPl cfg b a = true := by
  cases a <;> cases b <;> simp_all [ksPl, ksEq]
  exact L.symm _ _ h

theorem ks_trans (L : KeyLaw cfg) (a b c : KS V) (h : ksPl cfg a b = true) (h' : ksPl cfg b c = true) :
    ksPl cfg a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [ksPl, ksEq]
  exact L.trans _ _ _ h h'

theorem key_symm (L : KeyLaw cfg) : ∀ (a b : List (KS V)), samePl cfg a b = true → samePl cfg b a = true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [samePl, Bool.and_eq_true] at h ⊢
    exact ⟨ks_symm cfg L _ _ h.1, key_symm L _ _ h.2⟩
  | [], _ :: _, h => by simp [samePl] at h
  | _ :: _, [], h => by simp [samePl] at h

theorem key_trans (L : KeyLaw cfg) : ∀ (a b c : List (KS V)), samePl cfg a b = true → samePl cfg b c = true →
    samePl cfg a c = true
  | [], [], c, _, h => h
  | a :: as, b :: bs, [], _, h => by simp [samePl] at h
  | a :: as, b :: bs, c :: cs, h, h' => by
    simp only [samePl, Bool.and_eq_true] at h h' ⊢
    exact ⟨ks_trans cfg L _ _ _ h.1 h'.1, key_trans L _ _ _ h.2 h'.2⟩
  | [], _ :: _, _, h, _ => by simp [samePl] at h
  | _ :: _, [], _, h, _ => by simp [samePl] at h

/-- Two nodes are at different places. -/
def Apart {P : Type} (a b : T V P) : Prop := samePl cfg a.keyOf b.keyOf = false

mutual
/-- The children of every element of a tree are at different places. -/
def SepT {P : Type} : T V P → Prop
  | .elem _ _ _ _ cs => cs.Pairwise (Apart cfg) ∧ SepL cs
  | _ => True
/-- `SepT` for a list. -/
def SepL {P : Type} : List (T V P) → Prop
  | [] => True
  | t :: ts => SepT t ∧ SepL ts
end

theorem sepL_append {P : Type} (a b : List (T V P)) : SepL cfg (a ++ b) ↔ SepL cfg a ∧ SepL cfg b := by
  induction a with
  | nil => simp [SepL]
  | cons t a ih => simp [SepL, ih, and_assoc]

theorem sepL_pre {P : Type} (k : KS V) (a : List (T V P)) : SepL cfg (a.map (T.pre k)) ↔ SepL cfg a := by
  induction a with
  | nil => simp [SepL]
  | cons t a ih =>
    have : SepT cfg (T.pre k t) ↔ SepT cfg t := by cases t <;> exact Iff.rfl
    simp [SepL, ih, this]

theorem keyOf_pre {P : Type} (k : KS V) (t : T V P) : (T.pre k t).keyOf = k :: t.keyOf := by cases t <;> rfl

theorem pair_pre {P : Type} (k : KS V) {a : List (T V P)} (h : a.Pairwise (Apart cfg)) :
    (a.map (T.pre k)).Pairwise (Apart cfg) := by
  rw [List.pairwise_map]
  refine h.imp fun {x y} hxy => ?_
  simp only [Apart, keyOf_pre, samePl] at hxy ⊢
  rw [hxy, Bool.and_false]

/-- The keys of a list start with one of the steps `ks`. -/
def Starts {P : Type} (q : KS V → Prop) (ts : List (T V P)) : Prop := ∀ t ∈ ts, ∃ k r, t.keyOf = k :: r ∧ q k

theorem starts_pre {P : Type} (k : KS V) (q : KS V → Prop) (hq : q k) (a : List (T V P)) :
    Starts q (a.map (T.pre k)) := by
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact ⟨k, _, keyOf_pre k u, hq⟩

theorem parts_sep (ev : Part V → R V (List (T V Unit))) : ∀ (qs : List (Part V)) (ts : List (T V Unit)),
    (∀ q ∈ qs, ∀ t, ev q = .ok t → t.Pairwise (Apart cfg) ∧ SepL cfg t) →
    qs.Pairwise (fun a b => ksPl cfg a.key b.key = false) → evParts ev qs = .ok ts →
    ts.Pairwise (Apart cfg) ∧ SepL cfg ts ∧ Starts (fun k => ∃ q ∈ qs, q.key = k) ts
  | [], ts, _, _, he => by cases E.pure_ok he; exact ⟨.nil, trivial, fun t ht => by simp at ht⟩
  | q :: qs, ts, h, hp, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    obtain ⟨ha1, ha2⟩ := h q List.mem_cons_self a h1
    rw [List.pairwise_cons] at hp
    obtain ⟨hb1, hb2, hb3⟩ := parts_sep ev qs b (fun q hq => h q (List.mem_cons_of_mem _ hq)) hp.2 h2
    refine ⟨?_, (sepL_append cfg _ _).mpr ⟨(sepL_pre cfg _ _).mpr ha2, hb2⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨pair_pre cfg _ ha1, hb1, fun x hx y hy => ?_⟩
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, r, hk, q', hq', rfl⟩ := hb3 y hy
      simp only [Apart, keyOf_pre, hk, samePl]
      rw [hp.1 q' hq', Bool.false_and]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact starts_pre q.key _ ⟨q, List.mem_cons_self, rfl⟩ a t ht
      · obtain ⟨k, r, hk, q', hq', e⟩ := hb3 t ht
        exact ⟨k, r, hk, q', List.mem_cons_of_mem _ hq', e⟩

theorem dup_pair : ∀ (ks : List (KS V)), dupKs cfg ks = false → ks.Pairwise fun a b => ksEq cfg a b = false
  | [], _ => .nil
  | k :: ks, h => by
    simp only [dupKs, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, dup_pair ks h.2⟩

theorem zip_pair {β : Type} (r : KS V → KS V → Prop) : ∀ (ks : List (KS V)) (l : List β), ks.Pairwise r →
    (ks.zip l).Pairwise fun a b => r a.1 b.1
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | k :: ks, x :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [List.zip_cons_cons, List.pairwise_cons]
    exact ⟨fun p hp => h.1 _ (List.of_mem_zip hp).1, zip_pair r ks l h.2⟩

theorem itemKs_pl {key : Option Js} {s : EScope V} {i : Nat} {k : KS V} (h : itemKs cfg key s i = .ok k) (b : KS V) :
    ksPl cfg k b = ksEq cfg k b := by
  unfold itemKs at h
  split at h
  · obtain ⟨v, _, h⟩ := E.bind_ok h; cases E.pure_ok h; rfl
  · cases E.pure_ok h; rfl

theorem eachKs_pl {key : Option Js} : ∀ (ss : List (EScope V)) (i : Nat) (ks : List (KS V)), eachKs cfg key ss i = .ok ks →
    ∀ k ∈ ks, ∀ b, ksPl cfg k b = ksEq cfg k b
  | [], i, ks, h => by cases E.pure_ok h; simp
  | s :: ss, i, ks, h => by
    obtain ⟨k, h1, h⟩ := E.bind_ok h
    obtain ⟨r, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact itemKs_pl cfg h1
    · exact eachKs_pl ss _ r h2 x hx

theorem plan_sep {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} {ps : List (Part V)}
    (he : plan cfg f fns sc n = .ok ps) : ps.Pairwise fun a b => ksPl cfg a.key b.key = false := by
  have one : ∀ q : Part V, [q].Pairwise fun a b => ksPl cfg a.key b.key = false :=
    fun q => List.pairwise_singleton _ q
  cases n with
  | ifBlock b => obtain ⟨r, _, he⟩ := E.bind_ok he; cases E.pure_ok he; exact one _
  | eachBlock b =>
    obtain ⟨v, _, he⟩ := E.bind_ok he
    obtain ⟨xs, _, he⟩ := E.bind_ok he
    split at he
    · cases E.pure_ok he; exact one _
    · obtain ⟨scs, h1, he⟩ := E.bind_ok he
      obtain ⟨ks, hks, he⟩ := E.bind_ok he
      split at he
      · cases he
      · rename_i hd
        cases E.pure_ok he
        rw [List.pairwise_map]
        exact zip_pair (fun a b => ksPl cfg a b = false) ks scs
          ((dup_pair cfg ks (by simpa using hd)).imp_of_mem fun ha _ h => by rw [eachKs_pl cfg scs 0 ks hks _ ha]; exact h)
  | keyBlock b => obtain ⟨v, _, he⟩ := E.bind_ok he; cases E.pure_ok he; exact one _
  | awaitBlock b =>
    obtain ⟨v, _, he⟩ := E.bind_ok he
    obtain ⟨st, _, he⟩ := E.bind_ok he
    split at he
    · cases E.pure_ok he; exact one _
    · split at he
      · obtain ⟨bs, _, he⟩ := E.bind_ok he; cases E.pure_ok he; exact one _
      · cases E.pure_ok he; exact .nil
    · split at he
      · obtain ⟨bs, _, he⟩ := E.bind_ok he; cases E.pure_ok he; exact one _
      · cases he
  | renderTag t =>
    simp only [plan] at he
    split at he
    · cases he
    · split at he
      · obtain ⟨vs, _, he⟩ := E.bind_ok he
        obtain ⟨bs, _, he⟩ := E.bind_ok he
        cases E.pure_ok he; exact one _
      · split at he
        · cases E.pure_ok he; exact .nil
        · cases he
      · cases he
  | element e =>
    simp only [plan] at he
    split at he
    · split at he
      · cases he
      · obtain ⟨vs, _, he⟩ := E.bind_ok he
        obtain ⟨s, _, he⟩ := E.bind_ok he
        cases E.pure_ok he; exact one _
    · cases E.pure_ok he; exact one _
    · cases he
  | _ => cases he

theorem ev_sep_all : ∀ n : Nat,
    (∀ (q : Part V) (ts : List (T V Unit)), evFrag cfg n q = .ok ts → ts.Pairwise (Apart cfg) ∧ SepL cfg ts) ∧
    (∀ (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      evRuns cfg n f fns sc i ns = .ok ts → ts.Pairwise (Apart cfg) ∧ SepL cfg ts ∧
        Starts (fun k => ∃ j, i ≤ j ∧ k = .pos j) ts) ∧
    ∀ (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (ts : List (T V Unit)),
      evNode cfg n f fns sc nd = .ok ts → ts.Pairwise (Apart cfg) ∧ SepL cfg ts
  | 0 => by refine ⟨fun q ts h => ?_, fun f fns sc i ns ts h => ?_, fun f fns sc nd ts h => ?_⟩ <;> cases h
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := ev_sep_all n
    have hnil : ∀ {x : List (KS V)} {k : KS V}, samePl cfg (k :: x) [] = false := rfl
    refine ⟨fun q ts he => ?_, fun f fns sc i ns ts he => ?_, fun f fns sc nd ts he => ?_⟩
    · simp only [evFrag] at he
      obtain ⟨sc, _, he⟩ := E.bind_ok he
      exact ⟨(ihR _ _ _ _ _ _ he).1, (ihR _ _ _ _ _ _ he).2.1⟩
    · cases ns with
      | nil => cases E.pure_ok he; exact ⟨.nil, trivial, fun t ht => by simp at ht⟩
      | cons nd rest =>
        have join : ∀ (a : List (T V Unit)) (tl : List (T V Unit)), a.Pairwise (Apart cfg) → SepL cfg a →
            (tl.Pairwise (Apart cfg) ∧ SepL cfg tl ∧ Starts (fun k => ∃ j, i + 1 ≤ j ∧ k = .pos j) tl) →
            (a.map (T.pre (.pos i)) ++ tl).Pairwise (Apart cfg) ∧ SepL cfg (a.map (T.pre (.pos i)) ++ tl) ∧
              Starts (fun k => ∃ j, i ≤ j ∧ k = .pos j) (a.map (T.pre (.pos i)) ++ tl) := by
          intro a tl h1 h2 ⟨h3, h4, h5⟩
          refine ⟨?_, (sepL_append cfg _ _).mpr ⟨(sepL_pre cfg _ _).mpr h2, h4⟩, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨pair_pre cfg _ h1, h3, fun x hx y hy => ?_⟩
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
            obtain ⟨k, r, hk, j, hj, rfl⟩ := h5 y hy
            simp only [Apart, keyOf_pre, hk, samePl, ksPl, ksEq]
            rw [show (i == j) = false by simp; omega, Bool.false_and]
          · intro t ht
            rcases List.mem_append.mp ht with ht | ht
            · exact starts_pre _ _ ⟨i, Nat.le_refl _, rfl⟩ a t ht
            · obtain ⟨k, r, hk, j, hj, e⟩ := h5 t ht; exact ⟨k, r, hk, j, by omega, e⟩
        simp only [evRuns] at he
        split at he
        · obtain ⟨s, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h1, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact join [.text [] () s] tl (List.pairwise_singleton _ _) ⟨trivial, trivial⟩ (ihR _ _ _ _ _ _ h1)
        · obtain ⟨a, h1, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact join a tl (ihN _ _ _ _ _ h1).1 (ihN _ _ _ _ _ h1).2 (ihR _ _ _ _ _ _ h2)
    · have hparts : ∀ (ps : List (Part V)) (ts : List (T V Unit)), plan cfg f fns sc nd = .ok ps →
          evParts (evFrag cfg n) ps = .ok ts →
          (ts ++ [marker cfg]).Pairwise (Apart cfg) ∧ SepL cfg (ts ++ [marker cfg]) := by
        intro ps ts h1 h2
        obtain ⟨h3, h4, h5⟩ := parts_sep cfg (evFrag cfg n) ps ts (fun q _ t ht => ihF q t ht) (plan_sep cfg h1) h2
        refine ⟨?_, (sepL_append cfg _ _).mpr ⟨h4, trivial, trivial⟩⟩
        rw [List.pairwise_append]
        refine ⟨h3, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        obtain ⟨k, r, hk, _⟩ := h5 x hx
        simp only [List.mem_singleton] at hy; subst hy
        simp only [Apart, hk]; rfl
      simp only [evNode] at he
      split at he
      · cases E.pure_ok he; exact ⟨List.pairwise_singleton _ _, trivial, trivial⟩
      · split at he
        · obtain ⟨items, _, he⟩ := E.bind_ok he
          obtain ⟨kids, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact ⟨List.pairwise_singleton _ _, ihF _ _ h2, trivial⟩
        · obtain ⟨v, _, he⟩ := E.bind_ok he
          split at he
          · split at he
            · cases he
            · obtain ⟨items, _, he⟩ := E.bind_ok he
              obtain ⟨kids, h3, he⟩ := E.bind_ok he
              cases E.pure_ok he
              refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩, ihF _ _ h3, trivial, trivial⟩
              simp only [List.mem_singleton] at hy; subst hy; rfl
          · cases E.pure_ok he; exact ⟨List.pairwise_singleton _ _, trivial, trivial⟩
        · obtain ⟨ps, h1, he⟩ := E.bind_ok he
          obtain ⟨ts', h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact hparts ps ts' h1 h2
      · obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨ts', h2, he⟩ := E.bind_ok he
        cases E.pure_ok he
        exact hparts ps ts' h1 h2

/-- The nodes of the tree of a component, and the children of each element in it, are at different places,
    also when the tags of `svelte:element` are left out. -/
theorem ev_sep (n : Nat) (root : List Node) (sc : EScope V) (ts : List (T V Unit))
    (he : evRoot cfg n root sc = .ok ts) : ts.Pairwise (Apart cfg) ∧ SepL cfg ts :=
  (ev_sep_all cfg n).1 _ ts he

end SvelteElements.Pkg22CustomRenderers03
