/-
  Annex D.6 (SvelteRender), package 02-markup-12: every fragment of a component template is processed by
  CleanFragmentNodes, in the context that sec-whitespace gives it.

  `Below f p l as g q c` says that `c` is a fragment of a template at any depth, reached from the fragment `l`
  through the nodes `as`: the content of an element, a branch of a block, the content of a component, a snippet
  body, the content of `svelte:head`. `g` and `q` are its context and its parent, as the lowering of `render`
  computes them; `below_preserve`, `below_inText` and `below_parent` read white space preservation, the
  enclosing `text` elements and the parent off the path `as`, which is syntax only.

  `lower_every` proves, by induction over the lowering `lowerFragU`, that every such fragment is lowered, and that
  the nodes that it gives are in the program at the place of the fragment (`In`): none is skipped, whatever
  encloses it. `lowered_laid`: those nodes are the lowering of `cleanN` of the fragment in that context.

  Clause references: sec-whitespace, sec-cleanfragmentnodes, sec-fragments-syntax, sec-instantiatefragment.
-/
import SvelteRender.Pkg02Markup12
import SvelteRender.RowsOptionsLower
import SvelteRender.Pkg02Markup08Made

namespace SvelteRender.Pkg02Markup12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Rows (RChild)
open SvelteRender.Pkg02Markup08 (lm_bind lm_pure lm_throw lm_lift)

/-! ## The fragments of a template -/

/-- The static namespace of a `svelte:element` that the lowering reads (sec-svelteelementnamespace): that of a text
    `xmlns` attribute, else the one of the context; none for another `xmlns` value, which the lowering rejects. -/
def dynNs (f : FCtx) (e : Element) : Option Ns :=
  match e.attributes.findSome? (fun a => match a with
      | .attribute a => if a.name == "xmlns" then some a.value else none
      | _ => none) with
  | none => some f.seNs
  | some v => match avalOf v with
    | .text t => some (if t == "http://www.w3.org/2000/svg" then Ns.svg
        else if t == "http://www.w3.org/1998/Math/MathML" then Ns.mathml else Ns.html)
    | _ => none

/-- The context of the content of `svelte:head` (sec-svelte-head): not inside a regular element, with the options of
    the component. -/
def headCtx (f : FCtx) : FCtx :=
  { cls := { seCls := clsOfNs f.optNs }, optNs := f.optNs, seNs := f.optNs, preserve := f.preserve }

/-- The nodes of the content of a component that are its implicit `children` (sec-createcomponentprops step 5):
    all but the snippet blocks. -/
def childNodes (e : Element) : List Node :=
  e.children.filter (fun nd => match nd with | .snippetBlock _ => false | _ => true)

/-- The nodes of the content of a `svelte:boundary` (sec-createboundary): all but the snippets `failed` and
    `pending`. -/
def boundaryNodes (e : Element) : List Node :=
  e.children.filter (fun nd => match nd with
    | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
    | _ => true)

/-- A fragment directly below a node `m` of a fragment whose context is `f` and whose namespace is `fns`
    (sec-fragments-syntax), with its context and its parent (sec-inferfragmentnamespace). `svelte:head` is at the root
    of a component, so no `text` element encloses it. A component element whose content is only white space and
    comments has no `children` (component.props.children-absent): that content is no fragment. An if block has a
    branch (sec-if-block-syntax). -/
inductive Child (f : FCtx) (fns : Ns) : Node → FCtx → PKind → List Node → Prop
  | regular (e : Element) : e.form = .regular →
      Child f fns (.element e)
        (f.inside e.name (elemNs e.name fns f.encl) (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))))
        (.regular e.name (clsU f.cls e.name e.children)) e.children
  | ifBranch (b : IfBlock) (br : IfBranch) : br ∈ b.branches → Child f fns (.ifBlock b) (f.below fns) .block br.body
  | ifElse (b : IfBlock) (a : List Node) : b.branches ≠ [] → b.alternate = some a →
      Child f fns (.ifBlock b) (f.below fns) .block a
  | eachBody (b : EachBlock) : Child f fns (.eachBlock b) (f.below fns) .block b.body
  | eachElse (b : EachBlock) (x : List Node) : b.fallback = some x →
      Child f fns (.eachBlock b) (f.below fns) .block x
  | keyBody (b : KeyBlock) : Child f fns (.keyBlock b) (f.below fns) .block b.body
  | pending (b : AwaitBlock) (p : List Node) : b.pending = some p →
      Child f fns (.awaitBlock b) (f.below fns) .block p
  | thenBody (b : AwaitBlock) (c : AwaitClause) : b.thenClause = some c →
      Child f fns (.awaitBlock b) (f.below fns) .block c.body
  | catchBody (b : AwaitBlock) (c : AwaitClause) : b.catchClause = some c →
      Child f fns (.awaitBlock b) (f.below fns) .block c.body
  | snippet (b : SnippetBlock) : Child f fns (.snippetBlock b) (f.resetC fns) .rootLike b.body
  | component (e : Element) : e.form = .component → passesContent f.preserve e.attributes e.children = true →
      Child f fns (.element e) (f.resetC fns) .rootLike (childNodes e)
  | dynamic (e : Element) (sns : Ns) : e.form = .special .element → dynNs f e = some sns →
      Child f fns (.element e) { f.resetC sns with seNs := sns } (.fixed sns) e.children
  | boundary (e : Element) : e.form = .special .boundary →
      Child f fns (.element e) (f.below fns) .block (boundaryNodes e)
  | snippetOf (e : Element) (b : SnippetBlock) : e.form = .component ∨ e.form = .special .boundary →
      .snippetBlock b ∈ e.children → Child f fns (.element e) (f.resetC fns) .rootLike b.body
  | head (e : Element) : e.form = .special .head → f.inText = false →
      Child f fns (.element e) (headCtx f) (.fixed .html) (e.children.filter (fun c => !isTitleNode c))

/-- `c` is a fragment at any depth of the fragment `l` (sec-fragments-syntax), with context `g` and parent `q`; `as`
    are the nodes that enclose it, the outermost first. -/
inductive Below : FCtx → PKind → List Node → List Node → FCtx → PKind → List Node → Prop
  | here (f : FCtx) (p : PKind) (l : List Node) : Below f p l [] f p l
  | sub {f : FCtx} {p : PKind} {l : List Node} {m : Node} {f' : FCtx} {p' : PKind} {c' as : List Node} {g : FCtx}
      {q : PKind} {c : List Node} : m ∈ l → Child f (fragNs f.cls f.inh p l) m f' p' c' → Below f' p' c' as g q c →
      Below f p l (m :: as) g q c

/-! ## The context of a fragment, from the nodes that enclose it -/

/-- Whether a node is a `pre` or `textarea` element (sec-whitespace). -/
def isPre : Node → Bool
  | .element e => e.form == .regular && (e.name == "pre" || e.name == "textarea")
  | _ => false

/-- Whether a node is a `text` element (sec-cleanfragmentnodes step 4.a, markup.whitespace.svg-text). -/
def isTextEl : Node → Bool
  | .element e => e.form == .regular && e.name == "text"
  | _ => false

/-- Whether a node is an element whose white-space-only children are removed (sec-cleanfragmentnodes step 4.b,
    markup.whitespace.removable). -/
def isRemovableEl : Node → Bool
  | .element e => e.form == .regular &&
      ["select", "datalist", "table", "tbody", "thead", "tfoot", "tr", "colgroup"].contains e.name
  | _ => false

theorem reg_true {e : Element} (h : e.form = .regular) : (e.form == .regular) = true := by rw [h]; rfl

theorem reg_false {e : Element} (h : (match e.form with | .regular => true | _ => false) = false) :
    (e.form == .regular) = false := by
  cases hf : e.form <;> first | rfl | (rw [hf] at h; cases h)

theorem opt_false {e : Element} (h : (match e.form with | .options => true | _ => false) = false) :
    (e.form == .options) = false := by
  cases hf : e.form <;> first | rfl | (rw [hf] at h; cases h)

theorem child_ctx {f : FCtx} {fns : Ns} {m : Node} {g : FCtx} {q : PKind} {c : List Node} (h : Child f fns m g q c) :
    g.preserve = (f.preserve || isPre m) ∧ g.inText = (f.inText || isTextEl m) ∧ g.parentPre = isPre m ∧
      g.removableParent = isRemovableEl m := by
  cases h with
  | regular e he => simp [FCtx.inside, isPre, isTextEl, isRemovableEl, reg_true he, Bool.or_assoc]
  | head e he ht => simp [headCtx, isPre, isTextEl, isRemovableEl, reg_false (by rw [he]), ht]
  | component e he => simp [FCtx.resetC, FCtx.below, isPre, isTextEl, isRemovableEl, reg_false (by rw [he])]
  | dynamic e s he => simp [FCtx.resetC, FCtx.below, isPre, isTextEl, isRemovableEl, reg_false (by rw [he])]
  | boundary e he => simp [FCtx.below, isPre, isTextEl, isRemovableEl, reg_false (by rw [he])]
  | snippetOf e b he => rcases he with he | he <;> simp [FCtx.resetC, FCtx.below, isPre, isTextEl, isRemovableEl, reg_false (by rw [he])]
  | _ => simp [FCtx.resetC, FCtx.below, isPre, isTextEl, isRemovableEl]

/-- **Where white space is preserved** (markup.whitespace.pre, markup.whitespace.preserve-option): in a fragment inside a
    context `f`, exactly when it is preserved in `f` or when one of the nodes that enclose the fragment, at any
    distance, is a `pre` or `textarea` element. -/
theorem below_preserve {f : FCtx} {p : PKind} {l as : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Below f p l as g q c) : g.preserve = (f.preserve || as.any isPre) := by
  induction h with
  | here => simp
  | sub _ hc _ ih => rw [ih, (child_ctx hc).1]; simp [Bool.or_assoc]

/-- **Inside a `text` element** (markup.whitespace.svg-text): exactly when one of the nodes that enclose the fragment, at
    any distance, is one. -/
theorem below_inText {f : FCtx} {p : PKind} {l as : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Below f p l as g q c) : g.inText = (f.inText || as.any isTextEl) := by
  induction h with
  | here => simp
  | sub _ hc _ ih => rw [ih, (child_ctx hc).2.1]; simp [Bool.or_assoc]

/-- **The parent of a fragment** (sec-cleanfragmentnodes steps 4.b and 7): the last node of the path. -/
theorem below_parent {f : FCtx} {p : PKind} {l as : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Below f p l as g q c) : g.parentPre = (as.getLast?.map isPre).getD f.parentPre ∧
      g.removableParent = (as.getLast?.map isRemovableEl).getD f.removableParent := by
  induction h with
  | here => simp
  | @sub f p l m f' p' c' as g q c _ hc _ ih =>
    rw [ih.1, ih.2, (child_ctx hc).2.2.1, (child_ctx hc).2.2.2]
    cases as with
    | nil => simp
    | cons a as =>
      rw [List.getLast?_cons_cons]
      cases hl : (a :: as).getLast? with
      | none => simp at hl
      | some x => exact ⟨rfl, rfl⟩

/-- The nodes of the fragment `c` after white space processing, in its context `g` with its parent `q`
    (sec-cleanfragmentnodes). -/
def cleaned (g : FCtx) (q : PKind) (c : List Node) : List Node := cleanN (wctx g (fragNs g.cls g.inh q c)) c

/-! ## The nodes of the lowering -/

/-- `c` is a fragment of the program that begins with the nodes `l` (sec-annex-d-render-core): a list of nodes directly
    below a node, the part of a `svelte:head` before its `title` elements, or the body of a snippet of the table
    `sn`, at any depth. -/
inductive In (sn : List (Nat × SnipDef)) : List RNode → List RNode → Prop
  | here {l : List RNode} {r : RNode} {c : List RNode} : r ∈ l → RChild r c → In sn l c
  | head {l c t : List RNode} : .element .html "svelte:head" [] (c ++ t) ∈ l → In sn l c
  | snip {l : List RNode} {i : Nat} {d : SnipDef} : (i, d) ∈ sn → In sn l d.body
  | trans {l c c' : List RNode} : In sn l c → In sn c c' → In sn l c'

theorem In.mono {sn : List (Nat × SnipDef)} {l c : List RNode} (h : In sn l c) :
    ∀ {l' : List RNode}, (∀ r ∈ l, r ∈ l') → In sn l' c := by
  induction h with
  | here hm hc => exact fun hs => .here (hs _ hm) hc
  | head hm => exact fun hs => .head (hs _ hm)
  | snip hm => exact fun _ => .snip hm
  | trans _ h2 ih _ => exact fun hs => .trans (ih hs) h2

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (sn : List (Nat × SnipDef))

/-- `oc` is what the lowering of `render` gives for the fragment `c` in the context `g` with the parent `q`
    (sec-instantiatefragment). -/
def LoweredAs (g : FCtx) (q : PKind) (c : List Node) (oc : List RNode) : Prop :=
  ∃ n s s', lowerFragU comps renderCall n g q c s = .ok (oc, s')

/-- Every fragment strictly or loosely below the fragment `l` is lowered, to nodes that are at its place below the
    nodes `out` (sec-instantiatefragment). -/
def Every (f : FCtx) (p : PKind) (l : List Node) (out : List RNode) : Prop :=
  ∀ as g q c, Below f p l as g q c → ∃ oc, LoweredAs comps renderCall g q c oc ∧ (as = [] ∧ oc = out ∨ In sn out oc)

/-- The same for the fragments below one node (sec-instantiatefragment step 2.a). -/
def Under (f : FCtx) (fns : Ns) (m : Node) (out : List RNode) : Prop :=
  ∀ f' p' c', Child f fns m f' p' c' → ∀ as g q c, Below f' p' c' as g q c →
    ∃ oc, LoweredAs comps renderCall g q c oc ∧ In sn out oc

/-- A step of the lowering whose snippets are in the table `sn` in the end has the property `Q`
    (sec-annex-d-render-core): the snippets are only added. -/
def Run {α : Type} (m : LM α) (Q : α → Prop) : Prop :=
  ∀ s a s', m s = .ok (a, s') → (∀ x ∈ s'.snippets, x ∈ sn) → (∀ x ∈ s.snippets, x ∈ sn) ∧ Q a

end

section
variable {comps : List String} {renderCall : Js → Option (String × List Js × Bool)} {sn : List (Nat × SnipDef)}

theorem run_bind {α β : Type} {m : LM α} {k : α → LM β} {Q1 : α → Prop} {Q : β → Prop} (h1 : Run sn m Q1)
    (h2 : ∀ a, Run sn (k a) (fun b => Q1 a → Q b)) : Run sn (m >>= k) Q := by
  intro s b s' h hs
  obtain ⟨a, s1, ha, hk⟩ := lm_bind h
  obtain ⟨h3, h4⟩ := h2 a s1 b s' hk hs
  obtain ⟨h5, h6⟩ := h1 s a s1 ha h3
  exact ⟨h5, h4 h6⟩

theorem run_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Run sn (pure a) Q := by
  intro s b s' he hs
  obtain ⟨rfl, rfl⟩ := lm_pure he
  exact ⟨hs, h⟩

theorem run_throw {α : Type} {e : String} {Q : α → Prop} : Run sn (throw e : LM α) Q :=
  fun _ _ _ h => (lm_throw h).elim

theorem run_lift {α : Type} {x : Except String α} : Run sn (liftM x : LM α) (fun _ => True) := by
  intro s b s' he hs
  obtain ⟨_, rfl⟩ := lm_lift he
  exact ⟨hs, trivial⟩

theorem run_weaken {α : Type} {m : LM α} {Q Q' : α → Prop} (h : Run sn m Q) (hq : ∀ a, Q a → Q' a) : Run sn m Q' :=
  fun s a s' he hs => ⟨(h s a s' he hs).1, hq a (h s a s' he hs).2⟩

theorem run_alloc : Run sn alloc (fun _ => True) := by
  intro s a s' h hs
  cases h
  exact ⟨hs, trivial⟩

theorem run_register {i : Nat} {d : SnipDef} : Run sn (register i d) (fun _ => (i, d) ∈ sn) := by
  intro s a s' h hs
  cases h
  exact ⟨fun x hx => hs x (List.mem_append_left _ hx), hs _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩

theorem run_group (l : List SnippetBlock) : ∀ (init : List (String × Nat)),
    Run sn (forIn l init (fun b r => do
        let sid ← alloc
        pure (ForInStep.yield (r ++ [(b.name.name, sid)])))) (fun _ => True) := by
  induction l with
  | nil => intro init; exact run_pure trivial
  | cons b l ih =>
    intro init
    rw [List.forIn_cons]
    refine run_bind (Q1 := fun r => ∃ x, r = ForInStep.yield x)
      (run_bind run_alloc (fun sid => run_pure (fun _ => ⟨_, rfl⟩))) (fun r => ?_)
    cases r with
    | done x => exact run_pure (fun ⟨_, h⟩ => by cases h)
    | yield x => exact run_weaken (ih x) (fun _ _ _ => trivial)

theorem run_foldrM {β γ : Type} (g : β → γ → LM γ) (I : List β → γ → Prop) (init : γ) (hi : I [] init) :
    ∀ (l : List β), (∀ b rest acc, b ∈ l → Run sn (g b acc) (fun r => I rest acc → I (b :: rest) r)) →
      Run sn (l.foldrM g init) (I l)
  | [], _ => run_pure hi
  | x :: l, hg => by
    rw [List.foldrM_cons]
    exact run_bind (run_foldrM g I init hi l (fun b rest acc hb => hg b rest acc (List.mem_cons_of_mem _ hb)))
      (fun acc => hg x l acc (List.mem_cons_self ..))

/-! ## The induction over the lowering -/

/-- The statement for `lowerFragU` with bound `n` (sec-instantiatefragment). -/
def QFrag (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (sn : List (Nat × SnipDef))
    (n : Nat) : Prop :=
  ∀ f p l, Run sn (lowerFragU comps renderCall n f p l) (Every comps renderCall sn f p l)

/-- The statement for `lowerSpecialsU` with bound `n` (sec-svelte-head). -/
def QSpec (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (sn : List (Nat × SnipDef))
    (n : Nat) : Prop :=
  ∀ f l, Run sn (lowerSpecialsU comps renderCall n f l)
    (fun out => ∀ m ∈ l, ∀ e, m = .element e → e.form = .special .head → ∀ fns, Under comps renderCall sn f fns m out)

/-- The statement for `lowerDeclsU` with bound `n` (sec-snippet-block). -/
def QDecls (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (sn : List (Nat × SnipDef))
    (n : Nat) : Prop :=
  ∀ f group l, Run sn (lowerDeclsU comps renderCall n f group l)
    (fun _ => ∀ b, Node.snippetBlock b ∈ l → ∀ out, ∀ as g q c, Below f .rootLike b.body as g q c →
      ∃ oc, LoweredAs comps renderCall g q c oc ∧ In sn out oc)

/-- The statement for `lowerRunsU` with bound `n` (sec-expression-tag-runtime). -/
def QRuns (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (sn : List (Nat × SnipDef))
    (n : Nat) : Prop :=
  ∀ f fns l, f.below fns = f → Run sn (lowerRunsU comps renderCall n f fns l)
    (fun out => ∀ m ∈ l, isTextN m = false → Under comps renderCall sn f fns m out)

/-- The statement for `lowerNodeU` with bound `n` (sec-annex-d-render-core). -/
def QNode (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (sn : List (Nat × SnipDef))
    (n : Nat) : Prop :=
  ∀ f fns m, f.below fns = f → Run sn (lowerNodeU comps renderCall n f fns m) (Under comps renderCall sn f fns m)

theorem Under.mono {f : FCtx} {fns : Ns} {m : Node} {out out' : List RNode} (h : Under comps renderCall sn f fns m out)
    (hs : ∀ r ∈ out, r ∈ out') : Under comps renderCall sn f fns m out' :=
  fun f' p' c' hc as g q c hb => let ⟨oc, h1, h2⟩ := h f' p' c' hc as g q c hb; ⟨oc, h1, h2.mono hs⟩

/-- A fragment that is directly below a node of the output. -/
theorem every_child {f : FCtx} {p : PKind} {l : List Node} {out : List RNode} (h : Every comps renderCall sn f p l out)
    {r : RNode} {o : List RNode} (hr : r ∈ o) (hc : RChild r out) : ∀ as g q c, Below f p l as g q c →
      ∃ oc, LoweredAs comps renderCall g q c oc ∧ In sn o oc := by
  intro as g q c hb
  obtain ⟨oc, h1, h2⟩ := h as g q c hb
  rcases h2 with ⟨_, rfl⟩ | h2
  · exact ⟨_, h1, .here hr hc⟩
  · exact ⟨_, h1, .trans (.here hr hc) h2⟩

/-- A fragment that is the body of a snippet of the table. -/
theorem every_snip {f : FCtx} {p : PKind} {l : List Node} {d : SnipDef} {i : Nat}
    (h : Every comps renderCall sn f p l d.body) (hd : (i, d) ∈ sn) (o : List RNode) :
    ∀ as g q c, Below f p l as g q c → ∃ oc, LoweredAs comps renderCall g q c oc ∧ In sn o oc := by
  intro as g q c hb
  obtain ⟨oc, h1, h2⟩ := h as g q c hb
  rcases h2 with ⟨_, rfl⟩ | h2
  · exact ⟨_, h1, .snip hd⟩
  · exact ⟨_, h1, .trans (.snip hd) h2⟩

/-- Below a context is the context of the fragments of a block: a second step changes nothing. -/
theorem child_below {f : FCtx} {fns : Ns} {m : Node} {g : FCtx} {q : PKind} {c : List Node} (h : Child f fns m g q c) :
    Child (f.below fns) fns m g q c := by
  cases h with
  | regular e he => exact .regular (f := f.below fns) e he
  | ifBranch b br hb => exact .ifBranch (f := f.below fns) b br hb
  | ifElse b _ hn ha => exact .ifElse (f := f.below fns) b _ hn ha
  | eachBody b => exact .eachBody (f := f.below fns) b
  | eachElse b _ hx => exact .eachElse (f := f.below fns) b _ hx
  | keyBody b => exact .keyBody (f := f.below fns) b
  | pending b _ hp => exact .pending (f := f.below fns) b _ hp
  | thenBody b c hc => exact .thenBody (f := f.below fns) b c hc
  | catchBody b c hc => exact .catchBody (f := f.below fns) b c hc
  | snippet b => exact .snippet (f := f.below fns) b
  | component e he hp => exact .component (f := f.below fns) e he hp
  | dynamic e s he hs => exact .dynamic (f := f.below fns) e s he hs
  | boundary e he => exact .boundary (f := f.below fns) e he
  | snippetOf e b he hb => exact .snippetOf (f := f.below fns) e b he hb
  | head e he ht => exact .head (f := f.below fns) e he ht

/-- A node with a fragment below it that is not a snippet block or `svelte:head` renders in place, so white space
    processing keeps it (sec-cleanfragmentnodes step 1, `cleanN_others`). -/
theorem child_kept {f : FCtx} {fns : Ns} {m : Node} {g : FCtx} {q : PKind} {c : List Node} (h : Child f fns m g q c)
    (hs : ∀ b, m ≠ .snippetBlock b) (hh : ∀ e, m = .element e → e.form ≠ .special .head) (w : Markup.WCtx)
    {l : List Node} (hm : m ∈ l) : m ∈ cleanN w l ∧ isTextN m = false := by
  have hp : (match proj m with | .comment => w.preserveComments | .hidden => false | _ => true) = true ∧ isTextN m = false := by
    cases h with
    | snippet b => exact absurd rfl (hs b)
    | head e he => exact absurd he (hh e rfl)
    | regular e he => simp [proj, inPlace, rendersInPlace, isTextN, he, he ▸ opt_false (e := e) (by rw [he])]
    | component e he => simp [proj, inPlace, rendersInPlace, isTextN, he, he ▸ opt_false (e := e) (by rw [he])]
    | dynamic e s he => simp [proj, inPlace, rendersInPlace, isTextN, he, he ▸ opt_false (e := e) (by rw [he])]
    | boundary e he => simp [proj, inPlace, rendersInPlace, isTextN, he, he ▸ opt_false (e := e) (by rw [he])]
    | snippetOf e b he => rcases he with he | he <;> simp [proj, inPlace, rendersInPlace, isTextN, he, he ▸ opt_false (e := e) (by rw [he])]
    | _ => simp [proj, inPlace, rendersInPlace, isTextN]
  refine ⟨?_, hp.2⟩
  have h1 : m ∈ (step1N w l).filter (fun n => !isTextN n) := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm, hp.1⟩, by simp [hp.2]⟩
  rw [← cleanN_others] at h1
  exact (List.mem_filter.mp h1).1

theorem q_frag {n : Nat} (hD : QDecls comps renderCall sn n) (hS : QSpec comps renderCall sn n)
    (hR : QRuns comps renderCall sn n) : QFrag comps renderCall sn (n + 1) := by
  intro f p l s out s' h hs
  have hself : LoweredAs comps renderCall f p l out := ⟨_, _, _, h⟩
  have key : Run sn (lowerFragU comps renderCall (n + 1) f p l)
      (fun out => ∀ m ∈ l, Under comps renderCall sn f (fragNs f.cls f.inh p l) m out) := by
    simp only [lowerFragU]
    refine run_bind (run_group _ _) (fun grp => ?_)
    refine run_bind (hD _ grp l) (fun decls => ?_)
    refine run_bind (hS f l) (fun specials => ?_)
    refine run_bind (hR _ _ _ rfl) (fun body => run_pure (fun h1 h2 h3 _ m hm => ?_))
    intro f' p' c' hc
    by_cases hb : ∃ b, m = .snippetBlock b
    · obtain ⟨b, rfl⟩ := hb
      cases hc
      exact h3 b hm _
    · by_cases hh : ∃ e, m = .element e ∧ e.form = .special .head
      · obtain ⟨e, rfl, he⟩ := hh
        exact (h2 _ hm e rfl he _).mono (fun r hr => by simp [hr]) f' p' c' hc
      · obtain ⟨h4, h5⟩ := child_kept hc (fun b e => hb ⟨b, e⟩) (fun e h h' => hh ⟨e, h, h'⟩) _ hm
        exact (h1 m h4 h5).mono (fun r hr => by simp [hr]) f' p' c' (child_below hc)
  obtain ⟨h1, h2⟩ := key s out s' h hs
  refine ⟨h1, fun as g q c hb => ?_⟩
  cases hb with
  | here => exact ⟨out, hself, .inl ⟨rfl, rfl⟩⟩
  | sub hm hc hb =>
    obtain ⟨oc, h3, h4⟩ := h2 _ hm _ _ _ hc _ _ _ _ hb
    exact ⟨oc, h3, .inr h4⟩

theorem q_decls {n : Nat} (hF : QFrag comps renderCall sn n) (hD : QDecls comps renderCall sn n) :
    QDecls comps renderCall sn (n + 1) := by
  intro f group l
  cases l with
  | nil => simp only [lowerDeclsU]; exact run_pure (fun b hb => by cases hb)
  | cons nd rest =>
    simp only [lowerDeclsU]
    refine run_bind (hD f group rest) (fun tail => ?_)
    split
    · refine run_pure (fun ht b hb => ?_)
      rcases List.mem_cons.mp hb with h | h
      · cases h
      · exact ht b h
    · rename_i b0
      refine run_bind (hF f .rootLike b0.body) (fun body => ?_)
      refine run_bind run_register (fun _ => run_pure (fun hd hbody ht b hb out => ?_))
      rcases List.mem_cons.mp hb with h | h
      · cases h
        exact every_snip hbody hd out
      · exact ht b h out
    · rename_i hns
      refine run_pure (fun ht b hb => ?_)
      rcases List.mem_cons.mp hb with h | h
      · exact absurd h.symm (hns b)
      · exact ht b h

theorem q_spec {n : Nat} (hF : QFrag comps renderCall sn n) (hS : QSpec comps renderCall sn n)
    (hR : QRuns comps renderCall sn n) : QSpec comps renderCall sn (n + 1) := by
  intro f l
  cases l with
  | nil => simp only [lowerSpecialsU]; exact run_pure (fun m hm => by cases hm)
  | cons nd rest =>
    simp only [lowerSpecialsU]
    refine run_bind (hS f rest) (fun tail => ?_)
    -- a node that is not `svelte:head`
    have other : (∀ e, nd = .element e → e.form ≠ .special .head) → ∀ out : List RNode, (∀ r ∈ tail, r ∈ out) →
        (∀ m ∈ rest, ∀ e, m = .element e → e.form = .special .head → ∀ fns, Under comps renderCall sn f fns m tail) →
        ∀ m ∈ nd :: rest, ∀ e, m = .element e → e.form = .special .head → ∀ fns, Under comps renderCall sn f fns m out := by
      intro hn out hs ht m hm e he hf fns
      rcases List.mem_cons.mp hm with rfl | hm
      · exact absurd hf (hn e he)
      · exact (ht m hm e he hf fns).mono hs
    split
    · rename_i e
      split
      · rename_i hf
        exact run_bind run_lift (fun a => run_pure (fun _ ht => other (fun e' he => by cases he; rw [hf]; simp) _ (fun _ h => List.mem_cons_of_mem _ h) ht))
      · rename_i hf
        exact run_bind run_lift (fun a => run_pure (fun _ ht => other (fun e' he => by cases he; rw [hf]; simp) _ (fun _ h => List.mem_cons_of_mem _ h) ht))
      · rename_i hf
        exact run_bind run_lift (fun a => run_pure (fun _ ht => other (fun e' he => by cases he; rw [hf]; simp) _ (fun _ h => List.mem_cons_of_mem _ h) ht))
      · rename_i hf
        refine run_bind (hF _ _ _) (fun kids => run_bind (hR _ _ _ rfl) (fun titles => run_pure (fun _ hk ht => ?_)))
        intro m hm e' he hf' fns
        rcases List.mem_cons.mp hm with rfl | hm
        · cases he
          intro f' p' c' hc as g q c hb
          cases hc with
          | head _ _ _ =>
            obtain ⟨oc, h1, h2⟩ := hk as g q c hb
            rcases h2 with ⟨_, rfl⟩ | h2
            · exact ⟨_, h1, .head (List.mem_cons_self ..)⟩
            · exact ⟨_, h1, .trans (.head (List.mem_cons_self ..)) h2⟩
          | regular _ h => rw [hf] at h; cases h
          | component _ h => rw [hf] at h; cases h
          | dynamic _ _ h => rw [hf] at h; cases h
          | boundary _ h => rw [hf] at h; cases h
          | snippetOf _ _ h => rw [hf] at h; rcases h with h | h <;> cases h
        · exact (ht m hm e' he hf' fns).mono (fun _ h => List.mem_cons_of_mem _ h)
      · rename_i h1 h2 h3 h4
        exact run_pure (fun ht => other (fun e' he hf => by cases he; exact h4 hf) _ (fun _ h => h) ht)
    · rename_i hne
      exact run_pure (fun ht => other (fun e' he => absurd he (hne e')) _ (fun _ h => h) ht)

theorem under_expr {f : FCtx} {fns : Ns} {t : ExpressionTag} {out : List RNode} :
    Under comps renderCall sn f fns (.expressionTag t) out := fun _ _ _ hc => by cases hc

theorem dropWhile_drop (P : Node → Bool) (L : List Node) :
    L.dropWhile P = L.drop (L.takeWhile P).length := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases h : P x = true <;> simp [h, ih]

theorem q_run {n : Nat} (hR : QRuns comps renderCall sn n) {f : FCtx} {fns : Ns} (hf : f.below fns = f) (P : Node → Bool) (G : Node → Option TPart)
    (hP : ∀ x, P x = true → isTextN x = true ∨ ∃ t, x = .expressionTag t) (L : List Node) :
    Run sn (do
        let tail ← lowerRunsU comps renderCall n f fns (List.drop (List.takeWhile P L).length L)
        pure (RNode.text (List.filterMap G (List.takeWhile P L)) :: tail))
      (fun out => ∀ m ∈ L, isTextN m = false → Under comps renderCall sn f fns m out) := by
  refine run_bind (hR f fns _ hf) (fun tail => run_pure (fun ht m hm hnt => ?_))
  have hL : L = List.takeWhile P L ++ List.drop (List.takeWhile P L).length L := by
    conv => lhs; rw [← List.takeWhile_append_dropWhile (p := P) (l := L)]
    rw [dropWhile_drop]
  rw [hL] at hm
  rcases List.mem_append.mp hm with h | h
  · have : P m = true := by
      have := List.all_takeWhile (p := P) (l := L)
      exact List.all_eq_true.mp this m h
    rcases hP m this with h | ⟨t, rfl⟩
    · rw [h] at hnt; cases hnt
    · exact under_expr
  · exact (ht m h hnt).mono (fun r hr => List.mem_cons_of_mem _ hr)

theorem q_runs {n : Nat} (hR : QRuns comps renderCall sn n) (hN : QNode comps renderCall sn n) :
    QRuns comps renderCall sn (n + 1) := by
  intro f fns l hf
  cases l with
  | nil => simp only [lowerRunsU]; exact run_pure (fun m hm => by cases hm)
  | cons nd rest =>
    simp only [lowerRunsU]
    split
    · exact q_run hR hf _ _ (fun x hx => by cases x <;> simp [isTextN] at hx ⊢) _
    · exact q_run hR hf _ _ (fun x hx => by cases x <;> simp [isTextN] at hx ⊢) _
    · refine run_bind (hN f fns nd hf) (fun r => run_bind (hR f fns rest hf) (fun tail => run_pure (fun ht hr m hm hnt => ?_)))
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hr.mono (fun r hr => List.mem_append_left _ hr)
      · exact (ht m hm hnt).mono (fun r hr => List.mem_append_right _ hr)

/-- A block with one fragment directly below each of its lists. -/
theorem under_block {f : FCtx} {fns : Ns} {m : Node} {r : RNode} {o : List RNode} (hr : r ∈ o)
    (h : ∀ f' p' c', Child f fns m f' p' c' → ∃ out, RChild r out ∧ Every comps renderCall sn f' p' c' out) :
    Under comps renderCall sn f fns m o := by
  intro f' p' c' hc
  obtain ⟨out, h1, h2⟩ := h f' p' c' hc
  exact every_child h2 hr h1

theorem q_node {n : Nat} (hF : QFrag comps renderCall sn n) (hD : QDecls comps renderCall sn n) :
    QNode comps renderCall sn (n + 1) := by
  intro f fns m hf
  have one : ∀ {r : RNode}, r ∈ [r] := List.mem_singleton.mpr rfl
  cases m with
  | htmlTag t => simp only [lowerNodeU]; exact run_pure (fun _ _ _ hc => by cases hc)
  | renderTag t =>
    simp only [lowerNodeU]
    split
    · exact run_pure (fun _ _ _ hc => by cases hc)
    · split
      · exact run_pure (fun _ _ _ hc => by cases hc)
      · exact run_throw
    · exact run_throw
  | ifBlock b =>
    -- what the branches from one on give, with the else fragment
    let I (alt : List RNode) : List IfBranch → List RNode → Prop := fun brs out =>
      (brs = [] → out = alt) ∧ (∀ br ∈ brs, ∀ as g q c, Below f .block br.body as g q c →
        ∃ oc, LoweredAs comps renderCall g q c oc ∧ In sn out oc) ∧ (brs ≠ [] → In sn out alt)
    have fold : ∀ alt, Run sn (b.branches.foldrM (fun br acc => do
        let body ← lowerFragU comps renderCall n f .block br.body
        pure [RNode.ifb br.test body acc]) alt) (I alt b.branches) := by
      intro alt
      refine run_foldrM _ (I alt) alt ⟨fun _ => rfl, (fun _ h => by cases h), fun h => absurd rfl h⟩ _ (fun br rest acc _ => ?_)
      refine run_bind (hF f .block br.body) (fun body => run_pure (fun hb hacc => ?_))
      refine ⟨fun h => (by cases h), fun br' hbr => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hbr with rfl | hbr
        · exact every_child hb one (.ifCons _ _ _)
        · intro as g q c h
          obtain ⟨oc, h1, h2⟩ := hacc.2.1 br' hbr as g q c h
          exact ⟨oc, h1, .trans (.here one (.ifAlt _ _ _)) h2⟩
      · have ha : In sn [RNode.ifb br.test body acc] acc := .here one (.ifAlt _ _ _)
        by_cases hr : rest = []
        · rw [← hacc.1 hr]; exact ha
        · exact .trans ha (hacc.2.2 hr)
    simp only [lowerNodeU]
    split
    · rename_i a ha
      refine run_bind (hF f .block a) (fun alt => run_weaken (fold alt) (fun out hI halt => ?_))
      intro f' p' c' hc
      cases hc with
      | ifBranch _ br hbr => rw [hf]; exact hI.2.1 br hbr
      | ifElse _ _ hn ha' =>
        rw [ha] at ha'; cases ha'
        rw [hf]
        intro as g q c hb
        obtain ⟨oc, h1, h2⟩ := halt as g q c hb
        rcases h2 with ⟨_, rfl⟩ | h2
        · exact ⟨_, h1, hI.2.2 hn⟩
        · exact ⟨_, h1, .trans (hI.2.2 hn) h2⟩
    · rename_i ha
      refine run_bind (run_pure (Q := fun _ => True) trivial) (fun alt => run_weaken (fold alt) (fun out hI _ => ?_))
      intro f' p' c' hc
      cases hc with
      | ifBranch _ br hbr => rw [hf]; exact hI.2.1 br hbr
      | ifElse _ _ _ ha' => rw [ha] at ha'; cases ha'
  | eachBlock b =>
    simp only [lowerNodeU]
    refine run_bind (hF f .block b.body) (fun body => ?_)
    split
    · rename_i x hx
      refine run_bind (hF f .block x) (fun fb => run_pure (fun hfb hbody => under_block one (fun f' p' c' hc => ?_)))
      cases hc with
      | eachBody => rw [hf]; exact ⟨_, .eachBody .., hbody⟩
      | eachElse _ _ h => rw [hx] at h; cases h; rw [hf]; exact ⟨_, .eachElse .., hfb⟩
    · rename_i hx
      refine run_bind (run_pure (Q := fun _ => True) trivial) (fun fb => run_pure (fun _ hbody => under_block one (fun f' p' c' hc => ?_)))
      cases hc with
      | eachBody => rw [hf]; exact ⟨_, .eachBody .., hbody⟩
      | eachElse _ _ h => rw [hx] at h; cases h
  | keyBlock b =>
    simp only [lowerNodeU]
    refine run_bind (hF f .block b.body) (fun body => run_pure (fun hbody => under_block one (fun f' p' c' hc => ?_)))
    cases hc with
    | keyBody => rw [hf]; exact ⟨_, .key .., hbody⟩
  | awaitBlock b =>
    simp only [lowerNodeU]
    have pureq : ∀ {α : Type} (v : α), Run sn (pure v : LM α) (fun x => x = v) := fun v => run_pure rfl
    cases hp : b.pending <;> cases ht : b.thenClause <;> cases hct : b.catchClause <;> simp only <;>
      repeat (first
        | refine run_bind (hF _ _ _) (fun _ => ?_)
        | refine run_bind (pureq _) (fun _ => ?_))
    all_goals
      refine run_pure ?_
      intros
      subst_vars
      refine under_block one (fun f' p' c' hc => ?_)
      cases hc with
      | pending _ _ h => first | (rw [hp] at h; cases h; rw [hf]; exact ⟨_, .pending .., by assumption⟩) | (rw [hp] at h; cases h)
      | thenBody _ c h => first | (rw [ht] at h; cases h; rw [hf]; exact ⟨_, .thenBody .., by assumption⟩) | (rw [ht] at h; cases h)
      | catchBody _ c h => first | (rw [hct] at h; cases h; rw [hf]; exact ⟨_, .catchBody .., by assumption⟩) | (rw [hct] at h; cases h)
  | element e =>
    simp only [lowerNodeU]
    split
    · rename_i he
      refine run_bind run_lift (fun _ => run_bind run_lift (fun attrs => run_bind (hF _ _ _) (fun kids => ?_)))
      refine run_pure (fun hk _ _ => under_block one (fun f' p' c' hc => ?_))
      cases hc with
      | regular => exact ⟨_, .element .., hk⟩
      | component _ h => rw [he] at h; cases h
      | dynamic _ _ h => rw [he] at h; cases h
      | boundary _ h => rw [he] at h; cases h
      | snippetOf _ _ h => rw [he] at h; rcases h with h | h <;> cases h
      | head _ h => rw [he] at h; cases h
    · rename_i he
      refine run_bind run_lift (fun _ => run_bind run_lift (fun props => run_bind (run_group _ _) (fun grp => ?_)))
      refine run_bind (hD _ grp e.children) (fun ds => ?_)
      split
      · rename_i hp
        refine run_bind run_alloc (fun sid => run_bind (hF _ _ _) (fun body => run_bind run_register (fun _ => ?_)))
        refine run_pure (fun hreg hbody _ hds _ _ _ => ?_)
        intro f' p' c' hc
        cases hc with
        | component => exact every_snip hbody hreg _
        | snippetOf _ b0 _ hb0 => exact hds b0 hb0 _
        | regular _ h => rw [he] at h; cases h
        | dynamic _ _ h => rw [he] at h; cases h
        | boundary _ h => rw [he] at h; cases h
        | head _ h => rw [he] at h; cases h
      · rename_i hp
        refine run_pure (fun hds _ _ _ => ?_)
        intro f' p' c' hc
        cases hc with
        | component _ _ h => exact absurd h hp
        | snippetOf _ b0 _ hb0 => exact hds b0 hb0 _
        | regular _ h => rw [he] at h; cases h
        | dynamic _ _ h => rw [he] at h; cases h
        | boundary _ h => rw [he] at h; cases h
        | head _ h => rw [he] at h; cases h
    · rename_i he
      have fin : ∀ {sns : Ns} {tagE : Js} {attrs : List RAttr} {kids : List RNode}, dynNs f e = some sns →
          Every comps renderCall sn { f.resetC sns with seNs := sns } (.fixed sns) e.children kids →
          Under comps renderCall sn f fns (.element e) [.dynamic sns tagE attrs kids] := by
        intro sns tagE attrs kids hs hk
        refine under_block one (fun f' p' c' hc => ?_)
        cases hc with
        | dynamic _ s _ hs' => rw [hs] at hs'; cases hs'; exact ⟨_, .dynamic .., hk⟩
        | regular _ h => rw [he] at h; cases h
        | component _ h => rw [he] at h; cases h
        | boundary _ h => rw [he] at h; cases h
        | snippetOf _ _ h => rw [he] at h; rcases h with h | h <;> cases h
        | head _ h => rw [he] at h; cases h
      split
      · refine run_bind (run_pure (Q := fun _ => True) trivial) (fun tagE => ?_)
        split
        · rename_i hx
          refine run_bind (run_pure (Q := fun x => x = f.seNs) rfl) (fun sns => ?_)
          refine run_bind run_lift (fun _ => run_bind run_lift (fun attrs => run_bind (hF _ _ _) (fun kids => ?_)))
          refine run_pure (fun hk _ _ hs _ => fin ?_ hk)
          subst hs
          unfold dynNs
          split
          · rfl
          · rename_i h; cases hx.symm.trans h
        · rename_i v hx
          split
          · rename_i t ht
            refine run_bind (run_pure (Q := fun x => dynNs f e = some x) (by
              unfold dynNs
              split
              · rename_i h; cases hx.symm.trans h
              · rename_i v' h; cases hx.symm.trans h; simp only [ht])) (fun sns => ?_)
            refine run_bind run_lift (fun _ => run_bind run_lift (fun attrs => run_bind (hF _ _ _) (fun kids => ?_)))
            exact run_pure (fun hk _ _ hs _ => fin hs hk)
          · intro s a s' h; obtain ⟨_, _, h, _⟩ := lm_bind h; exact (lm_throw h).elim
      · intro s a s' h; obtain ⟨_, _, h, _⟩ := lm_bind h; exact (lm_throw h).elim
    · rename_i he
      split
      · intro s a s' h; obtain ⟨_, _, h, _⟩ := lm_bind h; exact (lm_throw h).elim
      · refine run_bind (run_group _ _) (fun grp => run_bind (hD _ grp e.children) (fun ds => ?_))
        refine run_bind (hF _ _ _) (fun kids => run_pure (fun hk hds _ => ?_))
        intro f' p' c' hc
        cases hc with
        | boundary => rw [hf]; exact every_child hk one (.boundary _ _)
        | snippetOf _ b0 _ hb0 => exact hds b0 hb0 _
        | regular _ h => rw [he] at h; cases h
        | component _ h => rw [he] at h; cases h
        | dynamic _ _ h => rw [he] at h; cases h
        | head _ h => rw [he] at h; cases h
    · exact run_throw
  | _ => simp only [lowerNodeU]; exact run_throw

/-- **Every fragment of a template is lowered, at its place** (sec-whitespace: white space processing is applied to
    every fragment), for every bound of the lowering, by induction on the bound. -/
theorem lower_every : ∀ n, QFrag comps renderCall sn n ∧ QSpec comps renderCall sn n ∧ QDecls comps renderCall sn n ∧
    QRuns comps renderCall sn n ∧ QNode comps renderCall sn n
  | 0 => ⟨fun _ _ _ => by simp only [lowerFragU]; exact run_throw,
      fun _ _ => by simp only [lowerSpecialsU]; exact run_throw,
      fun _ _ _ => by simp only [lowerDeclsU]; exact run_throw,
      fun _ _ _ _ => by simp only [lowerRunsU]; exact run_throw,
      fun _ _ _ _ => by simp only [lowerNodeU]; exact run_throw⟩
  | n + 1 =>
    let ⟨hF, hS, hD, hR, hN⟩ := lower_every n
    ⟨q_frag hD hS hR, q_spec hF hS hR, q_decls hF hD, q_runs hR hN, q_node hF hD⟩

end

end SvelteRender.Pkg02Markup12
