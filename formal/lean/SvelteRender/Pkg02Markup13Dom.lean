/-
  Annex D.6 (SvelteRender), package 02-markup-13: the DOM element of every regular element of a template, with its
  namespace (sec-elementnamespace).

  `compile` is the program that the command `namespaces` runs: the program of `Pkg02Markup12.progCo`, for templates that
  the model reads exactly. `Frag` says that `c` is a fragment, at any depth, of a component of such a program, with the
  nodes `up` that enclose it. `creates`: every regular element of every fragment is one DOM element in every instance of
  the fragment, after `mount` and after every `update`, in the namespace that the lowering computes from the namespace of
  the fragment, between the DOM nodes of the nodes before it and those of the nodes after it, and it contains the DOM
  nodes of its own content.

  Clause references: sec-namespaces, sec-instantiateregularelement, sec-instantiatefragment.
-/
import SvelteRender.Pkg02Markup13Infer

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup12 (Child Below In LoweredAs Pieces Laid cleaned childNodes boundaryNodes run_all lowered_laid
  runs_pieces laid_dom child_kept child_below stripL_append aside_none decls_aside specials_aside dropWhile_drop progCo)
open SvelteRender.Pkg02Markup08 (lm_bind lm_pure lm_throw lm_lift isRun partOf MadeL madeL_append made_element localName)

/-! ## The programs -/

/-- The names of the regular elements that are nodes of a fragment (sec-inferfragmentnamespace step 4). -/
def ownNames (l : List Node) : List String :=
  l.filterMap fun nd => match nd with
    | .element e => if e.form == .regular then some e.name else none
    | _ => none

/-- Whether the content of `svelte:head` has the HTML namespace by steps 3 to 5 of InferFragmentNamespace
    (sec-inferfragmentnamespace), as the lowering assumes, or has no regular element: one of its regular elements is neither
    an SVG nor a MathML element, or both an SVG and a MathML element are among them. `title` elements are no part of it. -/
def headOk (kids : List Node) : Bool :=
  let names := ownNames (kids.filter (fun c => !isTitleNode c))
  names.isEmpty || names.any (fun n => !Markup.svgNames.contains n && !Markup.mathNames.contains n && n != "a") ||
    (names.any Markup.svgNames.contains && names.any Markup.mathNames.contains)

mutual
/-- Whether the regular elements of a fragment, at any depth, have names of regular elements (sec-elements-syntax): the
    names that the model gives to the special elements in the core language (`svelte:head` and others) are not among
    them. The content of `svelte:head` must be `headOk`. -/
def okL : List Node → Bool
  | [] => true
  | n :: ns => okN n && okL ns

/-- `okL` for one node (sec-elements-syntax). -/
def okN : Node → Bool
  | .element ⟨form, name, _, _, kids, _, _⟩ =>
    (form != .regular || (!isSpecialTag name && !isSpecialTag name.toLower)) && (form != .special .head || headOk kids) &&
      okL kids
  | .ifBlock ⟨brs, alt, _⟩ => okB brs && okO alt
  | .eachBlock ⟨_, _, _, _, b, f, _⟩ => okL b && okO f
  | .awaitBlock ⟨_, p, t, c, _⟩ => okO p && okC t && okC c
  | .keyBlock ⟨_, b, _⟩ => okL b
  | .snippetBlock ⟨_, _, _, b, _⟩ => okL b
  | _ => true

/-- `okL` for the branches of an if block (sec-if-block-syntax). -/
def okB : List IfBranch → Bool
  | [] => true
  | ⟨_, b, _⟩ :: rest => okL b && okB rest

/-- `okL` for an optional fragment (sec-fragments-syntax). -/
def okO : Option (List Node) → Bool
  | none => true
  | some b => okL b

/-- `okL` for a clause of an await block (sec-await-block-syntax). -/
def okC : Option AwaitClause → Bool
  | none => true
  | some ⟨_, b, _, _⟩ => okL b
end

theorem okL_mem : ∀ {l : List Node}, okL l = true ↔ ∀ n ∈ l, okN n = true
  | [] => by simp [okL]
  | n :: ns => by simp [okL, okL_mem (l := ns)]

theorem okB_mem {br : IfBranch} : ∀ {brs : List IfBranch}, okB brs = true → br ∈ brs → okL br.body = true
  | ⟨_, b, _⟩ :: rest, h, hm => by
    simp only [okB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact okB_mem h.2 hm

theorem sizeL_mem {n : Node} : ∀ {l : List Node}, n ∈ l → sizeN n < sizeL l
  | x :: l, h => by
    simp only [sizeL]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := sizeL_mem h; omega

theorem sizeL_filter (p : Node → Bool) : ∀ l : List Node, sizeL (l.filter p) ≤ sizeL l
  | [] => Nat.le_refl _
  | x :: l => by
    have := sizeL_filter p l
    simp only [List.filter_cons]
    split <;> simp only [sizeL] <;> omega

theorem okL_filter {p : Node → Bool} {l : List Node} (h : okL l = true) : okL (l.filter p) = true :=
  okL_mem.mpr fun n hn => okL_mem.mp h n (List.mem_filter.mp hn).1

theorem size_element (e : Element) : sizeN (.element e) = 1 + sizeL e.children := by cases e; rfl

theorem ok_element {e : Element} (h : okN (.element e) = true) : okL e.children = true ∧
    (e.form = .regular → isSpecialTag e.name = false ∧ isSpecialTag e.name.toLower = false) := by
  cases e with
  | mk form name sp attrs kids ending span =>
    simp only [okN, Bool.and_eq_true] at h
    refine ⟨h.2, fun hf => ?_⟩
    have hf : form = .regular := hf
    subst hf
    have h1 := h.1.1
    rw [show (ElementForm.regular != ElementForm.regular) = false from rfl, Bool.false_or] at h1
    simpa using h1

theorem ok_head {e : Element} (h : okN (.element e) = true) (hf : e.form = .special .head) : headOk e.children = true := by
  cases e with
  | mk form name sp attrs kids ending span =>
    have hf : form = .special .head := hf
    subst hf
    simp only [okN, Bool.and_eq_true] at h
    have h1 := h.1.2
    rwa [show (ElementForm.special .head != ElementForm.special .head) = false from rfl, Bool.false_or] at h1

/-- A fragment below a node is smaller, and its names are among those of the node (sec-fragments-syntax). -/
theorem child_size {f : FCtx} {fns : Ns} {m : Node} {g : FCtx} {q : PKind} {c : List Node} (h : Child f fns m g q c) :
    sizeL c ≤ sizeN m ∧ (okN m = true → okL c = true) := by
  have elt : ∀ (e : Element) (p : Node → Bool), sizeL (e.children.filter p) ≤ sizeN (.element e) ∧
      (okN (.element e) = true → okL (e.children.filter p) = true) := fun e p =>
    ⟨by have := sizeL_filter p e.children; rw [size_element]; omega, fun h => okL_filter (ok_element h).1⟩
  cases h with
  | regular e he => exact ⟨by rw [size_element]; omega, fun h => (ok_element h).1⟩
  | dynamic e s he hs => exact ⟨by rw [size_element]; omega, fun h => (ok_element h).1⟩
  | component e he hp => exact elt e _
  | boundary e he => exact elt e _
  | head e he ht => exact elt e _
  | snippetOf e b he hb =>
    have h1 := sizeL_mem hb
    refine ⟨?_, fun h => ?_⟩
    · rw [size_element]; cases b; simp only [sizeN] at h1 ⊢; omega
    · have := okL_mem.mp (ok_element h).1 _ hb
      cases b; exact this
  | ifBranch b br hb =>
    obtain ⟨brs, alt, _⟩ := b
    have hb : br ∈ brs := hb
    have h1 := sizeB_mem hb
    refine ⟨by simp only [sizeN]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact okB_mem h.1 hb
  | ifElse b _ hn ha =>
    obtain ⟨brs, alt, _⟩ := b
    have ha : alt = some c := ha
    subst ha
    refine ⟨by simp only [sizeN, sizeO]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact h.2
  | eachBody b =>
    obtain ⟨_, _, _, _, b, f, _⟩ := b
    refine ⟨by simp only [sizeN]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact h.1
  | eachElse b _ hx =>
    obtain ⟨_, _, _, _, b, f, _⟩ := b
    have hx : f = some c := hx
    subst hx
    refine ⟨by simp only [sizeN, sizeO]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact h.2
  | keyBody b =>
    obtain ⟨_, b, _⟩ := b
    exact ⟨by simp only [sizeN]; omega, fun h => h⟩
  | pending b _ hp =>
    obtain ⟨_, p, t, k, _⟩ := b
    have hp : p = some c := hp
    subst hp
    refine ⟨by simp only [sizeN, sizeO]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact h.1.1
  | thenBody b k hc =>
    obtain ⟨_, p, t, k', _⟩ := b
    have hc : t = some k := hc
    subst hc
    obtain ⟨_, b, _, _⟩ := k
    refine ⟨by simp only [sizeN, sizeC]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact h.1.2
  | catchBody b k hc =>
    obtain ⟨_, p, t, k', _⟩ := b
    have hc : k' = some k := hc
    subst hc
    obtain ⟨_, b, _, _⟩ := k
    refine ⟨by simp only [sizeN, sizeC]; omega, fun h => ?_⟩
    simp only [okN, Bool.and_eq_true] at h; exact h.2
  | snippet b =>
    obtain ⟨_, _, _, b, _⟩ := b
    exact ⟨by simp only [sizeN]; omega, fun h => h⟩

/-- A list of components: the name, the props and the template of each (sec-component-instantiation). -/
abbrev Comps := List (String × List (String × Option Js) × List Node)

/-- The program of the command `namespaces` (sec-annex-d-render-core): `Pkg02Markup12.progCo` for templates of at most
    `limit` nodes, whose walks of InferFragmentNamespace are exact (`leaves_eq`), with names of regular elements. Content of
    `svelte:head` that has only SVG or only MathML elements is rejected: the lowering takes the namespace of this fragment as
    HTML, while InferFragmentNamespace gives SVG or MathML. -/
def compile (co : Rows.CompileRun) (rc : Js → Option (String × List Js × Bool)) (comps : Comps) : Except String Prog :=
  if comps.all (fun c => decide (sizeL c.2.2 ≤ limit) && okL c.2.2) then progCo co rc comps
  else throw "a template is too large, a regular element has the name of a special element, or svelte:head has only SVG or MathML elements"

/-- `c` is a fragment, at any depth, of the template `tmpl` of the component `name` of a program `P` compiled with the
    compile options `co`; the nodes `up` enclose it, innermost first, `g` is its context and `q` its parent
    (sec-fragments-syntax, sec-inferfragmentnamespace). -/
structure Frag (co : Rows.CompileRun) (rc : Js → Option (String × List Js × Bool)) (comps : Comps) (P : Prog)
    (name : String) (tmpl up : List Node) (g : FCtx) (q : PKind) (c : List Node) : Prop where
  prog : compile co rc comps = .ok P
  mem : ∃ props, (name, props, tmpl) ∈ comps
  inside : Inside (Rows.rootCtxCo co tmpl) .rootLike tmpl up g q c

section
variable {co : Rows.CompileRun} {rc : Js → Option (String × List Js × Bool)} {comps : Comps} {P : Prog} {name : String}
  {tmpl up : List Node} {g : FCtx} {q : PKind} {c : List Node}

theorem Frag.progCo (h : Frag co rc comps P name tmpl up g q c) : progCo co rc comps = .ok P ∧
    sizeL tmpl ≤ limit ∧ okL tmpl = true := by
  have h1 := h.prog
  unfold compile at h1
  split at h1
  · rename_i h2
    obtain ⟨props, hm⟩ := h.mem
    have := List.all_eq_true.mp h2 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨h1, this⟩
  · cases h1

theorem inside_size {f0 : FCtx} {p0 : PKind} {l0 : List Node} (h : Inside f0 p0 l0 up g q c) :
    sizeL c ≤ sizeL l0 ∧ (okL l0 = true → okL c = true) := by
  induction h with
  | root => exact ⟨Nat.le_refl _, id⟩
  | step _ hm hs ih =>
    have h1 := child_size hs.child
    have h2 := sizeL_mem hm
    exact ⟨by omega, fun h => h1.2 (okL_mem.mp (ih.2 h) _ hm)⟩

/-- The walk of the lowering is exact in every fragment of the program (sec-inferfragmentnamespace). -/
theorem Frag.size (h : Frag co rc comps P name tmpl up g q c) : sizeL c ≤ limit := by
  have h1 := (inside_size h.inside).1
  have h2 := h.progCo.2.1
  omega

theorem Frag.ok (h : Frag co rc comps P name tmpl up g q c) : okL c = true := (inside_size h.inside).2 h.progCo.2.2

/-- The context of every fragment describes the nodes that enclose it (sec-namespace-classification). -/
theorem Frag.ctx (h : Frag co rc comps P name tmpl up g q c) : Ctx (Rows.resolveRun co tmpl).ns g up := inside_ctx h.inside

/-- A fragment directly below a node of a fragment (sec-fragments-syntax). -/
theorem Frag.step (h : Frag co rc comps P name tmpl up g q c) {m : Node} (hm : m ∈ c) {ms : List Node} {g' : FCtx}
    {q' : PKind} {c' : List Node} (hs : Step g (fragNs g.cls g.inh q c) m ms g' q' c') :
    Frag co rc comps P name tmpl (ms ++ up) g' q' c' := ⟨h.prog, h.mem, .step h.inside hm hs⟩

/-! ## The DOM of an element -/

/-- The fragment `c` with the context `g` and the parent `q` is at a place of the component `name` of the program `P`, as
    the nodes `oc` of the core language, which are its lowering (sec-instantiatefragment). -/
def Place (names : List String) (rc : Js → Option (String × List Js × Bool)) (P : Prog) (name : String) (g : FCtx)
    (q : PKind) (c : List Node) (oc : List RNode) : Prop :=
  ∃ d, (name, d) ∈ P.comps ∧ (oc = d.body ∨ In P.snippets d.body oc) ∧ LoweredAs names rc g q c oc

/-- Every fragment of every component is in the program, at its place (sec-instantiatefragment). -/
theorem Frag.place (h : Frag co rc comps P name tmpl up g q c) : ∃ oc, Place (comps.map (·.1)) rc P name g q c oc := by
  obtain ⟨as, hb⟩ := h.inside.toBelow
  obtain ⟨props, hm⟩ := h.mem
  have hp := h.progCo.1
  unfold Pkg02Markup12.progCo at hp
  obtain ⟨⟨cs, st⟩, h1, hp⟩ := E.bind_ok hp
  cases E.pure_ok hp
  obtain ⟨-, h2⟩ := run_all (co := co) (renderCall := rc) _ st.snippets comps {} cs st h1 (fun _ h => h)
  obtain ⟨body, h3, h4⟩ := h2 name props tmpl hm
  obtain ⟨oc, h5, h6⟩ := h4 as g q c hb
  exact ⟨oc, _, h3, h6.imp (·.2) id, h5⟩

/-- The context and the parent of the content of a regular element of a fragment of namespace `fns`
    (sec-instantiateregularelement). -/
abbrev contentCtx (g : FCtx) (fns : Ns) (e : Element) : FCtx :=
  g.inside e.name (elemNs e.name fns g.encl) (ofM (Markup.childNs e.name (clsU g.cls e.name e.children)))

/-- The parent of the content of a regular element (sec-inferfragmentnamespace step 1). -/
abbrev contentParent (g : FCtx) (e : Element) : PKind := .regular e.name (clsU g.cls e.name e.children)

/-- The DOM nodes `ds` of a fragment in the scope `sc`, whose nodes after white space processing are `pre`, the regular
    element `e` and `post` (sec-instantiatefragment, sec-instantiateregularelement): those of `pre`, one element in the
    namespace `ns` with the attributes `d` and the children `kids`, and those of `post`. The attributes, the children and
    the nodes before and after are those of the scope `sc`: after an update, of the current state. -/
structure ElemDom {V : Type} (names : List String) (rc : Js → Option (String × List Js × Bool)) (P : Prog) (C : RCtx V)
    (g : FCtx) (fns : Ns) (pre : List Node) (e : Element) (post : List Node) (ns : Ns) (sc : Scope V)
    (ds ds1 : List (Tree V)) (d : EData V) (kids ds2 : List (Tree V)) : Prop where
  eq : ds = ds1 ++ .elem ns (localName e.name ns) d kids :: ds2
  before : Pieces names rc P C sc pre ds1
  behind : Pieces names rc P C sc post ds2
  data : ∃ attrs, lowerAttrs e.attributes = .ok attrs ∧ attrsOf C false sc attrs = .ok d
  content : ∃ kc ks s1, LoweredAs names rc (contentCtx g fns e) (contentParent g e) e.children kc ∧
    fragScope C sc kc = .ok s1 ∧ MadeL P C s1 kc ks ∧ kids = Tree.stripL (Inst.viewL ks) ∧
    Pieces names rc P C s1 (cleaned (contentCtx g fns e) (contentParent g e) e.children) kids

/-- The program creates the regular element `e` of the fragment `c` in the namespace `ns` (ns.element): the fragment is in
    the program, `e` is among its nodes, and in every instance of the fragment, after `mount` and after every `update`
    (`MadeL`), its DOM has an element for `e` with this namespace, at its place. -/
def Creates (names : List String) (rc : Js → Option (String × List Js × Bool)) (P : Prog) (name : String) (g : FCtx)
    (q : PKind) (c : List Node) (e : Element) (ns : Ns) : Prop :=
  .element e ∈ cleaned g q c ∧ ∃ oc, Place names rc P name g q c oc ∧
    ∀ (V : Type) (C : RCtx V) (sc : Scope V) (is : List (Inst V)), MadeL P C sc oc is →
      ∀ pre post, cleaned g q c = pre ++ .element e :: post →
        ∃ ds1 d kids ds2, ElemDom names rc P C g (fragNs g.cls g.inh q c) pre e post ns sc
          (Tree.stripL (Inst.viewL is)) ds1 d kids ds2

theorem takeWhile_stop {nd : Node} (h : isRun nd = false) (b : List Node) : ∀ a : List Node,
    (a ++ nd :: b).takeWhile isRun = a.takeWhile isRun ∧
      (a ++ nd :: b).dropWhile isRun = a.dropWhile isRun ++ nd :: b
  | [] => by simp [h]
  | x :: a => by
    obtain ⟨h1, h2⟩ := takeWhile_stop h b a
    by_cases hx : isRun x = true <;> simp [hx, h1, h2]

theorem lm_mk {α β : Type} {m : LM α} {k : α → LM β} {s s1 : LState} {a : α} {r : Except String (β × LState)}
    (h1 : m s = .ok (a, s1)) (h2 : k a s1 = r) : (m >>= k) s = r := by
  change (StateT.bind m k) s = r
  simp only [StateT.bind, h1]; exact h2

theorem run_split {names : List String} {n : Nat} {f : FCtx} {fns : Ns} {nd : Node} (hr : isRun nd = false)
    {post : List Node}
    (ih : ∀ (pre : List Node) {s s' : LState} {out : List RNode},
      lowerRunsU names rc n f fns (pre ++ nd :: post) s = .ok (out, s') →
        ∃ o1 r o2 m1 m2 s1 s2, out = o1 ++ r ++ o2 ∧ lowerRunsU names rc n f fns pre s = .ok (o1, s1) ∧
          lowerNodeU names rc m1 f fns nd s1 = .ok (r, s2) ∧ lowerRunsU names rc m2 f fns post s2 = .ok (o2, s'))
    (Q : Node → Bool) (G : Node → Option TPart) (hQ : ∀ x, Q x = isRun x) (L pre : List Node) (hL : L = pre ++ nd :: post)
    {s s' : LState} {out : List RNode}
    (h : (do
        let tail ← lowerRunsU names rc n f fns (List.drop (List.takeWhile Q L).length L)
        pure (RNode.text (List.filterMap G (List.takeWhile Q L)) :: tail)) s = .ok (out, s')) :
    ∃ o1 r o2 m1 m2 s1 s2, out = o1 ++ r ++ o2 ∧ (do
        let tail ← lowerRunsU names rc n f fns (List.drop (List.takeWhile Q pre).length pre)
        pure (RNode.text (List.filterMap G (List.takeWhile Q pre)) :: tail)) s = .ok (o1, s1) ∧
      lowerNodeU names rc m1 f fns nd s1 = .ok (r, s2) ∧ lowerRunsU names rc m2 f fns post s2 = .ok (o2, s') := by
  obtain rfl : Q = isRun := funext hQ
  subst hL
  obtain ⟨tail, s0, ht, h⟩ := lm_bind h
  obtain ⟨rfl, rfl⟩ := lm_pure h
  rw [← dropWhile_drop, (takeWhile_stop hr post pre).2] at ht
  obtain ⟨o1, r, o2, m1, m2, s1, s2, rfl, h1, h2, h3⟩ := ih _ ht
  refine ⟨_ :: o1, r, o2, m1, m2, s1, s2, rfl, ?_, h2, h3⟩
  rw [← dropWhile_drop, (takeWhile_stop hr post pre).1]
  exact lm_mk h1 rfl

/-- **The nodes of a fragment are lowered one by one** (sec-instantiatefragment): what is lowered for a node that is not a
    text or an expression tag is between what is lowered for the nodes before it and for the nodes after it. -/
theorem runs_split {names : List String} {f : FCtx} {fns : Ns} {nd : Node} (hr : isRun nd = false) {post : List Node} :
    ∀ (n : Nat) (pre : List Node) {s s' : LState} {out : List RNode},
      lowerRunsU names rc n f fns (pre ++ nd :: post) s = .ok (out, s') →
        ∃ o1 r o2 m1 m2 s1 s2, out = o1 ++ r ++ o2 ∧ lowerRunsU names rc n f fns pre s = .ok (o1, s1) ∧
          lowerNodeU names rc m1 f fns nd s1 = .ok (r, s2) ∧ lowerRunsU names rc m2 f fns post s2 = .ok (o2, s')
  | 0, _, _, _, _, h => by simp only [lowerRunsU] at h; exact (lm_throw h).elim
  | n + 1, [], s, s', out, h => by
    rw [List.nil_append] at h
    simp only [lowerRunsU] at h
    split at h
    · cases hr
    · cases hr
    · obtain ⟨r, s2, h1, h⟩ := lm_bind h
      obtain ⟨tail, s3, h2, h⟩ := lm_bind h
      obtain ⟨rfl, rfl⟩ := lm_pure h
      exact ⟨[], r, tail, n, n, s, s2, rfl, rfl, h1, h2⟩
  | n + 1, x :: pre, s, s', out, h => by
    rw [List.cons_append] at h
    have Q : ∀ x : Node, (match x with | .text _ | .expressionTag _ => true | _ => false) = isRun x := fun x => by
      cases x <;> rfl
    cases x with
    | text t => simp only [lowerRunsU] at h ⊢; exact run_split hr (runs_split hr n) _ _ Q _ (_ :: pre) rfl h
    | expressionTag t => simp only [lowerRunsU] at h ⊢; exact run_split hr (runs_split hr n) _ _ Q _ (_ :: pre) rfl h
    | _ =>
      simp only [lowerRunsU] at h ⊢
      obtain ⟨r0, s1, h3, h⟩ := lm_bind h
      obtain ⟨tail, _, h4, h⟩ := lm_bind h
      obtain ⟨rfl, rfl⟩ := lm_pure h
      obtain ⟨o1, r, o2, m1, m2, s2, s3, rfl, h5, h6, h7⟩ := runs_split hr n pre h4
      refine ⟨r0 ++ o1, r, o2, m1, m2, s2, s3, by simp [List.append_assoc], ?_, h6, h7⟩
      refine lm_mk h3 ?_
      exact lm_mk h5 rfl

/-- What a regular element is lowered to (sec-instantiateregularelement): one element with the namespace of
    ElementNamespace, and its content as the fragment of its children. -/
theorem lower_element {names : List String} {n : Nat} {f : FCtx} {fns : Ns} {e : Element} (he : e.form = .regular)
    {s s' : LState} {r : List RNode} (h : lowerNodeU names rc n f fns (.element e) s = .ok (r, s')) :
    ∃ attrs kids, r = [.element (elemNs e.name fns f.encl) (localName e.name (elemNs e.name fns f.encl)) attrs kids] ∧
      lowerAttrs e.attributes = .ok attrs ∧ LoweredAs names rc (contentCtx f fns e) (contentParent f e) e.children kids := by
  cases n with
  | zero => simp only [lowerNodeU] at h; exact (lm_throw h).elim
  | succ n =>
    simp only [lowerNodeU, he] at h
    obtain ⟨_, _, _, h⟩ := lm_bind h
    obtain ⟨attrs, _, h1, h⟩ := lm_bind h
    obtain ⟨kids, _, h2, h⟩ := lm_bind h
    obtain ⟨rfl, _⟩ := lm_pure h
    refine ⟨attrs, kids, ?_, (lm_lift h1).1, n, _, _, h2⟩
    congr 2
    unfold localName
    cases elemNs e.name fns f.encl <;> rfl

/-- **Every regular element of every fragment is created, in the namespace that ElementNamespace gives for the namespace of
    its fragment** (ns.element), in every instance, after the mount and after every update. -/
theorem creates (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c) (he : e.form = .regular) :
    Creates (comps.map (·.1)) rc P name g q c e (elemNs e.name (fragNs g.cls g.inh q c) g.encl) := by
  obtain ⟨oc, hpl⟩ := h.place
  have hk : .element e ∈ cleaned g q c :=
    (child_kept (Child.regular (f := g) (fns := fragNs g.cls g.inh q c) e he) (fun _ h => by cases h)
      (fun e' h => by cases h; rw [he]; simp) _ hm).1
  refine ⟨hk, oc, hpl, fun V C sc is hi pre post hc => ?_⟩
  obtain ⟨d, _, _, n, s, s', hl⟩ := hpl
  cases n with
  | zero => simp only [lowerFragU] at hl; exact (lm_throw hl).elim
  | succ n =>
    simp only [lowerFragU] at hl
    obtain ⟨_, _, _, hl⟩ := lm_bind hl
    obtain ⟨decls, _, hd, hl⟩ := lm_bind hl
    obtain ⟨specials, _, hs, hl⟩ := lm_bind hl
    obtain ⟨body, _, hb, hl⟩ := lm_bind hl
    obtain ⟨rfl, _⟩ := lm_pure hl
    obtain ⟨i1, i2, rfl, h1, h2⟩ := madeL_append hi
    have hc' : cleanN (wctx g (fragNs g.cls g.inh q c)) c = pre ++ .element e :: post := hc
    rw [hc'] at hb
    obtain ⟨o1, r, o2, m1, m2, s1, s2, rfl, h3, h4, h5⟩ := runs_split (nd := .element e) rfl n pre hb
    obtain ⟨i3, i4, rfl, h6, h7⟩ := madeL_append h2
    obtain ⟨i5, i6, rfl, h8, h9⟩ := madeL_append h6
    obtain ⟨attrs, kc, rfl, h10, h11⟩ := lower_element he h4
    cases h9 with
    | cons hx hn =>
      cases hn
      obtain ⟨id, d, ks, s3, rfl, h12, h13, h14⟩ := made_element hx
      have hnm := (ok_element (okL_mem.mp h.ok _ hm)).2 he
      have hsp : isSpecialTag (localName e.name (elemNs e.name (fragNs g.cls g.inh q c) g.encl)) = false := by
        unfold localName; split
        · exact hnm.2
        · exact hnm.1
      refine ⟨_, d, Tree.stripL (Inst.viewL ks), _, ⟨?_, runs_pieces n h3 h8, runs_pieces m2 h5 h7, ⟨attrs, h10, h12⟩,
        kc, ks, s3, h11, h13, h14, rfl, laid_dom (lowered_laid h11) h14⟩⟩
      have ha : Tree.stripL (Inst.viewL i1) = [] := aside_none (fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact decls_aside _ hd r hr
        · exact specials_aside _ hs r hr) h1
      simp only [viewL_append, stripL_append, ha, List.nil_append, List.append_assoc]
      congr 1
      have hsp' : isSpecialTag (localName e.name (elemNs e.name (fragNs g.cls g.inh q c) (g.below (fragNs g.cls g.inh q c)).encl)) = false := hsp
      simp only [Inst.viewL, Inst.view, Tree.stripL, Tree.strip, List.append_nil, List.cons_append,
        List.nil_append, hsp', Bool.false_eq_true, ite_false]
      rfl

end

end SvelteRender.Pkg02Markup13
