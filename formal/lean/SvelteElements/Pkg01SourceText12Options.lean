/-
  Annex D.12 (SvelteElements), package "01-source-text-12": `<svelte:options>` and the option `namespace`.

  * `options_no_output` (options.element.no-output): apart from the options that it sets, a
    `<svelte:options>` element has no effect on what is rendered: the result is that of the source without
    it, on the client, on the server and after every update; `options_shows_nothing`: it gives no token;
  * `namespace_uri` (options.element.namespace-uri): a source with a namespace URI renders as the source with
    the short name; `uri_accepted`: SvelteOptionsRecord accepts both URIs and reads the short names;
  * `root_undetermined`, `block_undetermined`, `regular_unaffected`, `svg_math_unaffected`
    (options.namespace): the namespace of a root fragment, with the case of a top-level `svelte:element` in
    `render_shows` (`Known.ns`).
-/
import SvelteElements.Pkg01SourceText12Reqs
import SvelteStatic.Pkg01SourceText09

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V) (co : CompileRun)

/-! ## `<svelte:options>` renders nothing -/

/-- Whether a node is a `<svelte:options>` element. -/
def isOptions : Node → Bool
  | .element e => e.form == .options
  | _ => false

/-- A source without its `<svelte:options>` elements. -/
def noOptions (ns : List Node) : List Node := ns.filter fun n => !isOptions n

theorem opt_form {e : Element} (h : isOptions (.element e) = true) : e.form = .options := by
  simp only [isOptions] at h
  revert h
  cases e.form <;> intro h <;> first | rfl | cases h

theorem noOpt_cons (n : Node) (ns : List Node) :
    noOptions (n :: ns) = if isOptions n then noOptions ns else n :: noOptions ns := by
  unfold noOptions; rw [List.filter_cons]; cases isOptions n <;> rfl

theorem noOpt_step1 (c : Markup.WCtx) (ns : List Node) : step1N c (noOptions ns) = step1N c ns := by
  unfold step1N noOptions
  rw [List.filter_filter]
  apply List.filter_congr
  intro n _
  cases h : isOptions n with
  | false => simp
  | true =>
    cases n <;> first | cases h | skip
    rename_i e _
    have : proj (.element e) = .hidden := by
      have h1 : inPlace (.element e) = false := by
        have : (e.form == .options) = true := h
        simp only [inPlace, this, Bool.not_true, Bool.and_false]
      simp only [proj, h1]; rfl
    simp [this]

theorem noOpt_clean (f : FCtx) (fns : Ns) (ns : List Node) :
    cleanC cfg f fns (noOptions ns) = cleanC cfg f fns ns := by
  unfold cleanC cleanN
  rw [noOpt_step1]

theorem noOpt_snips : ∀ ns : List Node, snipsOf (noOptions ns) = snipsOf ns
  | [] => rfl
  | n :: ns => by
    rw [noOpt_cons]
    split
    · rename_i h
      cases n <;> first | cases h | skip
      simp [snipsOf, noOpt_snips ns]
    · cases n <;> simp [snipsOf, noOpt_snips ns]

theorem noOpt_const : ∀ (ns : List Node) (sc : EScope V), constScope cfg sc (noOptions ns) = constScope cfg sc ns
  | [], _ => rfl
  | n :: ns, sc => by
    rw [noOpt_cons]
    split
    · rename_i h
      cases n <;> first | cases h | skip
      simp [constScope, noOpt_const ns]
    · cases n <;> simp [constScope, noOpt_const ns]

theorem noOpt_fragSc (f : FCtx) (sc : EScope V) (ns : List Node) :
    fragSc cfg f sc (noOptions ns) = fragSc cfg f sc ns := by
  unfold fragSc
  rw [noOpt_const, noOpt_snips]

/-- A node of the namespace inference that says nothing. -/
def isOther : Markup.NNode → Bool
  | .other => true
  | _ => false

theorem filter_other (l : List Markup.NNode) :
    (.other :: l).filter (fun n => !isOther n) = l.filter fun n => !isOther n := rfl

theorem filter_not (n : Markup.NNode) (h : isOther n = false) (l : List Markup.NNode) :
    (n :: l).filter (fun n => !isOther n) = n :: l.filter fun n => !isOther n := by
  rw [List.filter_cons, h]; rfl

theorem walk_other : ∀ (l : List Markup.NNode) (s : Markup.WSt),
    ((l.filter fun n => !isOther n).flatMap Markup.leavesOf).foldl Markup.walkLeaf s =
      (l.flatMap Markup.leavesOf).foldl Markup.walkLeaf s
  | [], _ => rfl
  | n :: l, s => by
    have ih := walk_other l
    cases n with
    | other =>
      have : Markup.walkLeaf s .other = s := by
        cases s with
        | ns k => cases k <;> rfl
        | _ => rfl
      rw [filter_other, ih, List.flatMap_cons, List.foldl_append]
      show _ = List.foldl _ (Markup.walkLeaf s .other) _
      rw [this]
    | _ => rw [filter_not _ rfl, List.flatMap_cons, List.flatMap_cons, List.foldl_append, List.foldl_append, ih]

theorem top_other (inh : Markup.Ns) : ∀ (l : List Markup.NNode) (r : Option Markup.Ns),
    Markup.inferTop inh r (l.filter fun n => !isOther n) = Markup.inferTop inh r l
  | [], _ => rfl
  | n :: l, r => by
    have ih := top_other inh l
    cases n with
    | other => rw [filter_other, ih]; simp only [Markup.inferTop]
    | elem nm c => rw [filter_not _ rfl]; cases c <;> simp only [Markup.inferTop, ih]
    | _ => rw [filter_not _ rfl]; simp only [Markup.inferTop, ih]

theorem infer_other (inh : Markup.Ns) (p : Markup.Parent) (l : List Markup.NNode) :
    Markup.inferNs inh p (l.filter fun n => !isOther n) = Markup.inferNs inh p l := by
  cases p with
  | regular _ _ => rfl
  | rootLike =>
    simp only [Markup.inferNs, Markup.walk, walk_other, top_other]
  | block => simp only [Markup.inferNs, top_other]

theorem noOpt_map (c : ClsCtx) (ns : List Node) :
    ((noOptions ns).map (nnodeOf c 100000)).filter (fun n => !isOther n) =
      (ns.map (nnodeOf c 100000)).filter fun n => !isOther n := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [noOpt_cons]
    split
    · rename_i h
      cases n <;> first | cases h | skip
      rename_i e
      have : nnodeOf c 100000 (.element e) = .other := by simp [nnodeOf, opt_form h]
      rw [List.map_cons, this, filter_other]; exact ih
    · simp only [List.map_cons, List.filter_cons, ih]

theorem noOpt_fragNs (c : ClsCtx) (inh : Ns) (p : PKind) (ns : List Node) :
    fragNs c inh p (noOptions ns) = fragNs c inh p ns := by
  cases p with
  | regular _ _ => rfl
  | fixed _ => rfl
  | rootLike => simp only [fragNs]; rw [← infer_other, noOpt_map, infer_other]
  | block => simp only [fragNs]; rw [← infer_other, noOpt_map, infer_other]

/-- A part whose `<svelte:options>` elements are left out renders the same. -/
theorem noOpt_part (mk : Creator) (n : Nat) (q : Part V) :
    evF cfg co mk n { q with body := noOptions q.body } = evF cfg co mk n q := by
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : partNs { q with body := noOptions q.body } = partNs q := noOpt_fragNs _ _ _ _
    have h2 : partNodes cfg { q with body := noOptions q.body } = partNodes cfg q := by
      unfold partNodes; rw [h1]; exact noOpt_clean cfg _ _ _
    simp only [evF]
    rw [h1, h2, noOpt_fragSc]

/-- The root context for given resolved options. -/
def optF (o : RunOptions) : FCtx :=
  { inh := o.ns, cls := { seCls := clsOfNs o.ns }, seNs := o.ns, optNs := o.ns, preserve := o.preserveWhitespace }

/-- The template of a source with given resolved options. -/
def optQ (o : RunOptions) (src : List Node) (sc : EScope V) : Part V := ⟨.br 0, optF o, .rootLike, sc, src⟩

/-- **A `<svelte:options>` element renders nothing** (options.element.no-output): what a component renders is
    what its source without `<svelte:options>` renders with the resolved options, whatever the way in which
    nodes are created. -/
theorem options_no_output (mk : Creator) (n : Nat) (src : List Node) (sc : EScope V) :
    render cfg co mk n src sc = evF cfg co mk n (optQ (resolveRun co src) (noOptions src) sc) :=
  (noOpt_part cfg co mk n (optQ (resolveRun co src) src sc)).symm

/-- What a component renders depends on its `<svelte:options>` elements only through the resolved options. -/
theorem options_only (mk : Creator) (n : Nat) {src src' : List Node} (sc : EScope V)
    (h1 : noOptions src = noOptions src') (h2 : resolveRun co src = resolveRun co src') :
    render cfg co mk n src sc = render cfg co mk n src' sc := by
  rw [options_no_output, options_no_output, h1, h2]

/-- **A `<svelte:options>` element gives no token** (options.element.no-output), at any place. -/
theorem options_shows_nothing (W : Known) {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element}
    (he : e.form = .options) {a : List (Tok V)} (h : SOne cfg co W f fns sc (.element e) a) : a = [] := by
  cases h with
  | hidden => rfl
  | elem _ _ _ _ _ _ h => rw [he] at h; cases h
  | dyn _ _ _ _ _ _ _ _ h => rw [he] at h; cases h
  | dynNone => rfl
  | parts _ _ _ _ _ _ h => simp only [isBlk, he] at h; cases h

/-! ## The namespace URIs -/

/-- The short name of a namespace URI. -/
def shortNs (s : String) : String :=
  if s = "http://www.w3.org/2000/svg" then "svg"
  else if s = "http://www.w3.org/1998/Math/MathML" then "mathml" else s

/-- A `namespace` attribute with a namespace URI, with the short name instead. -/
def shortItem : AttrItem → AttrItem
  | .attribute a => match a.value with
    | .chunks q [.text raw d sp] => if a.name == "namespace" then
        .attribute { a with value := .chunks q [.text raw (shortNs d) sp] } else .attribute a
    | _ => .attribute a
  | it => it

/-- A source whose `<svelte:options>` elements have the short name instead of a namespace URI. -/
def shortSrc (src : List Node) : List Node := src.map fun n => match n with
  | .element e => if e.form == .options then .element { e with attributes := e.attributes.map shortItem } else n
  | n => n

theorem ns_short (q : Quote) (raw d : String) (sp : Span) :
    nsOfValue (.chunks q [.text raw (shortNs d) sp]) = nsOfValue (.chunks q [.text raw d sp]) := by
  unfold shortNs
  split
  · rename_i h; subst h; rfl
  · split
    · rename_i h; subst h; rfl
    · rfl

theorem step_short (r : RecordRun) (it : AttrItem) : recordStep r (shortItem it) = recordStep r it := by
  cases it with
  | «attribute» a =>
    simp only [shortItem]
    split
    · rename_i q raw d sp hv
      split
      · rename_i hn
        simp only [recordStep, hn, ite_true, hv, ns_short]
      · rfl
    · rfl
  | _ => rfl

theorem optionAttrs_short (src : List Node) : optionAttrs (shortSrc src) = (optionAttrs src).map shortItem := by
  unfold optionAttrs shortSrc
  induction src with
  | nil => rfl
  | cons n src ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
    congr 1
    cases n <;> first | rfl | skip
    rename_i e
    cases h : (e.form == .options) <;> simp [h]

theorem resolve_short (src : List Node) : resolveRun co (shortSrc src) = resolveRun co src := by
  have : recordOpts (shortSrc src) = recordOpts src := by
    unfold recordOpts
    rw [optionAttrs_short, List.foldl_map]
    congr 1
    funext r it; exact step_short r it
  unfold resolveRun
  rw [this]

theorem noOpt_short (src : List Node) : noOptions (shortSrc src) = noOptions src := by
  induction src with
  | nil => rfl
  | cons n src ih =>
    have hc : shortSrc (n :: src) = (match n with
      | .element e => if e.form == .options then .element { e with attributes := e.attributes.map shortItem } else n
      | n => n) :: shortSrc src := rfl
    rw [hc, noOpt_cons, noOpt_cons, ih]
    cases n <;> first | rfl | skip
    rename_i e
    cases h : (e.form == .options) <;> simp [isOptions, h]

/-- **A namespace URI has the meaning of the short name** (options.element.namespace-uri): for every source,
    writing `svg` or `mathml` instead of the URI in the `namespace` attribute changes nothing that is
    rendered, on the client with both values of `fragments` and on the server. -/
theorem namespace_uri (mk : Creator) (n : Nat) (src : List Node) (sc : EScope V) :
    render cfg co mk n src sc = render cfg co mk n (shortSrc src) sc ∧
      serverHtml cfg co n src sc = serverHtml cfg co n (shortSrc src) sc := by
  have h : ∀ mk, render cfg co mk n src sc = render cfg co mk n (shortSrc src) sc := fun mk =>
    options_only cfg co mk n sc (noOpt_short src).symm (resolve_short co src).symm
  exact ⟨h mk, by unfold serverHtml; rw [h]⟩

/-- The same for a run with updates. -/
theorem namespace_uri_run (mk : Creator) (n : Nat) (src : List Node) (scs : List (EScope V)) (p len : Nat) :
    runO cfg co mk n src scs p len = runO cfg co mk n (shortSrc src) scs p len := by
  have h : ∀ scs, renders cfg co mk n src scs = renders cfg co mk n (shortSrc src) scs := by
    intro scs
    induction scs with
    | nil => rfl
    | cons sc scs ih => simp only [renders, ih, (namespace_uri cfg co mk n src sc).1]
  unfold runO; rw [h]

open SvelteStatic SvelteStatic.Pkg01SourceText09 in
/-- **The namespace URIs are accepted** (options.element.namespace-uri): SvelteOptionsRecord reads a
    `namespace` attribute whose static value is one of the URIs as the short name, without an error. -/
theorem uri_accepted (y : XCtx) (r : Record) (a : Attribute) (hn : a.name = "namespace") (s : String)
    (hs : s = "http://www.w3.org/2000/svg" ∨ s = "http://www.w3.org/1998/Math/MathML")
    (hv : y.x.staticOptionValue a.value = .str s) :
    readItem y r (.attribute a) = .ok { r with namespace_ := some (shortNs s) } ∧
      ∀ k, ¬ItemError y (.attribute a) k := by
  have h : readItem y r (.attribute a) = .ok { r with namespace_ := some (shortNs s) } := by
    rcases hs with rfl | rfl <;> simp [readItem, hn, hv, namespaceOf, shortNs]
  exact ⟨h, fun k hk => by
    obtain ⟨l, h1, h2⟩ := staticValue_exists y.x a.value
    rw [hv] at h2
    have hl := shows_str h2
    subst hl
    cases hk <;> simp_all [optionNames, booleanNames]
    rename_i l h3 h4
    have := staticValue_unique h1 h4
    subst this
    rcases hs with rfl | rfl <;> simp_all [namespaceValues]⟩

/-! ## The option `namespace` -/

/-- With the compile option `namespace: n` and no `namespace` attribute, every component resolves to `n`. -/
theorem known_compile {W : Known} {n : Ns} (hc : co.ns = some n) (hw : W = { ns := some n })
    {src : List Node} (h : ∀ s ∈ src :: cfg.comps.map (·.2.body), (recordOpts s).ns = none) :
    AllOK cfg co W src := by
  subst hw
  have one : ∀ s, (recordOpts s).ns = none → SrcOK co { ns := some n } s := by
    intro s hs
    refine ⟨fun m hm => ?_, fun hp => (by cases hp)⟩
    cases hm
    rw [resolveRun_ns_compile co s hs, hc]; rfl
  exact ⟨one _ (h _ List.mem_cons_self), fun p hp =>
    one _ (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))⟩

/-- With the compile option `preserveWhitespace: true` and no such attribute, every component preserves white
    space. -/
theorem known_preserve {W : Known} (hc : co.preserveWhitespace = some true) (hw : W = { pw := true })
    {src : List Node} (h : ∀ s ∈ src :: cfg.comps.map (·.2.body), (recordOpts s).preserveWhitespace = none) :
    AllOK cfg co W src := by
  subst hw
  have one : ∀ s, (recordOpts s).preserveWhitespace = none → SrcOK co { pw := true } s := by
    intro s hs
    refine ⟨fun m hm => (by cases hm), fun _ => ?_⟩
    rw [resolveRun_pw_compile co s hs, hc]; rfl
  exact ⟨one _ (h _ List.mem_cons_self), fun p hp =>
    one _ (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))⟩

/-- No element is reached in a node, going into `if`, `each`, `await` and `key` blocks: neither a regular
    element nor a `svelte:element`. -/
def NoElem (c : ClsCtx) (ns : List Node) : Prop :=
  ∀ n ∈ ns, ∀ l ∈ Markup.leavesOf (nnodeOf c 100000 n), ∀ k, l ≠ .elem k

theorem walk_noElem : ∀ (ls : List Markup.Leaf) (s : Markup.WSt), (∀ l ∈ ls, ∀ k, l ≠ .elem k) →
    (∀ n, s ≠ .ns n) → ∀ n, ls.foldl Markup.walkLeaf s ≠ .ns n
  | [], _, _, hs => hs
  | l :: ls, s, h, hs => by
    refine walk_noElem ls _ (fun m hm => h m (List.mem_cons_of_mem _ hm)) ?_
    intro n
    cases l with
    | elem k => exact absurd rfl (h _ List.mem_cons_self k)
    | other =>
      cases s with
      | ns k => exact absurd rfl (hs k)
      | _ => simp [Markup.walkLeaf]
    | text t =>
      cases s with
      | ns k => exact absurd rfl (hs k)
      | _ => simp only [Markup.walkLeaf]; split <;> simp

theorem top_noElem (inh : Markup.Ns) : ∀ (l : List Markup.NNode), (∀ n ∈ l, ∀ nm c, n ≠ .elem nm c) →
    Markup.inferTop inh none l = inh
  | [], _ => rfl
  | n :: l, h => by
    have ih := top_noElem inh l fun m hm => h m (List.mem_cons_of_mem _ hm)
    cases n with
    | elem nm c => exact absurd rfl (h _ List.mem_cons_self nm c)
    | _ => simpa [Markup.inferTop] using ih

theorem ofM_toM (n : Ns) : ofM (toM n) = n := by cases n <;> rfl

theorem noElem_top {c : ClsCtx} {ns : List Node} (h : NoElem c ns) :
    ∀ n ∈ ns.map (nnodeOf c 100000), ∀ nm k, n ≠ .elem nm k := by
  intro n hn nm k he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  exact h m hm (.elem k) (by rw [he]; simp [Markup.leavesOf]) k rfl

/-- **A root fragment without elements that determine a namespace is created in the namespace of the option**
    (options.namespace): this is the namespace of its nodes, for example those of an HTML tag
    (`SOne.html`). -/
theorem root_undetermined (src : List Node) (sc : EScope V) (h : NoElem (rootCtxCo co src).cls src) :
    partNs (rootQ co src sc) = (resolveRun co src).ns := by
  show ofM (Markup.inferNs _ .rootLike _) = _
  have hw : ∀ n, Markup.walk (src.map (nnodeOf (rootCtxCo co src).cls 100000)) ≠ .ns n := by
    unfold Markup.walk
    refine walk_noElem _ _ (fun l hl => ?_) (fun n => by simp)
    obtain ⟨n, hn, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact h m hm l hl
  have ht := top_noElem (toM (rootCtxCo co src).inh) _ (noElem_top h)
  have hs : Markup.inferNs (toM (rootCtxCo co src).inh) .rootLike
      (src.map (nnodeOf (rootCtxCo co src).cls 100000)) = toM (rootCtxCo co src).inh := by
    unfold Markup.inferNs
    simp only
    generalize Markup.walk _ = w at hw
    cases w with
    | ns n => exact absurd rfl (hw n)
    | _ => exact ht
  exact (congrArg ofM hs).trans (ofM_toM _)

/-- A fragment of a block without elements of its own is created in the namespace of the fragment of the
    block, so the namespace of the option reaches the fragments of the blocks of such a root fragment. -/
theorem block_undetermined (k : KS V) (f : FCtx) (sc : EScope V) (ns : List Node) (h : NoElem f.cls ns) :
    partNs (⟨k, f, .block, sc, ns⟩ : Part V) = f.inh := by
  show ofM (Markup.inferNs _ .block _) = _
  simp only [Markup.inferNs]
  rw [top_noElem _ _ (noElem_top h), ofM_toM]

/-! ### Elements that determine their namespace -/

mutual
/-- Whether the inference meets no `svelte:element` in a node (it goes into blocks, not into elements). -/
def seFree : Nat → Node → Bool
  | 0, _ => true
  | _ + 1, .element e => e.form != .special .element
  | n + 1, .ifBlock b => b.branches.all (fun br => seFreeL n br.body) && seFreeL n (b.alternate.getD [])
  | n + 1, .eachBlock b => seFreeL n b.body && seFreeL n (b.fallback.getD [])
  | n + 1, .awaitBlock b => seFreeL n (b.pending.getD []) &&
      seFreeL n ((b.thenClause.map (·.body)).getD []) && seFreeL n ((b.catchClause.map (·.body)).getD [])
  | n + 1, .keyBlock b => seFreeL n b.body
  | _ + 1, _ => true
/-- `seFree` for a list. -/
def seFreeL : Nat → List Node → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, x :: xs => seFree n x && seFreeL n xs
end

theorem leaves_free (c : ClsCtx) (k : Markup.Cls) : ∀ n : Nat,
    (∀ x, seFree n x = true → leavesN { c with seCls := k } n x = leavesN c n x) ∧
    ∀ xs, seFreeL n xs = true → leavesNL { c with seCls := k } n xs = leavesNL c n xs
  | 0 => ⟨fun _ _ => by simp [leavesN], fun _ _ => by simp [leavesNL]⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := leaves_free c k n
    refine ⟨fun x h => ?_, fun xs h => ?_⟩
    · cases x with
      | element e =>
        simp only [leavesN]
        split
        · rfl
        · rename_i hf; simp only [seFree, hf] at h; cases h
        · rfl
      | ifBlock b =>
        simp only [seFree, Bool.and_eq_true, List.all_eq_true] at h
        simp only [leavesN, ih2 _ h.2, List.flatMap]
        congr 2
        exact List.map_congr_left fun br hbr => ih2 _ (h.1 br hbr)
      | eachBlock b =>
        simp only [seFree, Bool.and_eq_true] at h
        simp only [leavesN, ih2 _ h.1, ih2 _ h.2]
      | awaitBlock b =>
        simp only [seFree, Bool.and_eq_true] at h
        simp only [leavesN, ih2 _ h.1.1, ih2 _ h.1.2, ih2 _ h.2]
      | keyBlock b => simp only [seFree] at h; simp only [leavesN, ih2 _ h]
      | _ => simp only [leavesN]
    · cases xs with
      | nil => simp only [leavesNL]
      | cons x xs =>
        simp only [seFreeL, Bool.and_eq_true] at h
        simp only [leavesNL, ih1 _ h.1, ih2 _ h.2]

theorem nnode_free (c : ClsCtx) (k : Markup.Cls) (n : Nat) (x : Node) (h : seFree n x = true) (hn : 0 < n) :
    nnodeOf { c with seCls := k } n x = nnodeOf c n x := by
  cases x with
  | element e =>
    simp only [nnodeOf]
    split
    · rfl
    · rename_i hf
      cases n with
      | zero => cases hn
      | succ n => simp only [seFree, hf] at h; cases h
    · rfl
  | ifBlock b => simp only [nnodeOf, (leaves_free c k n).1 _ h]
  | eachBlock b => simp only [nnodeOf, (leaves_free c k n).1 _ h]
  | awaitBlock b => simp only [nnodeOf, (leaves_free c k n).1 _ h]
  | keyBlock b => simp only [nnodeOf, (leaves_free c k n).1 _ h]
  | _ => rfl

theorem top_some (inh inh' : Markup.Ns) : ∀ (l : List Markup.NNode) (r : Markup.Ns),
    Markup.inferTop inh (some r) l = Markup.inferTop inh' (some r) l
  | [], _ => rfl
  | n :: l, r => by
    cases n with
    | elem nm c =>
      cases c <;> simp only [Markup.inferTop] <;> split <;> exact top_some inh inh' l _
    | _ => simp only [Markup.inferTop]; exact top_some inh inh' l r

theorem top_elem (inh inh' : Markup.Ns) : ∀ (l : List Markup.NNode), (∃ nm c, .elem nm c ∈ l) →
    Markup.inferTop inh none l = Markup.inferTop inh' none l
  | [], h => by obtain ⟨_, _, h⟩ := h; cases h
  | n :: l, h => by
    cases n with
    | elem nm c =>
      cases c <;> simp [Markup.inferTop, top_some inh inh' l]
    | _ =>
      simp only [Markup.inferTop]
      refine top_elem inh inh' l ?_
      obtain ⟨nm, c, h⟩ := h
      cases h with
      | tail _ h => exact ⟨nm, c, h⟩

/-- **A regular element of the root fragment is not affected by the option** (options.namespace): the fragment
    has the namespace that its elements determine, and the element is created in the same namespace with
    any two values of the option, unless the inference also meets a `svelte:element`, whose namespace is
    the one of the option. -/
theorem regular_unaffected (co co' : CompileRun) (src : List Node) (sc : EScope V) (e : Element)
    (he : .element e ∈ src) (hr : e.form = .regular) (hf : ∀ n ∈ src, seFree 100000 n = true) :
    partNs (rootQ co src sc) = partNs (rootQ co' src sc) ∧
      regNs (rootCtxCo co src) (partNs (rootQ co src sc)) e =
        regNs (rootCtxCo co' src) (partNs (rootQ co' src sc)) e := by
  have key : partNs (rootQ co src sc) = partNs (rootQ co' src sc) := by
    have hm : src.map (nnodeOf (rootCtxCo co src).cls 100000) =
        src.map (nnodeOf (rootCtxCo co' src).cls 100000) := by
      apply List.map_congr_left
      intro n hn
      exact nnode_free (rootCtxCo co' src).cls (rootCtxCo co src).cls.seCls 100000 n (hf n hn) (by decide)
    have hin : ∃ nm c, Markup.NNode.elem nm c ∈ src.map (nnodeOf (rootCtxCo co' src).cls 100000) :=
      ⟨_, _, List.mem_map.mpr ⟨_, he, by simp only [nnodeOf, hr]; rfl⟩⟩
    show ofM (Markup.inferNs (toM (rootCtxCo co src).inh) .rootLike
        (src.map (nnodeOf (rootCtxCo co src).cls 100000))) =
      ofM (Markup.inferNs (toM (rootCtxCo co' src).inh) .rootLike
        (src.map (nnodeOf (rootCtxCo co' src).cls 100000)))
    simp only [Markup.inferNs]
    rw [hm, top_elem _ (toM (rootCtxCo co' src).inh) _ hin]
  exact ⟨key, by unfold regNs; rw [key]; rfl⟩

/-- **`svg` and `math` elements are not affected by the option** (options.namespace): without an enclosing
    regular element they are the roots of their namespaces, in every fragment. -/
theorem svg_math_unaffected (f : FCtx) (fns : Ns) (e : Element) (hf : f.encl = false) :
    (e.name = "svg" → regNs f fns e = .svg) ∧ (e.name = "math" → regNs f fns e = .mathml) := by
  constructor <;> intro h <;> simp [regNs, elemNs, Markup.elementNs, h, hf, ofM]

/-- **The content of a regular element is not affected by the option** (options.namespace): its fragment has the
    namespace that the name and the ancestry of the element give. -/
theorem kids_unaffected (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) :
    partNs (kidPart f fns sc e) = ofM (Markup.childNs e.name (clsU f.cls e.name e.children)) := rfl

end SvelteElements.Pkg01SourceText12
