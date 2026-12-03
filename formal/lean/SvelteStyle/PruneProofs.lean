/-
  Annex D.8 (SvelteStyle): soundness of PruneStyleSheet (sec-prunestylesheet,
  sec-css-selector-analysis): a complex selector that matches an element instance of a possible
  render of the template, within the render, is used; a complex selector all of whose relative
  selectors are global is used for every template.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Semantics
import SvelteStyle.ScopeProofs

namespace SvelteStyle

/-! ## Strings and attribute tests -/

theorem ciEq_comm (a b : String) : ciEq a b = ciEq b a := by
  unfold ciEq
  cases h : (lower a == lower b) <;> cases h' : (lower b == lower a) <;> simp_all

theorem ciEq_trans_left {a b : String} (h : ciEq a b = true) (c : String) : ciEq a c = ciEq b c := by
  unfold ciEq at *
  have : lower a = lower b := by simpa using h
  rw [this]

theorem isPrefix_append_right (p v : String) (s : String) (h : isPrefix p v = true) :
    isPrefix p (v ++ s) = true := by
  unfold isPrefix at *
  rw [List.isPrefixOf_iff_prefix] at *
  rw [String.toList_append]
  exact List.IsPrefix.trans h (List.prefix_append _ _)

theorem isPrefix_refl (p : String) : isPrefix p p = true := by
  unfold isPrefix
  rw [List.isPrefixOf_iff_prefix]
  exact List.prefix_refl _

/-- A test of an attribute selector that holds in the document holds for the value in
    AttributeMightMatch (sec-attributemightmatch, TestAttribute). -/
theorem cssAttrTest_testAttribute (m : Matcher) (e v : String) (h : cssAttrTest m e v = true) :
    testAttribute m e false v = true := by
  cases m <;> simp_all [cssAttrTest, testAttribute]
  case dash =>
    rcases h with h | h
    · subst h; exact isPrefix_refl _
    · exact isPrefix_append_right _ _ _ h

theorem testAttribute_ci (m : Matcher) (e v : String) :
    testAttribute m e true v = testAttribute m (lower e) false (lower v) := by
  cases m <;> rfl

/-! ## AttributeMightMatch -/

/-- The attributes of an element of the template are attributes (no directives, no spread
    attributes), each with a value (sec-attributemightmatch, sec-annex-d-style-theorems). -/
def attrsCore (as : List Attr) : Bool :=
  as.all fun | .attr _ .none => false | .attr .. => true | _ => false

/-- AttributeMightMatch is true for an attribute whose value in the document satisfies the test
    of the selector. -/
theorem attributeMightMatch_sound (O : AttrOracle) (name : String) (exp : Option String)
    (op : Option Matcher) (ci : Bool) :
    ∀ (as : List Attr), attrsCore as = true → PAVSound O as → ∀ v w, firstAttr name as = some v →
      AValOK O v w → (∀ e m, exp = some e → op = some m → testAttribute m e ci w = true) →
      attributeMightMatch name exp op ci as = true := by
  intro as
  induction as with
  | nil => intro _ _ v w h; simp [firstAttr] at h
  | cons a as ih =>
    intro hc hp v w hf hv ht
    simp only [attrsCore, List.all_cons, Bool.and_eq_true] at hc
    have hp' : PAVSound O as := fun n cs hm => hp n cs (List.mem_cons_of_mem _ hm)
    cases a with
    | attr n v' =>
      by_cases hn : ciEq n name = true
      · simp only [firstAttr, hn, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        simp only [attributeMightMatch, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases v' with
        | none => simp at hc
        | text s =>
          simp only [AValOK] at hv
          subst hv
          cases exp with
          | none => rfl
          | some e =>
            cases op with
            | none => rfl
            | some m =>
              simp only
              rw [ht e m rfl rfl]
              simp
        | chunks cs =>
          cases exp with
          | none => rfl
          | some e =>
            cases op with
            | none => rfl
            | some m =>
              simp only
              have := hp n cs (List.mem_cons_self) w hv m e ci (ht e m rfl rfl)
              rw [ciEq_trans_left hn "class"] at this
              split
              · rfl
              · rename_i vs hvs
                rw [hvs] at this
                simp only at this
                rw [this]; simp
      · have hn' : ciEq n name = false := by simpa using hn
        simp only [firstAttr, hn', Bool.false_eq_true, ↓reduceIte] at hf
        simp only [attributeMightMatch, hn', Bool.not_false, ↓reduceIte]
        exact ih hc.2 hp' v w hf hv ht
    | _ => simp at hc

/-! ## Possible renders and documents -/

/-- The facts about an element instance that the analysis of its element relies on: its element
    is one of the elements `S` of the template, its attributes are allowed by `AttrsOK`, and its
    name is the name of a regular element or it comes from a `svelte:element`
    (sec-css-analysis-template, sec-attributemightmatch). -/
def Loc (O : AttrOracle) (S : List TRef) (i : Info TRef) : Prop :=
  ∀ e, i.src = some e → e ∈ S ∧ AttrsOK O e.node.attrs i.attrs ∧
    ((∃ id as k, e.node = .el id i.tag as k) ∨ e.isDyn = true)

/-- The parent `pi` of an element `ci` of a document is the instance of the element parent of the
    source of `ci` (sec-css-analysis-template), and its ancestors are instances of the element
    ancestors of the source; an element outside the render (no source) has no ancestor inside it. -/
def Link (pi ci : Info TRef) : Prop :=
  (ci.src = none → pi.src = none) ∧
  ∀ e, ci.src = some e → match pi.src with
    | some e' => ancestorElements e.ctx true = [e'] ∧
        ancestorElements e.ctx false = e' :: ancestorElements e'.ctx false
    | none => ancestorElements e.ctx false = []

/-- Every element of a tree, below its root, has a source, is linked to its parent and satisfies
    `Loc` (sec-css-analysis-template, sec-ancestorelements). -/
inductive TG (O : AttrOracle) (S : List TRef) : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} :
      (∀ k ∈ kids, Link i k.info) → (∀ k ∈ kids, Loc O S k.info) →
      (∀ k ∈ kids, k.info.src.isSome = true) → (∀ k ∈ kids, TG O S k) → TG O S (.mk i kids)

/-- The element ancestors that the sources of the elements a render target produces at its level
    have (sec-ancestorelements). -/
def baseOf : RTarget → Bool → List TRef
  | .node c _, adj => ancestorElements c adj
  | .frag o fi c j _, adj => ancestorElements (⟨o, fi, j⟩ :: c) adj
  | .iter c n _, adj => ancestorElements (⟨n, 0, 0⟩ :: c) adj

/-- The elements of the template inside a render target (sec-css-analysis-template). -/
def elemsOf : RTarget → List TRef
  | .node c m => nodeElems c m
  | .frag o fi c j ns => fragElems o fi c j ns
  | .iter c n b => fragElems n 0 c 0 b

theorem ancestorElements_frame (o : Node) (fi j fi' j' : Nat) (c : List TFrame) (adj : Bool) :
    ancestorElements (⟨o, fi, j⟩ :: c) adj = ancestorElements (⟨o, fi', j'⟩ :: c) adj := by
  simp [ancestorElements]

theorem ancestorElements_block (o : Node) (h : o.isElement = false) (fi j : Nat) (c : List TFrame)
    (adj : Bool) : ancestorElements (⟨o, fi, j⟩ :: c) adj = ancestorElements c adj := by
  simp [ancestorElements, h]

theorem fragsElems_get (n : Node) (c : List TFrame) (f : List Node) :
    ∀ (fs : List (Option (List Node))) (i0 idx : Nat), fs[idx]? = some (some f) →
      ∀ x ∈ fragElems n (i0 + idx) c 0 f, x ∈ fragsElems n c i0 fs := by
  intro fs
  induction fs with
  | nil => intro _ _ h; simp at h
  | cons g gs ih =>
    intro i0 idx h x hx
    rw [fragsElems, List.mem_append]
    cases idx with
    | zero =>
      simp at h; subst h
      left; simpa [optElems] using hx
    | succ idx =>
      right
      simp at h
      exact ih (i0 + 1) idx h x (by rw [show i0 + 1 + idx = i0 + (idx + 1) by omega]; exact hx)

/-- The elements a render target produces at its level have sources inside the target, with the
    element ancestors of the target, and the trees they root satisfy `Loc` and `TG`. -/
theorem rend_good (O : AttrOracle) (S : List TRef) {tgt : RTarget} {ts : List (Tree TRef)}
    (h : Rend O tgt ts) : (∀ x ∈ elemsOf tgt, x ∈ S) → ∀ t ∈ ts,
      (∃ e, t.info.src = some e ∧ e ∈ elemsOf tgt ∧ ∀ adj, ancestorElements e.ctx adj = baseOf tgt adj) ∧
      Loc O S t.info ∧ TG O S t := by
  induction h with
  | @el c id tag as k d ts b hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hmem : (⟨.el id tag as k, c⟩ : TRef) ∈ nodeElems c (.el id tag as k) := by simp [nodeElems]
    have hsub : ∀ x ∈ elemsOf (.frag (.el id tag as k) 0 c 0 k), x ∈ S := fun x hx =>
      hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx)
    refine ⟨⟨_, rfl, hmem, fun adj => rfl⟩, ?_, ?_⟩
    · intro e he
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact ⟨hS _ hmem, hA, Or.inl ⟨id, as, k, rfl⟩⟩
    · refine TG.mk ?_ (fun t ht => (ih hsub t ht).2.1) (fun t ht => ?_)
        (fun t ht => (ih hsub t ht).2.2)
      rotate_left
      · obtain ⟨⟨e', he', _, _⟩, _, _⟩ := ih hsub t ht
        simp [he']
      intro t ht
      obtain ⟨⟨e', he', _, hanc⟩, _, _⟩ := ih hsub t ht
      refine ⟨fun h => by simp [h] at he', fun e he => ?_⟩
      rw [he'] at he; cases he
      constructor
      · rw [hanc true]; simp [baseOf, ancestorElements, Node.isElement]
      · rw [hanc false]; simp [baseOf, ancestorElements, Node.isElement]
  | dynNone => intro _ t ht; simp at ht
  | @dyn c id rt as k d ts tag b hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hmem : (⟨.dyn id rt as k, c⟩ : TRef) ∈ nodeElems c (.dyn id rt as k) := by simp [nodeElems]
    have hsub : ∀ x ∈ elemsOf (.frag (.dyn id rt as k) 0 c 0 k), x ∈ S := fun x hx =>
      hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx)
    refine ⟨⟨_, rfl, hmem, fun adj => rfl⟩, ?_, ?_⟩
    · intro e he
      simp only [Tree.info, Option.some.injEq] at he
      subst he
      exact ⟨hS _ hmem, hA, Or.inr rfl⟩
    · refine TG.mk ?_ (fun t ht => (ih hsub t ht).2.1) (fun t ht => ?_)
        (fun t ht => (ih hsub t ht).2.2)
      rotate_left
      · obtain ⟨⟨e', he', _, _⟩, _, _⟩ := ih hsub t ht
        simp [he']
      intro t ht
      obtain ⟨⟨e', he', _, hanc⟩, _, _⟩ := ih hsub t ht
      refine ⟨fun h => by simp [h] at he', fun e he => ?_⟩
      rw [he'] at he; cases he
      constructor
      · rw [hanc true]; simp [baseOf, ancestorElements, Node.isElement]
      · rw [hanc false]; simp [baseOf, ancestorElements, Node.isElement]
  | condNone => intro _ t ht; simp at ht
  | @cond c fs pk i f ts hi _ ih =>
    intro hS t ht
    have hsub : ∀ x ∈ elemsOf (.frag (.cond fs pk) i c 0 f), x ∈ S := fun x hx =>
      hS x (by
        simp only [elemsOf, nodeElems]
        exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOf] using hx))
    obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ := ih hsub t ht
    refine ⟨⟨e, he, ?_, fun adj => ?_⟩, h2, h3⟩
    · simp only [elemsOf, nodeElems]
      exact fragsElems_get _ _ f fs 0 i hi e (by simpa [elemsOf] using hm)
    · rw [hanc adj]; simp [baseOf, ancestorElements, Node.isElement]
  | eachNone => intro _ t ht; simp at ht
  | @eachAlt c b a pk ts _ ih =>
    intro hS t ht
    have hsub : ∀ x ∈ elemsOf (.frag (.each b (some a) pk) 1 c 0 a), x ∈ S := fun x hx =>
      hS x (by simp [elemsOf, nodeElems, optElems] at hx ⊢; exact Or.inr hx)
    obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ := ih hsub t ht
    refine ⟨⟨e, he, ?_, fun adj => ?_⟩, h2, h3⟩
    · simp [elemsOf, nodeElems, optElems] at hm ⊢; exact Or.inr hm
    · rw [hanc adj]; simp [baseOf, ancestorElements, Node.isElement]
  | @eachIter c b a pk ts _ ih =>
    intro hS t ht
    have hsub : ∀ x ∈ elemsOf (.iter c (.each b a pk) b), x ∈ S := fun x hx =>
      hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inl hx)
    obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ := ih hsub t ht
    refine ⟨⟨e, he, ?_, fun adj => ?_⟩, h2, h3⟩
    · simp [elemsOf, nodeElems] at hm ⊢; exact Or.inl hm
    · rw [hanc adj]; simp [baseOf, ancestorElements, Node.isElement]
  | @iterOne c n b ts _ ih =>
    intro hS t ht
    obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ := ih (fun x hx => hS x hx) t ht
    exact ⟨⟨e, he, hm, fun adj => by rw [hanc adj]; rfl⟩, h2, h3⟩
  | @iterMore c n b ts ts' _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ := ih1 (fun x hx => hS x hx) t ht
      exact ⟨⟨e, he, hm, fun adj => by rw [hanc adj]; rfl⟩, h2, h3⟩
    · exact ih2 hS t ht
  | text => intro _ t ht; simp at ht
  | nil => intro _ t ht; simp at ht
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ :=
        ih1 (fun x hx => hS x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)) t ht
      refine ⟨⟨e, he, ?_, fun adj => by rw [hanc adj]; rfl⟩, h2, h3⟩
      simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hm
    · obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ :=
        ih2 (fun x hx => hS x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)) t ht
      refine ⟨⟨e, he, ?_, fun adj => ?_⟩, h2, h3⟩
      · simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hm
      · rw [hanc adj]; simp only [baseOf]; exact ancestorElements_frame _ _ _ _ _ _ _

/-- A position of a document whose element, and the elements on its path to the document element,
    have sources, are linked to their parents and satisfy `Loc`, the document element having no
    source and not bearing the scope (sec-css-analysis-template, sec-ancestorelements). -/
def Good (O : AttrOracle) (S : List TRef) : Tree TRef → List (Frame TRef) → Prop
  | t, [] => t.info.src = none ∧ t.info.bears = false
  | t, f :: rest => Good O S (f.parentTree t) rest ∧ Link f.i t.info ∧ Loc O S t.info ∧
      t.info.src.isSome = true

theorem good_treePos (O : AttrOracle) (S : List TRef) {t : Tree TRef} (h : TG O S t) :
    ∀ ctx, Good O S t ctx → ∀ q ∈ treePos ctx t, Good O S q.t q.ctx := by
  induction h with
  | @mk i kids hL hLoc hSrc _ ih =>
    intro ctx hg q hq
    rw [treePos, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq; exact hg
    · have key : ∀ (ks before : List (Tree TRef)), before.reverse ++ ks = kids →
          q ∈ kidsPos i ctx before ks → Good O S q.t q.ctx := by
        intro ks
        induction ks with
        | nil => intro _ _ h; simp [kidsPos] at h
        | cons k ks ihk =>
          intro before hb hq
          rw [kidsPos, List.mem_append] at hq
          have hk : k ∈ kids := by rw [← hb]; simp
          rcases hq with hq | hq
          · refine ih k hk _ ?_ q hq
            refine ⟨?_, hL k hk, hLoc k hk, hSrc k hk⟩
            simp only [Frame.parentTree]
            rw [hb]; exact hg
          · exact ihk (k :: before) (by simp [← hb]) hq
      exact key kids [] (by simp) hq

theorem good_parent {O : AttrOracle} {S : List TRef} {t : Tree TRef} {f : Frame TRef}
    {rest : List (Frame TRef)} (h : Good O S t (f :: rest)) : Good O S (f.parentTree t) rest := h.1

theorem good_none_up {O : AttrOracle} {S : List TRef} :
    ∀ (ctx : List (Frame TRef)) (t : Tree TRef), Good O S t ctx → t.info.src = none →
      ∀ q ∈ ancestorsAux t ctx, q.info.src = none := by
  intro ctx
  induction ctx with
  | nil => intro _ _ _ q hq; simp [ancestorsAux] at hq
  | cons f rest ih =>
    intro t hg hn q hq
    rw [ancestorsAux, List.mem_cons] at hq
    have hp : f.i.src = none := hg.2.1.1 hn
    rcases hq with hq | hq
    · subst hq; exact hp
    · exact ih _ hg.1 hp q hq

theorem good_anc_src {O : AttrOracle} {S : List TRef} :
    ∀ (ctx : List (Frame TRef)) (t : Tree TRef) (e : TRef), Good O S t ctx → t.info.src = some e →
      ∀ q ∈ ancestorsAux t ctx, ∀ e', q.info.src = some e' → e' ∈ ancestorElements e.ctx false := by
  intro ctx
  induction ctx with
  | nil => intro _ _ _ _ q hq; simp [ancestorsAux] at hq
  | cons f rest ih =>
    intro t e hg he q hq e' hq'
    rw [ancestorsAux, List.mem_cons] at hq
    have hl := hg.2.1.2 e he
    rcases hp : f.i.src with _ | ep
    · rw [hp] at hl
      rcases hq with hq | hq
      · subst hq; simp [Pos.info, Frame.parentTree, Tree.info, hp] at hq'
      · have := good_none_up rest _ hg.1 (by simpa [Frame.parentTree, Tree.info] using hp) q hq
        rw [this] at hq'; cases hq'
    · rw [hp] at hl
      rw [hl.2]
      rcases hq with hq | hq
      · subst hq
        simp [Pos.info, Frame.parentTree, Tree.info, hp] at hq'
        simp [hq']
      · exact List.mem_cons_of_mem _
          (ih _ ep hg.1 (by simpa [Frame.parentTree, Tree.info] using hp) q hq e' hq')

theorem good_anc {O : AttrOracle} {S : List TRef} :
    ∀ (ctx : List (Frame TRef)) (t : Tree TRef), Good O S t ctx →
      ∀ q ∈ ancestorsAux t ctx, Good O S q.t q.ctx := by
  intro ctx
  induction ctx with
  | nil => intro _ _ q hq; simp [ancestorsAux] at hq
  | cons f rest ih =>
    intro t hg q hq
    rw [ancestorsAux, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq; exact hg.1
    · exact ih _ hg.1 q hq

/-! ## The analysis of one complex selector -/

/-- A simple selector of the fragment of the soundness theorem (sec-prunestylesheet,
    sec-annex-d-style-theorems): a type, id or class selector, or an attribute selector whose
    values the analysis compares with the case sensitivity of HTML (`attrCi` and `htmlAttrCi`
    agree: flag `i` or `s`, or a name in both lists or in neither; css.analysis.attribute-case,
    sec-annex-d-style-not-proved). -/
def Simple.plain : Simple → Bool
  | .type .. | .id _ | .cls _ => true
  | .attr n _ _ f => attrCi n f == htmlAttrCi n f
  | _ => false

/-- The relative selectors of the fragment of the soundness theorem: compound selectors of type,
    id, class and attribute selectors; no combinator before the first; descendant or child
    combinators (sec-prunestylesheet, sec-annex-d-style-theorems). -/
def PlainRels (rels : List Rel) : Prop :=
  ∀ i r, rels[i]? = some r → r.sels.all Simple.plain = true ∧
    (if i = 0 then r.comb = none else r.comb = some .desc ∨ r.comb = some .child)

theorem mS_plain {α : Type} (o : Opq α) (p : Pos α) (s : Simple) (h : s.plain = true) :
    mS o p s = basicMatch p.info s := by
  cases s <;> simp [Simple.plain] at h <;> rw [mS] <;> intros <;> simp_all

variable {O : AttrOracle} {S : List TRef}

/-- The template elements `S` have attributes with values and no directives or spread
    attributes (`attrsCore`), and PossibleAttributeValues over-approximates the values of their
    expressions under the oracle (`PAVSound`)
    (sec-possibleattributevalues, sec-annex-d-style-theorems). -/
def AttrsHyp (O : AttrOracle) (S : List TRef) : Prop :=
  ∀ x ∈ S, attrsCore x.node.attrs = true ∧ PAVSound O x.node.attrs

theorem amm_of_attr {name : String} {exp : Option String} {op : Option Matcher} {ci : Bool}
    {e : TRef} {i : Info TRef} {w : String} (hS : AttrsHyp O S) (hl : Loc O S i)
    (he : i.src = some e) (hw : i.attr? name = some w)
    (ht : ∀ x m, exp = some x → op = some m → testAttribute m x ci w = true) :
    attributeMightMatch name exp op ci e.node.attrs = true := by
  obtain ⟨hmem, hA, _⟩ := hl e he
  obtain ⟨v, hv, hav⟩ := hA name w hw
  exact attributeMightMatch_sound O name exp op ci _ (hS e hmem).1 (hS e hmem).2 v w hv hav ht

theorem simplesApply_fst (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir)
    (k : Marks) :
    (let (b, k2) := simplesApply env fuel r rc e dir r.sels; (b, k ++ k2)).1 =
      (simplesApply env fuel r rc e dir r.sels).1 := by
  rcases simplesApply env fuel r rc e dir r.sels with ⟨b, k2⟩; rfl

/-- Step 1 of RelativeSelectorMightApply is true for a compound selector of the fragment that
    the element instance matches. -/
theorem simplesApply_sound (hS : AttrsHyp O S) (o : Opq TRef) (env : Env) (r : Rel) (rc : RCtx)
    (e : TRef) (dir : Dir) (q : Pos TRef) (he : q.info.src = some e) (hl : Loc O S q.info) :
    ∀ (ss : List Simple) (fuel : Nat), ss.all Simple.plain = true → mCmp o q ss = true →
      (simplesApply env fuel r rc e dir ss).1 = true := by
  intro ss
  induction ss with
  | nil => intro fuel _ _; cases fuel <;> simp [simplesApply]
  | cons s ss ih =>
    intro fuel hp hm
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [mCmp_cons, Bool.and_eq_true, mS_plain o q s hp.1] at hm
    cases fuel with
    | zero => rw [simplesApply]
    | succ fuel =>
      have hc : ∀ k : Marks, (let (b, k2) := simplesApply env fuel r rc e dir ss; (b, k ++ k2)).1 = true := by
        intro k
        have := ih fuel hp.2 hm.2
        rcases hx : simplesApply env fuel r rc e dir ss with ⟨b, k2⟩
        rw [hx] at this; exact this
      cases s with
      | type n ns =>
        simp only [simplesApply]
        have : (n == "*" || e.isDyn || e.tagIs n) = true := by
          have hb := hm.1
          simp only [basicMatch, Bool.or_eq_true] at hb
          obtain ⟨_, _, ht⟩ := hl e he
          rcases hb with hb | hb
          · simp [hb]
          · rcases ht with ⟨id, as, k, hn⟩ | hd
            · simp only [TRef.tagIs, hn]; rw [ciEq_comm] at hb; simp [hb]
            · simp [hd]
        simp only [this, ↓reduceIte]; exact hc {}
      | id n =>
        simp only [simplesApply]
        have hb := hm.1
        simp only [basicMatch, beq_iff_eq] at hb
        have ha := amm_of_attr (exp := some n) (op := some .eq) (ci := false) hS hl he hb
          (fun x m hx hm => by cases hx; cases hm; simp [testAttribute])
        simp only [ha, ↓reduceIte]; exact hc {}
      | cls n =>
        simp only [simplesApply]
        have hb := hm.1
        simp only [basicMatch] at hb
        split at hb
        · rename_i w hw
          have ha := amm_of_attr (exp := some n) (op := some .incl) (ci := false) hS hl he hw
            (fun x m hx hm => by cases hx; cases hm; simpa [testAttribute] using hb)
          simp only [ha, ↓reduceIte]; exact hc {}
        · simp at hb
      | attr n m v f =>
        simp only [simplesApply]
        have hb := hm.1
        have hag : htmlAttrCi n f = attrCi n f := by
          have := hp.1; simp only [Simple.plain, beq_iff_eq] at this; exact this.symm
        simp only [basicMatch, hag] at hb
        split at hb
        · simp at hb
        · rename_i w hw
          have ha : attributeMightMatch n v m (attrCi n f) e.node.attrs = true :=
            amm_of_attr hS hl he hw (fun x mm hx hmm => by
              subst hx; subst hmm
              simp only at hb
              cases hci : attrCi n f
              · rw [hci] at hb; simp at hb; exact cssAttrTest_testAttribute _ _ _ hb
              · rw [hci] at hb; simp at hb
                rw [testAttribute_ci]; exact cssAttrTest_testAttribute _ _ _ hb)
          split
          · exact hc {}
          · exact ih fuel hp.2 hm.2
      | _ => simp [Simple.plain] at hp

theorem mightApply_sound (hS : AttrsHyp O S) (o : Opq TRef) (env : Env) (r : Rel) (rc : RCtx)
    (e : TRef) (dir : Dir) (q : Pos TRef) (he : q.info.src = some e) (hl : Loc O S q.info)
    (hp : r.sels.all Simple.plain = true) (hm : mCmp o q r.sels = true) (fuel : Nat) :
    (mightApply env fuel r rc e dir).1 = true := by
  cases fuel with
  | zero => rw [mightApply]
  | succ fuel => rw [mightApply]; exact simplesApply_sound hS o env r rc e dir q he hl _ fuel hp hm

/-- The position at `p` with its levels: the matched element instance and its source. -/
theorem good_loc {t : Tree TRef} {ctx : List (Frame TRef)} (hg : Good O S t ctx) (e : TRef)
    (he : t.info.src = some e) : Loc O S t.info := by
  cases ctx with
  | nil => simp [Good] at hg; rw [hg.1] at he; cases he
  | cons f rest => exact hg.2.2.1

/-- An element of the document that bears the scope or has a source has a source. -/
theorem good_src {t : Tree TRef} {ctx : List (Frame TRef)} (hg : Good O S t ctx)
    (h : t.info.bears = true ∨ t.info.src.isSome = true) : t.info.src.isSome = true := by
  cases ctx with
  | nil => simp [Good] at hg; rcases h with h | h <;> simp_all
  | cons f rest => exact hg.2.2.2

/-- ApplySelector, from the last relative selector backwards (sec-applyselector), is true at the
    source of an element instance of the render that the first `k` relative selectors of the
    fragment match within the render. -/
theorem applySelector_sound (hS : AttrsHyp O S) (o : Opq TRef) (env : Env) (rc : RCtx)
    (rels : List Rel) (hpl : PlainRels rels) (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true) :
    ∀ k, k ≤ rels.length → ∀ (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      Good O S t ctx → t.info.src = some e → mRels o req rels (k + 1) ⟨t, ctx⟩ none = true →
      k + 1 ≤ rels.length → ∀ fuel, (applySelector env fuel rels rc e .bwd 0 (k + 1)).1 = true := by
  intro k
  induction k with
  | zero =>
    intro _ t ctx e hg he hm hlen fuel
    rw [mRels_succ] at hm
    obtain ⟨r, hr⟩ : ∃ r, rels[0]? = some r := ⟨rels[0], by simp⟩
    rw [hr] at hm
    simp only [Bool.and_eq_true, ↓reduceIte] at hm
    obtain ⟨hps, hcomb⟩ := hpl 0 r hr
    simp only [↓reduceIte] at hcomb
    cases fuel with
    | zero => rw [applySelector]
    | succ fuel =>
      rw [applySelector]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := mightApply_sound hS o env r rc e .bwd ⟨t, ctx⟩ he (good_loc hg e he) hps hm.1.1 fuel
      rcases hma : mightApply env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinator env fuel r rels 0 0 rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinator]
        | succ fuel => rw [applyCombinator]; simp [hcomb]
      rcases hac : applyCombinator env fuel r rels 0 0 rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | succ k ih =>
    intro hk t ctx e hg he hm hlen fuel
    rw [mRels_succ] at hm
    obtain ⟨r, hr⟩ : ∃ r, rels[k + 1]? = some r := ⟨rels[k + 1], by simp⟩
    rw [hr] at hm
    simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
    obtain ⟨⟨hmc, _⟩, q', hq', hmq'⟩ := hm
    obtain ⟨hps, hcomb⟩ := hpl (k + 1) r hr
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at hcomb
    have hanc : q' ∈ ancestorsAux t ctx := by
      rcases hcomb with hc | hc <;> rw [hc] at hq' <;> simp only [combCands, Pos.ancestors] at hq'
      · exact hq'
      · exact List.mem_of_mem_take hq'
    have hg' : Good O S q'.t q'.ctx := good_anc ctx t hg q' hanc
    -- the element matched by the previous relative selector
    have hq'src : ∃ e', q'.info.src = some e' := by
      have := hmq'
      rw [mRels_succ] at this
      split at this
      · simp at this
      · rename_i r' hr'
        simp only [Bool.and_eq_true] at this
        have := good_src hg' (hreq r' (List.mem_of_getElem? hr') q' this.1.2)
        rcases h : q'.t.info.src with _ | e'
        · rw [h] at this; simp at this
        · exact ⟨e', h⟩
    obtain ⟨e', he'⟩ := hq'src
    have hcand : e' ∈ ancestorElements e.ctx (r.comb == some Comb.child) := by
      rcases hcomb with hc | hc
      · rw [hc]; exact good_anc_src ctx t e hg he q' hanc e' he'
      · rw [hc] at hq'
        simp only [combCands, Pos.ancestors] at hq'
        cases ctx with
        | nil => simp [ancestorsAux] at hq'
        | cons f rest =>
          simp only [ancestorsAux, List.take_succ_cons, List.take_zero, List.mem_singleton] at hq'
          subst hq'
          have hl := hg.2.1.2 e he
          simp only [Pos.info, Frame.parentTree, Tree.info] at he'
          rw [he'] at hl
          simp only at hl
          have hcc : (some Comb.child == some Comb.child) = true := rfl
          rw [hc, hcc, hl.1]; simp
    have ih' := ih (by omega) q'.t q'.ctx e' hg' he' hmq' (by omega)
    cases fuel with
    | zero => rw [applySelector]
    | succ fuel =>
      rw [applySelector]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := mightApply_sound hS o env r rc e .bwd ⟨t, ctx⟩ he (good_loc hg e he) hps hmc fuel
      rcases hma : mightApply env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinator env fuel r rels 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinator]
        | succ fuel =>
          rw [applyCombinator]
          have hx : ∃ p ∈ ancestorElements e.ctx (r.comb == some Comb.child),
              (applySelector env fuel rels rc p .bwd 0 (k + 1)).1 = true :=
            ⟨e', hcand, ih' fuel⟩
          rcases hcomb with hc | hc <;> simp only [hc] at hx ⊢ <;>
            simp only [List.any_map, Bool.or_eq_true, List.any_eq_true, Function.comp_def] <;>
            exact Or.inl hx
      rcases hac : applyCombinator env fuel r rels 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl

/-! ## PruneStyleSheet -/

theorem Marks.used_append (a b : Marks) : (a ++ b).used = a.used ++ b.used := rfl

theorem Marks.used_empty' : ({} : Marks).used = [] := rfl

theorem foldl_used_mono {β : Type} (f : Marks → β → Marks)
    (hf : ∀ acc y, ∀ z ∈ acc.used, z ∈ (f acc y).used) :
    ∀ (l : List β) (acc : Marks), ∀ z ∈ acc.used, z ∈ (l.foldl f acc).used := by
  intro l
  induction l with
  | nil => intro acc z hz; exact hz
  | cons y ys ih => intro acc z hz; exact ih _ z (hf acc y z hz)

theorem foldl_used_of {β : Type} (f : Marks → β → Marks)
    (hf : ∀ acc y, ∀ z ∈ acc.used, z ∈ (f acc y).used) (z : Nat) (y : β)
    (hy : ∀ acc, z ∈ (f acc y).used) :
    ∀ (l : List β), y ∈ l → ∀ acc, z ∈ (l.foldl f acc).used := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h acc
    rcases List.mem_cons.mp h with h | h
    · subst h; exact foldl_used_mono f hf xs _ z (hy acc)
    · exact ih h _

theorem plain_rel (r : Rel) (hp : r.sels.all Simple.plain = true) :
    r.startsBlock = false ∧ r.isGlobal = false ∧ r.globalLikeOwn = false ∧
      r.sels.any (Simple.isPC "root") = false := by
  have hroot : r.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]
    intro x hx
    have := List.all_eq_true.mp hp x hx
    cases x <;> simp_all [Simple.plain, Simple.isPC]
  rcases r with ⟨id, comb, sels⟩
  simp only at hp hroot ⊢
  cases sels with
  | nil => simp [Rel.startsBlock, Rel.isGlobal, selsGlobal, Rel.globalLikeOwn]
  | cons s ss =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    refine ⟨?_, ?_, ?_, hroot⟩
    · cases s <;> simp_all [Simple.plain, Rel.startsBlock, Simple.isBareGlobal]
    · cases s <;> simp_all [Simple.plain, Rel.isGlobal, selsGlobal]
    · simp only [Rel.globalLikeOwn, hroot, Bool.false_and, Bool.or_false, List.all_cons]
      cases s <;> simp_all [Simple.plain, Simple.isPseudo]

/-- Truncate keeps a complex selector of the fragment whole (sec-matchingselectors). -/
theorem truncate_plain (env : Env) (c : Cx) (hne : c.rels ≠ [])
    (hp : ∀ r ∈ c.rels, r.sels.all Simple.plain = true)
    (hab : ∀ r ∈ c.rels, env.afterBlock.contains r.id = false) : truncate env c = c.rels := by
  have hkeep : ∀ r ∈ c.rels,
      (!env.globalLike r && !r.startsBlock && !r.isGlobal) = true := by
    intro r hr
    obtain ⟨h1, h2, h3, _⟩ := plain_rel r (hp r hr)
    have h4 := hab r hr
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h4
    simp [Env.globalLike, h4, h1, h2, h3]
  have hf : c.rels.zipIdx.filter (fun (x : Rel × Nat) =>
      !env.globalLike x.1 && !x.1.startsBlock && !x.1.isGlobal) = c.rels.zipIdx := by
    rw [List.filter_eq_self]
    intro x hx
    exact hkeep x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
  have hlen : 0 < c.rels.length := List.length_pos_iff.mpr hne
  unfold truncate
  simp only
  rw [hf, List.getLast?_eq_getElem?, List.getElem?_zipIdx, List.length_zipIdx]
  have hget : c.rels[c.rels.length - 1]? = some c.rels[c.rels.length - 1] := by simp
  rw [hget]
  simp only [Option.map_some, Nat.zero_add]
  rw [show c.rels.length - 1 + 1 = c.rels.length by omega, List.take_length]
  conv => rhs; rw [← List.map_id c.rels]
  apply List.map_congr_left
  intro r hr
  simp [(plain_rel r (hp r hr)).2.2.2]

/-- A complex selector of a rule at the top level of the style sheet is used when ApplySelector
    of its matching selectors is true for one of the elements (sec-prunestylesheet). -/
theorem rule_used (env : Env) (fuel : Nat) (els : List TRef) (sel : List Cx) (block : List Item)
    (c : Cx) (e : TRef) (hc : c ∈ sel) (he : e ∈ els)
    (hb : (applySelector env fuel (matchingSelectors env [sel] c) [sel] e .bwd 0
      (matchingSelectors env [sel] c).length).1 = true) :
    ∀ l, Item.rule sel block ∈ l → c.id ∈ (pruneItems env fuel els [] l).used := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      rw [pruneItems]
      simp only [Marks.used_append, List.mem_append]
      left; left
      refine foldl_used_of _ ?_ c.id c ?_ sel hc _
      · intro acc c' z hz
        apply foldl_used_mono
        · intro acc' y z' hz'
          try dsimp only
          split <;> simp [Marks.used_append, hz']
        · simp [Marks.used_append, hz]
      · intro acc
        refine foldl_used_of _ ?_ c.id e ?_ els he _
        · intro acc' y z' hz'
          try dsimp only
          split <;> simp [Marks.used_append, hz']
        · intro acc'
          try dsimp only
          simp [Marks.used_append, hb]
    · cases x with
      | rule sel' block' =>
        rw [pruneItems]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | «at» n pr b =>
        cases b with
        | none => rw [pruneItems] <;> simp_all
        | some b => rw [pruneItems]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | decl => rw [pruneItems] <;> simp_all

/-- A complex selector of a rule at the top level of the style sheet is used when EveryIsGlobal
    holds for its matching selectors (sec-prunestylesheet). -/
theorem rule_used_global (env : Env) (fuel : Nat) (els : List TRef) (sel : List Cx)
    (block : List Item) (c : Cx) (hc : c ∈ sel)
    (hg : everyIsGlobal env fuel (matchingSelectors env [sel] c) 0
      (matchingSelectors env [sel] c).length [sel] = true) :
    ∀ l, Item.rule sel block ∈ l → c.id ∈ (pruneItems env fuel els [] l).used := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      rw [pruneItems]
      simp only [Marks.used_append, List.mem_append]
      left; left
      refine foldl_used_of _ ?_ c.id c ?_ sel hc _
      · intro acc c' z hz
        apply foldl_used_mono
        · intro acc' y z' hz'
          try dsimp only
          split <;> simp [Marks.used_append, hz']
        · simp [Marks.used_append, hz]
      · intro acc
        apply foldl_used_mono
        · intro acc' y z' hz'
          try dsimp only
          split <;> simp [Marks.used_append, hz']
        · simp [Marks.used_append, hg]
    · cases x with
      | rule sel' block' =>
        rw [pruneItems]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | «at» n pr b =>
        cases b with
        | none => rw [pruneItems] <;> simp_all
        | some b => rw [pruneItems]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | decl => rw [pruneItems] <;> simp_all

theorem plainRels_mem {rels : List Rel} (h : PlainRels rels) (r : Rel) (hr : r ∈ rels) :
    r.sels.all Simple.plain = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  exact (h i r hi).1

/-- **Theorem (PruneStyleSheet is sound, sec-prunestylesheet, sec-css-selector-analysis).** Let
    `t` be a template whose element attributes are attributes with values, with an oracle `O` for
    the values of their expressions under which PossibleAttributeValues over-approximates them
    (`AttrsHyp`; `PAVSound` is a premise about PossibleAttributeValues and the oracle together,
    see `pavSound_single` and `prune_sound_gather`). Let `c` be a complex selector of a rule at
    the top level of the style sheet, whose relative selectors are compound selectors of type,
    id, class and attribute selectors (the latter compared with the case sensitivity of HTML by
    the analysis too) joined by descendant and child combinators, none after a global block. If
    `c` matches an element of a document made of a possible render `F` of `t` (under an element
    `top` that is not part of the render), each of its relative selectors matching an element
    instance of the render (`req`), then PruneStyleSheet marks `c` as used, for every fuel and
    with or without `staticUsed`: it is not removed and no `css_unused_selector` warning is
    reported for it. -/
theorem prune_sound (O : AttrOracle) (o : Opq TRef) (t : List Node) (sheet : List Item)
    (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hpl : PlainRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHyp O (elements t))
    (F : List (Tree TRef)) (hF : Renders O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (prune sheet t fuel sx).used := by
  have hS : ∀ x ∈ elemsOf (.frag (.root t) 0 [] 0 t), x ∈ elements t := fun x hx => by
    simpa [elemsOf, elements, nodeElems] using hx
  have hR := rend_good O (elements t) hF hS
  have htg : TG O (elements t) (.mk top F) := by
    refine TG.mk ?_ (fun k hk => (hR k hk).2.1) (fun k hk => ?_) (fun k hk => (hR k hk).2.2)
    rotate_left
    · obtain ⟨⟨e, he, _, _⟩, _, _⟩ := hR k hk
      simp [he]
    intro k hk
    obtain ⟨⟨e, he, _, hanc⟩, _, _⟩ := hR k hk
    refine ⟨fun _ => htop, fun e' he' => ?_⟩
    rw [he] at he'; cases he'
    rw [htop]
    simp only
    rw [hanc false]; simp [baseOf, ancestorElements, Node.isElement]
  have hg : Good O (elements t) p.t p.ctx := good_treePos O _ htg [] ⟨htop, htopb⟩ p hp
  rcases p with ⟨pt, pctx⟩
  unfold matchesWith at hm
  obtain ⟨n, hn⟩ : ∃ n, c.rels.length = n + 1 :=
    ⟨c.rels.length - 1, by have := List.length_pos_iff.mpr hne; omega⟩
  rw [hn] at hm
  have hsrc : ∃ e, pt.info.src = some e := by
    have h := hm
    rw [mRels_succ] at h
    split at h
    · simp at h
    · rename_i r hr
      simp only [Bool.and_eq_true] at h
      have := good_src hg (hreq r (List.mem_of_getElem? hr) _ h.1.2)
      rcases hx : pt.info.src with _ | e
      · simp [hx] at this
      · exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := hsrc
  have hmem := (good_loc hg e he e he).1
  have happ := applySelector_sound hT o (envOf sheet sx) [sel] c.rels hpl req hreq n (by omega)
    pt pctx e hg he hm (by omega)
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_plain (envOf sheet sx) c hne (plainRels_mem hpl) hab]
  unfold prune
  exact rule_used (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hn]; exact happ fuel) sheet hrule

/-- **Theorem (`:global` escapes the analysis, sec-css-unused-selector, sec-isglobalrelativeselector).** A
    complex selector of a rule at the top level of the style sheet all of whose relative
    selectors are global (IsGlobalRelativeSelector) is used, whatever the template, the fuel and
    the marking `staticUsed`. -/
theorem global_used (t : List Node) (sheet : List Item) (sel : List Cx) (block : List Item)
    (hrule : Item.rule sel block ∈ sheet) (c : Cx) (hc : c ∈ sel)
    (hg : ∀ r ∈ c.rels, r.isGlobal = true) (fuel : Nat) (sx : Bool) :
    c.id ∈ (prune sheet t fuel sx).used := by
  have ht : truncate (envOf sheet sx) c = [] := by
    unfold truncate
    have hf : c.rels.zipIdx.filter (fun (x : Rel × Nat) =>
        !(envOf sheet sx).globalLike x.1 && !x.1.startsBlock && !x.1.isGlobal) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := hg x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
      simp [this]
    simp only
    rw [hf]
    rfl
  have hms : matchingSelectors (envOf sheet sx) [sel] c = [] := by
    unfold matchingSelectors
    simp [ht]
  unfold prune
  exact rule_used_global (envOf sheet sx) fuel (elements t) sel block c hc
    (by rw [hms]; rfl) sheet hrule

/-- **Theorem (PruneStyleSheet is sound for the effective selector, sec-prunestylesheet,
    sec-effective-selector).** Under the hypotheses of `prune_sound`, if the effective selector of
    `c` in which every relative selector receives the scope requirement (`needsScope`) matches an
    element of the document, where the elements that bear the scope are element instances of
    the render, then `c` is used. -/
theorem prune_sound_scoped (O : AttrOracle) (o : Opq TRef) (t : List Node) (sheet : List Item)
    (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hpl : PlainRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHyp O (elements t))
    (F : List (Tree TRef)) (hF : Renders O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false) (sc : List Nat) (b : Bool)
    (hsc : ∀ r ∈ c.rels, needsScope sc r = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F))
    (hm : matchCx o (scopeCx sc false b c) p = true) (fuel : Nat) (sx : Bool) :
    c.id ∈ (prune sheet t fuel sx).used := by
  have hf : ∀ r ∈ c.rels, r.scopeFrag = true := by
    intro r hr
    have hpr := plainRels_mem hpl r hr
    obtain ⟨_, h2, _, _⟩ := plain_rel r hpr
    simp only [Rel.scopeFrag, h2, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.any_eq_false]
    intro x hx
    have := List.all_eq_true.mp hpr x hx
    cases x <;> simp_all [Simple.plain, Simple.logical]
  rw [scope_matches o sc b c hf p] at hm
  exact prune_sound O o t sheet sel block hrule c hc hne hpl hab hT F hF top htop htopb
    (scopeReq sc) (fun r hr q h => Or.inl (by simpa [scopeReq, hsc r hr] using h)) p hp hm fuel sx

/-- `AttrsHyp` from a hypothesis on the oracle (sec-possibleattributevalues): the attributes of
    the elements have values, and each value with an expression is a single expression whose
    values Gather over-approximates (`GatherSound`). -/
theorem attrsHyp_of_gather (O : AttrOracle) (S : List TRef)
    (h : ∀ x ∈ S, attrsCore x.node.attrs = true ∧ ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
      ∃ g rt, cs = [.expr g rt] ∧ GatherSound O (ciEq n "class") g) : AttrsHyp O S :=
  fun x hx => ⟨(h x hx).1, pavSound_single O _ (h x hx).2⟩

/-- **Theorem (PruneStyleSheet is sound, with a hypothesis on the oracle only,
    sec-prunestylesheet, sec-possibleattributevalues).** `prune_sound` for a template in which
    every attribute value with an expression is a single expression, under an oracle for which
    Gather over-approximates the values of these expressions. -/
theorem prune_sound_gather (O : AttrOracle) (o : Opq TRef) (t : List Node) (sheet : List Item)
    (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hpl : PlainRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hA : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧
      ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
        ∃ g rt, cs = [.expr g rt] ∧ GatherSound O (ciEq n "class") g)
    (F : List (Tree TRef)) (hF : Renders O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (prune sheet t fuel sx).used :=
  prune_sound O o t sheet sel block hrule c hc hne hpl hab (attrsHyp_of_gather O _ hA) F hF top
    htop htopb req hreq p hp hm fuel sx

end SvelteStyle
