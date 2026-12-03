/-
  Annex D.8 (SvelteStyle): soundness of PruneStyleSheet beyond the fragment of `prune_sound`
  (sec-prunestylesheet, sec-css-selector-analysis): possible renders with components
  (`RendC`), compound selectors with pseudo-classes and pseudo-elements that the analysis does not
  interpret, `:not(...)`, `:is(...)` and `:where(...)`, and `:global(...)` after the first simple
  selector; sibling combinators under a hypothesis on PossibleElementSiblings; and nested rules
  without a nesting selector. The theorems hold for the analysis with any PossibleElementSiblings
  and PossibleAttributeValues (`AParams`), so for the first version of the model (`prune`) and for
  the corrected one (`pruneFix`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullRuntime

namespace SvelteStyle

/-! ## Possible renders with components -/

/-- The possible renders of a template with components (sec-css-analysis-template): `Rend` and,
    for a component, nothing or one or more renders of its children in place (the analysis treats
    a component as transparent, css.analysis.descendant; what the component itself renders around
    the children is not modelled, sec-annex-d-style-simplifications). -/
inductive RendC (O : AttrOracle) : RTarget → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      AttrsOK O as d → RendC O (.frag (.el id tag as k) 0 c 0 k) ts →
      RendC O (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      RendC O (.node c (.dyn id rt as k)) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → RendC O (.frag (.dyn id rt as k) 0 c 0 k) ts →
      RendC O (.node c (.dyn id rt as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → RendC O (.node c (.cond fs pk)) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → RendC O (.frag (.cond fs pk) i c 0 f) ts →
      RendC O (.node c (.cond fs pk)) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      RendC O (.node c (.each b none pk)) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      RendC O (.frag (.each b (some a) pk) 1 c 0 a) ts → RendC O (.node c (.each b (some a) pk)) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      RendC O (.iter c (.each b a pk) b) ts → RendC O (.node c (.each b a pk)) ts
  | compNone {c : List TFrame} {k : List Node} : RendC O (.node c (.comp k)) []
  | comp {c : List TFrame} {k : List Node} {ts : List (Tree TRef)} :
      RendC O (.iter c (.comp k) k) ts → RendC O (.node c (.comp k)) ts
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      RendC O (.frag n 0 c 0 b) ts → RendC O (.iter c n b) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendC O (.frag n 0 c 0 b) ts → RendC O (.iter c n b) ts' → RendC O (.iter c n b) (ts ++ ts')
  | text {c : List TFrame} : RendC O (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : RendC O (.frag o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      RendC O (.node (⟨o, fi, j⟩ :: c) m) ts1 → RendC O (.frag o fi c (j + 1) ms) ts2 →
      RendC O (.frag o fi c j (m :: ms)) (ts1 ++ ts2)

/-- The possible renders of a template with components (sec-css-analysis-template). -/
def RendersC (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) : Prop :=
  RendC O (.frag (.root t) 0 [] 0 t) F

/-- Every possible render without components is a possible render with components. -/
theorem rendC_of_rend {O : AttrOracle} {tgt : RTarget} {ts : List (Tree TRef)} (h : Rend O tgt ts) :
    RendC O tgt ts := by
  induction h with
  | el b hA _ ih => exact .el b hA ih
  | dynNone => exact .dynNone
  | dyn tag b hA _ ih => exact .dyn tag b hA ih
  | condNone h => exact .condNone h
  | cond hi _ ih => exact .cond hi ih
  | eachNone => exact .eachNone
  | eachAlt _ ih => exact .eachAlt ih
  | eachIter _ ih => exact .eachIter ih
  | iterOne _ ih => exact .iterOne ih
  | iterMore _ _ ih1 ih2 => exact .iterMore ih1 ih2
  | text => exact .text
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- `rend_good` for possible renders with components: the element instances have sources inside
    the target, with the element ancestors of the target; the trees satisfy `Loc` and `TG`. -/
theorem rendC_good (O : AttrOracle) (S : List TRef) {tgt : RTarget} {ts : List (Tree TRef)}
    (h : RendC O tgt ts) : (∀ x ∈ elemsOf tgt, x ∈ S) → ∀ t ∈ ts,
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
  | compNone => intro _ t ht; simp at ht
  | @comp c k ts _ ih =>
    intro hS t ht
    have hsub : ∀ x ∈ elemsOf (.iter c (.comp k) k), x ∈ S := fun x hx =>
      hS x (by simpa [elemsOf, nodeElems] using hx)
    obtain ⟨⟨e, he, hm, hanc⟩, h2, h3⟩ := ih hsub t ht
    refine ⟨⟨e, he, ?_, fun adj => ?_⟩, h2, h3⟩
    · simpa [elemsOf, nodeElems] using hm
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

/-- The document made of a possible render under an element `top` outside it is good at every
    position (`Good`). -/
theorem good_of_rendersC (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) (hF : RendersC O t F)
    (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    ∀ p ∈ treePos [] (.mk top F), Good O (elements t) p.t p.ctx := by
  have hS : ∀ x ∈ elemsOf (.frag (.root t) 0 [] 0 t), x ∈ elements t := fun x hx => by
    simpa [elemsOf, elements, nodeElems] using hx
  have hR := rendC_good O (elements t) hF hS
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
  exact good_treePos O _ htg [] ⟨htop, htopb⟩

/-! ## AttributeMightMatch with any PossibleAttributeValues -/

/-- `PAVSound` for a PossibleAttributeValues `pav` (sec-possibleattributevalues). -/
def PAVSoundG (pav : Bool → List Chunk → Option (List String)) (O : AttrOracle) (as : List Attr) : Prop :=
  ∀ n cs, Attr.attr n (.chunks cs) ∈ as → ∀ w, ChunksVal O cs w →
    ∀ m e ci, testAttribute m e ci w = true →
      match pav (ciEq n "class") cs with
      | none => True
      | some vs => vs.any (testAttribute m e ci) = true

theorem ammListP_sound (pav : Bool → List Chunk → Option (List String)) (O : AttrOracle)
    (name : String) (exp : Option String) (op : Option Matcher) (ci : Bool) :
    ∀ (as : List Attr), attrsCore as = true → PAVSoundG pav O as → ∀ v w, firstAttr name as = some v →
      AValOK O v w → (∀ e m, exp = some e → op = some m → testAttribute m e ci w = true) →
      ammListP pav name exp op ci as = true := by
  intro as
  induction as with
  | nil => intro _ _ v w h; simp [firstAttr] at h
  | cons a as ih =>
    intro hc hp v w hf hv ht
    simp only [attrsCore, List.all_cons, Bool.and_eq_true] at hc
    have hp' : PAVSoundG pav O as := fun n cs hm => hp n cs (List.mem_cons_of_mem _ hm)
    cases a with
    | attr n v' =>
      by_cases hn : ciEq n name = true
      · simp only [firstAttr, hn, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        simp only [ammListP, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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
        simp only [ammListP, hn', Bool.not_false, ↓reduceIte]
        exact ih hc.2 hp' v w hf hv ht
    | _ => simp at hc

/-- The template elements `S` have attributes with values and no directives or spread attributes,
    and `pav` over-approximates the values of their expressions (`AttrsHyp` for any `pav`). -/
def AttrsHypG (pav : Bool → List Chunk → Option (List String)) (O : AttrOracle) (S : List TRef) : Prop :=
  ∀ x ∈ S, attrsCore x.node.attrs = true ∧ PAVSoundG pav O x.node.attrs

theorem ammP_of_attr {pav : Bool → List Chunk → Option (List String)} {O : AttrOracle}
    {S : List TRef} {name : String} {exp : Option String} {op : Option Matcher} {ci : Bool}
    {e : TRef} {i : Info TRef} {w : String} (hS : AttrsHypG pav O S) (hl : Loc O S i)
    (he : i.src = some e) (hw : i.attr? name = some w)
    (ht : ∀ x m, exp = some x → op = some m → testAttribute m x ci w = true) :
    ammP pav name exp op ci e.node.attrs = true := by
  obtain ⟨hmem, hA, _⟩ := hl e he
  obtain ⟨v, hv, hav⟩ := hA name w hw
  simp only [ammP, ammListP_sound pav O name exp op ci _ (hS e hmem).1 (hS e hmem).2 v w hv hav ht,
    Bool.or_true]

/-! ## ApplySelector along a chain of elements -/

/-- A chain of elements of the template along which ApplySelector of the relative selectors `A`,
    from the last backwards, succeeds (sec-applyselector, sec-applycombinator): the first relative
    selector has no combinator; each relative selector might apply to its element
    (RelativeSelectorMightApply, for every fuel); the element of the previous one is one of the
    candidates of the combinator: an element ancestor (descendant combinator), the element parent
    (`>`), or an element of PossibleElementSiblings (`+`, `~`). -/
inductive Chain (P : AParams) (env : Env) (rc : RCtx) (A : List Rel) : Nat → TRef → Prop where
  | first {e : TRef} {r : Rel} : A[0]? = some r → r.comb = none →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → Chain P env rc A 0 e
  | desc {k : Nat} {e e' : TRef} {r : Rel} : A[k + 1]? = some r → r.comb = some .desc →
      e' ∈ ancestorElements e.ctx false →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → Chain P env rc A k e' →
      Chain P env rc A (k + 1) e
  | child {k : Nat} {e e' : TRef} {r : Rel} : A[k + 1]? = some r → r.comb = some .child →
      e' ∈ ancestorElements e.ctx true →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → Chain P env rc A k e' →
      Chain P env rc A (k + 1) e
  | sib {k : Nat} {e e' : TRef} {r : Rel} {b : Bool} : A[k + 1]? = some r →
      (r.comb = some .next ∨ r.comb = some .sub) →
      (Sib.el e', b) ∈ P.sib .bwd (r.comb == some Comb.next) e.ctx →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → Chain P env rc A k e' →
      Chain P env rc A (k + 1) e

theorem marks_any {α : Type} (l : List α) (f : α → Bool × Marks) (x : α) (hx : x ∈ l)
    (h : (f x).1 = true) : (l.map f).any (·.1) = true :=
  List.any_eq_true.mpr ⟨f x, List.mem_map_of_mem hx, h⟩

/-- **ApplySelector succeeds along a chain** (sec-applyselector): for every fuel, ApplySelector
    of the first `k + 1` relative selectors of `A`, backwards from the element at the end of a
    chain, is true. -/
theorem chain_apply (P : AParams) (env : Env) (rc : RCtx) (A : List Rel) :
    ∀ k e, Chain P env rc A k e → ∀ fuel, (applySelectorP P env fuel A rc e .bwd 0 (k + 1)).1 = true := by
  intro k e h
  induction h with
  | @first e r hr hc hm =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.zero_add,
        Nat.sub_self, hr, Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 0 rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel => rw [applyCombinatorP]; simp [hc]
      rcases hac : applyCombinatorP P env fuel r A 0 0 rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @desc k e e' r hr hc hanc hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          simp only [hc]
          simp only [Bool.or_eq_true]
          left
          exact marks_any _ _ e' (by
            first
            | (rw [show (some Comb.desc == some Comb.child) = false from rfl]; exact hanc)
            | (rw [show (Comb.desc == Comb.child) = false from rfl]; exact hanc)
            | simpa using hanc) (ih fuel)
      rcases hac : applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @child k e e' r hr hc hanc hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          simp only [hc]
          simp only [Bool.or_eq_true]
          left
          exact marks_any _ _ e' (by
            first
            | (rw [show (some Comb.child == some Comb.child) = true from rfl]; exact hanc)
            | (rw [show (Comb.child == Comb.child) = true from rfl]; exact hanc)
            | simpa using hanc) (ih fuel)
      rcases hac : applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @sib k e e' r b hr hc hs hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          rcases hc with hc | hc <;> rw [hc] at hs <;> simp only [hc] <;>
            simp only [Bool.or_eq_true] <;> left <;>
            exact marks_any _ _ (Sib.el e', b) hs (ih fuel)
      rcases hac : applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl

/-! ## The fragment of compound selectors -/

/-- The first simple selector of a relative selector is not `:global` (with or without
    arguments). -/
def okFirst (r : Rel) : Bool :=
  match r.sels with
  | s :: _ => !s.isPC "global"
  | [] => false

/-- The simple selectors of the extended fragment, with a depth for the arguments of `:is` and
    `:where` (sec-relativeselectormightapply): type, id, class and attribute selectors; An+B and
    percentages; pseudo-elements other than the view-transition ones; pseudo-classes without
    arguments other than `:global`, `:root` and `:host`; pseudo-classes with arguments other than
    `:root`, `:host` and `:has`, among them `:not(...)` and `:global(...)` (which `okFirst` keeps
    out of the first position); `:is(...)` and `:where(...)` whose arguments are complex selectors
    of other than one relative selector, or of one relative selector of the fragment without a
    combinator. -/
def okSimple : Nat → Simple → Bool
  | _, .type .. => true
  | _, .id _ => true
  | _, .cls _ => true
  | _, .attr .. => true
  | _, .nth _ => true
  | _, .pct _ => true
  | _, .pe n _ => !viewTransitionNames.contains n
  | _, .pc n none => n != "global" && n != "root" && n != "host"
  | d, .pc n (some a) =>
    if n == "global" then true
    else if n == "is" || n == "where" then
      match d with
      | 0 => false
      | d + 1 => a.all fun c => c.rels.length != 1 ||
          c.rels.all fun r => r.comb.isNone && okFirst r && r.sels.all (okSimple d)
    else n != "root" && n != "host" && n != "has"
  | _, _ => false

/-- A relative selector of the extended fragment (sec-annex-d-style-theorems). -/
def Rel.okD (d : Nat) (r : Rel) : Bool := okFirst r && r.sels.all (okSimple d)

theorem okFirst_len {r : Rel} (h : okFirst r = true) : 0 < r.sels.length := by
  unfold okFirst at h; split at h <;> simp_all

theorem mAny_exists {α : Type} (o : Opq α) (p : Pos α) :
    ∀ (cs : List Cx), mAny o p cs = true → ∃ c ∈ cs, mRels o (fun _ _ => true) c.rels c.rels.length p none = true := by
  intro cs
  induction cs with
  | nil => intro h; rw [mAny] at h; simp at h
  | cons c cs ih =>
    intro h
    obtain ⟨i, rels⟩ := c
    rw [mAny] at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact ⟨⟨i, rels⟩, List.mem_cons_self .., h⟩
    · obtain ⟨c, hc, h⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

theorem truncate_nil (env : Env) (i : Nat) : truncate env ⟨i, []⟩ = [] := rfl

theorem okFirst_global {r : Rel} (h : okFirst r = true) {s : Simple} (hs : s ∈ r.sels)
    (hg : s.isPC "global" = true) : 1 < r.sels.length := by
  unfold okFirst at h
  split at h
  · rename_i s0 rest heq
    rw [heq] at hs ⊢
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [hg] at h
    · have : 0 < rest.length := List.length_pos_of_mem hs
      simp; omega
  · simp at h

theorem okSimple_root (d : Nat) (s : Simple) (h : okSimple d s = true) : s.isPC "root" = false := by
  cases s with
  | pc n a =>
    cases a with
    | none => simp only [okSimple, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; simp [Simple.isPC, h.1.2]
    | some a =>
      simp only [Simple.isPC, beq_eq_false_iff_ne, ne_eq]
      intro hn; subst hn
      cases d <;> simp [okSimple] at h
  | _ => rfl

theorem truncate_single (env : Env) (i : Nat) (r : Rel) (hroot : r.sels.any (Simple.isPC "root") = false) :
    truncate env ⟨i, [r]⟩ = [] ∨ truncate env ⟨i, [r]⟩ = [r] := by
  by_cases hk : (!env.globalLike r && !r.startsBlock && !r.isGlobal) = true
  · right
    unfold truncate
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, hk, ↓reduceIte, List.filter_nil,
      List.getLast?_singleton, Option.map_some, Nat.zero_add, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, hroot, Bool.false_and, Bool.false_eq_true]
  · left
    have hk' : (!env.globalLike r && !r.startsBlock && !r.isGlobal) = false := by simpa using hk
    unfold truncate
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.filter_cons, hk', Bool.false_eq_true,
      ↓reduceIte, List.filter_nil, List.getLast?_nil, Option.map_none]

variable {O : AttrOracle} {S : List TRef}

/-- **Step 1 of RelativeSelectorMightApply is sound on the extended fragment**: for a compound
    selector of the fragment that an element instance matches, it is true at its source, for
    every fuel. -/
theorem simplesApplyP_sound (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (e : TRef) (q : Pos TRef) (he : q.info.src = some e) (hl : Loc O S q.info) :
    ∀ (d : Nat) (r : Rel) (dir : Dir) (ss : List Simple) (fuel : Nat), ss.all (okSimple d) = true →
      (∀ s ∈ ss, s.isPC "global" = true → 1 < r.sels.length) → mCmp o q ss = true →
      (simplesApplyP P env fuel r rc e dir ss).1 = true := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihd =>
  intro r dir ss
  induction ss with
  | nil => intro fuel _ _ _; cases fuel <;> simp [simplesApplyP]
  | cons s ss ih =>
    intro fuel hp hg hm
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [mCmp_cons, Bool.and_eq_true] at hm
    have hg' : ∀ s ∈ ss, s.isPC "global" = true → 1 < r.sels.length :=
      fun x hx => hg x (List.mem_cons_of_mem _ hx)
    cases fuel with
    | zero => rw [simplesApplyP]
    | succ fuel =>
      have hc : ∀ k : Marks, (let (b, k2) := simplesApplyP P env fuel r rc e dir ss; (b, k ++ k2)).1 = true := by
        intro k
        have := ih fuel hp.2 hg' hm.2
        rcases hx : simplesApplyP P env fuel r rc e dir ss with ⟨b, k2⟩
        rw [hx] at this; exact this
      cases s with
      | type n ns =>
        simp only [simplesApplyP]
        have hb : basicMatch q.info (.type n ns) = true := by
          rw [← mS_plain o q _ rfl]; exact hm.1
        have : (n == "*" || e.isDyn || e.tagIs n) = true := by
          simp only [basicMatch, Bool.or_eq_true] at hb
          obtain ⟨_, _, ht⟩ := hl e he
          rcases hb with hb | hb
          · simp [hb]
          · rcases ht with ⟨id, as, k, hn⟩ | hd
            · simp only [TRef.tagIs, hn]; rw [ciEq_comm] at hb; simp [hb]
            · simp [hd]
        simp only [this, ↓reduceIte]; exact hc {}
      | id n =>
        simp only [simplesApplyP]
        have hb : basicMatch q.info (.id n) = true := by rw [← mS_plain o q _ rfl]; exact hm.1
        simp only [basicMatch, beq_iff_eq] at hb
        have ha := ammP_of_attr (exp := some n) (op := some .eq) (ci := false) hS hl he hb
          (fun x m hx hm => by cases hx; cases hm; simp [testAttribute])
        simp only [ha, ↓reduceIte]; exact hc {}
      | cls n =>
        simp only [simplesApplyP]
        have hb : basicMatch q.info (.cls n) = true := by rw [← mS_plain o q _ rfl]; exact hm.1
        simp only [basicMatch] at hb
        split at hb
        · rename_i w hw
          have ha := ammP_of_attr (exp := some n) (op := some .incl) (ci := false) hS hl he hw
            (fun x m hx hm => by cases hx; cases hm; simpa [testAttribute] using hb)
          simp only [ha, ↓reduceIte]; exact hc {}
        · simp at hb
      | attr n m v f =>
        simp only [simplesApplyP]
        have hb : basicMatch q.info (.attr n m v f) = true := by rw [← mS_plain o q _ rfl]; exact hm.1
        simp only [basicMatch] at hb
        split at hb
        · simp at hb
        · rename_i w hw
          have ha : ammP P.pav n v m (htmlAttrCi n f) e.node.attrs = true :=
            ammP_of_attr hS hl he hw (fun x mm hx hmm => by
              subst hx; subst hmm
              simp only at hb
              cases hci : htmlAttrCi n f
              · rw [hci] at hb; simp at hb; exact cssAttrTest_testAttribute _ _ _ hb
              · rw [hci] at hb; simp at hb
                rw [testAttribute_ci]; exact cssAttrTest_testAttribute _ _ _ hb)
          split
          · exact hc {}
          · exact ih fuel hp.2 hg' hm.2
      | nth t => simp only [simplesApplyP]; exact hc {}
      | pct t => simp only [simplesApplyP]; exact hc {}
      | pe n a => simp only [simplesApplyP]; exact hc {}
      | nest => simp [okSimple] at hp
      | scope => simp [okSimple] at hp
      | pc n a =>
        have hcont := ih fuel hp.2 hg' hm.2
        have hp1 := hp.1
        cases a with
        | none =>
          have h1 : n ≠ "global" := by intro h; subst h; cases d <;> simp [okSimple] at hp1
          have h2 : n ≠ "root" := by intro h; subst h; cases d <;> simp [okSimple] at hp1
          have h3 : n ≠ "host" := by intro h; subst h; cases d <;> simp [okSimple] at hp1
          simp only [simplesApplyP]
          simp only [h1, h2, h3, beq_iff_eq, Bool.or_eq_true, or_self,
            ↓reduceIte]
          split <;> (try split) <;> exact hcont
        | some a =>
          have h2 : n ≠ "root" := by intro h; subst h; cases d <;> simp [okSimple] at hp1
          have h3 : n ≠ "host" := by intro h; subst h; cases d <;> simp [okSimple] at hp1
          have h4 : n ≠ "has" := by intro h; subst h; cases d <;> simp [okSimple] at hp1
          by_cases hgl : n = "global"
          · subst hgl
            have hlen := hg _ (List.mem_cons_self ..) (by simp [Simple.isPC])
            have hl1 : (r.sels.length == 1) = false := by simp; omega
            simp only [simplesApplyP]
            split
            all_goals (try (rename_i heq; simp at heq; done))
            simp only [beq_iff_eq, Bool.or_eq_true,
              Bool.false_eq_true, ↓reduceIte, hl1] at *
            first | exact hcont | (rename_i heq; simp at heq; obtain ⟨rfl, rfl⟩ := heq; simp [hcont])
          · by_cases hiw : n = "is" ∨ n = "where"
            · -- `:is(...)` and `:where(...)`: some argument matches the element
              have hmA : mAny o q a = true := by
                have := hm.1
                rw [mS] at this
                rcases hiw with rfl | rfl <;> simpa using this
              obtain ⟨c, hca, hmc⟩ := mAny_exists o q a hmA
              cases d with
              | zero => rcases hiw with rfl | rfl <;> simp [okSimple] at hp1
              | succ d' =>
              have hargs : c.rels.length != 1 || c.rels.all (fun r => r.comb.isNone && okFirst r &&
                  r.sels.all (okSimple d')) := by
                have hp1' := hp1
                rcases hiw with rfl | rfl <;> simp only [okSimple] at hp1' <;>
                  simp only [↓reduceIte, beq_iff_eq, Bool.or_eq_true,
                    true_or, or_true] at hp1' <;>
                  exact List.all_eq_true.mp hp1' c hca
              -- the analysis of the argument `c` is true
              have hfc : ∀ fuel', (let t := truncate env c
                  if t.isEmpty then (true, ({ used := [c.id] } : Marks))
                  else
                    let (b, k) := applySelectorP P env fuel' t rc e .bwd 0 t.length
                    if b then (true, k ++ { used := [c.id] })
                    else if c.rels.length > 1 then (true, k ++ { used := [c.id], rels := t.map (·.id) })
                    else (false, k)).1 = true := by
                intro fuel'
                obtain ⟨ci, rels⟩ := c
                by_cases h1 : rels.length = 1
                · obtain ⟨r', rfl⟩ : ∃ r', rels = [r'] := by
                    match rels, h1 with
                    | [r'], _ => exact ⟨r', rfl⟩
                  simp only [List.length_cons, List.length_nil, Nat.zero_add, bne_self_eq_false,
                    Bool.false_or, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                    Option.isNone_iff_eq_none] at hargs
                  obtain ⟨⟨hcomb, hfirst⟩, hsels⟩ := hargs
                  have hroot : r'.sels.any (Simple.isPC "root") = false := by
                    rw [List.any_eq_false]; intro x hx
                    simp [okSimple_root d' x (List.all_eq_true.mp hsels x hx)]
                  have hmc' : mCmp o q r'.sels = true := by
                    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hmc
                    rw [mRels_succ] at hmc
                    simp at hmc
                    first | exact hmc | exact hmc.1
                  rcases truncate_single env ci r' hroot with ht | ht
                  · simp [ht]
                  · have hma : ∀ fuel, (mightApplyP P env fuel r' rc e .bwd).1 = true := by
                      intro fuel
                      cases fuel with
                      | zero => rw [mightApplyP]
                      | succ fuel =>
                        rw [mightApplyP]
                        exact ihd d' (Nat.lt_succ_self _) r' .bwd r'.sels fuel hsels
                          (fun x hx hgx => okFirst_global hfirst hx hgx) hmc'
                    have hch : Chain P env rc [r'] 0 e := Chain.first (by simp) hcomb hma
                    have happ := chain_apply P env rc [r'] 0 e hch fuel'
                    simp only [ht, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                      List.length_nil, Nat.zero_add]
                    rcases hx : applySelectorP P env fuel' [r'] rc e Dir.bwd 0 1 with ⟨b, k⟩
                    rw [hx] at happ
                    simp only at happ
                    simp [happ]
                · cases ht : truncate env ⟨ci, rels⟩ with
                  | nil => simp
                  | cons t0 ts =>
                    have hne : rels ≠ [] := by
                      intro h; subst h; simp [truncate_nil] at ht
                    have hgt : rels.length > 1 := by
                      have := List.length_pos_iff.mpr hne; omega
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                    rcases applySelectorP P env fuel' (t0 :: ts) rc e Dir.bwd 0 (t0 :: ts).length with ⟨b, k⟩
                    cases b <;> simp [hgt]
              simp only [simplesApplyP]
              split
              all_goals (try (rename_i heq; simp at heq; done))
              all_goals (try (rename_i heq; simp only [Simple.pc.injEq] at heq; obtain ⟨rfl, _⟩ := heq; exact absurd rfl h4))
              rename_i heq
              simp only [Simple.pc.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have e2 : (n == "host" || n == "root") = false := by simp [h2, h3]
              have e3 : (n == "global") = false := by simp [hgl]
              have e4 : (n == "not") = false := by rcases hiw with rfl | rfl <;> rfl
              have e5 : (n == "is" || n == "where") = true := by rcases hiw with rfl | rfl <;> rfl
              simp only [e2, e3, e4, e5, Bool.false_eq_true, ↓reduceIte]
              split
              · exact hcont
              · rename_i hno
                exact absurd (marks_any _ _ c hca (hfc fuel)) hno
            · have hiw' : (n == "is" || n == "where") = false := by simpa using hiw
              simp only [simplesApplyP]
              split
              all_goals (try (rename_i heq; simp at heq; done))
              all_goals (try (rename_i heq; simp only [Simple.pc.injEq] at heq; obtain ⟨rfl, _⟩ := heq; exact absurd rfl h4))
              rename_i heq
              simp only [Simple.pc.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have e2 : (n == "host" || n == "root") = false := by simp [h2, h3]
              have e3 : (n == "global") = false := by simp [hgl]
              simp only [e2, e3, hiw', Bool.false_eq_true, ↓reduceIte]
              split <;> exact hcont


/-- RelativeSelectorMightApply (sec-relativeselectormightapply) is true at the source of an
    element instance that a relative selector of the extended fragment matches, for every fuel. -/
theorem mightApplyP_sound (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (e : TRef) (q : Pos TRef) (he : q.info.src = some e) (hl : Loc O S q.info)
    (d : Nat) (r : Rel) (hok : r.okD d = true) (hm : mCmp o q r.sels = true) :
    ∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true := by
  simp only [Rel.okD, Bool.and_eq_true] at hok
  intro fuel
  cases fuel with
  | zero => rw [mightApplyP]
  | succ fuel =>
    rw [mightApplyP]
    exact simplesApplyP_sound P hS o env rc e q he hl d r .bwd r.sels fuel hok.2
      (fun x hx hgx => okFirst_global hok.1 hx hgx) hm

/-- A relative selector of the extended fragment is not global, does not start a global block,
    is not global-like by itself and has no `:root` (sec-isglobalrelativeselector,
    sec-isgloballikerelativeselector). -/
theorem ok_rel (d : Nat) (r : Rel) (hok : r.okD d = true) :
    r.startsBlock = false ∧ r.isGlobal = false ∧ r.globalLikeOwn = false ∧
      r.sels.any (Simple.isPC "root") = false := by
  simp only [Rel.okD, Bool.and_eq_true] at hok
  obtain ⟨hf, hs⟩ := hok
  have hroot : r.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]; intro x hx
    simp [okSimple_root d x (List.all_eq_true.mp hs x hx)]
  rcases r with ⟨id, comb, sels⟩
  simp only [okFirst] at hf hs hroot ⊢
  cases sels with
  | nil => simp at hf
  | cons s ss =>
    simp only [Bool.not_eq_true'] at hf
    simp only [List.all_cons, Bool.and_eq_true] at hs
    have hs1 := hs.1
    refine ⟨?_, ?_, ?_, hroot⟩
    · simp only [Rel.startsBlock]
      cases s <;> simp_all [Simple.isBareGlobal, Simple.isPC]
    · simp only [Rel.isGlobal]
      cases s with
      | pc n a =>
        have hn : n ≠ "global" := by intro h; subst h; simp [Simple.isPC] at hf
        unfold selsGlobal
        split
        all_goals first | rfl | (rename_i heq; simp only [List.cons.injEq, Simple.pc.injEq] at heq; exact absurd heq.1.1 hn)
      | _ => rfl
    · simp only [Rel.globalLikeOwn, hroot, Bool.false_and, Bool.or_false]
      cases s with
      | pc n a =>
        have hh : n ≠ "host" := by
          intro h; subst h; cases a <;> (try cases d) <;> simp [okSimple] at hs1
        simp only [List.all_cons]
        split <;> simp_all
      | pe n a =>
        simp only [okSimple, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hs1
        simp [hs1]
      | _ => simp

/-- Truncate keeps a complex selector of the extended fragment whole (sec-matchingselectors). -/
theorem truncate_ok (env : Env) (c : Cx) (hne : c.rels ≠ [])
    (hp : ∀ r ∈ c.rels, ∃ d, r.okD d = true)
    (hab : ∀ r ∈ c.rels, env.afterBlock.contains r.id = false) : truncate env c = c.rels := by
  have hkeep : ∀ r ∈ c.rels,
      (!env.globalLike r && !r.startsBlock && !r.isGlobal) = true := by
    intro r hr
    obtain ⟨d, hd⟩ := hp r hr
    obtain ⟨h1, h2, h3, _⟩ := ok_rel d r hd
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
  obtain ⟨d, hd⟩ := hp r hr
  simp [(ok_rel d r hd).2.2.2]

/-! ## From a match in the document to a chain -/

/-- The relative selectors of the extended fragment: each is of the fragment (`okD`); the first
    has no combinator and the others have a descendant, child, next-sibling or subsequent-sibling
    combinator. -/
def OkRels (rels : List Rel) : Prop :=
  ∀ i r, rels[i]? = some r → (∃ d, r.okD d = true) ∧
    (if i = 0 then r.comb = none
     else r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub)

/-- Some relative selector has a sibling combinator. -/
def SibsIn (rels : List Rel) : Prop := ∃ r ∈ rels, r.comb = some .next ∨ r.comb = some .sub

/-! ## Positions of a document

`Dom.lean`'s preceding siblings (`prevAux`) keep the element, the parent and the preceding
siblings of a sibling position, but from the third preceding sibling on its list of following
siblings is not in document order, so such a position is not one of `treePos` of the document.
The positions the matching visits are therefore described up to their following siblings
(`Agree`), which neither the analysis nor the fragment of the theorem looks at. -/

/-- The document element of the document of a position (sec-normative-references-dom). -/
def upTree : Tree TRef → List (Frame TRef) → Tree TRef
  | t, [] => t
  | t, f :: rest => upTree (f.parentTree t) rest

mutual

theorem treePos_up : ∀ (ctx : List (Frame TRef)) (T : Tree TRef) (q : Pos TRef),
    q ∈ treePos ctx T → upTree q.t q.ctx = upTree T ctx
  | ctx, .mk i kids, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · have := kidsPos_up i ctx [] kids q hq
      simpa using this

theorem kidsPos_up : ∀ (i : Info TRef) (ctx : List (Frame TRef)) (before ks : List (Tree TRef))
    (q : Pos TRef), q ∈ kidsPos i ctx before ks → upTree q.t q.ctx = upTree (.mk i (before.reverse ++ ks)) ctx
  | _, _, _, [], q, hq => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    rcases hq with hq | hq
    · rw [treePos_up _ k q hq]; rfl
    · rw [kidsPos_up i ctx (k :: before) ks q hq]; simp

end

mutual

theorem treePos_trans : ∀ (ctx : List (Frame TRef)) (T : Tree TRef) (q : Pos TRef),
    q ∈ treePos ctx T → ∀ r ∈ treePos q.ctx q.t, r ∈ treePos ctx T
  | ctx, .mk i kids, q, hq, r, hr => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hr
    · rw [treePos]; exact List.mem_cons_of_mem _ (kidsPos_trans i ctx [] kids q hq r hr)

theorem kidsPos_trans : ∀ (i : Info TRef) (ctx : List (Frame TRef)) (before ks : List (Tree TRef))
    (q : Pos TRef), q ∈ kidsPos i ctx before ks → ∀ r ∈ treePos q.ctx q.t, r ∈ kidsPos i ctx before ks
  | _, _, _, [], q, hq, _, _ => by simp [kidsPos] at hq
  | i, ctx, before, k :: ks, q, hq, r, hr => by
    rw [kidsPos, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl (treePos_trans _ k q hq r hr)
    · exact Or.inr (kidsPos_trans i ctx (k :: before) ks q hq r hr)

end

theorem kidsPos_mem (i : Info TRef) (ctx : List (Frame TRef)) (t : Tree TRef) (ys : List (Tree TRef)) :
    ∀ (xs before : List (Tree TRef)),
      (⟨t, { i, before := xs.reverse ++ before, after := ys } :: ctx⟩ : Pos TRef) ∈
        kidsPos i ctx before (xs ++ t :: ys)
  | [], before => by
    cases t; simp [kidsPos, treePos]
  | x :: xs, before => by
    rw [List.cons_append, kidsPos, List.mem_append]
    right
    have := kidsPos_mem i ctx t ys xs (x :: before)
    simpa using this

theorem mem_treePos_parent (t : Tree TRef) (f : Frame TRef) (rest : List (Frame TRef)) :
    (⟨t, f :: rest⟩ : Pos TRef) ∈ treePos rest (f.parentTree t) := by
  rcases f with ⟨i, before, after⟩
  simp only [Frame.parentTree, treePos, List.mem_cons]
  right
  have := kidsPos_mem i rest t after before.reverse []
  simpa using this

theorem mem_treePos_of_up (D : Tree TRef) :
    ∀ (ctx : List (Frame TRef)) (t : Tree TRef), upTree t ctx = D → (⟨t, ctx⟩ : Pos TRef) ∈ treePos [] D
  | [], t, h => by
    simp only [upTree] at h; subst h; cases t; simp [treePos]
  | f :: rest, t, h => by
    have hp := mem_treePos_of_up D rest (f.parentTree t) h
    exact treePos_trans [] D _ hp _ (mem_treePos_parent t f rest)

theorem ancestors_up : ∀ (ctx : List (Frame TRef)) (t : Tree TRef) (q : Pos TRef),
    q ∈ ancestorsAux t ctx → upTree q.t q.ctx = upTree t ctx
  | [], _, q, hq => by simp [ancestorsAux] at hq
  | f :: rest, t, q, hq => by
    rw [ancestorsAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact ancestors_up rest _ q hq

/-- The levels of two positions agree on the parent elements and the preceding siblings
    (sec-normative-references-dom). -/
def AgreeCtx : List (Frame TRef) → List (Frame TRef) → Prop
  | [], [] => True
  | f :: r, f0 :: r0 => f.i = f0.i ∧ f.before = f0.before ∧ AgreeCtx r r0
  | _, _ => False

/-- Two positions agree on their element and on the parents and preceding siblings at every
    level (sec-normative-references-dom). -/
def Agree (p p0 : Pos TRef) : Prop := p.t.info = p0.t.info ∧ AgreeCtx p.ctx p0.ctx

theorem agreeCtx_refl : ∀ ctx : List (Frame TRef), AgreeCtx ctx ctx
  | [] => trivial
  | _ :: r => ⟨rfl, rfl, agreeCtx_refl r⟩

theorem good_agree {O : AttrOracle} {S : List TRef} :
    ∀ (ctx ctx0 : List (Frame TRef)) (t t0 : Tree TRef), t.info = t0.info → AgreeCtx ctx ctx0 →
      Good O S t0 ctx0 → Good O S t ctx
  | [], [], t, t0, hi, _, hg => by simp only [Good] at hg ⊢; rw [hi]; exact hg
  | f :: r, f0 :: r0, t, t0, hi, ⟨hfi, _, hr⟩, hg => by
    simp only [Good] at hg ⊢
    refine ⟨good_agree r r0 _ _ (by simp [Frame.parentTree, Tree.info, hfi]) hr hg.1, ?_⟩
    rw [hi, hfi]; exact hg.2
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

theorem ancestors_agree : ∀ (ctx ctx0 : List (Frame TRef)) (t t0 : Tree TRef), AgreeCtx ctx ctx0 →
    ∀ q ∈ ancestorsAux t ctx, ∃ q0 ∈ ancestorsAux t0 ctx0, Agree q q0
  | [], _, _, _, _, q, hq => by simp [ancestorsAux] at hq
  | f :: r, f0 :: r0, t, t0, ⟨hfi, _, hr⟩, q, hq => by
    rw [ancestorsAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨_, List.mem_cons_self .., by simp [Frame.parentTree, Tree.info, hfi], hr⟩
    · obtain ⟨q0, hq0, ha⟩ := ancestors_agree r r0 _ (f0.parentTree t0) hr q hq
      exact ⟨q0, by rw [ancestorsAux]; exact List.mem_cons_of_mem _ hq0, ha⟩
  | _ :: _, [], _, _, h, _, _ => h.elim

theorem prevAux_mem (t : Tree TRef) (f : Frame TRef) (rest : List (Frame TRef)) :
    ∀ (l between : List (Tree TRef)) (q : Pos TRef), q ∈ prevAux t f rest l between →
      ∃ xs s ss X, l = xs ++ s :: ss ∧ q = ⟨s, { f with before := ss, after := X } :: rest⟩ ∧
        (q ∈ (prevAux t f rest l between).take 1 → xs = [])
  | [], _, q, hq => by simp [prevAux] at hq
  | s :: ss, between, q, hq => by
    rw [prevAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨[], s, ss, _, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨xs, s', ss', X, hl, hq', _⟩ := prevAux_mem t f rest ss (s :: between) q hq
      refine ⟨s :: xs, s', ss', X, by simp [hl], hq', fun h => ?_⟩
      simp only [prevAux, List.take_succ_cons, List.take_zero, List.mem_singleton] at h
      subst hq'
      simp only [Pos.mk.injEq, List.cons.injEq] at h
      obtain ⟨rfl, hf, -⟩ := h
      have := congrArg (fun f : Frame TRef => f.before.length) hf
      simp [hl] at this
      omega

theorem prevAux_get (t : Tree TRef) (f : Frame TRef) (rest : List (Frame TRef)) :
    ∀ (xs : List (Tree TRef)) (s : Tree TRef) (ss between : List (Tree TRef)),
      ∃ q ∈ prevAux t f rest (xs ++ s :: ss) between, q.t = s ∧
        (xs = [] → q ∈ (prevAux t f rest (xs ++ s :: ss) between).take 1)
  | [], s, ss, between =>
    ⟨⟨s, { f with before := ss, after := between.reverse ++ t :: f.after } :: rest⟩,
      by simp [prevAux], rfl, fun _ => by simp [prevAux]⟩
  | x :: xs, s, ss, between => by
    obtain ⟨q, hq, ht, _⟩ := prevAux_get t f rest xs s ss (x :: between)
    exact ⟨q, by rw [List.cons_append, prevAux]; exact List.mem_cons_of_mem _ hq, ht,
      fun h => by simp at h⟩

/-- **Hypothesis on PossibleElementSiblings for one document** (sec-possibleelementsiblings): at
    every position `p` of the document `D` whose element has a source `e`, the source `e'` of its
    previous sibling (`+`) or of each of its preceding siblings (`~`) is among the possible
    siblings that the analysis finds for `e`. `sibHypDoc_flat` (`FullSiblings.lean`) proves it
    for the corrected analysis and the possible renders of templates made of elements and text;
    it fails for a component that renders its children twice (`<C><i></i></C>` with `i + i`,
    specified behavior, sec-annex-d-style-not-proved). -/
def SibHypDoc (P : AParams) (D : Tree TRef) : Prop :=
  ∀ p ∈ treePos [] D, ∀ e, p.info.src = some e →
    ∀ c : Comb, (c = .next ∨ c = .sub) → ∀ q ∈ combCands (some c) p, ∀ e', q.info.src = some e' →
      ∃ b, (Sib.el e', b) ∈ P.sib .bwd (some c == some Comb.next) e.ctx

/-- The sibling candidates of a position that agrees with a position `p0` of the document `D`
    agree with positions of `D`, and their elements are elements of sibling candidates of `p0`. -/
theorem sib_agree (D : Tree TRef) (t : Tree TRef) (ctx : List (Frame TRef)) (p0 : Pos TRef)
    (hp0 : p0 ∈ treePos [] D) (ha : Agree ⟨t, ctx⟩ p0) (c : Comb) (hc : c = .next ∨ c = .sub)
    (q : Pos TRef) (hq : q ∈ combCands (some c) ⟨t, ctx⟩) :
    (∃ q0 ∈ combCands (some c) p0, q0.t = q.t) ∧ ∃ q1 ∈ treePos [] D, Agree q q1 := by
  rcases p0 with ⟨t0, ctx0⟩
  rcases ctx with _ | ⟨f, rest⟩
  · rcases hc with rfl | rfl <;> simp [combCands, Pos.prevSibs] at hq
  rcases ctx0 with _ | ⟨f0, rest0⟩
  · exact ha.2.elim
  simp only [Agree, AgreeCtx] at ha
  obtain ⟨_, hfi, hfb, hr⟩ := ha
  have hq' : q ∈ prevAux t f rest f.before [] ∧ (c = .next → q ∈ (prevAux t f rest f.before []).take 1) := by
    rcases hc with rfl | rfl
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨List.mem_of_mem_take hq, fun _ => hq⟩
    · simp only [combCands, Pos.prevSibs] at hq
      exact ⟨hq, fun h => by cases h⟩
  obtain ⟨xs, s, ss, X, hl, rfl, h1⟩ := prevAux_mem t f rest f.before [] q hq'.1
  have hb0 : f0.before = xs ++ s :: ss := by rw [← hfb]; exact hl
  refine ⟨?_, ?_⟩
  · obtain ⟨q0, hq0, ht, h0⟩ := prevAux_get t0 f0 rest0 xs s ss []
    refine ⟨q0, ?_, ht⟩
    rcases hc with rfl | rfl
    · simp only [combCands, Pos.prevSibs, hb0]
      exact h0 (h1 (hq'.2 rfl))
    · simp only [combCands, Pos.prevSibs, hb0]; exact hq0
  · refine ⟨⟨s, { i := f0.i, before := ss, after := xs.reverse ++ t0 :: f0.after } :: rest0⟩, ?_, ?_⟩
    · apply mem_treePos_of_up
      have hup := treePos_up [] D _ hp0
      have hpt : ({ i := f0.i, before := ss, after := xs.reverse ++ t0 :: f0.after } : Frame TRef).parentTree s =
          f0.parentTree t0 := by simp [Frame.parentTree, hb0]
      simp only [upTree] at hup ⊢
      rw [hpt]; exact hup
    · exact ⟨rfl, hfi, rfl, hr⟩

/-- **A match in the document gives a chain** (sec-applyselector, sec-applycombinator): if the
    first `k + 1` relative selectors of the extended fragment match a position that agrees with a
    position of a document `D` whose positions are good (each relative selector matching an
    element instance of the render, `req`), then ApplySelector has a chain to the source of its
    element. -/
theorem chain_of_doc (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (rels : List Rel) (hok : OkRels rels) (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, Good O S p.t p.ctx)
    (hsib : SibsIn rels → SibHypDoc P D) :
    ∀ k (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req rels (k + 1) ⟨t, ctx⟩ none = true → Chain P env rc rels k e := by
  have goodOf : ∀ (t : Tree TRef) (ctx : List (Frame TRef)),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → Good O S t ctx := by
    rintro t ctx ⟨p0, hp0, ha⟩
    exact good_agree ctx p0.ctx t p0.t ha.1 ha.2 (hD p0 hp0)
  intro k
  induction k with
  | zero =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [mRels_succ] at hm
    cases hr : rels[0]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
      rw [hr] at hm
      simp only [Bool.and_eq_true, ↓reduceIte] at hm
      obtain ⟨⟨d, hd⟩, hcomb⟩ := hok 0 r hr
      simp only [↓reduceIte] at hcomb
      exact Chain.first hr hcomb
        (mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he (good_loc hg e he) d r hd hm.1.1)
  | succ k ih =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [mRels_succ] at hm
    cases hr : rels[k + 1]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
    rw [hr] at hm
    simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
    obtain ⟨⟨hmc, _⟩, q', hq', hmq'⟩ := hm
    obtain ⟨⟨d, hd⟩, hcomb⟩ := hok (k + 1) r hr
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at hcomb
    have hma := mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he (good_loc hg e he) d r hd hmc
    -- the source of the element matched by the previous relative selector
    have hsrcOf : Good O S q'.t q'.ctx → ∃ e', q'.info.src = some e' := by
      intro hg'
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
    -- ancestors of a position that agrees with one of `D` agree with positions of `D`
    have hancInv : ∀ q ∈ ancestorsAux t ctx, ∃ p0 ∈ treePos [] D, Agree q p0 := by
      intro q hq
      obtain ⟨p0, hp0, ha⟩ := hinv
      obtain ⟨q0, hq0, ha'⟩ := ancestors_agree ctx p0.ctx t p0.t ha.2 q hq
      refine ⟨q0, ?_, ha'⟩
      apply mem_treePos_of_up
      rw [ancestors_up _ _ q0 hq0, treePos_up [] D p0 hp0]; rfl
    rcases hcomb with hc | hc | hc | hc
    · rw [hc] at hq'
      simp only [combCands, Pos.ancestors] at hq'
      have hi' := hancInv q' hq'
      have hg' : Good O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      exact Chain.desc hr hc (good_anc_src ctx t e hg he q' hq' e' he') hma
        (ih q'.t q'.ctx e' hi' he' hmq')
    · rw [hc] at hq'
      simp only [combCands, Pos.ancestors] at hq'
      have hanc : q' ∈ ancestorsAux t ctx := List.mem_of_mem_take hq'
      have hi' := hancInv q' hanc
      have hg' : Good O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have hcand : e' ∈ ancestorElements e.ctx true := by
        cases ctx with
        | nil => simp [ancestorsAux] at hq'
        | cons f rest =>
          simp only [ancestorsAux, List.take_succ_cons, List.take_zero, List.mem_singleton] at hq'
          subst hq'
          have hl := hg.2.1.2 e he
          simp only [Pos.info, Frame.parentTree, Tree.info] at he'
          rw [he'] at hl
          simp only at hl
          rw [hl.1]; simp
      exact Chain.child hr hc hcand hma (ih q'.t q'.ctx e' hi' he' hmq')
    all_goals
      have hs : SibHypDoc P D := hsib ⟨r, List.mem_of_getElem? hr, by simp [hc]⟩
      obtain ⟨c', hc', hcn⟩ : ∃ c', r.comb = some c' ∧ (c' = Comb.next ∨ c' = Comb.sub) :=
        ⟨_, hc, by simp⟩
      obtain ⟨p0, hp0, ha⟩ := hinv
      rw [hc'] at hq'
      obtain ⟨⟨q0, hq0, hqt⟩, q1, hq1, ha1⟩ := sib_agree D t ctx p0 hp0 ha c' hcn q' hq'
      have hi' : ∃ p0 ∈ treePos [] D, Agree ⟨q'.t, q'.ctx⟩ p0 := ⟨q1, hq1, ha1⟩
      have hg' : Good O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have he0 : p0.info.src = some e := by
        simp only [Pos.info]; rw [← ha.1]; exact he
      obtain ⟨b, hb⟩ := hs p0 hp0 e he0 c' hcn q0 hq0 e'
        (by simp only [Pos.info]; rw [hqt]; exact he')
      exact Chain.sib hr (by simp [hc]) (by rw [hc']; exact hb) hma (ih q'.t q'.ctx e' hi' he' hmq')


/-! ## PruneStyleSheet with any parameters -/

/-- A complex selector of a rule at the top level of the style sheet is used when ApplySelector
    of its matching selectors is true for one of the elements (sec-prunestylesheet). -/
theorem rule_usedP (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (sel : List Cx)
    (block : List Item) (c : Cx) (e : TRef) (hc : c ∈ sel) (he : e ∈ els)
    (hb : (applySelectorP P env fuel (matchingSelectors env [sel] c) [sel] e .bwd 0
      (matchingSelectors env [sel] c).length).1 = true) :
    ∀ l, Item.rule sel block ∈ l → c.id ∈ (pruneItemsP P env fuel els [] l).used := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      rw [pruneItemsP]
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
        rw [pruneItemsP]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | «at» n pr b =>
        cases b with
        | none => rw [pruneItemsP] <;> simp_all
        | some b => rw [pruneItemsP]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | decl => rw [pruneItemsP] <;> simp_all

/-- **Theorem (PruneStyleSheet is sound on the extended fragment, sec-prunestylesheet,
    sec-css-selector-analysis).** Let `t` be a template, with components, whose element
    attributes are attributes with values, and `P` analysis parameters whose
    PossibleAttributeValues over-approximates the values of their expressions under an oracle
    `O` (`AttrsHypG`). Let `c` be a complex selector of a rule at the top level of the style sheet
    whose relative selectors are of the extended fragment (`OkRels`: type, id, class and attribute
    selectors, An+B and percentages, pseudo-classes and pseudo-elements that the analysis does
    not interpret, `:not(...)`, `:global(...)` after the first simple selector, `:is(...)` and
    `:where(...)`; descendant, child and sibling combinators), none after a global block. If `c`
    matches an element of a document made of a possible render `F` of `t` with components (under
    an element `top` that is not part of the render), each of its relative selectors matching an
    element instance of the render (`req`), and, when `c` has a sibling combinator,
    PossibleElementSiblings over-approximates the siblings of the document (`SibHyp`), then
    PruneStyleSheet with `P` marks `c` as used, for every fuel and with or without `staticUsed`. -/
theorem prune_sound_ext (P : AParams) (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG P.pav O (elements t))
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hsib : SibsIn c.rels → SibHypDoc P (.mk top F))
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneP P sheet t fuel sx).used := by
  have hg : Good O (elements t) p.t p.ctx := good_of_rendersC O t F hF top htop htopb p hp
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
  have hch := chain_of_doc P hT o (envOf sheet sx) [sel] c.rels hok req hreq (.mk top F)
    (good_of_rendersC O t F hF top htop htopb) hsib n pt pctx e
    ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm
  have happ := chain_apply P (envOf sheet sx) [sel] c.rels n e hch
  have hokd : ∀ r ∈ c.rels, ∃ d, r.okD d = true := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact (hok i r hi).1
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_ok (envOf sheet sx) c hne hokd hab]
  unfold pruneP
  exact rule_usedP P (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hn]; exact happ fuel) sheet hrule

/-- **Corollary (the first version of the model, `prune`).** -/
theorem prune_sound_ext_old (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValues O (elements t))
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hsib : SibsIn c.rels → SibHypDoc AParams.old (.mk top F))
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (prune sheet t fuel sx).used := by
  rw [← prune_old_eq]
  exact prune_sound_ext AParams.old O o t sheet sel block hrule c hc hne hok hab hT F hF top htop
    htopb req hreq hsib p hp hm fuel sx

/-- **Corollary (the corrected analysis, `pruneFix`).** -/
theorem prune_sound_ext_fix (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hsib : SibsIn c.rels → SibHypDoc AParams.fix (.mk top F))
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneFix sheet t fuel sx).used :=
  prune_sound_ext AParams.fix O o t sheet sel block hrule c hc hne hok hab hT F hF top htop
    htopb req hreq hsib p hp hm fuel sx


/-! ## The corrected PossibleAttributeValues under an oracle faithful to ECMAScript -/

/-- The oracle is faithful to ECMAScript for the expressions Gather inspects
    (sec-attribute-runtime-client, ECMA-262 sec-binary-logical-operators,
    sec-conditional-operator): every String value of an attribute expression is ToString of a
    value the expression evaluates to (`EvalJ`) that is not null or undefined (an attribute whose
    value is null or undefined is not set). -/
def JsFaithful (O : AttrOracle) : Prop :=
  ∀ g w, O.val g w → ∃ v, EvalJ g.toJ v ∧ v.nullish = false ∧ v.toStr = w

/-- **Theorem (the corrected Gather over-approximates ECMAScript, sec-possibleattributevalues).**
    Under an oracle faithful to ECMAScript, every value of an attribute expression is one of the
    possible values of the corrected Gather (outside `class`), when they are known. -/
theorem gatherFix_sound (O : AttrOracle) (hJ : JsFaithful O) (g : GExpr) (vs : List String)
    (w : String) (hg : gatherFix false false g = some vs) (hv : O.val g w) : w ∈ vs := by
  obtain ⟨v, hev, hn, rfl⟩ := hJ g w hv
  exact gatherStr_sound false hev hn vs hg

/-- **Theorem (`PAVSoundG` for the corrected PossibleAttributeValues).** Under an oracle faithful
    to ECMAScript, the corrected PossibleAttributeValues over-approximates every attribute other
    than `class` whose value is a single expression; the first version does not
    (`title={0 && "x"}`, sec-annex-d-style-not-proved). -/
theorem pavSoundFix_single (O : AttrOracle) (hJ : JsFaithful O) (as : List Attr)
    (h : ∀ n cs, Attr.attr n (.chunks cs) ∈ as → ciEq n "class" = false ∧ ∃ g rt, cs = [.expr g rt]) :
    PAVSoundG possibleValuesFix O as := by
  intro n cs hm w hw m e ci ht
  obtain ⟨hcl, g, rt, rfl⟩ := h n cs hm
  rw [hcl]
  cases hw with
  | expr hv hw' =>
    cases hw'
    rename_i v
    simp only [String.append_empty] at ht
    rcases hpv : possibleValuesFix false [.expr g rt] with _ | ws
    · trivial
    · simp only [List.any_eq_true]
      refine ⟨v, ?_, ht⟩
      cases hga : gatherFix false false g with
      | none => simp [possibleValuesFix, chunkValuesFix, hga] at hpv
      | some vs =>
        have hvs : v ∈ vs.eraseDups := List.mem_eraseDups.mpr (gatherFix_sound O hJ g vs v hga hv)
        simp only [possibleValuesFix, List.foldl_cons, List.foldl_nil, chunkValuesFix, hga,
          Option.map_some, pavStep, List.isEmpty_nil, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, List.nil_append] at hpv
        split at hpv
        all_goals
          simp at hpv
          obtain ⟨a, b, ⟨_, rfl, rfl⟩, rfl⟩ := hpv
          cases hend : endsWs v <;> simp [hvs, hend]


/-- **Theorem (the corrected analysis is sound under ECMAScript, sec-prunestylesheet).**
    `prune_sound_ext_fix` with no hypothesis on PossibleAttributeValues: an oracle faithful to
    ECMAScript (`JsFaithful`) and attributes with values whose expressions, outside `class`, are
    single expressions. -/
theorem prune_sound_js (O : AttrOracle) (hJ : JsFaithful O) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hA : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧ ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
      ciEq n "class" = false ∧ ∃ g rt, cs = [.expr g rt])
    (F : List (Tree TRef)) (hF : RendersC O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hsib : SibsIn c.rels → SibHypDoc AParams.fix (.mk top F))
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneFix sheet t fuel sx).used :=
  prune_sound_ext_fix O o t sheet sel block hrule c hc hne hok hab
    (fun x hx => ⟨(hA x hx).1, pavSoundFix_single O hJ _ (hA x hx).2⟩) F hF top htop htopb req hreq
    hsib p hp hm fuel sx

end SvelteStyle
