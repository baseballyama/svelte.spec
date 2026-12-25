/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the tree of a component, exactly.

  * `XFrag r o q es`: the content of the part `q` that is written in the component `o`, where `r` is the
    current renderer, is exactly the list `es` of texts, comments and elements; a crossing is a node that
    contains the content of its guest, and a component with custom property attributes has one node
    around its content (`Wrap`). The relation has no recursion bound, no keys and no markers, and it
    determines `es` (`xfrag_det`);
  * `evX_exact`: the evaluation gives this list, apart from the markers;
  * `evX_nice`: the nodes of the tree have distinct keys and the items distinct names, so the theorems of
    package 03 on the calls of an update apply;
  * `place_splitX`: the place of a node of a fragment does not depend on the scope.
-/
import SvelteElements.Pkg22CustomRenderers04Reqs

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Rd place)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf)
open SvelteElements.Pkg22CustomRenderers03

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

/-! ## The exact tree -/

/-- Content `a` of the renderer `g` where `r` is current (renderer.cross.when): in place, or as the
    children of a crossing. -/
def Crossed (r g : Rd) (a w : List (Tr V)) : Prop :=
  (g = r ∧ w = a) ∨ (g ≠ r ∧ (place r g = .embed ∨ place r g = .host) ∧ w = [.elem (crN g) [] a])

/-- **The content of a node with its wrapper** (renderer.attr.custom-properties,
    renderer.attr.custom-properties-wrapper): for a component element with custom property attributes, one
    element with the name `wrapName` whose only item is the String `style` of the declarations
    `wrapDecls`, and the content `a` inside; for any other node `a` itself. -/
def Wrap (fns : Ns) (sc : EScope V) (nd : Node) (a w : List (Tr V)) : Prop :=
  ((∀ e, nd = .element e → isComp e = true → customs e.attributes = []) ∧ w = a) ∨
    ∃ e vs, nd = .element e ∧ isComp e = true ∧ customs e.attributes ≠ [] ∧
      customVals x sc (customs e.attributes) = .ok vs ∧
      w = [.elem (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))] a]

/-- The nodes that render blocks, snippets and components (`isBlk` of package 03, and `svelte:component`). -/
def isBlkX : Node → Bool
  | .element e => isComp e || e.form == .special .boundary
  | n => isBlk n

theorem blkX_form {e : Element} (h : isBlkX (.element e) = true) : e.form ≠ .regular ∧ e.form ≠ .special .element := by
  constructor <;> intro hf <;> simp only [isBlkX, isComp, hf] at h <;> revert h <;> decide

theorem isComp_iff {e : Element} : isComp e = true ↔ e.form = .component ∨ e.form = .special .component := by
  simp only [isComp, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact .inl (by cases hq : e.form <;> rw [hq] at h <;> first | rfl | cases h)
    · refine .inr ?_
      cases hq : e.form with
      | special k => rw [hq] at h; cases k <;> first | rfl | cases h
      | _ => rw [hq] at h; cases h
  · rintro (h | h) <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl

mutual
/-- **The content of a fragment** that is written in the component `o`, where the renderer `r` is current
    (`RFrag` of package 03 for several renderers). -/
inductive XFrag : Rd → Own → Part V → List (Tr V) → Prop where
  | mk (r : Rd) (o : Own) (q : Part V) (sc : EScope V) (es : List (Tr V)) :
      fragSc x.base (q.f.resetC (fragNs q.f.cls q.f.inh q.par q.body)) q.sc q.body = .ok sc →
      XNodes r o (q.f.below (fragNs q.f.cls q.f.inh q.par q.body)) (fragNs q.f.cls q.f.inh q.par q.body) sc
        (cleanC x.base q.f (fragNs q.f.cls q.f.inh q.par q.body) q.body) es → XFrag r o q es
/-- The content of a list of nodes in a scope, in order: an element has the items of `itemsX` with the
    scoping class that `o` gives it, and its children are content of the same renderer; the content of a
    block, a snippet or a component is that of its parts, with the wrapper of a component. -/
inductive XNodes : Rd → Own → FCtx → Ns → EScope V → List Node → List (Tr V) → Prop where
  | nil (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) : XNodes r o f fns sc [] []
  | run (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) (ns : List Node) (s : String)
      (es : List (Tr V)) : isRun n = true →
      textRun x.base.C (vals sc) (runParts ((n :: ns).takeWhile isRun)) = .ok s →
      XNodes r o f fns sc ((n :: ns).dropWhile isRun) es → XNodes r o f fns sc (n :: ns) (.text s :: es)
  | comment (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (c : Comment) (ns : List Node)
      (es : List (Tr V)) : x.base.preserveComments = true → XNodes r o f fns sc ns es →
      XNodes r o f fns sc (.comment c :: ns) (.comment c.data :: es)
  | elem (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (ns : List Node)
      (items : List (String × V)) (a b : List (Tr V)) : e.form = .regular →
      itemsX x false (o.scope e) sc e.attributes = .ok items →
      XFrag r o ⟨.br 0, f.inside e.name (elemNs e.name fns f.encl)
        (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))),
        .regular e.name (clsU f.cls e.name e.children), sc, e.children⟩ a →
      XNodes r o f fns sc ns b → XNodes r o f fns sc (.element e :: ns) (.elem (elN e.name) items a :: b)
  | dyn (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (ns : List Node) (v : V)
      (t : String) (items : List (String × V)) (a b : List (Tr V)) : e.form = .special .element →
      dynTag x.base sc e.attributes = .ok v → x.base.C.truthy v = true → x.base.C.string? v = some t →
      itemsX x true (o.scope e) sc (e.attributes.filter notThis) = .ok items →
      XFrag r o ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩ a → XNodes r o f fns sc ns b →
      XNodes r o f fns sc (.element e :: ns) (.elem (elN t) items a :: b)
  | dynNone (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (ns : List Node) (v : V)
      (b : List (Tr V)) : e.form = .special .element → dynTag x.base sc e.attributes = .ok v →
      x.base.C.truthy v = false → XNodes r o f fns sc ns b → XNodes r o f fns sc (.element e :: ns) b
  | parts (r : Rd) (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (n : Node) (ns : List Node)
      (ps : List (Part V)) (a w b : List (Tr V)) : isBlkX n = true → planX x f fns sc n = .ok ps →
      XParts r o n ps a → Wrap x fns sc n a w → XNodes r o f fns sc ns b → XNodes r o f fns sc (n :: ns) (w ++ b)
/-- The content of the parts of the node `n`, in order; each is content of the component `ownOf`, whose
    renderer is current in it. -/
inductive XParts : Rd → Own → Node → List (Part V) → List (Tr V) → Prop where
  | nil (r : Rd) (o : Own) (n : Node) : XParts r o n [] []
  | cons (r : Rd) (o : Own) (n : Node) (q : Part V) (qs : List (Part V)) (a w b : List (Tr V)) :
      XFrag (ownOf x o n q).rd (ownOf x o n q) q a → Crossed r (ownOf x o n q).rd a w → XParts r o n qs b →
      XParts r o n (q :: qs) (w ++ b)
end

/-! ## Inversions -/

theorem crossed_inv {r g : Rd} {ts ws : List (T V Unit)} (h : crossed x r g ts = .ok ws) :
    (g = r ∧ ws = ts) ∨ (g ≠ r ∧ (place r g = .embed ∨ place r g = .host) ∧
      ws = [.elem [] () (crN g) [] (ts ++ [marker x.base])]) := by
  unfold crossed at h
  cases hp : place r g with
  | inPlace => rw [hp] at h; cases E.pure_ok h; exact .inl ⟨(place_inPlace_iff r g).mp hp, rfl⟩
  | cannotCross => rw [hp] at h; cases h
  | embed =>
    rw [hp] at h; cases E.pure_ok h
    exact .inr ⟨fun e => by (rw [(place_inPlace_iff r g).mpr e] at hp; cases hp), .inl rfl, rfl⟩
  | host =>
    rw [hp] at h; cases E.pure_ok h
    exact .inr ⟨fun e => by (rw [(place_inPlace_iff r g).mpr e] at hp; cases hp), .inr rfl, rfl⟩

theorem wrap_inv {fns : Ns} {sc : EScope V} {nd : Node} {ts ws : List (T V Unit)}
    (h : wrapN x fns sc nd ts = .ok ws) :
    ((∀ e, nd = .element e → isComp e = true → customs e.attributes = []) ∧ ws = ts) ∨
      ∃ e vs, nd = .element e ∧ isComp e = true ∧ customs e.attributes ≠ [] ∧
        customVals x sc (customs e.attributes) = .ok vs ∧
        ws = [.elem [] () (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))] ts] := by
  cases nd with
  | element e =>
    unfold wrapN at h
    dsimp only at h
    split at h
    · rename_i hf
      unfold wrapX at h
      split at h
      · rename_i hc
        cases E.pure_ok h
        exact .inl ⟨by rintro e' ⟨⟩ _; exact hc, rfl⟩
      · rename_i c cs hc
        obtain ⟨vs, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact .inr ⟨e, vs, rfl, hf, by rw [hc]; simp, by rw [hc]; exact h1, rfl⟩
    · rename_i hf
      cases E.pure_ok h
      exact .inl ⟨by rintro e' ⟨⟩ hc; exact absurd hc hf, rfl⟩
  | _ => cases E.pure_ok h; exact .inl ⟨by rintro e ⟨⟩, rfl⟩

theorem isComp_asComp (m : String) (e : Element) : (asComp m e).form = .component ∧ (asComp m e).name = m := ⟨rfl, rfl⟩

/-- **The parts of an element that renders a component**: none when it renders nothing, and otherwise the
    root fragment of the component `m` (`shown`), in its own namespace. -/
theorem planX_comp {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    {ps : List (Part V)} (h : planX x f fns sc (.element e) = .ok ps) :
    (shown x sc e = .ok none ∧ ps = []) ∨ ∃ k m c q, shown x sc e = .ok (some (k, m)) ∧
      x.base.comps.lookup m = some c ∧ ps = [q] ∧ q.key = k ∧ q.body = c.body ∧ q.f = rootCtx (x.comp m).ns ∧
      q.par = .rootLike := by
  simp only [planX, hf, ite_true] at h
  obtain ⟨s, h1, h⟩ := E.bind_ok h
  cases s with
  | none => cases E.pure_ok h; exact .inl ⟨h1, rfl⟩
  | some s =>
    obtain ⟨k, m⟩ := s
    obtain ⟨qs, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [plan, (isComp_asComp m e).1, (isComp_asComp m e).2] at h2
    split at h2
    · cases h2
    · rename_i c hc
      obtain ⟨vs, _, h2⟩ := E.bind_ok h2
      obtain ⟨s, _, h2⟩ := E.bind_ok h2
      cases E.pure_ok h2
      exact .inr ⟨k, m, c, _, h1, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- The component of the part of an element that renders the component `m`. -/
theorem ownOf_shown {o : Own} {sc : EScope V} {e : Element} (hf : isComp e = true) {q : Part V} {k : KS V}
    {m : String} (h : shown x sc e = .ok (some (k, m))) (hk : q.key = k) : ownOf x o (.element e) q = x.comp m := by
  obtain ⟨d, h1, h⟩ := E.bind_ok h
  simp only [ownOf, hf, ite_true, hk]
  cases d with
  | none => cases E.pure_ok h; rfl
  | some v =>
    dsimp only at h
    split at h
    · cases E.pure_ok h
    · split at h
      · rename_i m' hm
        cases E.pure_ok h
        simp [hm]
      · cases h

/-- A static component element renders the component of its name in every scope that has no value of this name. -/
theorem shown_static {sc : EScope V} {e : Element} (hf : e.form = .component)
    (hs : ∀ v, sc.lookup e.name ≠ some (.val v)) : shown x sc e = .ok (some (.br 0, e.name)) := by
  have h0 : (e.form == ElementForm.special .component) = false := by rw [hf]; rfl
  have : dynOf x sc e = .ok none := by
    simp only [dynOf, h0, Bool.false_eq_true, ite_false]
    rfl
  unfold shown
  rw [this]; rfl

theorem planX_other {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} (hn : ∀ e, n = .element e → isComp e = false) :
    planX x f fns sc n = plan x.base f fns sc n := by
  cases n with
  | element e => simp only [planX, hn e rfl, Bool.false_eq_true, ite_false]
  | _ => rfl

theorem planX_blk {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} {ps : List (Part V)}
    (h : planX x f fns sc n = .ok ps) : isBlkX n = true := by
  cases n with
  | element e =>
    by_cases hc : isComp e = true
    · simp [isBlkX, hc]
    · rw [planX_other x (by rintro _ ⟨⟩; simpa using hc)] at h
      have := plan_blk x.base h
      simp only [isBlk, Bool.or_eq_true] at this
      simp only [isBlkX, isComp, Bool.or_eq_true]
      rcases this with h | h
      · exact .inl (.inl h)
      · exact .inr h
  | _ => exact plan_blk x.base (by rw [planX_other x (by rintro _ ⟨⟩)] at h; exact h)

theorem planX_sep {f : FCtx} {fns : Ns} {sc : EScope V} {n : Node} {ps : List (Part V)}
    (h : planX x f fns sc n = .ok ps) : ps.Pairwise fun a b => ksPl x.base a.key b.key = false := by
  by_cases hn : ∀ e, n = .element e → isComp e = false
  · rw [planX_other x hn] at h; exact plan_sep x.base h
  · obtain ⟨e, he⟩ := Classical.not_forall.mp hn
    obtain ⟨rfl, hc⟩ := Classical.not_imp.mp he
    rcases planX_comp x (by simpa using hc) h with ⟨_, rfl⟩ | ⟨_, _, _, q, _, _, rfl, _⟩
    · exact .nil
    · exact List.pairwise_singleton _ _

/-! ## The evaluation gives the exact tree -/

theorem partsX_exact {r : Rd} {o : Own} {n : Node} (ev : Part V → R V (List (T V Unit))) :
    ∀ (qs : List (Part V)) (ts : List (T V Unit)),
      (∀ q t, ev q = .ok t → XFrag x (ownOf x o n q).rd (ownOf x o n q) q (stripL t)) →
      evParts (fun q => ev q >>= crossed x r (ownOf x o n q).rd) qs = .ok ts → XParts x r o n qs (stripL ts)
  | [], ts, _, he => by cases E.pure_ok he; exact .nil _ _ _
  | q :: qs, ts, h, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    obtain ⟨c, h3, h4⟩ := E.bind_ok h1
    rw [stripL_append, stripL_pre]
    refine .cons _ _ _ _ _ (stripL c) _ _ (h q c h3) ?_ (partsX_exact ev qs b h h2)
    rcases crossed_inv x h4 with ⟨g1, rfl⟩ | ⟨g1, g2, rfl⟩
    · exact .inl ⟨g1, rfl⟩
    · refine .inr ⟨g1, g2, ?_⟩
      simp [stripL, stripT, stripL_append, marker]

theorem exactX_all : ∀ n : Nat,
    (∀ (o : Own) (q : Part V) (ts : List (T V Unit)), evFragX x n o q = .ok ts → XFrag x o.rd o q (stripL ts)) ∧
    (∀ (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      Rend x.base ns → evRunsX x n o f fns sc i ns = .ok ts → XNodes x o.rd o f fns sc ns (stripL ts)) ∧
    ∀ (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (ts : List (T V Unit)),
      sg x.base.preserveComments nd = true → evNodeX x n o f fns sc nd = .ok ts →
      ∀ (ns : List Node) (es : List (Tr V)), XNodes x o.rd o f fns sc ns es →
        XNodes x o.rd o f fns sc (nd :: ns) (stripL ts ++ es)
  | 0 => by
    refine ⟨fun o q ts h => ?_, fun o f fns sc i ns ts _ h => ?_, fun o f fns sc nd ts _ h => ?_⟩ <;> cases h
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := exactX_all n
    refine ⟨fun o q ts he => ?_, fun o f fns sc i ns ts hr he => ?_, fun o f fns sc nd ts hg he ns es hrest => ?_⟩
    · simp only [evFragX] at he
      obtain ⟨sc, h1, he⟩ := E.bind_ok he
      refine .mk _ _ q sc _ h1 (ihR _ _ _ _ _ _ _ (fun m hm => ?_) he)
      rcases clean_mem x.base hm with h | ⟨_, h⟩
      · cases m <;> first | exact .inl rfl | (simp [isTextN] at h)
      · exact h
    · cases ns with
      | nil => cases E.pure_ok he; exact .nil _ _ _ _ _
      | cons nd rest =>
        simp only [evRunsX] at he
        split at he
        · rename_i hrun
          obtain ⟨s, h0, he⟩ := E.bind_ok he
          obtain ⟨tl, h1, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact .run _ _ _ _ _ _ _ _ _ hrun h0
            (ihR _ _ _ _ _ _ _ (fun m hm => hr m ((List.dropWhile_sublist _).subset hm)) h1)
        · rename_i hrun
          obtain ⟨a, h1, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          rw [stripL_append, stripL_pre]
          exact ihN _ _ _ _ _ _ ((hr nd List.mem_cons_self).resolve_left hrun) h1 _ _
            (ihR _ _ _ _ _ _ _ (fun m hm => hr m (List.mem_cons_of_mem _ hm)) h2)
    · have hparts : ∀ (ts : List (T V Unit)), (do
          let ps ← planX x f fns sc nd
          let ts ← evParts (fun q => do
            let ts ← evFragX x n (ownOf x o nd q) q
            crossed x o.rd (ownOf x o nd q).rd ts) ps
          wrapN x fns sc nd (ts ++ [marker x.base])) = Except.ok ts →
          XNodes x o.rd o f fns sc (nd :: ns) (stripL ts ++ es) := by
        intro ts he
        obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨ts', h2, he⟩ := E.bind_ok he
        have hm : stripL (ts' ++ [marker x.base]) = stripL ts' := by
          rw [stripL_append]; simp [marker, stripL, stripT]
        refine .parts _ _ _ _ _ _ _ ps (stripL ts') _ _ (planX_blk x h1) h1
          (partsX_exact x (fun q => evFragX x n (ownOf x o nd q) q) ps ts' (fun q t ht => ihF _ q t ht) h2) ?_ hrest
        rcases wrap_inv x he with ⟨g1, rfl⟩ | ⟨e, vs, g1, g2, g3, g4, rfl⟩
        · exact .inl ⟨g1, hm⟩
        · refine .inr ⟨e, vs, g1, g2, g3, g4, ?_⟩
          rw [← hm]; simp [stripL, stripT]
      simp only [evNodeX] at he
      split at he
      · rename_i c
        cases E.pure_ok he
        exact .comment _ _ _ _ _ c _ _ hg hrest
      · rename_i e
        split at he
        · rename_i hf
          obtain ⟨items, h1, he⟩ := E.bind_ok he
          obtain ⟨kids, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact .elem _ _ _ _ _ e _ items _ _ hf h1 (ihF _ _ _ h2) hrest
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
              exact .dyn _ _ _ _ _ e _ v t items _ _ hf h1 hv ht h2 (ihF _ _ _ h3) hrest
          · rename_i hv
            cases E.pure_ok he
            exact .dynNone _ _ _ _ _ e _ v _ hf h1 (by simpa using hv) hrest
        · exact hparts _ he
      · exact hparts _ he

/-- **The tree of a component is the content of its template** (sec-custom-renderer-rendering), apart from
    the markers, for every template, scope and oracle. -/
theorem evX_exact {n : Nat} {o : Own} {q : Part V} {ts : List (T V Unit)} (h : evFragX x n o q = .ok ts) :
    XFrag x o.rd o q (stripL ts) := (exactX_all x n).1 o q ts h

/-- **The tree of a mounted component** (renderer.cross.mount-dom-target): its content, across a crossing
    when its renderer is not the one of the mount. -/
theorem rootX_exact {n : Nat} {r : Rd} {o : Own} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (h : evRootX x n r o root sc = .ok ts) :
    ∃ a, XFrag x o.rd o (rootP o root sc) a ∧ Crossed r o.rd a (stripL ts) := by
  obtain ⟨c, h1, h2⟩ := E.bind_ok h
  refine ⟨stripL c, evX_exact x h1, ?_⟩
  rcases crossed_inv x h2 with ⟨g1, rfl⟩ | ⟨g1, g2, rfl⟩
  · exact .inl ⟨g1, rfl⟩
  · exact .inr ⟨g1, g2, by simp [stripL, stripT, stripL_append, marker]⟩

/-! ## The content is determined -/

theorem crossed_det {r g : Rd} {a w w' : List (Tr V)} (h : Crossed r g a w) (h' : Crossed r g a w') : w = w' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, _, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨h2, _, rfl⟩
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem wrap_det {fns : Ns} {sc : EScope V} {n : Node} {a w w' : List (Tr V)} (h : Wrap x fns sc n a w)
    (h' : Wrap x fns sc n a w') : w = w' := by
  rcases h with ⟨h1, rfl⟩ | ⟨e, vs, rfl, h2, h3, h4, rfl⟩ <;>
    rcases h' with ⟨g1, rfl⟩ | ⟨e', vs', g0, g2, g3, g4, rfl⟩
  · rfl
  · exact absurd (h1 e' g0 g2) g3
  · exact absurd (g1 e rfl h2) h3
  · cases g0; rw [h4] at g4; cases g4; rfl

mutual
/-- **`XFrag` determines the content**: a fragment has at most one content in a scope. -/
theorem xfrag_det : ∀ {r : Rd} {o : Own} {q : Part V} {a b : List (Tr V)}, XFrag x r o q a → XFrag x r o q b → a = b
  | _, _, _, _, _, .mk _ _ _ sc _ h1 h2, .mk _ _ _ sc' _ h1' h2' => by
    rw [h1] at h1'; cases h1'
    exact xnodes_det h2 h2'
theorem xnodes_det : ∀ {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {ns : List Node}
    {a b : List (Tr V)}, XNodes x r o f fns sc ns a → XNodes x r o f fns sc ns b → a = b
  | _, _, _, _, _, _, _, b, .nil _ _ _ _ _, h => by cases h; rfl
  | _, _, _, _, _, _, _, b, .run _ _ _ _ _ n ns s es h1 h2 h3, h => by
    cases h with
    | run _ _ _ _ _ _ _ s' es' _ h2' h3' => rw [h2] at h2'; cases h2'; rw [xnodes_det h3 h3']
    | parts _ _ _ _ _ _ _ _ _ _ _ hb => cases n <;> first | (cases h1; done) | (cases hb; done)
    | _ => cases h1
  | _, _, _, _, _, _, _, b, .comment _ _ _ _ _ c ns es h1 h2, h => by
    cases h with
    | run _ _ _ _ _ _ _ _ _ h1' => cases h1'
    | comment _ _ _ _ _ _ _ es' _ h2' => rw [xnodes_det h2 h2']
    | parts _ _ _ _ _ _ _ _ _ _ _ hb => cases hb
  | _, _, _, _, _, _, _, b, .elem _ _ _ _ _ e ns items u y h1 h2 h3 h4, h => by
    cases h with
    | run _ _ _ _ _ _ _ _ _ h1' => cases h1'
    | elem _ _ _ _ _ _ _ items' x' y' _ h2' h3' h4' =>
      rw [h2] at h2'; cases h2'; rw [xfrag_det h3 h3', xnodes_det h4 h4']
    | dyn _ _ _ _ _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | dynNone _ _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | parts _ _ _ _ _ _ _ _ _ _ _ hb => exact absurd h1 (blkX_form hb).1
  | _, _, _, _, _, _, _, b, .dyn _ _ _ _ _ e ns v t items u y h1 h2 h3 h4 h5 h6 h7, h => by
    cases h with
    | run _ _ _ _ _ _ _ _ _ h1' => cases h1'
    | elem _ _ _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | dyn _ _ _ _ _ _ _ v' t' items' x' y' _ h2' _ h4' h5' h6' h7' =>
      rw [h2] at h2'; cases h2'
      rw [h4] at h4'; cases h4'
      rw [h5] at h5'; cases h5'
      rw [xfrag_det h6 h6', xnodes_det h7 h7']
    | dynNone _ _ _ _ _ _ _ v' _ _ h2' h3' => rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
    | parts _ _ _ _ _ _ _ _ _ _ _ hb => exact absurd h1 (blkX_form hb).2
  | _, _, _, _, _, _, _, b, .dynNone _ _ _ _ _ e ns v y h1 h2 h3 h4, h => by
    cases h with
    | run _ _ _ _ _ _ _ _ _ h1' => cases h1'
    | elem _ _ _ _ _ _ _ _ _ _ h1' => rw [h1] at h1'; cases h1'
    | dyn _ _ _ _ _ _ _ v' _ _ _ _ _ h2' h3' => rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'
    | dynNone _ _ _ _ _ _ _ _ _ _ _ _ h4' => exact xnodes_det h4 h4'
    | parts _ _ _ _ _ _ _ _ _ _ _ hb => exact absurd h1 (blkX_form hb).2
  | _, _, _, _, _, _, _, b, .parts _ _ _ _ _ n ns ps u w y hb h2 h3 h4 h5, h => by
    cases h with
    | run _ _ _ _ _ _ _ _ _ h1' => cases n <;> first | (cases h1'; done) | (cases hb; done)
    | comment => cases hb
    | elem _ _ _ _ _ _ _ _ _ _ h1' => exact absurd h1' (blkX_form hb).1
    | dyn _ _ _ _ _ _ _ _ _ _ _ _ h1' => exact absurd h1' (blkX_form hb).2
    | dynNone _ _ _ _ _ _ _ _ _ h1' => exact absurd h1' (blkX_form hb).2
    | parts _ _ _ _ _ _ _ ps' u' w' _ _ h2' h3' h4' h5' =>
      rw [h2] at h2'; cases h2'
      have e := xparts_det h3 h3'
      subst e
      rw [wrap_det x h4 h4', xnodes_det h5 h5']
theorem xparts_det : ∀ {r : Rd} {o : Own} {n : Node} {qs : List (Part V)} {a b : List (Tr V)},
    XParts x r o n qs a → XParts x r o n qs b → a = b
  | _, _, _, _, _, b, .nil _ _ _, h => by cases h; rfl
  | _, _, _, _, _, b, .cons _ _ _ _ _ _ _ _ h1 h2 h3, h => by
    cases h with
    | cons _ _ _ _ _ _ _ _ h1' h2' h3' =>
      have e := xfrag_det h1 h1'
      subst e
      rw [crossed_det h2 h2', xparts_det h3 h3']
end

/-! ## Distinct keys and names -/

theorem wfL_append {P : Type} (a b : List (T V P)) : WfL (a ++ b) ↔ WfL a ∧ WfL b := by
  induction a with
  | nil => simp [WfL]
  | cons t a ih => simp [WfL, ih, and_assoc]

theorem wfL_pre {P : Type} (k : KS V) (a : List (T V P)) : WfL (a.map (T.pre k)) ↔ WfL a := by
  induction a with
  | nil => simp [WfL]
  | cons t a ih =>
    have : Wf (T.pre k t) ↔ Wf t := by cases t <;> exact Iff.rfl
    simp [WfL, ih, this]

/-- The nodes of a list are at different places, and so are the children of each element, and the items of
    each element have distinct names. -/
def Nice (ts : List (T V Unit)) : Prop := ts.Pairwise (Apart x.base) ∧ SepL x.base ts ∧ WfL ts

/-- No node of a list has the empty key. -/
def Keyful (ts : List (T V Unit)) : Prop := ∀ t ∈ ts, ∃ k r, t.keyOf = k :: r

theorem nice_mark {ts : List (T V Unit)} (h : Nice x ts) (hk : Keyful ts) : Nice x (ts ++ [marker x.base]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, (sepL_append x.base _ _).mpr ⟨h2, trivial, trivial⟩, (wfL_append _ _).mpr ⟨h3, trivial, trivial⟩⟩
  rw [List.pairwise_append]
  refine ⟨h1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  obtain ⟨k, r, hk⟩ := hk a ha
  simp only [List.mem_singleton] at hb; subst hb
  simp only [Apart, hk]; rfl

theorem nice_one {k : List (KS V)} {n : String} {as : List (String × V)} {ts : List (T V Unit)} (h : Nice x ts)
    (ha : Keyed as) : Nice x [.elem k () n as ts] :=
  ⟨List.pairwise_singleton _ _, ⟨⟨h.1, h.2.1⟩, trivial⟩, ⟨ha, h.2.2⟩, trivial⟩

theorem partsX_wf (ev : Part V → R V (List (T V Unit))) : ∀ (qs : List (Part V)) (ts : List (T V Unit)),
    (∀ q t, ev q = .ok t → WfL t) → evParts ev qs = .ok ts → WfL ts
  | [], ts, _, he => by cases E.pure_ok he; trivial
  | q :: qs, ts, h, he => by
    obtain ⟨a, h1, he⟩ := E.bind_ok he
    obtain ⟨b, h2, he⟩ := E.bind_ok he
    cases E.pure_ok he
    exact (wfL_append _ _).mpr ⟨(wfL_pre _ _).mpr (h q a h1), partsX_wf ev qs b h h2⟩

theorem niceX_all : ∀ n : Nat,
    (∀ (o : Own) (q : Part V) (ts : List (T V Unit)), evFragX x n o q = .ok ts → Nice x ts ∧ Keyful ts) ∧
    (∀ (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node) (ts : List (T V Unit)),
      evRunsX x n o f fns sc i ns = .ok ts → Nice x ts ∧ Starts (fun k => ∃ j, i ≤ j ∧ k = .pos j) ts) ∧
    ∀ (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) (ts : List (T V Unit)),
      evNodeX x n o f fns sc nd = .ok ts → Nice x ts
  | 0 => by refine ⟨fun o q ts h => ?_, fun o f fns sc i ns ts h => ?_, fun o f fns sc nd ts h => ?_⟩ <;> cases h
  | n + 1 => by
    obtain ⟨ihF, ihR, ihN⟩ := niceX_all n
    refine ⟨fun o q ts he => ?_, fun o f fns sc i ns ts he => ?_, fun o f fns sc nd ts he => ?_⟩
    · simp only [evFragX] at he
      obtain ⟨sc, _, he⟩ := E.bind_ok he
      obtain ⟨h1, h2⟩ := ihR _ _ _ _ _ _ _ he
      exact ⟨h1, fun t ht => by obtain ⟨k, r, h, _⟩ := h2 t ht; exact ⟨k, r, h⟩⟩
    · cases ns with
      | nil => cases E.pure_ok he; exact ⟨⟨.nil, trivial, trivial⟩, fun t ht => by simp at ht⟩
      | cons nd rest =>
        have join : ∀ (a : List (T V Unit)) (tl : List (T V Unit)), Nice x a →
            (Nice x tl ∧ Starts (fun k => ∃ j, i + 1 ≤ j ∧ k = .pos j) tl) →
            Nice x (a.map (T.pre (.pos i)) ++ tl) ∧
              Starts (fun k => ∃ j, i ≤ j ∧ k = .pos j) (a.map (T.pre (.pos i)) ++ tl) := by
          intro a tl ⟨h1, h2, h2'⟩ ⟨⟨h3, h4, h4'⟩, h5⟩
          refine ⟨⟨?_, (sepL_append x.base _ _).mpr ⟨(sepL_pre x.base _ _).mpr h2, h4⟩,
            (wfL_append _ _).mpr ⟨(wfL_pre _ _).mpr h2', h4'⟩⟩, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨pair_pre x.base _ h1, h3, fun u hu y hy => ?_⟩
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
            obtain ⟨k, r, hk, j, hj, rfl⟩ := h5 y hy
            simp only [Apart, keyOf_pre, hk, samePl, ksPl, ksEq]
            rw [show (i == j) = false by simp; omega, Bool.false_and]
          · intro t ht
            rcases List.mem_append.mp ht with ht | ht
            · exact starts_pre _ _ ⟨i, Nat.le_refl _, rfl⟩ a t ht
            · obtain ⟨k, r, hk, j, hj, e⟩ := h5 t ht; exact ⟨k, r, hk, j, by omega, e⟩
        simp only [evRunsX] at he
        split at he
        · obtain ⟨s, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h1, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact join [.text [] () s] tl ⟨List.pairwise_singleton _ _, ⟨trivial, trivial⟩, trivial, trivial⟩
            (ihR _ _ _ _ _ _ _ h1)
        · obtain ⟨a, h1, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact join a tl (ihN _ _ _ _ _ _ h1) (ihR _ _ _ _ _ _ _ h2)
    · have hparts : ∀ (ts : List (T V Unit)), (do
          let ps ← planX x f fns sc nd
          let ts ← evParts (fun q => do
            let ts ← evFragX x n (ownOf x o nd q) q
            crossed x o.rd (ownOf x o nd q).rd ts) ps
          wrapN x fns sc nd (ts ++ [marker x.base])) = Except.ok ts → Nice x ts := by
        intro ts he
        obtain ⟨ps, h1, he⟩ := E.bind_ok he
        obtain ⟨ts', h2, he⟩ := E.bind_ok he
        have hq : ∀ (q : Part V) (t : List (T V Unit)), (do
            let ts ← evFragX x n (ownOf x o nd q) q
            crossed x o.rd (ownOf x o nd q).rd ts) = Except.ok t → Nice x t := by
          intro q t ht
          obtain ⟨c, h3, h4⟩ := E.bind_ok ht
          obtain ⟨g1, g2⟩ := ihF _ _ _ h3
          rcases crossed_inv x h4 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
          · exact g1
          · exact nice_one x (nice_mark x g1 g2) (by simp [Keyed])
        obtain ⟨h3, h4, h5⟩ := parts_sep x.base _ ps ts' (fun q _ t ht => ⟨(hq q t ht).1, (hq q t ht).2.1⟩)
          (planX_sep x h1) h2
        have hn : Nice x (ts' ++ [marker x.base]) :=
          nice_mark x ⟨h3, h4, partsX_wf _ ps ts' (fun q t ht => (hq q t ht).2.2) h2⟩
            fun t ht => by obtain ⟨k, r, h, _⟩ := h5 t ht; exact ⟨k, r, h⟩
        rcases wrap_inv x he with ⟨_, rfl⟩ | ⟨e, vs, _, _, _, _, rfl⟩
        · exact hn
        · exact nice_one x hn (by simp [Keyed])
      simp only [evNodeX] at he
      split at he
      · cases E.pure_ok he; exact ⟨List.pairwise_singleton _ _, ⟨trivial, trivial⟩, trivial, trivial⟩
      · split at he
        · obtain ⟨items, h1, he⟩ := E.bind_ok he
          obtain ⟨kids, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact nice_one x (ihF _ _ _ h2).1 (itemsX_keyed x h1)
        · obtain ⟨v, _, he⟩ := E.bind_ok he
          have hm : Nice x [marker x.base] := ⟨List.pairwise_singleton _ _, ⟨trivial, trivial⟩, trivial, trivial⟩
          split at he
          · split at he
            · cases he
            · rename_i t _
              obtain ⟨items, h1, he⟩ := E.bind_ok he
              obtain ⟨kids, h3, he⟩ := E.bind_ok he
              cases E.pure_ok he
              exact nice_mark x (nice_one x (ihF _ _ _ h3).1 (itemsX_keyed x h1))
                fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact ⟨_, _, rfl⟩
          · cases E.pure_ok he; exact hm
        · exact hparts _ he
      · exact hparts _ he

/-- The tree of a mounted component has distinct keys and distinct names of items. -/
theorem evX_nice {n : Nat} {r : Rd} {o : Own} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (h : evRootX x n r o root sc = .ok ts) : Nice x ts := by
  obtain ⟨c, h1, h2⟩ := E.bind_ok h
  obtain ⟨g1, g2⟩ := (niceX_all x n).1 _ _ _ h1
  rcases crossed_inv x h2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · exact g1
  · exact nice_one x (nice_mark x g1 g2) (by simp [Keyed])

/-! ## The place of a node -/

/-- `place_split` of package 03: the nodes of one node of the markup have a key that starts with a position
    that does not depend on the scope, and no other node has this position. -/
theorem place_splitX (o : Own) : ∀ (m : Nat) (a : List Node), a.length ≤ m → ∀ (nd : Node) (b : List Node),
    isRun nd = false →
    ∃ j, ∀ (n : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ts : List (T V Unit)),
      evRunsX x n o f fns sc i (a ++ nd :: b) = .ok ts → ∃ n' A c B, evNodeX x n' o f fns sc nd = .ok c ∧
        ts = A ++ (c.map (T.pre (.pos (i + j))) ++ B) := by
  have base : ∀ (nd : Node) (b : List Node), isRun nd = false →
      ∀ (n : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ts : List (T V Unit)),
        evRunsX x n o f fns sc i (nd :: b) = .ok ts → ∃ n' A c B, evNodeX x n' o f fns sc nd = .ok c ∧
          ts = A ++ (c.map (T.pre (.pos (i + 0))) ++ B) := by
    intro nd b hr n f fns sc i ts he
    cases n with
    | zero => cases he
    | succ n =>
      simp only [evRunsX, hr, Bool.false_eq_true, ite_false] at he
      obtain ⟨c, h1, he⟩ := E.bind_ok he
      obtain ⟨tl, h2, he⟩ := E.bind_ok he
      cases E.pure_ok he
      exact ⟨n, [], c, tl, h1, rfl⟩
  have join : ∀ {nd : Node} {j i : Nat} {f : FCtx} {fns : Ns} {sc : EScope V}
      {hd tl : List (T V Unit)}, (∃ n' A c B, evNodeX x n' o f fns sc nd = .ok c ∧
        tl = A ++ (c.map (T.pre (.pos (i + 1 + j))) ++ B)) →
      ∃ n' A c B, evNodeX x n' o f fns sc nd = .ok c ∧
        hd ++ tl = A ++ (c.map (T.pre (.pos (i + (j + 1)))) ++ B) := by
    intro nd j i f fns sc hd tl ⟨n', A, c, B, h1, h2⟩
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e] at h2
    exact ⟨n', hd ++ A, c, B, h1, by rw [h2, List.append_assoc]⟩
  intro m
  induction m with
  | zero =>
    intro a ha nd b hr
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0, base nd b hr⟩
  | succ m ih =>
    intro a ha nd b hr
    cases a with
    | nil => exact ⟨0, base nd b hr⟩
    | cons d a =>
      have ha : a.length ≤ m := by simp at ha; omega
      by_cases hd : isRun d = true
      · have hdrop : ∀ a : List Node, (a ++ nd :: b).dropWhile isRun = a.dropWhile isRun ++ nd :: b := by
          intro a
          induction a with
          | nil => simp [hr]
          | cons u a iha => by_cases hu : isRun u = true <;> simp [hu, iha]
        obtain ⟨j, hj⟩ := ih (a.dropWhile isRun)
          (Nat.le_trans (List.dropWhile_sublist (l := a) isRun).length_le ha) nd b hr
        refine ⟨j + 1, fun n f fns sc i ts he => ?_⟩
        cases n with
        | zero => cases he
        | succ n =>
          simp only [List.cons_append, evRunsX, hd, ite_true] at he
          obtain ⟨s, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          rw [List.dropWhile_cons_of_pos hd, hdrop] at h2
          exact join (hd := [.text [.pos i] () s]) (hj _ _ _ _ _ _ h2)
      · obtain ⟨j, hj⟩ := ih a ha nd b hr
        refine ⟨j + 1, fun n f fns sc i ts he => ?_⟩
        cases n with
        | zero => cases he
        | succ n =>
          simp only [List.cons_append, evRunsX, hd, ite_false, Bool.false_eq_true] at he
          obtain ⟨c, _, he⟩ := E.bind_ok he
          obtain ⟨tl, h2, he⟩ := E.bind_ok he
          cases E.pure_ok he
          exact join (hj _ _ _ _ _ _ h2)

end SvelteElements.Pkg22CustomRenderers04
