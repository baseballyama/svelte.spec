/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: the elements of a page
  (sec-css-analysis-template, sec-styling-terms). `fine_page`: at every position of a possible page, what
  selector matching asks about (the ancestors and the preceding siblings) is what AncestorElements and
  PossibleElementSiblings find; `page_ancestors`, `page_siblings`: the same as statements about element
  instances; `match_marks`: if a selector matches element instances on the page, ApplySelector succeeds,
  and it marks every element instance that takes part in the match.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Sound
import SvelteStyle.Pkg17Styling06Marks

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle

variable {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop}

/-! ## Positions -/

/-- The elements of the template that stand for the element instances around a child at a level of a
    position: the parent (`adj`), or every ancestor (sec-ancestorelements). -/
def inst : List (Frame At) → Bool → At → Prop
  | [] => fun _ _ => False
  | f :: rest => around1 f.i (inst rest)

/-- AncestorElements finds the elements `P` from the source of the element (sec-ancestorelements). -/
def Hung (t : List Node) (P : Bool → At → Prop) (i : Info At) : Prop :=
  ∀ e, i.src = some e → ∀ adj p, P adj p → Up t adj e.ctx p

/-- The searches find the preceding siblings `bs` (nearest first) of an element, and theirs
    (sec-possibleelementsiblings). -/
def Back (t : List Node) (x : Tree At) : List (Tree At) → Prop
  | [] => True
  | s :: ss => (∀ adj y, First adj (s :: ss) y → SibsOK t adj y x) ∧ Back t s ss

/-- What holds at a position of a page: every element around it is known (`Loc`), and the searches find its
    ancestors and its preceding siblings, and theirs
    (sec-css-analysis-template). -/
def Fine (t : List Node) (O : AttrOracle) (mk : At → Bool) (fr : Info At → Prop) : List (Frame At) → Tree At → Prop
  | [], x => Loc t O mk fr x.info
  | f :: rest, x => Loc t O mk fr x.info ∧ Fine t O mk fr rest (.mk f.i []) ∧ Hung t (inst (f :: rest)) x.info ∧
      (∀ s ∈ f.before, Loc t O mk fr s.info ∧ Hung t (inst (f :: rest)) s.info) ∧ Back t x f.before

theorem Fine.loc {ctx : List (Frame At)} {x : Tree At} (h : Fine t O mk fr ctx x) : Loc t O mk fr x.info := by
  cases ctx with
  | nil => exact h
  | cons f rest => exact h.1

theorem back_info {x y : Tree At} (h : x.info = y.info) : ∀ {l : List (Tree At)}, Back t x l → Back t y l
  | [], _ => trivial
  | _ :: _, hb => ⟨fun adj z hz e e' h1 h2 => hb.1 adj z hz e e' h1 (by rw [h]; exact h2), hb.2⟩

/-- Only the element at a position matters, not its children. -/
theorem fine_info {ctx : List (Frame At)} {x y : Tree At} (h : x.info = y.info) (hf : Fine t O mk fr ctx x) : Fine t O mk fr ctx y := by
  cases ctx with
  | nil => simp only [Fine] at hf ⊢; rw [← h]; exact hf
  | cons f rest =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hf
    exact ⟨h ▸ h1, h2, h ▸ h3, h4, back_info h h5⟩

theorem row_get {k : Tree At} {G : List (Tree At)} : ∀ {F : List (Tree At)}, Row t (F ++ k :: G) → ∀ adj y, Last adj F y → SibsOK t adj y k
  | [], _, _, _, h => by simp [Last] at h
  | z :: F, h, adj, y, hy => by
    by_cases hF : F = []
    · subst hF
      have := hy.1
      rw [List.mem_singleton] at this; subst this
      exact h.1 adj k ⟨List.mem_cons_self, fun _ => rfl⟩
    · rcases List.mem_cons.mp hy.1 with rfl | hm
      · cases adj with
        | false => exact h.1 false k ⟨List.mem_append_right _ List.mem_cons_self, by simp⟩
        | true =>
          refine row_get h.2 true y ⟨?_, fun _ => ?_⟩
          · have := hy.2 rfl
            cases F with
            | nil => exact absurd rfl hF
            | cons a F => rw [List.getLast?_cons_cons] at this; exact List.mem_of_getLast? this
          · have := hy.2 rfl
            cases F with
            | nil => exact absurd rfl hF
            | cons a F => rwa [List.getLast?_cons_cons] at this
      · refine row_get h.2 adj y ⟨hm, fun ha => ?_⟩
        have := hy.2 ha
        cases F with
        | nil => exact absurd rfl hF
        | cons a F => rwa [List.getLast?_cons_cons] at this

theorem back_of_row : ∀ (b : List (Tree At)) (k : Tree At) (G : List (Tree At)), Row t (b.reverse ++ k :: G) → Back t k b
  | [], _, _, _ => trivial
  | s :: ss, k, G, h => by
    refine ⟨fun adj y hy => row_get h adj y ⟨List.mem_reverse.mpr hy.1, fun ha => ?_⟩, back_of_row ss s (k :: G) (by simpa using h)⟩
    have := hy.2 ha
    simpa using this

mutual

theorem fine_tree : ∀ (T : Tree At) (ctx : List (Frame At)), Hang t O mk fr (inst ctx) T → Fine t O mk fr ctx T →
    ∀ q ∈ treePos ctx T, Fine t O mk fr q.ctx q.t
  | .mk i kids, ctx, hh, hf, q, hq => by
    rw [treePos, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hf
    · cases hh with
      | mk _ _ hr hk => exact fine_kids kids i ctx [] (by simpa using hr) (by simpa using hk) (fine_info (x := .mk i kids) (y := .mk i []) rfl hf) q hq

theorem fine_kids : ∀ (ks : List (Tree At)) (i : Info At) (ctx : List (Frame At)) (before : List (Tree At)),
    Row t (before.reverse ++ ks) → (∀ k ∈ before ++ ks, Hang t O mk fr (around1 i (inst ctx)) k) → Fine t O mk fr ctx (.mk i []) →
    ∀ q ∈ kidsPos i ctx before ks, Fine t O mk fr q.ctx q.t
  | [], _, _, _, _, _, _, q, hq => by simp [kidsPos] at hq
  | k :: ks, i, ctx, before, hr, hk, hf, q, hq => by
    rw [kidsPos, List.mem_append] at hq
    have hat : ∀ x ∈ before ++ k :: ks, Loc t O mk fr x.info ∧ Hung t (around1 i (inst ctx)) x.info := fun x hx => by
      have := hk x hx
      cases this with
      | mk h1 h2 _ _ => exact ⟨h1, h2⟩
    rcases hq with hq | hq
    · refine fine_tree k ({ i, before, after := ks } :: ctx) (hk k (by simp)) ⟨(hat k (by simp)).1, hf, (hat k (by simp)).2, fun s hs => hat s (by simp [show s ∈ before from hs]),
        back_of_row before k ks hr⟩ q hq
    · exact fine_kids ks i ctx (k :: before) (by simpa using hr) (fun x hx => hk x (by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with h | h | h <;> simp [h])) hf q hq

end

/-- The page with the root element `D` shows the template `t` (sec-styling-terms): elements that are not
    element instances of the component (they satisfy `fr`), with any number of instances of it among them. -/
def Page (t : List Node) (O : AttrOracle) (mk : At → Bool) (fr : Info At → Prop) (D : Tree At) : Prop :=
  Rend t O mk fr (.deco [] (.root t)) [D]

theorem fine_page (hfr : ∀ i, fr i → i.src = none) {D : Tree At} (h : Page t O mk fr D) : ∀ p ∈ treePos [] D, Fine t O mk fr p.ctx p.t := by
  have hs := rend_sem hfr h (fun h => by obtain ⟨_, _, _, _, h⟩ := h; simp at h)
  have hh := hs.hang (fun _ _ => False) (fun _ _ h => h.elim) D List.mem_cons_self
  refine fine_tree D [] hh ?_
  cases hh with
  | mk h' _ _ _ => exact h'

/-! ## Candidates of a combinator -/

theorem fine_anc : ∀ (ctx : List (Frame At)) (x : Tree At), Fine t O mk fr ctx x → ∀ q ∈ ancestorsAux x ctx,
    Fine t O mk fr q.ctx q.t ∧ ∀ e, q.info.src = some e → inst ctx false e
  | [], _, _, q, hq => by simp [ancestorsAux] at hq
  | f :: rest, x, h, q, hq => by
    rw [ancestorsAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨fine_info (x := .mk f.i []) (y := f.parentTree x) rfl h.2.1, fun e he => .inl he⟩
    · have h2 := fine_info (x := .mk f.i []) (y := f.parentTree x) rfl h.2.1
      obtain ⟨h3, h4⟩ := fine_anc rest _ h2 q hq
      exact ⟨h3, fun e he => .inr ⟨rfl, h4 e he⟩⟩

theorem fine_parent {ctx : List (Frame At)} {x : Tree At} : ∀ q ∈ (ancestorsAux x ctx).take 1, ∀ e, q.info.src = some e → inst ctx true e := by
  intro q hq e he
  cases ctx with
  | nil => simp [ancestorsAux] at hq
  | cons f rest =>
    simp only [ancestorsAux, List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; exact .inl he

theorem prev_mem (x : Tree At) (f : Frame At) (rest : List (Frame At)) : ∀ (l between : List (Tree At)) (q : Pos At),
    q ∈ prevAux x f rest l between → ∃ xs s ss X, l = xs ++ s :: ss ∧ q = ⟨s, { f with before := ss, after := X } :: rest⟩
  | [], _, q, hq => by simp [prevAux] at hq
  | s :: ss, between, q, hq => by
    rw [prevAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨[], s, ss, _, rfl, rfl⟩
    · obtain ⟨xs, s', ss', X, hl, hq'⟩ := prev_mem x f rest ss (s :: between) q hq
      exact ⟨s :: xs, s', ss', X, by simp [hl], hq'⟩

theorem back_drop : ∀ (xs : List (Tree At)) (x s : Tree At) (ss : List (Tree At)), Back t x (xs ++ s :: ss) → Back t s ss
  | [], _, _, _, h => h.2
  | a :: xs, _, s, ss, h => back_drop xs a s ss h.2

theorem fine_prev {ctx : List (Frame At)} {x : Tree At} (h : Fine t O mk fr ctx x) : ∀ q ∈ Pos.prevSibs ⟨x, ctx⟩,
    Fine t O mk fr q.ctx q.t ∧ SibsOK t false q.t x ∧ (q ∈ (Pos.prevSibs ⟨x, ctx⟩).take 1 → SibsOK t true q.t x) := by
  intro q hq
  cases ctx with
  | nil => simp [Pos.prevSibs] at hq
  | cons f rest =>
    simp only [Pos.prevSibs] at hq ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨xs, s, ss, X, hl, rfl⟩ := prev_mem x f rest _ _ q hq
    have hs : s ∈ f.before := by rw [hl]; simp
    refine ⟨⟨(h4 s hs).1, h2, (h4 s hs).2, fun y hy => h4 y (by rw [hl]; simp [show y ∈ ss from hy]), back_drop xs x s ss (hl ▸ h5)⟩, ?_, fun hq1 => ?_⟩
    · cases hb : f.before with
      | nil => rw [hb] at hs; simp at hs
      | cons a l => rw [hb] at h5 hs; exact h5.1 false s ⟨hs, by simp⟩
    · cases hb : f.before with
      | nil => rw [hb] at hs; simp at hs
      | cons a l =>
        rw [hb] at h5 hq1
        simp only [prevAux, List.take_succ_cons, List.take_zero, List.mem_singleton, Pos.mk.injEq] at hq1
        obtain ⟨rfl, _⟩ := hq1
        exact h5.1 true s ⟨List.mem_cons_self, fun _ => rfl⟩

/-- **css.analysis.descendant**, on the page: the element instances among the ancestors of an element
    instance come from elements that AncestorElements finds, and the parent from one that it finds with
    adjacentOnly, wherever snippets are rendered and whatever other components put around their
    children. -/
theorem page_ancestors (hfr : ∀ i, fr i → i.src = none) {D : Tree At} (h : Page t O mk fr D) {p : Pos At} (hp : p ∈ treePos [] D)
    {e : At} (he : p.info.src = some e) {q : Pos At} {e' : At} (he' : q.info.src = some e') :
    (q ∈ p.ancestors → e' ∈ ancestorElements t e.ctx false) ∧ (q ∈ p.ancestors.take 1 → e' ∈ ancestorElements t e.ctx true) := by
  obtain ⟨x, ctx⟩ := p
  have hf := fine_page hfr h _ hp
  have hin := (hf.loc.1 e he).inT
  cases ctx with
  | nil => simp [Pos.ancestors, ancestorsAux]
  | cons f rest =>
    exact ⟨fun hq => (ancestors_iff t false hin e').mpr (hf.2.2.1 e he false e' ((fine_anc _ x hf q hq).2 e' he')),
      fun hq => (ancestors_iff t true hin e').mpr (hf.2.2.1 e he true e' (fine_parent q hq e' he'))⟩

/-- **css.analysis.sibling**, on the page: an element instance and one before it among the children of an
    element, whichever block, iteration, snippet or component they come from, come from elements each of which
    PossibleElementSiblings finds for the other, in the direction of the search; with adjacentOnly if they
    are next to each other. -/
theorem page_siblings (hfr : ∀ i, fr i → i.src = none) {D : Tree At} (h : Page t O mk fr D) {p : Pos At} (hp : p ∈ treePos [] D)
    {e : At} (he : p.info.src = some e) {q : Pos At} {e' : At} (he' : q.info.src = some e') (adj : Bool)
    (hq : q ∈ if adj then p.prevSibs.take 1 else p.prevSibs) :
    some e' ∈ possibleSiblings t .bwd adj e.ctx ∧ some e ∈ possibleSiblings t .fwd adj e'.ctx := by
  have hf := fine_page hfr h _ hp
  have hq' : q ∈ p.prevSibs := by
    cases adj with
    | true => exact List.mem_of_mem_take hq
    | false => exact hq
  obtain ⟨h1, h2, h3⟩ := fine_prev hf q hq'
  have key : SibsOK t adj q.t p.t := by
    cases adj with
    | true => exact h3 hq
    | false => exact h2
  obtain ⟨k1, k2⟩ := key e' e he' he
  exact ⟨(siblings_iff t .bwd adj (hf.loc.1 e he).inT _).mpr k2, (siblings_iff t .fwd adj (h1.loc.1 e' he').inT _).mpr k1⟩

/-! ## From a match to the marks -/

theorem mem_els_map {l : List At} {f : At → Bool × Marks} {p : At} (hp : p ∈ l) {i : Nat} (hi : i ∈ (f p).2.els) :
    i ∈ ((l.map f).foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty).els :=
  (mem_folded .els i _).mpr ⟨_, List.mem_map_of_mem hp, hi⟩

/-- The candidate of the previous relative selector is one that the analysis looks at. -/
theorem cand_step {ctx : List (Frame At)} {x : Tree At} (hf : Fine t O mk fr ctx x) {e : At}
    (he : x.info.src = some e) {c : Comb} (hc : c ≠ .column) {q : Pos At} (hq : q ∈ combCands (some c) ⟨x, ctx⟩) {e' : At}
    (he' : q.info.src = some e') : Fine t O mk fr q.ctx q.t ∧
      match c with
      | .desc => e' ∈ (searchOf t).anc e.ctx false
      | .child => e' ∈ (searchOf t).anc e.ctx true
      | .next => some e' ∈ (searchOf t).sib .bwd true e.ctx
      | .sub => some e' ∈ (searchOf t).sib .bwd false e.ctx
      | .column => False := by
  have hin := (hf.loc.1 e he).inT
  have hung : ∀ adj p, inst ctx adj p → Up t adj e.ctx p := by
    cases ctx with
    | nil => intro _ _ h; exact h.elim
    | cons f rest => exact hf.2.2.1 e he
  cases c with
  | desc =>
    obtain ⟨h1, h2⟩ := fine_anc ctx x hf q hq
    exact ⟨h1, (ancestors_iff t false hin e').mpr (hung _ _ (h2 e' he'))⟩
  | child =>
    exact ⟨(fine_anc ctx x hf q (List.mem_of_mem_take hq)).1, (ancestors_iff t true hin e').mpr (hung _ _ (fine_parent q hq e' he'))⟩
  | next =>
    obtain ⟨h1, _, h3⟩ := fine_prev hf q (List.mem_of_mem_take hq)
    exact ⟨h1, (siblings_iff t .bwd true hin _).mpr (h3 hq e' e he' he).2⟩
  | sub =>
    obtain ⟨h1, h2, _⟩ := fine_prev hf q hq
    exact ⟨h1, (siblings_iff t .bwd false hin _).mpr (h2 e' e he' he).2⟩
  | column => exact absurd rfl hc

/-- The analysis looks at the element `p` for the previous relative selector (sec-applycombinator). -/
def Cand (S : Search) (c : Option Comb) (e p : At) : Prop :=
  (c = some .desc ∧ p ∈ S.anc e.ctx false) ∨ (c = some .child ∧ p ∈ S.anc e.ctx true) ∨
  (c = some .next ∧ some p ∈ S.sib .bwd true e.ctx) ∨ (c = some .sub ∧ some p ∈ S.sib .bwd false e.ctx)

/-- What ApplySelector marks for a candidate is marked (sec-applycombinator). -/
theorem comb_marks (S : Search) (env : Env) (fuel : Nat) (r : Rel) (sels : List Rel) (to : Nat) (rc : RCtx) (e p : At)
    (hc : Cand S r.comb e p) {i : Nat} (hi : i ∈ (applySelector S env fuel sels rc p .bwd 0 to).2.els) :
    i ∈ (applyCombinator S env (fuel + 1) r sels 0 to rc e .bwd).2.els := by
  rw [applyCombinator.eq_def]
  rcases hc with ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ <;> simp only [hc]
  · exact mem_els_map (f := fun p => applySelector S env fuel sels rc p .bwd 0 to) h hi
  · exact mem_els_map (f := fun p => applySelector S env fuel sels rc p .bwd 0 to) h hi
  · exact (mem_folded .els i _).mpr ⟨_, List.mem_map_of_mem h, hi⟩
  · exact (mem_folded .els i _).mpr ⟨_, List.mem_map_of_mem h, hi⟩

/-- What ApplySelector marks when it succeeds: the element, and what it marks for the candidates of the
    combinator (sec-applyselector). -/
theorem sel_marks (S : Search) (env : Env) (fuel : Nat) (sels : List Rel) (rc : RCtx) (e : At) (k : Nat) (r : Rel) (hr : sels[k]? = some r)
    (h : (applySelector S env (fuel + 1) sels rc e .bwd 0 (k + 1)).1 = true) :
    e.id ∈ (applySelector S env (fuel + 1) sels rc e .bwd 0 (k + 1)).2.els ∧
    ∀ i ∈ (applyCombinator S env fuel r sels 0 k rc e .bwd).2.els, i ∈ (applySelector S env (fuel + 1) sels rc e .bwd 0 (k + 1)).2.els := by
  rw [applySelector.eq_def] at h ⊢
  simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr, Option.getD_some, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  simp only [h1, ↓reduceIte] at h2 ⊢
  simp only [h2]
  exact ⟨List.mem_append_right _ (by simp), fun i hi => List.mem_append_left _ (List.mem_append_right _ hi)⟩

/-- **A match on the page is found, and its elements are marked** (sec-applyselector, sec-css-scoped-elements):
    if the first `k + 1` relative selectors of `rels` match a position of a page, each an element instance
    (`req`), then ApplySelector succeeds at the source, and `rels` still match if every element also has to
    have a source that ApplySelector marks. -/
theorem match_marks (o : Opq At) (env : Env) (rc : RCtx) (rels : List Rel) (hok : OkRels rels)
    (hS : AttrsHypG (searchOf t).pav O (elements t)) (req : Rel → Pos At → Bool) (hreq : ∀ r q, req r q = true → q.info.src.isSome = true) :
    ∀ k (x : Tree At) (ctx : List (Frame At)) (e : At), Fine t O mk fr ctx x → x.info.src = some e →
      mRels o req rels (k + 1) ⟨x, ctx⟩ none = true →
      Chain (searchOf t) env rc rels k e ∧
      ∀ (M : Nat → Prop) (fuel : Nat), 2 * k + 1 ≤ fuel → (∀ i ∈ (applySelector (searchOf t) env fuel rels rc e .bwd 0 (k + 1)).2.els, M i) →
        ∀ req' : Rel → Pos At → Bool, (∀ r q e, req r q = true → q.info.src = some e → Loc t O mk fr q.info → M e.id → req' r q = true) →
          mRels o req' rels (k + 1) ⟨x, ctx⟩ none = true := by
  have hloc : ∀ {i : Info At}, Loc t O mk fr i → LocS O (elements t) i := fun h e he => by
    have := h.1 e he
    exact ⟨(elements_iff t e).mpr ⟨this.inT, this.isEl⟩, this.attrs, this.tag⟩
  intro k
  induction k with
  | zero =>
    intro x ctx e hf he hm
    rw [mRels_succ] at hm
    cases hr : rels[0]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
      rw [hr] at hm
      simp only [Bool.and_eq_true, ↓reduceIte] at hm
      obtain ⟨⟨d, hd⟩, hcomb⟩ := hok 0 r hr
      simp only [↓reduceIte] at hcomb
      have hch : Chain (searchOf t) env rc rels 0 e :=
        .first hr hcomb (mightApply_sound (searchOf t) hS o env rc e ⟨x, ctx⟩ he (hloc hf.loc) d r hd hm.1.1)
      refine ⟨hch, fun M fuel hfu hM req' hreq' => ?_⟩
      obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      have hs := (sel_marks _ env fuel rels rc e 0 r hr (chain_apply _ env rc rels 0 e hch _)).1
      rw [mRels_succ, hr]
      simp only [Bool.and_eq_true, ↓reduceIte]
      exact ⟨⟨hm.1.1, hreq' r _ e hm.1.2 he hf.loc (hM _ hs)⟩, trivial⟩
  | succ k ih =>
    intro x ctx e hf he hm
    rw [mRels_succ] at hm
    cases hr : rels[k + 1]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
      rw [hr] at hm
      simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
      obtain ⟨⟨hmc, hrq⟩, q, hq, hmq⟩ := hm
      obtain ⟨⟨d, hd⟩, hcomb⟩ := hok (k + 1) r hr
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at hcomb
      have hma := mightApply_sound (searchOf t) hS o env rc e ⟨x, ctx⟩ he (hloc hf.loc) d r hd hmc
      have hsrc : ∃ e', q.info.src = some e' := by
        have := hmq
        rw [mRels_succ] at this
        split at this
        · simp at this
        · simp only [Bool.and_eq_true] at this
          exact Option.isSome_iff_exists.mp (hreq _ q this.1.2)
      obtain ⟨e', he'⟩ := hsrc
      have step : Fine t O mk fr q.ctx q.t ∧ Cand (searchOf t) r.comb e e' ∧
          (Chain (searchOf t) env rc rels k e' → Chain (searchOf t) env rc rels (k + 1) e) := by
        rcases hcomb with hc | hc | hc | hc <;> rw [hc] at hq <;> obtain ⟨h1, h2⟩ := cand_step hf he (by simp) hq he'
        · exact ⟨h1, .inl ⟨hc, h2⟩, fun h => .desc hr hc h2 hma h⟩
        · exact ⟨h1, .inr (.inl ⟨hc, h2⟩), fun h => .child hr hc h2 hma h⟩
        · exact ⟨h1, .inr (.inr (.inl ⟨hc, h2⟩)), fun h => .sib hr (.inl hc) (by rw [hc]; exact h2) hma h⟩
        · exact ⟨h1, .inr (.inr (.inr ⟨hc, h2⟩)), fun h => .sib hr (.inr hc) (by rw [hc]; exact h2) hma h⟩
      obtain ⟨hfq, hcand, hch⟩ := step
      obtain ⟨ih1, ih2⟩ := ih q.t q.ctx e' hfq he' hmq
      have hch := hch ih1
      refine ⟨hch, fun M fuel hfu hM req' hreq' => ?_⟩
      obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨hs, hs'⟩ := sel_marks _ env (fuel + 1) rels rc e (k + 1) r hr (chain_apply _ env rc rels (k + 1) e hch _)
      rw [mRels_succ, hr]
      simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true]
      refine ⟨⟨hmc, hreq' r _ e hrq he hf.loc (hM _ hs)⟩, q, hq, ?_⟩
      exact ih2 M fuel (by omega) (fun i hi => hM i (hs' i (comb_marks _ env fuel r rels (k + 1) rc e e' hcand hi))) req' hreq'

end SvelteStyle.Pkg17Styling06
