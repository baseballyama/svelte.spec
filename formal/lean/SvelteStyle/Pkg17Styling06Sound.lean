/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: ApplySelector succeeds along a chain of candidates
  (`chain_apply`) and RelativeSelectorMightApply at the source of an element instance that the compound
  selector matches (`mightApply_sound`), as in `FullPrune.lean`, for the searches of a template with
  snippets and render sites (sec-applyselector, sec-relativeselectormightapply).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Render

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle

/-- An element with a source has it in `S`, with attributes and a name that the source allows
    (sec-styling-terms, sec-attribute-runtime-client). -/
def LocS (O : AttrOracle) (S : List At) (i : Info At) : Prop :=
  ∀ e, i.src = some e → e ∈ S ∧ AttrsOK O e.node.attrs i.attrs ∧
    ((∃ id as k, e.node = .el id i.tag as k) ∨ e.isDyn = true)

/-- The template elements `S` have attributes with values and no directives or spread attributes,
    and `pav` over-approximates the values of their expressions (`AttrsHyp` for any `pav`)
    (sec-possibleattributevalues). -/
def AttrsHypG (pav : Bool → List Chunk → Option (List String)) (O : AttrOracle) (S : List At) : Prop :=
  ∀ x ∈ S, attrsCore x.node.attrs = true ∧ PAVSoundG pav O x.node.attrs

theorem ammP_of_attr {pav : Bool → List Chunk → Option (List String)} {O : AttrOracle}
    {S : List At} {name : String} {exp : Option String} {op : Option Matcher} {ci : Bool}
    {e : At} {i : Info At} {w : String} (hS : AttrsHypG pav O S) (hl : LocS O S i)
    (he : i.src = some e) (hw : i.attr? name = some w)
    (ht : ∀ x m, exp = some x → op = some m → testAttribute m x ci w = true) :
    ammP pav name exp op ci e.node.attrs = true := by
  obtain ⟨hmem, hA, _⟩ := hl e he
  obtain ⟨v, hv, hav⟩ := hA name w hw
  simp only [ammP, ammListP_sound pav O name exp op ci _ (hS e hmem).1 (hS e hmem).2 v w hv hav ht,
    Bool.or_true]

/-- A chain of elements of the template along which ApplySelector of the relative selectors `A`,
    from the last backwards, succeeds (sec-applyselector, sec-applycombinator): the first relative
    selector has no combinator; each relative selector might apply to its element
    (RelativeSelectorMightApply, for every fuel); the element of the previous one is one of the
    candidates of the combinator: an element ancestor (descendant combinator), the element parent
    (`>`), or an element of PossibleElementSiblings (`+`, `~`). -/
inductive Chain (A0 : Search) (env : Env) (rc : RCtx) (A : List Rel) : Nat → At → Prop where
  | first {e : At} {r : Rel} : A[0]? = some r → r.comb = none →
      (∀ fuel, (mightApply A0 env fuel r rc e .bwd).1 = true) → Chain A0 env rc A 0 e
  | desc {k : Nat} {e e' : At} {r : Rel} : A[k + 1]? = some r → r.comb = some .desc →
      e' ∈ A0.anc e.ctx false →
      (∀ fuel, (mightApply A0 env fuel r rc e .bwd).1 = true) → Chain A0 env rc A k e' →
      Chain A0 env rc A (k + 1) e
  | child {k : Nat} {e e' : At} {r : Rel} : A[k + 1]? = some r → r.comb = some .child →
      e' ∈ A0.anc e.ctx true →
      (∀ fuel, (mightApply A0 env fuel r rc e .bwd).1 = true) → Chain A0 env rc A k e' →
      Chain A0 env rc A (k + 1) e
  | sib {k : Nat} {e e' : At} {r : Rel}  : A[k + 1]? = some r →
      (r.comb = some .next ∨ r.comb = some .sub) →
      some e' ∈ A0.sib .bwd (r.comb == some Comb.next) e.ctx →
      (∀ fuel, (mightApply A0 env fuel r rc e .bwd).1 = true) → Chain A0 env rc A k e' →
      Chain A0 env rc A (k + 1) e

/-- **ApplySelector succeeds along a chain** (sec-applyselector): for every fuel, ApplySelector
    of the first `k + 1` relative selectors of `A`, backwards from the element at the end of a
    chain, is true. -/
theorem chain_apply (A0 : Search) (env : Env) (rc : RCtx) (A : List Rel) :
    ∀ k e, Chain A0 env rc A k e → ∀ fuel, (applySelector A0 env fuel A rc e .bwd 0 (k + 1)).1 = true := by
  intro k e h
  induction h with
  | @first e r hr hc hm =>
    intro fuel
    cases fuel with
    | zero => rw [applySelector]
    | succ fuel =>
      rw [applySelector]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.zero_add,
        Nat.sub_self, hr, Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApply A0 env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinator A0 env fuel r A 0 0 rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinator]
        | succ fuel => rw [applyCombinator]; simp [hc]
      rcases hac : applyCombinator A0 env fuel r A 0 0 rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @desc k e e' r hr hc hanc hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelector]
    | succ fuel =>
      rw [applySelector]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApply A0 env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinator A0 env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinator]
        | succ fuel =>
          rw [applyCombinator]
          simp only [hc]
          simp only [Bool.or_eq_true]
          left
          exact marks_any _ _ e' (by
            first
            | (rw [show (some Comb.desc == some Comb.child) = false from rfl]; exact hanc)
            | (rw [show (Comb.desc == Comb.child) = false from rfl]; exact hanc)
            | simpa using hanc) (ih fuel)
      rcases hac : applyCombinator A0 env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @child k e e' r hr hc hanc hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelector]
    | succ fuel =>
      rw [applySelector]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApply A0 env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinator A0 env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinator]
        | succ fuel =>
          rw [applyCombinator]
          simp only [hc]
          simp only [Bool.or_eq_true]
          left
          exact marks_any _ _ e' (by
            first
            | (rw [show (some Comb.child == some Comb.child) = true from rfl]; exact hanc)
            | (rw [show (Comb.child == Comb.child) = true from rfl]; exact hanc)
            | simpa using hanc) (ih fuel)
      rcases hac : applyCombinator A0 env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @sib k e e' r hr hc hs hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelector]
    | succ fuel =>
      rw [applySelector]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApply A0 env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinator A0 env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinator]
        | succ fuel =>
          rw [applyCombinator]
          rcases hc with hc | hc <;> rw [hc] at hs <;> simp only [hc] <;>
            simp only [Bool.or_eq_true] <;> left <;>
            exact marks_any _ _ (some e') hs (ih fuel)
      rcases hac : applyCombinator A0 env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl

variable {O : AttrOracle} {S : List At}

/-- **Step 1 of RelativeSelectorMightApply is sound on the extended fragment**: for a compound
    selector of the fragment that an element instance matches, it is true at its source, for
    every fuel. -/
theorem simplesApply_sound (A0 : Search) (hS : AttrsHypG A0.pav O S) (o : Opq At) (env : Env)
    (rc : RCtx) (e : At) (q : Pos At) (he : q.info.src = some e) (hl : LocS O S q.info) :
    ∀ (d : Nat) (r : Rel) (dir : Dir) (ss : List Simple) (fuel : Nat), ss.all (okSimple d) = true →
      (∀ s ∈ ss, s.isPC "global" = true → 1 < r.sels.length) → mCmp o q ss = true →
      (simplesApply A0 env fuel r rc e dir ss).1 = true := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihd =>
  intro r dir ss
  induction ss with
  | nil => intro fuel _ _ _; cases fuel <;> simp [simplesApply]
  | cons s ss ih =>
    intro fuel hp hg hm
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [mCmp_cons, Bool.and_eq_true] at hm
    have hg' : ∀ s ∈ ss, s.isPC "global" = true → 1 < r.sels.length :=
      fun x hx => hg x (List.mem_cons_of_mem _ hx)
    cases fuel with
    | zero => rw [simplesApply]
    | succ fuel =>
      have hc : ∀ k : Marks, (let (b, k2) := simplesApply A0 env fuel r rc e dir ss; (b, k ++ k2)).1 = true := by
        intro k
        have := ih fuel hp.2 hg' hm.2
        rcases hx : simplesApply A0 env fuel r rc e dir ss with ⟨b, k2⟩
        rw [hx] at this; exact this
      cases s with
      | type n ns =>
        simp only [simplesApply]
        have hb : basicMatch q.info (.type n ns) = true := by
          rw [← mS_plain o q _ rfl]; exact hm.1
        have : (n == "*" || e.isDyn || e.tagIs n) = true := by
          simp only [basicMatch, Bool.or_eq_true] at hb
          obtain ⟨_, _, ht⟩ := hl e he
          rcases hb with hb | hb
          · simp [hb]
          · rcases ht with ⟨id, as, k, hn⟩ | hd
            · simp only [At.tagIs, hn]; rw [ciEq_comm] at hb; simp [hb]
            · simp [hd]
        simp only [this, ↓reduceIte]; exact hc {}
      | id n =>
        simp only [simplesApply]
        have hb : basicMatch q.info (.id n) = true := by rw [← mS_plain o q _ rfl]; exact hm.1
        simp only [basicMatch, beq_iff_eq] at hb
        have ha := ammP_of_attr (exp := some n) (op := some .eq) (ci := false) hS hl he hb
          (fun x m hx hm => by cases hx; cases hm; simp [testAttribute])
        simp only [ha, ↓reduceIte]; exact hc {}
      | cls n =>
        simp only [simplesApply]
        have hb : basicMatch q.info (.cls n) = true := by rw [← mS_plain o q _ rfl]; exact hm.1
        simp only [basicMatch] at hb
        split at hb
        · rename_i w hw
          have ha := ammP_of_attr (exp := some n) (op := some .incl) (ci := false) hS hl he hw
            (fun x m hx hm => by cases hx; cases hm; simpa [testAttribute] using hb)
          simp only [ha, ↓reduceIte]; exact hc {}
        · simp at hb
      | attr n m v f =>
        simp only [simplesApply]
        have hb : basicMatch q.info (.attr n m v f) = true := by rw [← mS_plain o q _ rfl]; exact hm.1
        simp only [basicMatch] at hb
        split at hb
        · simp at hb
        · rename_i w hw
          have ha : ammP A0.pav n v m (htmlAttrCi n f) e.node.attrs = true :=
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
      | nth t => simp only [simplesApply]; exact hc {}
      | pct t => simp only [simplesApply]; exact hc {}
      | pe n a => simp only [simplesApply]; exact hc {}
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
          simp only [simplesApply]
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
            simp only [simplesApply]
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
                    let (b, k) := applySelector A0 env fuel' t rc e .bwd 0 t.length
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
                  · have hma : ∀ fuel, (mightApply A0 env fuel r' rc e .bwd).1 = true := by
                      intro fuel
                      cases fuel with
                      | zero => rw [mightApply]
                      | succ fuel =>
                        rw [mightApply]
                        exact ihd d' (Nat.lt_succ_self _) r' .bwd r'.sels fuel hsels
                          (fun x hx hgx => okFirst_global hfirst hx hgx) hmc'
                    have hch : Chain A0 env rc [r'] 0 e := Chain.first (by simp) hcomb hma
                    have happ := chain_apply A0 env rc [r'] 0 e hch fuel'
                    simp only [ht, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                      List.length_nil, Nat.zero_add]
                    rcases hx : applySelector A0 env fuel' [r'] rc e Dir.bwd 0 1 with ⟨b, k⟩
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
                    rcases applySelector A0 env fuel' (t0 :: ts) rc e Dir.bwd 0 (t0 :: ts).length with ⟨b, k⟩
                    cases b <;> simp [hgt]
              simp only [simplesApply]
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
              simp only [simplesApply]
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
theorem mightApply_sound (A0 : Search) (hS : AttrsHypG A0.pav O S) (o : Opq At) (env : Env)
    (rc : RCtx) (e : At) (q : Pos At) (he : q.info.src = some e) (hl : LocS O S q.info)
    (d : Nat) (r : Rel) (hok : r.okD d = true) (hm : mCmp o q r.sels = true) :
    ∀ fuel, (mightApply A0 env fuel r rc e .bwd).1 = true := by
  simp only [Rel.okD, Bool.and_eq_true] at hok
  intro fuel
  cases fuel with
  | zero => rw [mightApply]
  | succ fuel =>
    rw [mightApply]
    exact simplesApply_sound A0 hS o env rc e q he hl d r .bwd r.sels fuel hok.2
      (fun x hx hgx => okFirst_global hok.1 hx hgx) hm

end SvelteStyle.Pkg17Styling06
