/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: the life of one directive in a page.

  `life` says what the events of a page (`run`) contain about the directive at a position `i`, whatever
  the other directives, the oracle and the operations are: the events of its user effect, then those of
  re-evaluations while the element is shown, then the removal of the element, then those of its
  teardown. The requirements (`Pkg14ElementDirectives05Reqs.lean`) are read off from it.
-/
import SvelteRender.Pkg14ElementDirectives05Steps

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore

variable {V H : Type} (O : JsOracle V H)

/-! ## The events of one directive -/

/-- The events of the directive at position `i`, in order, with `none` for the removal of the host
    element from the document. -/
def proj (i : Nat) (log : List (PEv V)) : List (Option (Ev V)) :=
  log.filterMap (fun
    | .use j e => if j = i then some (some e) else none
    | .removed => some none)

theorem proj_append (i : Nat) (a b : List (PEv V)) : proj i (a ++ b) = proj i a ++ proj i b := by
  simp [proj, List.filterMap_append]

theorem proj_same (i : Nat) (l : List (Ev V)) : proj i (l.map (.use i)) = l.map some := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [proj, List.map_cons, List.filterMap_cons, ite_true] at ih ⊢; rw [ih]

theorem proj_other {i j : Nat} (h : j ≠ i) (l : List (Ev V)) : proj i (l.map (.use j)) = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [proj, List.map_cons, List.filterMap_cons, ite_eq_right h] at ih ⊢; exact ih

/-- The re-evaluations of an applied action, from its state `s0` when its user effect has run (`none` if
    it has not run to its end) to the state `s`. -/
inductive Re (s0 : Option (Applied V)) : List (Ev V) → Option (Applied V) → Prop
  | nil : Re s0 [] s0
  | snoc {l evs : List (Ev V)} {a b : Applied V} (h : Re s0 l (some a)) (hw : a.watch = true)
      (he : ReEvs O a evs b) : Re s0 (l ++ evs) (some b)

/-- The events of the teardown, if the action has been applied. -/
def tearO (s : Option (Applied V)) (sc : Scope V) (h : H) : List (Ev V) :=
  match s with
  | none => []
  | some a => (tearUse O (hostH sc) a h).evs

/-- What is known of the directive at position `i` in a page: `e0` are the events of its user effect, `s0`
    its result, and `q` a condition under which its teardown has run if the element is gone. -/
def Inv (i : Nat) (s0 : Option (Applied V)) (e0 : List (Ev V)) (q : Prop) (p : Page V H) : Prop :=
  (p.acts.map Prod.fst).Nodup ∧ ∃ l s, Re O s0 l s ∧
    (p.phase ≠ .gone → p.acts.lookup i = s ∧ proj i p.log = (e0 ++ l).map some) ∧
    (p.phase = .gone → ∃ t, proj i p.log = (e0 ++ l).map some ++ none :: t.map some ∧
      (t = [] ∨ ∃ sc h, t = tearO O s sc h) ∧ (q → ∃ sc h, t = tearO O s sc h))

variable {O}

theorem Inv.weaken {i : Nat} {s0 : Option (Applied V)} {e0 : List (Ev V)} {q q' : Prop} {p : Page V H}
    (h : Inv O i s0 e0 q p) (hq : q' → q) : Inv O i s0 e0 q' p := by
  obtain ⟨h1, l, s, h2, h3, h4⟩ := h
  refine ⟨h1, l, s, h2, h3, fun hg => ?_⟩
  obtain ⟨t, h5, h6, h7⟩ := h4 hg
  exact ⟨t, h5, h6, fun h => h7 (hq h)⟩

variable (O)

/-! ## Lists of applied actions -/

theorem lookup_none {β : Type} {i : Nat} : ∀ {l : List (Nat × β)}, i ∉ l.map Prod.fst → l.lookup i = none
  | [], _ => rfl
  | (j, a) :: l, h => by
    have hj : (i == j) = false := by
      rw [beq_eq_false_iff_ne]; intro he; exact h (by simp [he])
    rw [List.lookup_cons, hj]
    exact lookup_none (fun hc => h (by simp only [List.map_cons, List.mem_cons]; exact .inr hc))

theorem lookup_append {β : Type} {i j : Nat} (h : j ≠ i) (b : β) : ∀ l : List (Nat × β),
    (l ++ [(j, b)]).lookup i = l.lookup i
  | [] => by
    have hj : (i == j) = false := by rw [beq_eq_false_iff_ne]; exact fun he => h he.symm
    simp [List.lookup, hj]
  | (k, a) :: l => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons, lookup_append h b l]

theorem lookup_append_new {β : Type} {i : Nat} (b : β) : ∀ {l : List (Nat × β)}, i ∉ l.map Prod.fst →
    (l ++ [(i, b)]).lookup i = some b
  | [], _ => by simp
  | (k, a) :: l, h => by
    have hj : (i == k) = false := by
      rw [beq_eq_false_iff_ne]; intro he; exact h (by simp [he])
    rw [List.cons_append, List.lookup_cons, hj]
    exact lookup_append_new b (fun hc => h (by simp only [List.map_cons, List.mem_cons]; exact .inr hc))

theorem setAct_keys (i : Nat) (a : Applied V) (l : List (Nat × Applied V)) :
    (setAct i a l).map Prod.fst = l.map Prod.fst := by
  unfold setAct
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  show (if q.1 = i then (i, a) else q).1 = q.1
  split
  · rename_i h; exact h.symm
  · rfl

theorem setAct_other {i j : Nat} (h : j ≠ i) (a : Applied V) : ∀ l : List (Nat × Applied V),
    (setAct j a l).lookup i = l.lookup i
  | [] => rfl
  | (k, b) :: l => by
    show ((if k = j then (j, a) else (k, b)) :: setAct j a l).lookup i = _
    rw [List.lookup_cons]
    by_cases hk : k = j
    · subst hk
      have hj : (i == k) = false := by rw [beq_eq_false_iff_ne]; exact fun he => h he.symm
      rw [ite_eq_left rfl, List.lookup_cons, hj]; exact setAct_other h a l
    · rw [ite_eq_right hk, List.lookup_cons, setAct_other h a l]

theorem setAct_same {i : Nat} (a b : Applied V) : ∀ {l : List (Nat × Applied V)}, l.lookup i = some b →
    (setAct i a l).lookup i = some a
  | [], h => by cases h
  | (k, c) :: l, h => by
    show ((if k = i then (i, a) else (k, c)) :: setAct i a l).lookup i = _
    by_cases hk : k = i
    · rw [ite_eq_left hk, List.lookup_cons]; simp
    · have hj : (i == k) = false := by rw [beq_eq_false_iff_ne]; exact fun he => hk he.symm
      rw [ite_eq_right hk, List.lookup_cons, hj]
      rw [List.lookup_cons, hj] at h
      exact setAct_same a b h

/-! ## Teardowns -/

theorem add_proj_other {α : Type} {i j : Nat} (h : j ≠ i) (p : Page V H) (o : Out V H α) :
    proj i (p.add j o).log = proj i p.log := by
  show proj i (p.log ++ o.evs.map (.use j)) = _
  rw [proj_append, proj_other h, List.append_nil]

theorem add_proj_same {α : Type} (i : Nat) (p : Page V H) (o : Out V H α) :
    proj i (p.add i o).log = proj i p.log ++ o.evs.map some := by
  show proj i (p.log ++ o.evs.map (.use i)) = _
  rw [proj_append, proj_same]

/-- The teardowns: that of the action at position `i` runs at most once, and it runs if the sequence is not
    ended by an exception that no boundary handles. -/
theorem tearAll_spec (live : Bool) (i : Nat) : ∀ (L : List (Nat × Applied V)) (p : Page V H),
    (L.map Prod.fst).Nodup →
    (tearAll O live L p).1.phase = p.phase ∧ (tearAll O live L p).1.acts = p.acts ∧
    (tearAll O live L p).1.sc = p.sc ∧
    ∃ t, proj i (tearAll O live L p).1.log = proj i p.log ++ t.map some ∧
      (t = [] ∨ ∃ sc h, t = tearO O (L.lookup i) sc h) ∧
      ((tearAll O live L p).2 = none → ∃ sc h, t = tearO O (L.lookup i) sc h)
  | [], p, _ => ⟨rfl, rfl, rfl, [], by simp [tearAll], .inl rfl, fun _ => ⟨p.sc, p.heap, rfl⟩⟩
  | (j, a) :: L, p, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hj, hn⟩ := hn
    -- the rest, from a page that differs from `p` in what `a` did
    have cont : ∀ p' : Page V H, p'.phase = p.phase → p'.acts = p.acts → p'.sc = p.sc →
        p'.log = (p.add j (tearUse O (hostH p.sc) a p.heap)).log →
        (tearAll O live L p').1.phase = p.phase ∧ (tearAll O live L p').1.acts = p.acts ∧
        (tearAll O live L p').1.sc = p.sc ∧
        ∃ t, proj i (tearAll O live L p').1.log = proj i p.log ++ t.map some ∧
          (t = [] ∨ ∃ sc h, t = tearO O (((j, a) :: L).lookup i) sc h) ∧
          ((tearAll O live L p').2 = none → ∃ sc h, t = tearO O (((j, a) :: L).lookup i) sc h) := by
      intro p' h1 h2 h3 h4
      obtain ⟨g1, g2, g3, t, g4, g5, g6⟩ := tearAll_spec live i L p' hn
      refine ⟨g1.trans h1, g2.trans h2, g3.trans h3, ?_⟩
      by_cases hij : j = i
      · subst hij
        rw [lookup_none hj] at g5
        have ht : t = [] := by rcases g5 with h | ⟨_, _, h⟩ <;> exact h
        have hl : ((j, a) :: L).lookup j = some a := by simp [List.lookup]
        refine ⟨(tearUse O (hostH p.sc) a p.heap).evs, ?_, .inr ⟨p.sc, p.heap, by rw [hl]; rfl⟩,
          fun _ => ⟨p.sc, p.heap, by rw [hl]; rfl⟩⟩
        rw [g4, h4, add_proj_same, ht]; simp
      · have hl : ((j, a) :: L).lookup i = L.lookup i := by
          have : (i == j) = false := by rw [beq_eq_false_iff_ne]; exact fun he => hij he.symm
          rw [List.lookup_cons, this]
        rw [hl]
        exact ⟨t, by rw [g4, h4, add_proj_other hij], g5, g6⟩
    have stop : ∀ e : Err V, ∃ t, proj i (p.add j (tearUse O (hostH p.sc) a p.heap)).log = proj i p.log ++ t.map some ∧
        (t = [] ∨ ∃ sc h, t = tearO O (((j, a) :: L).lookup i) sc h) ∧
        ((some e : Option (Err V)) = none → ∃ sc h, t = tearO O (((j, a) :: L).lookup i) sc h) := by
      intro e
      by_cases hij : j = i
      · subst hij
        refine ⟨(tearUse O (hostH p.sc) a p.heap).evs, add_proj_same _ _ _, .inr ⟨p.sc, p.heap, ?_⟩,
          fun h => by cases h⟩
        simp [List.lookup, tearO]
      · exact ⟨[], by rw [add_proj_other hij]; simp, .inl rfl, fun h => by cases h⟩
    unfold tearAll
    dsimp only
    split
    · exact cont _ rfl rfl rfl rfl
    · split
      · exact cont _ rfl rfl rfl rfl
      · exact ⟨rfl, rfl, rfl, stop _⟩
    · exact ⟨rfl, rfl, rfl, stop _⟩

theorem remove_gone {live : Bool} {p : Page V H} (h : p.phase = .gone) : remove O live p = (p, none) :=
  ite_eq_left h

variable {O}
variable {i : Nat} {s0 : Option (Applied V)} {e0 : List (Ev V)} {q : Prop} {p : Page V H}

/-- After the removal of the element the page is gone. -/
theorem remove_phase (live : Bool) (hn : (p.acts.map Prod.fst).Nodup) :
    (remove O live p).1.phase = .gone := by
  unfold remove
  split
  · assumption
  · exact (tearAll_spec O live 0 p.acts _ hn).1

theorem remove_acts (live : Bool) (hn : (p.acts.map Prod.fst).Nodup) :
    (remove O live p).1.acts = p.acts := by
  unfold remove
  split
  · rfl
  · exact (tearAll_spec O live 0 p.acts _ hn).2.1

theorem remove_inv (live : Bool) (h : Inv O i s0 e0 q p) :
    Inv O i s0 e0 (q ∧ (remove O live p).2 = none) (remove O live p).1 := by
  by_cases hg : p.phase = .gone
  · rw [remove_gone O hg]; exact h.weaken (fun h => h.1)
  · obtain ⟨h1, l, s, h2, h3, _⟩ := h
    obtain ⟨h4, h5⟩ := h3 hg
    refine ⟨by rw [remove_acts live h1]; exact h1, l, s, h2,
      fun h => absurd (remove_phase live h1) h, fun _ => ?_⟩
    obtain ⟨_, _, _, t, g4, g5, g6⟩ := tearAll_spec O live i p.acts
      { p with phase := .gone, log := p.log ++ [.removed] } h1
    rw [h4] at g5 g6
    have hr : remove O live p = tearAll O live p.acts { p with phase := .gone, log := p.log ++ [.removed] } :=
      ite_eq_right hg
    rw [hr]
    refine ⟨t, ?_, g5, fun hq => g6 hq.2⟩
    rw [g4]
    show proj i (p.log ++ [.removed]) ++ _ = _
    rw [proj_append, h5, show proj i [(PEv.removed : PEv V)] = [none] from rfl, List.append_assoc]
    rfl

theorem Inv.handle (h : Inv O i s0 e0 q p) (l : List V) : Inv O i s0 e0 q { p with handled := l } := h

theorem fail_inv (b : Bool) (e : Err V) (h : Inv O i s0 e0 q p) :
    Inv O i s0 e0 (q ∧ (fail O b p e).2 = none) (fail O b p e).1 := by
  cases e with
  | model m => exact h.weaken (fun h => h.1)
  | js v =>
    cases b with
    | false => exact h.weaken (fun h => h.1)
    | true => exact remove_inv true h

theorem fail_acts (b : Bool) (e : Err V) (hn : (p.acts.map Prod.fst).Nodup) :
    (fail O b p e).1.acts = p.acts := by
  cases e with
  | model m => rfl
  | js v =>
    cases b with
    | false => rfl
    | true => exact remove_acts true hn

/-! ## The mount -/

variable (O)

/-- The user effects of the directives at other positions do not touch the directive at `i`. -/
theorem mount_inv (b : Bool) (el : V) : ∀ (L : List (Nat × Directive)) (p : Page V H),
    (p.acts.map Prod.fst ++ L.map Prod.fst).Nodup → i ∉ L.map Prod.fst → p.phase ≠ .gone →
    Inv O i s0 e0 q p →
    Inv O i s0 e0 (q ∧ (mountAll O b el L p).2 = none) (mountAll O b el L p).1
  | [], p, _, _, _, h => h.weaken (fun h => h.1)
  | (j, d) :: L, p, hn, hi, hp, h => by
    have hij : j ≠ i := fun he => hi (by simp [he])
    have hi' : i ∉ L.map Prod.fst := fun hc => hi (by
      simp only [List.map_cons, List.mem_cons]; exact .inr hc)
    have hadd : Inv O i s0 e0 q (p.add j (applyUse O (hostH p.sc) d el p.heap)) := by
      obtain ⟨h1, l, s, h2, h3, _⟩ := h
      refine ⟨h1, l, s, h2, fun hg => ?_, fun hg => absurd hg hp⟩
      rw [add_proj_other hij]; exact h3 hg
    unfold mountAll
    dsimp only
    split
    · rename_i a ha
      refine mount_inv b el L _ ?_ hi' hp ?_
      · show ((p.acts ++ [(j, a)]).map Prod.fst ++ _).Nodup
        rw [List.map_append, List.append_assoc]; exact hn
      · obtain ⟨h1, l, s, h2, h3, _⟩ := hadd
        refine ⟨?_, l, s, h2, fun hg => ?_, fun hg => absurd hg hp⟩
        · show ((p.acts ++ [(j, a)]).map Prod.fst).Nodup
          rw [List.map_append]
          refine List.Sublist.nodup ?_ hn
          exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
        · refine ⟨?_, (h3 hg).2⟩
          show (p.acts ++ [(j, a)]).lookup i = s
          rw [lookup_append hij]; exact (h3 hg).1
    · exact fail_inv b _ hadd

/-- The positions of the applied actions are among those of the directives. -/
theorem mount_keys (b : Bool) (el : V) : ∀ (L : List (Nat × Directive)) (p : Page V H),
    (p.acts.map Prod.fst ++ L.map Prod.fst).Nodup →
    ((mountAll O b el L p).1.acts.map Prod.fst).Sublist (p.acts.map Prod.fst ++ L.map Prod.fst)
  | [], p, _ => by simp [mountAll]
  | (j, d) :: L, p, hn => by
    unfold mountAll
    dsimp only
    split
    · rename_i a ha
      have := mount_keys b el L { p.add j (applyUse O (hostH p.sc) d el p.heap) with acts := p.acts ++ [(j, a)] }
        (by show ((p.acts ++ [(j, a)]).map Prod.fst ++ _).Nodup
            rw [List.map_append, List.append_assoc]; exact hn)
      refine this.trans ?_
      show ((p.acts ++ [(j, a)]).map Prod.fst ++ _).Sublist _
      rw [List.map_append, List.append_assoc]; exact List.Sublist.refl _
    · rw [fail_acts b _ (show ((p.add j _).acts.map Prod.fst).Nodup from (List.nodup_append.mp hn).1)]
      exact List.sublist_append_left _ _

/-- If the directives `L` have been applied without an exception, the others go on from there. -/
theorem mountAll_append (b : Bool) (el : V) : ∀ (L M : List (Nat × Directive)) (p p' : Page V H),
    (p.acts.map Prod.fst ++ L.map Prod.fst).Nodup →
    mountAll O b el L p = (p', none) → p'.phase ≠ .gone → mountAll O b el (L ++ M) p = mountAll O b el M p'
  | [], M, p, p', _, h, _ => by cases h; rfl
  | (j, d) :: L, M, p, p', hn, h, hp => by
    rw [List.cons_append]
    conv => lhs; unfold mountAll
    unfold mountAll at h
    dsimp only at h ⊢
    split
    · rename_i a ha
      rw [ha] at h
      refine mountAll_append b el L M _ p' ?_ h hp
      show ((p.acts ++ [(j, a)]).map Prod.fst ++ _).Nodup
      rw [List.map_append, List.append_assoc]; exact hn
    · rename_i e he
      rw [he] at h
      dsimp only at h
      exfalso
      cases e with
      | model m => cases h
      | js v =>
        cases b with
        | false => cases h
        | true =>
          have h1 : (fail O true (p.add j (applyUse O (hostH p.sc) d el p.heap)) (.js v)).1 = p' := by rw [h]
          apply hp
          rw [← h1]
          exact remove_phase true (show ((p.add j _).acts.map Prod.fst).Nodup from (List.nodup_append.mp hn).1)

theorem number_append : ∀ (n : Nat) (a b : List Directive),
    number n (a ++ b) = number n a ++ number (n + a.length) b
  | n, [], b => rfl
  | n, d :: a, b => by
    rw [List.cons_append, number, number, number_append (n + 1) a b, List.length_cons,
      List.cons_append, show n + 1 + a.length = n + (a.length + 1) by omega]

theorem number_keys : ∀ (n : Nat) (a : List Directive), (number n a).map Prod.fst = List.range' n a.length
  | _, [] => rfl
  | n, d :: a => by rw [number, List.map_cons, number_keys (n + 1) a]; rfl

theorem number_nodup (n : Nat) (a : List Directive) : ((number n a).map Prod.fst).Nodup := by
  rw [number_keys]; exact List.nodup_range'

/-! ## The operations -/

theorem change_inv (b : Bool) (which : Nat → Bool) : ∀ (L : List (Nat × Directive)) (p : Page V H),
    p.phase ≠ .gone → Inv O i s0 e0 q p →
    Inv O i s0 e0 (q ∧ (changeAll O b which L p).2 = none) (changeAll O b which L p).1
  | [], p, _, h => h.weaken (fun h => h.1)
  | (j, d) :: L, p, hp, h => by
    unfold changeAll
    split
    · rename_i a ha
      split
      · rename_i hw
        have hw' : a.watch = true := by
          cases hb : a.watch with
          | true => rfl
          | false => rw [hb] at hw; cases hw
        obtain ⟨c, x, hr, hev⟩ := reeval_evs O p.sc d a p.heap
        -- the page after the re-evaluation
        have hadd : Inv O i s0 e0 q
            { p.add j (reevalUse O (hostH p.sc) d a p.heap) with acts := setAct j c p.acts } := by
          obtain ⟨h1, l, s, h2, h3, _⟩ := h
          obtain ⟨h4, h5⟩ := h3 hp
          have hk : ((setAct j c p.acts).map Prod.fst).Nodup := by rw [setAct_keys]; exact h1
          by_cases hij : j = i
          · subst hij
            rw [ha] at h4; subst h4
            refine ⟨hk, l ++ (reevalUse O (hostH p.sc) d a p.heap).evs, some c, .snoc h2 hw' hev,
              fun hg => ⟨setAct_same c a ha, ?_⟩, fun hg => absurd hg hp⟩
            show proj j (p.add j _).log = _
            rw [add_proj_same, h5]; simp
          · refine ⟨hk, l, s, h2, fun hg => ⟨(setAct_other hij c p.acts).trans h4, ?_⟩, fun hg => absurd hg hp⟩
            show proj i (p.add j _).log = _
            rw [add_proj_other hij, h5]
        dsimp only
        rw [hr]
        cases x with
        | none => exact change_inv b which L _ hp hadd
        | some e => exact fail_inv b e hadd
      · exact change_inv b which L p hp h
    · exact change_inv b which L p hp h

theorem step_inv (b : Bool) (ds : List (Nat × Directive)) (o : Op V) (h : Inv O i s0 e0 q p) :
    Inv O i s0 e0 (q ∧ (step O b ds p o).2 = none) (step O b ds p o).1 := by
  -- a new phase other than gone, or the same page
  have keep : ∀ (ph : Phase), p.phase ≠ .gone → Inv O i s0 e0 (q ∧ True) { p with phase := ph } ∨ ph = .gone := by
    intro ph hp
    by_cases hg : ph = .gone
    · exact .inr hg
    · left
      obtain ⟨h1, l, s, h2, h3, _⟩ := h
      exact ⟨h1, l, s, h2, fun _ => h3 hp, fun hc => absurd hc hg⟩
  have same : Inv O i s0 e0 (q ∧ True) p := h.weaken (fun h => h.1)
  cases o with
  | change sc which =>
    show Inv O i s0 e0 (q ∧ (if _ then _ else _ : Page V H × Option (Err V)).2 = none) (if _ then _ else _ : Page V H × Option (Err V)).1
    split
    · rename_i hs
      exact change_inv O b which ds { p with sc := sc } (by show p.phase ≠ _; rw [hs]; intro h; cases h) h
    · exact h.weaken (fun h => h.1)
  | hide n =>
    show Inv O i s0 e0 (q ∧ (if _ then _ else _ : Page V H × Option (Err V)).2 = none) (if _ then _ else _ : Page V H × Option (Err V)).1
    split
    · rename_i hs
      split
      · exact remove_inv b h
      · rcases keep (.leaving n) (by rw [hs]; intro h; cases h) with h | h
        · exact h.weaken (fun h => ⟨h.1, trivial⟩)
        · cases h
    · exact h.weaken (fun h => h.1)
  | outroEnd =>
    unfold step
    dsimp only
    split
    · rename_i n hs
      split
      · exact remove_inv b h
      · rcases keep (.leaving (n - 1)) (by rw [hs]; intro h; cases h) with h | h
        · exact h.weaken (fun h => ⟨h.1, trivial⟩)
        · cases h
    · exact h.weaken (fun h => h.1)
  | resume =>
    unfold step
    dsimp only
    split
    · rename_i n hs
      rcases keep .shown (by rw [hs]; intro h; cases h) with h | h
      · exact h.weaken (fun h => ⟨h.1, trivial⟩)
      · cases h
    · exact h.weaken (fun h => h.1)
  | unmount => exact remove_inv false h

theorem steps_inv (b : Bool) (ds : List (Nat × Directive)) : ∀ (ops : List (Op V)) (p : Page V H) (q : Prop),
    Inv O i s0 e0 q p →
    Inv O i s0 e0 (q ∧ ∀ x ∈ (steps O b ds p ops).2, x = none) (steps O b ds p ops).1
  | [], p, q, h => h.weaken (fun h => h.1)
  | o :: os, p, q, h => by
    refine (steps_inv b ds os (step O b ds p o).1 _ (step_inv O b ds o h)).weaken (fun hq => ⟨⟨hq.1, ?_⟩, ?_⟩)
    · exact hq.2 _ (by simp [steps])
    · intro x hx; exact hq.2 x (by simp only [steps, List.mem_cons]; exact .inr hx)

/-! ## The life of a directive -/

/-- The directive `d` at position `i` of the start tag `items` is reached by the flush of the mount, at the
    page `p`: the user effects of the directives before it ran to their end. -/
structure Reached (b : Bool) (el : V) (items : List AttrItem) (sc : Scope V) (h : H) (i : Nat)
    (d : Directive) (p : Page V H) : Prop where
  split : ∃ pre post, useDirs items = pre ++ d :: post ∧ pre.length = i ∧
    mountAll O b el (number 0 pre) (start sc h) = (p, none)
  shown : p.phase = .shown

/-- What the user effect of the directive returned, if it ran to its end. -/
def result (o : Out V H (Applied V)) : Option (Applied V) :=
  match o.res with
  | .ok a => some a
  | .error _ => none

theorem reached_mount {b : Bool} {el : V} {items : List AttrItem} {sc : Scope V} {h : H} {i : Nat}
    {d : Directive} {p : Page V H} (hr : Reached O b el items sc h i d p) :
    proj i p.log = [] ∧ p.acts.lookup i = none ∧ p.phase = .shown ∧ ∃ post,
      (p.acts.map Prod.fst ++ i :: (number (i + 1) post).map Prod.fst).Nodup ∧
      mountAll O b el (number 0 (useDirs items)) (start sc h) =
        mountAll O b el ((i, d) :: number (i + 1) post) p := by
  obtain ⟨⟨pre, post, hs, rfl, hm⟩, hp⟩ := hr
  have hn : ((start sc h : Page V H).acts.map Prod.fst ++ (number 0 pre).map Prod.fst).Nodup := by
    show ([] ++ _ : List Nat).Nodup; exact number_nodup 0 pre
  have hi : pre.length ∉ (number 0 pre).map Prod.fst := by
    rw [number_keys]; simp
  have hinv := mount_inv O (i := pre.length) (s0 := none) (e0 := []) (q := True) b el (number 0 pre)
    (start sc h) hn hi (by intro h; cases h)
    ⟨List.nodup_nil, [], none, .nil, fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  rw [hm] at hinv
  have hg : p.phase ≠ .gone := by rw [hp]; intro h; cases h
  obtain ⟨h1, l, s, h2, h3, _⟩ := hinv
  obtain ⟨h4, h5⟩ := h3 hg
  have hl : l = [] ∧ s = none := by
    have : ∀ l s, Re O (none : Option (Applied V)) l s → l = [] ∧ s = none := by
      intro l s hre
      induction hre with
      | nil => exact ⟨rfl, rfl⟩
      | snoc _ _ _ ih => cases ih.2
    exact this l s h2
  rw [hl.1] at h5
  refine ⟨h5, h4.trans hl.2, hp, post, ?_, ?_⟩
  · have hk := mount_keys O b el (number 0 pre) (start sc h) hn
    rw [hm] at hk
    refine List.Sublist.nodup (List.Sublist.append_right hk _) ?_
    show (([] ++ (number 0 pre).map Prod.fst) ++ (number pre.length (d :: post)).map Prod.fst).Nodup
    rw [List.nil_append, ← List.map_append]
    have := number_append 0 pre (d :: post)
    rw [Nat.zero_add] at this
    rw [← this]; exact number_nodup _ _
  · rw [hs, number_append, Nat.zero_add]
    exact mountAll_append O b el _ _ _ _ hn hm hg

/-- **The life of the directive at position `i`**, for every page, whatever the other directives, the
    boundary and the operations are. -/
theorem life {b : Bool} {el : V} {items : List AttrItem} {sc : Scope V} {h : H} {i : Nat}
    {d : Directive} {p : Page V H} (hr : Reached O b el items sc h i d p) (ops : List (Op V)) :
    Inv O i (result (applyUse O (hostH p.sc) d el p.heap)) (applyUse O (hostH p.sc) d el p.heap).evs
      (∀ x ∈ (run O b el items sc h ops).2, x = none) (run O b el items sc h ops).1 := by
  obtain ⟨h1, h2, h3, post, h4, h5⟩ := reached_mount O hr
  have hg : p.phase ≠ .gone := by rw [h3]; intro h; cases h
  have hik : i ∉ p.acts.map Prod.fst := by
    intro hc
    exact (List.nodup_append.mp h4).2.2 i hc i (by simp) rfl
  -- after the user effect of the directive
  have hmount : Inv O i (result (applyUse O (hostH p.sc) d el p.heap)) (applyUse O (hostH p.sc) d el p.heap).evs
      ((mountAll O b el (number 0 (useDirs items)) (start sc h)).2 = none)
      (mountAll O b el (number 0 (useDirs items)) (start sc h)).1 := by
    rw [h5]
    have hlog : proj i (p.add i (applyUse O (hostH p.sc) d el p.heap)).log =
        (applyUse O (hostH p.sc) d el p.heap).evs.map some := by
      rw [add_proj_same, h1, List.nil_append]
    unfold mountAll
    dsimp only
    split
    · rename_i a ha
      refine (mount_inv O (q := True) b el (number (i + 1) post)
        { p.add i (applyUse O (hostH p.sc) d el p.heap) with acts := p.acts ++ [(i, a)] } ?_ ?_ hg ?_).weaken (fun h => ⟨trivial, h⟩)
      · show ((p.acts ++ [(i, a)]).map Prod.fst ++ _).Nodup
        rw [List.map_append, List.append_assoc]; exact h4
      · exact (List.nodup_cons.mp (List.nodup_append.mp h4).2.1).1
      · refine ⟨?_, [], some a, ?_, fun _ => ⟨lookup_append_new a hik, ?_⟩, fun hc => absurd hc hg⟩
        · show ((p.acts ++ [(i, a)]).map Prod.fst).Nodup
          rw [List.map_append]
          refine List.Sublist.nodup ?_ h4
          exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
        · have : result (applyUse O (hostH p.sc) d el p.heap) = some a := by unfold result; rw [ha]
          rw [this]; exact .nil
        · rw [List.append_nil]; exact hlog
    · rename_i e he
      refine (fail_inv (q := True) b e ?_).weaken (fun h => ⟨trivial, h⟩)
      refine ⟨(List.nodup_append.mp h4).1, [], none, ?_, fun _ => ⟨h2, ?_⟩, fun hc => absurd hc hg⟩
      · have : result (applyUse O (hostH p.sc) d el p.heap) = none := by unfold result; rw [he]
        rw [this]; exact .nil
      · rw [List.append_nil]; exact hlog
  refine (steps_inv O b (number 0 (useDirs items)) ops _ _ hmount).weaken (fun hq => ⟨?_, ?_⟩)
  · exact hq _ (by simp [run])
  · intro x hx; exact hq x (by simp only [run, List.mem_cons]; exact .inr hx)

end SvelteRender.Pkg14ElementDirectives05
