/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: the values of the bound places during a flush (sec-bindthis).

  A `Plan` says which place each directive denotes for given values of its parts: the accessors read and write this place, as
  long as the objects on the way to it (the frame `F`) are not replaced. `flush_rest`: if each BindThis of the page has its
  reference at its own place before the flush and no other place has one, then the same holds after the flush, whatever is
  created, destroyed and moved in it.
-/
import SvelteRender.Pkg11Bindings08Shape

namespace SvelteRender.Pkg11Bindings08

theorem refersTo_inj {v : Val} {t u : Tgt} (h : refersTo v t = true) (h' : refersTo v u = true) : t = u := by
  cases v <;> simp only [refersTo, decide_eq_true_eq, Bool.false_eq_true] at h h'
  all_goals exact h.symm.trans h'

theorem refersTo_null (t : Tgt) : refersTo .null t = false := rfl

/-! ## Places -/

/-- The accessors `a` with the values `ps` read and write the place `x`: in every view that has the values of `r0` at the
    frame `F` (the objects of the member chain), `get` gives its value, and `set` assigns it (a component instance possibly as
    a state proxy). (sec-bindingaccessors, sec-bind-this) -/
def Plain (F : Cell → Prop) (r0 : Reader) (a : Acc) (ps : List Nat) (x : Cell) : Prop :=
  ¬ F x ∧ ∀ rd : Reader, (∀ y, F y → rd y = r0 y) → a.get rd ps = rd x ∧
    ∀ v, ∃ v', a.set rd v ps = some [(x, v')] ∧ (∀ t, refersTo v' t = refersTo v t) ∧ (v = .null → v' = .null)

/-- The places of the directives of a page. `D`: the directives; `cell`: the place that a directive denotes for given values
    of its parts. -/
structure Plan where
  F : Cell → Prop
  r0 : Reader
  D : Dir → Prop
  cell : Dir → List Nat → Cell
  plain : ∀ d, D d → ∀ ps, Plain F r0 d.acc ps (cell d ps)

/-- The place of a BindThis: that of its directive for the values that its parts have now. -/
def Plan.at (P : Plan) (b : BI) : Cell := P.cell b.dir b.parts

/-- A place that a directive of the page can denote. -/
def Plan.Rg (P : Plan) (x : Cell) : Prop := ∃ d, P.D d ∧ ∃ ps, P.cell d ps = x

/-- The objects on the way to the places are those of the plan, in both views. -/
def Plan.Fr (P : Plan) (w : World) : Prop := ∀ y, P.F y → w.cur y = P.r0 y ∧ w.view y = P.r0 y

theorem Plan.rg_at (P : Plan) {b : BI} (h : P.D b.dir) : P.Rg (P.at b) := ⟨_, h, _, rfl⟩

theorem Plan.not_frame (P : Plan) {d : Dir} (h : P.D d) (ps : List Nat) : ¬ P.F (P.cell d ps) := (P.plain d h ps).1

theorem Plan.holds_eq (P : Plan) {b : BI} (h : P.D b.dir) (ps : List Nat) {rd : Reader} (hr : ∀ y, P.F y → rd y = P.r0 y) :
    holds rd b ps = refersTo (rd (P.cell b.dir ps)) b.tgt := by
  rw [holds, ((P.plain _ h ps).2 rd hr).1]

/-- An assignment through the accessors of a directive is an assignment to its place. -/
theorem Plan.assign_eq (P : Plan) {b : BI} (h : P.D b.dir) (ps : List Nat) (raw : Cell → Bool) (all : Bool) {rd : Reader}
    (hr : ∀ y, P.F y → rd y = P.r0 y) (v : Val) (w : World) :
    ∃ v', (∀ t, refersTo v' t = refersTo v t) ∧ (v = .null → v' = .null) ∧
      (assign raw all rd b ps v w).cur = put w.cur (P.cell b.dir ps, v') ∧
      (assign raw all rd b ps v w).view =
        (if all || raw (P.cell b.dir ps) then put w.view (P.cell b.dir ps, v') else w.view) := by
  obtain ⟨v', h1, h2, h3⟩ := ((P.plain _ h ps).2 rd hr).2 v
  refine ⟨v', h2, h3, ?_, ?_⟩
  · simp [assign, h1, puts]
  · simp only [assign, h1, puts, List.filter_cons, List.filter_nil]
    split <;> rfl

theorem put_same (rd : Reader) (x : Cell) (v : Val) : put rd (x, v) x = v := by simp [put]
theorem put_other (rd : Reader) {x y : Cell} (h : y ≠ x) (v : Val) : put rd (x, v) y = rd y := by simp [put, h]

theorem Plan.fr_assign (P : Plan) {b : BI} (h : P.D b.dir) (ps : List Nat) (raw : Cell → Bool) (all : Bool) {rd : Reader}
    (hr : ∀ y, P.F y → rd y = P.r0 y) (v : Val) {w : World} (hw : P.Fr w) : P.Fr (assign raw all rd b ps v w) := by
  obtain ⟨v', _, _, h1, h2⟩ := P.assign_eq h ps raw all hr v w
  intro y hy
  have hn : y ≠ P.cell b.dir ps := fun e => P.not_frame h ps (e ▸ hy)
  rw [h1, h2]
  refine ⟨by rw [put_other _ hn]; exact (hw y hy).1, ?_⟩
  split
  · rw [put_other _ hn]; exact (hw y hy).2
  · exact (hw y hy).2

/-- What a run of the render effect of a BindThis does to the places: nothing if its place refers to the target already, and
    otherwise it assigns the target there and null at the previous place if that one still refers to it.
    (sec-bindthis step 2.a.iii) -/
theorem Plan.run_eq (P : Plan) {b : BI} (h : P.D b.dir) (raw : Cell → Bool) (all : Bool) (prev : Option (List Nat)) {w : World}
    (hw : P.Fr w) : P.Fr (bindRun raw all b prev w) ∧
    ((refersTo (w.cur (P.at b)) b.tgt = true ∧ bindRun raw all b prev w = w) ∨
      (refersTo (w.cur (P.at b)) b.tgt = false ∧
        ((∀ q, prev = some q → P.cell b.dir q ≠ P.at b) →
          refersTo ((bindRun raw all b prev w).cur (P.at b)) b.tgt = true ∧
          (∀ q, prev = some q → refersTo ((bindRun raw all b prev w).cur (P.cell b.dir q)) b.tgt = false) ∧
          ∀ y, y ≠ P.at b → (bindRun raw all b prev w).cur y = w.cur y ∨
            ((bindRun raw all b prev w).cur y = .null ∧ refersTo (w.cur y) b.tgt = true)))) := by
  have hc : ∀ y, P.F y → w.cur y = P.r0 y := fun y hy => (hw y hy).1
  have h0 := P.holds_eq h b.parts hc
  simp only [bindRun, h0]
  change _ ∧ ((refersTo (w.cur (P.at b)) b.tgt = true ∧ _) ∨ _)
  cases hr : refersTo (w.cur (P.at b)) b.tgt
  · rw [Plan.at] at hr
    simp only [hr, Bool.false_eq_true, ite_false, false_and, true_and, false_or]
    obtain ⟨v, hv, _, h1, h2⟩ := P.assign_eq h b.parts raw all hc (.ref b.tgt) w
    have hw1 := P.fr_assign h b.parts raw all hc (.ref b.tgt) hw
    have hv' : refersTo v b.tgt = true := by rw [hv]; simp [refersTo]
    cases prev with
    | none =>
      refine ⟨hw1, fun _ => ⟨?_, by simp, fun y hy => .inl ?_⟩⟩
      · simp only [h1, Plan.at, put_same, hv']
      · simp only [h1]; exact put_other _ hy v
    | some q =>
      have hc1 : ∀ y, P.F y → (assign raw all w.cur b b.parts (.ref b.tgt) w).cur y = P.r0 y := fun y hy => (hw1 y hy).1
      simp only [P.holds_eq h q hc]
      obtain ⟨v2, _, hv2, h3, _⟩ := P.assign_eq h q raw all hc1 .null (assign raw all w.cur b b.parts (.ref b.tgt) w)
      have hv2 := hv2 rfl
      split
      · rename_i hq
        refine ⟨P.fr_assign h q raw all hc1 .null hw1, fun hne => ?_⟩
        have hne := hne q rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [h3, put_other _ (Ne.symm hne), h1, Plan.at, put_same, hv']
        · intro q' e; cases e
          rw [h3, put_same, hv2]; rfl
        · intro y hy
          by_cases e : y = P.cell b.dir q
          · subst e
            exact .inr ⟨by rw [h3, put_same, hv2], hq⟩
          · exact .inl (by rw [h3, put_other _ e, h1]; exact put_other _ hy v)
      · rename_i hq
        refine ⟨hw1, fun hne => ⟨?_, ?_, fun y hy => .inl ?_⟩⟩
        · rw [h1, Plan.at, put_same, hv']
        · intro q' e; cases e
          rw [h1, put_other _ (show P.cell b.dir q ≠ P.cell b.dir b.parts from hne q rfl)]
          simpa using hq
        · rw [h1]; exact put_other _ hy v
  · rw [Plan.at] at hr
    simp only [hr, ite_true, true_and, Bool.true_eq_false, false_and, or_false]
    exact ⟨hw, trivial⟩

/-- What the teardown of a BindThis does to the places. (sec-bindthis step 2.b) -/
theorem Plan.drop_eq (P : Plan) {b : BI} (h : P.D b.dir) (raw : Cell → Bool) {w : World} (hw : P.Fr w) :
    P.Fr (bindDrop raw b w) ∧
    ((refersTo (w.view (P.at b)) b.tgt = false ∧ bindDrop raw b w = w) ∨
      (refersTo (w.view (P.at b)) b.tgt = true ∧ (bindDrop raw b w).cur = put w.cur (P.at b, .null) ∧
        (bindDrop raw b w).view = put w.view (P.at b, .null))) := by
  have hc : ∀ y, P.F y → w.view y = P.r0 y := fun y hy => (hw y hy).2
  simp only [bindDrop, P.holds_eq h b.parts hc]
  change _ ∧ ((refersTo (w.view (P.at b)) b.tgt = false ∧ _) ∨ _)
  cases hr : refersTo (w.view (P.at b)) b.tgt
  · rw [Plan.at] at hr
    simp only [hr, Bool.false_eq_true, ite_false, true_and, false_and, or_false]
    exact ⟨hw, trivial⟩
  · rw [Plan.at] at hr
    simp only [hr, ite_true, true_and, Bool.true_eq_false, false_and, false_or]
    obtain ⟨v, _, hv, h1, h2⟩ := P.assign_eq h b.parts raw true hc .null w
    rw [hv rfl] at h1 h2
    exact ⟨P.fr_assign h b.parts raw true hc .null hw, h1, by rw [h2]; rfl⟩

theorem exec_passive (raw : Cell → Bool) (w : World) {o : Op} (h : o.passive) :
    (exec raw w o).cur = w.cur ∧ (exec raw w o).view = w.view := by
  cases o <;> first | exact ⟨rfl, rfl⟩ | exact h.elim

/-! ## Before and after a flush -/

/-- Two BindThis effects with the same number are the same. -/
theorem units_inj {A : List Un} (h : (A.map Un.id).Nodup) {u v : Un} (hu : u ∈ A) (hv : v ∈ A) (e : u.id = v.id) : u = v := by
  induction A with
  | nil => cases hu
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hu with hu | hu <;> rcases List.mem_cons.1 hv with hv | hv
    · rw [hu, hv]
    · exact absurd (List.mem_map_of_mem (f := Un.id) hv) (by rw [← e, hu]; exact h.1)
    · exact absurd (List.mem_map_of_mem (f := Un.id) hu) (by rw [e, hv]; exact h.1)
    · exact ih h.2 hu hv

/-- The directives of the units are those of the page. -/
def Plan.Dirs (P : Plan) (B : List Un) : Prop := ∀ x, .b x ∈ B → P.D x.dir

/-- Between flushes: each BindThis has its reference at its own place, and no other place of the page has a reference. -/
structure Plan.Rest (P : Plan) (B : List Un) (w : World) : Prop where
  fr : P.Fr w
  same : ∀ x, P.Rg x → w.view x = w.cur x
  has : ∀ b, .b b ∈ B → refersTo (w.cur (P.at b)) b.tgt = true
  only : ∀ x, P.Rg x → ∀ t, refersTo (w.cur x) t = true → ∃ b, .b b ∈ B ∧ b.tgt = t ∧ P.at b = x

/-- The BindThis effects denote different places. -/
def Plan.Distinct (P : Plan) (B : List Un) : Prop := ∀ a b, .b a ∈ B → .b b ∈ B → P.at a = P.at b → a.tgt.id = b.tgt.id

theorem Plan.Rest.inj {P : Plan} {B : List Un} {w : World} (h : P.Rest B w) (hB : (B.map Un.id).Nodup) {a b : BI}
    (ha : .b a ∈ B) (hb : .b b ∈ B) (e : P.at a = P.at b) : a = b := by
  have h1 := h.has a ha
  have h2 := h.has b hb
  rw [e] at h1
  have := units_inj hB ha hb (by simp only [Un.id, refersTo_inj h1 h2])
  cases this; rfl

/-! ### The traversal: teardowns -/

/-- During the traversal: `done` are the BindThis effects whose teardown has run. -/
structure Plan.InNow (P : Plan) (B : List Un) (w0 : World) (done : BI → Prop) (w : World) : Prop where
  fr : P.Fr w
  gone : ∀ b, .b b ∈ B → done b → w.cur (P.at b) = .null ∧ w.view (P.at b) = .null
  here : ∀ b, .b b ∈ B → ¬ done b → refersTo (w.cur (P.at b)) b.tgt = true ∧ refersTo (w.view (P.at b)) b.tgt = true
  rest : ∀ x, (∀ b, .b b ∈ B → done b → P.at b ≠ x) → w.cur x = w0.cur x

theorem Plan.now_step (P : Plan) {B : List Un} {w0 w : World} (hr : P.Rest B w0) (hB : (B.map Un.id).Nodup) (hD : P.Dirs B)
    (raw : Cell → Bool) {done : BI → Prop} (h : P.InNow B w0 done w) {o : Op}
    (ho : o.passive ∨ ∃ x, .b x ∈ B ∧ o = .drop x) :
    P.InNow B w0 (fun b => done b ∨ .drop b = o) (exec raw w o) := by
  rcases ho with ho | ⟨x, hx, rfl⟩
  · obtain ⟨e1, e2⟩ := exec_passive raw w ho
    have hn : ∀ b, .drop b ≠ o := by rintro b rfl; exact ho.elim
    have : (fun b => done b ∨ .drop b = o) = done := by funext b; simp [hn b]
    rw [this]
    exact ⟨fun y hy => by rw [e1, e2]; exact h.fr y hy, by rw [e1, e2]; exact h.gone, by rw [e1, e2]; exact h.here,
      by rw [e1]; exact h.rest⟩
  · obtain ⟨f, hd⟩ := P.drop_eq (hD x hx) raw h.fr
    change P.InNow B w0 _ (bindDrop raw x w)
    rcases hd with ⟨hv, e⟩ | ⟨hv, e1, e2⟩
    · have hdx : done x := Classical.byContradiction (fun hn => by
        have := (h.here x hx hn).2; rw [hv] at this; cases this)
      have : (fun b => done b ∨ Op.drop b = .drop x) = done := by
        funext b; simp only [Op.drop.injEq, eq_iff_iff, or_iff_left_iff_imp]; rintro rfl; exact hdx
      rw [this, e]; exact h
    · refine ⟨f, ?_, ?_, ?_⟩
      · intro b hb hdb
        rw [e1, e2]
        by_cases e : P.at b = P.at x
        · rw [e, put_same, put_same]; exact ⟨rfl, rfl⟩
        · rw [put_other _ e, put_other _ e]
          rcases hdb with hdb | hdb
          · exact h.gone b hb hdb
          · cases hdb; exact absurd rfl e
      · intro b hb hdb
        have hne : P.at b ≠ P.at x := by
          intro e
          cases hr.inj hB hb hx e
          exact hdb (.inr rfl)
        rw [e1, e2, put_other _ hne, put_other _ hne]
        exact h.here b hb (fun hd => hdb (.inl hd))
      · intro y hy
        rw [e1, put_other _ (fun e => hy x hx (.inr rfl) e.symm)]
        exact h.rest y (fun b hb hdb => hy b hb (.inl hdb))

theorem Plan.now_all (P : Plan) {B : List Un} {w0 : World} (hr : P.Rest B w0) (hB : (B.map Un.id).Nodup) (hD : P.Dirs B)
    (raw : Cell → Bool) (ops : List Op) : ∀ (done : BI → Prop) (w : World), P.InNow B w0 done w →
    (∀ o ∈ ops, o.passive ∨ ∃ x, .b x ∈ B ∧ o = .drop x) →
    P.InNow B w0 (fun b => done b ∨ .drop b ∈ ops) (execs raw ops w) := by
  induction ops with
  | nil => intro done w h _; simpa [execs] using h
  | cons o ops ih =>
    intro done w h ho
    have h1 := ih _ _ (P.now_step hr hB hD raw h (ho o List.mem_cons_self)) (fun x hx => ho x (List.mem_cons_of_mem _ hx))
    simpa [execs, or_assoc] using h1

theorem Plan.Rest.start {P : Plan} {B : List Un} {w0 : World} (h : P.Rest B w0) (hD : P.Dirs B) :
    P.InNow B w0 (fun _ => False) w0 :=
  ⟨h.fr, fun _ _ h => h.elim, fun b hb _ => ⟨h.has b hb, by rw [h.same _ (P.rg_at (hD b hb))]; exact h.has b hb⟩, fun _ _ => rfl⟩

/-! ### The second traversal: moves -/

/-- During the runs of the render effects of the BindThis effects that stay; `R`: the operations that are left. -/
structure Plan.InMid (P : Plan) (B A : List Un) (R : List Op) (w : World) : Prop where
  fr : P.Fr w
  src : ∀ x, P.Rg x → ∀ t, refersTo (w.cur x) t = true → ∃ a, .b a ∈ A ∧ a.tgt = t ∧
    (x = P.at a ∨ ∃ old, .b (a.at old) ∈ B ∧ x = P.at (a.at old) ∧ .rerun a old ∈ R)
  one : ∀ x y, P.Rg x → P.Rg y → ∀ t, refersTo (w.cur x) t = true → refersTo (w.cur y) t = true → x = y
  has : ∀ a old, .b a ∈ A → .b (a.at old) ∈ B → refersTo (w.cur (P.at a)) a.tgt = true ∨
    (.rerun a old ∈ R ∧ P.at (a.at old) ≠ P.at a)
  left : ∀ b, .b b ∈ B → w.cur (P.at b) = .null ∨ ∃ t, refersTo (w.cur (P.at b)) t = true

theorem Plan.mid_step (P : Plan) {B A : List Un} (hB : (B.map Un.id).Nodup) (hA : (A.map Un.id).Nodup)
    (hD : P.Dirs A) (hd : P.Distinct A) (raw : Cell → Bool) {R : List Op} {a : BI} {old : List Nat} {w : World}
    (ha : .b a ∈ A) (hb : .b (a.at old) ∈ B) (h : P.InMid B A (.rerun a old :: R) w) :
    P.InMid B A R (exec raw w (.rerun a old)) := by
  obtain ⟨f, hc⟩ := P.run_eq (hD a ha) raw false (some old) h.fr
  change P.InMid B A R (bindRun raw false a (some old) w)
  have uniq : ∀ a' old', .b a' ∈ A → .b (a'.at old') ∈ B → a'.tgt = a.tgt → a' = a ∧ old' = old := by
    intro a' old' h1 h2 e
    have e1 := units_inj hA h1 ha (by simp only [Un.id, e])
    cases e1
    have e2 := units_inj hB h2 hb rfl
    simp only [Un.b.injEq, BI.at, BI.mk.injEq, true_and] at e2
    exact ⟨rfl, e2⟩
  rcases hc with ⟨hr, e⟩ | ⟨hr, hc⟩
  · rw [e]
    refine ⟨h.fr, ?_, h.one, ?_, h.left⟩
    · intro x hx t ht
      obtain ⟨a', h1, h2, h3⟩ := h.src x hx t ht
      refine ⟨a', h1, h2, ?_⟩
      rcases h3 with h3 | ⟨old', h3, h4, h5⟩
      · exact .inl h3
      · rcases List.mem_cons.1 h5 with h5 | h5
        · cases h5
          subst h2
          exact .inl (h.one _ _ hx (P.rg_at (hD a ha)) _ ht hr)
        · exact .inr ⟨old', h3, h4, h5⟩
    · intro a' old' h1 h2
      rcases h.has a' old' h1 h2 with h3 | ⟨h3, h4⟩
      · exact .inl h3
      · rcases List.mem_cons.1 h3 with h3 | h3
        · cases h3; exact .inl hr
        · exact .inr ⟨h3, h4⟩
  · have hq : P.at (a.at old) ≠ P.at a := by
      rcases h.has a old ha hb with h3 | ⟨_, h3⟩
      · rw [hr] at h3; cases h3
      · exact h3
    obtain ⟨c1, c2, c3⟩ := hc (by rintro q e; cases e; exact hq)
    have c2 := c2 old rfl
    change refersTo ((bindRun raw false a (some old) w).cur (P.at (a.at old))) a.tgt = false at c2
    generalize bindRun raw false a (some old) w = w' at f c1 c2 c3 ⊢
    -- where the target of `a` is: only at its new place
    have tgtOnly : ∀ x, P.Rg x → refersTo (w'.cur x) a.tgt = true → x = P.at a := by
      intro x hx ht
      refine Classical.byContradiction (fun hne => ?_)
      rcases c3 x hne with e | ⟨e, _⟩
      · rw [e] at ht
        obtain ⟨a', h1, h2, h3⟩ := h.src x hx _ ht
        rcases h3 with h3 | ⟨old', h3, h4, h5⟩
        · have := units_inj hA h1 ha (by simp only [Un.id, h2])
          cases this; exact hne h3
        · obtain ⟨rfl, rfl⟩ := uniq a' old' h1 h3 h2
          rw [← h4, e, ht] at c2; cases c2
      · rw [e] at ht; cases ht
    have others : ∀ x t, t ≠ a.tgt → refersTo (w'.cur x) t = true → x ≠ P.at a ∧ refersTo (w.cur x) t = true := by
      intro x t hne ht
      have hx : x ≠ P.at a := by rintro rfl; exact hne (refersTo_inj ht c1)
      rcases c3 x hx with e | ⟨e, _⟩
      · exact ⟨hx, by rw [← e]; exact ht⟩
      · rw [e] at ht; cases ht
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      by_cases e : t = a.tgt
      · subst e
        exact ⟨a, ha, rfl, .inl (tgtOnly x hx ht)⟩
      · obtain ⟨_, h0⟩ := others x t e ht
        obtain ⟨a', h1, h2, h3⟩ := h.src x hx t h0
        refine ⟨a', h1, h2, h3.imp_right (fun ⟨old', h3, h4, h5⟩ => ⟨old', h3, h4, ?_⟩)⟩
        rcases List.mem_cons.1 h5 with h5 | h5
        · cases h5; exact absurd h2.symm e
        · exact h5
    · intro x y hx hy t h1 h2
      by_cases e : t = a.tgt
      · subst e
        rw [tgtOnly x hx h1, tgtOnly y hy h2]
      · exact h.one x y hx hy t (others x t e h1).2 (others y t e h2).2
    · intro a' old' h1 h2
      by_cases e : a'.tgt = a.tgt
      · obtain ⟨rfl, _⟩ := uniq a' old' h1 h2 e
        exact .inl c1
      · have hne : P.at a' ≠ P.at a := by
          intro e'
          have := units_inj hA h1 ha (hd a' a h1 ha e')
          cases this; exact e rfl
        rcases h.has a' old' h1 h2 with h3 | ⟨h3, h4⟩
        · rcases c3 _ hne with e' | ⟨_, e'⟩
          · exact .inl (by rw [e']; exact h3)
          · exact absurd (refersTo_inj h3 e') e
        · rcases List.mem_cons.1 h3 with h3 | h3
          · cases h3; exact absurd rfl e
          · exact .inr ⟨h3, h4⟩
    · intro b hb'
      by_cases e : P.at b = P.at a
      · rw [e]; exact .inr ⟨_, c1⟩
      · rcases c3 _ e with e' | ⟨e', _⟩
        · rw [e']; exact h.left b hb'
        · exact .inl e'

theorem Plan.mid_all (P : Plan) {B A : List Un} (hB : (B.map Un.id).Nodup) (hA : (A.map Un.id).Nodup)
    (hD : P.Dirs A) (hd : P.Distinct A) (raw : Cell → Bool) (R : List Op) : ∀ (w : World), P.InMid B A R w →
    (∀ o ∈ R, ∃ a old, .b a ∈ A ∧ .b (a.at old) ∈ B ∧ o = .rerun a old) → P.InMid B A [] (execs raw R w) := by
  induction R with
  | nil => intro w h _; exact h
  | cons o R ih =>
    intro w h ho
    obtain ⟨a, old, ha, hb, rfl⟩ := ho o List.mem_cons_self
    exact ih _ (P.mid_step hB hA hD hd raw ha hb h) (fun x hx => ho x (List.mem_cons_of_mem _ hx))

/-! ### The user effects: first runs -/

/-- During the user effects; `R`: the operations that are left. -/
structure Plan.InLater (P : Plan) (B A : List Un) (R : List Op) (w : World) : Prop where
  fr : P.Fr w
  src : ∀ x, P.Rg x → ∀ t, refersTo (w.cur x) t = true → ∃ a, .b a ∈ A ∧ a.tgt = t ∧ P.at a = x
  has : ∀ a, .b a ∈ A → refersTo (w.cur (P.at a)) a.tgt = true ∨ .init a ∈ R
  left : ∀ b, .b b ∈ B → w.cur (P.at b) = .null ∨ ∃ t, refersTo (w.cur (P.at b)) t = true

theorem Plan.later_step (P : Plan) {B A : List Un} (hA : (A.map Un.id).Nodup) (hD : P.Dirs A) (hd : P.Distinct A)
    (raw : Cell → Bool) {R : List Op} {o : Op} {w : World} (ho : o.passive ∨ ∃ a, .b a ∈ A ∧ o = .init a)
    (h : P.InLater B A (o :: R) w) : P.InLater B A R (exec raw w o) := by
  rcases ho with ho | ⟨a, ha, rfl⟩
  · obtain ⟨e1, e2⟩ := exec_passive raw w ho
    refine ⟨fun y hy => by rw [e1, e2]; exact h.fr y hy, by rw [e1]; exact h.src, ?_, by rw [e1]; exact h.left⟩
    intro a ha
    rw [e1]
    refine (h.has a ha).imp_right (fun h' => ?_)
    rcases List.mem_cons.1 h' with rfl | h'
    · exact ho.elim
    · exact h'
  · obtain ⟨f, hc⟩ := P.run_eq (hD a ha) raw true none h.fr
    change P.InLater B A R (bindRun raw true a none w)
    rcases hc with ⟨hr, e⟩ | ⟨hr, hc⟩
    · rw [e]
      refine ⟨h.fr, h.src, fun a' ha' => ?_, h.left⟩
      rcases h.has a' ha' with h1 | h1
      · exact .inl h1
      · rcases List.mem_cons.1 h1 with h1 | h1
        · cases h1; exact .inl hr
        · exact .inr h1
    · obtain ⟨c1, _, c3⟩ := hc (by simp)
      generalize bindRun raw true a none w = w' at f c1 c3 ⊢
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x hx t ht
        by_cases e : x = P.at a
        · subst e; exact ⟨a, ha, refersTo_inj c1 ht, rfl⟩
        · rcases c3 x e with e' | ⟨e', _⟩
          · rw [e'] at ht; exact h.src x hx t ht
          · rw [e'] at ht; cases ht
      · intro a' ha'
        by_cases e : P.at a' = P.at a
        · have := units_inj hA ha' ha (hd a' a ha' ha e)
          cases this; exact .inl c1
        · rcases h.has a' ha' with h1 | h1
          · rcases c3 _ e with e' | ⟨_, e'⟩
            · exact .inl (by rw [e']; exact h1)
            · have := units_inj hA ha' ha (by simp only [Un.id, refersTo_inj h1 e'])
              cases this; exact absurd rfl e
          · rcases List.mem_cons.1 h1 with h1 | h1
            · cases h1; exact absurd rfl e
            · exact .inr h1
      · intro b hb
        by_cases e : P.at b = P.at a
        · rw [e]; exact .inr ⟨_, c1⟩
        · rcases c3 _ e with e' | ⟨e', _⟩
          · rw [e']; exact h.left b hb
          · exact .inl e'

theorem Plan.later_all (P : Plan) {B A : List Un} (hA : (A.map Un.id).Nodup) (hD : P.Dirs A) (hd : P.Distinct A)
    (raw : Cell → Bool) (X : List Op) : ∀ (R : List Op) (w : World), P.InLater B A (X ++ R) w →
    (∀ o ∈ X, o.passive ∨ ∃ a, .b a ∈ A ∧ o = .init a) → P.InLater B A R (execs raw X w) := by
  induction X with
  | nil => intro R w h _; exact h
  | cons o X ih =>
    intro R w h ho
    exact ih R _ (P.later_step hA hD hd raw (ho o List.mem_cons_self) h) (fun x hx => ho x (List.mem_cons_of_mem _ hx))

/-! ### The flush -/

theorem execs_append (raw : Cell → Bool) (X Y : List Op) (w : World) : execs raw (X ++ Y) w = execs raw Y (execs raw X w) :=
  List.foldl_append

/-- The state when the user effects of a flush start: only the new BindThis effects do not have their reference yet. -/
theorem Plan.flush_later (P : Plan) {B A : List Un} {now mid later : List Op} {n m : Nat} (hu : Upd B A now mid later n m)
    (hB : Fresh B n) (hDB : P.Dirs B) (hD : P.Dirs A) (hd : P.Distinct A) (raw : Cell → Bool) {w : World} (hr : P.Rest B w) :
    P.InLater B A later (execs raw (now ++ [.shown] ++ mid) w) := by
  have h1 := P.now_all hr hB.1 hDB raw now _ _ (hr.start hDB)
    (fun o ho => (hu.now_ o ho).imp_right (fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩))
  simp only [false_or] at h1
  rw [execs_append, execs_append]
  change P.InLater B A later (execs raw mid (execs raw now w))
  generalize execs raw now w = w1 at h1
  -- a BindThis that stays has no teardown
  have stay : ∀ a old, .b a ∈ A → .b (a.at old) ∈ B → .drop (a.at old) ∉ now := by
    intro a old ha hb hn
    rcases hu.now_ _ hn with h | ⟨x, _, e, h⟩
    · exact h
    · cases e; exact h _ ha rfl
  have kept : ∀ b, .b b ∈ B → .drop b ∉ now → ∃ a, .b a ∈ A ∧ b = a.at b.parts ∧ (a = b ∨ .rerun a b.parts ∈ mid) := by
    intro b hb hn
    rcases hu.keep b hb with h | ⟨ps, h, h'⟩
    · exact absurd h hn
    · refine ⟨b.at ps, h, rfl, h'.imp_left (fun e => by rw [e]; rfl)⟩
  have h2 : P.InMid B A mid w1 := by
    refine ⟨h1.fr, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      have hx' : ∀ b, .b b ∈ B → .drop b ∈ now → P.at b ≠ x := by
        rintro b hb hdb rfl
        rw [(h1.gone b hb hdb).1] at ht; cases ht
      rw [h1.rest x hx'] at ht
      obtain ⟨b, hb, h3, h4⟩ := hr.only x hx t ht
      obtain ⟨a, ha, h5, h6⟩ := kept b hb (fun h => hx' b hb h h4)
      have h7 : a.tgt = t := by rw [← h3, h5]; rfl
      refine ⟨a, ha, h7, ?_⟩
      rcases h6 with rfl | h6
      · exact .inl h4.symm
      · exact .inr ⟨b.parts, h5 ▸ hb, by rw [← h5, h4], h6⟩
    · intro x y hx hy t h3 h4
      have aux : ∀ z, refersTo (w1.cur z) t = true → w1.cur z = w.cur z := by
        intro z hz
        refine h1.rest z ?_
        rintro b hb hdb rfl
        rw [(h1.gone b hb hdb).1] at hz; cases hz
      rw [aux x h3] at h3
      rw [aux y h4] at h4
      obtain ⟨b, hb, e1, e2⟩ := hr.only x hx t h3
      obtain ⟨b', hb', e1', e2'⟩ := hr.only y hy t h4
      have := units_inj hB.1 hb hb' (by simp only [Un.id, e1, e1'])
      cases this
      rw [← e2, ← e2']
    · intro a old ha hb
      have h3 := (h1.here _ hb (stay a old ha hb)).1
      by_cases e : P.at (a.at old) = P.at a
      · exact .inl (by rw [← e]; exact h3)
      · refine .inr ⟨?_, e⟩
        obtain ⟨a', ha', h4, h5⟩ := kept _ hb (stay a old ha hb)
        have := units_inj hu.nod ha' ha (by have := congrArg BI.tgt h4; simp only [BI.at_id] at this; simp only [Un.id, this])
        cases this
        rcases h5 with h5 | h5
        · exact absurd (congrArg P.at h5).symm e
        · exact h5
    · intro b hb
      by_cases h : .drop b ∈ now
      · exact .inl (h1.gone b hb h).1
      · exact .inr ⟨_, (h1.here b hb h).1⟩
  have h3 := P.mid_all hB.1 hu.nod hD hd raw mid w1 h2 (by
    intro o ho
    obtain ⟨x, ps, h4, h5, h6⟩ := hu.mid_ o ho
    exact ⟨x.at ps, x.parts, h5, by simpa using h4, h6⟩)
  refine ⟨h3.fr, ?_, ?_, h3.left⟩
  · intro x hx t ht
    obtain ⟨a, h4, h5, h6⟩ := h3.src x hx t ht
    refine ⟨a, h4, h5, ?_⟩
    rcases h6 with h6 | ⟨_, _, _, h6⟩
    · exact h6.symm
    · cases h6
  · intro a ha
    rcases hu.org _ ha with h | ⟨old, h⟩
    · exact .inr (hu.new a ha h.1)
    · rcases h3.has a old ha h with h | ⟨h, _⟩
      · exact .inl h
      · cases h

/-- A flush: afterwards each BindThis of the new content has its reference at its place, no other place has one, and the
    places that BindThis effects had before hold null unless one has it now. (sec-bindthis, bind.this.element,
    bind.this.each, bind.this.destroy) -/
theorem Plan.flush_rest (P : Plan) {B A : List Un} {now mid later : List Op} {n m : Nat} (hu : Upd B A now mid later n m)
    (hB : Fresh B n) (hDB : P.Dirs B) (hD : P.Dirs A) (hd : P.Distinct A) (raw : Cell → Bool) {w : World} (hr : P.Rest B w) :
    P.Rest A (settle (execs raw (now ++ [.shown] ++ mid ++ later) w)) ∧
    ∀ b, .b b ∈ B → (∀ a, .b a ∈ A → P.at a ≠ P.at b) →
      (settle (execs raw (now ++ [.shown] ++ mid ++ later) w)).cur (P.at b) = .null := by
  have h := P.flush_later hu hB hDB hD hd raw hr
  have h := P.later_all hu.nod hD hd raw later [] _ (by rw [List.append_nil]; exact h) (by
    intro o ho
    rcases hu.later_ o ho with ⟨c, l, rfl, _⟩ | ⟨x, h1, _, h2⟩
    · exact .inl trivial
    · exact .inr ⟨x, h1, h2⟩)
  rw [← execs_append] at h
  refine ⟨⟨fun y hy => ⟨(h.fr y hy).1, (h.fr y hy).1⟩, fun _ _ => rfl, fun b hb => ?_, h.src⟩, fun b hb hn => ?_⟩
  · rcases h.has b hb with h | h
    · exact h
    · cases h
  · rcases h.left b hb with h' | ⟨t, h'⟩
    · exact h'
    · obtain ⟨a, h1, _, h2⟩ := h.src _ (P.rg_at (hDB b hb)) t h'
      exact absurd h2 (hn a h1)

end SvelteRender.Pkg11Bindings08
