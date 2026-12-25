/-
  Annex D.1, package 06-props-04: a fallback that no read needs is not evaluated (props.fallback.lazy), and nothing
  assigns FallbackDerived.

  * `never_needed`: in every history in which the value of the prop is never `undefined`, the function of
    FallbackDerived is never called. The value is kept defined by a condition `I` on the values of the sources that
    exist from the start, which every write of the program respects (`Act.Keeps`); `Via` says that the code of
    the program uses FallbackDerived only through PropValue.
  * `runH_counts`: a derived that no code assigns and that no operation disconnects is never assigned and its signal is
    never aborted (the hypotheses of `fallback_memo`).

  Clause references: sec-propvalue, sec-fallbackvalue, sec-initializeprop, sec-issimplefallback.
-/
import SvelteReactivity.Pkg06Props04Init

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props04

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02

variable {P : Type} [DecidableEq P] {g : Graph P} {u : P} {R : Ref P}

/-! ### Counters that no operation changes -/

/-- No assignment of `d` and no abort of its signal happened between two states. -/
def Cnt (d : Nat) (a b : St P) : Prop := b.asn d = a.asn d ∧ b.cuts d = a.cuts d

theorem Cnt.trans {d : Nat} {a b c : St P} (h1 : Cnt d a b) (h2 : Cnt d b c) : Cnt d a c := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- An operation that does not assign derived `d`. -/
def NoAssignA (d : Nat) : Act P → Prop
  | .assign d' _ => d' ≠ d
  | .update d' _ _ => d' ≠ d
  | _ => True

/-- A program that does not assign derived `d` on any path. -/
def NoAssign (d : Nat) : Code P → Prop
  | .ret _ => True
  | .throw _ => True
  | .act a k => NoAssignA d a ∧ ∀ x, NoAssign d (k x)
  | .var _ k => ∀ i, NoAssign d (k i)

theorem proxify_cnt (d : Nat) (v : JV P) (st : St P) (r : Run P) : Cnt d st (proxify v st r).1 := by
  unfold proxify; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem writeSrc_cnt (N : Ora P) (d : Nat) (m : Mode) (i : Nat) (v : JV P) (st : St P) : Cnt d st (writeSrc N m i v st) := by
  unfold writeSrc; split <;> exact ⟨rfl, rfl⟩

section cnt
variable {m : Mode} {n d : Nat}

theorem readSig_cnt {st : St P} {r : Run P} (hp : Pre g.N m n st r) (t : Bool) (s : Sig) :
    Cnt d st (readSig (upd g) m t s st r).st := by
  unfold Pkg05DerivedEffects02.readSig
  cases s with
  | src i => exact ⟨rfl, rfl⟩
  | der j =>
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    split
    · exact ⟨rfl, rfl⟩
    have hq : Quiet n st { st with rd := fset st.rd j (st.rd j + 1) } :=
      { Quiet.refl n st with rd := fun i => by simp only [fset]; split <;> simp_all }
    have := (upd_ok g j _ (hq.inv hp.inv) (.inl (by simp))).1
    exact ⟨by show (upd g j _).asn d = _; rw [this.asnE], by show (upd g j _).cuts d = _; rw [this.cutsE]⟩

theorem assignD_cnt {st : St P} {r : Run P} (hp : Pre g.N m n st r) (j : Nat) (v : JV P) (hj : j ≠ d) :
    Cnt d st (assignD g.N (upd g) m j v st r).st := by
  unfold assignD
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  have := (upd_ok g j _ (asn_grows g.N st j hp.inv).2 (.inr (by simp))).1
  constructor
  · show (upd g j _).asn d = _; rw [this.asnE]; simp [fset, Ne.symm hj]
  · show (upd g j _).cuts d = _; rw [this.cutsE]

theorem step_cnt {st : St P} {r : Run P} (hp : Pre g.N m n st r) (a : Act P) (ha : NoAssignA d a) :
    Cnt d st (step g.N (upd g) m a st r).st := by
  have h0 : Cnt d st st := ⟨rfl, rfl⟩
  have hw : ∀ i v, Cnt d st (writeSrc g.N m i (proxify v st r).2.1 (proxify v st r).1) := fun i v =>
    (proxify_cnt d v st r).trans (writeSrc_cnt g.N d m i _ _)
  unfold Pkg05DerivedEffects02.step
  cases a with
  | get t s => exact readSig_cnt hp t s
  | prop o key =>
    dsimp only
    split
    · split
      · exact h0
      · split
        · exact readSig_cnt hp true _
        · exact h0
      · exact h0
    · exact h0
    · exact h0
  | setProp o key v =>
    dsimp only
    split
    · split
      · exact h0
      · split
        · exact h0
        · split
          · exact hw _ v
          · exact h0
      · exact h0
    · exact h0
    · exact h0
  | set i v => dsimp only; split <;> first | exact h0 | exact hw i v
  | assign j v => exact assignD_cnt hp j v ha
  | update j pre inc =>
    dsimp only
    have h1 := readSig_ok (fun j _ => upd_ok g j) hp true (.der j)
    have h2 := readSig_cnt (d := d) hp true (.der j)
    generalize Pkg05DerivedEffects02.readSig (upd g) m true (.der j) st r = o at h1 h2
    split
    · exact h2
    · split
      · exact h2
      · exact h2.trans (assignD_cnt (h1.pre hp) j _ ha)
  | obj ps => exact h0
  | state v => exact proxify_cnt d v st r
  | signal => exact h0

theorem newVar_post {st : St P} {r : Run P} (hp : Pre g.N m n st r) (v : JV P) :
    Post g.N m n st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := by
  obtain ⟨q, ha, ho⟩ := newVar_quiet v st r hp.src
  refine Post.quiet hp q ha (fun hd i hi => ?_)
  rcases ho i hi with h | h
  · exact hp.own hd i h
  · exact h

theorem exec_cnt : ∀ (c : Code P) (st : St P) (r : Run P), Pre g.N m n st r → NoAssign d c → Cnt d st (exec g.N (upd g) m c st r).st
  | .ret _, _, _, _, _ => ⟨rfl, rfl⟩
  | .throw _, _, _, _, _ => ⟨rfl, rfl⟩
  | .act a k, _, _, hp, hc =>
    (step_cnt hp a hc.1).trans (exec_cnt (k _) _ _ ((step_ok (fun j _ => upd_ok g j) hp a).pre hp) (hc.2 _))
  | .var v k, st, r, hp, hc =>
    have h : Cnt d st (newVar v st r).1 := proxify_cnt d v st r
    h.trans (exec_cnt (k _) _ _ ((newVar_post hp v).pre hp) (hc _))

end cnt

theorem flush_cnt (d : Nat) (he : ∀ e, NoAssign d (g.eff e)) : ∀ (n : Nat) {w : W P}, WInv g.N w → Cnt d w.st (flush g n w).st := by
  have hvisit : ∀ (e : Nat) {w : W P}, WInv g.N w → Cnt d w.st (visit g w e).st := by
    intro e w hw
    have hq : let q := (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st))
        Inv g.N q.2 ∧ Cnt d w.st q.2 := by
      dsimp only
      split
      · obtain ⟨k, hk⟩ := Pkg05DerivedEffects02.exists_bound (w.edeps e)
        obtain ⟨a, b, _⟩ := checkDeps_ok (N := g.N) (up := upd g) k 0 (w.edeps e) w.st hw.st (Nat.zero_le _)
          (fun dp hd m hm => ⟨hk dp hd m hm, (hw.recs e dp hd).2 m hm, upd_ok g m⟩)
        exact ⟨b, by rw [a.asnE], by rw [a.cutsE]⟩
      · exact ⟨hw.st, rfl, rfl⟩
    unfold Pkg05DerivedEffects02.visit
    generalize (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st)) = q at hq
    dsimp only at hq ⊢
    split
    · exact hq.2.trans (exec_cnt (n := q.2.nsrc) (g.eff e) q.2 {} (Pre.start _ hq.1 (Nat.le_refl _)) (he e))
    · exact hq.2
  have hvisits : ∀ (l : List Nat) {w : W P}, WInv g.N w → Cnt d w.st (l.foldl (visit g) w).st := by
    intro l
    induction l with
    | nil => intro w _; exact ⟨rfl, rfl⟩
    | cons e l ih => intro w hw; exact (hvisit e hw).trans (ih (visit_ok g hw e).1)
  intro n
  induction n with
  | zero => intro w _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro w hw
    have h1 := hvisits (List.range g.nEff) hw
    unfold Pkg05DerivedEffects02.flush Pkg05DerivedEffects02.round
    dsimp only
    split
    · exact h1
    · exact h1.trans (ih (visits_ok g _ hw).1)

/-- The code that InitializeProp runs for the layers: the look-ups of the spread layers for the key. -/
def AllLooks (p : Code P → Prop) (O : PropsObj P) (key : String) : Prop :=
  match O with
  | .layers ls => ∀ look, .spread look ∈ ls → p (look key)
  | .proxy _ => True

/-- An operation of a history that neither assigns `d` nor disconnects it. -/
def HOp.NoAssign (u : P) (d : Nat) : HOp P → Prop
  | .op (.handler c) => Pkg06Props04.NoAssign d c
  | .op (.disconnect d') => d' ≠ d
  | .op _ => True
  | .init R _ => Pkg06Props04.NoAssign d (R.get u) ∧ AllLooks (Pkg06Props04.NoAssign d) R.props R.key

section init
variable {n0 : Nat} {D : Nat → Bool}

/-- A relation or a condition on states that the parts of InitializeProp keep is kept by InitializeProp. `T` is a condition on
  states, kept by the declaration of deriveds, by new error objects, and by the runs of the code that InitializeProp
  runs. -/
theorem init_keeps {m : Mode} {n : Nat} (hn : n0 ≤ n) (T : St P → Prop) (hT : ∀ (d : Nat) (st : St P), T st → T (makeD d st))
    (hE : ∀ (k : String) (st : St P) (r : Run P), T st → T (throwErr k st r).st)
    (hl : ∀ {look : String → Code P} {ls : List (Layer P)}, R.props = .layers ls → .spread look ∈ ls → ∀ (st : St P) (r : Run P), Pre g.N m n st r → T st → T (exec g.N (upd g) m (look R.key) st r).st)
    (hx : ∀ {cell : String → Nat}, R.props = .proxy cell → ∀ (st : St P) (r : Run P), Pre g.N m n st r → T st → T (exec g.N (upd g) m (getC (.src (cell R.key))) st r).st)
    (hG : ∀ (st : St P) (r : Run P), Pre g.N m n st r → T st → T (exec g.N (upd g) m (R.get u) st r).st)
    (hF : ∀ (st : St P) (r : Run P), Pre g.N m n st r → T st → (exec g.N (upd g) m (R.get u) st r).res = .ok .undef →
      T (exec g.N (upd g) m (fallbackRead R) (exec g.N (upd g) m (R.get u) st r).st (exec g.N (upd g) m (R.get u) st r).run).st)
    (written : Bool) {st : St P} {r : Run P} (hp : Pre g.N m n st r) (hs : SV g n0 D st) (h : T st) :
    T (initProp g.N (upd g) m u R written st r).out.st := by
  have h1 := makeD_i (g := g) (n0 := n0) (D := D) R.fd hp
  have hbl : ∀ (ls : List (Layer P)) (st : St P) (r : Run P), (∀ look, .spread look ∈ ls → ∀ (st : St P) (r : Run P), Pre g.N m n st r → T st → T (exec g.N (upd g) m (look R.key) st r).st) →
      Pre g.N m n st r → SV g n0 D st → T st → T (boundL g.N (upd g) m u R.key ls st r).2.1 := by
    intro ls
    induction ls with
    | nil => intro st r _ _ _ h; exact h
    | cons l ls ih =>
      intro st r hl hp hs h
      cases l with
      | static ds =>
        unfold boundL; split
        · exact h
        · exact h
        · exact ih st r (fun look hm => hl look (List.mem_cons_of_mem _ hm)) hp hs h
      | spread look =>
        unfold boundL
        have h2 := hl look (List.mem_cons_self ..) st r hp h
        have h3 := exec_i hn hp hs (look R.key)
        dsimp only
        split
        · exact h2
        · split
          · exact ih _ _ (fun look hm => hl look (List.mem_cons_of_mem _ hm)) h3.pre (h3.step.2 hs) h2
          · exact h2
  have h2 : InitOK g n0 D m n st r (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.1 (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.2 ∧
      T (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.1 := by
    unfold boundOf; split
    · refine ⟨h1.trans (isBound_i hn u R.props R.key h1.pre (h1.step.2 hs)), ?_⟩
      cases ho : R.props with
      | layers ls => exact hbl _ _ _ (fun look hm => hl ho (List.mem_reverse.mp hm)) h1.pre (h1.step.2 hs) (hT _ _ h)
      | proxy cell => exact hx ho _ _ h1.pre (hT _ _ h)
    · exact ⟨h1, hT _ _ h⟩
  have hL : ∀ b (st : St P), T st → T (makeLocal R b st) := fun b st h => by
    unfold makeLocal; split
    · split
      · exact hT _ _ h
      · exact h
    · exact h
  unfold initProp
  dsimp only
  split
  · exact h2.2
  · unfold initRest
    dsimp only
    have h3 := hG _ _ h2.1.pre h2.2
    split
    · exact h3
    · rename_i v hv
      split
      · rename_i hc
        have h4 := hF _ _ h2.1.pre h2.2 (by rw [hv, hc.1])
        split
        · exact h4
        · split
          · exact hE _ _ _ h4
          · exact hL _ _ h4
      · exact hL _ _ h3

/-- **Nothing assigns a derived that no code assigns** (sec-assignderived), and its signal is aborted by disconnections only. -/
theorem runH_counts (u : P) (d : Nat) (he : ∀ e, NoAssign d (g.eff e)) : ∀ (hs : List (HOp P)) {w : W P}, HInv g n0 D w →
    (∀ h ∈ hs, h.NoAssign u d) → Cnt d w.st (runH g u w hs).st
  | [], _, _, _ => ⟨rfl, rfl⟩
  | o :: hs, w, h, ho => by
    have h1 := ho o (List.mem_cons_self ..)
    refine Cnt.trans ?_ (runH_counts u d he hs (hop_v h u o).1 (fun o' h' => ho o' (List.mem_cons_of_mem _ h')))
    have hp := Pre.start (N := g.N) .none h.inv.st (Nat.le_refl _)
    cases o with
    | op o =>
      cases o with
      | declare k => exact ⟨rfl, rfl⟩
      | handler c => exact exec_cnt c w.st {} hp h1
      | flush n => exact flush_cnt d he n h.inv
      | disconnect k =>
        have h1 : k ≠ d := h1
        show Cnt d w.st (disconnect k w.st)
        unfold Pkg05DerivedEffects02.disconnect; split
        · exact ⟨rfl, by simp [fset, Ne.symm h1]⟩
        · exact ⟨rfl, rfl⟩
    | init R written =>
      have hp := Pre.start (N := g.N) .effect h.inv.st (Nat.le_refl _)
      refine init_keeps (T := fun s => Cnt d w.st s) h.sv.n (fun _ _ h => h) (fun _ _ _ h => h)
        (fun ho' hm st r hp' ht => ht.trans (exec_cnt _ st r hp' ?_)) (fun _ st r hp' ht => ht.trans (exec_cnt _ st r hp' ⟨trivial, fun x => by cases x <;> trivial⟩))
        (fun st r hp' ht => ht.trans (exec_cnt _ st r hp' h1.1))
        (fun st r hp' ht _ => (ht.trans (exec_cnt _ st r hp' h1.1)).trans (exec_cnt _ _ _ ((exec_ok (fun j _ => upd_ok g j) _ st r hp').pre hp') ⟨trivial, fun x => by cases x <;> trivial⟩))
        written hp h.sv ⟨rfl, rfl⟩
      have h2 := h1.2
      unfold AllLooks at h2; rw [ho'] at h2
      exact h2 _ hm

end init

/-- A derived that is not assigned holds no assigned value. -/
theorem asg_of_asn {a b : St P} (hg : Grows a b) {d : Nat} (h : b.asn d = a.asn d) (ha : a.d.asg d = false) : b.d.asg d = false := by
  rcases hg.der d with h1 | h1
  · rw [(h1.val (h1.ver h)).2]; exact ha
  · exact h1.asg h

/-! ### A fallback that is never needed -/

section never
variable {n0 : Nat} {D : Nat → Bool} {I : (Nat → JV P) → Prop}

/-- The values of the sources that exist from the start. -/
def cut (n0 : Nat) (σ : Nat → JV P) : Nat → JV P := fun i => if i < n0 then σ i else .undef

/-- An operation that keeps the condition `I` on the values of the start sources: a value that it assigns to one of them, or a
  new state proxy for it, keeps `I`. -/
def Keeps (n0 : Nat) (I : (Nat → JV P) → Prop) : Act P → Prop
  | .set i v => i < n0 → ∀ σ v', (v' = v ∨ ∃ a b, v = .obj a ∧ v' = .obj b) → I σ → I (fset σ i v')
  | _ => True

/-- A program that does not use derived `d` and keeps `I`. -/
def Plain (n0 : Nat) (I : (Nat → JV P) → Prop) (d : Nat) : Code P → Prop
  | .ret _ => True
  | .throw _ => True
  | .act a k => (a.Avoids d ∧ Keeps n0 I a) ∧ ∀ x, Plain n0 I d (k x)
  | .var _ k => ∀ i, Plain n0 I d (k i)

/-- A program that uses FallbackDerived of `R` only through PropValue, by reading the prop, and keeps `I`. -/
inductive Via (n0 : Nat) (I : (Nat → JV P) → Prop) (u : P) (R : Ref P) : Code P → Prop
  | ret (v : JV P) : Via n0 I u R (.ret v)
  | throw (x : JV P) : Via n0 I u R (.throw x)
  | act (a : Act P) (k : Cmp P → Code P) : a.Avoids R.fd → Keeps n0 I a → (∀ x, Via n0 I u R (k x)) → Via n0 I u R (.act a k)
  | var (v : JV P) (k : Nat → Code P) : (∀ i, Via n0 I u R (k i)) → Via n0 I u R (.var v k)
  | prop (k : JV P → Code P) : (∀ v, Via n0 I u R (k v)) → Via n0 I u R ((R.value u).andThen k)

theorem andThen_ret : ∀ c : Code P, c.andThen .ret = c
  | .ret _ => rfl
  | .throw _ => rfl
  | .act a k => by simp only [Code.andThen]; congr; funext x; exact andThen_ret (k x)
  | .var v k => by simp only [Code.andThen]; congr; funext x; exact andThen_ret (k x)

/-- The function of [[Local]] is PropValue. -/
theorem Via.value : Via n0 I u R (R.value u) := by
  have h := Via.prop (n0 := n0) (I := I) (u := u) (R := R) .ret (fun v => .ret v)
  rwa [andThen_ret] at h

theorem Plain.via : ∀ {c : Code P}, Plain n0 I R.fd c → Via n0 I u R c
  | .ret _, _ => .ret _
  | .throw _, _ => .throw _
  | .act a k, h => .act a k h.1.1 h.1.2 (fun x => Plain.via (h.2 x))
  | .var v k, h => .var v k (fun i => Plain.via (h i))

/-- The state while the fallback is not needed: nothing read or assigned derived `d`, the start sources satisfy `I`, and the
  sources of the state proxies are not start sources. -/
structure Unused (n0 : Nat) (I : (Nat → JV P) → Prop) (d : Nat) (st : St P) : Prop where
  unread : Unread d st
  vals : I (cut n0 st.d.sval)
  prox : ∀ (a ver : Nat) (keys : List String), st.heap[a]? = some (.proxy ver keys) → n0 ≤ ver

theorem Unused.of {d : Nat} {a b : St P} (h : Unused n0 I d a) (h1 : b.rd d = a.rd d) (h2 : b.asn d = a.asn d)
    (h3 : cut n0 b.d.sval = cut n0 a.d.sval) (h4 : b.heap = a.heap) : Unused n0 I d b :=
  ⟨⟨h1.trans h.unread.1, h2.trans h.unread.2⟩, h3 ▸ h.vals, by rw [h4]; exact h.prox⟩

theorem heap_append {P : Type} {n0 : Nat} {h : List (Obj P)} (hx : ∀ (a ver : Nat) (keys : List String), h[a]? = some (.proxy ver keys) → n0 ≤ ver) (x : Obj P)
    (hn : ∀ ver keys, x = .proxy ver keys → n0 ≤ ver) : ∀ (a ver : Nat) (keys : List String), (h ++ [x])[a]? = some (.proxy ver keys) → n0 ≤ ver := by
  intro a ver keys ha
  by_cases hl : a < h.length
  · rw [List.getElem?_append_left hl] at ha; exact hx a ver keys ha
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hl)] at ha
    exact hn ver keys (List.mem_singleton.mp (List.mem_of_getElem? ha)).symm

theorem Unused.throwErr {d : Nat} {st : St P} (h : Unused n0 I d st) (k : String) (r : Run P) : Unused n0 I d (throwErr k st r).st :=
  ⟨h.unread, h.vals, heap_append h.prox _ (fun _ _ e => by cases e)⟩

theorem Unused.proxify {d : Nat} {st : St P} (h : Unused n0 I d st) (hn : n0 ≤ st.nsrc) (v : JV P) (r : Run P) :
    Unused n0 I d (proxify v st r).1 := by
  unfold Pkg05DerivedEffects02.proxify
  split
  · split
    · refine ⟨h.unread, ?_, heap_append h.prox _ (fun _ _ e => by cases e; exact hn)⟩
      have : cut n0 (allocVals st.d.sval st.nsrc (.undef :: (List.map (·.2) ‹List (String × JV P)›))) = cut n0 st.d.sval := by
        funext i; simp only [cut]; split
        · have : ¬ st.nsrc ≤ i := by omega
          simp [allocVals, this]
        · rfl
      show I (cut n0 (allocVals _ _ _)); rw [this]; exact h.vals
    · exact h
  · exact h

theorem cut_fset (n0 i : Nat) (σ : Nat → JV P) (v : JV P) : cut n0 (fset σ i v) = if i < n0 then fset (cut n0 σ) i v else cut n0 σ := by
  funext j
  by_cases h : i < n0
  · simp only [h, ite_true, cut, fset]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  · simp only [h, ite_false, cut, fset]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]

theorem Unused.writeSrc {d : Nat} {st : St P} (h : Unused n0 I d st) (N : Ora P) (m : Mode) (i : Nat) (v : JV P)
    (hk : i < n0 → I (fset (cut n0 st.d.sval) i v)) : Unused n0 I d (writeSrc N m i v st) := by
  have h1 : I (cut n0 (fset st.d.sval i v)) := by
    rw [cut_fset]; split
    · exact hk ‹_›
    · exact h.vals
  unfold Pkg05DerivedEffects02.writeSrc
  split
  · exact ⟨h.unread, h1, h.prox⟩
  · refine ⟨h.unread, ?_, h.prox⟩
    dsimp only
    rcases XM.setS_cases (store N) i v st.d with h' | ⟨_, h'⟩ <;> rw [h']
    · exact h.vals
    · exact h1

/-- UpdateDerived of `j`, which was read or assigned, does not use the fallback. -/
def UOK (N : Ora P) (n0 : Nat) (I : (Nat → JV P) → Prop) (d : Nat) (up : Nat → St P → St P) (j : Nat) : Prop :=
  ∀ st, Inv N st → n0 ≤ st.nsrc → (0 < st.rd j ∨ 0 < st.asn j) → Unused n0 I d st → Unused n0 I d (up j st)

variable {up : Nat → St P → St P} {m : Mode} {n : Nat} {N : Ora P} {d : Nat}

theorem readSig_un (hn : n0 ≤ n) (hun : ∀ j, m.below j = true → UOK N n0 I d up j) {st : St P} {r : Run P} (hp : Pre N m n st r)
    (t : Bool) (s : Sig) (hs : s ≠ .der d) (hu : Unused n0 I d st) : Unused n0 I d (readSig up m t s st r).st := by
  unfold Pkg05DerivedEffects02.readSig
  cases s with
  | src i => exact hu
  | der j =>
    have hj : d ≠ j := fun h => hs (by rw [h])
    dsimp only
    split
    · exact hu.throwErr _ r
    split
    · exact hu.throwErr _ r
    rename_i hb
    have hq : Quiet n st { st with rd := fset st.rd j (st.rd j + 1) } :=
      { Quiet.refl n st with rd := fun i => by simp only [fset]; split <;> simp_all }
    exact hun j (by simpa using hb) _ (hq.inv hp.inv) (Nat.le_trans hn hp.src) (.inl (by simp)) (hu.of (by simp [fset, hj]) rfl rfl rfl)

theorem assignD_un (hn : n0 ≤ n) (hun : ∀ j, m.below j = true → UOK N n0 I d up j) {st : St P} {r : Run P} (hp : Pre N m n st r)
    (j : Nat) (v : JV P) (hj : j ≠ d) (hu : Unused n0 I d st) : Unused n0 I d (assignD N up m j v st r).st := by
  unfold assignD
  split
  · exact hu.throwErr _ r
  rename_i hm
  split
  · exact hu.throwErr _ r
  have hb : m.below j = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  have h1 := hun j hb _ (asn_grows N st j hp.inv).2 (Nat.le_trans hn hp.src) (.inr (by simp)) (hu.of rfl (by simp [fset, Ne.symm hj]) rfl rfl)
  refine h1.of rfl rfl ?_ rfl
  dsimp only
  rcases assignStep_cases N (up j { st with asn := fset st.asn j (st.asn j + 1) }).d j v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl

theorem step_un (hn : n0 ≤ n) (hup : ∀ j, m.below j = true → UpOK N up j) (hun : ∀ j, m.below j = true → UOK N n0 I d up j)
    {st : St P} {r : Run P} (hp : Pre N m n st r) (a : Act P) (ha : a.Avoids d) (hk : Keeps n0 I a) (hu : Unused n0 I d st) :
    Unused n0 I d (step N up m a st r).st := by
  have hns : n0 ≤ st.nsrc := Nat.le_trans hn hp.src
  have hsv : ∀ v, cut n0 (proxify v st r).1.d.sval = cut n0 st.d.sval := fun v => by
    funext i; simp only [cut]; split
    · exact (proxify_quiet v st r hp.src).1.sval i (by omega)
    · rfl
  have hw : ∀ i v, (i < n0 → ∀ σ v', (v' = v ∨ ∃ a b, v = .obj a ∧ v' = .obj b) → I σ → I (fset σ i v')) →
      Unused n0 I d (writeSrc N m i (proxify v st r).2.1 (proxify v st r).1) := by
    intro i v h
    refine (hu.proxify hns v r).writeSrc N m i _ (fun hi => h hi _ _ ?_ (by rw [hsv]; exact hu.vals))
    unfold Pkg05DerivedEffects02.proxify; split
    · split
      · exact .inr ⟨_, _, rfl, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  unfold Pkg05DerivedEffects02.step
  cases a with
  | get t s => exact readSig_un hn hun hp t s ha hu
  | prop o key =>
    dsimp only
    split
    · split
      · exact hu
      · split
        · exact readSig_un hn hun hp true _ (by simp) hu
        · exact hu
      · exact hu
    · exact hu.throwErr _ r
    · exact hu
  | setProp o key v =>
    dsimp only
    split
    · split
      · rename_i b _ ps h
        refine ⟨hu.unread, hu.vals, fun a ver keys ha => ?_⟩
        by_cases hab : b = a
        · subst hab
          have := (List.getElem?_eq_some_iff.mp h).1
          simp [List.getElem?_set, this] at ha
        · exact hu.prox a ver keys (by rwa [List.getElem?_set_ne hab] at ha)
      · rename_i b _ ver keys h
        split
        · exact hu.throwErr _ r
        · split
          · rename_i i hi
            refine hw i v (fun hlt => ?_)
            have := hu.prox _ _ _ h
            have := propSrc_gt hi; omega
          · exact hu
      · exact hu
    · exact hu.throwErr _ r
    · exact hu
  | set i v =>
    dsimp only
    split
    · exact hu.throwErr _ r
    · exact hw i v hk
  | assign j v => exact assignD_un hn hun hp j v ha hu
  | update j pre inc =>
    dsimp only
    have h1 := readSig_ok hup hp true (.der j)
    have h2 := readSig_un hn hun hp true (.der j) (fun h => ha (Sig.der.inj h)) hu
    generalize Pkg05DerivedEffects02.readSig up m true (.der j) st r = o at h1 h2
    split
    · exact h2
    · split
      · exact h2.throwErr _ _
      · exact assignD_un hn hun (h1.pre hp) j _ ha h2
  | obj ps => exact ⟨hu.unread, hu.vals, heap_append hu.prox _ (fun _ _ e => by cases e)⟩
  | state v => exact hu.proxify hns v r
  | signal => exact hu

theorem newVar_un (hn : n0 ≤ n) {st : St P} {r : Run P} (hp : Pre N m n st r) (v : JV P) (hu : Unused n0 I d st) :
    Unused n0 I d (newVar v st r).1 := by
  have hns : n0 ≤ st.nsrc := Nat.le_trans hn hp.src
  refine (hu.proxify hns v r).of rfl rfl ?_ rfl
  show cut n0 (fset _ _ _) = _
  rw [cut_fset]
  have := (proxify_quiet v st r hp.src).1.nsrc
  simp; omega

/-- A program that does not use the fallback keeps it unused. -/
theorem exec_plain (hn : n0 ≤ n) (hup : ∀ j, m.below j = true → UpOK N up j) (hun : ∀ j, m.below j = true → UOK N n0 I d up j) :
    ∀ (c : Code P) (st : St P) (r : Run P), Pre N m n st r → Plain n0 I d c → Unused n0 I d st → Unused n0 I d (exec N up m c st r).st
  | .ret _, _, _, _, _, hu => hu
  | .throw _, _, _, _, _, hu => hu
  | .act a k, st, r, hp, hc, hu =>
    exec_plain hn hup hun (k _) _ _ ((step_ok hup hp a).pre hp) (hc.2 _) (step_un hn hup hun hp a hc.1.1 hc.1.2 hu)
  | .var v k, st, r, hp, hc, hu => by
    obtain ⟨q, ha, ho⟩ := newVar_quiet v st r hp.src
    have h1 : Post N m n st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := by
      refine Post.quiet hp q ha (fun hd i hi => ?_)
      rcases ho i hi with h | h
      · exact hp.own hd i h
      · exact h
    exact exec_plain hn hup hun (k _) _ _ (h1.pre hp) (hc _) (newVar_un hn hp v hu)

/-- While `I` holds, the value of the props object for the prop is not `undefined`, for any reader. -/
def Defined (N : Ora P) (n0 : Nat) (I : (Nat → JV P) → Prop) (u : P) (R : Ref P) : Prop :=
  ∀ (st : St P), I (cut n0 st.d.sval) → ∀ (up : Nat → St P → St P) (m : Mode) (r : Run P), (exec N up m (R.get u) st r).res ≠ .ok .undef

/-- A program that uses the fallback only through PropValue keeps it unused while the value is defined. -/
theorem exec_un (hn : n0 ≤ n) (hup : ∀ j, m.below j = true → UpOK N up j) (hun : ∀ j, m.below j = true → UOK N n0 I R.fd up j)
    (hG : Plain n0 I R.fd (R.get u)) (hdef : Defined N n0 I u R) {c : Code P} (hc : Via n0 I u R c) :
    ∀ (st : St P) (r : Run P), Pre N m n st r → Unused n0 I R.fd st → Unused n0 I R.fd (exec N up m c st r).st := by
  induction hc with
  | ret v => intro _ _ _ hu; exact hu
  | throw v => intro _ _ _ hu; exact hu
  | act a k h1 h2 _ ih => intro st r hp hu; exact ih _ _ _ ((step_ok hup hp a).pre hp) (step_un hn hup hun hp a h1 h2 hu)
  | var v k _ ih =>
    intro st r hp hu
    obtain ⟨q, ha, ho⟩ := newVar_quiet v st r hp.src
    have h1 : Post N m n st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := by
      refine Post.quiet hp q ha (fun hd i hi => ?_)
      rcases ho i hi with h | h
      · exact hp.own hd i h
      · exact h
    exact ih _ _ _ (h1.pre hp) (newVar_un hn hp v hu)
  | prop k _ ih =>
    intro st r hp hu
    have h1 := exec_plain hn hup hun (R.get u) st r hp hG hu
    have h2 := (exec_ok hup (R.get u) st r hp).pre hp
    have h3 := hdef st hu.vals up m r
    have h4 : exec N up m (R.value u) st r = exec N up m (R.get u) st r := by
      cases hv : (exec N up m (R.get u) st r).res with
      | error x => unfold Ref.value; rw [exec_andThen, hv]
      | ok v => exact value_defined N up m st r v hv (fun h => h3 (by rw [hv, h]))
    rw [exec_andThen, h4]
    split
    · exact ih _ _ _ h2 h1
    · exact h1

/-- The initializer of a derived other than FallbackDerived. -/
def DeclVia (n0 : Nat) (I : (Nat → JV P) → Prop) (u : P) (R : Ref P) : Decl P → Prop
  | .expr c => Via n0 I u R c
  | .byFn c => Via n0 I u R c
  | .byVal _ => True

theorem checkDeps_un : ∀ (l : List (Dep (Cmp P))) (st : St P), Inv N st → n0 ≤ st.nsrc →
    (∀ e ∈ l, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK N up m ∧ UOK N n0 I d up m) → Unused n0 I d st →
    Unused n0 I d (checkDeps up l st).2
  | [], _, _, _, _, hu => hu
  | e :: rest, st, hi, hns, hl, hu => by
    have h1 : Grows st (bring up e.sig st) ∧ Inv N (bring up e.sig st) ∧ Unused n0 I d (bring up e.sig st) := by
      cases hs : e.sig with
      | src i => exact ⟨Grows.refl st, hi, hu⟩
      | der j =>
        obtain ⟨hr, h1, h2⟩ := hl e (List.mem_cons_self ..) j hs
        exact ⟨(h1 st hi (.inl hr)).1.toGrows, (h1 st hi (.inl hr)).2.1, h2 st hi hns (.inl hr) hu⟩
    unfold Pkg05DerivedEffects02.checkDeps
    generalize bring up e.sig st = st1 at h1
    obtain ⟨a, b, c⟩ := h1
    dsimp only
    split
    · exact checkDeps_un rest st1 b (Nat.le_trans hns a.nsrc) (fun e' he' m hm => by
        obtain ⟨x, y⟩ := hl e' (List.mem_cons_of_mem _ he') m hm
        exact ⟨Nat.lt_of_lt_of_le x (a.rd m), y⟩) c
    · exact c

theorem upd_un (hg : ∀ j, j ≠ R.fd → DeclVia n0 I u R (g.decl j)) (hG : Plain n0 I R.fd (R.get u)) (hdef : Defined g.N n0 I u R)
    (k : Nat) : UOK g.N n0 I R.fd (upd g) k := by
  intro st hi hns hr hu
  have hkd : k ≠ R.fd := by
    intro h; subst h
    rcases hr with h | h
    · have := hu.unread.1; omega
    · have := hu.unread.2; omega
  rw [upd_eq]
  have hup : ∀ j, j < k → UpOK g.N (upBelow g k) j := fun j hj => upBelow_ok g hj
  have hun : ∀ j, j < k → UOK g.N n0 I R.fd (upBelow g k) j := by
    intro j hj st' hi' hns' hr' hu'
    simp only [upBelow, hj, ite_true]; exact upd_un hg hG hdef j st' hi' hns' hr' hu'
  have hdep : ∀ e ∈ st.d.deps k, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK g.N (upBelow g k) m ∧ UOK g.N n0 I R.fd (upBelow g k) m :=
    fun e he m hm => ⟨hi.seen k e he m hm, hup m (hi.below k e he m hm), hun m (hi.below k e he m hm)⟩
  show Unused n0 I R.fd (updStep g (upBelow g k) k st)
  have hq : let q := (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st)
      Grows st q.2 ∧ Inv g.N q.2 ∧ Unused n0 I R.fd q.2 := by
    dsimp only
    split
    · exact ⟨Grows.refl _, hi, hu⟩
    · have h1 := (checkDeps_ok (N := g.N) k st.nsrc (st.d.deps k) st hi (Nat.le_refl _)
        (fun e he m hm => ⟨hi.below k e he m hm, (hdep e he m hm).1, (hdep e he m hm).2.1⟩))
      exact ⟨h1.1.toGrows, h1.2.1, checkDeps_un _ _ hi hns hdep hu⟩
  unfold updStep
  generalize (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st) = q at hq
  obtain ⟨h0, h1, h2⟩ := hq
  dsimp only
  split
  · have hcall : Unused n0 I R.fd (call g.N (upBelow g k) k (g.decl k) q.2).st := by
      have hc := hg k hkd
      have hx : ∀ c : Code P, Via n0 I u R c → Unused n0 I R.fd (exec g.N (upBelow g k) (.derived k) c q.2 {}).st := fun c hc =>
        exec_un (n := q.2.nsrc) (Nat.le_trans hns h0.nsrc) (fun j h => hup j (below_lt h)) (fun j h => hun j (below_lt h)) hG hdef hc q.2 {}
          (Pre.start _ h1 (Nat.le_refl _)) h2
      unfold Pkg05DerivedEffects02.call
      cases h : g.decl k with
      | expr c => exact hx c (by rw [h] at hc; exact hc)
      | byFn c => exact hx c (by rw [h] at hc; exact hc)
      | byVal v => exact h2.throwErr _ _
    refine hcall.of rfl rfl ?_ rfl
    unfold Pkg05DerivedEffects02.commit; dsimp only; split <;> rfl
  · exact h2
termination_by k

/-- An operation of a history that uses the fallback of `R` only by reading the prop or by its initialization, and keeps `I`. -/
def HOp.Via (n0 : Nat) (I : (Nat → JV P) → Prop) (u : P) (R : Ref P) : HOp P → Prop
  | .op (.handler c) => Pkg06Props04.Via n0 I u R c
  | .op _ => True
  | .init R' _ => AllLooks (Plain n0 I R.fd) R'.props R'.key ∧ Pkg06Props04.Via n0 I u R (R'.get u) ∧ (R' = R ∨ R'.fd ≠ R.fd)

theorem hop_un (hg : ∀ j, j ≠ R.fd → DeclVia n0 I u R (g.decl j)) (he : ∀ e, Via n0 I u R (g.eff e)) (hG : Plain n0 I R.fd (R.get u))
    (hdef : Defined g.N n0 I u R) {w : W P} (h : HInv g n0 D w) (o : HOp P) (ho : o.Via n0 I u R) (hu : Unused n0 I R.fd w.st) :
    Unused n0 I R.fd (o.run g u w).st := by
  have hup : ∀ (m : Mode) j, m.below j = true → UpOK g.N (upd g) j := fun _ j _ => upd_ok g j
  have hun : ∀ (m : Mode) j, m.below j = true → UOK g.N n0 I R.fd (upd g) j := fun _ j _ => upd_un hg hG hdef j
  have hvisit : ∀ (e : Nat) {w : W P}, HInv g n0 D w → Unused n0 I R.fd w.st → Unused n0 I R.fd (visit g w e).st := by
    intro e w h hu
    have hq : let q := (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st))
        Grows w.st q.2 ∧ Inv g.N q.2 ∧ Unused n0 I R.fd q.2 := by
      dsimp only
      split
      · obtain ⟨a, b, _⟩ := checkAll_ok g w.st h.inv.st (w.edeps e) (h.inv.recs e)
        exact ⟨a, b, checkDeps_un _ _ h.inv.st h.sv.n (fun dp hd m hm => ⟨(h.inv.recs e dp hd).2 m hm, upd_ok g m, upd_un hg hG hdef m⟩) hu⟩
      · exact ⟨Grows.refl _, h.inv.st, hu⟩
    unfold Pkg05DerivedEffects02.visit
    generalize (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st)) = q at hq
    dsimp only at hq ⊢
    split
    · exact exec_un (n := q.2.nsrc) (Nat.le_trans h.sv.n hq.1.nsrc) (hup .effect) (hun .effect) hG hdef (he e) q.2 {} (Pre.start _ hq.2.1 (Nat.le_refl _)) hq.2.2
    · exact hq.2.2
  have hvisits : ∀ (l : List Nat) {w : W P}, HInv g n0 D w → Unused n0 I R.fd w.st → Unused n0 I R.fd (l.foldl (visit g) w).st := by
    intro l
    induction l with
    | nil => intro w _ hu; exact hu
    | cons e l ih => intro w h hu; exact ih (visit_v h e) (hvisit e h hu)
  have hflush : ∀ (n : Nat) {w : W P}, HInv g n0 D w → Unused n0 I R.fd w.st → Unused n0 I R.fd (flush g n w).st := by
    intro n
    induction n with
    | zero => intro w _ hu; exact hu
    | succ n ih =>
      intro w h hu
      have h1 := hvisits (List.range g.nEff) h hu
      unfold Pkg05DerivedEffects02.flush Pkg05DerivedEffects02.round
      dsimp only
      split
      · exact h1
      · exact ih (visits_v _ h) h1
  cases o with
  | op o =>
    cases o with
    | declare k => exact hu.of rfl rfl rfl rfl
    | handler c => exact exec_un (n := w.st.nsrc) h.sv.n (hup .none) (hun .none) hG hdef ho w.st {} (Pre.start _ h.inv.st (Nat.le_refl _)) hu
    | flush n => exact hflush n h hu
    | disconnect k =>
      show Unused n0 I R.fd (disconnect k w.st)
      unfold Pkg05DerivedEffects02.disconnect; split
      · exact hu.of rfl rfl rfl rfl
      · exact hu
  | init R' written =>
    obtain ⟨h1, h2, h3⟩ := ho
    refine init_keeps (T := fun s => Unused n0 I R.fd s) h.sv.n (fun _ _ h => h.of rfl rfl rfl rfl) (fun k _ r h => h.throwErr k r)
      (fun ho' hm st r hp hu => exec_plain h.sv.n (hup .effect) (hun .effect) _ st r hp ?_ hu)
      (fun _ st r hp hu => by rw [exec_getC]; exact readSig_un h.sv.n (hun .effect) hp true _ (by simp) hu)
      (fun st r hp hu => exec_un h.sv.n (hup .effect) (hun .effect) hG hdef h2 st r hp hu)
      (fun st r hp hu hv => ?_) written (Pre.start (N := g.N) .effect h.inv.st (Nat.le_refl _)) h.sv hu
    · unfold AllLooks at h1; rw [ho'] at h1; exact h1 _ hm
    · rcases h3 with h3 | h3
      · subst h3; exact absurd hv (hdef st hu.vals (upd g) .effect r)
      · have h4 := exec_un h.sv.n (hup .effect) (hun .effect) hG hdef h2 st r hp hu
        unfold fallbackRead; rw [exec_getC]
        exact readSig_un h.sv.n (hun .effect) ((exec_ok (hup .effect) _ st r hp).pre hp) true _ (fun h => h3 (Sig.der.inj h)) h4

/-- **A fallback that is never needed is never evaluated** (props.fallback.lazy). In every history of a program (the initialization
  of the props, event handlers of the parent and the child, flushes that run any effects) in which
  * `I` holds for the values of the state at the start, and every assignment to that state keeps it;
  * while `I` holds, the value of the prop in the props object is not `undefined`;
  * the other code uses the fallback only by reading the prop (it has no name for it),
  the function of FallbackDerived is never called: not by InitializeProp, and not by any read. It holds for every fallback
  expression, simple or not. -/
theorem never_needed (vals : List (JV P)) (D : Nat → Bool) (hg : ∀ j, j ≠ R.fd → DeclVia vals.length I u R (g.decl j))
    (he : ∀ e, Via vals.length I u R (g.eff e)) (hG : Plain vals.length I R.fd (R.get u)) (hdef : Defined g.N vals.length I u R)
    (hI : I (cut vals.length (fun i => vals.getD i .undef))) (hs : List (HOp P)) (ho : ∀ o ∈ hs, o.Via vals.length I u R) :
    (runH g u (start vals D) hs).st.d.runs R.fd = 0 := by
  have key : ∀ (hs : List (HOp P)) {w : W P}, HInv g vals.length D w → Unused vals.length I R.fd w.st → (∀ o ∈ hs, o.Via vals.length I u R) →
      HInv g vals.length D (runH g u w hs) ∧ Unused vals.length I R.fd (runH g u w hs).st := by
    intro hs
    induction hs with
    | nil => intro w h hu _; exact ⟨h, hu⟩
    | cons o hs ih =>
      intro w h hu ho
      exact ih (hop_v h u o).1 (hop_un hg he hG hdef h o (ho o (List.mem_cons_self ..)) hu) (fun o' h' => ho o' (List.mem_cons_of_mem _ h'))
  obtain ⟨h1, h2⟩ := key hs (start_hinv g vals D) ⟨⟨rfl, rfl⟩, hI, fun a ver keys h => by simp [start, St.init] at h⟩ ho
  by_cases h : (runH g u (start vals D) hs).st.d.runs R.fd = 0
  · exact h
  · have := h1.inv.st.why R.fd (by omega)
    have := h2.unread.1; have := h2.unread.2; omega

end never

end SvelteReactivity.Pkg06Props04
