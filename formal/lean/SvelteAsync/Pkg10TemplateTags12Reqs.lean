/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: the requirements decl.await.once, decl.await.derived,
  decl.await.context and decl.await.destroyed, for every program of declaration tags, whose initializers are arbitrary codes (`Ini`), and for every
  state after any events in any order (`Reach`): several instances and deriveds that are suspended at the same time, changes
  of state and destructions between two steps, and other code that leaves any context and effect.

  * `Gives`: the value of an initializer for what the state variables, the bindings and the promises are now;
  * `Grow`: what an event can change; what is in the log, and the bindings, stay (`steps_grow`).
-/
import SvelteAsync.Pkg10TemplateTags12Steps

namespace SvelteAsync.Pkg10TemplateTags12

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {V : Type} [DecidableEq V]

/-! ## Evaluations of a code are determined by what they read -/

theorem Path.of_nil {c : Ini V} {p : Pos V} (h : Path c [] p) : p = .at c := by
  generalize ha : ([] : List (Act V)) = as at h
  cases h <;> simp_all

/-- The next position after an action. -/
def Pos.after : Pos V → Act V → Option (Pos V)
  | .at (.sig i k), .sig i' v => if i = i' then some (.at (k v)) else none
  | .at (.var x k), .var x' v => if x = x' then some (.at (k v)) else none
  | .at (.ctx key k), .ctx key' r => if key = key' then some (.at (k r)) else none
  | .at (.await q k), .start q' => if q = q' then some (.wait q k) else none
  | .wait q k, .got q' v => if q = q' then some (.at (k v)) else none
  | _, _ => none

theorem Path.of_snoc {c : Ini V} {as : List (Act V)} {a : Act V} {p : Pos V} (h : Path c (as ++ [a]) p) :
    ∃ p', Path c as p' ∧ p'.after a = some p := by
  generalize hb : as ++ [a] = bs at h
  cases h with
  | nil => simp at hb
  | sig v h => obtain ⟨rfl, e⟩ := List.append_inj' hb rfl; cases e; exact ⟨_, h, by simp [Pos.after]⟩
  | var v h => obtain ⟨rfl, e⟩ := List.append_inj' hb rfl; cases e; exact ⟨_, h, by simp [Pos.after]⟩
  | ctx r h => obtain ⟨rfl, e⟩ := List.append_inj' hb rfl; cases e; exact ⟨_, h, by simp [Pos.after]⟩
  | start h => obtain ⟨rfl, e⟩ := List.append_inj' hb rfl; cases e; exact ⟨_, h, by simp [Pos.after]⟩
  | got v h => obtain ⟨rfl, e⟩ := List.append_inj' hb rfl; cases e; exact ⟨_, h, by simp [Pos.after]⟩

theorem Path.det {c : Ini V} (n : Nat) : ∀ {as : List (Act V)} {p p' : Pos V}, as.length = n → Path c as p → Path c as p' →
    p = p' := by
  induction n with
  | zero => intro as p p' h h1 h2; cases List.length_eq_zero_iff.1 h; rw [h1.of_nil, h2.of_nil]
  | succ n ih =>
    intro as p p' h h1 h2
    rcases List.eq_nil_or_concat as with rfl | ⟨bs, a, rfl⟩
    · simp at h
    · rw [List.concat_eq_append] at *
      obtain ⟨q, k1, k2⟩ := h1.of_snoc
      obtain ⟨q', k1', k2'⟩ := h2.of_snoc
      cases ih (by simpa using h) k1 k1'
      exact Option.some.inj (k2.symm.trans k2')

/-- An evaluation that has given its value does nothing more. -/
theorem Path.ended {c : Ini V} {as : List (Act V)} {v : V} (h : Path c as (.at (.ret v))) (n : Nat) :
    ∀ {bs : List (Act V)} {p : Pos V}, bs.length = n → Path c (as ++ bs) p → bs = [] := by
  induction n with
  | zero => intro bs p e _; exact List.length_eq_zero_iff.1 e
  | succ n ih =>
    intro bs p e h2
    rcases List.eq_nil_or_concat bs with rfl | ⟨cs, a, rfl⟩
    · rfl
    · rw [List.concat_eq_append, ← List.append_assoc] at h2
      obtain ⟨q, k1, k2⟩ := h2.of_snoc
      have hc := ih (bs := cs) (by simpa using e) k1
      subst hc
      rw [List.append_nil] at k1
      cases Path.det _ rfl h k1
      simp [Pos.after] at k2

/-- The value of a code in the scope of the instance `i` of a component with the contexts `m`, for what the state variables,
    the bindings and the promises are in the state `w`. -/
inductive Gives (w : W V) (i : Nat) (m : Nat → Option V) : Ini V → V → Prop
  | ret (v : V) : Gives w i m (.ret v) v
  | sig {s : Nat} {k : V → Ini V} {v : V} : Gives w i m (k (w.src s)) v → Gives w i m (.sig s k) v
  | var {x : Nat} {k : V → Ini V} {u v : V} : w.bindVal i x = some u → Gives w i m (k u) v → Gives w i m (.var x k) v
  | ctx {key : Nat} {k : Option V → Ini V} {v : V} : Gives w i m (k (m key)) v → Gives w i m (.ctx key k) v
  | await {q : V} {k : V → Ini V} {u v : V} : w.tbl q = some u → Gives w i m (k u) v → Gives w i m (.await q k) v

theorem Gives.unique {w : W V} {i : Nat} {m : Nat → Option V} {c : Ini V} {u v : V} (h : Gives w i m c u) :
    Gives w i m c v → u = v := by
  induction h with
  | ret => intro k; cases k; rfl
  | sig _ ih => intro k; cases k with | sig k => exact ih k
  | var e _ ih => intro k; cases k with | var e' k => rw [e] at e'; cases e'; exact ih k
  | ctx _ ih => intro k; cases k with | ctx k => exact ih k
  | await e _ ih => intro k; cases k with | await e' k => rw [e] at e'; cases e'; exact ih k

/-- The value of an evaluation that has read what is there now. -/
theorem Path.gives {w : W V} {i : Nat} {m : Nat → Option V} {c : Ini V} {as : List (Act V)} {p : Pos V} (h : Path c as p) :
    (∀ a ∈ as, Current w i a) → CtxOk m as → ∀ {v : V}, (match p with
      | .at c' => Gives w i m c' v
      | .wait q k => ∃ u, w.tbl q = some u ∧ Gives w i m (k u) v) → Gives w i m c v := by
  have sub : ∀ {as : List (Act V)} {a : Act V}, (∀ b ∈ as ++ [a], Current w i b) → (∀ b ∈ as, Current w i b) ∧ Current w i a :=
    fun h => ⟨fun b hb => h b (List.mem_append_left _ hb), h _ (by simp)⟩
  have subc : ∀ {as : List (Act V)} {a : Act V}, CtxOk m (as ++ [a]) → CtxOk m as :=
    fun h key r hr => h key r (List.mem_append_left _ hr)
  induction h with
  | nil => intro _ _ v g; exact g
  | sig u _ ih =>
    intro h1 h2 v g
    refine ih (sub h1).1 (subc h2) (.sig ?_)
    rw [show w.src _ = u from (sub h1).2]; exact g
  | var u _ ih => intro h1 h2 v g; exact ih (sub h1).1 (subc h2) (.var (sub h1).2 g)
  | ctx r _ ih =>
    intro h1 h2 v g
    refine ih (sub h1).1 (subc h2) (.ctx ?_)
    rw [← h2 _ r (by simp)]; exact g
  | start _ ih => intro h1 h2 v g; obtain ⟨u, k1, k2⟩ := g; exact ih (sub h1).1 (subc h2) (.await k1 k2)
  | got u _ ih => intro h1 h2 v g; exact ih (sub h1).1 (subc h2) ⟨u, (sub h1).2, g⟩

/-! ## What events change -/

/-- The instance to which an evaluation belongs. -/
def W.owner (w : W V) : Who → Option Nat
  | .ini i _ => some i
  | .der j => (w.ders j).map (·.inst)

/-- An action in the log is right: `getContext` gave the context of the component to which the evaluation belongs, and an
    `await` the value with which the promise was fulfilled. -/
def EntryOk (w : W V) : Who × Act V → Prop
  | (o, .ctx key r) => ∃ i I, w.owner o = some i ∧ w.insts i = some I ∧ r = I.map key
  | (_, .got q v) => w.tbl q = some v
  | _ => True

/-- What an event can change: the log gets entries at its end, which are right; an instance gets bindings after those that it
    has; a derived stays that of its instance; and a fulfilled promise keeps its value. -/
structure Grow (w w' : W V) : Prop where
  insts : ∀ i I, w.insts i = some I → ∃ I' bs, w'.insts i = some I' ∧ I'.decls = I.decls ∧ I'.map = I.map ∧ I'.binds = I.binds ++ bs
  ders : ∀ j D, w.ders j = some D → ∃ D', w'.ders j = some D' ∧ D'.own = D.own ∧ D'.inst = D.inst ∧ D'.code = D.code
  tbl : ∀ q v, w.tbl q = some v → w'.tbl q = some v
  log : ∃ l, w'.log = w.log ++ l ∧ ∀ e ∈ l, EntryOk w' e

theorem EntryOk.grow {w w' : W V} (g : Grow w w') {e : Who × Act V} (h : EntryOk w e) : EntryOk w' e := by
  obtain ⟨o, a⟩ := e
  cases a with
  | ctx key r =>
    obtain ⟨i, I, h1, h2, h3⟩ := h
    obtain ⟨I', bs, k1, _, k3, _⟩ := g.insts i I h2
    refine ⟨i, I', ?_, k1, by rw [k3]; exact h3⟩
    cases o with
    | ini i' x => exact h1
    | der j =>
      simp only [W.owner, Option.map_eq_some_iff] at h1 ⊢
      obtain ⟨D, m1, m2⟩ := h1
      obtain ⟨D', n1, _, n3, _⟩ := g.ders j D m1
      exact ⟨D', n1, n3.trans m2⟩
  | got q v => exact g.tbl q v h
  | _ => trivial

theorem Grow.refl (w : W V) : Grow w w :=
  ⟨fun _ I h => ⟨I, [], h, rfl, rfl, by simp⟩, fun _ D h => ⟨D, h, rfl, rfl, rfl⟩, fun _ _ h => h, [], by simp, by simp⟩

theorem Grow.trans {w w' w'' : W V} (g : Grow w w') (g' : Grow w' w'') : Grow w w'' where
  insts i I h := by
    obtain ⟨I', bs, h1, h2, h3, h4⟩ := g.insts i I h
    obtain ⟨I'', cs, k1, k2, k3, k4⟩ := g'.insts i I' h1
    exact ⟨I'', bs ++ cs, k1, k2.trans h2, k3.trans h3, by rw [k4, h4, List.append_assoc]⟩
  ders j D h := by
    obtain ⟨D', h1, h2, h3, h4⟩ := g.ders j D h
    obtain ⟨D'', k1, k2, k3, k4⟩ := g'.ders j D' h1
    exact ⟨D'', k1, k2.trans h2, k3.trans h3, k4.trans h4⟩
  tbl q v h := g'.tbl q v (g.tbl q v h)
  log := by
    obtain ⟨l, h1, h2⟩ := g.log
    obtain ⟨l', k1, k2⟩ := g'.log
    exact ⟨l ++ l', by rw [k1, h1, List.append_assoc], fun e he =>
      (List.mem_append.1 he).elim (fun m => (h2 e m).grow g') (k2 e)⟩

/-- A change of the state variables, of texts, of what evaluations are doing, and of the context. -/
theorem Grow.same {w w' : W V} (hi : ∀ i I, w.insts i = some I → ∃ I', w'.insts i = some I' ∧ I'.decls = I.decls ∧
    I'.map = I.map ∧ I'.binds = I.binds) (hd : ∀ j D, w.ders j = some D → ∃ D', w'.ders j = some D' ∧ D'.own = D.own ∧
    D'.inst = D.inst ∧ D'.code = D.code) (ht : ∀ q v, w.tbl q = some v → w'.tbl q = some v) (hl : w'.log = w.log) :
    Grow w w' :=
  ⟨fun i I h => let ⟨I', a, b, c, d⟩ := hi i I h; ⟨I', [], a, b, c, by simp [d]⟩, hd, ht, [], by simp [hl], by simp⟩

theorem grow_enter (w : W V) (a : Option Nat) : Grow w (w.enter a) :=
  .same (fun _ I h => ⟨I, h, rfl, rfl, rfl⟩) (fun _ D h => ⟨D, h, rfl, rfl, rfl⟩) (fun _ _ h => h) rfl

theorem grow_upd (w : W V) (i : Nat) (f : Inst V → Inst V) (hf : ∀ I, (f I).decls = I.decls ∧ (f I).map = I.map ∧
    ∃ bs, (f I).binds = I.binds ++ bs) : Grow w (w.upd i f) :=
  ⟨fun i' I h => by
    rw [upd_get]
    split
    · obtain ⟨a, b, bs, c⟩ := hf I
      exact ⟨f I, bs, by rw [h]; rfl, a, b, c⟩
    · exact ⟨I, [], h, rfl, rfl, by simp⟩, fun _ D h => ⟨D, h, rfl, rfl, rfl⟩, fun _ _ h => h, [], by simp [W.upd], by simp⟩

theorem grow_cur (w : W V) (i : Nat) (c : Cur V) : Grow w (w.upd i ({ · with cur := c })) :=
  grow_upd w i _ fun _ => ⟨rfl, rfl, [], (List.append_nil _).symm⟩

theorem grow_bindNext (w : W V) (i : Nat) (b : Bnd V) (v : V) : Grow w (w.bindNext i b v) :=
  grow_upd w i _ fun _ => ⟨rfl, rfl, _, rfl⟩

theorem grow_acts {w : W V} {o : Who} {as : List (Act V)} (h : ∀ a ∈ as, EntryOk w (o, a)) : Grow w (w.acts o as) :=
  ⟨fun _ _ h => ⟨_, [], h, rfl, rfl, by simp⟩, fun _ D h => ⟨D, h, rfl, rfl, rfl⟩, fun _ _ h => h, _, rfl, fun e he => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    have := h a ha
    cases a <;> exact this⟩

theorem grow_invalidate (w : W V) (p : Der V → Act V → Bool) : Grow w (w.invalidate p) :=
  .same (fun _ I h => ⟨I, h, rfl, rfl, rfl⟩) (fun _ _ h => let ⟨D', a, b, c, d, _⟩ := invalidate_same (p := p) h; ⟨D', a, b, c, d.1⟩)
    (fun _ _ h => h) rfl

/-- What a synchronous execution in the context of the instance `i` adds to the log is right. -/
theorem exec_entries {w : W V} {i : Nat} {I : Inst V} (hI : w.insts i = some I) (ha : w.amb = some i) (c : Ini V) {o : Who}
    {w' : W V} (ho : w'.owner o = some i) (hw : w'.insts = w.insts) : ∀ a ∈ (w.exec i c).1, EntryOk w' (o, a) := by
  intro a h
  have := (exec_spec w.src (w.bindVal i) (some I.map) c c [] .nil).1 a (by
    have h : a ∈ (exec w.src (w.bindVal i) w.ctxs c).1 := h
    rw [ctxs_eq hI ha] at h; exact h)
  cases a with
  | ctx key r => obtain ⟨m, e, h⟩ := this; cases e; exact ⟨i, I, ho, by rw [hw]; exact hI, h⟩
  | got q v => exact this.elim
  | _ => trivial

theorem bindNext_inst {w : W V} {i : Nat} (h : ∃ I, w.insts i = some I) (b : Bnd V) (v : V) :
    ∃ I, (w.bindNext i b v).insts i = some I := by
  obtain ⟨I, h⟩ := h
  simp only [W.bindNext, upd_get, h, ite_true]
  exact ⟨_, rfl⟩

theorem go_grow {i : Nat} : ∀ (ds : List (Decl V)) (x : Nat) (w : W V), (∃ I, w.insts i = some I) → w.amb = some i →
    (∀ j, w.nd ≤ j → w.ders j = none) → Grow w (go i x ds w)
  | [], _, w, _, _, _ => grow_cur w i _
  | .plain c :: ds, x, w, ⟨I, hI⟩, ha, hn => by
    have h1 : Grow w (w.acts (.ini i x) (.begin :: (w.exec i c).1)) := grow_acts fun a h => by
      rcases List.mem_cons.1 h with rfl | h
      · trivial
      · exact exec_entries (o := .ini i x) hI ha c (w' := w) rfl rfl a h
    unfold go
    simp only
    split
    · refine h1.trans ((grow_bindNext _ i _ _).trans (go_grow ds _ _ (bindNext_inst ⟨I, hI⟩ _ _) ha hn))
    · exact h1.trans (grow_cur _ i _)
    · exact h1.trans (grow_cur _ i _)
  | .derived c :: ds, x, w, ⟨I, hI⟩, ha, hn => by
    unfold go
    simp only [ha]
    generalize hw : (w.acts (.der w.nd) (.begin :: (w.exec i c).1)).newD
      (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] (w.exec i c)) = w1
    have hs := der_after_eq (V := V) ⟨i, i, x, c, [], .ready, none⟩ [] (w.exec i c)
    have hd : ∀ a, w1.ders a = if a = w.nd then some (Der.after ⟨i, i, x, c, [], .ready, none⟩ [] (w.exec i c)) else w.ders a := by
      subst hw; intro a; rfl
    have hi1 : w1.insts = w.insts := by subst hw; rfl
    have ha1 : w1.amb = some i := by subst hw; exact ha
    have hn1 : w1.nd = w.nd + 1 := by subst hw; rfl
    have hself : w1.owner (.der w.nd) = some i := by
      simp only [W.owner, hd, ite_true, Option.map_some, hs.2.1]
    have h1 : Grow w w1 := by
      refine ⟨fun _ I h => ⟨I, [], by rw [hi1]; exact h, rfl, rfl, by simp⟩, fun j D h => ⟨D, ?_, rfl, rfl, rfl⟩, ?_,
        (Act.begin :: (w.exec i c).1).map (Who.der w.nd, ·), by subst hw; rfl, fun e he => ?_⟩
      · rw [hd, ite_eq_right (fun e => by rw [e, hn _ (Nat.le_refl _)] at h; cases h)]; exact h
      · subst hw; exact fun _ _ h => h
      · obtain ⟨a, h, rfl⟩ := List.mem_map.1 he
        rcases List.mem_cons.1 h with rfl | h
        · trivial
        · exact exec_entries hI ha c hself hi1 a h
    split
    · refine h1.trans ((grow_bindNext _ i _ _).trans (go_grow ds _ _ (bindNext_inst ⟨I, by rw [hi1]; exact hI⟩ _ _) ha1 (fun j hj => ?_)))
      have hj : w1.nd ≤ j := hj
      show w1.ders j = none
      rw [hd, ite_eq_right (by omega)]; exact hn j (by omega)
    · exact h1.trans (grow_cur _ i _)
    · exact h1.trans (grow_cur _ i _)

theorem cont_grow {i : Nat} {I : Inst V} {w : W V} (hI : ∃ I, w.insts i = some I) (ha : w.amb = some i)
    (hn : ∀ j, w.nd ≤ j → w.ders j = none) : Grow w (cont i I w) := by
  unfold cont
  split
  · exact go_grow _ _ _ hI ha hn
  · exact grow_cur w i _

theorem resume_grow {w : W V} (h : Inv none w) (i : Nat) : Grow w (resume i w) := by
  unfold resume
  split
  · exact .refl w
  · next I hI =>
    have hc := (h.insts i I hI).cur (by simp)
    split
    · next q k saved hcur =>
      rw [hcur] at hc
      obtain ⟨rfl, _⟩ := hc
      split
      · exact .refl w
      · next v hv =>
        have hI' : (w.enter (some i)).insts i = some I := hI
        have h1 : Grow (w.enter (some i)) ((w.enter (some i)).acts (.ini i I.binds.length)
            (.got q v :: ((w.enter (some i)).exec i (k v)).1)) := grow_acts fun a h => by
          rcases List.mem_cons.1 h with rfl | h
          · exact hv
          · exact exec_entries (o := .ini i _) hI' rfl (k v) (w' := w.enter (some i)) rfl rfl a h
        refine (grow_enter w (some i)).trans (h1.trans (.trans ?_ (grow_enter _ none)))
        split
        · exact (grow_bindNext _ i _ _).trans (cont_grow (bindNext_inst ⟨I, hI'⟩ _ _) rfl h.nd)
        · exact grow_cur _ i _
        · exact grow_cur _ i _
    · next j saved hcur =>
      rw [hcur] at hc
      obtain ⟨rfl, _⟩ := hc
      split
      · exact .refl w
      · exact (grow_enter w (some i)).trans ((grow_bindNext _ i _ _).trans
          ((cont_grow (bindNext_inst (w := w.enter (some i)) ⟨I, hI⟩ _ _) (by rfl) (by exact h.nd)).trans (grow_enter _ none)))
    · exact .refl w

theorem grow_put {w : W V} {j : Nat} {D D' : Der V} {as : List (Act V)} (hj : w.ders j = some D)
    (hs : D'.own = D.own ∧ D'.inst = D.inst ∧ D'.code = D.code) (h : ∀ a ∈ as, EntryOk w (.der j, a)) :
    Grow w ((w.acts (.der j) as).putD j D') := by
  refine (grow_acts h).trans (.same (fun _ I h => ⟨I, h, rfl, rfl, rfl⟩) (fun a D0 h0 => ?_) (fun _ _ h => h) rfl)
  by_cases e : a = j
  · subst e
    rw [show w.ders a = some D0 from h0] at hj; cases hj
    exact ⟨D', by simp [W.putD], hs⟩
  · exact ⟨D0, by simpa [W.putD, e] using h0, rfl, rfl, rfl⟩

theorem grow_texts (w : W V) (j : Nat) (v : V) : Grow w (w.texts j v) :=
  .same (fun _ _ hI => ⟨_, congrArg (Option.map _) hI, rfl, rfl, rfl⟩) (fun _ D h => ⟨D, h, rfl, rfl, rfl⟩) (fun _ _ h => h) rfl

theorem runD_grow {w : W V} {j : Nat} {D : Der V} {as : List (Act V)} {a : Act V} {c : Ini V} (h : Inv none w)
    (hj : w.ders j = some D) (ha : EntryOk w (.der j, a)) : Grow w (runD j D as a c w) := by
  have ok := h.ders j D hj
  obtain ⟨I, hI, _⟩ := ok.inst
  have he : ∀ b ∈ ((w.enter (some D.own)).exec D.inst c).1, EntryOk w (.der j, b) :=
    exec_entries (w := w.enter (some D.own)) hI (by rw [← ok.own]; rfl) c (w' := w) (by simp [W.owner, hj]) rfl
  have h1 := grow_put (D' := D.after as ((w.enter (some D.own)).exec D.inst c)) hj
    ⟨(der_after_eq _ _ _).1, (der_after_eq _ _ _).2.1, (der_after_eq _ _ _).2.2.1⟩
    (as := a :: ((w.enter (some D.own)).exec D.inst c).1) (fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact he b hb)
  unfold runD
  simp only
  split
  · split
    · exact h1
    · exact h1.trans ((grow_texts _ _ _).trans (grow_invalidate _ _))
  · exact h1

theorem resumeD_grow {w : W V} (h : Inv none w) (j : Nat) : Grow w (resumeD j w) := by
  unfold resumeD
  split
  · exact .refl w
  · next D hj =>
    split
    · split
      · exact (runD_grow (a := .begin) h hj trivial).trans (grow_enter _ _)
      · split
        · next v hv => exact (runD_grow (a := .got _ v) h hj hv).trans (grow_enter _ _)
        · exact .refl w
      · exact .refl w
    · exact .refl w

theorem step_grow {w : W V} (h : Inv none w) (e : Ev V) : Grow w (step w e) := by
  cases e with
  | create ds m =>
    have g : Grow w ((w.newI ⟨ds, m, true, [], [], .fin⟩).enter (some w.ni)) := by
      refine .same (fun i I hI => ⟨I, ?_, rfl, rfl, rfl⟩) (fun _ D h => ⟨D, h, rfl, rfl, rfl⟩) (fun _ _ h => h) rfl
      simp only [W.enter, W.newI]
      rw [ite_eq_right (fun e => by rw [e, h.ni _ (Nat.le_refl _)] at hI; cases hI)]; exact hI
    exact g.trans ((go_grow ds 0 _ ⟨⟨ds, m, true, [], [], .fin⟩, by simp [W.enter, W.newI]⟩ (by rfl) (by exact h.nd)).trans (grow_enter _ none))
  | settle q v =>
    simp only [step]
    split
    · exact .refl w
    · next hq =>
      refine .same (fun _ I h => ⟨I, h, rfl, rfl, rfl⟩) (fun _ D h => ⟨D, h, rfl, rfl, rfl⟩) (fun p u hp => ?_) rfl
      simp only
      split
      · next e => subst e; rw [hp] at hq; simp at hq
      · exact hp
  | resume i => exact resume_grow h i
  | resumeD j => exact resumeD_grow h j
  | write s v =>
    simp only [step]
    split
    · exact .refl w
    · refine Grow.trans (w' := { w with src := fun a => if a = s then v else w.src a }) (.same (fun _ I h => ⟨I, h, rfl, rfl, rfl⟩) (fun _ D h => ⟨D, h, rfl, rfl, rfl⟩) (fun _ _ h => h) rfl)
        (grow_invalidate _ _)
  | destroy i => exact grow_upd w i _ fun _ => ⟨rfl, rfl, [], (List.append_nil _).symm⟩
  | other a => exact grow_enter w a

/-- The state after events. -/
def steps (w : W V) (es : List (Ev V)) : W V := es.foldl step w

theorem Reach.steps {src : Nat → V} : ∀ (es : List (Ev V)) {w : W V}, Reach src w → Reach src (steps w es)
  | [], _, h => h
  | e :: es, _, h => Reach.steps es (h.step e)

theorem steps_grow {src : Nat → V} : ∀ (es : List (Ev V)) {w : W V}, Reach src w → Grow w (steps w es)
  | [], w, _ => .refl w
  | e :: es, _, h => (step_grow (reach_inv h) e).trans (steps_grow es (h.step e))

theorem entries_ok {src : Nat → V} {w : W V} (h : Reach src w) : ∀ e ∈ w.log, EntryOk w e := by
  induction h with
  | init => intro e he; simp [init] at he
  | step e h ih =>
    intro a ha
    have g := step_grow (reach_inv h) e
    obtain ⟨l, h1, h2⟩ := g.log
    rw [h1] at ha
    exact (List.mem_append.1 ha).elim (fun m => (ih a m).grow g) (h2 a)

theorem mem_proj {o : Who} {l : List (Who × Act V)} {a : Act V} : a ∈ proj o l ↔ (o, a) ∈ l := by
  simp [proj]

/-! ## decl.await.once -/

/-- [decl.await.once] The initializer of a declarator without a rune is evaluated at most once per instance, whatever
    happens, also if it is suspended or the instance is destroyed: it starts once, and every `await` of this evaluation goes
    on with the value with which its promise was fulfilled. -/
theorem await_at_most_once {src : Nat → V} {w : W V} (h : Reach src w) (i x : Nat) :
    (proj (.ini i x) w.log).countP (fun a => a matches .begin) ≤ 1 ∧
      ∀ q v, .got q v ∈ proj (.ini i x) w.log → w.tbl q = some v := by
  refine ⟨?_, fun q v hq => entries_ok h _ (mem_proj.1 hq)⟩
  have inv := reach_inv h
  have one : ∀ as : List (Act V), .begin ∉ as → (Act.begin :: as).countP (fun a => a matches .begin) ≤ 1 := by
    intro as hb
    rw [List.countP_cons, List.countP_eq_zero.2 (fun a ha => by cases a <;> first | exact absurd ha hb | simp)]
    simp
  have zero : proj (.ini i x) w.log = [] → (proj (.ini i x) w.log).countP (fun a => a matches .begin) ≤ 1 := by
    intro e; rw [e]; simp
  cases hI : w.insts i with
  | none => exact zero (inv.none i hI x)
  | some I =>
    have ok := inv.insts i I hI
    rcases Nat.lt_trichotomy x I.binds.length with q | q | q
    · obtain ⟨d, _, h2⟩ := ok.binds x _ (List.getElem?_eq_getElem q)
      generalize I.binds[x] = b at h2
      cases d <;> cases b
      · obtain ⟨_, as, h3, h4, _⟩ := h2; rw [h3]; exact one _ h4.no_begin
      · exact h2.elim
      · exact h2.elim
      · exact zero h2.1
    · subst q
      have hc := ok.cur (by simp)
      cases hcur : I.cur with
      | wait q k s => rw [hcur] at hc; obtain ⟨_, _, as, _, h3, h4, _⟩ := hc; rw [h3]; exact one _ h4.no_begin
      | waitD j s => rw [hcur] at hc; exact zero hc.2.1
      | fin => rw [hcur] at hc; exact zero hc.2
      | stop => rw [hcur] at hc; exact zero hc.2
      | fail e => rw [hcur] at hc; exact hc.2.2.elim zero fun ⟨as, h3, h4, _⟩ => by rw [h3]; exact one _ h4
    · exact zero (ok.later x q)

/-- [decl.await.once] Once the binding of a declarator without a rune is initialized, its initializer has been evaluated
    exactly once, to its end; the binding has the value of this evaluation, and the document shows it. -/
theorem await_once {src : Nat → V} {w : W V} (h : Reach src w) {i x : Nat} {I : Inst V} {c : Ini V} {b : Bnd V}
    (hI : w.insts i = some I) (hc : I.decls[x]? = some (.plain c)) (hb : I.binds[x]? = some b) :
    ∃ v as, b = .val v ∧ I.dom[x]? = some v ∧ proj (.ini i x) w.log = .begin :: as ∧ .begin ∉ as ∧ Path c as (.at (.ret v)) := by
  obtain ⟨d, h1, h2⟩ := ((reach_inv h).insts i I hI).binds x b hb
  rw [hc] at h1; cases h1
  cases b with
  | val v => obtain ⟨h0, as, h3, h4, _⟩ := h2; exact ⟨v, as, rfl, h0, h3, h4.no_begin, h4⟩
  | der j => exact h2.elim

theorem proj_prefix {o : Who} {w w' : W V} (g : Grow w w') : ∃ l, proj o w'.log = proj o w.log ++ l := by
  obtain ⟨l, h, _⟩ := g.log
  exact ⟨proj o l, by rw [h, proj_append]⟩

/-- [decl.await.once] The binding keeps its value, whatever happens later: after any changes of the state variables that the
    initializer has read, and any other events, the binding has the same value, the document shows it, and the initializer
    has done nothing more. -/
theorem await_keeps {src : Nat → V} {w : W V} (h : Reach src w) {i x : Nat} {I : Inst V} {v : V}
    (hI : w.insts i = some I) (hb : I.binds[x]? = some (.val v)) (es : List (Ev V)) :
    ∃ I', (steps w es).insts i = some I' ∧ I'.binds[x]? = some (.val v) ∧ I'.dom[x]? = some v ∧
      proj (.ini i x) (steps w es).log = proj (.ini i x) w.log := by
  have g := steps_grow es h
  have hr := reach_inv (Reach.steps es h)
  obtain ⟨I', bs, h1, h2, _, h4⟩ := g.insts i I hI
  have hx : x < I.binds.length := by
    rcases Nat.lt_or_ge x I.binds.length with q | q
    · exact q
    · rw [List.getElem?_eq_none q] at hb; cases hb
  have hb' : I'.binds[x]? = some (.val v) := by rw [h4, List.getElem?_append_left hx]; exact hb
  obtain ⟨d, k1, k2⟩ := ((reach_inv h).insts i I hI).binds x _ hb
  obtain ⟨d', k1', k2'⟩ := (hr.insts i I' h1).binds x _ hb'
  rw [h2, k1] at k1'; cases k1'
  cases d with
  | derived c => exact k2.elim
  | plain c =>
    obtain ⟨_, as, m1, m2, _⟩ := k2
    obtain ⟨n0, as', n1, n2, _⟩ := k2'
    obtain ⟨l, hl⟩ := proj_prefix (o := .ini i x) g
    rw [m1, n1, List.cons_append, List.cons.injEq] at hl
    obtain ⟨_, rfl⟩ := hl
    have := m2.ended _ rfl n2
    subst this
    exact ⟨I', h1, hb', n0, by rw [n1, m1]; simp⟩

/-! ## decl.await.derived -/

/-- [decl.await.derived] The binding of a `$derived` declarator is a derived that has a value, which the document shows. When
    its latest evaluation has given a value, this is the value of the argument of `$derived`, for what the state variables,
    the bindings that it reads and the promises that it awaits are now, and it is the only such value. -/
theorem derived_shown {src : Nat → V} {w : W V} (h : Reach src w) {i x : Nat} {I : Inst V} {c : Ini V} {b : Bnd V}
    (hI : w.insts i = some I) (hc : I.decls[x]? = some (.derived c)) (hb : I.binds[x]? = some b) :
    ∃ j D v, b = .der j ∧ w.ders j = some D ∧ D.code = c ∧ I.dom[x]? = some v ∧ w.bindVal i x = some v ∧
      ∀ u, D.stage = .done u → u = v ∧ ∀ v', Gives w i I.map c v' ↔ v' = v := by
  have inv := reach_inv h
  obtain ⟨d, h1, h2⟩ := (inv.insts i I hI).binds x b hb
  rw [hc] at h1; cases h1
  cases b with
  | val v => exact h2.elim
  | der j =>
    obtain ⟨_, D, v, h3, h4, h5, h6, h7, h8⟩ := h2
    refine ⟨j, D, v, rfl, h3, h6.1, h8, bindVal_iff.2 ⟨I, _, hI, hb, D, h3, h7⟩, fun u hu => ?_⟩
    have ok := inv.ders j D h3
    have hs := ok.stage
    rw [hu] at hs
    obtain ⟨hp, e⟩ := hs
    rw [h7] at e
    cases e
    obtain ⟨I', k1, k2, _⟩ := ok.inst
    rw [h5, hI] at k1; cases k1
    have hg : Gives w i I.map c v := by
      rw [← h6.1]
      exact hp.gives (h5 ▸ ok.now) k2 (.ret v)
    exact ⟨rfl, fun v' => ⟨fun g => g.unique hg, fun e => e ▸ hg⟩⟩

/-- [decl.await.derived] When a state variable that the latest evaluation of a derived has read changes, the derived has to
    be evaluated again; if its instance is not destroyed, it can be (`canResumeD`), and it then starts at the beginning of
    its code. -/
theorem derived_again {src : Nat → V} {w : W V} (h : Reach src w) {j s : Nat} {D : Der V} {u v : V}
    (hj : w.ders j = some D) (hs : .sig s u ∈ D.acts) (hv : w.src s ≠ v) :
    (step w (.write s v)).ders j = some D.reset ∧
      (∀ I, w.insts D.inst = some I → I.alive = true → (step w (.write s v)).canResumeD j = true ∧
        ∃ l, proj (.der j) (step (step w (.write s v)) (.resumeD j)).log = proj (.der j) w.log ++ .begin :: l) := by
  have ok := (reach_inv h).ders j D hj
  have hw : (step w (.write s v)).ders j = some D.reset := by
    simp only [step, hv, ite_false, W.invalidate, hj, Option.map_some]
    split
    · rfl
    · next q => exact absurd (List.any_eq_true.2 ⟨_, hs, by simp⟩) q
  have hi : (step w (.write s v)).insts = w.insts := by simp only [step, hv, ite_false, W.invalidate]
  have hl : (step w (.write s v)).log = w.log := by simp only [step, hv, ite_false, W.invalidate]
  refine ⟨hw, fun I hI ha => ⟨?_, ?_⟩⟩
  · simp [W.canResumeD, hw, Der.reset, hi, ok.own, hI, ha]
  · generalize step w (.write s v) = w1 at *
    have hrun : ∀ (D1 : Der V) (c1 : Ini V), ∃ l, proj (.der j) (runD j D1 [] .begin c1 w1).log = proj (.der j) w.log ++ .begin :: l := by
      intro D1 c1
      refine ⟨((w1.enter (some D1.own)).exec D1.inst c1).1, ?_⟩
      have : (runD j D1 [] .begin c1 w1).log = (w1.acts (.der j) (.begin :: ((w1.enter (some D1.own)).exec D1.inst c1).1)).log := by
        unfold runD
        simp only
        split
        · split <;> rfl
        · rfl
      rw [this, proj_acts, hl]; simp
    have hal : ((w1.insts D.reset.own).map (·.alive)).getD false = true := by
      simp [Der.reset, hi, ok.own, hI, ha]
    simp only [step, resumeD, hw, hal, ite_true]
    exact hrun D.reset _

/-- [decl.await.derived] When nothing can go on without a new event, the text of a `$derived` declarator of an instance that is
    not destroyed is the value of the argument for what is there now, unless its evaluation still waits for a promise that is
    not fulfilled, or has thrown a ReferenceError; it has thrown only if it came to the read of its own binding or of that of
    a later declarator (`Forward`). -/
theorem derived_settled {src : Nat → V} {w : W V} (h : Reach src w) (hq : w.next = none) {i x : Nat} {I : Inst V} {c : Ini V}
    {b : Bnd V} (hI : w.insts i = some I) (ha : I.alive = true) (hc : I.decls[x]? = some (.derived c))
    (hb : I.binds[x]? = some b) :
    (∃ v, I.dom[x]? = some v ∧ Gives w i I.map c v) ∨ ∃ j D, b = .der j ∧ w.ders j = some D ∧
      ((∃ q k, D.stage = .wait q k ∧ w.tbl q = none) ∨ (D.stage = .fail .tdz ∧ Forward c x D.acts)) := by
  obtain ⟨j, D, v, rfl, h2, h3, h4, _, h6⟩ := derived_shown h hI hc hb
  have inv := reach_inv h
  have ok := inv.ders j D h2
  have ⟨hinst, hidx⟩ : D.inst = i ∧ D.idx = x := by
    obtain ⟨d, k1, k2⟩ := (inv.insts i I hI).binds x _ hb
    rw [hc] at k1; cases k1
    obtain ⟨_, D', _, m1, _, m3, m4, _⟩ := k2
    rw [h2] at m1; cases m1; exact ⟨m3, m4.2⟩
  have hj : j < w.nd := Nat.lt_of_not_le fun q => by rw [inv.nd j q] at h2; cases h2
  have hno : w.canResumeD j = false := by
    unfold W.next at hq
    split at hq
    · cases hq
    · next e => simpa using List.find?_eq_none.1 e j (List.mem_range.2 hj)
  simp only [W.canResumeD, h2, ok.own, hinst, hI, Option.map_some, ha, Option.getD_some, Bool.true_and] at hno
  have hst := ok.stage
  cases hs : D.stage with
  | ready => rw [hs] at hno; simp at hno
  | wait q k => rw [hs] at hno; exact .inr ⟨j, D, rfl, h2, .inl ⟨q, k, hs, by simpa using hno⟩⟩
  | done u => obtain ⟨rfl, g⟩ := h6 u hs; exact .inl ⟨u, h4, (g u).2 rfl⟩
  | fail e => rw [hs] at hst; exact .inr ⟨j, D, rfl, h2, .inr ⟨by rw [hs, hst.1], by rw [← h3, ← hidx]; exact hst.2⟩⟩

/-! ## decl.await.context -/

/-- [decl.await.context] `getContext` in an initializer, in a `$derived` argument or in an initializer that follows, before or
    after any `await`, gives the context of the component of the fragment, whatever ran in between (`Ev.other` leaves any
    context), as it does without an `await`. -/
theorem context_restored {src : Nat → V} {w : W V} (h : Reach src w) {i : Nat} {I : Inst V} (hI : w.insts i = some I) :
    (∀ x key r, .ctx key r ∈ proj (.ini i x) w.log → r = I.map key) ∧
      ∀ j D, w.ders j = some D → D.inst = i → ∀ key r, .ctx key r ∈ proj (.der j) w.log → r = I.map key := by
  refine ⟨fun x key r hr => ?_, fun j D hj hi key r hr => ?_⟩
  · obtain ⟨i', I', h1, h2, h3⟩ := entries_ok h _ (mem_proj.1 hr)
    cases h1; rw [hI] at h2; cases h2; exact h3
  · obtain ⟨i', I', h1, h2, h3⟩ := entries_ok h _ (mem_proj.1 hr)
    simp only [W.owner, hj, Option.map_some, Option.some.injEq] at h1
    subst h1; rw [hi, hI] at h2; cases h2; exact h3

/-- [decl.await.context] A derived that a declaration tag creates, also after an `await`, belongs to the effect of its own
    instance. -/
theorem owner_restored {src : Nat → V} {w : W V} (h : Reach src w) {j : Nat} {D : Der V} (hj : w.ders j = some D) :
    D.own = D.inst ∧ ∃ I, w.insts D.inst = some I :=
  let ok := (reach_inv h).ders j D hj
  ⟨ok.own, let ⟨I, hI, _⟩ := ok.inst; ⟨I, hI⟩⟩

/-- [decl.await.context] No initializer and no derived throws because it is evaluated without a component context
    (`lifecycle_outside_component`) or without an owning effect (`async_derived_orphan`): the only error is the
    ReferenceError of an evaluation that came to the read of its own binding or of that of a later declarator
    (`Forward`; decl.tdz). -/
theorem no_context_error {src : Nat → V} {w : W V} (h : Reach src w) :
    (∀ i I e, w.insts i = some I → I.cur = .fail e →
      e = .tdz ∧ ∃ d as, I.decls[I.binds.length]? = some d ∧ Forward d.code I.binds.length as) ∧
      ∀ j D e, w.ders j = some D → D.stage = .fail e → e = .tdz ∧ Forward D.code D.idx D.acts := by
  refine ⟨fun i I e hI hc => ?_, fun j D e hj hs => ?_⟩
  · have := ((reach_inv h).insts i I hI).cur (by simp)
    rw [hc] at this; exact ⟨this.1, this.2.1⟩
  · have := ((reach_inv h).ders j D hj).stage
    rw [hs] at this; exact this

/-- [decl.await.context] The declarators that follow are evaluated: when nothing can go on without a new event, an instance
    that is not destroyed has initialized all its bindings, or it waits for a promise that is not fulfilled, itself or in
    the first evaluation of a derived, or an evaluation has thrown a ReferenceError, since it came to the read of its own
    binding or of that of a later declarator. -/
theorem goes_on {src : Nat → V} {w : W V} (h : Reach src w) (hq : w.next = none) {i : Nat} {I : Inst V}
    (hI : w.insts i = some I) (ha : I.alive = true) :
    I.binds.length = I.decls.length ∨ (∃ q k s, I.cur = .wait q k s ∧ w.tbl q = none) ∨
      (∃ j s D, I.cur = .waitD j s ∧ w.ders j = some D ∧
        I.decls[I.binds.length]? = some (.derived D.code) ∧
        ((∃ q k, D.stage = .wait q k ∧ w.tbl q = none) ∨
          (D.stage = .fail .tdz ∧ Forward D.code I.binds.length D.acts))) ∨
      (I.cur = .fail .tdz ∧ ∃ d as, I.decls[I.binds.length]? = some d ∧ Forward d.code I.binds.length as) := by
  have inv := reach_inv h
  have hc := (inv.insts i I hI).cur (by simp)
  have hno : (∀ j, j < w.nd → w.canResumeD j = false) ∧ ∀ i, i < w.ni → w.canResume i = false := by
    unfold W.next at hq
    split at hq
    · cases hq
    · next e =>
      refine ⟨fun j hj => by simpa using List.find?_eq_none.1 e j (List.mem_range.2 hj), fun i hi => ?_⟩
      have e := Option.map_eq_none_iff.1 hq
      simpa using List.find?_eq_none.1 e i (List.mem_range.2 hi)
  have hin : i < w.ni := Nat.lt_of_not_le fun q => by rw [inv.ni i q] at hI; cases hI
  have hn := hno.2 i hin
  simp only [W.canResume, hI] at hn
  cases hcur : I.cur with
  | wait q k s => rw [hcur] at hn; exact .inr (.inl ⟨q, k, s, rfl, by simpa using hn⟩)
  | waitD j s =>
    rw [hcur] at hn hc
    obtain ⟨_, _, c, D, h3, h4, h5, h6, h7, h8⟩ := hc
    have hj : j < w.nd := Nat.lt_of_not_le fun q => by rw [inv.nd j q] at h4; cases h4
    have hd := hno.1 j hj
    simp only [W.canResumeD, h4, h5, hI, Option.map_some, ha, Option.getD_some, Bool.true_and] at hd
    have hst := (inv.ders j D h4).stage
    refine .inr (.inr (.inl ⟨j, s, D, rfl, h4, by rw [h7]; exact h3, ?_⟩))
    cases hs : D.stage with
    | ready => rw [hs] at hd; simp at hd
    | wait q k => rw [hs] at hd; exact .inl ⟨q, k, rfl, by simpa using hd⟩
    | done v => rw [hs] at hst; simp [h4, hst.2] at hn
    | fail e => rw [hs] at hst; exact .inr ⟨by rw [hst.1], by rw [← h8]; exact hst.2⟩
  | fin => rw [hcur] at hc; exact .inl hc.1
  | stop => rw [hcur] at hc; exact absurd (hc.1.symm.trans ha) (by simp)
  | fail e => rw [hcur] at hc; exact .inr (.inr (.inr ⟨by rw [hc.1], hc.2.1⟩))

/-- [decl.await.context] In a fragment whose initializers read only bindings of earlier declarators, nothing throws: when
    nothing can go on without a new event, an instance that is not destroyed has initialized all its bindings, or the
    declarator that it evaluates waits for a promise that is not fulfilled. -/
theorem goes_on_ordered {src : Nat → V} {w : W V} (h : Reach src w) (hq : w.next = none) {i : Nat} {I : Inst V}
    (hI : w.insts i = some I) (ha : I.alive = true)
    (ho : ∀ x d, I.decls[x]? = some d → ∀ as, ¬ Forward d.code x as) :
    I.binds.length = I.decls.length ∨ (∃ q k s, I.cur = .wait q k s ∧ w.tbl q = none) ∨
      ∃ j s D q k, I.cur = .waitD j s ∧ w.ders j = some D ∧ D.stage = .wait q k ∧ w.tbl q = none := by
  rcases goes_on h hq hI ha with q | q | ⟨j, s, D, h1, h2, h3, ⟨q, k, h4, h5⟩ | ⟨_, h4⟩⟩ | ⟨_, d, as, h3, h4⟩
  · exact .inl q
  · exact .inr (.inl q)
  · exact .inr (.inr ⟨j, s, D, q, k, h1, h2, h4, h5⟩)
  · exact absurd h4 (ho _ _ h3 _)
  · exact absurd h4 (ho _ _ h3 _)

/-! ## decl.await.destroyed -/

/-- What the evaluation of another instance or of a derived leaves of the instance `i`: whether it is destroyed, its bindings
    and what it is doing; and no derived of a declarator of `i` is created. -/
structure Frame (i : Nat) (w w' : W V) : Prop where
  inst : ∀ I, w.insts i = some I → ∃ I', w'.insts i = some I' ∧ I'.alive = I.alive ∧ I'.binds = I.binds ∧ I'.cur = I.cur
  ders : ∀ j D', w'.ders j = some D' → D'.inst = i → ∃ D, w.ders j = some D ∧ D.inst = i ∧ D.idx = D'.idx

theorem Frame.refl (i : Nat) (w : W V) : Frame i w w := ⟨fun I h => ⟨I, h, rfl, rfl, rfl⟩, fun _ D h e => ⟨D, h, e, rfl⟩⟩

theorem Frame.trans {i : Nat} {w w' w'' : W V} (f : Frame i w w') (g : Frame i w' w'') : Frame i w w'' := by
  refine ⟨fun I h => ?_, fun j D h e => ?_⟩
  · obtain ⟨I1, a1, a2, a3, a4⟩ := f.inst I h
    obtain ⟨I2, b1, b2, b3, b4⟩ := g.inst I1 a1
    exact ⟨I2, b1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  · obtain ⟨D1, a1, a2, a3⟩ := g.ders j D h e
    obtain ⟨D2, b1, b2, b3⟩ := f.ders j D1 a1 a2
    exact ⟨D2, b1, b2, b3.trans a3⟩

theorem Frame.same {i : Nat} {w w' : W V} (hi : w'.insts = w.insts) (hd : w'.ders = w.ders) : Frame i w w' :=
  ⟨fun I h => ⟨I, by rw [hi]; exact h, rfl, rfl, rfl⟩, fun _ D h e => ⟨D, by rw [← hd]; exact h, e, rfl⟩⟩

theorem frame_upd {i i' : Nat} (hne : i' ≠ i) (w : W V) (f : Inst V → Inst V) : Frame i w (w.upd i' f) :=
  ⟨fun I h => ⟨I, by rw [upd_get, ite_eq_right (Ne.symm hne)]; exact h, rfl, rfl, rfl⟩, fun _ D h e => ⟨D, h, e, rfl⟩⟩

theorem go_frame {i i' : Nat} (hne : i' ≠ i) : ∀ (ds : List (Decl V)) (x : Nat) (w : W V), Frame i w (go i' x ds w)
  | [], _, w => frame_upd hne w _
  | .plain c :: ds, x, w => by
    have h1 : ∀ as, Frame i w (w.acts (.ini i' x) as) := fun as => .same rfl rfl
    unfold go
    simp only
    split
    · exact (h1 _).trans ((frame_upd hne _ _).trans (go_frame hne ds _ _))
    · exact (h1 _).trans (frame_upd hne _ _)
    · exact (h1 _).trans (frame_upd hne _ _)
  | .derived c :: ds, x, w => by
    unfold go
    split
    · exact frame_upd hne _ _
    · next o _ =>
      simp only
      have h1 : Frame i w ((w.acts (.der w.nd) (.begin :: (w.exec i' c).1)).newD
          (Der.after ⟨o, i', x, c, [], .ready, none⟩ [] (w.exec i' c))) := by
        refine ⟨fun I h => ⟨I, h, rfl, rfl, rfl⟩, fun j D h e => ?_⟩
        have h : (if j = w.nd then some (Der.after ⟨o, i', x, c, [], .ready, none⟩ [] (w.exec i' c)) else w.ders j) = some D := h
        by_cases q : j = w.nd
        · rw [ite_eq_left q] at h
          cases h
          rw [(der_after_eq _ _ _).2.1] at e
          exact absurd e hne
        · rw [ite_eq_right q] at h
          exact ⟨D, h, e, rfl⟩
      split
      · exact h1.trans ((frame_upd hne _ _).trans (go_frame hne ds _ _))
      · exact h1.trans (frame_upd hne _ _)
      · exact h1.trans (frame_upd hne _ _)

theorem cont_frame {i i' : Nat} (hne : i' ≠ i) (I : Inst V) (w : W V) : Frame i w (cont i' I w) := by
  unfold cont
  split
  · exact go_frame hne _ _ _
  · exact frame_upd hne _ _

theorem resume_frame {i i' : Nat} (hne : i' ≠ i) (w : W V) : Frame i w (resume i' w) := by
  have en : ∀ (w : W V) a, Frame i w (w.enter a) := fun _ _ => .same rfl rfl
  have ac : ∀ (w : W V) o as, Frame i w (w.acts o as) := fun _ _ _ => .same rfl rfl
  unfold resume
  split
  · exact .refl i w
  · next I _ =>
    split
    · next q k saved _ =>
      split
      · exact .refl i w
      · next v _ =>
        refine (en w saved).trans ((ac (w.enter saved) (.ini i' I.binds.length) (.got q v :: ((w.enter saved).exec i' (k v)).1)).trans (.trans ?_ (en _ none)))
        split
        · exact (frame_upd hne _ _).trans (cont_frame hne _ _)
        · exact frame_upd hne _ _
        · exact frame_upd hne _ _
    · next j saved _ =>
      split
      · exact .refl i w
      · exact (en w saved).trans ((frame_upd hne _ _).trans ((cont_frame hne _ _).trans (en _ none)))
    · exact .refl i w

theorem invalidate_frame (i : Nat) (w : W V) (p : Der V → Act V → Bool) : Frame i w (w.invalidate p) := by
  refine ⟨fun I h => ⟨I, h, rfl, rfl, rfl⟩, fun j D h e => ?_⟩
  obtain ⟨D0, h1, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := invalidate_get h
  · exact ⟨_, h1, e, rfl⟩
  · exact ⟨D0, h1, e, rfl⟩

theorem runD_frame (i : Nat) {w : W V} {j : Nat} {D : Der V} (hj : w.ders j = some D) (as : List (Act V)) (a : Act V)
    (c : Ini V) : Frame i w (runD j D as a c w) := by
  have h1 : ∀ r : List (Act V) × End V, Frame i w ((w.acts (.der j) (a :: r.1)).putD j (D.after as r)) := fun r => by
    refine ⟨fun I h => ⟨I, h, rfl, rfl, rfl⟩, fun j' D' h e => ?_⟩
    simp only [W.putD, W.acts] at h
    by_cases q : j' = j
    · rw [ite_eq_left q] at h
      cases h; subst q
      have hs := der_after_eq D as r
      exact ⟨D, hj, hs.2.1.symm.trans e, hs.2.2.2.symm⟩
    · rw [ite_eq_right q] at h
      exact ⟨D', h, e, rfl⟩
  unfold runD
  simp only
  split
  · split
    · exact h1 _
    · exact (h1 _).trans (.trans (w' := W.texts _ j _) ⟨fun I h => ⟨_, congrArg (Option.map _) h, rfl, rfl, rfl⟩, fun _ D h e => ⟨D, h, e, rfl⟩⟩
        (invalidate_frame i _ _))
  · exact h1 _

theorem resumeD_frame (i : Nat) (w : W V) (j : Nat) : Frame i w (resumeD j w) := by
  have en : ∀ (w : W V) a, Frame i w (w.enter a) := fun _ _ => .same rfl rfl
  unfold resumeD
  split
  · exact .refl i w
  · next D hj =>
    split
    · split
      · exact (runD_frame i hj _ _ _).trans (en _ _)
      · split
        · exact (runD_frame i hj _ _ _).trans (en _ _)
        · exact .refl i w
      · exact .refl i w
    · exact .refl i w

/-- The instance `i` is destroyed, and at most the declarators up to the number `n` have been evaluated or are being evaluated. -/
structure Dead (w : W V) (i n : Nat) : Prop where
  inst : ∃ I, w.insts i = some I ∧ I.alive = false ∧ (I.binds.length ≤ n ∨ (I.binds.length = n + 1 ∧ I.cur = .stop))
  ders : ∀ j D, w.ders j = some D → D.inst = i → D.idx ≤ n

theorem Dead.frame {w w' : W V} {i n : Nat} (h : Dead w i n) (f : Frame i w w') : Dead w' i n := by
  obtain ⟨I, h1, h2, h3⟩ := h.inst
  obtain ⟨I', k1, k2, k3, k4⟩ := f.inst I h1
  refine ⟨⟨I', k1, k2.trans h2, by rw [k3, k4]; exact h3⟩, fun j D hj e => ?_⟩
  obtain ⟨D0, m1, m2, m3⟩ := f.ders j D hj e
  rw [← m3]; exact h.ders j D0 m1 m2

theorem dead_resume {w : W V} {i n : Nat} (h : Dead w i n) : Dead (resume i w) i n := by
  obtain ⟨I, h1, h2, h3⟩ := h.inst
  unfold resume
  simp only [h1]
  have le : ∀ {c}, I.cur = c → c ≠ .stop → I.binds.length ≤ n := fun hc hs => h3.resolve_right fun q => hs (hc.symm.trans q.2)
  have bnd : ∀ (w' : W V) b v, w'.insts = w.insts → w'.ders = w.ders → I.binds.length ≤ n →
      Dead ((cont i I (w'.bindNext i b v)).enter none) i n := by
    intro w' b v hi hd hle
    refine ⟨⟨{ I with binds := I.binds ++ [b], dom := I.dom ++ [v], cur := .stop }, ?_, h2, ?_⟩, fun j D hj => h.ders j D ?_⟩
    · simp [cont, h2, W.enter, W.bindNext, upd_get, hi, h1]
    · simp only [List.length_append, List.length_singleton]
      rcases Nat.lt_or_ge I.binds.length n with q | q
      · exact .inl q
      · exact .inr ⟨by omega, by simp only⟩
    · rw [← hd]
      simpa [cont, h2, W.enter, W.bindNext, W.upd] using hj
  have cur : ∀ (w' : W V) c, w'.insts = w.insts → w'.ders = w.ders → I.binds.length ≤ n →
      Dead ((w'.upd i ({ · with cur := c })).enter none) i n := by
    intro w' c hi hd hle
    exact ⟨⟨{ I with cur := c }, by simp [W.enter, upd_get, hi, h1], h2, .inl hle⟩, fun j D hj => h.ders j D (by rw [← hd]; exact hj)⟩
  split
  · next q k saved hcur =>
    have hle := le hcur (by simp)
    split
    · exact h
    · split
      · exact bnd _ _ _ rfl rfl hle
      · exact cur _ _ rfl rfl hle
      · exact cur _ _ rfl rfl hle
  · next j saved hcur =>
    have hle := le hcur (by simp)
    split
    · exact h
    · exact bnd (w.enter saved) _ _ rfl rfl hle
  · exact h

theorem dead_step {w : W V} (inv : Inv none w) {i n : Nat} (h : Dead w i n) (e : Ev V) : Dead (step w e) i n := by
  obtain ⟨I, hI, ha, hb⟩ := h.inst
  cases e with
  | create ds m =>
    have hne : w.ni ≠ i := fun e => by rw [inv.ni i (Nat.le_of_eq e)] at hI; cases hI
    refine h.frame (.trans (w' := (w.newI ⟨ds, m, true, [], [], .fin⟩).enter (some w.ni))
      ⟨fun I h => ⟨I, by simp only [W.enter, W.newI]; rw [ite_eq_right (Ne.symm hne)]; exact h, rfl, rfl, rfl⟩, fun _ D h e => ⟨D, h, e, rfl⟩⟩
      ((go_frame hne ds 0 _).trans (.same rfl rfl)))
  | settle q v => simp only [step]; split <;> exact h.frame (.same rfl rfl)
  | resume i' =>
    by_cases q : i' = i
    · subst q; exact dead_resume h
    · exact h.frame (resume_frame q w)
  | resumeD j => exact h.frame (resumeD_frame i w j)
  | write s v =>
    simp only [step]
    split
    · exact h
    · exact h.frame (.trans (w' := { w with src := fun a => if a = s then v else w.src a }) (.same rfl rfl) (invalidate_frame i _ _))
  | destroy i' =>
    by_cases q : i' = i
    · subst q
      exact ⟨⟨{ I with alive := false }, by simp [step, upd_get, hI], rfl, hb⟩, h.ders⟩
    · exact h.frame (frame_upd q w _)
  | other a => exact h.frame (.same rfl rfl)

theorem dead_steps {src : Nat → V} {i n : Nat} : ∀ (es : List (Ev V)) {w : W V}, Reach src w → Dead w i n → Dead (steps w es) i n
  | [], _, _, h => h
  | e :: es, _, r, h => dead_steps es (r.step e) (dead_step (reach_inv r) h e)

/-- [decl.await.destroyed] When an instance of a fragment is destroyed, the declarators after the one that it is evaluating
    (number `I.binds.length`, which may be suspended) have not been evaluated, and never are, whatever happens later, also if
    the awaited promise is fulfilled: no initializer of them starts, and no derived of them is created. -/
theorem destroyed_stops {src : Nat → V} {w : W V} (h : Reach src w) {i : Nat} {I : Inst V} (hI : w.insts i = some I)
    (es : List (Ev V)) : let w' := steps (step w (.destroy i)) es
    (∀ x, I.binds.length < x → proj (.ini i x) w'.log = []) ∧
      ∀ j D, w'.ders j = some D → D.inst = i → D.idx ≤ I.binds.length := by
  have r := h.step (.destroy i)
  have d : Dead (step w (.destroy i)) i I.binds.length := by
    refine ⟨⟨{ I with alive := false }, by simp [step, upd_get, hI], rfl, .inl (Nat.le_refl _)⟩, fun j D hj e => ?_⟩
    obtain ⟨I', k1, _, k3⟩ := ((reach_inv h).ders j D hj).inst
    rw [e, hI] at k1; cases k1; exact k3
  have d := dead_steps es r d
  refine ⟨fun x hx => ?_, d.ders⟩
  obtain ⟨I', k1, _, k3⟩ := d.inst
  have ok := (reach_inv (Reach.steps es r)).insts i I' k1
  rcases Nat.lt_or_ge I'.binds.length x with q | q
  · exact ok.later x q
  · obtain ⟨k4, k5⟩ := k3.resolve_left (by omega)
    have hc := ok.cur (by simp)
    rw [k5] at hc
    rw [show x = I'.binds.length by omega]
    exact hc.2

end

end SvelteAsync.Pkg10TemplateTags12
