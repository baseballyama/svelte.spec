/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: a flush of a whole component, seen from a render
  tag at any depth.

  `flush_in_place` and `state_separate` are about the run of the effects of one fragment. Here the flush is
  the one of the component (`uF` of the root, the step of `Reach`), and the render tag is in any fragment.

  * `Stay h' ns x E N K`: like `Frag`, and with the values of the store `h'` every block and render tag around
    the fragment `N` shows the branch, item or snippet that it showed;
  * `flush_at`: a flush of the component runs the effects of such a fragment, and keeps it at its place;
  * `component_in_place` (render.args-reactive, snippet.params.reactive);
  * `component_separate` (snippet.render.instances): when state of one node is assigned, the fragment
    stays, and the other nodes are as they were.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06State

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} {O : Ops V}

/-- `Frag`, for a fragment that a flush to the store `h'` does not destroy: with the values of `h'`, every if
    block around it shows the same branch, every each block has an item at the same position, and every
    render tag evaluates its callee to the same snippet (sec-updatebranchslot). -/
inductive Stay (O : Ops V) (h' : Hp V) : List (Nd V) → In V → Env V → List (Nd V) → List (In V) → Prop
  | here {ns : List (Nd V)} {env : Env V} {own : List Nat} {ks : List (In V)} :
      Stay O h' ns (.fr env own ks) env ns ks
  | el {ns N : List (Nd V)} {env env0 E : Env V} {own : List Nat} {ks K : List (In V)} {j id : Nat}
      {tag tag' : String} {att : Option (Rd V V)} {acts acts' : List (String × Rd V V)} {kids : List (Nd V)}
      {a : Option (Nat × List (Sg V) × V)} {k : In V} : ns[j]? = some (.el tag att acts kids) →
      ks[j]? = some (.el id tag' a env0 acts' k) → Stay O h' kids k E N K →
      Stay O h' ns (.fr env own ks) E N K
  | ifb {ns N : List (Nd V)} {env E : Env V} {own : List Nat} {ks K : List (In V)} {j key : Nat}
      {t : Rd V V} {c a : List (Nd V)} {k : In V} {v : V} : ns[j]? = some (.ifb t c a) →
      ks[j]? = some (.blk key [k]) → (eval O h'.cells env t).2 = .ok v →
      key = (if O.truthy v then 1 else 0) → Stay O h' (if key = 1 then c else a) k E N K →
      Stay O h' ns (.fr env own ks) E N K
  | each {ns N : List (Nd V)} {env E : Env V} {own : List Nat} {ks K xs : List (In V)} {j key i : Nat}
      {coll : Rd V V} {ctx : String} {idx : Option String} {body : List (Nd V)} {k : In V} {v : V} :
      ns[j]? = some (.each coll ctx idx body) → ks[j]? = some (.blk key xs) → xs[i]? = some k →
      (eval O h'.cells env coll).2 = .ok v → i < (O.list v).length → Stay O h' body k E N K →
      Stay O h' ns (.fr env own ks) E N K
  | render {ns N : List (Nd V)} {env E : Env V} {own : List Nat} {ks K : List (In V)} {j i : Nat}
      {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {s : Sn V} {k : In V} {v : V} :
      ns[j]? = some (.render callee opt args) → ks[j]? = some (.blk (i + 1) [k]) →
      h'.snips[i]? = some s → (eval O h'.cells env callee).2 = .ok v → O.snip? v = some i →
      Stay O h' s.body k E N K → Stay O h' ns (.fr env own ks) E N K

theorem Stay.frag {h' : Hp V} {ns N : List (Nd V)} {x : In V} {E : Env V} {K : List (In V)}
    (hs : Stay O h' ns x E N K) : Frag h' ns x E N K := by
  induction hs with
  | here => exact .here
  | el h1 h2 _ ih => exact .el h1 h2 ih
  | ifb h1 h2 _ _ _ ih => exact .ifb h1 h2 ih
  | each h1 h2 h3 _ _ _ ih => exact .each h1 h2 (List.mem_of_getElem? h3) ih
  | render h1 h2 h3 _ _ _ ih => exact .render h1 h2 h3 ih

/-- A fragment stays when no state cell that is visible around it changes, except those that its own content
    created: no scope around it sees them (`Sep`). -/
theorem Frag.stay {h0 h' : Hp V} (hw : Wf h0) (hl : Later h0 h') {ns N : List (Nd V)} {x : In V}
    {E : Env V} {K : List (In V)} (hf : Frag h0 ns x E N K)
    (hc : ∀ c, c < h0.cells.length → c ∉ ownedL K → h'.cells[c]? = h0.cells[c]?) :
    ∀ {env : Env V}, ShF O h0 env ns x → Below h0 env → Sep x → Stay O h' ns x E N K := by
  have he : ∀ {env : Env V} {ks : List (In V)}, Below h0 env → (∀ c ∈ ownedL ks, c ∉ envCells env) →
      (ownedL K).Sublist (ownedL ks) → ∀ e : Rd V V, eval O h'.cells env e = eval O h0.cells env e :=
    fun hb hs hk e => eval_congr O (fun c hm => hc c (hb c hm) (fun h => hs c (hk.subset h) hm)) e
  have single : ∀ {k : In V} {key : Nat}, owned (.blk key [k]) = owned k := by
    intro k key; simp [owned, ownedL]
  induction hf with
  | here => intro env hs _ _; cases hs; exact .here
  | el h1 h2 h3 ih =>
    intro env hs hb hp
    cases hs with
    | mk h4 h5 =>
      cases h5.get h1 h2 with
      | el _ h6 => exact .el h1 h2 (ih hc he h6 (h4.below hb)
        (show Sep (In.el _ _ _ _ _ _) from hp.2.mem (List.mem_of_getElem? h2)))
  | @ifb _ _ _ _ _ _ _ _ _ t c a k h1 h2 h3 ih =>
    intro env hs hb hp
    cases hs with
    | mk h4 h5 =>
      have h6 := h5.get h1 h2
      have hk : (ownedL _).Sublist (ownedL _) := (frag_sub h3).2.trans
        (single ▸ ownedL_get (List.mem_of_getElem? h2))
      generalize hx : In.blk _ [k] = y at h6
      cases h6 with
      | @ifb _ _ _ _ v k' h7 h8 =>
        injection hx with h9 h10
        cases h10
        refine .ifb h1 h2 (by rw [he (h4.below hb) hp.1 hk]; exact h7) h9 (ih hc he ?_ (h4.below hb)
          (hp.2.mem (List.mem_of_getElem? h2)).1)
        rw [h9]; cases hv : O.truthy v <;> simpa [hv] using h8
  | each h1 h2 h3 h4 ih =>
    intro env hs hb hp
    cases hs with
    | mk h5 h6 =>
      have hk : (ownedL _).Sublist (ownedL _) := (frag_sub h4).2.trans
        ((ownedL_get h3).trans (ownedL_get (List.mem_of_getElem? h2)))
      cases h6.get h1 h2 with
      | @each _ _ _ _ _ v _ h7 h8 =>
        obtain ⟨i, h9⟩ := List.getElem?_of_mem h3
        have len : ∀ {es : List (Env V)} {ns : List (Nd V)} {xs : List (In V)}, ShFs O h0 es ns xs →
            es.length = xs.length := by
          intro es ns xs h
          induction xs generalizing es with
          | nil => cases h; rfl
          | cons x xs ih => cases h with | cons _ h => simp [ih h]
        have h10 := len h8
        have h11 := (List.getElem?_eq_some_iff.mp h9).1
        obtain ⟨e, h12, h13⟩ := h8.mem h3
        refine .each h1 h2 h9 (by rw [he (h5.below hb) hp.1 hk]; exact h7)
          (by simp [itemEnvs] at h10; omega) (ih hc he h13 (below_items (h5.below hb) e h12)
            (SepL.mem (show SepL _ from hp.2.mem (List.mem_of_getElem? h2)) h3))
  | @render _ _ _ _ _ _ _ _ i callee opt args s k h1 h2 h3 h4 ih =>
    intro env hs hb hp
    cases hs with
    | mk h5 h6 =>
      have hk : (ownedL _).Sublist (ownedL _) := (frag_sub h4).2.trans
        (single ▸ ownedL_get (List.mem_of_getElem? h2))
      cases h6.get h1 h2 with
      | render h7 h8 =>
        obtain ⟨h9, v, h10, h11⟩ := target_some h7
        rw [h3] at h9; cases h9
        exact .render h1 h2 (hl.snip h3) (by rw [he (h5.below hb) hp.1 hk]; exact h10) h11
          (ih hc he h8 (below_param hw (h5.below hb) h3 _) (hp.2.mem (List.mem_of_getElem? h2)).1)

/-! ## The parts of a flush -/

/-- No effect in `l` runs in the step from `st` to `st'`. -/
def Quiet (st st' : St V) (l : List Nat) : Prop :=
  st.next ≤ st'.next ∧ ∃ evs, st'.log = st.log ++ evs ∧ ∀ ev ∈ evs, ev.id ∉ l

theorem Quiet.refl (st : St V) (l : List Nat) : Quiet st st l :=
  ⟨Nat.le_refl _, [], by simp, fun _ h => by cases h⟩

theorem Quiet.trans {a b c : St V} {l : List Nat} (h : Quiet a b l) (h' : Quiet b c l) : Quiet a c l := by
  obtain ⟨h1, e1, h2, h3⟩ := h
  obtain ⟨h4, e2, h5, h6⟩ := h'
  exact ⟨Nat.le_trans h1 h4, e1 ++ e2, by rw [h5, h2, List.append_assoc], fun ev hm =>
    (List.mem_append.mp hm).elim (h3 ev) (h6 ev)⟩

theorem Quiet.sub {a b : St V} {l m : List Nat} (h : Quiet a b l) (hs : ∀ i ∈ m, i ∈ l) : Quiet a b m := by
  obtain ⟨h1, e1, h2, h3⟩ := h
  exact ⟨h1, e1, h2, fun ev hm h => h3 ev hm (hs _ h)⟩

theorem Runs.quiet {a b : St V} {old l : List Nat} (h : Runs a b old) (hd : ∀ i ∈ old, i ∉ l)
    (hl : ∀ i ∈ l, i < a.next) : Quiet a b l := by
  obtain ⟨h1, e1, h2, h3⟩ := h
  refine ⟨h1, e1, h2, fun ev hm hm' => ?_⟩
  rcases h3 ev hm with h | h
  · exact hd _ h hm'
  · have := hl _ hm'; omega

/-- In a step from `st` to `st'` of an instance that showed the store `h0`, the effects of a part of it with
    the scope `env` run from `s1` to `s2`; before and after, no effect in `l` runs. -/
structure Mid (h0 : Hp V) (st s1 s2 st' : St V) (env : Env V) (l : List Nat) : Prop where
  later : Later h0 s1.toHp
  wf : Wf s1.toHp
  below : Below s1.toHp env
  ext1 : Ext st.toHp s1.toHp
  ext2 : Ext s2.toHp st'.toHp
  quiet1 : Quiet st s1 l
  quiet2 : Quiet s2 st' l

theorem Mid.comp {h0 : Hp V} {st s1 s2 t1 t2 st' : St V} {env E : Env V} {l m : List Nat}
    (h : Mid h0 st s1 s2 st' env l) (h' : Mid h0 s1 t1 t2 s2 E m) (hs : ∀ i ∈ m, i ∈ l) :
    Mid h0 st t1 t2 st' E m :=
  ⟨h'.later, h'.wf, h'.below, h.ext1.trans h'.ext1, h'.ext2.trans h.ext2,
    (h.quiet1.sub hs).trans h'.quiet1, h'.quiet2.trans (h.quiet2.sub hs)⟩

section
variable [DecidableEq V]

/-- The run of one node of a fragment in a flush of the fragment. -/
theorem uL_at (n : Nat) (h0 : Hp V) : ∀ {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)}
    {st st' : St V}, ShL O h0 env ns xs → Later h0 st.toHp → Wf st.toHp → Below st.toHp env →
    Used st.next (idsL xs) → uL O n env ns xs st = .ok (xs', st') → ∀ {j : Nat} {nd : Nd V} {x : In V},
    ns[j]? = some nd → xs[j]? = some x → ∃ m s1 s2 x', uN O m env nd x s1 = .ok (x', s2) ∧
      xs'[j]? = some x' ∧ Used s1.next (ids x) ∧ Mid h0 st s1 s2 st' env (ids x) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp only [uL] at h; cases h
  | succ n ih =>
    intro env ns xs xs' st st' hs hl hw hb hu h j nd x hj hx
    cases hs with
    | nil => simp at hj
    | @cons _ _ _ x0 xs0 h1 h2 =>
      simp only [uL] at h
      obtain ⟨⟨y, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
      obtain ⟨⟨ys, st2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
      cases SvelteRender.E.pure_ok h
      obtain ⟨a1, a2, a3⟩ := (update_shows n h0).2.1 _ _ _ _ _ _ h1 hl hw hb h3
      have r1 := (update_events n).2.1 _ _ _ _ _ _ h3
      have hu : Used st.next (ids x0 ++ idsL xs0) := hu
      have hd := (List.nodup_append.mp hu.1).2.2
      cases j with
      | zero =>
        simp at hj hx; subst hj; subst hx
        refine ⟨n, st, st1, y, h3, rfl, hu.left, hl, hw, hb, .refl _,
          ((update_shows n h0).1 _ _ _ _ _ _ h2 (hl.ext a2) a3 (hb.ext a2) h4).2.1, .refl _ _, ?_⟩
        exact ((update_events n).1 _ _ _ _ _ _ h4).quiet (fun i hi hi' => hd i hi' i hi rfl)
          (fun i hi => Nat.lt_of_lt_of_le (hu.left.2 i hi) r1.1)
      | succ j =>
        simp at hj hx
        obtain ⟨m, s1, s2, x', b1, b2, b3, b4⟩ := ih h2 (hl.ext a2) a3 (hb.ext a2) (hu.right.mono r1.1) h4 hj hx
        have hsub := (idsL_get (List.mem_of_getElem? hx)).subset
        exact ⟨m, s1, s2, x', b1, by simpa using b2, b3, b4.later, b4.wf, b4.below, a2.trans b4.ext1, b4.ext2,
          (r1.quiet (fun i hi hi' => hd i hi i (hsub hi') rfl)
            (fun i hi => hu.right.2 i (hsub hi))).trans b4.quiet1, b4.quiet2⟩

/-- The run of one item of an each block in a flush of the items. -/
theorem uFs_at (n : Nat) (h0 : Hp V) : ∀ {envs envs' : List (Env V)} {ns : List (Nd V)} {xs xs' : List (In V)}
    {st st' : St V}, ShFs O h0 envs ns xs → Agree envs envs' → Later h0 st.toHp → Wf st.toHp →
    (∀ e ∈ envs', Below st.toHp e) → Used st.next (idsL xs) → uFs O n envs' ns xs st = .ok (xs', st') →
    ∀ {i : Nat} {x : In V}, xs[i]? = some x → i < envs'.length → ∃ m s1 s2 x' e,
      uF O m ns x s1 = .ok (x', s2) ∧ xs'[i]? = some x' ∧ ShF O h0 e ns x ∧ Used s1.next (ids x) ∧
      Mid h0 st s1 s2 st' e (ids x) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp only [uFs] at h; cases h
  | succ n ih =>
    intro envs envs' ns xs xs' st st' hs ha hl hw hb hu h i x hx hi
    cases hs with
    | nil => simp at hx
    | @cons _ _ _ x0 xs0 h1 h2 =>
      cases envs' with
      | nil => simp at hi
      | cons e es =>
        simp only [uFs] at h
        obtain ⟨rfl, ha⟩ := ha
        obtain ⟨⟨y, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ys, st2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        have hb0 := hb _ (.head _)
        have hb1 := fun e hm => hb e (.tail _ hm)
        obtain ⟨a1, a2, a3⟩ := (update_shows n h0).2.2.1 _ _ _ _ _ _ h1 hl hw hb0 h3
        have r1 := (update_events n).2.2.1 _ _ _ _ _ h3
        have hu : Used st.next (ids x0 ++ idsL xs0) := hu
        have hd := (List.nodup_append.mp hu.1).2.2
        cases i with
        | zero =>
          simp at hx; subst hx
          refine ⟨n, st, st1, y, _, h3, rfl, h1, hu.left, hl, hw, hb0, .refl _,
            ((update_shows n h0).2.2.2.1 _ _ _ _ _ _ _ h2 ha (hl.ext a2) a3
              (fun e hm => (hb1 e hm).ext a2) h4).2.1, .refl _ _, ?_⟩
          exact ((update_events n).2.2.2.1 _ _ _ _ _ _ h4).quiet (fun i hi hi' => hd i hi' i hi rfl)
            (fun i hi => Nat.lt_of_lt_of_le (hu.left.2 i hi) r1.1)
        | succ i =>
          simp at hx hi
          obtain ⟨m, s1, s2, x', e', b1, b2, b0, b3, b4⟩ := ih h2 ha (hl.ext a2) a3
            (fun e hm => (hb1 e hm).ext a2) (hu.right.mono r1.1) h4 hx hi
          have hsub := (idsL_get (List.mem_of_getElem? hx)).subset
          exact ⟨m, s1, s2, x', e', b1, by simpa using b2, b0, b3, b4.later, b4.wf, b4.below, a2.trans b4.ext1,
            b4.ext2, (r1.quiet (fun i hi hi' => hd i hi i (hsub hi') rfl)
              (fun i hi => hu.right.2 i (hsub hi))).trans b4.quiet1, b4.quiet2⟩

/-- UpdateBranchSlot with the same key runs the effects of the fragment that the slot shows. -/
theorem uSlot_same {n key : Nat} {k x' : In V} {env : Env V} {ns : List (Nd V)} {st st' : St V}
    (h : uSlot O n key [k] key env ns st = .ok (x', st')) :
    ∃ m k', uF O m ns k st = .ok (k', st') ∧ x' = .blk key [k'] := by
  cases n with
  | zero => simp only [uSlot] at h; cases h
  | succ n =>
    simp only [uSlot, ite_true] at h
    obtain ⟨⟨k', st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact ⟨n, k', h1, rfl⟩

/-- **A flush of a component, seen from a fragment at any depth** (sec-flush, sec-updatebranchslot): when every
    block and render tag around the fragment shows after the flush what it showed, the flush runs the
    effects of the fragment (`uL`) in a store in which all assignments have been made, and the fragment
    stays at its place with its scope. Before and after this run, no effect of the fragment runs. -/
theorem flush_at {h0 h' : Hp V} {ns N : List (Nd V)} {x : In V} {E : Env V} {K : List (In V)}
    (hs : Stay O h' ns x E N K) : ∀ {n : Nat} {env : Env V} {st st' : St V} {x' : In V}, ShF O h0 env ns x →
    Later h0 st.toHp → Wf st.toHp → Below st.toHp env → Used st.next (ids x) →
    uF O n ns x st = .ok (x', st') → Ext st'.toHp h' →
    ∃ m s1 s2 K', uL O m E N K s1 = .ok (K', s2) ∧ ShL O h0 E N K ∧ Stay O h' ns x' E N K' ∧
      Used s1.next (idsL K) ∧ Mid h0 st s1 s2 st' E (idsL K) := by
  have single : ∀ {k : In V} {key : Nat}, ids (.blk key [k]) = ids k := by
    intro k key; simp [ids, idsL]
  -- the step into the node number `j` of the fragment
  have into : ∀ {ns : List (Nd V)} {n : Nat} {env env1 : Env V} {own : List Nat} {ks : List (In V)}
      {st st' : St V} {x' : In V}, ShF O h0 env ns (.fr env1 own ks) → Later h0 st.toHp → Wf st.toHp →
      Below st.toHp env → Used st.next (ids (.fr env1 own ks)) →
      uF O n ns (.fr env1 own ks) st = .ok (x', st') → Ext st'.toHp h' → ∀ {j : Nat} {nd : Nd V} {y : In V},
      ns[j]? = some nd → ks[j]? = some y → ∃ m s1 s2 y' ks', uN O m env1 nd y s1 = .ok (y', s2) ∧
        x' = .fr env1 own ks' ∧ ks'[j]? = some y' ∧ ShN O h0 env1 nd y ∧ Used s1.next (ids y) ∧
        Mid h0 st s1 s2 st' env1 (ids y) ∧
        ∀ e : Rd V V, eval O s1.cells env1 e = eval O h'.cells env1 e := by
    intro ns n env env1 own ks st st' x' hs hl hw hb hu h he j nd y hj hy
    cases hs with
    | mk h1 h2 =>
      cases n with
      | zero => simp only [uF] at h; cases h
      | succ n =>
        simp only [uF] at h
        obtain ⟨⟨ks', st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        obtain ⟨m, s1, s2, y', b1, b2, b3, b4⟩ := uL_at n h0 h2 hl hw ((hl.opened h1).below hb) hu h3 hj hy
        have b5 := (update_shows m h0).2.1 _ _ _ _ _ _ (h2.get hj hy) b4.later b4.wf b4.below b1
        exact ⟨m, s1, s2, y', ks', b1, rfl, b2, h2.get hj hy, b3, b4, fun e =>
          (((b5.2.1.trans b4.ext2).trans he).eval b4.below e).symm⟩
  induction hs with
  | here =>
    intro n env st st' x' hs hl hw hb hu h _
    cases hs with
    | mk h1 h2 =>
      cases n with
      | zero => simp only [uF] at h; cases h
      | succ n =>
        simp only [uF] at h
        obtain ⟨⟨ks', st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact ⟨n, st, _, ks', h3, h2, .here, hu, hl, hw, (hl.opened h1).below hb, .refl _, .refl _,
          .refl _ _, .refl _ _⟩
  | @el _ _ _ _ _ _ _ K _ id _ _ _ _ _ _ a k h1 h2 h3 ih =>
    intro n env st st' x' hs hl hw hb hu h he
    obtain ⟨m, s1, s2, y', ks', b1, rfl, b2, b3, b4, b5, _⟩ := into hs hl hw hb hu h he h1 h2
    have hsub := (frag_sub h3.frag).1.subset
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨⟨a', t1⟩, c1, b1⟩ := SvelteRender.E.bind_ok b1
      obtain ⟨⟨k', t2⟩, c2, b1⟩ := SvelteRender.E.bind_ok b1
      cases SvelteRender.E.pure_ok b1
      cases b3 with
      | el d1 d2 =>
        obtain ⟨c3, _⟩ := reattach_spec d1 c1
        have c4 := reattach_runs c1
        rw [ids_el] at b4
        have hk := b4.right
        have hd := (List.nodup_append.mp hk.1).2.2
        obtain ⟨m', u1, u2, K', e1, e2, e3, e4, e5⟩ := ih d2 (c3 ▸ b5.later) (c3 ▸ b5.wf) (c3 ▸ b5.below)
          (hk.right.mono c4.1) c2 (b5.ext2.trans he)
        refine ⟨m', u1, u2, K', e1, e2, .el h1 b2 e3, e4, ?_⟩
        have hq : Quiet s1 t1 (idsL K) := c4.quiet (fun i hi hi' => hd i hi i (hsub hi') rfl)
          (fun i hi => hk.right.2 i (hsub hi))
        refine b5.comp ⟨e5.later, e5.wf, e5.below, ?_, e5.ext2, hq.trans e5.quiet1, e5.quiet2⟩ ?_
        · have := e5.ext1; rw [c3] at this; exact this
        · intro i hi; rw [ids_el]; simp [hsub hi]
  | @ifb _ _ env1 _ _ _ K _ key t c a k v h1 h2 h3 h4 h5 ih =>
    intro n env st st' x' hs hl hw hb hu h he
    obtain ⟨m, s1, s2, y', ks', b1, rfl, b2, b3, b4, b5, b6⟩ := into hs hl hw hb hu h he h1 h2
    have hsub := (frag_sub h5.frag).1.subset
    rw [single] at b4
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨v', c1, b1⟩ := SvelteRender.E.bind_ok b1
      have c1 := lift_ok c1
      rw [b6, h3] at c1; cases c1
      rw [← h4] at b1
      obtain ⟨m', k', c2, rfl⟩ := uSlot_same b1
      have hk : ShF O h0 env1 (if O.truthy v then c else a) k := by
        generalize hx : In.blk _ [k] = y at b3
        cases b3 with
        | @ifb _ _ _ _ v0 k' h7 h8 =>
          injection hx with h9 h10
          cases h10
          rw [h4] at h9
          have : O.truthy v0 = O.truthy v := by
            cases e1 : O.truthy v0 <;> cases e2 : O.truthy v <;> simp [e1, e2] at h9 ⊢
          rw [← this]; exact h8
      have hbr : (if key = 1 then c else a) = (if O.truthy v then c else a) := by
        rw [h4]; cases O.truthy v <;> simp
      rw [hbr] at ih
      obtain ⟨m', u1, u2, K', e1, e2, e3, e4, e5⟩ := ih hk b5.later b5.wf b5.below b4 c2 (b5.ext2.trans he)
      exact ⟨m', u1, u2, K', e1, e2, .ifb h1 b2 h3 h4 (hbr ▸ e3), e4, b5.comp e5 (fun i hi => by
        rw [single]; exact hsub hi)⟩
  | @each _ _ _ _ _ _ K xs _ key i coll ctx idx body k v h1 h2 h3 h4 h5 h6 ih =>
    intro n env st st' x' hs hl hw hb hu h he
    obtain ⟨m, s1, s2, y', ks', b1, rfl, b2, b3, b4, b5, b6⟩ := into hs hl hw hb hu h he h1 h2
    have hsub := (frag_sub h6.frag).1.subset
    have hmem := (idsL_get (List.mem_of_getElem? h3)).subset
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨v', c1, b1⟩ := SvelteRender.E.bind_ok b1
      have c1 := lift_ok c1
      rw [b6, h4] at c1; cases c1
      obtain ⟨⟨xs', t2⟩, c2, b1⟩ := SvelteRender.E.bind_ok b1
      cases SvelteRender.E.pure_ok b1
      cases b3 with
      | each d1 d2 =>
        obtain ⟨m', t1, t3, k', e, f1, f2, f3, f4, f5⟩ := uFs_at m h0 d2 (agree_items _ _) b5.later b5.wf
          (below_items b5.below) b4 c2 h3 (by simpa [itemEnvs] using h5)
        obtain ⟨m', u1, u2, K', e1, e2, e3, e4, e5⟩ := ih f3 f5.later f5.wf f5.below f4 f1
          (f5.ext2.trans (b5.ext2.trans he))
        exact ⟨m', u1, u2, K', e1, e2, .each h1 b2 f2 h4 h5 e3, e4, b5.comp (f5.comp e5 (fun _ => (hsub ·)))
          (fun i hi => hmem (hsub hi))⟩
  | @render _ _ _ _ _ _ K _ i callee opt args s k v h1 h2 h3 h4 h5 h6 ih =>
    intro n env st st' x' hs hl hw hb hu h he
    obtain ⟨m, s1, s2, y', ks', b1, rfl, b2, b3, b4, b5, b6⟩ := into hs hl hw hb hu h he h1 h2
    have hsub := (frag_sub h6.frag).1.subset
    have hext := ((update_shows m h0).2.1 _ _ _ _ _ _ b3 b5.later b5.wf b5.below b1).2.1
    rw [single] at b4
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨r, c1, b1⟩ := SvelteRender.E.bind_ok b1
      cases r with
      | none =>
        obtain ⟨v', d1, d2, _⟩ := target_none c1
        rw [b6, h4] at d1; cases d1
        rw [h5] at d2; cases d2
      | some r =>
        obtain ⟨i', s'⟩ := r
        obtain ⟨d0, v', d1, d2⟩ := target_some c1
        rw [b6, h4] at d1; cases d1
        rw [h5] at d2; cases d2
        have d3 := ((hext.trans b5.ext2).trans he).snip d0
        rw [h3] at d3; cases d3
        obtain ⟨m', k', c2, rfl⟩ := uSlot_same b1
        cases b3 with
        | render g1 g2 =>
          have g3 := b5.later.snip (target_some g1).1
          rw [d0] at g3; cases g3
          obtain ⟨m', u1, u2, K', e1, e2, e3, e4, e5⟩ := ih g2 b5.later b5.wf (below_param b5.wf b5.below d0 _)
            b4 c2 (b5.ext2.trans he)
          have e5 : Mid h0 s1 u1 u2 s2 _ _ := e5
          exact ⟨m', u1, u2, K', e1, e2, .render h1 b2 h3 h4 h5 e3, e4, b5.comp e5 (fun i hi => by
            rw [single]; exact hsub hi)⟩

/-! ## The requirements for a flush of the component -/

/-- What `reach_shows` and `reach_distinct` say about the instance before a flush, after the assignments. -/
theorem reach_ready {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In V} {st : St V} (hr : Reach O env ns st0 x st) (ws : List (Nat × V)) :
    ShF O st.toHp env ns x ∧ Later st.toHp (st.write ws).toHp ∧ Wf (st.write ws).toHp ∧
      Below (st.write ws).toHp env ∧ Used (st.write ws).next (ids x) := by
  obtain ⟨h1, h2, h3⟩ := reach_shows hw0 hb0 hr
  exact ⟨h1, write_later _ ws, write_wf h2 ws, fun c hc => by rw [write_length]; exact h3 c hc,
    (reach_distinct hr).1⟩

/-- **[render.args-reactive], [snippet.params.reactive]** for the component: an event handler assigns any
    values to any state cells and the component is flushed. A render tag, at any depth, of which every block
    around it shows what it showed (`Stay`), and whose callee still evaluates to the snippet `i`, has the
    same instance of the body at the same place: the same scope, state cells, DOM nodes and effects
    (`fixedL`), which shows the present values of the arguments (`ShF`). -/
theorem component_in_place {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x x' : In V} {st st' : St V} (hr : Reach O env ns st0 x st)
    {ws : List (Nat × V)} {n : Nat} (hu : uF O n ns x (st.write ws) = .ok (x', st'))
    {E : Env V} {N : List (Nd V)} {K : List (In V)} (hs : Stay O st'.toHp ns x E N K)
    {j : Nat} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)}
    (hj : N[j]? = some (.render callee opt args)) {i : Nat} {e : Env V} {own : List Nat} {ks : List (In V)}
    (hk : K[j]? = some (.blk (i + 1) [.fr e own ks])) {v : V}
    (hv : (eval O st'.cells E callee).2 = .ok v) (hi : O.snip? v = some i) :
    ∃ s K' ks', st'.snips[i]? = some s ∧ Frag st'.toHp ns x' E N K' ∧
      K'[j]? = some (.blk (i + 1) [.fr e own ks']) ∧ fixedL ks' = fixedL ks ∧ fixedL K' = fixedL K ∧
      ShF O st'.toHp (paramScope O E s.params args s.env) s.body (.fr e own ks') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reach_ready hw0 hb0 hr ws
  obtain ⟨m, s1, s2, K', a1, a2, a3, _, a4⟩ := flush_at hs h1 h2 h3 h4 h5 hu (.refl _)
  obtain ⟨_, b1, b2⟩ := (update_shows m _).1 _ _ _ _ _ _ a2 a4.later a4.wf a4.below a1
  have b3 := a4.below.ext b1
  rw [a4.ext2.eval b3] at hv
  obtain ⟨s, ks', c1, c2, c3, c4⟩ := flush_in_place a2 a4.later a4.wf a4.below a1 hj hk hv hi
  exact ⟨s, K', ks', a4.ext2.snip c1, a3.frag, c2, c3, (update_fixed m).1 _ _ _ _ _ _ a1,
    c4.ext a4.ext2 b2 (below_param b2 b3 c1 _)⟩

/-- **[snippet.render.instances]** for the component, independent state and effects: `x` and `y` are two
    different nodes, for example two render tags that show the same snippet, of a fragment at any depth. An
    event handler assigns any values to state cells that declaration tags created in `x`, and the component
    is flushed. Then the fragment is still at its place, `y` is as it was, no effect of `y` ran in the
    flush, and the state of `y` has the values that it had. No hypothesis says that the blocks around
    the fragment stay: they cannot see the state of `x`. (`hc`: see `state_separate`.) -/
theorem component_separate {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {r r' : In V} {st st' : St V} (hr : Reach O env ns st0 r st)
    {E : Env V} {N : List (Nd V)} {K : List (In V)} (hf : Frag st.toHp ns r E N K) {i j : Nat} {x y : In V}
    (hij : i ≠ j) (hx : K[i]? = some x) (hy : K[j]? = some y) {ws : List (Nat × V)}
    (hws : ∀ w ∈ ws, w.1 ∈ owned x)
    (hc : ∀ w ∈ ws, ∀ i ∈ shown y, ∀ s, st.snips[i]? = some s → w.1 ∉ envCells s.env)
    {n : Nat} (hu : uF O n ns r (st.write ws) = .ok (r', st')) :
    ∃ K', Frag st'.toHp ns r' E N K' ∧ K'[j]? = some y ∧
      (∃ evs, st'.log = st.log ++ evs ∧ ∀ ev ∈ evs, ev.id ∉ ids y) ∧
      ∀ c ∈ owned y, st'.cells[c]? = st.cells[c]? := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reach_ready hw0 hb0 hr ws
  obtain ⟨_, hw, hb⟩ := reach_shows hw0 hb0 hr
  have hxK := (ownedL_get (List.mem_of_getElem? hx)).subset
  obtain ⟨_, e1, _⟩ := (update_shows n _).2.2.1 _ _ _ _ _ _ h1 h2 h3 h4 hu
  have cell : ∀ c, c < st.cells.length → (∀ w ∈ ws, w.1 ≠ c) → st'.cells[c]? = st.cells[c]? :=
    fun c hc hw => by rw [← e1.cell (by rw [write_length]; exact hc), write_get st ws hw]
  have hl' : Later st.toHp st'.toHp := h2.ext e1
  have hs : Stay O st'.toHp ns r E N K := hf.stay hw hl' (fun c hc hn => cell c hc (fun w hw e =>
    hn (e ▸ hxK (hws w hw)))) h1 hb (reach_sep hw0 hb0 hr)
  obtain ⟨m, s1, s2, K', a1, a2, a3, a5, a4⟩ := flush_at hs h1 h2 h3 h4 h5 hu (.refl _)
  obtain ⟨_, _, h6⟩ := instances_separate hr
  obtain ⟨_, h7⟩ := h6 hf hij hx hy
  obtain ⟨h4', h5'⟩ := frag_shows hw hf h1 hb
  have h9 := (reach_distinct hr).2
  have hyO := (ownedL_get (List.mem_of_getElem? hy)).trans (frag_sub hf).2
  have hyK := (idsL_get (List.mem_of_getElem? hy)).subset
  have h12 := frag_sep hf (reach_sep hw0 hb0 hr)
  have hlt : j < N.length := by rw [h4'.length]; exact (List.getElem?_eq_some_iff.mp hy).1
  have hN := h4'.get (List.getElem?_eq_getElem hlt) hy
  have hsee : ∀ c ∈ envCells E ++ vis y, c < st.cells.length ∧ ∀ w ∈ ws, w.1 ≠ c := by
    intro c hm
    have hs : Source st.toHp E (owned y) (shown y) c :=
      (List.mem_append.mp hm).elim .inl (visN hN c)
    rcases hs with hs | hs | ⟨i, hi, s, hs, hs'⟩
    · exact ⟨h5' c hs, fun w hw e => h12 _ (hxK (hws w hw)) (e ▸ hs)⟩
    · exact ⟨h9.2 c (hyO.subset hs), fun w hw e => h7 _ (hws w hw) (e ▸ hs)⟩
    · exact ⟨hw s (List.mem_of_getElem? hs) c hs', fun w hw e => hc w hw i hi s hs (e ▸ hs')⟩
  obtain ⟨b1, e2, b2, b3⟩ := uL_unaffected st.toHp y m a2 a4.later a4.wf a4.below a5.1
    (fun i hi => a5.2 i (hyK hi)) hy (fun c hm => by
      obtain ⟨c1, c2⟩ := hsee c hm
      have c3 : c < (st.write ws).cells.length := by rw [write_length]; exact c1
      exact ⟨Nat.lt_of_lt_of_le c3 a4.ext1.le, by rw [← a4.ext1.cell c3, write_get st ws c2]⟩) a1
  refine ⟨K', a3.frag, b1, ?_, fun c hm => cell c (h9.2 c (hyO.subset hm)) (fun w hw e =>
    h7 _ (hws w hw) (e ▸ hm))⟩
  obtain ⟨_, q1, q2, q3⟩ := a4.quiet1
  obtain ⟨_, p1, p2, p3⟩ := a4.quiet2
  refine ⟨q1 ++ (e2 ++ p1), ?_, fun ev hm hm' => ?_⟩
  · rw [p2, b2, q2]; simp only [St.write, List.append_assoc]
  · rcases List.mem_append.mp hm with hm | hm
    · exact q3 ev hm (hyK hm')
    · rcases List.mem_append.mp hm with hm | hm
      · exact b3 ev hm hm'
      · exact p3 ev hm (hyK hm')

end

/-! ## Expressions of const tags and declaration tags before a snippet block -/

theorem declare_append : ∀ (pre post : List (Nd V)) (env : Env V) (σ : List V) (r : Env V × List V),
    declare O env (pre ++ post) σ = .ok r → ∃ env1 σ1, declare O env pre σ = .ok (env1, σ1) ∧
      declare O env1 post σ1 = .ok r
  | [], _, env, σ, _, h => ⟨env, σ, rfl, h⟩
  | nd :: pre, post, env, σ, r, h => by
    cases nd with
    | state x e =>
      simp only [List.cons_append, declare] at h ⊢
      split at h
      · rename_i v hv
        exact declare_append pre post _ _ r h
      · cases h
    | _ => simp only [List.cons_append, declare] at h ⊢; exact declare_append pre post _ _ r h

/-- **[snippet.scope.hoisting]** for the expressions of const tags and declaration tags: in every new instance
    of a fragment with a snippet block of `x` at any position, the expression `e` of a const tag or of a
    declaration tag `y` at any other position, so also before the block, is evaluated in a scope `env1` in
    which `x` reads as the snippet of the block, the same one as in the rest of the fragment. A const tag
    reads as the present value of `e` in `env1`; the state cell of a declaration tag gets the value that
    `e` has in `env1`. -/
theorem init_reads_snippet {env env' : Env V} {ns pre post : List (Nd V)} {nd : Nd V} {h h' : Hp V}
    {own : List Nat} (ho : openF O env ns h = .ok (env', own, h')) (hs : ns = pre ++ nd :: post)
    (hn : (snipNames ns).Nodup) {x : String} {ps : List (Param V)} {b : List (Nd V)}
    (hx : .snippet x ps b ∈ ns) (hd : x ∉ declNames ns) {y : String} (hy : y ∉ declNames post) :
    ∃ i env1, h'.snips[i]? = some ⟨ps, b, env'⟩ ∧ (∀ σ, envLook O σ env' x = ([], .ok (O.ofSnip i))) ∧
      (∀ σ, envLook O σ env1 x = ([], .ok (O.ofSnip i))) ∧
      (∀ e, nd = .const y e → ∀ σ, (envLook O σ env' y).2 = (eval O σ env1 e).2) ∧
      ∀ e, nd = .state y e → ∃ c v σ1, c ∈ own ∧ (eval O σ1 env1 e).2 = .ok v ∧ h'.cells[c]? = some v ∧
        ∀ σ, envLook O σ env' y = ([.ok ((σ[c]?).getD O.undef)], .ok ((σ[c]?).getD O.undef)) := by
  have hsp := openF_spec O ho
  obtain ⟨i, h1, h2⟩ := snippet_read O hsp.1 hn hx hd
  have ho' := ho
  unfold openF at ho'
  obtain ⟨⟨e1, σ1⟩, h3, h4⟩ := SvelteRender.E.bind_ok ho'
  have h4 := SvelteRender.E.pure_ok h4
  simp only [Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl, rfl⟩ := h4
  have h3' := h3
  rw [hs] at h3
  obtain ⟨env1, σ2, h5, h6⟩ := declare_append _ _ _ _ _ h3
  have hdp : ∀ a b : List (Nd V), declNames (a ++ b) = declNames a ++ declNames b := by
    intro a b
    induction a with
    | nil => rfl
    | cons nd a ih => cases nd <;> simp [declNames, ih]
  obtain ⟨⟨ds, d1, d2⟩, ⟨vs, d3⟩, _⟩ := declare_spec O _ _ _ _ _ h5
  obtain ⟨⟨ds', d4, d5⟩, _, _⟩ := declare_spec O _ _ _ _ _ h3'
  have hpre : x ∉ declNames pre := fun hm => hd (by rw [hs, hdp]; simp [hm])
  refine ⟨i, env1, h2, h1, fun σ => ?_, fun e he σ => ?_, fun e he => ?_⟩
  · have g1 := h1 σ
    rw [d4, look_append O _ _ _ (by rw [d5]; exact hd)] at g1
    rw [d1, look_append O _ _ _ (by rw [d2]; exact hpre), ← hs]
    exact g1
  · subst he
    simp only [declare] at h6
    obtain ⟨⟨ds2, g1, g2⟩, _, _⟩ := declare_spec O _ _ _ _ _ h6
    rw [g1, look_append O _ _ _ (by rw [g2]; exact hy)]
    simp [envLook, bndVal, eval]
  · subst he
    simp only [declare] at h6
    split at h6
    · rename_i v hv
      obtain ⟨⟨ds2, g1, g2⟩, ⟨vs2, g3⟩, _⟩ := declare_spec O _ _ _ _ _ h6
      have l1 : σ2.length = h.cells.length + vs.length := by simp [d3]
      have l2 : σ1.length = σ2.length + 1 + vs2.length := by simp [g3]; omega
      refine ⟨σ2.length, v, σ2, ?_, hv, ?_, fun σ => ?_⟩
      · rw [List.mem_range']; exact ⟨vs.length, by omega, by omega⟩
      · simp [g3]
      · rw [g1, look_append O _ _ _ (by rw [g2]; exact hy)]
        simp [envLook, bndVal]
    · cases h6

end SvelteRender.Pkg10TemplateTags06
