/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: the requirements about `hydrate`
  (sec-hydrate, sec-hydrateroot, sec-hydration-mismatch).

  The three failures after which `hydrate` mounts the component are: no server output among the
  children of the target (`findStart` gives none), a hydration mismatch, and a user exception. Each
  is a value of `Failed`; `Failed.srv_*` say when a target with a server output has one.

  * `recovered` (api.hydrate.no-output, api.hydrate.mismatch-recover, api.hydrate.user-exception,
    api.hydrate.recover-cleanup, api.hydrate.recover-intro): what is left after the recovery;
  * `recovered_throws`: when the mount throws too;
  * `not_recovered` (the requirements `*-no-recover`);
  * `svelte_error` (api.hydrate.svelte-error);
  * `mismatch_warning`, `no_mismatch_warning` (hydrate.mismatch.warning);
  * `trailing`, `ssr_trailing` (hydrate.mismatch.trailing), the second for `SvelteSSR.hydrate`, over
    the core language of `SvelteRender`;
  * `settle_mismatch` and its companions (api.hydrate.mismatch-async).
-/
import SvelteSSR.Pkg18SsrHydration04Claim

namespace SvelteSSR.Pkg18SsrHydration04

set_option autoImplicit false

/-! ## The children of the target -/

theorem okL_iff {lo hi : Nat} : ∀ (ts : List DT), okL lo hi ts ↔ ∀ t ∈ ts, okT lo hi t
  | [] => by simp [okL]
  | t :: ts => by simp [okL, okL_iff ts]

/-- What is read of a well-formed document is a tree of its nodes. -/
theorem snap_ok {st : St} (hg : Good st) : ∀ (f lo i : Nat), lo < i → i < st.len → okT lo st.len (snap st f i)
  | 0, lo, i, h1, h2 => by simp only [snap, okT]; exact ⟨h1, h2⟩
  | f + 1, lo, i, h1, h2 => by
    simp only [snap]
    split <;> simp only [okT]
    · exact ⟨h1, h2⟩
    · refine ⟨h1, h2, (okL_iff _).mpr fun t ht => ?_⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
      exact snap_ok hg f i n (hg.kids i n hn).1 (hg.kids i n hn).2
    all_goals exact ⟨h1, h2⟩

theorem snap_id (st : St) (f i : Nat) : (snap st f i).id = i := by
  cases f with
  | zero => rfl
  | succ f => simp only [snap]; split <;> rfl

theorem children_ok {st : St} (hg : Good st) (p : Nat) : okL p st.len (children st p) :=
  (okL_iff _).mpr fun t ht => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
    exact snap_ok hg _ p n (hg.kids p n hn).1 (hg.kids p n hn).2

mutual
/-- The document has the tree at its node. -/
def Lays (st : St) : DT → Prop
  | .text i s => st.kind i = .text s
  | .el i tag ks => st.kind i = .el tag ∧ st.kids i = ks.map DT.id ∧ LaysL st ks
  | .start i b => st.kind i = .start b
  | .stop i => st.kind i = .stop
  | .other i => st.kind i = .other
/-- The document has the trees. -/
def LaysL (st : St) : List DT → Prop
  | [] => True
  | t :: ts => Lays st t ∧ LaysL st ts
end

mutual
theorem snap_lays {st : St} (hg : Good st) : ∀ (t : DT) (f : Nat), Lays st t → t.id < st.len →
    st.len ≤ t.id + f → snap st f t.id = t
  | t, 0, _, h1, h2 => absurd h1 (by omega)
  | .text i s, f + 1, h, _, _ | .start i b, f + 1, h, _, _ | .stop i, f + 1, h, _, _
  | .other i, f + 1, h, _, _ => by simp only [Lays] at h; simp [snap, DT.id, h]
  | .el i tag ks, f + 1, h, h1, h2 => by
    simp only [Lays] at h
    simp only [DT.id] at h1 h2
    simp only [snap, DT.id, h.1, h.2.1]
    rw [snapL_lays hg ks f i h.2.2 (fun t ht => ?_) h2]
    exact hg.kids i t.id (by rw [h.2.1]; exact List.mem_map_of_mem ht)
theorem snapL_lays {st : St} (hg : Good st) : ∀ (ts : List DT) (f lo : Nat), LaysL st ts →
    (∀ t ∈ ts, lo < t.id ∧ t.id < st.len) → st.len ≤ lo + (f + 1) → (ts.map DT.id).map (snap st f) = ts
  | [], _, _, _, _, _ => rfl
  | t :: ts, f, lo, h, hl, hf => by
    simp only [LaysL] at h
    have h1 := hl t (by simp)
    simp only [List.map_cons]
    rw [snap_lays hg t f h.1 h1.2 (by omega), snapL_lays hg ts f lo h.2 (fun t ht => hl t (by simp [ht])) hf]
end

/-- **`children` reads the document**: when the children of `p` are the trees `S`, it gives `S`. -/
theorem children_lays {st : St} (hg : Good st) (p : Nat) (S : List DT) (h : LaysL st S)
    (hk : st.kids p = S.map DT.id) : children st p = S := by
  unfold children
  rw [hk]
  exact snapL_lays hg S st.len p h
    (fun t ht => hg.kids p t.id (by rw [hk]; exact List.mem_map_of_mem ht)) (by omega)

theorem findStart_ok {lo hi : Nat} : ∀ (l S : List DT), findStart l = some S → okL lo hi l → okL lo hi S
  | [], _, h, _ => by simp [findStart] at h
  | t :: l, S, h, ho => by
    simp only [okL] at ho
    have hrec : findStart l = some S → okL lo hi S := fun h => findStart_ok l S h ho.2
    cases t with
    | start i b =>
      cases b with
      | zero => simp only [findStart, Option.some.injEq] at h; subst h; exact ho.2
      | succ b => exact hrec (by simpa [findStart] using h)
    | text _ _ | el _ _ _ | stop _ | other _ => exact hrec (by simpa [findStart] using h)

theorem findStart_append : ∀ (pre : List DT) (i : Nat) (r : List DT), findStart pre = none →
    findStart (pre ++ .start i 0 :: r) = some r
  | [], i, r, _ => by simp [findStart]
  | t :: pre, i, r, h => by
    have hrec : findStart pre = none → findStart (pre ++ .start i 0 :: r) = some r := findStart_append pre i r
    cases t with
    | start j b =>
      cases b with
      | zero => simp [findStart] at h
      | succ b => simp only [List.cons_append, findStart] at h ⊢; exact hrec h
    | text _ _ | el _ _ _ | stop _ | other _ => simp only [List.cons_append, findStart] at h ⊢; exact hrec h

/-! ## HydrateRoot -/

theorem hydrateRoot_step (m : Mode) (p : Nat) (a : List Tm) (S : List DT) (st : St) (hg : Good st)
    (hp : p < st.len) (hS : okL p st.len S) :
    Step st.nextE (deepL S) st.root (hydrateRoot m p a S st).1 := by
  have h := (instL_step a ⟨p, st.nextE, none, m.intro, m.dev, none⟩ (some S) st.root (good_root hg)
    (by simp [St.root]) hp (by simp) hS).1
  unfold hydrateRoot
  rcases hr : instL ⟨p, st.nextE, none, m.intro, m.dev, none⟩ a (some S) st.root with ⟨b, _ | c⟩ <;> rw [hr] at h
  · exact h
  · simp only [R.next]
    split
    · exact h
    · exact mism_step h

theorem hydrateRoot_warn (m : Mode) (p : Nat) (a : List Tm) (S : List DT) (st : St) :
    Warn m.dev st (hydrateRoot m p a S st) := by
  unfold hydrateRoot
  refine Warn.next (Warn.from (instL_warn a ⟨p, st.nextE, none, m.intro, m.dev, none⟩ _ _) rfl) fun c => ?_
  split
  · exact .same rfl rfl
  · exact .mism (html_nil _) (by simp)

/-! ## The failures -/

/-- The mode of the hydration: `intro` defaults to false (api.hydrate.recover-intro). -/
def modeOf (dev : Bool) (intro : Option Bool) : Mode := ⟨intro.getD false, dev⟩

/-- The failures of a hydration after which `hydrate` recovers or throws `hydration_failed`. -/
inductive Failed (dev : Bool) (intro : Option Bool) (p : Nat) (a : List Tm) (st : St) : Prop where
  /-- The target has no server output as children (api.hydrate.no-output). -/
  | noOutput (h : findStart (children st p) = none)
  /-- A hydration mismatch (sec-hydration-mismatch). -/
  | mismatch (S : List DT) (h : findStart (children st p) = some S)
      (hr : (hydrateRoot (modeOf dev intro) p a S st).2 = .error .mismatch)
  /-- A user exception that no boundary handles. -/
  | user (S : List DT) (v : String) (h : findStart (children st p) = some S)
      (hr : (hydrateRoot (modeOf dev intro) p a S st).2 = .error (.exc (.user v)))

/-- After a failure, `hydrate` is `recover` in a state `st1` in which nothing of the failed attempt is
    left: the lists are those before the call, no node that it created is in the document, and no
    children of a node were added. -/
theorem hydrate_failed {dev : Bool} {intro : Option Bool} {p : Nat} {a : List Tm} {st : St}
    (rec : Option Bool) (b : List Tm) (hg : Good st) (hp : p < st.len) (h : Failed dev intro p a st) :
    ∃ st1, hydrate dev intro rec p a b st = recover (modeOf dev intro) rec p b st1 ∧ Good st1 ∧
      st1.lists = st.lists ∧ st1.cells = st.cells ∧ st.len ≤ st1.len ∧
      (∀ q n, n ∈ st1.kids q → n ∈ st.kids q) ∧
      ∃ w, Html dev w ∧ (st1.warns = st.warns ++ w ∨ st1.warns = st.warns ++ w ++ [hm]) := by
  have key : ∀ S, findStart (children st p) = some S →
      let st1 := (hydrateRoot (modeOf dev intro) p a S st).1.destroy st.nextE
      Good st1 ∧ st1.lists = st.lists ∧ st1.cells = st.cells ∧ st.len ≤ st1.len ∧
      (∀ q n, n ∈ st1.kids q → n ∈ st.kids q) ∧
      ∃ w, Html dev w ∧ (st1.warns = st.warns ++ w ∨ st1.warns = st.warns ++ w ++ [hm]) := by
    intro S hS
    have hstep := hydrateRoot_step (modeOf dev intro) p a S st hg hp (findStart_ok _ _ hS (children_ok hg p))
    have hd := destroyed_step st.nextE hg hstep
    obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := destroy_step hg hstep
    refine ⟨hd.good, by simp only [St.lists, d1, d2, d3, d4, d5, d6], hd.cells, hd.len, fun q n hn => ?_, ?_⟩
    · rcases hd.fresh q n hn with h | ⟨h, o, ho⟩
      · exact h
      · rw [d2] at ho; have := (hg.own _ ho).2; simp only at this; omega
    · obtain ⟨w, hw, he⟩ := hydrateRoot_warn (modeOf dev intro) p a S st
      refine ⟨w, hw, ?_⟩
      revert he
      rcases hydrateRoot (modeOf dev intro) p a S st with ⟨st', (_ | _) | _⟩ <;> intro he
      · exact .inr he
      · exact .inl (he.trans (List.append_nil _))
      · exact .inl (he.trans (List.append_nil _))
  cases h with
  | noOutput h =>
    refine ⟨st, by simp only [hydrate, h, modeOf], hg, rfl, rfl, Nat.le_refl _, fun _ _ h => h, [], html_nil _,
      .inl (by simp)⟩
  | mismatch S h hr =>
    refine ⟨_, ?_, key S h⟩
    simp only [hydrate, h, modeOf] at hr ⊢
    rcases hx : hydrateRoot ⟨intro.getD false, dev⟩ p a S st with ⟨st', o⟩
    rw [hx] at hr; simp only at hr; subst hr; rfl
  | user S v h hr =>
    refine ⟨_, ?_, key S h⟩
    simp only [hydrate, h, modeOf] at hr ⊢
    rcases hx : hydrateRoot ⟨intro.getD false, dev⟩ p a S st with ⟨st', o⟩
    rw [hx] at hr; simp only at hr; subst hr; rfl

/-! ## The recovery -/

/-- Removing the first child again and again leaves none, and changes nothing else than removing
    nodes. -/
theorem clear_spec (p : Nat) : ∀ (n : Nat) (st : St), (st.kids p).length ≤ n → Good st →
    (clear p n st).kids p = [] ∧ Good (clear p n st) ∧ (clear p n st).lists = st.lists ∧
      (clear p n st).cells = st.cells ∧ (clear p n st).len = st.len ∧ (clear p n st).nextE = st.nextE ∧
      (clear p n st).warns = st.warns ∧ (clear p n st).log = st.log ∧
      ∀ q m, m ∈ (clear p n st).kids q → m ∈ st.kids q
  | 0, st, h, hg => by
    have : st.kids p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    exact ⟨this, hg, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  | n + 1, st, h, hg => by
    simp only [clear]
    split
    · rename_i hk; exact ⟨hk, hg, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
    · rename_i k l hk
      have hlen : ((st.detach [k]).kids p).length ≤ n := by
        rw [hk] at h
        simp only [St.detach, hk, List.length_cons] at h ⊢
        have : ((k :: l).filter fun n => !([k] : List Nat).contains n) = l.filter fun n => !([k] : List Nat).contains n := by
          simp
        rw [this]
        exact Nat.le_trans (List.length_filter_le _ _) (by omega)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := clear_spec p n (st.detach [k]) hlen (good_detach _ hg)
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun q m hm => (List.mem_filter.mp (h9 q m hm)).1⟩

/-- **The recovery is a mount in the emptied target**: after each of the three failures, unless
    `recover` is false, `hydrate` is `mount` with the same option `intro` (false when it is absent)
    in a state in which the target has no children and which has the lists before the call. -/
theorem recovers {dev : Bool} {intro rec : Option Bool} {p : Nat} {a : List Tm} {st : St} (b : List Tm)
    (hg : Good st) (hp : p < st.len) (h : Failed dev intro p a st) (hr : rec ≠ some false) :
    ∃ st1, hydrate dev intro rec p a b st = mount (modeOf dev intro) p none b st1 ∧ Good st1 ∧
      st1.kids p = [] ∧ st1.lists = st.lists ∧ st1.cells = st.cells ∧ st.len ≤ st1.len ∧
      (∀ q n, n ∈ st1.kids q → n ∈ st.kids q) := by
  obtain ⟨st0, h1, h2, h3, h4, h5, h6, -⟩ := hydrate_failed rec b hg hp h
  obtain ⟨c1, c2, c3, c4, c5, -, -, -, c9⟩ := clear_spec p (st0.kids p).length st0 (Nat.le_refl _) h2
  refine ⟨_, by rw [h1]; simp only [recover, hr, ite_false], c2, c1, c3.trans h3, c4.trans h4, by omega,
    fun q n hn => h6 q n (c9 q n hn)⟩

/-- The tags of the elements whose intro plays when intros are enabled, for the content of a new block
    or not: a global one always, a local one unless its block is new (transition.intro.local). -/
def introOf : Q → Option String
  | .intro tag => some tag
  | .user _ => none

mutual
/-- The elements of a template with an intro that plays at a mount with `intro: true`. -/
def introTags : Bool → Tm → List String
  | blk, .el tag tr kids =>
    (match tr with
      | some g => if g || !blk then [tag] else []
      | none => []) ++ introTagsL blk kids
  | _, .block _ kids => introTagsL true kids
  | blk, .comp kids => introTagsL blk kids
  | blk, .bound kids _ => if (evL kids).2 = none then introTagsL blk kids else []
  | _, .text _ | _, .html _ | _, .wait _ _ | _, .on _ _ _ | _, .eff _ | _, .say _ | _, .throws _ | _, .keys _ => []
/-- `introTags` of each node. -/
def introTagsL : Bool → List Tm → List String
  | _, [] => []
  | blk, t :: ts => introTags blk t ++ introTagsL blk ts
end

/-- The innermost scoping block of the content of a new block, or of the root. -/
def innerOf (blk : Bool) : Option Bool := if blk then some false else none

mutual
theorem qT_intros (intro : Bool) : ∀ (t : Tm) (blk : Bool),
    (qT intro (innerOf blk) t).filterMap introOf = if intro then introTags blk t else []
  | .el tag tr kids, blk => by
    have h1 : (introQ intro (innerOf blk) tag tr).filterMap introOf =
        if intro then (match tr with
          | some g => if g || !blk then [tag] else []
          | none => []) else [] := by
      cases tr with
      | none => simp [introQ]
      | some g => cases intro <;> cases blk <;> cases g <;> rfl
    simp only [qT, introTags, List.filterMap_append, h1, qL_intros intro kids blk]
    cases intro <;> simp
  | .block b kids, blk => by simp only [qT, introTags]; exact qL_intros intro kids true
  | .comp kids, blk => by simp only [qT, introTags]; exact qL_intros intro kids blk
  | .bound kids f, blk => by
    simp only [qT, introTags]
    split
    · exact qL_intros intro kids blk
    · simp
  | .eff h, blk => by simp [qT, introTags, introOf]
  | .text _, blk | .html _, blk | .wait _ _, blk | .on _ _ _, blk | .say _, blk | .throws _, blk
  | .keys _, blk => by simp [qT, introTags]
/-- The intros among what the next flush runs. -/
theorem qL_intros (intro : Bool) : ∀ (ts : List Tm) (blk : Bool),
    (qL intro (innerOf blk) ts).filterMap introOf = if intro then introTagsL blk ts else []
  | [], blk => by simp [qL, introTagsL]
  | t :: ts, blk => by
    simp only [qL, introTagsL, List.filterMap_append, qT_intros intro t blk, qL_intros intro ts blk]
    cases intro <;> simp
end

/-- The handlers that an event runs, among the listeners `l`. -/
def handlers (g : Glob) (type : String) (l : List (Glob × String × String)) : List String :=
  (l.filter fun x => x.1 == g && x.2.1 == type).map (·.2.2)

theorem dispatch_eq (g : Glob) (type : String) (st : St) :
    dispatch g type st = handlers g type (st.lis.map (·.2)) := by
  simp only [dispatch, handlers, List.filter_map, List.map_map]; rfl

theorem handlers_append (g : Glob) (type : String) (a b : List (Glob × String × String)) :
    handlers g type (a ++ b) = handlers g type a ++ handlers g type b := by simp [handlers]

/-- **The recovery** (api.hydrate.no-output, api.hydrate.mismatch-recover,
    api.hydrate.user-exception, api.hydrate.recover-cleanup, api.hydrate.recover-intro): after each
    of the three failures, unless `recover` is false, and when the component can be mounted, for
    every state, target and component:

    * `hydrate` returns the exports object (the root container `r`) of the mounted instance;
    * the children of the target are nodes `N` that did not exist, so every old child was removed,
      nodes before and after the server output included, and they show the component;
    * an event on the window, the document or the body runs the handlers registered before the
      call, and then those of the component, each as often as the component adds it;
    * the next flush runs the callbacks and intros that waited before the call and those of the
      component: its intros play only when `intro` is true;
    * an update runs, besides the text effects that existed, one for each text of the component
      that reads the variable. -/
theorem recovered {dev : Bool} {intro rec : Option Bool} {p : Nat} {a : List Tm} {st : St} (b : List Tm)
    (hg : Good st) (hp : p < st.len) (h : Failed dev intro p a st) (hr : rec ≠ some false)
    (hb : (evL b).2 = none) :
    ∃ st' r N, hydrate dev intro rec p a b st = (st', .ok r) ∧
      st'.kids p = N ∧ (∀ n ∈ N, st.len ≤ n) ∧ ShownL st' (trL b) N ∧
      (∀ g type, dispatch g type st' = dispatch g type st ++ handlers g type (lisL b)) ∧
      (flush st').2 = st.queue.map (·.2) ++ qL (intro.getD false) none b ∧
      (qL (intro.getD false) none b).filterMap introOf = (if intro = some true then introTagsL false b else []) ∧
      (∀ c, evals c st' = evals c st + (cellsL b).count c) ∧
      st'.tasks.map (fun o => (o.2.first, o.2.again)) =
        st.tasks.map (fun o => (o.2.first, o.2.again)) ++ waitsL b := by
  obtain ⟨st1, h1, h2, h3, h4, h5, h6, h7⟩ := recovers b hg hp h hr
  obtain ⟨m1, N, m2⟩ := mount_ok (modeOf dev intro) p none b st1 h2 (by omega) (by simp) hb
  simp only [St.lists, Prod.mk.injEq] at h4
  obtain ⟨-, -, l3, l4, l5, l6⟩ := h4
  refine ⟨(mount (modeOf dev intro) p none b st1).1, st1.nextE, N, ?_, ?_, ?_, m2.shown, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, ← m1]
  · rw [m2.place, h3]; simp [insN]
  · intro n hn; have := m2.new n hn; omega
  · intro g type; rw [dispatch_eq, dispatch_eq, m2.lis, l4, handlers_append]
  · have := m2.queue; rw [l5] at this; exact this
  · have := qL_intros (intro.getD false) b false
    simp only [innerOf, Bool.false_eq_true, ite_false] at this
    rw [this]; rcases intro with _ | _ | _ <;> simp
  · intro c
    have hc : ∀ s : St, evals c s = (s.binds.map (·.2.2)).count c := by
      intro s
      simp only [evals, List.count, List.countP_map, ← List.countP_eq_length_filter]; rfl
    rw [hc, hc, m2.binds, l3, List.count_append]
  · have := m2.tasks; rw [l6] at this; exact this

/-- **A recovery whose mount throws** (api.hydrate.user-exception): `hydrate` throws the exception of
    the mount; the target is empty and nothing of either attempt is left. -/
theorem recovered_throws {dev : Bool} {intro rec : Option Bool} {p : Nat} {a : List Tm} {st : St} (b : List Tm)
    (hg : Good st) (hp : p < st.len) (h : Failed dev intro p a st) (hr : rec ≠ some false) {e : Exc}
    (hb : (evL b).2 = some e) :
    ∃ st', hydrate dev intro rec p a b st = (st', .error e) ∧ st'.kids p = [] ∧ st'.lists = st.lists := by
  obtain ⟨st1, h1, h2, h3, h4, h5, h6, h7⟩ := recovers b hg hp h hr
  obtain ⟨m1, m2⟩ := mount_throw (modeOf dev intro) p none b st1 e h2 (by omega) (by simp) hb
  have m3 := (mount_throw_cleanup (modeOf dev intro) p none b st1 e h2 (by omega) (by simp) hb).1
  exact ⟨(mount (modeOf dev intro) p none b st1).1, by rw [h1, ← m1], ((m2 p (by omega)).1).trans h3,
    m3.trans h4⟩

/-- **Without recovery** (api.hydrate.no-output-no-recover, api.hydrate.mismatch-no-recover,
    api.hydrate.user-exception-no-recover): after each of the three failures, `hydrate` with
    `recover: false` throws `hydration_failed`; the component is not mounted: no node, listener,
    callback, intro, text effect or waiting content was added. -/
theorem not_recovered {dev : Bool} {intro : Option Bool} {p : Nat} {a : List Tm} {st : St} (b : List Tm)
    (hg : Good st) (hp : p < st.len) (h : Failed dev intro p a st) :
    ∃ st', hydrate dev intro (some false) p a b st = (st', .error (.svelte "hydration_failed")) ∧
      st'.lists = st.lists ∧ ∀ q n, n ∈ st'.kids q → n ∈ st.kids q := by
  obtain ⟨st1, h1, h2, h3, h4, h5, h6, -⟩ := hydrate_failed (some false) b hg hp h
  exact ⟨st1, by rw [h1]; simp [recover], h3, h6⟩

/-- **A Svelte runtime error** (api.hydrate.svelte-error): when the hydration ends with one that no
    boundary handled, `hydrate` throws it for every value of `recover`; the component `b` is not
    mounted: the outcome does not depend on `b`, what was logged is what the attempt logged, and
    no node, listener, callback, text effect or waiting content was added. -/
theorem svelte_error (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List Tm) (st : St)
    (hg : Good st) (hp : p < st.len) (S : List DT) (code : String) (hS : findStart (children st p) = some S)
    (hr : (hydrateRoot (modeOf dev intro) p a S st).2 = .error (.exc (.svelte code))) :
    ∃ st', hydrate dev intro rec p a b st = (st', .error (.svelte code)) ∧ st'.lists = st.lists ∧
      (∀ q n, n ∈ st'.kids q → n ∈ st.kids q) ∧ st'.log = (hydrateRoot (modeOf dev intro) p a S st).1.log := by
  have hstep := hydrateRoot_step (modeOf dev intro) p a S st hg hp (findStart_ok _ _ hS (children_ok hg p))
  have hd := destroyed_step st.nextE hg hstep
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := destroy_step hg hstep
  refine ⟨(hydrateRoot (modeOf dev intro) p a S st).1.destroy st.nextE, ?_,
    by simp only [St.lists, d1, d2, d3, d4, d5, d6], fun q n hn => ?_, rfl⟩
  · simp only [hydrate, hS, modeOf] at hr ⊢
    rcases hx : hydrateRoot ⟨intro.getD false, dev⟩ p a S st with ⟨st', o⟩
    rw [hx] at hr; simp only at hr; subst hr; rfl
  · rcases hd.fresh q n hn with h | ⟨h, o, ho⟩
    · exact h
    · rw [d2] at ho; have := (hg.own _ ho).2; simp only at this; omega

/-! ## The warning -/

theorem recover_warns (m : Mode) (rec : Option Bool) (p : Nat) (b : List Tm) (st : St) (hg : Good st) :
    (recover m rec p b st).1.warns = st.warns := by
  simp only [recover]
  split
  · rfl
  · rw [(mount_log _ _ _ _ _).2]
    exact (clear_spec p _ st (Nat.le_refl _) hg).2.2.2.2.2.2.1

/-- **The warning of a mismatch** (hydrate.mismatch.warning): in both modes, when the hydration fails
    because of a mismatch, `hydrate` continues with step 7 (`recover`) in a state in which
    `hydration_mismatch` was already emitted, after the warnings of the attempt that are not about
    a mismatch (`hydration_html_changed`, in development mode only); and it is emitted once: the
    rest of `hydrate` adds no warning. -/
theorem mismatch_warning (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List Tm) (st : St)
    (hg : Good st) (hp : p < st.len) (S : List DT) (hS : findStart (children st p) = some S)
    (hr : (hydrateRoot (modeOf dev intro) p a S st).2 = .error .mismatch) :
    ∃ st1 w, hydrate dev intro rec p a b st = recover (modeOf dev intro) rec p b st1 ∧ Html dev w ∧
      st1.warns = st.warns ++ w ++ ["hydration_mismatch"] ∧
      (hydrate dev intro rec p a b st).1.warns = st.warns ++ w ++ ["hydration_mismatch"] := by
  have hd := destroyed_step st.nextE hg
    (hydrateRoot_step (modeOf dev intro) p a S st hg hp (findStart_ok _ _ hS (children_ok hg p)))
  obtain ⟨w, hw, he⟩ := hydrateRoot_warn (modeOf dev intro) p a S st
  rw [hr] at he
  have e : hydrate dev intro rec p a b st = recover (modeOf dev intro) rec p b
      ((hydrateRoot (modeOf dev intro) p a S st).1.destroy st.nextE) := by
    simp only [hydrate, hS, modeOf] at hr ⊢
    rcases hx : hydrateRoot ⟨intro.getD false, dev⟩ p a S st with ⟨st', o⟩
    rw [hx] at hr; simp only at hr; subst hr; rfl
  exact ⟨_, w, e, hw, he, by rw [e, recover_warns _ _ _ _ _ hd.good]; exact he⟩

/-- Without a mismatch, `hydrate` does not emit `hydration_mismatch` (hydrate.mismatch.warning,
    sec-hydrate step 3). -/
theorem no_mismatch_warning (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List Tm) (st : St)
    (hg : Good st) (hp : p < st.len)
    (h : ∀ S, findStart (children st p) = some S →
      (hydrateRoot (modeOf dev intro) p a S st).2 ≠ .error .mismatch) :
    ∃ w, Html dev w ∧ (hydrate dev intro rec p a b st).1.warns = st.warns ++ w := by
  cases hS : findStart (children st p) with
  | none => exact ⟨[], html_nil _, by simp only [hydrate, hS]; rw [recover_warns _ _ _ _ _ hg]; simp⟩
  | some S =>
    have hd := destroyed_step st.nextE hg
      (hydrateRoot_step (modeOf dev intro) p a S st hg hp (findStart_ok _ _ hS (children_ok hg p)))
    obtain ⟨w, hw, he⟩ := hydrateRoot_warn (modeOf dev intro) p a S st
    have hr := h S hS
    refine ⟨w, hw, ?_⟩
    simp only [hydrate, hS]
    simp only [modeOf] at hr he hd
    rcases hx : hydrateRoot ⟨intro.getD false, dev⟩ p a S st with ⟨st', o⟩
    rw [hx] at hr he hd
    rcases o with (_ | _ | _) | _
    · exact absurd rfl hr
    · simp only [recover_warns _ _ _ _ _ hd.good]; exact he.trans (List.append_nil _)
    · exact he.trans (List.append_nil _)
    · exact he.trans (List.append_nil _)

/-! ## Targets with a server output -/

/-- The children of the target are a server output of the component `a` between the start marker of the
    root and `extra`, which its end marker follows, with other nodes around it. `takes`: `content` is a
    server output of `a`, and when a text follows it, it is not one that belongs to the content
    (`trailing_total`). -/
structure Output (p : Nat) (a : List Tm) (extra : List DT) (st : St) where
  pre : List DT
  start : Nat
  content : List DT
  stop : Nat
  post : List DT
  lays : LaysL st (pre ++ .start start 0 :: (content ++ (extra ++ .stop stop :: post)))
  kids : st.kids p = (pre ++ .start start 0 :: (content ++ (extra ++ .stop stop :: post))).map DT.id
  none_before : findStart pre = none
  takes : takesL a content (extra ++ .stop stop :: post)

theorem Output.find {p : Nat} {a : List Tm} {extra : List DT} {st : St} (o : Output p a extra st) (hg : Good st) :
    findStart (children st p) = some (o.content ++ (extra ++ .stop o.stop :: o.post)) := by
  rw [children_lays hg p _ o.lays o.kids]; exact findStart_append _ _ _ o.none_before

/-- The outcome of HydrateRoot over a server output: the first exception of the evaluation in the
    browser that no boundary handles; otherwise a mismatch when nodes follow the content, and a
    success when none does. -/
theorem hydrateRoot_srv (m : Mode) {p : Nat} {a : List Tm} {extra : List DT} {st : St} (o : Output p a extra st)
    (he : ∀ j r, extra ≠ .stop j :: r) :
    (hydrateRoot m p a (o.content ++ (extra ++ .stop o.stop :: o.post)) st).2 =
      (match (evL a).2 with
        | some e => .error (.exc e)
        | none => if extra = [] then .ok (some (.stop o.stop :: o.post)) else .error .mismatch) ∧
    (hydrateRoot m p a (o.content ++ (extra ++ .stop o.stop :: o.post)) st).1.log = st.log ++ (evL a).1 := by
  have h := instL_takes a ⟨p, st.nextE, none, m.intro, m.dev, none⟩ o.content (extra ++ .stop o.stop :: o.post)
    st.root o.takes
  unfold hydrateRoot
  rcases hr : instL ⟨p, st.nextE, none, m.intro, m.dev, none⟩ a
    (some (o.content ++ (extra ++ .stop o.stop :: o.post))) st.root with ⟨b, r⟩
  rw [hr] at h
  obtain ⟨h1, h2⟩ := h
  simp only [outcome] at h1
  cases hev : (evL a).2 with
  | some e => rw [hev] at h1; simp only at h1; subst h1; exact ⟨rfl, h2⟩
  | none =>
    rw [hev] at h1; simp only at h1; subst h1
    cases extra with
    | nil => exact ⟨rfl, h2⟩
    | cons t ts =>
      cases t with
      | stop j => exact absurd rfl (he j ts)
      | _ => exact ⟨rfl, h2⟩

/-- **Trailing nodes** (hydrate.mismatch.trailing): when nodes follow the content of the root inside the
    server output, whatever they are (a marker that ends a block would be the end marker of the
    root), and the component does not throw, the hydration fails with a mismatch. So `recovered`,
    `not_recovered` and `mismatch_warning` apply. -/
theorem trailing (dev : Bool) (intro : Option Bool) {p : Nat} {a : List Tm} {extra : List DT} {st : St}
    (hg : Good st) (o : Output p a extra st) (hne : extra ≠ []) (he : ∀ j r, extra ≠ .stop j :: r)
    (ha : (evL a).2 = none) :
    ∃ S, findStart (children st p) = some S ∧
      (hydrateRoot (modeOf dev intro) p a S st).2 = .error .mismatch := by
  refine ⟨_, o.find hg, ?_⟩
  rw [(hydrateRoot_srv _ o he).1, ha]; simp [hne]

/-- **Trailing nodes, without a condition on the texts** (hydrate.mismatch.trailing): `content` is any
    server output of a component without adjacent text runs, `extra` any nodes between it and the end
    marker. The hydration fails with a mismatch, or the first of these nodes is a text and is itself
    the last node of a server output of the component: the last text run was empty in `content`, and
    claims the text (hydrate.text.repair), which does not follow the content then. A text node after
    the last text node of the content, which only a script can make, is the first case. -/
theorem trailing_total (dev : Bool) (intro : Option Bool) {p : Nat} {a : List Tm} {st : St}
    (pre content extra post : List DT) (i j : Nat) (hg : Good st)
    (hl : LaysL st (pre ++ .start i 0 :: (content ++ (extra ++ .stop j :: post))))
    (hk : st.kids p = (pre ++ .start i 0 :: (content ++ (extra ++ .stop j :: post))).map DT.id)
    (hpre : findStart pre = none) (hc : srvL a content) (hs : sepL a false = true)
    (hne : extra ≠ []) (he : ∀ j r, extra ≠ .stop j :: r) (ha : (evL a).2 = none) :
    (∃ S, findStart (children st p) = some S ∧
      (hydrateRoot (modeOf dev intro) p a S st).2 = .error .mismatch) ∨
    ∃ k s r, extra = .text k s :: r ∧ srvL a (content ++ [.text k s]) := by
  have key : takesL a content (extra ++ .stop j :: post) → ∃ S, findStart (children st p) = some S ∧
      (hydrateRoot (modeOf dev intro) p a S st).2 = .error .mismatch := fun ht =>
    trailing dev intro hg ⟨pre, i, content, j, post, hl, hk, hpre, ht⟩ hne he ha
  cases extra with
  | nil => exact absurd rfl hne
  | cons t r =>
    cases t with
    | text k s =>
      rcases takesL_or a content (r ++ .stop j :: post) k s hc hs with h | h
      · exact .inl (key h)
      · exact .inr ⟨k, s, r, rfl, h⟩
    | _ => exact .inl (key (takesL_sep a content _ false hc hs (by simp [startsT])))

/-- Without such nodes, the same server output is hydrated: the instance is returned, and there is no
    warning of a mismatch. -/
theorem not_trailing (dev : Bool) (intro rec : Option Bool) {p : Nat} {a : List Tm} (b : List Tm) {st : St}
    (hg : Good st) (hp : p < st.len) (o : Output p a [] st) (ha : (evL a).2 = none) :
    (hydrate dev intro rec p a b st).2 = .ok st.nextE ∧
      ∃ w, Html dev w ∧ (hydrate dev intro rec p a b st).1.warns = st.warns ++ w := by
  have h := (hydrateRoot_srv (modeOf dev intro) o (by simp)).1
  rw [ha] at h
  simp only [ite_true] at h
  refine ⟨?_, no_mismatch_warning dev intro rec p a b st hg hp fun S hS => ?_⟩
  · simp only [hydrate, o.find hg]
    simp only [modeOf] at h
    rcases hx : hydrateRoot ⟨intro.getD false, dev⟩ p a (o.content ++ ([] ++ .stop o.stop :: o.post)) st with ⟨st', r⟩
    rw [hx] at h; simp only at h; subst h; rfl
  · rw [o.find hg] at hS; cases hS; rw [h]; simp

/-- **A node of the wrong kind** (sec-hydration-mismatch): in the server output, the nodes before it are
    those of the nodes `ts` of the component, and the next node `t` needs an element or a marker
    that is not there. -/
theorem wrong_node (dev : Bool) (intro : Option Bool) (p : Nat) (ts : List Tm) (t : Tm) (us : List Tm)
    (S1 T : List DT) (st : St) (h1 : takesL ts S1 T)
    (he : (evL ts).2 = none) (hf : fits t T = false) :
    (hydrateRoot (modeOf dev intro) p (ts ++ t :: us) (S1 ++ T) st).2 = .error .mismatch := by
  have h := instL_wrong ts t us ⟨p, st.nextE, none, (modeOf dev intro).intro, (modeOf dev intro).dev, none⟩
    S1 T st.root h1 he hf
  unfold hydrateRoot
  rcases hr : instL ⟨p, st.nextE, none, (modeOf dev intro).intro, (modeOf dev intro).dev, none⟩ (ts ++ t :: us)
    (some (S1 ++ T)) st.root with ⟨b, r⟩
  rw [hr] at h; simp only at h; subst h; rfl

/-- The failures over a server output, from the evaluation of the component in the browser: a user
    exception that no boundary handles (api.hydrate.user-exception), whatever follows the
    content. -/
theorem Failed.srv_user (dev : Bool) (intro : Option Bool) {p : Nat} {a : List Tm} {extra : List DT} {st : St}
    (hg : Good st) (o : Output p a extra st) (he : ∀ j r, extra ≠ .stop j :: r) {v : String}
    (ha : (evL a).2 = some (.user v)) : Failed dev intro p a st :=
  .user _ v (o.find hg) (by rw [(hydrateRoot_srv _ o he).1, ha])

/-- The failure of trailing nodes (hydrate.mismatch.trailing). -/
theorem Failed.srv_trailing (dev : Bool) (intro : Option Bool) {p : Nat} {a : List Tm} {extra : List DT} {st : St}
    (hg : Good st) (o : Output p a extra st) (hne : extra ≠ []) (he : ∀ j r, extra ≠ .stop j :: r)
    (ha : (evL a).2 = none) : Failed dev intro p a st := by
  obtain ⟨S, h1, h2⟩ := trailing dev intro hg o hne he ha
  exact .mismatch S h1 h2

/-- **A Svelte runtime error over a server output** (api.hydrate.svelte-error): when the component
    raises it in the browser, `hydrate` throws it, whatever `recover` is, after one evaluation of
    the component. -/
theorem svelte_error_srv (dev : Bool) (intro rec : Option Bool) {p : Nat} {a : List Tm} (b : List Tm)
    {extra : List DT} {st : St} (hg : Good st) (hp : p < st.len) (o : Output p a extra st)
    (he : ∀ j r, extra ≠ .stop j :: r) {code : String} (ha : (evL a).2 = some (.svelte code)) :
    ∃ st', hydrate dev intro rec p a b st = (st', .error (.svelte code)) ∧ st'.lists = st.lists ∧
      (∀ q n, n ∈ st'.kids q → n ∈ st.kids q) ∧ st'.log = st.log ++ (evL a).1 := by
  have h := hydrateRoot_srv (modeOf dev intro) o he
  obtain ⟨st', h1, h2, h3, h4⟩ := svelte_error dev intro rec p a b st hg hp _ code (o.find hg)
    (by rw [h.1, ha])
  exact ⟨st', h1, h2, h3, h4.trans h.2⟩

/-- **Targets without a server output** (api.hydrate.no-output): an empty target, a target whose
    children are elements, texts and other comments, and a target with the server output inside an
    element, have no start marker among their children. -/
theorem Failed.no_marker (dev : Bool) (intro : Option Bool) {p : Nat} (a : List Tm) {st : St}
    (h : ∀ n ∈ st.kids p, st.kind n ≠ .start 0) (hg : Good st) : Failed dev intro p a st := by
  refine .noOutput ?_
  have : ∀ l : List DT, (∀ t ∈ l, ∀ i, t ≠ .start i 0) → findStart l = none := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih =>
      intro hl
      have h1 := ih fun t ht => hl t (by simp [ht])
      cases t with
      | start i b =>
        cases b with
        | zero => exact absurd rfl (hl _ (by simp) i)
        | succ b => simpa [findStart] using h1
      | _ => simpa [findStart] using h1
  refine this _ fun t ht i e => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ht
  have hid := snap_id st st.len n
  rw [e] at hid; simp only [DT.id] at hid; subst hid
  have hlen := (hg.kids p i hn).2
  cases hl : st.len with
  | zero => omega
  | succ f =>
    rw [hl] at e
    simp only [snap] at e
    split at e <;> simp at e
    rename_i b hb
    exact h i hn (e ▸ hb)

/-! ## The core language -/

/-- **Trailing nodes, over the core language** (hydrate.mismatch.trailing, hydrate.mismatch.warning,
    api.hydrate.mismatch-recover, api.hydrate.mismatch-no-recover): `SvelteSSR.hydrate`, for every
    fragment of the core language of `SvelteRender` and the server output of the instances that it
    has (`hydrate_ssr` is the case without `x`): a node `x` that is not a text and not the end
    marker, and any nodes after it, between the content and the end marker of the root. -/
theorem ssr_trailing {V : Type} (P : SvelteRender.Prog) (S : SCtx V) (M : Markers) (hM : M.OK) (g n : Nat)
    (sc : SvelteRender.Scope V) (ns : List SvelteRender.RNode) (is : List (SvelteRender.Inst V))
    (before xs after : List (DNode (Lis V))) (x : DNode (Lis V)) (head : List (DNode (Lis V))) (recover : Bool)
    (h : SvelteRender.mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hb : SvelteSSR.findStart M before = none) (hx : x.isText = false) (hc : x ≠ .comment M.close) :
    SvelteSSR.hydrate P S M g n sc ns
      (before ++ .comment (M.opening .root) :: (dStripL (srvOfL M is) ++ x :: xs ++ .comment M.close :: after))
      head recover = recoverOrFail P S g n sc ns recover ["hydration_mismatch"] := by
  have he := mount_eok P S.srv g n [] sc ns is h
  obtain ⟨kids, l1, h1, -, -⟩ := claimList_srv M hM is (x :: (xs ++ .comment M.close :: after)) he ht
    (by cases x <;> first | rfl | simp [DNode.isText] at hx)
  have e : dStripL (srvOfL M is) ++ x :: xs ++ .comment M.close :: after =
      dStripL (srvOfL M is) ++ x :: (xs ++ .comment M.close :: after) := by simp
  rw [e]
  simp only [SvelteSSR.hydrate, SvelteSSR.findStart_append M _ before hb, h, h1]
  cases x with
  | comment c =>
    have : ¬ c = M.close := fun e => hc (by rw [e])
    simp only [this, ite_false]
  | _ => rfl

/-! ## Content that waits for async work -/

theorem claimTask_step (o : Nat) (t : Task) (S : List DT) (st : St) (hg : Good st)
    (ht : t.env.e < st.nextE ∧ t.env.p < st.len ∧ (∀ j, t.env.before = some j → j < st.len) ∧
      okC t.env.p st.len (some S)) :
    Step st.nextE (deepL S) (st.cont t.env) (claimTask t S st).1 := by
  have _ := o
  have h := (instL_step t.first { t.env with e := st.nextE } (some S) (st.cont t.env) (good_cont hg ht.1)
    (by simp [St.cont]) ht.2.1 ht.2.2.1 ht.2.2.2).1
  unfold claimTask
  rcases hr : instL { t.env with e := st.nextE } t.first (some S) (st.cont t.env) with ⟨b, _ | c⟩ <;> rw [hr] at h
  · exact h
  · simp only [R.next]
    split
    · exact h
    · exact mism_step h

/-- The state from which waiting content is rendered again: the container of the failed attempt is
    destroyed and the server nodes are removed. -/
def undone (t : Task) (S : List DT) (st : St) : St :=
  ((claimTask t S st).1.destroy st.nextE).detach (deepL S)

theorem undone_spec (t : Task) (S : List DT) (st : St) (hg : Good st)
    (ht : t.env.e < st.nextE ∧ t.env.p < st.len ∧ (∀ j, t.env.before = some j → j < st.len) ∧
      okC t.env.p st.len (some S)) :
    Good (undone t S st) ∧ (undone t S st).lists = st.lists ∧ (undone t S st).cells = st.cells ∧
      st.len ≤ (undone t S st).len ∧ st.nextE ≤ (undone t S st).nextE ∧
      ∀ q, q < st.len → q ∉ deepL S →
        (undone t S st).kids q = (st.kids q).filter fun n => decide (n ∉ deepL S) := by
  have hstep := claimTask_step 0 t S st hg ht
  have hd := destroyed_step st.nextE hg hstep
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := destroy_step hg hstep
  refine ⟨good_detach _ hd.good, by simp only [undone, St.detach, St.lists, d1, d2, d3, d4, d5, d6], hd.cells,
    hd.len, hd.nextE, fun q hq hqS => ?_⟩
  rw [← hd.kids q hq hqS]
  simp only [undone, St.detach]
  refine List.filter_congr fun n hn => ?_
  by_cases hs : n ∈ deepL S
  · simp [hs]
  · have : n < st.len := by
      rcases hd.fresh q n hn with h | ⟨h, o, ho⟩
      · exact (hg.kids q n h).2
      · rw [d2] at ho; have := (hg.own _ ho).2; simp only at this; omega
    simp [hs, this]

/-- **Creating waiting content** (also after a failed hydration): when it does not throw, it is `Made`
    with the meaning of its template. -/
theorem create_ok (x : Env) (b : List Tm) (st : St) (hg : Good st) (he : x.e < st.nextE)
    (hp : x.p < st.len) (hb : ∀ j, x.before = some j → j < st.len) (hev : (evL b).2 = none) :
    ∃ N, Made x.p x.before (trL b) (lisL b) (qL x.intro x.inner b) (cellsL b) (waitsL b) st (create x b st) N ∧
      (create x b st).warns = st.warns := by
  obtain ⟨N, hN⟩ := instL_made b { x with e := st.nextE } (st.cont x) (good_cont hg he) (by simp [St.cont]) hp hb hev
  have ho := instL_out b { x with e := st.nextE } (st.cont x)
  have h1 := ho.1
  simp only [outcome, hev] at h1
  unfold create
  rcases hr : instL { x with e := st.nextE } b none (st.cont x) with ⟨st', o⟩
  rw [hr] at hN h1 ho
  simp only at h1; subst h1
  exact ⟨N, ⟨hN.place, hN.others, hN.new, hN.shown, hN.lis, hN.queue, hN.binds, hN.tasks⟩, ho.2.2⟩

/-- **A mismatch in content that is hydrated later** (api.hydrate.mismatch-async): for every well-formed
    state, and content `t` that waited in it with the server nodes `S`, when its hydration fails
    with a mismatch (any structural difference that the model detects) and it can be rendered:

    * `hydration_mismatch` is emitted;
    * the server nodes of the content are removed, and new nodes `N` that show the content are at
      its place; no other child of its parent is touched;
    * the listeners, callbacks, text effects and waiting content are those that existed, followed by
      those of the new content: nothing of the failed attempt is left;
    * after any assignment of a state variable, the new nodes show the content with the new
      value, as after `mount`. -/
theorem settle_mismatch (o : Nat) (t : Task) (S : List DT) (st : St) (hg : Good st)
    (ht : t.env.e < st.nextE ∧ t.env.p < st.len ∧ (∀ j, t.env.before = some j → j < st.len) ∧
      okC t.env.p st.len t.cur) (hc : t.cur = some S)
    (hlive : st.conts.any (fun c => c.1 == o) = true) (hm' : (claimTask t S st).2 = .error .mismatch)
    (hev : (evL t.again).2 = none) :
    ∃ w N, Html t.env.dev w ∧ (settle o t st).warns = st.warns ++ w ++ ["hydration_mismatch"] ∧
      (settle o t st).kids t.env.p =
        insN t.env.before N ((st.kids t.env.p).filter fun n => decide (n ∉ deepL S)) ∧
      (∀ n ∈ N, st.len ≤ n) ∧ ShownL (settle o t st) (trL t.again) N ∧
      (∀ c v, ShownL (assign c v (settle o t st)) (trL t.again) N) ∧
      (settle o t st).lis.map (·.2) = st.lis.map (·.2) ++ lisL t.again ∧
      (settle o t st).queue.map (·.2) = st.queue.map (·.2) ++ qL t.env.intro t.env.inner t.again ∧
      (settle o t st).binds.map (·.2.2) = st.binds.map (·.2.2) ++ cellsL t.again ∧
      (settle o t st).tasks.map (fun o => (o.2.first, o.2.again)) =
        st.tasks.map (fun o => (o.2.first, o.2.again)) ++ waitsL t.again := by
  rw [hc] at ht
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := undone_spec t S st hg ht
  have hbefore : ∀ j, t.env.before = some j → j < (undone t S st).len :=
    fun j hj => Nat.lt_of_lt_of_le (ht.2.2.1 j hj) u4
  obtain ⟨N, hN, hw⟩ := create_ok t.env t.again (undone t S st) u1 (Nat.lt_of_lt_of_le ht.1 u5)
    (Nat.lt_of_lt_of_le ht.2.1 u4) hbefore hev
  have e : settle o t st = create t.env t.again (undone t S st) := by
    simp only [settle, hlive, hc, ite_true, undone]
    rcases hx : claimTask t S st with ⟨st', r⟩
    rw [hx] at hm'; simp only at hm'; subst hm'; rfl
  have hwarn : Warn t.env.dev st (claimTask t S st) := by
    unfold claimTask
    refine Warn.next (Warn.from (instL_warn t.first { t.env with e := st.nextE } _ _) rfl) fun c => ?_
    split
    · exact .same rfl rfl
    · exact .mism (html_nil _) (by simp)
  obtain ⟨w, hw1, hw2⟩ := hwarn
  rw [hm'] at hw2
  simp only [St.lists, Prod.mk.injEq] at u2
  obtain ⟨-, -, l3, l4, l5, l6⟩ := u2
  have hpS : t.env.p ∉ deepL S := fun h => by have := okL_deep S ht.2.2.2 _ h; omega
  rw [e]
  refine ⟨w, N, hw1, hw.trans hw2, ?_, fun n hn => ?_, hN.shown, fun c v => shownL_assign c v _ _ _ hN.shown,
    ?_, ?_, ?_, ?_⟩
  · rw [hN.place, u6 _ ht.2.1 hpS]
  · have := hN.new n hn; omega
  · rw [hN.lis, l4]
  · rw [hN.queue, l5]
  · rw [hN.binds, l3]
  · rw [hN.tasks, l6]

/-- The same for the first waiting content of a well-formed state, such as every state that `hydrate`
    and later steps give (`Good` is kept by all of them): the hypotheses about `t` hold. -/
theorem good_task {st : St} {o : Nat} {t : Task} {r : List (Nat × Task)} (hg : Good st) (h : st.tasks = (o, t) :: r) :
    Good { st with tasks := r } ∧ t.env.e < st.nextE ∧ t.env.p < st.len ∧
      (∀ j, t.env.before = some j → j < st.len) ∧ okC t.env.p st.len t.cur := by
  have ht := hg.tasks (o, t) (by simp [h])
  exact ⟨⟨hg.kids, hg.conts, hg.own, hg.binds, hg.lis, hg.queue, fun x hx => hg.tasks x (by simp [h, hx])⟩,
    ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- **When such a mismatch is detected** (api.hydrate.mismatch-async, sec-hydration-mismatch): over the
    server nodes of the waiting content followed by other nodes, and where a node of the content
    needs an element or a marker that is not there. -/
theorem claimTask_trailing (t : Task) (C extra : List DT) (st : St) (hC : takesL t.first C extra)
    (he : (evL t.first).2 = none) (hne : extra ≠ []) :
    (claimTask t (C ++ extra) st).2 = .error .mismatch := by
  have h := (instL_takes t.first { t.env with e := st.nextE } C extra (st.cont t.env) hC).1
  unfold claimTask
  rcases hr : instL { t.env with e := st.nextE } t.first (some (C ++ extra)) (st.cont t.env) with ⟨b, r⟩
  rw [hr] at h; simp only [outcome, he] at h; subst h
  cases extra with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem claimTask_wrong (t : Task) (ts : List Tm) (u : Tm) (us : List Tm) (S1 T : List DT) (st : St)
    (hf : t.first = ts ++ u :: us) (h1 : takesL ts S1 T)
    (he : (evL ts).2 = none) (hu : fits u T = false) : (claimTask t (S1 ++ T) st).2 = .error .mismatch := by
  have h := instL_wrong ts u us { t.env with e := st.nextE } S1 T (st.cont t.env) h1 he hu
  unfold claimTask
  rw [hf]
  rcases hr : instL { t.env with e := st.nextE } (ts ++ u :: us) (some (S1 ++ T)) (st.cont t.env) with ⟨b, r⟩
  rw [hr] at h; simp only at h; subst h; rfl

/-! ## Every step keeps states well formed -/

theorem recover_good (m : Mode) (rec : Option Bool) (p : Nat) (b : List Tm) (st : St) (hg : Good st)
    (hp : p < st.len) : Good (recover m rec p b st).1 := by
  obtain ⟨-, c2, -, -, c5, -⟩ := clear_spec p (st.kids p).length st (Nat.le_refl _) hg
  simp only [recover]
  split
  · exact hg
  · exact (mount_good m p none b _ c2 (by omega) (by simp)).1

theorem hydrate_good (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List Tm) (st : St) (hg : Good st)
    (hp : p < st.len) : Good (hydrate dev intro rec p a b st).1 := by
  simp only [hydrate]
  split
  · exact recover_good _ _ _ _ _ hg hp
  · rename_i S hS
    have hstep := hydrateRoot_step ⟨intro.getD false, dev⟩ p a S st hg hp (findStart_ok _ _ hS (children_ok hg p))
    split <;> rename_i hr <;> rw [hr] at hstep
    · exact hstep.good
    · exact destroy_good hstep
    · exact recover_good _ _ _ _ _ (destroy_good hstep) (Nat.lt_of_lt_of_le hp hstep.len)

theorem create_good (x : Env) (b : List Tm) (st : St) (hg : Good st) (he : x.e < st.nextE)
    (hp : x.p < st.len) (hb : ∀ j, x.before = some j → j < st.len) : Good (create x b st) := by
  have h := (instL_step b { x with e := st.nextE } none (st.cont x) (good_cont hg he) (by simp [St.cont]) hp hb
    trivial).1
  unfold create
  split <;> rename_i hr <;> rw [hr] at h
  · exact h.good
  · have g := destroy_good h; exact ⟨g.kids, g.conts, g.own, g.binds, g.lis, g.queue, g.tasks⟩
  · exact destroy_good h

theorem settle_good (o : Nat) (t : Task) (st : St) (hg : Good st)
    (ht : t.env.e < st.nextE ∧ t.env.p < st.len ∧ (∀ j, t.env.before = some j → j < st.len) ∧
      okC t.env.p st.len t.cur) : Good (settle o t st) := by
  simp only [settle]
  split
  · split
    · exact create_good _ _ _ hg ht.1 ht.2.1 ht.2.2.1
    · rename_i S hc
      rw [hc] at ht
      have h := claimTask_step o t S st hg ht
      split <;> rename_i hr
      · rw [hr] at h; exact h.good
      · rw [hr] at h
        have g := destroy_good h; exact ⟨g.kids, g.conts, g.own, g.binds, g.lis, g.queue, g.tasks⟩
      · obtain ⟨u1, -, -, u4, u5, -⟩ := undone_spec t S st hg ht
        have := create_good t.env t.again (undone t S st) u1 (Nat.lt_of_lt_of_le ht.1 u5)
          (Nat.lt_of_lt_of_le ht.2.1 u4) (fun j hj => Nat.lt_of_lt_of_le (ht.2.2.1 j hj) u4)
        simpa only [undone, hr] using this
  · exact hg

theorem settleAll_good : ∀ (n : Nat) (st : St), Good st → Good (settleAll n st)
  | 0, _, h => h
  | n + 1, st, h => by
    simp only [settleAll]
    split
    · exact h
    · rename_i o t r hr
      obtain ⟨g, ht⟩ := good_task h hr
      exact settleAll_good n _ (settle_good o t _ g ht)

theorem assign_good (c v : String) (st : St) (hg : Good st) : Good (assign c v st) :=
  ⟨hg.kids, hg.conts, hg.own, hg.binds, hg.lis, hg.queue, hg.tasks⟩

theorem flush_good (st : St) (hg : Good st) : Good (flush st).1 :=
  ⟨hg.kids, hg.conts, hg.own, hg.binds, hg.lis, by simp [flush], hg.tasks⟩

end SvelteSSR.Pkg18SsrHydration04
