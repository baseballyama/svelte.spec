/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: the requirements on the evaluation of the tests of
  if blocks, on the content that a block keeps, and on the content that a key block creates anew.

  All theorems hold for every template, all signals and every sequence of operations before the flush
  (`Reach`), and for every choice of the implementation to reuse the evaluation of a test (`pol`).

  * if.test-order: `if_test_order`, `if_test_order_mount`, `if_test_order_server`;
  * if.test-reevaluation: `if_test_reevaluation`, `if_test_evaluated_iff`;
  * if.update.same-branch: `if_same_branch`;
  * key.same: `key_same`;
  * key.change: `key_change`, `key_change_finish`;
  * key.legacy-object: `key_legacy_object`, `key_legacy_other`.
-/
import SvelteRender.Pkg09ControlFlow07Once

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-- The most recent evaluation of test `j` of the block `b` (its key, for `j = 0`) in a history, if any. -/
def lastEval (h : List Ev) (b j : Nat) : Option Memo := lastE (evalsOf b h) j

/-- The [[Key]] of the branch that an if block selects (sec-createifblock). -/
def branchKey (sel : Option Nat) : K := sel.elim .els .idx

/-! ## The tests of an if block -/

/-- Test `j` of `ts` is falsy now. -/
def Falsy (σ : Store) (ts : List Test) (j : Nat) : Prop := ∃ t, ts[j]? = some t ∧ toBool (t.e.run σ).val = false

theorem selected_none {σ : Store} {ts : List Test} (h : selected σ ts = none) : ∀ j < ts.length, Falsy σ ts j := by
  intro j hj
  unfold selected at h
  rw [List.findIdx?_eq_none_iff] at h
  exact ⟨ts[j], List.getElem?_eq_getElem hj, by simpa using h ts[j] (List.getElem_mem hj)⟩

theorem selected_some {σ : Store} {ts : List Test} {i : Nat} (h : selected σ ts = some i) :
    (∃ t, ts[i]? = some t ∧ toBool (t.e.run σ).val = true) ∧ ∀ j < i, Falsy σ ts j := by
  unfold selected at h
  obtain ⟨h1, h2, h3⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  refine ⟨⟨ts[i], List.getElem?_eq_getElem h1, by simpa using h2⟩, fun j hj => ?_⟩
  exact ⟨ts[j], List.getElem?_eq_getElem (Nat.lt_trans hj h1), by simpa using h3 j hj⟩

/-- **The reached tests** are those for which every earlier test is falsy (if.test-order). -/
theorem lt_reached {σ : Store} {ts : List Test} {i : Nat} : i < reached σ ts ↔ i < ts.length ∧ ∀ j < i, Falsy σ ts j := by
  unfold reached
  cases h : selected σ ts with
  | none =>
    exact ⟨fun hi => ⟨hi, fun j hj => selected_none h j (Nat.lt_trans hj hi)⟩, fun hi => hi.1⟩
  | some k =>
    obtain ⟨⟨t, h1, h2⟩, h3⟩ := selected_some h
    have hk := selected_lt h
    simp only [Option.elim]
    refine ⟨fun hi => ⟨by omega, fun j hj => h3 j (by omega)⟩, fun hi => ?_⟩
    apply Nat.lt_succ_of_le
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨t', h4, h5⟩ := hi.2 k hlt
    rw [h1] at h4; cases h4; rw [h2] at h5; cases h5

/-- What a run of a block in a flush logs about it: the run, then the evaluations; which tests are evaluated, in
    which order, and with which values. -/
theorem run_log {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {ts : List Test}
    (hR : R ∈ blks true (W.step (.flush pol)).i) (hs : R.s = .ifs ts) (hb : .begin R.id ∈ W.flushLog pol) :
    own R.id (W.flushLog pol) = runLog R.id (evalsOf R.id (W.flushLog pol)) ∧
    (evalsOf R.id (W.flushLog pol)).map (·.1) =
      (List.range (reached W.σ ts)).filter (fun j => must W.σ (lastEval W.hist R.id j) || !pol R.id j) ∧
    ∀ p ∈ evalsOf R.id (W.flushLog pol), ∃ t, ts[p.1]? = some t ∧ p.2 = t.e.run W.σ := by
  have hi := reach_inv h
  have ho : own R.id (W.flushLog pol) = own R.id (W.trav pol).log := by
    unfold World.flushLog; rw [own_append, own_post, List.append_nil]
  have hbo : Ev.begin R.id ∈ own R.id (W.trav pol).log := by
    rw [← ho]; exact List.mem_filter.2 ⟨hb, by simp [isB]⟩
  obtain ⟨R1, h1, e⟩ := post_origin W.σ (W.trav pol).i R hR
  have hid : R1.id = R.id ∧ R1.s = R.s := by
    rcases e with rfl | e
    · exact ⟨rfl, rfl⟩
    · have e' : R = ⟨R1.id, R1.s, R1.has, R1.frag, R1.ms, (postS W.σ R1.slot).1⟩ := Rec.inst_inj e
      rw [e']; exact ⟨rfl, rfl⟩
  -- the evaluations from which the run starts are the last ones of the history
  have key : ∀ ms0 : List (Option Memo), MsOk W.σ ts ms0 → (∀ j, ms0[j]?.join = lastEval W.hist R.id j) →
      Ran W.σ (pol R.id) (.ifs ts) R.id ms0 R1.ms (W.trav pol).log →
      own R.id (W.flushLog pol) = runLog R.id (evalsOf R.id (W.flushLog pol)) ∧
      (evalsOf R.id (W.flushLog pol)).map (·.1) =
        (List.range (reached W.σ ts)).filter (fun j => must W.σ (lastEval W.hist R.id j) || !pol R.id j) ∧
      ∀ p ∈ evalsOf R.id (W.flushLog pol), ∃ t, ts[p.1]? = some t ∧ p.2 = t.e.run W.σ := by
    intro ms0 hm hl ⟨r, _, e⟩
    have he : evalsOf R.id (W.flushLog pol) = (chain W.σ (pol R.id) 0 ts ms0).evs := by
      rw [← evalsOf_own, ho, e, evalsOf_runLog]; rfl
    refine ⟨by rw [he, ho, e]; rfl, ?_, ?_⟩
    · rw [he, chain_evs hm]; simp [hl]
    · intro p hp
      rw [he] at hp
      obtain ⟨j, t, a, b, c⟩ := chain_evs_val hm p hp
      exact ⟨t, by rw [a, Nat.zero_add]; exact b, c⟩
  rcases upd_blks W.σ pol W.i W.n hi.nd hi.lt R1 h1 with ⟨R0, _, _, _, _, d⟩ | ⟨R0, h0, a, b, _, r⟩ | ⟨a, r⟩
  · rw [hid.1] at d; unfold World.trav at hbo; rw [d] at hbo; simp at hbo
  · rw [hid.1, hid.2, hs] at r
    have hk := hi.blks R0 h0
    have hs0 : R0.s.tests = ts := by rw [b, hid.2, hs]; rfl
    refine key R0.ms (by rw [← hs0]; exact hk.ms) (fun j => ?_) r
    rw [← hk.hist j, a, hid.1]; rfl
  · rw [hid.1, hid.2, hs] at r
    refine key [] (msOk_nil _ _) (fun j => ?_) r
    rw [lastEval, lastE_new hi.hlt (hid.1 ▸ a)]; simp

/-- **Tests are evaluated in source order, up to the first truthy one** (if.test-order), in every run of an if
    block after the mount: the numbers of the tests that a run evaluates increase; a test is evaluated only if
    every test before it is falsy; and each evaluation gives the current value of the test. -/
theorem if_test_order {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {ts : List Test}
    (hR : R ∈ blks true (W.step (.flush pol)).i) (hs : R.s = .ifs ts) (hb : .begin R.id ∈ W.flushLog pol) :
    ((evalsOf R.id (W.flushLog pol)).map (·.1)).Pairwise (· < ·) ∧
    ∀ p ∈ evalsOf R.id (W.flushLog pol), (∀ j < p.1, Falsy W.σ ts j) ∧ ∃ t, ts[p.1]? = some t ∧ p.2 = t.e.run W.σ := by
  obtain ⟨_, h2, h3⟩ := run_log h pol hR hs hb
  refine ⟨by rw [h2]; exact List.pairwise_lt_range.filter _, fun p hp => ⟨?_, h3 p hp⟩⟩
  have : p.1 ∈ (evalsOf R.id (W.flushLog pol)).map (·.1) := List.mem_map_of_mem hp
  rw [h2, List.mem_filter, List.mem_range] at this
  exact (lt_reached.1 this.1).2

/-- **The first run of an if block** (if.test-order): the mount evaluates exactly the tests for which every earlier
    test is falsy, each once, in source order. -/
theorem if_test_order_mount (t : Tpl) (σ : Store) {R : Rec} {ts : List Test} (hR : R ∈ blks true (boot t σ).i) (hs : R.s = .ifs ts) :
    own R.id (boot t σ).hist = runLog R.id (evalsOf R.id (boot t σ).hist) ∧
    (evalsOf R.id (boot t σ).hist).map (·.1) = List.range (reached σ ts) ∧
    ∀ p ∈ evalsOf R.id (boot t σ).hist, ∃ t, ts[p.1]? = some t ∧ p.2 = t.e.run σ := by
  obtain ⟨R1, h1, e⟩ := post_origin σ (mount σ t 0).i R hR
  have hid : R1.id = R.id ∧ R1.s = R.s := by
    rcases e with rfl | e
    · exact ⟨rfl, rfl⟩
    · have e' : R = ⟨R1.id, R1.s, R1.has, R1.frag, R1.ms, (postS σ R1.slot).1⟩ := Rec.inst_inj e
      rw [e']; exact ⟨rfl, rfl⟩
  have ho : own R.id (boot t σ).hist = own R.id (mount σ t 0).log := by
    show own R.id ((mount σ t 0).log ++ _) = _; rw [own_append, own_post, List.append_nil]
  obtain ⟨r, _, e⟩ := mount_blks σ true (fun _ => false) t 0 R1 h1
  rw [hid.1, hid.2, hs] at e
  have he : evalsOf R.id (boot t σ).hist = (chain σ (fun _ => false) 0 ts []).evs := by
    rw [← evalsOf_own, ho, e, evalsOf_runLog]; rfl
  refine ⟨by rw [he, ho, e]; rfl, ?_, ?_⟩
  · rw [he, chain_evs (msOk_nil σ ts)]; simp
  · intro p hp
    rw [he] at hp
    obtain ⟨j, t, a, b, c⟩ := chain_evs_val (msOk_nil σ ts) p hp
    exact ⟨t, by rw [a, Nat.zero_add]; exact b, c⟩

/-- **Server rendering of an if block** (if.test-order), wherever it is in a template: `server` evaluates exactly the
    tests for which every earlier test is falsy, each once, in source order, and then renders the fragment of the first
    truthy one, or the else fragment, or nothing. -/
theorem if_test_order_server (σ : Store) (ts : List Test) (has : Nat → Bool) (frag : Nat → Tpl) (n : Nat) :
    ∃ evs, (server σ (.block (.ifs ts) has frag) n).2 = runLog n evs ++
        (if has ((selected σ ts).getD ts.length) then (server σ (frag ((selected σ ts).getD ts.length)) (n + 1)).2 else []) ∧
      evs.map (·.1) = List.range (reached σ ts) ∧ ∀ p ∈ evs, ∃ t, ts[p.1]? = some t ∧ p.2 = t.e.run σ := by
  obtain ⟨h1, h2⟩ := serverTests_spec σ ts 0
  refine ⟨(serverTests σ 0 ts).2, ?_, ?_, ?_⟩
  · have : (serverTests σ 0 ts).1 = selected σ ts := by rw [h1]; simp
    simp only [server, this]
    split <;> simp
  · rw [h2, chain_evs (msOk_nil σ ts)]; simp
  · intro p hp
    rw [h2] at hp
    obtain ⟨j, t, a, b, c⟩ := chain_evs_val (msOk_nil σ ts) p hp
    exact ⟨t, by rw [a, Nat.zero_add]; exact b, c⟩

/-- **When a test must be evaluated** (if.test-reevaluation): in a run of an if block, a test that is reached (every
    earlier test is falsy) is evaluated if no earlier run of the block evaluated it, or if a signal that its most
    recent evaluation read has changed since; the implementation has no choice (`pol` is arbitrary). -/
theorem if_test_reevaluation {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {ts : List Test}
    (hR : R ∈ blks true (W.step (.flush pol)).i) (hs : R.s = .ifs ts) (hb : .begin R.id ∈ W.flushLog pol) {i : Nat}
    (hi : i < ts.length) (hr : ∀ j < i, Falsy W.σ ts j)
    (hm : lastEval W.hist R.id i = none ∨ ∃ m, lastEval W.hist R.id i = some m ∧ ∃ p ∈ m.reads, W.σ.ver p.1 ≠ p.2) :
    ∃ m, (i, m) ∈ evalsOf R.id (W.flushLog pol) := by
  obtain ⟨_, h2, _⟩ := run_log h pol hR hs hb
  have : i ∈ (evalsOf R.id (W.flushLog pol)).map (·.1) := by
    rw [h2, List.mem_filter, List.mem_range]
    refine ⟨lt_reached.2 ⟨hi, hr⟩, ?_⟩
    rcases hm with hm | ⟨m, hm, p, hp, hv⟩
    · rw [hm]; rfl
    · rw [hm, Bool.or_eq_true]
      exact .inl (List.any_eq_true.2 ⟨p, hp, by simpa using hv⟩)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
  exact ⟨p.2, hp⟩

/-- **Otherwise it is implementation-defined** (if.test-reevaluation): the tests that a run evaluates are exactly the
    reached ones that must be evaluated or that the implementation, which is free to choose for each test of each
    block in each flush (`pol`), does not reuse. -/
theorem if_test_evaluated_iff {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {ts : List Test}
    (hR : R ∈ blks true (W.step (.flush pol)).i) (hs : R.s = .ifs ts) (hb : .begin R.id ∈ W.flushLog pol) (i : Nat) :
    (∃ m, (i, m) ∈ evalsOf R.id (W.flushLog pol)) ↔
      (i < ts.length ∧ ∀ j < i, Falsy W.σ ts j) ∧ (must W.σ (lastEval W.hist R.id i) = true ∨ pol R.id i = false) := by
  obtain ⟨_, h2, _⟩ := run_log h pol hR hs hb
  rw [← lt_reached]
  have : (∃ m, (i, m) ∈ evalsOf R.id (W.flushLog pol)) ↔ i ∈ (evalsOf R.id (W.flushLog pol)).map (·.1) :=
    ⟨fun ⟨m, h⟩ => List.mem_map_of_mem (f := (·.1)) h, fun h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact ⟨p.2, hp⟩⟩
  rw [this, h2, List.mem_filter, List.mem_range]; simp

/-! ## The content that a run keeps -/

/-- The entries of a slot with different keys are found by their key. -/
theorem find_eq {R : Rec} (h : SlotOk R) {x : Br} (hx : x ∈ R.slot.list) {k : K} (hk : sameKey x.k k = true) :
    R.slot.find k = some x.b := by
  cases hf : R.slot.find k with
  | none => rw [find_none.1 hf x hx] at hk; cases hk
  | some b =>
    obtain ⟨y, hy, rfl, hk'⟩ := find_some hf
    have e : kcanon y.k = kcanon x.k := ((sameKey_iff _ _).1 hk').trans ((sameKey_iff _ _).1 hk).symm
    have inj : ∀ (l : List Br), (l.map fun x => kcanon x.k).Nodup → x ∈ l → y ∈ l → y = x := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons z l ih =>
        intro hn hx hy
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
        rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
        · rw [h1, h2]
        · exact absurd (h1 ▸ e) (hn.1 y h2)
        · exact absurd (h2 ▸ e.symm) (hn.1 x h1)
        · exact ih hn.2 h1 h2
    rw [inj _ h.dis hx hy]

theorem block_lt {W : World} (h : Inv W) {R : Rec} (hR : R ∈ blks true W.i) {n : Nat} (hn : W.n ≤ n) :
    R.id < n ∧ ∀ x ∈ idsS R.slot, x < n := by
  refine ⟨Nat.lt_of_lt_of_le (h.lt _ (blks_id hR)) hn, fun x hx => Nat.lt_of_lt_of_le (h.lt x ?_) hn⟩
  exact blks_ids true W.i R hR x (by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ hx)

/-- A run that selects the key of a branch in the slot updates that branch. -/
theorem kept_block {W : World} (h : Inv W) {pol : Nat → Nat → Bool} {R R' : Rec} {n : Nat} (hR : R ∈ blks true W.i)
    (P : Part W pol R R' n) {x : Br} (hx : x ∈ R.slot.list) (hk : sameKey x.k (R.s.run W.σ (pol R.id) R.ms n).key = true) :
    R'.id = R.id ∧ ∃ c', ⟨x.b, x.k, false, c'⟩ ∈ R'.slot.list ∧ Kept W.σ x.c c' (W.flushLog pol) := by
  have hok := h.blks R hR
  have hnd := blks_nodup h.nd hR
  obtain ⟨hid, hlt⟩ := block_lt h hR P.le
  have hf := find_eq hok.slot hx hk
  have hlt1 : ∀ y ∈ idsS R.slot, y < n + 1 := fun y hy => Nat.lt_succ_of_lt (hlt y hy)
  have hu : upd W.σ pol R.inst n = ⟨.block R.id R.s R.has R.frag (R.s.run W.σ (pol R.id) R.ms n).ms (updS W.σ pol (some x.b) R.slot (n + 1)).s,
      (updS W.σ pol (some x.b) R.slot (n + 1)).n, runLog R.id (R.s.run W.σ (pol R.id) R.ms n).evs ++
        ((updS W.σ pol (some x.b) R.slot (n + 1)).tears ++ (updS W.σ pol (some x.b) R.slot (n + 1)).log)⟩ := by
    simp only [Rec.inst, upd]; rw [ite_eq_left P.dirty]; simp only [hf]
  obtain ⟨n1, hn1, hm, ht, hw⟩ := updS_sel W.σ pol (some x.b) x (by simp [Br.sel]) R.slot (n + 1) hnd.2 hlt1 hx
  have hsi := updS_ids W.σ pol R.slot (some x.b) (n + 1) hnd.2 hlt1
  have hpo := (postS_br W.σ _ (updS W.σ pol (some x.b) R.slot (n + 1)).s hsi.nd hm).1 rfl
  dsimp only at hpo
  have he := P.eq
  rw [hu] at he
  have he : R' = ⟨R.id, R.s, R.has, R.frag, _, (postS W.σ (updS W.σ pol (some x.b) R.slot (n + 1)).s).1⟩ := Rec.inst_inj he
  refine ⟨by rw [he], _, by rw [he]; exact hpo.1, ?_⟩
  have hlx : ∀ y ∈ ids x.c, y < n1 := fun y hy => by have := hlt y ((list_ids _ x hx).2 y hy); omega
  refine kept W.σ pol (list_nodup _ hnd.2 x hx) hlx
    (fun p hp => h.mems p (blks_mems W.i R hR p (list_mems _ x hx p hp))) (fun p hp => ?_)
  have hpi := parts_ids x.c p hp
  have hps := (list_ids _ x hx).2 _ hpi
  have hpR : p.id ∈ ids R.inst := by simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ hps
  -- the part is still in the tree after the traversal
  have hpu : p.id ∈ ids (upd W.σ pol x.c n1).i := by
    rw [← Node.trav_id W.σ p]
    exact parts_ids _ _ (by rw [parts_upd]; exact List.mem_map_of_mem hp)
  have hpU : p.id ∈ ids (upd W.σ pol R.inst n).i := by
    rw [hu]; simp only [ids]; exact List.mem_cons_of_mem _ ((list_ids _ _ hm).2 _ hpu)
  unfold World.flushLog
  rw [about_append, P.trav.about hpR, P.post.about hpU, hu]
  simp only [post]
  rw [hpo.2.about hpu, about_append, about_append, about_nil (l := runLog _ _), about_nil (l := (updS _ _ _ _ _).tears), hw.about hpi]
  · simp
  · exact fun ev he e => ht ev he (e ▸ hpi)
  · intro ev he e
    rw [runLog_ids _ _ ev he] at e; exact hnd.1 (e ▸ hps)

/-- The key that a run of an if block selects is that of the first branch whose test is truthy now (if.select). -/
theorem run_key_ifs {σ : Store} {p : Nat → Bool} {ts : List Test} {ms : List (Option Memo)} {r : Nat} (h : MsOk σ ts ms) :
    ((Src.ifs ts).run σ p ms r).key = branchKey (selected σ ts) := by
  simp only [Src.run]; rw [chain_sel h]; cases selected σ ts <;> simp [branchKey]

/-- **An if block that selects the branch that is already rendered keeps it** (if.update.same-branch). When the block runs
    in a flush and the first branch whose test is truthy (or the else fragment) is that of the rendered content `x`, then
    after the flush the block still has the branch `x.b`, with a content `c'` that is `Kept`: it has the same nodes,
    elements, effects, component instances and nested blocks; a part is updated, once, if a signal that it read has
    changed; nothing happens to the others. (The content of a nested block is the content of a branch of that block,
    for which the theorem holds as well.) -/
theorem if_same_branch {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {ts : List Test}
    (hR : R ∈ blks true W.i) (hs : R.s = .ifs ts) (hb : .begin R.id ∈ W.flushLog pol) {x : Br} (hx : x ∈ R.slot.list)
    (hk : x.k = branchKey (selected W.σ ts)) :
    ∃ R' ∈ blks false (W.step (.flush pol)).i, R'.id = R.id ∧
      ∃ c', ⟨x.b, x.k, false, c'⟩ ∈ R'.slot.list ∧ Kept W.σ x.c c' (W.flushLog pol) := by
  have hi := reach_inv h
  obtain ⟨R', n, P⟩ := flush_part hi hR hb (by simp [isB])
  have hm : MsOk W.σ ts R.ms := by have := (hi.blks R hR).ms; rw [hs] at this; exact this
  obtain ⟨a, b⟩ := kept_block hi hR P hx (by rw [hs, run_key_ifs hm, hk]; exact (sameKey_iff _ _).2 rfl)
  exact ⟨R', P.live, a, b⟩

/-- The rendered content of a key block has the key of the last evaluation in the history (key.initial). -/
theorem key_rendered {W : World} (h : Inv W) {R : Rec} (hR : R ∈ blks true W.i) {l : Bool} {t : Test} (hs : R.s = .key l t)
    (hh : R.has 0 = true) : ∃ m x, lastEval W.hist R.id 0 = some m ∧ x ∈ R.slot.list ∧ x.out = false ∧
      (∀ y ∈ R.slot.list, y.out = false → y = x) ∧ ∃ r, sameKey x.k (keyOf l m.val r) = true := by
  have hok := h.blks R hR
  obtain ⟨m, r, b, k, h1, h2, h3⟩ := hok.slot.key l t hs hh
  cases hl : R.slot.live with
  | nil => rw [hl] at h3; simp at h3
  | cons x l' =>
    rw [hl] at h3
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff, Prod.mk.injEq] at h3
    obtain ⟨⟨_, rfl⟩, rfl⟩ := h3
    have mem : ∀ y, y ∈ R.slot.live ↔ y ∈ R.slot.list ∧ y.out = false := fun y => by simp [Slot.live]
    have hx := (mem x).1 (by rw [hl]; exact List.mem_cons_self)
    exact ⟨m, x, (hok.hist 0).trans h1, hx.1, hx.2, fun y hy ho => by
      have := (mem y).2 ⟨hy, ho⟩; rw [hl] at this; simpa using this, r, h2⟩

/-- **A key block whose key is the same keeps its content** (key.same). When the block runs in a flush and the value of its
    expression is SameValueZero to that of the previous evaluation (`m`, the last one in the history), its rendered content
    `x` is `Kept` as in `if_same_branch`. In legacy mode this is so for keys that are primitives or functions
    (key.legacy-object); `has` is true for every key block (`Tpl.keyb`). -/
theorem key_same {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {l : Bool} {e : Test}
    (hR : R ∈ blks true W.i) (hs : R.s = .key l e) (hh : R.has 0 = true) (hb : .begin R.id ∈ W.flushLog pol) {m : Memo}
    (hm : lastEval W.hist R.id 0 = some m) (hk : sameValueZero m.val (e.e.run W.σ).val = true)
    (hl : l = true → plainObject m.val = false ∧ plainObject (e.e.run W.σ).val = false) :
    ∃ x ∈ R.slot.list, x.out = false ∧ ∃ R' ∈ blks false (W.step (.flush pol)).i, R'.id = R.id ∧
      ∃ c', ⟨x.b, x.k, false, c'⟩ ∈ R'.slot.list ∧ Kept W.σ x.c c' (W.flushLog pol) := by
  have hi := reach_inv h
  obtain ⟨R', n, P⟩ := flush_part hi hR hb (by simp [isB])
  obtain ⟨m', x, h1, h2, h3, _, r, h4⟩ := key_rendered hi hR hs hh
  rw [hm] at h1; cases h1
  have e1 : ∀ v r, (l = true → plainObject v = false) → keyOf l v r = .val v := fun v r hv => by
    unfold keyOf; cases l with
    | false => rfl
    | true => simp [hv rfl]
  obtain ⟨a, b⟩ := kept_block hi hR P h2 (by
    rw [hs]; simp only [Src.run]
    rw [e1 _ _ fun hl' => (hl hl').1] at h4
    rw [e1 _ _ fun hl' => (hl hl').2]
    exact (sameKey_iff _ _).2 (((sameKey_iff _ _).1 h4).trans ((sameKey_iff _ _).1 hk)))
  exact ⟨x, h2, h3, R', P.live, a, b⟩

/-! ## The content that a run creates anew -/

/-- **The content of the block `R` is created anew by the flush** (sec-updatebranchslot steps 3 and 4), as the content of the
    fragment `t`, and the block is `R'` afterwards. `n` is the new branch, after all identities of `W`; `M` is its mount.

    * The new content is the last one in the DOM, all its identities are new, and every component in it is instantiated,
      every `$effect.pre` runs and every text and attribute is written during the mount, but no `$effect` (`Node.fresh`).
    * A rendered content `x` without outros is destroyed in the traversal, after the mount: nothing of it is in the block
      any more, and its teardowns, one for each effect that has run (`tears_deep`, `tears_once`), run once.
    * A rendered content with outros stays in the DOM as it is, and the flush does nothing with it.
    * The `$effect`s of the new content run after the whole traversal, so after those teardowns. -/
def Anew (W : World) (pol : Nat → Nat → Bool) (R R' : Rec) (t : Tpl) (n : Nat) (M : Out) : Prop :=
  W.n ≤ n ∧ M = mount W.σ t (n + 1) ∧
  (∃ l k, R'.slot.list = l ++ [⟨n, k, false, (post W.σ M.i).1⟩]) ∧
  (∀ y ∈ ids (post W.σ M.i).1, W.n ≤ y) ∧
  (∀ p ∈ deep M.i, p.fresh W.σ M.log (post W.σ M.i).2) ∧
  (∀ p ∈ deep M.i, p.isBlk = false → about p.id (W.flushLog pol) = p.born W.σ ++ p.bornU W.σ) ∧
  W.flushLog pol = (W.trav pol).log ++ (post W.σ (W.trav pol).i).2 ∧
  Within (ids M.i) (post W.σ M.i).2 (post W.σ (W.trav pol).i).2 ∧
  ∀ x ∈ R.slot.list, x.out = false →
    (hasOut x.c = false → (∀ y ∈ x.b :: ids x.c, y ∉ ids R'.inst) ∧
      ∃ l1 l2 l3, (W.trav pol).log = l1 ++ (M.log ++ (l2 ++ (tears x.c ++ l3))) ∧ ∀ ev ∈ l1 ++ (l2 ++ l3), ev.id ∉ ids x.c) ∧
    (hasOut x.c = true → ⟨x.b, x.k, true, x.c⟩ ∈ R'.slot.list ∧ ∀ ev ∈ W.flushLog pol, ev.id ∉ ids x.c)

/-- A run that selects a key that no branch in the slot has creates a new branch. -/
theorem anew_block {W : World} (h : Inv W) {pol : Nat → Nat → Bool} {R R' : Rec} {n : Nat} (hR : R ∈ blks true W.i)
    (P : Part W pol R R' n) (hf : R.slot.find (R.s.run W.σ (pol R.id) R.ms n).key = none)
    (hh : R.has (R.s.run W.σ (pol R.id) R.ms n).sel = true) :
    R'.id = R.id ∧ ∃ M, Anew W pol R R' (R.frag (R.s.run W.σ (pol R.id) R.ms n).sel) n M := by
  have hnd := blks_nodup h.nd hR
  obtain ⟨hid, hlt⟩ := block_lt h hR P.le
  generalize hM : mount W.σ (R.frag (R.s.run W.σ (pol R.id) R.ms n).sel) (n + 1) = M
  have hMi : FreshO (n + 1) M := by rw [← hM]; exact mount_ids _ _ _
  have hMl := hMi.le
  have hu : upd W.σ pol R.inst n = ⟨.block R.id R.s R.has R.frag (R.s.run W.σ (pol R.id) R.ms n).ms
        ((updS W.σ pol (some n) R.slot M.n).s.snoc n (R.s.run W.σ (pol R.id) R.ms n).key M.i),
      (updS W.σ pol (some n) R.slot M.n).n, runLog R.id (R.s.run W.σ (pol R.id) R.ms n).evs ++
        (M.log ++ ((updS W.σ pol (some n) R.slot M.n).tears ++ (updS W.σ pol (some n) R.slot M.n).log))⟩ := by
    simp only [Rec.inst, upd]; rw [ite_eq_left P.dirty]; simp only [hf]; rw [ite_eq_left hh, hM]
  have hlt1 : ∀ y ∈ idsS R.slot, y < M.n := fun y hy => by have := hlt y hy; omega
  have hsi := updS_ids W.σ pol R.slot (some n) M.n hnd.2 hlt1
  have hUnd : (ids (upd W.σ pol R.inst n).i).Nodup := by
    refine (upd_ids W.σ pol R.inst n ?_ ?_).nd
    · exact h.nd.sublist (blks_sub true W.i R hR)
    · exact fun x hx => Nat.lt_of_lt_of_le (h.lt x (blks_ids true W.i R hR x hx)) P.le
  have he := P.eq
  rw [hu] at he hUnd
  have he : R' = ⟨R.id, R.s, R.has, R.frag, _, (postS W.σ _).1⟩ := Rec.inst_inj he
  have hw := P.trav
  have hpw := P.post
  rw [hu] at hw hpw
  simp only [post, ids] at hpw hUnd
  have hnd' := (List.nodup_cons.1 hUnd).2
  have hnew : (⟨n, (R.s.run W.σ (pol R.id) R.ms n).key, false, M.i⟩ : Br) ∈
      ((updS W.σ pol (some n) R.slot M.n).s.snoc n (R.s.run W.σ (pol R.id) R.ms n).key M.i).list := by simp [list_snoc]
  refine ⟨by rw [he], M, P.le, hM.symm, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [he]; dsimp only; rw [postS_list, list_snoc, List.map_append]; exact ⟨_, _, rfl⟩
  · intro y hy
    rw [(post_ids W.σ M.i).1] at hy
    have := hMi.mem y hy; have := P.le; omega
  · rw [← hM]; exact mount_deep W.σ _ _
  · intro p hp hb
    have hpi := deep_ids _ p hp
    have hpn := (hMi.mem _ hpi).1
    -- the part is in the tree after the traversal
    have hpT : p ∈ deep (W.trav pol).i := by
      obtain ⟨R1, h1, h2⟩ := P.mid
      refine blks_deep _ R1 (blks_live _ R1 h1) p ?_
      rw [h2, hu]
      simp only [deep, deepS_snoc, List.mem_cons, List.mem_append]
      exact .inr (.inr hp)
    have hU : p.id ∈ R.id :: idsS ((updS W.σ pol (some n) R.slot M.n).s.snoc n (R.s.run W.σ (pol R.id) R.ms n).key M.i) :=
      List.mem_cons_of_mem _ ((list_ids _ _ hnew).2 _ hpi)
    unfold World.flushLog
    rw [about_append, hpw.about hU, ((postS_br W.σ _ _ hnd' hnew).1 rfl).2.about hpi]
    have hpW : W.n ≤ p.id := by have := P.le; omega
    unfold World.trav at hpT ⊢
    rw [upd_born W.σ pol W.i W.n h.nd h.lt p hpT hpW hb]
    congr 1
    rw [← hM] at hp ⊢
    exact (mount_born W.σ _ _ p hp hb).2
  · refine ((postS_br W.σ _ _ hnd' hnew).1 rfl).2.trans hpw fun y hy => List.mem_cons_of_mem _ ((list_ids _ _ hnew).2 y hy)
  · intro x hx ho
    have hxi := list_ids _ x hx
    have hxn : x.sel (some n) = false := by
      have := hlt _ hxi.1
      simp only [Br.sel, Option.elim, beq_eq_false_iff_ne]; omega
    have hxR : ∀ y ∈ ids x.c, y ∈ ids R.inst := fun y hy => by
      simp only [Rec.inst, ids]; exact List.mem_cons_of_mem _ (hxi.2 y hy)
    -- the run and the mount are not about the old content
    have h0 : ∀ ev ∈ runLog R.id (R.s.run W.σ (pol R.id) R.ms n).evs, ev.id ∉ ids x.c := fun ev hev hy => by
      rw [runLog_ids _ _ ev hev] at hy; exact hnd.1 (hxi.2 _ hy)
    have h1 : ∀ ev ∈ M.log, ev.id ∉ ids x.c := fun ev hev hy => by
      have := hMi.log ev hev; have := hlt _ (hxi.2 _ hy); omega
    obtain ⟨g1, g2, hg, hg1, hg2⟩ := hw
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨a, ⟨t1, t2, ht, ht1, ht2⟩, c⟩ := updS_drop W.σ pol (some n) x hxn (by rw [ho, hq]; rfl) R.slot M.n hnd.2 hlt1 hx
      refine ⟨fun y hy hy' => ?_, g1 ++ runLog R.id (R.s.run W.σ (pol R.id) R.ms n).evs, t1,
        t2 ++ ((updS W.σ pol (some n) R.slot M.n).log ++ g2), by rw [hg, ht]; simp, ?_⟩
      · have hyi : y ∈ idsS R.slot := (List.mem_cons.1 hy).elim (fun e => e ▸ hxi.1) (hxi.2 y)
        rw [he] at hy'
        simp only [Rec.inst, ids, (postS_ids W.σ _).1, idsS_snoc, List.mem_cons, List.mem_append] at hy'
        rcases hy' with rfl | hy' | rfl | hy'
        · exact hnd.1 hyi
        · exact a y hy hy'
        · have := hlt _ hyi; omega
        · have := hlt _ hyi; have := hMi.mem _ hy'; omega
      · intro ev hev
        simp only [List.mem_append] at hev
        rcases hev with (hev | hev) | hev | hev | hev | hev
        · exact fun hy => hg1 ev hev (hxR _ hy)
        · exact h0 ev hev
        · exact ht1 ev hev
        · exact ht2 ev hev
        · exact c ev hev
        · exact fun hy => hg2 ev hev (hxR _ hy)
    · obtain ⟨a, c⟩ := updS_out W.σ pol (some n) x hxn (by rw [hq, Bool.or_true]) R.slot M.n hnd.2 hlt1 hx
      have hin : (⟨x.b, x.k, true, x.c⟩ : Br) ∈
          ((updS W.σ pol (some n) R.slot M.n).s.snoc n (R.s.run W.σ (pol R.id) R.ms n).key M.i).list := by
        rw [list_snoc]; exact List.mem_append_left _ a
      have hpo := (postS_br W.σ _ _ hnd' hin).2 rfl
      refine ⟨by rw [he]; exact hpo.1, fun ev hev => ?_⟩
      unfold World.flushLog at hev
      rcases List.mem_append.1 hev with hev | hev
      · rw [hg] at hev
        simp only [List.mem_append] at hev c
        rcases hev with hev | (hev | hev | hev | hev) | hev
        · exact fun hy => hg1 ev hev (hxR _ hy)
        · exact h0 ev hev
        · exact h1 ev hev
        · exact c ev (.inl hev)
        · exact c ev (.inr hev)
        · exact fun hy => hg2 ev hev (hxR _ hy)
      · obtain ⟨q1, q2, hq', hq1, hq2⟩ := hpw
        rw [hq'] at hev
        have hyU : ∀ y ∈ ids x.c, y ∈ R.id :: idsS ((updS W.σ pol (some n) R.slot M.n).s.snoc n (R.s.run W.σ (pol R.id) R.ms n).key M.i) :=
          fun y hy => List.mem_cons_of_mem _ ((list_ids _ _ hin).2 y hy)
        simp only [List.mem_append] at hev
        rcases hev with hev | hev | hev
        · exact fun hy => hq1 ev hev (hyU _ hy)
        · exact hpo.2 ev hev
        · exact fun hy => hq2 ev hev (hyU _ hy)

/-- **A key block whose key changes creates its content anew** (key.change). When the block runs in a flush and the value of its
    expression is not SameValueZero to that of the previous evaluation (`m`, the last one in the history), there is a
    rendered content `x`, and the content is created `Anew`: new nodes and new component instances; without outros the old
    content is destroyed after the mount of the new one, in which the `$effect.pre`s run, and before its `$effect`s run; with
    outros it stays until they have finished (`key_change_finish`). The hypothesis `hr` excludes the case of
    key.resume-outro: no content with the new key is outroing. -/
theorem key_change {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {l : Bool} {e : Test}
    (hR : R ∈ blks true W.i) (hs : R.s = .key l e) (hh : R.has 0 = true) (hb : .begin R.id ∈ W.flushLog pol) {m : Memo}
    (hm : lastEval W.hist R.id 0 = some m) (hk : sameValueZero m.val (e.e.run W.σ).val = false)
    (hr : ∀ y ∈ R.slot.list, y.out = true → sameKey y.k (.val (e.e.run W.σ).val) = false) :
    (∃ x ∈ R.slot.list, x.out = false) ∧
    ∃ R' ∈ blks false (W.step (.flush pol)).i, R'.id = R.id ∧ ∃ n M, Anew W pol R R' (R.frag 0) n M := by
  have hi := reach_inv h
  obtain ⟨R', n, P⟩ := flush_part hi hR hb (by simp [isB])
  obtain ⟨m', x, h1, h2, h3, h5, r, h4⟩ := key_rendered hi hR hs hh
  rw [hm] at h1; cases h1
  have hfr : ∀ y ∈ R.slot.list, ∀ q, y.k = .fresh q → q < n := fun y hy q hq => by
    rw [(hi.blks R hR).slot.fr y hy q hq]; exact (block_lt hi hR P.le).2 _ (list_ids _ y hy).1
  have hf : R.slot.find (R.s.run W.σ (pol R.id) R.ms n).key = none := by
    rw [hs]; simp only [Src.run]
    refine find_none.2 fun y hy => ?_
    cases hsk : sameKey y.k (keyOf l (e.e.run W.σ).val n) with
    | false => rfl
    | true =>
      exfalso
      unfold keyOf at hsk
      split at hsk
      · -- a new object
        cases hyk : y.k with
        | fresh q =>
          have := hfr y hy q hyk
          rw [hyk] at hsk; simp only [sameKey, beq_iff_eq] at hsk; omega
        | _ => rw [hyk] at hsk; simp [sameKey] at hsk
      · cases ho : y.out with
        | true => rw [hr y hy ho] at hsk; cases hsk
        | false =>
          have hyx := h5 y hy ho
          subst hyx
          have e1 := (sameKey_iff _ _).1 hsk
          have e2 := (sameKey_iff _ _).1 h4
          rw [e1] at e2
          have : sameKey (.val m.val) (.val (e.e.run W.σ).val) = true := by
            unfold keyOf at e2
            split at e2
            · simp [kcanon] at e2
            · exact (sameKey_iff _ _).2 e2.symm
          simp only [sameKey] at this
          rw [hk] at this; cases this
  obtain ⟨a, b⟩ := anew_block hi hR P hf (by rw [hs]; exact hh)
  rw [show (R.s.run W.σ (pol R.id) R.ms n).sel = 0 by rw [hs]; rfl] at b
  exact ⟨⟨x, h2, h3⟩, R', P.live, a, n, b⟩

/-- **After its outro transitions the old content is destroyed** (key.change): when the outros of an outroing branch `x` of a
    block have finished, none of its nodes, effects and instances is in the tree any more, and its teardowns have run,
    once. -/
theorem key_change_finish {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) {R : Rec} (hR : R ∈ blks true W.i) {x : Br}
    (hx : x ∈ R.slot.list) (ho : x.out = true) :
    (∀ y ∈ x.b :: ids x.c, y ∉ ids (W.step (.finish x.b)).i) ∧
    ∃ l, (W.step (.finish x.b)).hist = W.hist ++ l ∧ Within (ids x.c) (tears x.c) l := by
  obtain ⟨a, b⟩ := fin_out x ho W.i (reach_inv h).nd R hR hx
  exact ⟨a, _, rfl, b⟩

/-- **In legacy mode an object key recreates the content each time the block runs** (key.legacy-object): when the value of the
    expression is an object that is not callable, every run of the block creates its content `Anew`. There is no hypothesis
    on the previous key: it may be the same object. -/
theorem key_legacy_object {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {e : Test}
    (hR : R ∈ blks true W.i) (hs : R.s = .key true e) (hh : R.has 0 = true) (hb : .begin R.id ∈ W.flushLog pol)
    (hv : plainObject (e.e.run W.σ).val = true) :
    (∃ x ∈ R.slot.list, x.out = false) ∧
    ∃ R' ∈ blks false (W.step (.flush pol)).i, R'.id = R.id ∧ ∃ n M, Anew W pol R R' (R.frag 0) n M := by
  have hi := reach_inv h
  obtain ⟨R', n, P⟩ := flush_part hi hR hb (by simp [isB])
  obtain ⟨_, x, _, h2, h3, _, _⟩ := key_rendered hi hR hs hh
  have hf : R.slot.find (R.s.run W.σ (pol R.id) R.ms n).key = none := by
    rw [hs]; simp only [Src.run, keyOf, hv, Bool.and_self, ite_true]
    refine find_none.2 fun y hy => ?_
    cases hyk : y.k with
    | fresh q =>
      have h1 := (hi.blks R hR).slot.fr y hy q hyk
      have h2 := (block_lt hi hR P.le).2 _ (list_ids _ y hy).1
      simp only [sameKey, beq_eq_false_iff_ne]; omega
    | _ => rfl
  obtain ⟨a, b⟩ := anew_block hi hR P hf (by rw [hs]; exact hh)
  rw [show (R.s.run W.σ (pol R.id) R.ms n).sel = 0 by rw [hs]; rfl] at b
  exact ⟨⟨x, h2, h3⟩, R', P.live, a, n, b⟩

/-- **A function or a primitive is compared as in runes mode** (key.legacy-object): when the same value is assigned again, the
    block runs and keeps its content. -/
theorem key_legacy_other {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} {e : Test}
    (hR : R ∈ blks true W.i) (hs : R.s = .key true e) (hh : R.has 0 = true) (hb : .begin R.id ∈ W.flushLog pol) {m : Memo}
    (hm : lastEval W.hist R.id 0 = some m) (hk : sameValueZero m.val (e.e.run W.σ).val = true)
    (h1 : typeOf m.val ≠ .object ∨ callable m.val = true) (h2 : typeOf (e.e.run W.σ).val ≠ .object ∨ callable (e.e.run W.σ).val = true) :
    ∃ x ∈ R.slot.list, x.out = false ∧ ∃ R' ∈ blks false (W.step (.flush pol)).i, R'.id = R.id ∧
      ∃ c', ⟨x.b, x.k, false, c'⟩ ∈ R'.slot.list ∧ Kept W.σ x.c c' (W.flushLog pol) := by
  have po : ∀ v : JV, typeOf v ≠ .object ∨ callable v = true → plainObject v = false := fun v hv => by
    unfold plainObject
    rcases hv with hv | hv
    · cases ht : typeOf v <;> first | rfl | exact absurd ht hv
    · rw [hv]; simp
  exact key_same h pol hR hs hh hb hm hk fun _ => ⟨po _ h1, po _ h2⟩

/-- **A block runs in a flush exactly when a signal that its tests read has changed** (sec-createifblock,
    sec-createkeyblock), if it is still rendered after the traversal. -/
theorem block_runs_iff {t : Tpl} {σ : Store} {W : World} (h : Reach t σ W) (pol : Nat → Nat → Bool) {R : Rec} (hR : R ∈ blks true W.i)
    (hl : ∃ R1 ∈ blks false (W.trav pol).i, R1.id = R.id) : .begin R.id ∈ W.flushLog pol ↔ dirty W.σ R.ms = true := by
  have hi := reach_inv h
  refine ⟨fun hb => ?_, fun hd => ?_⟩
  · obtain ⟨_, _, P⟩ := flush_part hi hR hb (by simp [isB]); exact P.dirty
  · obtain ⟨R1, h1, h2⟩ := hl
    obtain ⟨n, _, _, l1, l2, e, _, _⟩ := upd_step W.σ pol W.i W.n hi.nd hi.lt R hR R1 h1 h2
    refine List.mem_append_left _ ?_
    unfold World.trav
    rw [e]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    simp only [Rec.inst, upd]; rw [ite_eq_left hd]
    split
    · simp [runLog]
    · split <;> simp [runLog]

end SvelteRender.Pkg09ControlFlow07
