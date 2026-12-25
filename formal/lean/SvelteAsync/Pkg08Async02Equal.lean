/-
  Annex D.9 (SvelteAsync), work package 08-async-02: a run of an async derived that resolves to the
  value that the derived has does not evaluate its readers again (async.derived.equal).

  `Same` is an invariant of a whole input: it is preserved by the validation of every batch and of the
  content that does not show yet, by commits, merges and reveals, and none of them starts an
  evaluation of the reader.
-/
import SvelteAsync.Pkg08Async02Upd

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Expression `j`, whose content shows with the committed value `c`, depends only on the async
  derived `k`, whose current value is `v` (async.derived.equal): `c` read `k` and nothing else, with the value
  `v`; the committed value of `k` is `v`; in every open batch, `k` has no value other than `v`, and no
  evaluation of `j` has started. -/
structure Same (A : App V) (st : St V) (k j : Nat) (v : V) (c : Shown V) : Prop where
  jlt : j < A.nA
  jrev : A.pb j ∈ st.rev
  shownJ : st.shown j = some c
  deps : ∀ p ∈ c.deps, p = (.asy k, v)
  dep : c.deps ≠ []
  shownK : ∃ ck, st.shown k = some ck ∧ ck.val = v
  runsK : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.rid.expr = k → r.out = none ∨ r.out = some v
  runsJ : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.rid.expr = j → r.blk = true

/-- A program that first reads `key` does not run to its end while `key` has no value. -/
theorem run_first {po po' : Key → Option V} {p : KProg V} {key : Key} {x y : V} {d : List (Key × V)}
    (h : p.run po = some ((key, x) :: d, y)) (hn : po' key = none) : p.run po' = none := by
  cases p with
  | pure v => simp [KProg.run] at h
  | read k0 f =>
    unfold KProg.run at h ⊢
    cases hk : po k0 with
    | none => simp [hk] at h
    | some z =>
      cases hr : (f z).run po with
      | none => simp [hk, hr] at h
      | some q =>
        obtain ⟨d', v'⟩ := q
        simp only [hk, hr, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
        obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := h
        simp [hn]

/-- In a batch whose runs of `k` are pending or gave `v` and that has no started run of `j`, the
  validation of `j` starts nothing: if `k` has a value, it is the one that the committed value of `j`
  read; if `k` is pending, `j` waits for it. -/
theorem jEv_same {A : App V} {st : St V} (h : Base A st) {k j : Nat} {v : V} {c : Shown V}
    (hrev : A.pb j ∈ st.rev) (hsj : st.shown j = some c) (hd : ∀ p ∈ c.deps, p = (.asy k, v))
    (hsk : ∃ ck, st.shown k = some ck ∧ ck.val = v) (s sOwn : Nat → V) (b : Batch V)
    (hk : ∀ r ∈ b.runs, r.rid.expr = k → r.out = none ∨ r.out = some v)
    (hj : ∀ r ∈ b.runs, r.rid.expr = j → r.blk = true) :
    (∀ r q cu, .start r q cu ∉ jEv A st s sOwn b j) ∧
      ∀ r ∈ (revalJ A st s sOwn b j).1.runs, r ∈ b.runs ∨ r.blk = true := by
  -- the value of `k` in the batch, in both oracles
  have hbO : ∀ σ, bO A st σ b (.asy k) = none ∨ bO A st σ b (.asy k) = some v := by
    intro σ
    simp only [bO]
    cases hr : ownRun b.runs k with
    | some r => have ⟨hm, he⟩ := ownRun_mem hr; exact hk r hm he
    | none => obtain ⟨ck, hck, rfl⟩ := hsk; exact .inr (by simp [hck])
  have hsame : ∀ σ σ', bO A st σ b (.asy k) = bO A st σ' b (.asy k) := fun _ _ => rfl
  -- when `j` depends on a change of the batch, `k` is pending in it, and a new run is blocked
  have hblk : cokJ A st sOwn b j = false → ∀ rid : Rid, rid.expr = j → (mkRun A (bO A st s b) rid).blk = true := by
    intro hc rid hrid
    unfold cokJ at hc
    rw [hsj] at hc
    simp only at hc
    obtain ⟨_, _, po, hpo⟩ := h.shownWF j c hsj
    cases hcd : c.deps with
    | nil => rw [hcd] at hc; simp [cons] at hc
    | cons p ps =>
      have hp := hd p (by rw [hcd]; exact List.mem_cons_self)
      have hn : bO A st sOwn b (.asy k) = none := by
        rcases hbO sOwn with h' | h'
        · exact h'
        · exfalso
          have : cons (bO A st sOwn b) c.deps = true := by
            rw [cons_iff]
            intro q hq
            rw [hd q hq]; exact h'
          rw [this] at hc; cases hc
      rw [hcd, hp] at hpo
      have := run_first (po' := bO A st s b) hpo (by rw [hsame s sOwn]; exact hn)
      unfold mkRun
      rw [hrid, this]
  unfold revalJ jEv
  rw [ite_eq_left hrev, ite_eq_left hrev]
  cases hr : ownRun b.runs j with
  | some r =>
    have ⟨hm, he⟩ := ownRun_mem hr
    have hb := hj r hm he
    have hdr : dropEv r = [] := by simp [dropEv, hb]
    simp only
    split
    · exact ⟨by simp [hdr], fun x hx => .inl (List.mem_filter.1 hx).1⟩
    · rename_i hnc
      have hc : cokJ A st sOwn b j = false := by simpa [hb] using hnc
      split
      · exact ⟨by simp, fun x hx => .inl hx⟩
      · have hbl := hblk hc ⟨b.id, j, b.nseq⟩ rfl
        simp only [hbl, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [hdr, startEv, hbl], fun x hx => ?_⟩
        simp only [addRun, dropJ, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact .inl (List.mem_filter.1 hx).1
        · exact .inr hbl
  | none =>
    simp only
    split
    · exact ⟨by simp, fun x hx => .inl hx⟩
    · rename_i hnc
      have hbl := hblk (by simpa using hnc) ⟨b.id, j, b.nseq⟩ rfl
      refine ⟨by simp [startEv, hbl], fun x hx => ?_⟩
      simp only [addRun, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact .inl hx
      · exact .inr hbl

/-- The validation of a batch keeps `Same` and starts no evaluation of `j`. -/
theorem bEv_same {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {k j : Nat} {v : V} {c : Shown V}
    (hS : Same A st k j v c) {b : Batch V} (hb : b ∈ st.bs) :
    (∀ r q cu, .start r q cu ∈ (bEv A st b).2 → r.expr ≠ j) ∧
    (∀ r ∈ (revalB A st b).1.runs, (r.rid.expr = k → r.out = none ∨ r.out = some v) ∧ (r.rid.expr = j → r.blk = true)) := by
  have hrev : (revalB A st b).1 = (bEv A st b).1 := (bEv_fst A st b A.nA).symm
  rw [hrev]
  unfold bEv
  suffices hgen : ∀ n p, p = (List.range n).foldl
      (fun (acc : Batch V × List (LEv V)) j => ((revalJ A st (view A st b) (ownView A st b) acc.1 j).1,
        acc.2 ++ jEv A st (view A st b) (ownView A st b) acc.1 j)) (b, []) →
      (∀ r q cu, .start r q cu ∈ p.2 → r.expr ≠ j) ∧
      (∀ r ∈ p.1.runs, (r.rid.expr = k → r.out = none ∨ r.out = some v) ∧ (r.rid.expr = j → r.blk = true)) from
    hgen A.nA _ rfl
  intro n
  induction n with
  | zero =>
    rintro p rfl
    exact ⟨by simp, fun r hr => ⟨hS.runsK b hb r hr, hS.runsJ b hb r hr⟩⟩
  | succ n ih =>
    intro p' hp'
    have hsp := revalB_fold A hA st (view A st b) (ownView A st b) h.shownWF n b (h.runs b hb) (h.nd b hb)
    rw [List.range_succ, List.foldl_append] at hp'
    simp only [List.foldl] at hp'
    generalize hp0 : (List.range n).foldl _ (b, []) = p at hp'
    subst hp'
    obtain ⟨h1, h2⟩ := ih p hp0.symm
    have hwf := hsp.wf
    have hnd := hsp.nd
    rw [← bEv_fst A st b n, hp0] at hwf hnd
    have hJ := revalJ_spec A hA st (view A st b) (ownView A st b) p.1 n (h.shownWF n) hwf hnd
    obtain ⟨g1, _⟩ := jEv_spec A st (view A st b) (ownView A st b) p.1 n
    by_cases hnj : n = j
    · subst hnj
      obtain ⟨e1, e2⟩ := jEv_same h hS.jrev hS.shownJ hS.deps hS.shownK (view A st b) (ownView A st b) p.1
        (fun r hr => (h2 r hr).1) (fun r hr => (h2 r hr).2)
      refine ⟨fun r q cu he => ?_, fun r hr => ⟨fun hrk => ?_, fun hrj => ?_⟩⟩
      · rcases List.mem_append.1 he with he | he
        · exact h1 r q cu he
        · exact absurd he (e1 r q cu)
      · rcases hJ.runs r hr with h' | ⟨_, _, h'⟩
        · exact (h2 r h').1 hrk
        · exact .inl h'
      · rcases e2 r hr with h' | h'
        · exact (h2 r h').2 hrj
        · exact h'
    · refine ⟨fun r q cu he => ?_, fun r hr => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact h1 r q cu he
        · obtain ⟨_, a2, _⟩ := (g1 _ he).2 r q cu rfl
          rw [a2]; exact hnj
      · rcases hJ.runs r hr with h' | ⟨h', _, h''⟩
        · exact h2 r h'
        · exact ⟨fun _ => .inl h'', fun hrj => absurd (by rw [h'] at hrj; exact hrj) hnj⟩

/-- A validation keeps `Same` and starts no evaluation of `j`. -/
theorem same_revalAll {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {k j : Nat} {v : V} {c : Shown V}
    (hS : Same A st k j v c) :
    Same A (revalAll A st) k j v c ∧ ∀ r q cu, .start r q cu ∈ allEv A st → r.expr ≠ j := by
  refine ⟨⟨hS.jlt, hS.jrev, hS.shownJ, hS.deps, hS.dep, hS.shownK, ?_, ?_⟩, ?_⟩
  · intro b' hb' r hr
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ((bEv_same hA h hS hb).2 r hr).1
  · intro b' hb' r hr
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ((bEv_same hA h hS hb).2 r hr).2
  · intro r q cu he hrj
    unfold allEv at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
      exact (bEv_same hA h hS hb).1 r q cu he hrj
    · obtain ⟨_, _, _, x, hx, rfl, _⟩ := ((hEv_spec A hA h).1 _ he).2 r q cu rfl
      have := (revalAll_base A hA st h).hact x hx
      rw [hrj] at this
      exact this.2 hS.jrev

/-- An operation of settlement keeps `Same`: a commit makes `v` the committed value of `k` again and
  commits no run of `j`. -/
theorem same_advOp {A : App V} {st st' : St V} {evs : List (LEv V)} (h : Base A st) {k j : Nat} {v : V}
    {c : Shown V} (hS : Same A st k j v c) (hkrev : A.pb k ∈ st.rev) (he : advOp A st = some (st', evs)) :
    Same A st' k j v c := by
  rcases advOp_cases he with ⟨a, d, ha, hd, _, rfl, _⟩ | ⟨d, hd, hrd, _, rfl, _⟩ | ⟨U, hU, rfl, _⟩
  · have hsub : ∀ b' ∈ (mergeSt A st a d).bs, ∀ r ∈ b'.runs, ∃ x ∈ st.bs, r ∈ x.runs := by
      intro b' hb' r hr
      obtain ⟨_, y, hy, hxy, _⟩ := mergeSt_origin ha hd hb' hr
      exact ⟨y, hy, hxy⟩
    refine ⟨hS.jlt, hS.jrev, hS.shownJ, hS.deps, hS.dep, hS.shownK, ?_, ?_⟩
    · intro b' hb' r hr
      obtain ⟨y, hy, hr⟩ := hsub b' hb' r hr
      exact hS.runsK y hy r hr
    · intro b' hb' r hr
      obtain ⟨y, hy, hr⟩ := hsub b' hb' r hr
      exact hS.runsJ y hy r hr
  · have hready : ∀ r ∈ d.runs, r.out.isSome = true := by simpa [ready, List.all_eq_true] using hrd
    refine ⟨hS.jlt, hS.jrev, ?_, hS.deps, hS.dep, ?_, fun b' hb' => hS.runsK b' (List.mem_filter.1 hb').1,
      fun b' hb' => hS.runsJ b' (List.mem_filter.1 hb').1⟩
    · simp only [commitB, commitShown]
      cases hr : ownRun d.runs j with
      | none => exact hS.shownJ
      | some r =>
        have ⟨hm, he⟩ := ownRun_mem hr
        have h1 := (h.runs d hd r hm).1 (hS.runsJ d hd r hm he)
        have h2 := hready r hm
        rw [h1] at h2; cases h2
    · simp only [commitB, commitShown]
      cases hr : ownRun d.runs k with
      | none => exact hS.shownK
      | some r =>
        have ⟨hm, he⟩ := ownRun_mem hr
        rcases hS.runsK d hd r hm he with h1 | h1
        · simp only [h1]; exact hS.shownK
        · simp only [h1]; exact ⟨_, rfl, rfl⟩
  · obtain ⟨_, _, hUr, _, _⟩ := readyB_spec hU
    have hne : ∀ i, A.pb i ∈ st.rev → A.pb i ≠ U := fun i hi he => hUr (he ▸ hi)
    refine ⟨hS.jlt, List.mem_cons_of_mem _ hS.jrev, ?_, hS.deps, hS.dep, ?_, hS.runsK, hS.runsJ⟩
    · simp only [revealB, revealShown, hne j hS.jrev, ↓reduceIte]
      exact hS.shownJ
    · simp only [revealB, revealShown, hne k hkrev, ↓reduceIte]
      exact hS.shownK

theorem same_ungate {A : App V} {st : St V} (crt : List Nat) {k j : Nat} {v : V} {c : Shown V}
    (h : Same A st k j v c) : Same (ungate A crt) st k j v c :=
  ⟨h.jlt, h.jrev, h.shownJ, h.deps, h.dep, h.shownK, h.runsK, h.runsJ⟩

theorem same_of_ungate {A : App V} {st : St V} (crt : List Nat) {k j : Nat} {v : V} {c : Shown V}
    (h : Same (ungate A crt) st k j v c) : Same A st k j v c :=
  ⟨h.jlt, h.jrev, h.shownJ, h.deps, h.dep, h.shownK, h.runsK, h.runsJ⟩

/-- The ledger grows by events that start no evaluation of `j`. -/
def Quiet (j : Nat) (l l' : List (LEv V)) : Prop :=
  ∃ ext, l' = l ++ ext ∧ ∀ r q cu, .start r q cu ∈ ext → r.expr ≠ j

theorem Quiet.trans {j : Nat} {l1 l2 l3 : List (LEv V)} (h1 : Quiet j l1 l2) (h2 : Quiet j l2 l3) : Quiet j l1 l3 := by
  obtain ⟨e1, rfl, g1⟩ := h1
  obtain ⟨e2, rfl, g2⟩ := h2
  refine ⟨e1 ++ e2, by simp, fun r q cu h => ?_⟩
  rcases List.mem_append.1 h with h | h
  · exact g1 r q cu h
  · exact g2 r q cu h

theorem same_reval {A : App V} (hA : A.WF) {co : Core V} (h : Base A co.st) {k j : Nat} {v : V} {c : Shown V}
    (hS : Same A co.st k j v c) : Same A (co.reval A).st k j v c ∧ Quiet j co.led (co.reval A).led := by
  obtain ⟨h1, h2⟩ := same_revalAll (wf_ungate hA co.crt) (base_ungate co.crt h) (same_ungate co.crt hS)
  exact ⟨same_of_ungate _ h1, _, rfl, h2⟩

theorem same_stab {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} {k j : Nat} {v : V} {c : Shown V} :
    ∀ (n : Nat) (co : Core V), Post A F co → A.pb k ∈ co.st.rev → Same A co.st k j v c →
      Same A (co.stab A n).st k j v c ∧ Quiet j co.led (co.stab A n).led
  | 0, co, _, _, hS => ⟨hS, [], by simp [Core.stab], by simp⟩
  | n + 1, co, P, hk, hS => by
    simp only [Core.stab]
    cases he : advOp A co.st with
    | none => exact ⟨hS, [], by simp, by simp⟩
    | some p =>
      obtain ⟨st', evs⟩ := p
      have M := post_advOp hA P he
      have hS' := same_advOp P.base hS hk he
      have hk' : A.pb k ∈ st'.rev := by
        rcases advOp_cases he with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
        · exact hk
        · exact hk
        · exact List.mem_cons_of_mem _ hk
      obtain ⟨g1, g2⟩ := same_reval hA (co := ⟨st', co.crt, co.led ++ evs⟩) M.base hS'
      obtain ⟨g3, g4⟩ := same_stab hA n _ (mid_reval hA M) hk' g1
      refine ⟨g3, Quiet.trans ⟨evs, rfl, fun r q cu h => ?_⟩ (g2.trans g4)⟩
      obtain ⟨_, _, _, _, hh⟩ := advOp_evs he _ h
      cases hh

/-- **A run of an async derived that resolves to the current value of the derived evaluates none of
  the reactions that depend only on it again** (async.derived.equal). In a reachable state, let the
  shown value `c` of expression `j` have read only the async derived `k`, whose current value is `v`
  (`Same`; no evaluation of `j` is under way). If the promise of a run of `k` fulfills with `v` (or
  the promise of a run of another expression with any value), then
  during the whole input, in every batch, with the commits and merges that it causes, no evaluation
  of `j` starts, neither with the new value nor with the current one, and `j` still shows `c`, the
  value of the same run.

  This is only a part of async.derived.equal: `Same` requires that no open batch has another value of
  `k` or a started evaluation of `j`. When the current value of `k` is one that an open batch gives it
  (sec-async-batch-view), the machine does evaluate `j` again, which the requirement forbids
  (`Examples.equal_in_batch_restarts`). -/
theorem derived_equal {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {k j : Nat} {v : V} {c : Shown V} (hS : Same A s.st k j v c) {r : Rid} {w : V}
    (hw : r.expr = k → outcome op s.st r w = v) :
    let s' := pstep A op s (.input (.resolve r w))
    Quiet j s.led s'.led ∧ s'.st.shown j = some c ∧ (∀ x ∈ runsOf s'.st, x.rid.expr = j → x.blk = true) ∧
      ∀ e ∈ s'.cur, e.1.expr ≠ j := by
  intro s'
  have P := (preach_inv hA h).post
  -- the unit of `k` shows its content
  have hkrev : A.pb k ∈ s.st.rev := by
    obtain ⟨_, _, po, hpo⟩ := P.base.shownWF j c hS.shownJ
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hS.dep
    have := KProg.run_reads (hA.reads j) hpo p hp
    rw [hS.deps p hp] at this
    exact anc_in_rev P.base.revTop (this k rfl).2 hS.jrev
  have M := mid_pre h P (.resolve r w)
  have hS0 : Same A (s.core.pre op (.resolve r w)).st k j v c := by
    have hsh := pre_shown s.st (.resolve r (outcome op s.st r w))
    have hcur : ∀ b' ∈ (Full.pre s.st (.resolve r (outcome op s.st r w))).bs, ∀ x ∈ b'.runs,
        ∃ b ∈ s.st.bs, ∃ y ∈ b.runs, x = resolveRun r (outcome op s.st r w) y ∨ x = y := by
      intro b' hb' x hx
      rw [pre_resolve] at hb'
      split at hb'
      · simp only [resolveSt] at hb'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨b, hb, y, hy, .inl rfl⟩
      · exact ⟨b', hb', x, hx, .inr rfl⟩
    refine ⟨hS.jlt, by show A.pb j ∈ (Full.pre s.st _).rev; rw [hsh.2]; exact hS.jrev,
      by show (Full.pre s.st _).shown j = _; rw [hsh.1]; exact hS.shownJ, hS.deps, hS.dep,
      by show ∃ ck, (Full.pre s.st _).shown k = some ck ∧ _; rw [hsh.1]; exact hS.shownK, ?_, ?_⟩
    · intro b' hb' x hx hxk
      obtain ⟨b, hb, y, hy, rfl | rfl⟩ := hcur b' hb' x hx
      · rw [(resolveRun_same r _ y).1] at hxk
        cases hh : hit r y
        · rw [resolveRun_id hh]; exact hS.runsK b hb y hy hxk
        · rw [resolveRun_hit hh, hw ((hit_spec hh).1 ▸ hxk)]; exact .inr rfl
      · exact hS.runsK b hb x hy hxk
    · intro b' hb' x hx hxj
      obtain ⟨b, hb, y, hy, rfl | rfl⟩ := hcur b' hb' x hx
      · rw [(resolveRun_same r _ y).1] at hxj
        rw [(resolveRun_same r _ y).2.2]
        exact hS.runsJ b hb y hy hxj
      · exact hS.runsJ b hb x hy hxj
  have hq0 : Quiet j s.led (s.core.pre op (.resolve r w)).led := by
    refine ⟨_, rfl, fun r' q cu h => ?_⟩
    obtain ⟨_, _, h⟩ := List.mem_map.1 h
    cases h
  obtain ⟨hS1, hq1⟩ := same_reval hA M.base hS0
  have hS2 : Same A ((s.core.pre op (.resolve r w)).settle A).st k j v c ∧
      Quiet j ((s.core.pre op (.resolve r w)).reval A).led ((s.core.pre op (.resolve r w)).settle A).led := by
    refine same_stab hA _ _ (mid_reval hA M) ?_ hS1
    show A.pb k ∈ (Full.pre s.st _).rev
    rw [(pre_shown _ _).2]; exact hkrev
  obtain ⟨hS2, hq2⟩ := hS2
  have P2 := (preach_inv hA (.step (.input (.resolve r w)) h)).post
  have hcurNow : ∀ x q, (x, q) ∈ curNow A ((s.core.pre op (.resolve r w)).settle A).st → x.expr ≠ j := by
    intro x q hx hxj
    obtain ⟨b, hb, y, hy, rfl, hl, _⟩ := mem_curNow.1 hx
    simp only [curLive, extraEval, hxj, hS2.shownJ, Bool.and_eq_true, List.any_eq_true] at hl
    obtain ⟨⟨_, _, p, hp, hy'⟩, _⟩ := hl
    rw [hS2.deps p hp] at hy'
    have hb' : ∀ y', bO A ((s.core.pre op (.resolve r w)).settle A).st
        (ownView A ((s.core.pre op (.resolve r w)).settle A).st b) b (.asy k) = some y' → y' = v := by
      intro y' hy''
      simp only [bO] at hy''
      cases hr : ownRun b.runs k with
      | some r' =>
        rw [hr] at hy''
        have ⟨hm, he⟩ := ownRun_mem hr
        rcases hS2.runsK b hb r' hm he with h1 | h1
        · simp only [h1] at hy''; cases hy''
        · simp only [h1] at hy''; exact (Option.some.inj hy'').symm
      | none =>
        rw [hr] at hy''
        obtain ⟨ck, hck, rfl⟩ := hS2.shownK
        rw [hck] at hy''; exact (Option.some.inj hy'').symm
    split at hy'
    · rename_i y' hy''
      rw [hb' y' hy''] at hy'
      simp at hy'
    · cases hy'
  refine ⟨(hq0.trans (hq1.trans hq2)).trans ⟨_, rfl, fun r' q cu h => ?_⟩, hS2.shownJ, fun x hx hxj => ?_, fun e he => ?_⟩
  · simp only [curEv, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, h⟩ | ⟨n, hn, h⟩
    · cases h
    · cases h; exact hcurNow n.1 n.2 (List.mem_filter.1 hn).1
  · rcases cur_iff.2 hx with ⟨b, hb, hx⟩ | hx
    · exact hS2.runsJ b hb x hx hxj
    · have := (P2.base.hact x hx).2
      rw [hxj] at this
      exact absurd hS2.jrev this
  · exact hcurNow e.1 e.2.1 ((preach_inv hA (.step (.input (.resolve r w)) h)).cur1 e he)

end SvelteAsync.Full.Pkg08Async02
