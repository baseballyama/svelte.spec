/-
  Annex D.9 (SvelteAsync), work package 08-async-02: the theorems on values, re-evaluation, script
  steps, independence and `$effect.pending()`.
-/
import SvelteAsync.Pkg08Async02Reach

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Values (async.expr.value) -/

/-- **The value used for an async expression is the fulfillment value of the promise of its run**
  (async.expr.value). For every order of the inputs, in every reachable state:
  * the committed value of every async expression `j`, which the DOM and its readers show, is the
    value with which the promise of a run of `j` fulfilled (`FulfilledBy`: the outcome received while
    that run was pending, for the operand that its request gives); if the awaited operand is not a
    thenable, it is the operand itself;
  * so is the value that an evaluation in any open batch, or in content that does not show yet,
    reads for the async expression `k`. -/
theorem expr_value {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) :
    (∀ j c, s.st.shown j = some c → c.rid.expr = j ∧ FulfilledBy A op es c.rid c.req c.val ∧
      ∀ v, op j c.req = .value v → c.val = v) ∧
    (∀ b ∈ s.st.bs, ∀ σ k x, bO A s.st σ b (.asy k) = some x →
      ∃ r q, r.expr = k ∧ FulfilledBy A op es r q x ∧ ∀ v, op k q = .value v → x = v) ∧
    (∀ k x, hO A s.st s.st.held (.asy k) = some x →
      ∃ r q, r.expr = k ∧ FulfilledBy A op es r q x ∧ ∀ v, op k q = .value v → x = v) := by
  have P := (preach_inv hA h).post
  have hval : ∀ r q x, FulfilledBy A op es r q x → ∀ v, op r.expr q = .value v → x = v := by
    rintro r q x ⟨_, w, _, _, _, _, _, rfl⟩ v hv
    rw [hv]; rfl
  have hsh : ∀ j c, s.st.shown j = some c → c.rid.expr = j ∧ FulfilledBy A op es c.rid c.req c.val :=
    fun j c hc => ⟨(P.base.shownWF j c hc).2.1, (P.shown j c hc).1⟩
  have hrun : ∀ k r x, Cur s.st r → r.rid.expr = k → r.out = some x →
      ∃ r q, r.expr = k ∧ FulfilledBy A op es r q x ∧ ∀ v, op k q = .value v → x = v := by
    rintro k r x hr rfl hx
    have hf := (P.val r hr x hx).1
    exact ⟨r.rid, r.req, rfl, hf, hval _ _ _ hf⟩
  have hshown : ∀ k x, (s.st.shown k).map (·.val) = some x →
      ∃ r q, r.expr = k ∧ FulfilledBy A op es r q x ∧ ∀ v, op k q = .value v → x = v := by
    intro k x hx
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨h1, h2⟩ := hsh k c hc
    exact ⟨c.rid, c.req, h1, h2, h1 ▸ hval _ _ _ h2⟩
  refine ⟨fun j c hc => ?_, fun b hb σ k x hx => ?_, fun k x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hsh j c hc
    exact ⟨h1, h2, h1 ▸ hval _ _ _ h2⟩
  · simp only [bO] at hx
    cases hr : ownRun b.runs k with
    | none => rw [hr] at hx; exact hshown k x hx
    | some r =>
      rw [hr] at hx
      have ⟨hm, he⟩ := ownRun_mem hr
      exact hrun k r x (.inl ⟨b, hb, hm⟩) he hx
  · simp only [hO] at hx
    split at hx
    · exact hshown k x hx
    · cases hr : ownRun s.st.held k with
      | none => rw [hr] at hx; cases hx
      | some r =>
        rw [hr] at hx
        have ⟨hm, he⟩ := ownRun_mem hr
        exact hrun k r x (.inr hm) he hx

/-- **A promise settles once** (async.expr.value, sec-settlerun step 1): once the ledger records the
  settlement of evaluation `r`, it is never pending again, so a later input for its promise changes
  no value. -/
theorem settled_once {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {r : Rid} {q v : V} (hr : .settle r q v false ∈ s.led) :
    pendingRid s.st r = false ∧ ∀ w, Full.pre s.st (.resolve r (outcome op s.st r w)) = s.st := by
  have P := (preach_inv hA h).post
  have hp : pendingRid s.st r = false := by
    cases hp : pendingRid s.st r
    · rfl
    · obtain ⟨x, hx, hh⟩ := (pendingRid_iff _ _).1 hp
      obtain ⟨h1, _, h3⟩ := hit_spec hh
      have := (P.done r q v hr).2 x (cur_iff.2 hx) h1
      rw [h3] at this; cases this
  exact ⟨hp, fun w => by rw [pre_resolve, hp]; rfl⟩

/-! ## Coherence of what is shown -/

theorem shown_real {A : App V} {st : St V} (I : Base A st) {j : Nat} (hj : j < A.nA) (hact : A.pb j ∈ st.rev) :
    ∃ c, st.shown j = some c ∧ (∀ q ∈ c.deps, K A st q.1 = q.2) ∧ c.req = (A.req j).eval (K A st) := by
  obtain ⟨c, hc, hcc⟩ := I.coh j hj hact
  have hdeps : ∀ q ∈ c.deps, K A st q.1 = q.2 := by
    intro q hq
    simpa using (cons_iff _ _).1 hcc q hq
  obtain ⟨_, _, po, hpo⟩ := I.shownWF j c hc
  exact ⟨c, hc, hdeps, KProg.run_total_eq (KProg.run_cons (po' := fun k => some (K A st k)) hpo
    (fun q hq => by simp [hdeps q hq]))⟩

/-- **The DOM is rendered from one state** (async.expr.update, async.expr.value): in every reachable
  state, the DOM is the template rendered with the committed values of the sources and of the async
  expressions, and no value is missing. -/
theorem dom_real {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {d : List (DTok V)} (hd : dom A s.st = some d) :
    d = renderO A.snip (PK A s.st) (fun B => decide (B ∈ s.st.rev)) A.tmpl 0 ∧ DTok.val none ∉ d := by
  have I := (preach_inv hA h).post.base
  have h0 : 0 ∈ s.st.rev := by
    by_cases h0 : 0 ∈ s.st.rev
    · exact h0
    · simp [dom, h0] at hd
  simp only [dom, h0, ↓reduceIte, Option.some.injEq] at hd
  subst hd
  exact render_coh I h0 A.tmpl 0 [] [] rfl (by simp) hA.tmpl

/-! ## Script steps (async.script.sequential) -/

/-- `steps` are the steps of a script, in order: each step is a gate of every later one
  (sec-async-script-steps, sec-runscriptsteps). -/
def Script (A : App V) (steps : List Nat) : Prop :=
  ∀ pre j post, steps = pre ++ j :: post → ∀ g ∈ pre, g ∈ A.gate j

/-- **The steps of a script run in order** (async.script.sequential). For every order of the
  inputs, in the history of evaluations (the ledger) of every reachable state, each start of an
  evaluation of step `j` of a script, in particular the first one, which creates it, comes after the
  settlement of a run of every step declared before `j`. -/
theorem script_sequential {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {steps : List Nat} (hs : Script A steps) {pre post : List Nat} {j : Nat}
    (hj : steps = pre ++ j :: post) {l1 l2 : List (LEv V)} {r : Rid} {q : V} {cu : Bool}
    (hl : s.led = l1 ++ .start r q cu :: l2) (hr : r.expr = j) :
    ∀ g ∈ pre, ∃ r' q' v, r'.expr = g ∧ .settle r' q' v false ∈ l1 := by
  intro g hg
  obtain ⟨r', q', v, h1, h2⟩ := (preach_inv hA h).post.seq l1 l2 r q cu hl g (by rw [hr]; exact hs pre j post hj g hg)
  exact ⟨r', q', v, h2, h1⟩

/-- **The next step runs once the earlier ones have settled** (async.script.sequential): in every
  reachable state, a step `j` of content that does not show yet whose gates all have a value has
  been evaluated: its run has started, or it waits only for a pending async value that it reads. -/
theorem script_progress {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {j : Nat} (hj : j < A.nA) (hp : A.pb j ∉ s.st.rev)
    (hg : ∀ g ∈ A.gate j, (hO A s.st s.st.held (.asy g)).isSome = true) :
    ∃ r, ownRun s.st.held j = some r ∧
      (r.blk = true → (A.req j).run (hO A s.st s.st.held) = none) := by
  obtain ⟨r, hr, hok⟩ := (preach_inv hA h).post.validH j hj hp
  refine ⟨r, hr, fun hb => ?_⟩
  have ⟨_, he⟩ := ownRun_mem hr
  simp only [okHeld, hb, ↓reduceIte, he, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff] at hok
  rcases hok with hok | hok
  · exfalso
    have : gateOk (ungate A s.core.crt) (hO (ungate A s.core.crt) s.st s.st.held) j = true := by
      simp only [gateOk, List.all_eq_true]
      intro g hg'
      exact hg g (mem_gate_ungate hg').2
    rw [this] at hok; cases hok
  · have hn : ((ungate A s.core.crt).req j).run (hO (ungate A s.core.crt) s.st s.st.held) = none := by simpa using hok
    exact hn

/-! ## Independence (async.derived.independent) -/

/-- **Async deriveds are independent once created** (async.derived.independent). Let `j` be an async
  derived that has been created: an evaluation of it has started. In every reachable state, so after
  every change, before anything else settles:
  * in content that does not show yet, `j` has a current run, and in every open batch the run of `j`,
    if the batch evaluates it, is current; it has started unless its expression itself reads another
    async value `k` that is still pending there (then it waits for `k`);
  * in particular, if the expression reads no async value, its run has always started: it never
    waits for another async derived to settle, even one declared before it. -/
theorem derived_independent {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {j : Nat} (hc : ∃ r q, .start r q false ∈ s.led ∧ r.expr = j) :
    (A.pb j ∉ s.st.rev → ∃ r, ownRun s.st.held j = some r ∧ (r.blk = true →
      ∃ k < j, (A.req j).waitsOn (hO A s.st s.st.held) = some (.asy k) ∧
        ∃ r', ownRun s.st.held k = some r' ∧ r'.out = none)) ∧
    (∀ b ∈ s.st.bs, ∀ r, ownRun b.runs j = some r → r.blk = true →
      ∃ k < j, (A.req j).waitsOn (bO A s.st (view A s.st b) b) = some (.asy k) ∧
        ∃ r', ownRun b.runs k = some r' ∧ r'.out = none) ∧
    ((A.req j).Reads (fun key => ∃ x, key = .sig x) →
      (A.pb j ∉ s.st.rev → ∃ r, ownRun s.st.held j = some r ∧ r.blk = false) ∧
      ∀ b ∈ s.st.bs, ∀ r, ownRun b.runs j = some r → r.blk = false) := by
  have P := (preach_inv hA h).post
  have I := P.base
  have hcrt : j ∈ s.core.crt := by obtain ⟨r, q, h1, rfl⟩ := hc; exact P.startCrt r q false h1
  have hj := (P.crtLt j hcrt).1
  have hheld : A.pb j ∉ s.st.rev → ∃ r, ownRun s.st.held j = some r ∧
      (r.blk = true → (A.req j).run (hO A s.st s.st.held) = none) := by
    intro hp
    obtain ⟨r, hr, hok⟩ := P.validH j hj hp
    refine ⟨r, hr, fun hb => ?_⟩
    have ⟨_, he⟩ := ownRun_mem hr
    have hg : gateOk (ungate A s.core.crt) (hO (ungate A s.core.crt) s.st s.st.held) j = true := by
      simp [gateOk, ungate, hcrt]
    simp only [okHeld, hb, ↓reduceIte, he, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    rw [hg] at hok
    have hn : ((ungate A s.core.crt).req j).run (hO (ungate A s.core.crt) s.st s.st.held) = none := by simpa using hok
    exact hn
  have hbat : ∀ b ∈ s.st.bs, ∀ r, ownRun b.runs j = some r → r.blk = true →
      A.pb j ∈ s.st.rev ∧ (A.req j).run (bO A s.st (view A s.st b) b) = none := by
    intro b hb r hr hbl
    have ⟨hm, he⟩ := ownRun_mem hr
    have hact := (I.act b hb r hm).2
    rw [he] at hact
    have hok := P.valid b hb j hj hact
    rw [hr] at hok
    have hok := hok.1
    simp only [okRun, hbl, ↓reduceIte, Option.isNone_iff_eq_none, he] at hok
    exact ⟨hact, hok⟩
  have hnosig : ∀ po : Key → Option V, (∀ x, (po (.sig x)).isSome = true) →
      (A.req j).Reads (fun key => ∃ x, key = .sig x) → (A.req j).run po ≠ none := by
    intro po hpo hR hn
    obtain ⟨key, ⟨x, rfl⟩, hk⟩ := KProg.run_none hR hn
    have := hpo x
    rw [hk] at this; cases this
  refine ⟨fun hp => ?_, fun b hb r hr hbl => ?_, fun hR => ⟨fun hp => ?_, fun b hb r hr => ?_⟩⟩
  · obtain ⟨r, hr, hn⟩ := hheld hp
    refine ⟨r, hr, fun hb => ?_⟩
    obtain ⟨key, hw, hP, hk⟩ := KProg.waitsOn_of_run_none (hA.reads j) (hn hb)
    cases key with
    | sig x => simp [hO] at hk
    | asy k =>
      obtain ⟨hkj, hanc⟩ := hP k rfl
      refine ⟨k, hkj, hw, ?_⟩
      simp only [hO] at hk
      split at hk
      · rename_i hkr
        obtain ⟨c, hc, _⟩ := I.coh k (by omega) hkr
        rw [hc] at hk; cases hk
      · rename_i hkr
        obtain ⟨r', hr', _⟩ := P.validH k (by show k < A.nA; omega) hkr
        rw [hr'] at hk
        exact ⟨r', hr', hk⟩
  · obtain ⟨hact, hn⟩ := hbat b hb r hr hbl
    obtain ⟨key, hw, hP, hk⟩ := KProg.waitsOn_of_run_none (hA.reads j) hn
    cases key with
    | sig x => simp [bO] at hk
    | asy k =>
      obtain ⟨hkj, hanc⟩ := hP k rfl
      refine ⟨k, hkj, hw, ?_⟩
      simp only [bO] at hk
      cases hrk : ownRun b.runs k with
      | some r' => rw [hrk] at hk; exact ⟨r', rfl, hk⟩
      | none =>
        rw [hrk] at hk
        obtain ⟨c, hc, _⟩ := I.coh k (by omega) (anc_in_rev I.revTop hanc hact)
        simp [hc] at hk
  · obtain ⟨r, hr, hn⟩ := hheld hp
    refine ⟨r, hr, ?_⟩
    cases hb : r.blk
    · rfl
    · exact absurd (hn hb) (hnosig _ (fun x => rfl) hR)
  · cases hb' : r.blk
    · rfl
    · exact absurd (hbat b hb r hr hb').2 (hnosig _ (fun x => rfl) hR)

/-! ## Values of async deriveds (async.derived.value) -/

/-- **An async derived holds the fulfillment value of its expression** (async.derived.value). In every
  reachable state, for every async derived `j`:
  * if its content shows, `j` has a value, which every reader reads (`K`): the fulfillment value of
    a run whose request is the expression evaluated with the current state;
  * otherwise `j` has a current run; it holds the value of that run exactly when the promise of the
    run has settled (its settlement is in the ledger), and that value is the fulfillment value. So it
    lacks a value only before its first run settles, or while it is evaluated again. -/
theorem derived_value {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {j : Nat} (hj : j < A.nA) :
    (A.pb j ∈ s.st.rev → ∃ c, s.st.shown j = some c ∧ K A s.st (.asy j) = c.val ∧
      c.req = (A.req j).eval (K A s.st) ∧ FulfilledBy A op es c.rid c.req c.val) ∧
    (A.pb j ∉ s.st.rev → ∃ r, ownRun s.st.held j = some r ∧ hO A s.st s.st.held (.asy j) = r.out ∧
      (∀ v, r.out = some v ↔ .settle r.rid r.req v false ∈ s.led) ∧
      ∀ v, r.out = some v → FulfilledBy A op es r.rid r.req v ∧
        ∃ d, (A.req j).run (hO A s.st s.st.held) = some (d, r.req)) := by
  have P := (preach_inv hA h).post
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨c, hc, _, hreq⟩ := shown_real P.base hj hp
    exact ⟨c, hc, by simp [K, hc], hreq, (P.shown j c hc).1⟩
  · obtain ⟨r, hr, hok⟩ := P.validH j hj hp
    have ⟨hm, he⟩ := ownRun_mem hr
    have hO' : hO A s.st s.st.held (.asy j) = r.out := by
      have hr' : ownRun s.st.held j = some r := hr
      have hp' : A.pb j ∉ s.st.rev := hp
      simp [hO, hp', hr']
    refine ⟨r, hr, hO', fun v => ⟨fun hv => (P.val r (.inr hm) v hv).2, fun hv => ?_⟩, fun v hv => ⟨(P.val r (.inr hm) v hv).1, ?_⟩⟩
    · have hs := (P.done _ _ _ hv).2 r (.inr hm) rfl
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hs
      rw [hv', (P.uniq _ _ _ _ _ (P.val r (.inr hm) v' hv').2 hv).2]
    · have hwf := P.base.hruns r hm
      have hb := hwf.not_blk (by rw [hv]; rfl)
      simp only [okHeld, hb, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨po, hpo⟩ := hwf.2 hb
      rw [he] at hpo
      exact ⟨r.deps, KProg.run_cons hpo ((cons_iff _ _).1 hok)⟩

end SvelteAsync.Full.Pkg08Async02
