/-
  Annex D.9 (SvelteAsync), the extended model: asynchronous server rendering and the hydration of
  its result (sec-async-server, sec-async-hydration, sec-annex-d-async-full-ssr).

  The server evaluates the content outside boundaries with a `pending` snippet (the root unit),
  starts every async expression as soon as the async values it reads and the earlier steps of the
  script have settled, and places each value at its position. The outcome of an asynchronous
  operation is a parameter `out j request`, the same on the server and on the client
  (async.hydrate.resolved: "once the client-side async work has produced the same values").
-/
import SvelteAsync.FullTheorems

namespace SvelteAsync.Full

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The values that server rendering computes -/

/-- The value of async expression or async derived `j` on the server and after hydration: the
  outcome of its request evaluated with the initial source values and the values of the earlier
  async signals (sec-async-server-runtime). -/
def sval (A : App V) (out : Nat → V → V) (j : Nat) : V :=
  out j ((A.req j).eval (fun key => match key with
    | .sig x => ov A A.init x
    | .asy k => if _h : k < j then sval A out k else default))
termination_by j

/-- The real world of server rendering, as a total oracle: initial source values and the server
  values of the async signals. (sec-async-server-runtime) -/
def KS (A : App V) (out : Nat → V → V) : Key → V
  | .sig x => ov A A.init x
  | .asy k => if k < A.nA then sval A out k else default

/-- The HTML that awaiting `render()` produces (async.ssr.await-render, async.ssr.pending): the
  template with the server values; every boundary with a `pending` snippet shows the snippet. -/
def ssrAwait (A : App V) (out : Nat → V → V) : List (DTok V) :=
  renderT A.snip (KS A out) (fun j => if j < A.nA ∧ A.pb j = 0 then some (sval A out j) else none)
    (fun B => B == 0) A.tmpl 0

/-! ## The server machine -/

/-- The state of asynchronous server rendering: the request of each started async operation and
  its outcome once settled (sec-async-server-runtime). -/
structure SSt (V : Type) where
  req : Nat → Option V
  val : Nat → Option V

/-- What the server knows: initial source values and the settled async values.
  (sec-async-server-runtime) -/
def sO (A : App V) (s : SSt V) : Key → Option V
  | .sig x => some (ov A A.init x)
  | .asy k => s.val k

/-- Whether `j` can start: it is rendered on the server (not inside a boundary with a `pending`
  snippet, async.ssr.pending), not started, the earlier steps of the script have settled
  (async.ssr.script) and the async values it reads have settled. -/
def sCan (A : App V) (s : SSt V) (j : Nat) : Bool :=
  decide (j < A.nA) && decide (A.pb j = 0) && (s.req j).isNone && gateOk A (sO A s) j &&
    ((A.req j).run (sO A s)).isSome

/-- Start every async operation that can start (async.ssr.concurrent). -/
def sStart (A : App V) (s : SSt V) : SSt V :=
  { s with req := fun j => if sCan A s j then ((A.req j).run (sO A s)).map Prod.snd else s.req j }

/-- The start of server rendering. (sec-async-server-runtime, async.ssr.concurrent) -/
def sInit (A : App V) : SSt V := sStart A { req := fun _ => none, val := fun _ => none }

/-- The operation of `j` settles, in any order (async.ssr.order); its outcome is `out j request`. -/
def sSettle (A : App V) (out : Nat → V → V) (s : SSt V) (j : Nat) : SSt V :=
  match s.req j, s.val j with
  | some q, none => sStart A { s with val := fun k => if k = j then some (out j q) else s.val k }
  | _, _ => s

/-- The states of server rendering, for every order of settlement.
  (sec-async-server-runtime, async.ssr.order) -/
inductive SReach (A : App V) (out : Nat → V → V) : SSt V → Prop where
  | init : SReach A out (sInit A)
  | settle {s : SSt V} (j : Nat) : SReach A out s → SReach A out (sSettle A out s j)

/-- The request of `j` on the server. (sec-async-server-runtime) -/
def sreq (A : App V) (out : Nat → V → V) (j : Nat) : V :=
  (A.req j).eval (fun key => match key with
    | .sig x => ov A A.init x
    | .asy k => if _h : k < j then sval A out k else default)

theorem sval_eq (A : App V) (out : Nat → V → V) (j : Nat) : sval A out j = out j (sreq A out j) := by
  rw [sval]; rfl

/-- The invariants of server rendering. (sec-annex-d-async-full-ssr) -/
structure SInv (A : App V) (out : Nat → V → V) (s : SSt V) : Prop where
  req : ∀ j q, s.req j = some q → j < A.nA ∧ A.pb j = 0 ∧ q = sreq A out j ∧ ∀ g ∈ A.gate j, (s.val g).isSome = true
  val : ∀ j v, s.val j = some v → s.req j ≠ none ∧ v = sval A out j
  start : ∀ j, sCan A s j = false

theorem sO_agree {A : App V} {out : Nat → V → V} {s : SSt V} (hv : ∀ j v, s.val j = some v → v = sval A out j)
    (j : Nat) (q : V) (d : List (Key × V)) (h : (A.req j).run (sO A s) = some (d, q)) (hA : A.WF) :
    q = sreq A out j := by
  unfold sreq
  have hR := KProg.run_reads (hA.lt j) h
  have hdeps := KProg.run_deps h
  have h2 : (A.req j).run (fun key => some ((fun key => match key with
      | .sig x => ov A A.init x
      | .asy k => if _h : k < j then sval A out k else default) key)) = some (d, q) := by
    apply KProg.run_cons h
    intro p hp
    have hp' := hdeps p hp
    cases hk : p.1 with
    | sig x => rw [hk] at hp'; simp only [sO, Option.some.injEq] at hp'; simp [hp']
    | asy k =>
      rw [hk] at hp'
      have hk' : k < j := hR p hp k hk
      simp only [sO] at hp'
      simp [hk', hv k p.2 hp']
  exact KProg.run_total_eq h2

theorem sStart_inv {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V}
    (hreq : ∀ j q, s.req j = some q → j < A.nA ∧ A.pb j = 0 ∧ q = sreq A out j ∧ ∀ g ∈ A.gate j, (s.val g).isSome = true)
    (hval : ∀ j v, s.val j = some v → s.req j ≠ none ∧ v = sval A out j) : SInv A out (sStart A s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j q hq
    simp only [sStart] at hq
    split at hq
    · rename_i hc
      simp only [sCan, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hj, hpb⟩, _⟩, hg⟩, _⟩ := hc
      cases hr : (A.req j).run (sO A s) with
      | none => rw [hr] at hq; cases hq
      | some p =>
        obtain ⟨d, q'⟩ := p
        rw [hr] at hq
        simp only [Option.map_some, Option.some.injEq] at hq
        subst hq
        refine ⟨hj, hpb, sO_agree (fun j v h => (hval j v h).2) j q' d hr hA, ?_⟩
        intro g hgm
        simp only [gateOk, List.all_eq_true] at hg
        exact hg g hgm
    · exact hreq j q hq
  · intro j v hv
    obtain ⟨hne, hv'⟩ := hval j v hv
    refine ⟨?_, hv'⟩
    simp only [sStart]
    split
    · rename_i hc
      simp only [sCan, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      exact absurd hc.1.1.2 hne
    · exact hne
  · intro j
    have hO : sO A (sStart A s) = sO A s := rfl
    cases hc : sCan A s j with
    | false =>
      have hr : (sStart A s).req j = s.req j := by simp [sStart, hc]
      unfold sCan at hc ⊢
      rw [hr, hO]
      exact hc
    | true =>
      have hrun : ((A.req j).run (sO A s)).isSome = true := by
        simp only [sCan, Bool.and_eq_true] at hc; exact hc.2
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hrun
      have hr : (sStart A s).req j = some p.2 := by simp [sStart, hc, hp]
      unfold sCan
      rw [hr]
      simp

theorem sReach_inv {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s) : SInv A out s := by
  induction h with
  | init => exact sStart_inv hA (fun j q hq => by simp at hq) (fun j v hv => by simp at hv)
  | settle j _ ih =>
    unfold sSettle
    cases hq : SSt.req _ j with
    | none => exact ih
    | some q =>
      cases hv : SSt.val _ j with
      | some v => exact ih
      | none =>
        simp only
        apply sStart_inv hA
        · intro k q' hq'
          obtain ⟨h1, h2, h3, h4⟩ := ih.req k q' hq'
          refine ⟨h1, h2, h3, fun g hg => ?_⟩
          have := h4 g hg
          simp only
          split
          · rfl
          · exact this
        · intro k v hk
          simp only at hk ⊢
          split at hk
          · rename_i hkj
            subst hkj
            simp only [Option.some.injEq] at hk
            subst hk
            refine ⟨by rw [hq]; simp, ?_⟩
            rw [sval_eq, (ih.req _ q hq).2.2.1]
          · exact ih.val k v hk

/-- **Every order of settlement gives the same values** (async.ssr.order, async.ssr.await-render):
  in every state of server rendering, a settled async value is the server value `sval`. -/
theorem full_ssr_values {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (j : Nat) (v : V) (hv : s.val j = some v) : v = sval A out j :=
  ((sReach_inv hA h).val j v hv).2

/-- **Script steps run in order on the server** (async.ssr.script, async.script.sequential): an
  async operation is started only once every earlier step of the script has settled. -/
theorem full_ssr_script {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (j : Nat) (q : V) (hq : s.req j = some q) : ∀ g ∈ A.gate j, (s.val g).isSome = true :=
  ((sReach_inv hA h).req j q hq).2.2.2

theorem anc_zero {A : App V} {U : Nat} (h : AncU A U 0) : U = 0 := by
  cases h with
  | refl => rfl
  | up h0 _ => exact absurd rfl h0

/-- **Concurrency on the server** (async.ssr.concurrent, async.ssr.pending): in every state of
  server rendering, an async expression outside the boundaries with a `pending` snippet that has
  not started waits for an earlier async value that has not settled and that it waits for: an
  earlier step of the script (one of its gates), or an async value that its request reads when it
  is evaluated with what the server knows. An expression is therefore never held back by an
  expression it neither reads nor follows in the script. Nothing inside a boundary with a
  `pending` snippet is ever started. -/
theorem full_ssr_concurrent {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s) :
    (∀ j < A.nA, A.pb j = 0 → s.req j = none → ∃ k < j,
      (k ∈ A.gate j ∨ (A.req j).waitsOn (sO A s) = some (.asy k)) ∧ A.pb k = 0 ∧ s.val k = none) ∧
    (∀ j, A.pb j ≠ 0 → s.req j = none ∧ s.val j = none) := by
  have I := sReach_inv hA h
  constructor
  · intro j hj hpb hr
    have hc := I.start j
    simp only [sCan, hj, hpb, hr, decide_true, Option.isNone_none, Bool.true_and, Bool.and_eq_false_iff] at hc
    have key : ∃ k < j, (k ∈ A.gate j ∨ (A.req j).waitsOn (sO A s) = some (.asy k)) ∧
        AncU A (A.pb k) (A.pb j) ∧ sO A s (.asy k) = none := by
      rcases hc with hg | hrun
      · simp only [gateOk, List.all_eq_false, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at hg
        obtain ⟨g, hg, hn⟩ := hg
        exact ⟨g, (hA.gate _ g hg).1, .inl hg, (hA.gate _ g hg).2, hn⟩
      · simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hrun
        obtain ⟨key, hw, hP, hn⟩ := KProg.waitsOn_of_run_none (hA.reads j) hrun
        cases key with
        | sig x => simp [sO] at hn
        | asy k => exact ⟨k, (hP k rfl).1, .inr hw, (hP k rfl).2, hn⟩
    obtain ⟨k, hk, hwhy, hanc, hn⟩ := key
    rw [hpb] at hanc
    exact ⟨k, hk, hwhy, anc_zero hanc, hn⟩
  · intro j hpb
    have hr : s.req j = none := by
      cases hq : s.req j with
      | none => rfl
      | some q => exact absurd (I.req j q hq).2.1 hpb
    refine ⟨hr, ?_⟩
    cases hv : s.val j with
    | none => rfl
    | some v => exact absurd hr (I.val j v hv).1

/-- **Server rendering ends** (async.ssr.await-render): once every started operation has settled,
  every async expression outside the boundaries with a `pending` snippet has its value. -/
theorem full_ssr_progress {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (hset : ∀ j q, s.req j = some q → (s.val j).isSome = true) :
    ∀ j < A.nA, A.pb j = 0 → (s.val j).isSome = true := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj hpb
    cases hq : s.req j with
    | some q => exact hset j q hq
    | none =>
      obtain ⟨k, hk, _, hpk, hn⟩ := (full_ssr_concurrent hA h).1 j hj hpb hq
      have := ih k hk (by omega) hpk
      simp [hn] at this

/-- **The output of server rendering** (async.ssr.order, async.ssr.await-render, async.ssr.pending):
  whatever the order in which the async operations settle, once they have all settled the
  server renders `ssrAwait`: every value at its position, and every boundary with a `pending`
  snippet as its snippet. -/
theorem full_ssr_order {A : App V} (hA : A.WF) {out : Nat → V → V} {s : SSt V} (h : SReach A out s)
    (hset : ∀ j q, s.req j = some q → (s.val j).isSome = true) :
    renderT A.snip (KS A out) s.val (fun B => B == 0) A.tmpl 0 = ssrAwait A out := by
  have I := sReach_inv hA h
  have hval : s.val = fun j => if j < A.nA ∧ A.pb j = 0 then some (sval A out j) else none := by
    funext j
    by_cases hc : j < A.nA ∧ A.pb j = 0
    · simp only [hc, and_self, ↓reduceIte]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (full_ssr_progress hA h hset j hc.1 hc.2)
      rw [hv, I.val j v hv |>.2]
    · simp only [hc, ↓reduceIte]
      cases hv : s.val j with
      | none => rfl
      | some v =>
        obtain ⟨hne, _⟩ := I.val j v hv
        cases hq : s.req j with
        | none => exact absurd hq hne
        | some q => exact absurd ⟨(I.req j q hq).1, (I.req j q hq).2.1⟩ hc
  rw [hval]
  rfl

/-! ## Hydration -/

theorem renderT_congr_revd (snip : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (r1 r2 : Nat → Bool)
    (h : ∀ B, snip B = true → r1 B = r2 B) :
    ∀ (l : List (Tok V)) (d : Nat), renderT snip ko aval r1 l d = renderT snip ko aval r2 l d
  | [], _ => rfl
  | t :: ts, d + 1 => by
    have ih := renderT_congr_revd snip ko aval r1 r2 h ts
    cases t <;> simp [renderT, ih]
  | t :: ts, 0 => by
    have ih := renderT_congr_revd snip ko aval r1 r2 h ts
    cases t with
    | openB B =>
      simp only [renderT]
      by_cases hs : snip B = true
      · rw [h B hs, ih, ih]
      · simp [hs, ih]
    | _ => simp [renderT, ih]

/-- The runs of hydration: mounting on the server output, and then the settlement of held runs with
  the outcomes that the server computed (async.hydrate.resolved). No update happens. -/
inductive HReach (A : App V) (out : Nat → V → V) : St V → Prop where
  | init : HReach A out (init A)
  | step {st : St V} (r : Run V) : HReach A out st → r ∈ st.held → r.blk = false → r.out = none →
      HReach A out (step A st (.resolve r.rid (out r.rid.expr r.req)))

/-- What hydration keeps: no batch, nothing committed by a batch, and every outcome is the one of
  the server. (sec-async-hydration, async.hydrate.resolved) -/
structure HInv (A : App V) (out : Nat → V → V) (st : St V) : Prop where
  bs : st.bs = []
  done : st.done = []
  held : ∀ r ∈ st.held, ∀ v, r.out = some v → v = out r.rid.expr r.req
  shown : ∀ j c, st.shown j = some c → c.val = out j c.req
  hnd : (st.held.map (·.rid.expr)).Nodup

theorem hinv_revalAll {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HInv A out st) (hb : Base A st) :
    HInv A out (revalAll A st) := by
  have hH := revalH_fold A hA st A.nA (st.held, st.hseq, []) hb.hruns hb.hnd
  refine ⟨by rw [revalAll_bs, h.bs]; rfl, h.done, ?_, h.shown, hH.nd⟩
  intro r hr v hv
  rcases hH.runs r hr with hr' | ⟨_, _, ho, _⟩
  · exact h.held r hr' v hv
  · rw [ho] at hv; cases hv

theorem hinv_revealB {A : App V} {out : Nat → V → V} {st : St V} (h : HInv A out st) (B : Nat) :
    HInv A out (revealB A st B) := by
  refine ⟨h.bs, h.done, fun r hr v hv => h.held r (List.mem_filter.1 hr).1 v hv, ?_,
    nodup_filter_map h.hnd _⟩
  intro j c hc
  simp only [revealB, revealShown] at hc
  split at hc
  · cases hr : ownRun st.held j with
    | none => simp only [hr] at hc; exact h.shown j c hc
    | some r =>
      have ⟨hm, he⟩ := ownRun_mem hr
      cases ho : r.out with
      | none => simp only [hr, ho] at hc; exact h.shown j c hc
      | some v =>
        simp only [hr, ho, Option.some.injEq] at hc
        subst hc
        simp only
        rw [h.held r hm v ho, he]
  · exact h.shown j c hc

theorem hinv_stab {A : App V} (hA : A.WF) {out : Nat → V → V} :
    ∀ (n : Nat) (st : St V), HInv A out st → Base A st → Valid A st → ValidH A st → HInv A out (stab A n st)
  | 0, st, h, _, _, _ => h
  | n + 1, st, h, hb, hV, hH => by
    simp only [stab]
    cases he : advance A st with
    | none => exact h
    | some st' =>
      have I := advance_some hA hb hV hH he
      apply hinv_stab hA n st' _ I.1 I.2.1 I.2.2.1
      unfold advance at he
      have h1 : findConflict A st = none := by simp [findConflict, h.bs]
      have h2 : st.bs.find? ready = none := by simp [h.bs]
      simp only [h1, h2] at he
      split at he
      · cases he
        exact hinv_revalAll hA (hinv_revealB h _) (revealB_base A hA st _ hb hH (List.find?_some (by assumption)))
      · cases he

theorem nodup_eq_of_expr {l : List (Run V)} (h : (l.map (·.rid.expr)).Nodup) {x y : Run V} (hx : x ∈ l) (hy : y ∈ l)
    (he : x.rid.expr = y.rid.expr) : x = y := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd ⟨y, hy, he.symm⟩ h.1
    · exact absurd ⟨x, hx, he⟩ h.1
    · exact ih h.2 hx hy

theorem hreach_inv {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st) :
    Reach A st ∧ HInv A out st := by
  induction h with
  | init =>
    refine ⟨.init, ?_⟩
    have hb := empty_base (V := V) A
    have h0 : HInv A out (St.empty : St V) := ⟨rfl, rfl, by simp [St.empty], by simp [St.empty], by simp [St.empty]⟩
    exact hinv_stab hA _ _ (hinv_revalAll hA h0 hb) (revalAll_base A hA _ hb) (revalAll_valid A hA _ hb).1
      (revalAll_valid A hA _ hb).2
  | @step st r _ hr hbl hout ih =>
    obtain ⟨hR, hI⟩ := ih
    refine ⟨.step _ hR, ?_⟩
    have I := reach_inv hA hR
    have hp : pendingRid st r.rid = true := by
      simp only [pendingRid, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      exact ⟨r, hr, ⟨rfl, by simp [hout]⟩, by simp [hbl]⟩
    have hpre : HInv A out (pre st (.resolve r.rid (out r.rid.expr r.req))) := by
      simp only [pre, hp, ↓reduceIte]
      refine ⟨by simp [hI.bs], hI.done, ?_, hI.shown, by rw [map_resolveRun_expr]; exact hI.hnd⟩
      intro x hx v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      by_cases hc : y.rid = r.rid ∧ y.out = none ∧ y.blk = false
      · have : y = r := nodup_eq_of_expr hI.hnd hy hr (by rw [hc.1])
        subst this
        simp only [resolveRun, hc, and_self, ↓reduceIte, Option.some.injEq] at hv ⊢
        exact hv.symm
      · simp only [resolveRun, hc, ↓reduceIte] at hv ⊢
        exact hI.held y hy v hv
    have hb := pre_base A st (.resolve r.rid (out r.rid.expr r.req)) I.base
    exact hinv_stab hA _ _ (hinv_revalAll hA hpre hb) (revalAll_base A hA _ hb) (revalAll_valid A hA _ hb).1
      (revalAll_valid A hA _ hb).2

theorem KProg.eval_congr {P : Key → Prop} {o o' : Key → V} (hag : ∀ k, P k → o k = o' k) {p : KProg V}
    (hR : p.Reads P) : p.eval o = p.eval o' := by
  obtain ⟨d, hd⟩ := KProg.run_total o p
  obtain ⟨d', hd'⟩ := KProg.run_total o' p
  have := KProg.run_congr (po := fun k => some (o k)) (po' := fun k => some (o' k)) (fun k hk => by rw [hag k hk]) hR
  rw [hd, hd'] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this.2

/-- **Hydration of async content** (async.hydrate.resolved, async.hydrate.pending): hydrating the
  output of server rendering, when the client's runs settle with the outcomes of the server, in any
  order: once no run is pending, every async expression and async derived has the server value,
  every boundary shows its content, and the DOM is the template rendered with the server values;
  the content of a boundary with a `pending` snippet, which the server rendered as its snippet,
  has replaced it. -/
theorem full_hydrate {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hz : ∀ B, pendingIn A st B = 0) :
    (∀ j < A.nA, (st.shown j).map (·.val) = some (sval A out j)) ∧
    dom A st = some (renderT A.snip (KS A out) (fun j => if j < A.nA then some (sval A out j) else none)
      (fun B => decide (B < A.nB)) A.tmpl 0) := by
  obtain ⟨hR, hI⟩ := hreach_inv hA h
  have I := reach_inv hA hR
  obtain ⟨_, hrev, _, hsh⟩ := full_effect_pending_zero hA hR hz
  have hact : ∀ j < A.nA, A.pb j ∈ st.rev := fun j hj => hrev _ (hA.pb_unit j hj).1 (hA.pb_unit j hj).2
  have hsig : sigma A st = A.init := by funext i; simp [sigma, hI.done, srcVal, latest]
  have hvals : ∀ j < A.nA, ∃ c, st.shown j = some c ∧ c.val = sval A out j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      obtain ⟨c, hc, _, hrun, heq⟩ := (full_no_torn_reads hA hR).2 j hj (hact j hj)
      refine ⟨c, hc, ?_⟩
      rw [hI.shown j c hc, sval_eq, heq]
      congr 1
      unfold sreq
      apply KProg.eval_congr _ (hA.lt j)
      intro key hk
      cases key with
      | sig x => simp [K, hsig]
      | asy k =>
        have hkj : k < j := hk k rfl
        obtain ⟨c', hc', hv'⟩ := ih k hkj (by omega)
        simp [K, hc', hv', hkj]
  refine ⟨fun j hj => by obtain ⟨c, hc, hv⟩ := hvals j hj; simp [hc, hv], ?_⟩
  have h0 : 0 ∈ st.rev := hrev 0 hA.root (by simp [App.unit])
  have hK : K A st = KS A out := by
    funext key
    cases key with
    | sig x => simp [K, KS, hsig]
    | asy k =>
      by_cases hk : k < A.nA
      · obtain ⟨c, hc, hv⟩ := hvals k hk
        simp [K, KS, hc, hv, hk]
      · have : st.shown k = none := by
          cases hs : st.shown k with
          | none => rfl
          | some c => exact absurd (I.base.shownWF k c hs).1 hk
        simp [K, KS, this, hk]
  have hav : (fun j => (st.shown j).map (·.val)) = fun j => if j < A.nA then some (sval A out j) else none := by
    funext j
    by_cases hj : j < A.nA
    · obtain ⟨c, hc, hv⟩ := hvals j hj
      simp [hc, hv, hj]
    · have : st.shown j = none := by
        cases hs : st.shown j with
        | none => rfl
        | some c => exact absurd (I.base.shownWF j c hs).1 hj
      simp [this, hj]
  unfold dom
  simp only [h0, ↓reduceIte]
  rw [hK, hav]
  congr 1
  apply renderT_congr_revd
  intro B hs
  by_cases hB : B < A.nB
  · simp [hB, hrev B hB (by simp [App.unit, hs])]
  · have : B ∉ st.rev := fun hm => hB (I.base.revU B hm).1
    simp [hB, this]

/-- **Hydration reuses the server output** (async.hydrate.resolved): without boundaries with a
  `pending` snippet, once the client's runs have settled with the outcomes of the server, the DOM is
  exactly the output of server rendering. -/
theorem full_hydrate_resolved {A : App V} (hA : A.WF) {out : Nat → V → V} {st : St V} (h : HReach A out st)
    (hz : ∀ B, pendingIn A st B = 0) (hns : ∀ B, A.snip B = false) : dom A st = some (ssrAwait A out) := by
  rw [(full_hydrate hA h hz).2]
  unfold ssrAwait
  congr 1
  have hav : (fun j => if j < A.nA then some (sval A out j) else none) =
      fun j => if j < A.nA ∧ A.pb j = 0 then some (sval A out j) else none := by
    funext j
    by_cases hj : j < A.nA
    · have hu := (hA.pb_unit j hj).2
      simp only [App.unit, hns, Bool.or_false, beq_iff_eq] at hu
      simp [hj, hu]
    · simp [hj]
  rw [hav]
  exact renderT_congr_revd _ _ _ _ _ (fun B hs => by rw [hns B] at hs; cases hs) _ _

end SvelteAsync.Full
