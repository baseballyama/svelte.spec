/-
  Annex D.9 (SvelteAsync), work package 08-async-06: what a fork writes does not reach the DOM or the
  effects before `commit()` (async.fork.speculative): `fork_speculative`, and `commit_runs` for the commit.
-/
import SvelteAsync.Pkg08Async06Effects

namespace SvelteAsync.Full.Pkg08Async06

open SvelteAsync (W Rid srcVal)
open SvelteAsync.Full.Pkg08Async03
  (Comp FEvent fstart ffirst fadvance finit0 fpre follow forkReady commitsOf)
open SvelteAsync.Full.Pkg08Async05 (TSt mark tstep tinit TReach TLoop TOp TLater)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Another function for one fork -/

/-- The same input, except that the function of the fork `n` writes `ws` (sec-async-fork). -/
def swapF (n : Nat) (ws : List (Nat × V)) : FEvent V → FEvent V
  | .fork m w => .fork m (if m = n then ws else w)
  | e => e

def swapX (n : Nat) (ws : List (Nat × V)) : XIn V → XIn V
  | .inp e => .inp (swapF n ws e)
  | e => e

/-- The forks other than `n`. -/
def others (n : Nat) (l : List (Batch V)) : List (Batch V) := l.filter (fun f => decide (f.id ≠ n))

/-- The same state, except for the fork `n`. -/
def SameBut (n : Nat) (s u : Pkg08Async03.FSt V) : Prop := s.st = u.st ∧ others n s.forks = others n u.forks

theorem others_map (n : Nat) (g : Batch V → Batch V) (hg : ∀ f, (g f).id = f.id) (l : List (Batch V)) :
    others n (l.map g) = (others n l).map g := by
  unfold others
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.map_cons, List.filter_cons, hg, ih]
    split <;> rfl

theorem same_follow {P : Comp V} {n : Nat} {s u : Pkg08Async03.FSt V} (h : others n s.forks = others n u.forks) (st' : St V) :
    SameBut n (follow P s st') (follow P u st') := by
  refine ⟨rfl, ?_⟩
  have key : ∀ s : Pkg08Async03.FSt V, (follow P s st').forks = s.forks.map (fun f => (revalB P.A st' f).1) := by
    intro s; simp only [follow, List.map_map]; rfl
  rw [key, key, others_map n _ (fun f => (revalB_skel P.A st' f).1), others_map n _ (fun f => (revalB_skel P.A st' f).1), h]

theorem findFork_others {n m : Nat} (h : m ≠ n) (s : Pkg08Async03.FSt V) :
    Pkg08Async03.findFork s m = (others n s.forks).find? (fun f => decide (f.id = m)) := by
  unfold Pkg08Async03.findFork others
  induction s.forks with
  | nil => rfl
  | cons f l ih =>
    simp only [List.find?_cons, List.filter_cons]
    by_cases h1 : f.id = m
    · simp [h1, h]
    · by_cases h2 : f.id = n <;> simp [h1, h2, ih]
      simp [← h2, h1]

theorem others_drop {n m : Nat} (l : List (Batch V)) :
    others n (l.filter (fun g => decide (g.id ≠ m))) = (others n l).filter (fun g => decide (g.id ≠ m)) := by
  unfold others; rw [List.filter_filter, List.filter_filter]; congr 1; funext f; exact Bool.and_comm _ _

theorem others_self {n : Nat} (l : List (Batch V)) : others n (l.filter (fun g => decide (g.id ≠ n))) = others n l := by
  unfold others; rw [List.filter_filter]; congr 1; funext f; exact Bool.and_self _

theorem same_pre {P : Comp V} {n : Nat} {ws : List (Nat × V)} {s u : Pkg08Async03.FSt V} (h : SameBut n s u) {e : FEvent V}
    (he : e ≠ .commitFork n) : SameBut n (fpre P s e) (fpre P u (swapF n ws e)) := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | input e =>
    cases e with
    | update t w => exact ⟨by simp only [swapF, fpre, h1], h2⟩
    | resolve r v =>
      refine ⟨by simp only [swapF, fpre, h1], ?_⟩
      simp only [swapF, fpre]
      have g := fun l => others_map n (fun f : Batch V => { f with runs := f.runs.map (resolveRun r v) }) (fun _ => rfl) l
      exact (g _).trans ((congrArg _ h2).trans (g _).symm)
  | fork m w =>
    have app : ∀ w w', (m ≠ n → w = w') → others n (s.forks ++ [newBatch m w]) = others n (u.forks ++ [newBatch m w']) := by
      intro w w' hw
      have hh : others n [newBatch m w] = others n [newBatch m w'] := by
        by_cases hm : m = n
        · simp [others, newBatch, hm]
        · rw [hw hm]
      have ha : ∀ l l' : List (Batch V), others n (l ++ l') = others n l ++ others n l' := fun l l' => List.filter_append ..
      rw [ha, ha, h2, hh]
    simp only [swapF, fpre, h1]
    split
    · exact ⟨rfl, app _ _ (fun h => (ite_eq_right h).symm)⟩
    · exact ⟨h1, h2⟩
  | commitFork m =>
    have hm : m ≠ n := fun h => he (h ▸ rfl)
    have hf : Pkg08Async03.findFork s m = Pkg08Async03.findFork u m := by rw [findFork_others hm, findFork_others hm, h2]
    simp only [swapF, fpre, hf]
    split
    · exact ⟨by simp only [h1], by simp only [others_drop, h2]⟩
    · exact ⟨h1, h2⟩
  | discard m =>
    simp only [swapF, fpre]
    by_cases hm : m = n
    · subst hm
      split <;> split
      · exact ⟨h1, by simp only [others_self, h2]⟩
      · exact ⟨h1, by simp only [others_self, h2]⟩
      · exact ⟨h1, by simp only [others_self, h2]⟩
      · exact ⟨h1, h2⟩
    · have hf : Pkg08Async03.findFork s m = Pkg08Async03.findFork u m := by rw [findFork_others hm, findFork_others hm, h2]
      rw [hf]
      split
      · exact ⟨h1, by simp only [others_drop, h2]⟩
      · exact ⟨h1, h2⟩

theorem same_start {P : Comp V} {n : Nat} {ws : List (Nat × V)} {s u : Pkg08Async03.FSt V} (h : SameBut n s u) {e : FEvent V}
    (he : e ≠ .commitFork n) : SameBut n (fstart P s e) (fstart P u (swapF n ws e)) := by
  obtain ⟨g1, g2⟩ := same_pre (P := P) (ws := ws) h he
  unfold fstart; rw [g1]; exact same_follow g2 _

theorem same_first {P : Comp V} {n : Nat} {ws : List (Nat × V)} {s u : Pkg08Async03.FSt V} (h : SameBut n s u) {e : FEvent V}
    (he : e ≠ .commitFork n) : SameBut n (ffirst P s e) (ffirst P u (swapF n ws e)) := by
  have g := same_start (P := P) (ws := ws) h he
  have hr : forkReady (fstart P u (swapF n ws e)) (swapF n ws e) = forkReady (fstart P s e) e := by
    cases e with
    | commitFork m => simp only [swapF] at g ⊢; simp only [forkReady, g.1]
    | _ => rfl
  unfold ffirst; rw [hr]
  split
  · rw [g.1]; exact same_follow g.2 _
  · exact g

/-! ## The reactions -/

/-- What can be observed of a run: the reaction, its number, what it read, whether it requested a signal, and its
  value. -/
def Rec.obs (r : Rec V) : Nat × Nat × List (RKey × V) × Bool × V := (r.i, r.gen, r.deps, r.sig, r.val)

/-- What can be observed of an event. -/
def XEv.obs : XEv V → (Nat × Nat) ⊕ (Nat × Nat × List (RKey × V) × Bool × V)
  | .run r => .inr r.obs
  | .abort i g => .inl (i, g)

/-- What can be observed of the reactions `S`, in the order in which it happens. -/
def obsLog (S : Nat → Bool) (l : List (XEv V)) := (l.filter (fun e => S e.of)).map XEv.obs

/-- Two executions that differ only in fork `n` and in the reactions outside `S`. -/
structure XSame (Q : Prog V) (S : Nat → Bool) (n : Nat) (x y : XSt V) : Prop where
  st : SameBut n x.t.s y.t.s
  cm : x.t.cm = y.t.cm
  dead : x.dead = y.dead
  cur : ∀ i, S i = true → (x.cur i).map Rec.obs = (y.cur i).map Rec.obs
  log : obsLog S x.log = obsLog S y.log

theorem ko_same {Q : Prog V} {n : Nat} {s u : Pkg08Async03.FSt V} (h : SameBut n s u) : ko Q s = ko Q u := by
  unfold ko; rw [h.1]

theorem obsLog_append (S : Nat → Bool) (l l' : List (XEv V)) : obsLog S (l ++ l') = obsLog S l ++ obsLog S l' := by
  simp [obsLog]

theorem obs_abort (S : Nat → Bool) {o o' : Option (Rec V)} (h : o.map Rec.obs = o'.map Rec.obs) :
    obsLog S (abortOf o) = obsLog S (abortOf o') := by
  cases o with
  | none => cases o' with
    | none => rfl
    | some _ => cases h
  | some c => cases o' with
    | none => cases h
    | some c' =>
      simp only [Option.map_some, Option.some.injEq, Rec.obs, Prod.mk.injEq] at h
      obtain ⟨h1, h2, _, h4, _⟩ := h
      simp only [abortOf, h1, h2, h4]

theorem obs_gen {o o' : Option (Rec V)} (h : o.map Rec.obs = o'.map Rec.obs) : nextGen o = nextGen o' := by
  cases o with
  | none => cases o' with
    | none => rfl
    | some _ => cases h
  | some c => cases o' with
    | none => cases h
    | some c' =>
      simp only [Option.map_some, Option.some.injEq, Rec.obs, Prod.mk.injEq] at h
      simp only [nextGen, h.2.1]

/-- A visit of a reaction outside `S` is not observed. -/
theorem visit_out {Q : Prog V} {S : Nat → Bool} {x : XSt V} (h : LInv Q x) {j : Nat} (hj : S j = false) :
    (∀ i, S i = true → (visit Q x j).cur i = x.cur i) ∧ obsLog S (visit Q x j).log = obsLog S x.log := by
  refine ⟨fun i hi => visit_cur (fun h => by rw [h, hj] at hi; cases hi), ?_⟩
  have hf : obsLog S (fire Q x j).log = obsLog S x.log := by
    unfold fire
    split
    · rfl
    · have ha : obsLog S (abortOf (x.cur j)) = [] := by
        unfold abortOf
        split
        · rename_i c hc
          split
          · simp [obsLog, XEv.of, (h.cur j c hc).1, hj]
          · rfl
        · rfl
      simp only [obsLog_append, ha, List.append_nil]
      simp [obsLog, XEv.of, hj]
  unfold visit
  repeat' split
  all_goals first
    | rfl
    | exact hf

theorem visit_same {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {n : Nat} {x y : XSt V}
    (hx : LInv Q x) (hy : LInv Q y) (h : XSame Q S n x y) (i : Nat) : XSame Q S n (visit Q x i) (visit Q y i) := by
  obtain ⟨x1, _, x3⟩ := visit_t Q x i
  obtain ⟨y1, _, y3⟩ := visit_t Q y i
  cases hi : S i with
  | false =>
    obtain ⟨a1, a2⟩ := visit_out hx hi
    obtain ⟨b1, b2⟩ := visit_out hy hi
    exact ⟨by rw [x1, y1]; exact h.st, by rw [x1, y1]; exact h.cm, by rw [x3, y3]; exact h.dead,
      fun j hj => by rw [a1 j hj, b1 j hj]; exact h.cur j hj, by rw [a2, b2]; exact h.log⟩
  | true =>
    obtain ⟨D, h1, h2⟩ := hS i hi
    have agree := wo_agree hQ (s := x.t.s) (s' := y.t.s) (pc := x.pc) (pc' := y.pc)
      (S := fun k => match k with | .pend _ => False | .drv e => D e | _ => True) h1
      (fun k _ => by rw [ko_same h.st]) (fun B hB => hB.elim)
    have hrun : (Q.rx i).body.run (wo Q y.t.s y.pc) = (Q.rx i).body.run (wo Q x.t.s x.pc) := run_congr agree h2
    have hm : mayRun Q y i = mayRun Q x i := by unfold mayRun; rw [h.dead, h.st.1]
    have hcr : created Q y.t.s i = created Q x.t.s i := by unfold created; rw [ko_same h.st]
    have hfire : XSame Q S n (fire Q x i) (fire Q y i) := by
      unfold fire
      rw [hrun]
      split
      · exact h
      · have hg := obs_gen (h.cur i hi)
        refine ⟨h.st, h.cm, h.dead, fun j hj => ?_, ?_⟩
        · simp only
          split
          · simp only [Option.map_some, Rec.obs, hg]
          · exact h.cur j hj
        · simp only [obsLog_append, h.log, obs_abort S (h.cur i hi)]
          simp [obsLog, XEv.of, hi, XEv.obs, Rec.obs, hg]
    unfold visit
    rw [hm]
    split
    · have hc := h.cur i hi
      cases hcx : x.cur i with
      | none =>
        rw [hcx] at hc
        cases hcy : y.cur i with
        | some _ => rw [hcy] at hc; cases hc
        | none =>
          simp only [hcr]
          split
          · exact hfire
          · exact h
      | some c =>
        rw [hcx] at hc
        cases hcy : y.cur i with
        | none => rw [hcy] at hc; cases hc
        | some c' =>
          rw [hcy] at hc
          simp only [Option.map_some, Option.some.injEq, Rec.obs, Prod.mk.injEq] at hc
          have hcons : consR (wo Q y.t.s y.pc) c'.deps = consR (wo Q x.t.s x.pc) c.deps := by
            obtain ⟨g1, g2⟩ := hx.cur i c hcx
            have hr := (hx.rcd c g2).1
            rw [g1] at hr
            have hk := run_reads h2 hr
            rw [← hc.2.2.1]
            unfold consR
            rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            exact ⟨fun hh q hq => by rw [← agree q.1 (hk q hq)]; exact hh q hq,
              fun hh q hq => by rw [agree q.1 (hk q hq)]; exact hh q hq⟩
          simp only [hcons]
          split
          · exact h
          · exact hfire
    · exact h

theorem fold_same {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {n : Nat} :
    ∀ (l : List Nat) {x y : XSt V}, LInv Q x → LInv Q y → TLoop Q.P x.t → TLoop Q.P y.t → XSame Q S n x y →
      XSame Q S n (l.foldl (visit Q) x) (l.foldl (visit Q) y)
  | [], _, _, _, _, _, _, h => h
  | i :: l, x, y, hx, hy, tx, ty, h =>
    fold_same hQ hS l (visit_inv hx tx i) (visit_inv hy ty i) (by rw [(visit_t Q x i).1]; exact tx)
      (by rw [(visit_t Q y i).1]; exact ty) (visit_same hQ hS hx hy h i)

/-- The two executions between two operations. -/
structure Pair (Q : Prog V) (S : Nat → Bool) (n : Nat) (x y : XSt V) : Prop where
  lx : XLoop Q x
  ly : XLoop Q y
  same : XSame Q S n x y

theorem pair_put {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {n : Nat} {x y : XSt V}
    (h : Pair Q S n x y) {s u : Pkg08Async03.FSt V} (hs : SameBut n s u) (ox : TOp Q.P x.t (mark Q.P s x.t.cm))
    (oy : TOp Q.P y.t (mark Q.P u y.t.cm)) : Pair Q S n (put Q x (mark Q.P s x.t.cm)) (put Q y (mark Q.P u y.t.cm)) := by
  refine ⟨.step h.lx (.op ox), .step h.ly (.op oy), ?_⟩
  refine fold_same hQ hS _ (linv_move (xloop_inv h.lx) _ (.step .refl ox)) (linv_move (xloop_inv h.ly) _ (.step .refl oy))
    (Pkg08Async05.top_loop ox).2 (Pkg08Async05.top_loop oy).2 ⟨hs, ?_, h.same.dead, h.same.cur, h.same.log⟩
  show (mark Q.P s x.t.cm).cm = (mark Q.P u y.t.cm).cm
  simp only [mark, hs.1, h.same.cm]

theorem pair_stab {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {n : Nat} :
    ∀ (m : Nat) {x y : XSt V}, Pair Q S n x y → Pair Q S n (xstab Q m x) (xstab Q m y)
  | 0, _, _, h => h
  | m + 1, x, y, h => by
    simp only [xstab]
    have hst := h.same.st.1
    cases ha : advance Q.P.A x.t.s.st with
    | none =>
      have e1 : fadvance Q.P x.t.s = none := by simp only [fadvance, ha, Option.map_none]
      have e2 : fadvance Q.P y.t.s = none := by simp only [fadvance, ← hst, ha, Option.map_none]
      rw [e1, e2]; exact h
    | some st' =>
      have e1 : fadvance Q.P x.t.s = some (follow Q.P x.t.s st') := by simp only [fadvance, ha, Option.map_some]
      have e2 : fadvance Q.P y.t.s = some (follow Q.P y.t.s st') := by simp only [fadvance, ← hst, ha, Option.map_some]
      rw [e1, e2]
      exact pair_stab hQ hS m (pair_put hQ hS h (same_follow h.same.st.2 st') (.next (xloop_t h.lx) e1) (.next (xloop_t h.ly) e2))

theorem xsame_do {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {n : Nat} {ws : List (Nat × V)}
    {x y : XSt V} (hx : XReach Q x) (hy : XReach Q y) (h : XSame Q S n x y) {e : XIn V} (he : e ≠ .inp (.commitFork n)) :
    XSame Q S n (xdo Q x e) (xdo Q y (swapX n ws e)) := by
  have lx := xreach_loop hx
  have ly := xreach_loop hy
  have tlx := xloop_t lx
  have tly := xloop_t ly
  cases e with
  | tick =>
    exact fold_same hQ hS _ (linv_move (xloop_inv lx) _ .refl) (linv_move (xloop_inv ly) _ .refl) tlx tly
      ⟨h.st, h.cm, h.dead, h.cur, h.log⟩
  | destroy is =>
    refine ⟨h.st, h.cm, by simp only [xdo, swapX, destroy, h.dead], h.cur, ?_⟩
    simp only [xdo, swapX, destroy, obsLog_append, h.log, h.dead]
    congr 1
    generalize is.eraseDups.filter (fun i => !y.dead i) = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.flatten_cons, obsLog_append, ih]
      congr 1
      cases hi : S i with
      | true => exact obs_abort S (h.cur i hi)
      | false =>
        have key : ∀ {z : XSt V}, LInv Q z → obsLog S (abortOf (z.cur i)) = [] := by
          intro z lz
          unfold abortOf
          split
          · rename_i c hc
            split
            · simp [obsLog, XEv.of, (lz.cur i c hc).1, hi]
            · rfl
          · rfl
        rw [key (xloop_inv lx), key (xloop_inv ly)]
  | inp e =>
    have he' : e ≠ .commitFork n := fun h => he (h ▸ rfl)
    have tx := xreach_t hx
    have ty := xreach_t hy
    have p1 := pair_put hQ hS ⟨lx, ly, h⟩ (same_start (P := Q.P) (ws := ws) h.st he') (.start e tx) (.start (swapF n ws e) ty)
    have p2 := pair_put hQ hS p1 (same_first (P := Q.P) (ws := ws) h.st he')
      (by rw [put_t]; exact .first e tx) (by rw [put_t]; exact .first (swapF n ws e) ty)
    have hm : measure Q.P.A (put Q (put Q x (mark Q.P (fstart Q.P x.t.s e) x.t.cm))
          (mark Q.P (ffirst Q.P x.t.s e) (put Q x (mark Q.P (fstart Q.P x.t.s e) x.t.cm)).t.cm)).t.s.st =
        measure Q.P.A (put Q (put Q y (mark Q.P (fstart Q.P y.t.s (swapF n ws e)) y.t.cm))
          (mark Q.P (ffirst Q.P y.t.s (swapF n ws e)) (put Q y (mark Q.P (fstart Q.P y.t.s (swapF n ws e)) y.t.cm)).t.cm)).t.s.st := by
      rw [p2.same.st.1]
    simp only [xdo, swapX, xin]
    rw [hm]
    exact (pair_stab hQ hS _ p2).same

theorem xsame_run {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {n : Nat} {ws : List (Nat × V)} :
    ∀ (es : List (XIn V)) {x y : XSt V}, XReach Q x → XReach Q y → XSame Q S n x y → (∀ e ∈ es, e ≠ .inp (.commitFork n)) →
      XSame Q S n (xrun Q x es) (xrun Q y (es.map (swapX n ws)))
  | [], _, _, _, _, h, _ => h
  | e :: es, _, _, hx, hy, h, he =>
    xsame_run hQ hS es (.step e hx) (.step _ hy) (xsame_do hQ hS hx hy h (he e (by simp)))
      (fun e' h' => he e' (List.mem_cons_of_mem _ h'))

/-- **What a fork writes does not reach the DOM or an effect before `commit()`** (async.fork.speculative). Take
  any reachable state and any inputs after it in which the fork `n` is not committed: `fork(fn)` itself,
  updates, settlements, also of all the work of the fork, so that nothing of it is pending, other
  forks and their commits, a `discard()` of `n`, microtasks. Replace the function of the fork `n` by one that
  makes any other writes `ws`, in particular none (`[]`). Then the committed state and the DOM at the end are the
  same, and the same effects have run, in the same order, with the same values, and with the same
  aborted signals. `S` are reactions that do not read `$effect.pending()`, which counts the work of forks
  (async.effect-pending.count); for those that do, `effects_wait` still says that they read no write of the
  fork. -/
theorem fork_speculative {Q : Prog V} (hQ : Q.WF) {S : Nat → Bool} (hS : ∀ i, S i = true → CountFree Q i) {x : XSt V}
    (h : XReach Q x) {n : Nat} {es : List (XIn V)} (he : ∀ e ∈ es, e ≠ .inp (.commitFork n)) (ws : List (Nat × V)) :
    let y := xrun Q x (es.map (swapX n ws))
    (xrun Q x es).t.s.st = y.t.s.st ∧ dom Q.P.A (xrun Q x es).t.s.st = dom Q.P.A y.t.s.st ∧
      obsLog S (xrun Q x es).log = obsLog S y.log := by
  have := xsame_run hQ hS (n := n) (ws := ws) es h h ⟨⟨rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, rfl⟩ he
  exact ⟨this.st.1, by rw [this.st.1], this.log⟩

/-- **After `commit()`, the effects run with the changes** (async.fork.speculative, async.batch.effects): if the last
  run of a reaction of shown content read a value that the committed state no longer has when
  `commit()` returns, the reaction has run again by then, with the values of the committed state. -/
theorem commit_runs {Q : Prog V} (hQ : Q.WF) {x : XSt V} (h : XReach Q x) (n : Nat) {i : Nat} (hi : i < Q.nR)
    (hd : x.dead i = false) (hU : (Q.rx i).unit ∈ x.t.s.st.rev) {c : Rec V} (hc : x.cur i = some c)
    {q : RKey × V} (hq : q ∈ c.deps)
    (hne : wo Q (xdo Q x (.inp (.commitFork n))).t.s (xdo Q x (.inp (.commitFork n))).pc q.1 ≠ some q.2) :
    ∃ r, .run r ∈ (xdo Q x (.inp (.commitFork n))).log ∧ .run r ∉ x.log ∧ r.i = i ∧ c.gen < r.gen ∧
      (Q.rx i).body.run (wo Q (xdo Q x (.inp (.commitFork n))).t.s (xdo Q x (.inp (.commitFork n))).pc) =
        some (r.deps, r.sig, r.val) := by
  have l := xdo_later (xreach_t h) (.inp (.commitFork n))
  refine changed_runs hQ (xreach_loop h) l hi ?_ (tlater_rev (xlater_t l) _ hU) hc hq hne
  have : ∀ (m : Nat) (z : XSt V), (xstab Q m z).dead = z.dead := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      simp only [xstab]
      split
      · rfl
      · rw [ih]; exact (foldl_t Q _ _).2.2
  simp only [xdo, xin]
  rw [this, show (put Q _ _).dead = _ from (foldl_t Q _ _).2.2, show (put Q _ _).dead = _ from (foldl_t Q _ _).2.2]
  exact hd

end SvelteAsync.Full.Pkg08Async06
