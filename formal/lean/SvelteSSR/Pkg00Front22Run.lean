/-
  Annex D.7 (SvelteSSR), work package 00-front-22: whole runs of any component on the client (conformance.runtime.client).

  No component is left out: effects may write sources of blocks and of deriveds, deriveds may be read between two writes,
  arrays may be compared, and any effect may read the item of an `{#each}` without keys.

  * `client_settled`: after every flush that ends, the DOM is the one for the current values, the effects are those of the
    component for these values, all of them have run, and none has read something that changed since.
  * `client_batches`: in each batch the user effects that run are among those that the last round of the traversal collected,
    in its order and each at most once, and each sees the DOM that is finished for the values that the traversal left.
  * `turn_ok`: at its turn a user effect runs exactly if it is dirty then. What a user effect of the same batch writes gives
    another effect its mark only for the next batch (`user_mark`), so an effect that nothing had marked when the user
    effects started has no run in this batch.
  * `client_click`, `client_write`: a click, or any event, runs the handlers of the source for the element, and the `$state` variables have the
    values that their statements give (`Acts`). So the current values above are those that the component has assigned.
-/
import SvelteSSR.Pkg00Front22See

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## What is seen of a list of side effects -/

/-- The user effects and `onMount` callbacks that run, in order, with their labels and the documents that they see. -/
def seen (evs : List Ev) : List (Tag × Nat × List (DNode Unit)) := evs.filterMap fun e => match e with
  | .run t l d => some (t, l, d)
  | _ => none

theorem seen_append (a b : List Ev) : seen (a ++ b) = seen a ++ seen b := List.filterMap_append

theorem seen_fn (t : Option Tag) (w : Bool) : ∀ (as : List CAct) (S : Sto), seen (runFn t w as S).evs = []
  | [], _ => rfl
  | .log l e :: as, S => by simpa [runFn, seen] using seen_fn t w as _
  | .set s e :: as, S => by simp only [runFn]; split <;> exact seen_fn t w as _
  | .skip :: as, S => seen_fn t w as S

theorem seen_stop (x : ENd) : seen x.stop = [] := by unfold ENd.stop; split <;> rfl

theorem seen_flat {α : Type} {f : α → List Ev} (h : ∀ x, seen (f x) = []) : ∀ xs : List α, seen (xs.flatMap f) = []
  | [] => rfl
  | x :: xs => by rw [List.flatMap_cons, seen_append, h, seen_flat h xs]; rfl

theorem seen_runP (s : Spec) (S : Sto) : seen (runP s S).2.1 = [] := by simpa [runP, seen] using seen_fn (some s.t) false s.fn S

theorem seen_runSc (L : Path) : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto), seen (runSc L j env ss S).evs = []
  | [], _, _, _ => rfl
  | .state e :: ss, j, env, S => seen_runSc L ss _ _ _
  | .derived e :: ss, j, env, S => seen_runSc L ss _ _ _
  | .log l e :: ss, j, env, S => by simpa [runSc, seen] using seen_runSc L ss (j + 1) _ _
  | .eff k l fn td :: ss, j, env, S => by
    cases k
    · simp only [runSc, seen_append, seen_runP, List.nil_append]; exact seen_runSc L ss _ _ _
    · exact seen_runSc L ss _ _ _
    · exact seen_runSc L ss _ _ _
    · exact seen_runSc L ss _ _ _

theorem seen_keys {f : Nat → Sto → Made Nd} (h : ∀ k S, seen (f k S).evs = []) : ∀ (ks : List Nat) (S : Sto), seen (mkKeys f ks S).evs = []
  | [], _ => rfl
  | k :: ks, S => by simp only [mkKeys, seen_append, h, seen_keys h ks, List.nil_append]

mutual
theorem seen_inst : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), seen (inst t L env S).evs = []
  | .text e, _, _, _ => rfl
  | .el tag as click kids, L, env, S => seen_instL kids L 0 env _
  | .ifb c a b, L, env, S => by simp only [inst]; split <;> exact seen_instL _ _ _ _ _
  | .each keyed c body, L, env, S => seen_keys (fun k S => seen_instL body _ _ _ _) _ _
  | .comp props script body, L, env, S => by simp only [inst, seen_append, seen_runSc, seen_instL body, List.nil_append]

theorem seen_instL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), seen (instL ts L i env S).evs = []
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by simp only [instL, seen_append, seen_inst t, seen_instL ts, List.nil_append]
end

mutual
theorem seen_stopN : ∀ n : Nd, seen n.stop = []
  | .text _ => rfl
  | .el _ _ _ kids => seen_stopL kids
  | .blk _ _ _ _ _ _ items => seen_stopL items
  | .item _ _ _ _ kids => seen_stopL kids
  | .inst _ _ pres tpl lates => by simp only [Nd.stop, seen_append, seen_flat seen_stop, seen_stopL tpl, List.nil_append]

theorem seen_stopL : ∀ ns : List Nd, seen (stopL ns) = []
  | [] => rfl
  | n :: ns => by simp only [stopL, seen_append, seen_stopN n, seen_stopL ns, List.nil_append]
end

theorem seen_runB (eager : Bool) (ea : Option Nat) (b : Blk) (L : Path) (env : Env) (born : Nat) (r : Rec) (items : List Nd) (S : Sto) :
    seen (runB eager ea b L env born r items S).evs = [] := by
  simp only [runB, seen_append]
  rw [seen_keys fun k S => seen_instL _ _ _ _ _]
  split <;> simp only [seen_stopL, List.nil_append]
  rfl

theorem seen_visP (S : Sto) (x : ENd) : seen (visP S x).2.1 = [] := by
  unfold visP; dsimp only; split
  · simp only [seen_append, seen_stop, seen_runP, List.nil_append]
  · rfl

mutual
/-- No user effect runs in a traversal or in RunEagerBlocks. -/
theorem seen_stp (g : Option BName) (S : Sto) : ∀ (n : Nd) (q : Res Nd), stp g S n = some q → seen q.evs = []
  | .text r, q, h => by simp only [stp] at h; split at h <;> cases h; rfl
  | .el tag as click kids, q, h => by
    simp only [stp] at h
    split at h
    · cases h; rfl
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact seen_stpL g S kids q0 h1
  | .blk b L env born p r items, q, h => by
    simp only [stp] at h
    split at h
    · cases h; exact seen_runB ..
    · split at h
      · split at h
        · cases h; exact seen_runB ..
        · cases h; rfl
      · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact seen_stpL g S items q0 h1
  | .item k born s h0 kids, q, h => by
    simp only [stp] at h
    split at h
    · cases h
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact seen_stpL g S kids q0 h1
  | .inst L born pres tpl lates, q, h => by
    simp only [stp] at h
    split at h
    · cases h; exact seen_visP ..
    · split at h
      · rename_i q0 h1; cases h; exact seen_stpL g S tpl q0 h1
      · split at h
        · cases h; rfl
        · cases h

theorem seen_stpL (g : Option BName) (S : Sto) : ∀ (ns : List Nd) (q : Res (List Nd)), stpL g S ns = some q → seen q.evs = []
  | [], _, h => by cases h
  | n :: ns, q, h => by
    simp only [stpL] at h
    split at h
    · rename_i q0 h1; cases h; exact seen_stp g S n q0 h1
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact seen_stpL g S ns q0 h1
end

mutual
theorem seen_com : ∀ n : Nd, seen (comN n).1 = []
  | .text _ => rfl
  | .el _ _ _ kids => seen_comL kids
  | .blk b L env born p r items => by
    simp only [comN]; split
    · simp only [seen_append, seen_stopL, seen_comL items, List.nil_append]
    · exact seen_comL items
  | .item _ _ _ _ kids => by simp only [comN]; split; · rfl
                             · exact seen_comL kids
  | .inst _ _ _ tpl _ => seen_comL tpl

theorem seen_comL : ∀ ns : List Nd, seen (comL ns).1 = []
  | [] => rfl
  | n :: ns => by simp only [comL, seen_append, seen_com n, seen_comL ns, List.nil_append]
end

/-! ## The document while user effects run -/

/-- The change does not change what the document shows. -/
def Same (m : Mk) : Prop := ∀ r, (m.r r).v = r.v ∧ (m.r r).name = r.name ∧ (m.r r).e = r.e

mutual
theorem dom_map {m : Mk} (h : Same m) : ∀ n : Nd, (n.map m).dom = n.dom
  | .text r => by simp only [Nd.map, Nd.dom, (h r).1, (h r).2.2]
  | .el tag as click kids => by
    have : (as.map m.r).map (fun r => (r.name, r.v.v)) = as.map fun r => (r.name, r.v.v) := by
      rw [List.map_map]; exact List.map_congr_left fun r _ => by simp only [Function.comp, (h r).1, (h r).2.1]
    simp only [Nd.map, Nd.dom, this, dom_mapL h kids]
  | .blk _ _ _ _ _ _ items => by simp only [Nd.map, Nd.dom, dom_mapL h items]
  | .item _ _ _ _ kids => by simp only [Nd.map, Nd.dom, dom_mapL h kids]
  | .inst _ _ _ tpl _ => by simp only [Nd.map, Nd.dom, dom_mapL h tpl]

theorem dom_mapL {m : Mk} (h : Same m) : ∀ ns : List Nd, domL (mapL m ns) = domL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, domL, dom_map h n, dom_mapL h ns]
end

theorem domL_append : ∀ a b : List Nd, domL (a ++ b) = domL a ++ domL b
  | [], _ => rfl
  | n :: a, b => by simp only [List.cons_append, domL, domL_append a b, List.append_assoc]

theorem dom_hidden (b : Blk) (L : Path) (env : Env) (e : CE) (v : V) : ∀ (ks : List Nat) (S : Sto),
    domL (mkKeys (mkItem b L env e v false) ks S).n = []
  | [], _ => rfl
  | k :: ks, S => by simp only [mkKeys, domL, dom_hidden b L env e v ks, mkItem, Nd.map, Nd.dom, Bool.false_eq_true, ite_false, List.nil_append]

theorem dom_skip (f : Nd → Bool) : ∀ ns : List Nd, domL (ns.map fun n => n.skipIf (f n)) = domL ns
  | [] => rfl
  | n :: ns => by
    have : (n.skipIf (f n)).dom = n.dom := by cases n <;> rfl
    simp only [List.map_cons, domL, this, dom_skip f ns]

mutual
/-- **A block that a user effect re-runs does not change the document** (sec-runeagerblocks). -/
theorem dom_eager (k : BName) (S : Sto) {m : Mk} (h : Same m) : ∀ (n : Nd) (q : Res Nd), stp (some k) S n = some q → (q.n m).dom = n.dom
  | .text r, q, hs => by simp [stp] at hs
  | .el tag as click kids, q, hs => by
    simp only [stp, Option.isSome_some, ite_true] at hs
    obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    have : (as.map m.r).map (fun r => (r.name, r.v.v)) = as.map fun r => (r.name, r.v.v) := by
      rw [List.map_map]; exact List.map_congr_left fun r _ => by simp only [Function.comp, (h r).1, (h r).2.1]
    simp only [Nd.dom, this, dom_eagerL k S h kids q0 h1]
  | .blk b L env born p r items, q, hs => by
    simp only [stp, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs
      simp only [runB, ite_true, Nd.dom, domL_append, Bool.not_true, dom_hidden, List.append_nil, dom_skip, dom_mapL h]
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [Nd.dom, dom_eagerL k S h items q0 h1]
  | .item _ born s h0 kids, q, hs => by
    simp only [stp] at hs
    split at hs
    · cases hs
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [Nd.dom, dom_eagerL k S h kids q0 h1]
  | .inst L born pres tpl lates, q, hs => by
    simp only [stp, Option.isSome_some, ite_true] at hs
    split at hs
    · rename_i q0 h1; cases hs; simp only [Nd.dom, dom_eagerL k S h tpl q0 h1]
    · cases hs

theorem dom_eagerL (k : BName) (S : Sto) {m : Mk} (h : Same m) : ∀ (ns : List Nd) (q : Res (List Nd)), stpL (some k) S ns = some q → domL (q.n m) = domL ns
  | [], _, hs => by cases hs
  | n :: ns, q, hs => by
    simp only [stpL] at hs
    split at hs
    · rename_i q0 h1; cases hs; simp only [domL, dom_eager k S h n q0 h1, dom_mapL h]
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [domL, dom_eagerL k S h ns q0 h1, dom_map h]
end

/-! ## The state between two steps -/

/-- The machine is in a state that it can reach: the signals are consistent and the tree is good. -/
structure Inv (u : Bool) (t : Tm) (m : M) : Prop where
  wf : Wf m.S
  good : Good u m.S t [] [] m.t

theorem inv_map {u u' : Bool} {t : Tm} {S S' : Sto} {n : Nd} {m : Mk} (h : Inv u t ⟨S, n⟩) (hw : Wf S') (hm : MkOk u u' S S' m)
    (hk : Keep S S' (At [])) : Inv u' t ⟨S', n.map m⟩ := ⟨hw, good_map hm t [] [] n hk h.good⟩

theorem step_inv {u : Bool} {g : Option BName} {t : Tm} {m : M} {q : Res Nd} {p : Phase} (h : Inv u t m) (hs : stp g m.S m.t = some q)
    (hp : p = .user → u = true) : Inv u t ⟨q.S, q.n (markM p m.S q.ws)⟩ := by
  obtain ⟨g1, _, g3⟩ := stp_ok h.wf t [] [] m.t q h.good hs
  exact ⟨g1.wf h.wf, g3 p hp⟩

mutual
theorem map_id : ∀ n : Nd, n.map Mk.id = n
  | .text _ => rfl
  | .el _ as _ kids => by simp only [Nd.map, map_idL kids]; congr 1; exact List.map_id _
  | .blk _ _ _ _ _ _ items => by simp only [Nd.map, map_idL items]; rfl
  | .item _ _ _ _ kids => by simp only [Nd.map, map_idL kids]
  | .inst _ _ pres tpl lates => by simp only [Nd.map, map_idL tpl]; congr 1 <;> exact List.map_id _

theorem map_idL : ∀ ns : List Nd, mapL Mk.id ns = ns
  | [] => rfl
  | n :: ns => by simp only [mapL, map_id n, map_idL ns]
end

/-- The records only have to follow deriveds that were brought up to date. -/
theorem idle_ok {u : Bool} {S S' : Sto} (k : Step [] S S') : MkOk u u S S' Mk.id :=
  ⟨fun _ _ h => ⟨ri_step k h, rfl, rfl⟩, fun _ _ h => ⟨ri_step k h, rfl⟩, fun _ _ h => ⟨ei_step k h, rfl⟩⟩

/-- The state only follows deriveds that were brought up to date, or the lists of reactions change. -/
theorem inv_step {u : Bool} {t : Tm} {S S' : Sto} {n : Nd} (h : Inv u t ⟨S, n⟩) (k : Step [] S S') : Inv u t ⟨S', n⟩ := by
  have := inv_map h (k.wf h.wf) (idle_ok k) fun c _ hc => by rw [src_kept k hc (by simp)]
  rwa [map_id] at this

/-- The lists of reactions are no part of what an evaluation reads. -/
theorem sync_step (S : Sto) (n : Nd) : Step [] S (S.sync n) := by
  have hf : ∀ {c : CE}, Fresh S c → Fresh (S.sync n) c := fun h => by
    induction h with
    | src h => exact .src h
    | der h1 h2 h3 _ ih => exact .der h1 h2 h3 ih
  refine ⟨⟨fun _ => Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _⟩, fun _ h _ => ⟨rfl, fun _ => rfl, hf h⟩, fun h => ⟨h.le, fun c ds hd => ?_⟩⟩
  obtain ⟨a, b⟩ := h.der c ds hd
  exact ⟨a, b.grow ⟨fun _ => Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _⟩⟩

theorem inv_sync {u : Bool} {t : Tm} {S : Sto} {n : Nd} (h : Inv u t ⟨S, n⟩) : Inv u t ⟨S.sync n, n⟩ := inv_step h (sync_step S n)

/-! ## Rounds -/

theorem visits_ok {t : Tm} : ∀ (n : Nat) (o : TOut), Inv false t o.m → seen o.evs = [] → Inv false t (visits n o).m ∧ seen (visits n o).evs = []
  | 0, o, h, he => ⟨h, he⟩
  | n + 1, o, h, he => by
    simp only [visits]
    split
    · exact ⟨h, he⟩
    · rename_i q hq
      exact visits_ok n _ (inv_sync (step_inv h hq (by simp))) (by simp only [seen_append, he, seen_stp none _ _ q hq, List.nil_append])

theorem round_ok {t : Tm} {m : M} (h : Inv false t m) : Inv false t (round m).m ∧ seen (round m).evs = [] :=
  visits_ok _ _ ⟨h.wf, res_good t [] [] m.t _ h.good⟩ rfl

/-- **The rounds of a batch** (sec-processbatch step 5): if they end, nothing in the tree waits outside of the branches that are
    skipped. -/
theorem rounds_ok {t : Tm} : ∀ (n : Nat) {m : M}, Inv false t m → Inv false t (rounds n m).1.m ∧ seen (rounds n m).1.evs = [] ∧
    ((rounds n m).2 = true → (rounds n m).1.m.t.waitT = false)
  | 0, m, h => ⟨h, rfl, by simp [rounds]⟩
  | n + 1, m, h => by
    obtain ⟨g1, g2⟩ := round_ok h
    simp only [rounds]
    split
    · obtain ⟨k1, k2, k3⟩ := rounds_ok n g1
      exact ⟨k1, by simp only [seen_append, g2, k2, List.nil_append], k3⟩
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      exact ⟨g1, g2, fun _ => hc.2⟩

/-! ## Marks of a batch -/

theorem open_quiet {x : Eff} (h : Quiet false x.next) :
    Quiet true x := by
  unfold Eff.next at h
  split at h
  · rename_i hn; exact ⟨h.1, fun _ => by rw [hn]; rfl⟩
  · rename_i s hn
    obtain ⟨a, b⟩ := up_clean h.1
    exact ⟨b, fun _ => by rw [hn, a]; rfl⟩

theorem open_st {x : Eff} (h : x.next.st ≠ .dirty) :
    x.st ≠ .dirty := by
  intro hd; apply h; unfold Eff.next; split
  · exact hd
  · simp [Stat.up, hd]

theorem open_deps {x : Eff} : x.next.deps = x.deps := by
  unfold Eff.next; split <;> rfl

/-- What the batch had been given is not lost when it starts (sec-processbatch steps 1 to 3). -/
theorem open_ok (S : Sto) : MkOk true false S S openM := by
  refine ⟨fun e r h => ⟨⟨h.same, ?_, fun q => ?_⟩, rfl, rfl⟩, fun e r h => ⟨⟨h.same, ?_, fun q => ?_⟩, rfl⟩,
    fun pre x h => ⟨⟨h.kind, ?_, fun hd => h.ran (open_st hd), fun q => ?_, fun hr => ?_⟩, rfl⟩⟩
  · simp only [openM, open_deps]; exact h.hist
  · simp only [openM, open_deps]; exact h.held (open_quiet q)
  · simp only [openM, open_deps]; exact h.hist
  · simp only [openM, open_deps]; exact h.held (open_quiet q)
  · simp only [openM, open_deps]; exact h.known
  · simp only [openM, open_deps]; exact h.held (open_quiet q)
  · obtain ⟨S0, a, b, c⟩ := h.last hr
    exact ⟨S0, a, b, by simp only [openM, open_deps]; exact c⟩

theorem calm_ok (S : Sto) : MkOk true true S S calmM :=
  ⟨fun _ _ h => ⟨⟨h.same, h.hist, h.held⟩, rfl, rfl⟩, fun _ _ h => ⟨⟨h.same, h.hist, h.held⟩, rfl⟩,
    fun _ _ h => ⟨⟨h.kind, h.known, h.ran, h.held, h.last⟩, rfl⟩⟩

theorem ri_true {S : Sto} {e : CE} {r : Rec} (h : RI false S e r) : RI true S e r := ⟨h.same, h.hist, fun q => h.held ⟨q.1, by simp⟩⟩

theorem ei_true {pre : Bool} {S : Sto} {x : ENd} (h : EI false pre S x) : EI true pre S x :=
  ⟨h.kind, h.known, h.ran, fun q => h.held ⟨q.1, by simp⟩, h.last⟩

theorem id_ok (S : Sto) : MkOk false true S S Mk.id :=
  ⟨fun _ _ h => ⟨ri_true h, rfl, rfl⟩, fun _ _ h => ⟨ri_true h, rfl⟩, fun _ _ h => ⟨ei_true h, rfl⟩⟩

theorem inv_true {t : Tm} {m : M} (h : Inv false t m) : Inv true t m := by
  have := inv_map h h.wf (id_ok m.S) fun _ _ _ => rfl
  rwa [map_id] at this

/-! ## The turn of a user effect -/

theorem freshT_ok {S : Sto} : ∀ (e : CE) (c : CE), List.lookup c (freshT S e) = some true → Fresh S c
  | .lit _, _, h | .get _, _, h => by simp [freshT] at h
  | .memo s e, c, h => by
    by_cases hs : isSrc (.memo s e) = true
    · simp [freshT, hs] at h
    · have hs' : isSrc (.memo s e) = false := by simpa using hs
      simp only [freshT, hs', Bool.false_eq_true, ite_false, List.lookup] at h
      split at h
      · rename_i he
        have : c = .memo s e := by simpa using he
        subst this
        simp only [Option.some.injEq] at h
        split at h
        · cases h
        · rename_i ds hd
          rw [List.all_eq_true] at h
          refine .der hs' hd (fun d hm => by have := h d hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1) fun d hm => ?_
          have := h d hm
          simp only [Bool.and_eq_true, Bool.or_eq_true] at this
          rcases this.2 with h | h
          · exact .src h
          · cases hl : List.lookup d.1 (freshT S e) with
            | none => rw [hl] at h; cases h
            | some b => rw [hl] at h; exact freshT_ok e d.1 (hl.trans (congrArg some h))
      · exact freshT_ok e c h
  | .prop e, c, h | .nth e _, c, h | .un _ e, c, h => freshT_ok e c h
  | .add a b, c, h | .cat a b, c, h | .eq a b, c, h => by
    simp only [freshT, lookup_append] at h
    cases ha : List.lookup c (freshT S a) with
    | some x => rw [ha] at h; exact freshT_ok a c (ha.trans h)
    | none => rw [ha] at h; exact freshT_ok b c h
  | .cond x a b, c, h => by
    simp only [freshT, lookup_append] at h
    cases hx : List.lookup c (freshT S x) with
    | some y => rw [hx] at h; exact freshT_ok x c (hx.trans h)
    | none =>
      rw [hx] at h
      cases ha : List.lookup c (freshT S a) with
      | some y => rw [ha] at h; exact freshT_ok a c (ha.trans h)
      | none => rw [ha] at h; exact freshT_ok b c h

/-- **ScheduleSelfInvalidation misses nothing** (reactivity.set.self-invalidation): an effect that is not scheduled again after its
    run has read nothing that has another version or is not up to date now. -/
theorem self_ok {S : Sto} {e : CE} {ds : Deps} {ws : List CE} (h : (selfNx S e ds ws).getD .clean = .clean) : Held S ds := by
  unfold selfNx at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · rename_i h2
      intro d hd
      have a := List.any_eq_false.mp (by simpa using h1 : (ds.any fun d => ws.contains d.1 || S.ver d.1 != d.2) = false) d hd
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at a
      have b := List.all_eq_true.mp h2 d hd
      simp only [Bool.or_eq_true] at b
      refine ⟨a.2, ?_⟩
      rcases b with b | b
      · exact .src b
      · cases hl : List.lookup d.1 (freshT S e) with
        | none => rw [hl] at b; cases b
        | some x => rw [hl] at b; exact freshT_ok e d.1 (hl.trans (congrArg some b))
    · cases h

mutual
theorem find_mem (s : Spec) {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (x : ENd), Good u S t L env n → n.find s = some x →
    EI u false S x ∧ x.spec = s
  | .text e, L, env, n, x, h, hf => by obtain ⟨r, rfl, h⟩ := h; cases hf
  | .el tag as click kids, L, env, n, x, h, hf => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h; exact find_memL s kids L 0 env ns x h2 hf
  | .ifb c a b, L, env, n, x, h, hf => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine find_items s items x (fun n hn => ?_) hf
    obtain ⟨k, bo, s0, h0, kids, rfl, hG⟩ := h.each n hn
    refine ⟨k, bo, s0, h0, kids, rfl, fun x hx => ?_⟩
    by_cases h0 : k = 0
    · simp only [h0, ite_true] at hG; exact find_memL s a _ 0 env kids x hG hx
    · simp only [h0, ite_false] at hG; exact find_memL s b _ 0 env kids x hG hx
  | .each keyed c body, L, env, n, x, h, hf => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine find_items s items x (fun n hn => ?_) hf
    obtain ⟨k, bo, s0, h0, kids, rfl, hG⟩ := h.each n hn
    exact ⟨k, bo, s0, h0, kids, rfl, fun x hx => find_memL s body _ 0 _ kids x hG hx⟩
  | .comp props script body, L, env, n, x, h, hf => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    simp only [Nd.find] at hf
    cases hl : findL s ns with
    | some y => rw [hl] at hf; cases hf; exact find_memL s body L 0 _ ns x h5 hl
    | none =>
      rw [hl] at hf
      exact ⟨h4 x (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf⟩

theorem find_memL (s : Spec) {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (x : ENd),
    GoodL u S ts L i env ns → findL s ns = some x → EI u false S x ∧ x.spec = s
  | [], _, _, _, ns, x, h, hf => by subst h; cases hf
  | t :: ts, L, i, env, ns, x, h, hf => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [findL] at hf
    cases hl : n.find s with
    | some y => rw [hl] at hf; cases hf; exact find_mem s t _ env n x h1 hl
    | none => rw [hl] at hf; exact find_memL s ts L (i + 1) env ns' x h2 hf

theorem find_items (s : Spec) {u : Bool} {S : Sto} : ∀ (items : List Nd) (x : ENd), (∀ n ∈ items, ∃ k born s0 h kids, n = .item k born s0 h kids ∧
    ∀ x, findL s kids = some x → EI u false S x ∧ x.spec = s) → findL s items = some x → EI u false S x ∧ x.spec = s
  | [], x, _, hf => by cases hf
  | n :: ns, x, h, hf => by
    simp only [findL] at hf
    cases hl : n.find s with
    | some y =>
      rw [hl] at hf; cases hf
      obtain ⟨k, bo, s0, h0, kids, rfl, g⟩ := h n List.mem_cons_self
      simp only [Nd.find] at hl
      split at hl
      · cases hl
      · exact g _ hl
    | none => rw [hl] at hf; exact find_items s ns x (fun n hn => h n (List.mem_cons_of_mem _ hn)) hf
end

theorem same_mark (p : Phase) (S : Sto) (ws : List CE) : Same (markM p S ws) := fun _ => ⟨rfl, rfl, rfl⟩

/-- RunEagerBlocks (sec-runeagerblocks). -/
theorem eloop_ok {t : Tm} : ∀ (n : Nat) (o : List BName) {m : M}, Inv true t m → Inv true t (eloop n o m).1 ∧ (eloop n o m).1.t.dom = m.t.dom ∧
    seen (eloop n o m).2 = []
  | 0, _, m, h => ⟨h, rfl, rfl⟩
  | n + 1, o, m, h => by
    simp only [eloop]
    split
    · exact ⟨h, rfl, rfl⟩
    · split
      · exact ⟨h, rfl, rfl⟩
      rename_i q hq
      obtain ⟨g1, g2, g3⟩ := eloop_ok n _ (inv_sync (step_inv (p := .user) h hq fun _ => rfl))
      exact ⟨g1, g2.trans (dom_eager _ m.S (same_mark _ _ _) m.t q hq), by simp only [seen_append, seen_stp _ _ _ q hq, g3, List.nil_append]⟩

/-- The change of the records when the effect with the specification `s` gets a new record. -/
theorem with_ok {S S' : Sto} {m : Mk} (hm : MkOk true true S S' m) {s : Spec} {ran : Bool} {x : Eff} (hs : s.k ≠ .pre)
    (hx : EI true false S' ⟨s, ran, x⟩) : MkOk true true S S' (withE m s ran x) := by
  refine ⟨hm.r, hm.b, fun pre y h => ?_⟩
  simp only [withE]
  split
  · rename_i he
    have : pre = false := by
      cases pre
      · rfl
      · exact absurd (he ▸ h.kind.mpr rfl) hs
    subst this
    exact ⟨hx, he.symm⟩
  · exact hm.e pre y h

theorem mark_after {S S1 S' : Sto} {ws : List CE} (hw : Wf S1) (k : Step [] S S1) (k' : Step ws S1 S') : MkOk true true S S' (markM .user S1 ws) :=
  have h := mark_ok (u := true) (p := .user) (fun _ => rfl) hw k'
  ⟨fun e r x => h.r e r (ri_step k x), fun e r x => h.b e r (ri_step k x), fun p x y => h.e p x (ei_step k y)⟩

theorem keep_gets {ws : List CE} {S S' : Sto} (k : Step ws S S') (h : ∀ c ∈ ws, IsGet c) : Keep S S' (At []) :=
  step_keep k fun c hc => not_at_get (h c hc)

theorem keep_clean {x y : Option Stat} (h : (keepNx x y).getD .clean = .clean) : y.getD .clean = .clean := by
  cases x with
  | none => exact h
  | some a =>
    cases y with
    | none => rfl
    | some b => exact (up_clean (s := b) (o := a) h).1

/-- What a turn does (`d`: IsDirty, with the state after it). -/
structure TurnOk (t : Tm) (m : M) (s : Spec) (x : ENd) : Prop where
  /-- an effect that is not dirty has no run, and nothing is written -/
  idle : (dec x.e x.x m.S).2 = false → (turn m s).2 = [] ∧ (turn m s).1.S = (dec x.e x.x m.S).1
  /-- a dirty one is torn down and runs, with the document and the current values; then only blocks run -/
  runs : (dec x.e x.x m.S).2 = true → s.k ≠ .destroy → ∃ rest, seen rest = [] ∧
    (turn m s).2 = x.stop ++ .run s.t s.l m.t.dom :: (runFn (some s.t) true s.fn ((dec x.e x.x m.S).1.sync m.t)).evs ++ rest
  /-- the function of `onDestroy` is only its teardown -/
  wait : s.k = .destroy → (turn m s).2 = []

/-- **The turn of a user effect** (sec-runusereffects): it runs if it is dirty now, and the document stays. -/
theorem turn_ok {t : Tm} {m : M} (h : Inv true t m) (s : Spec) : Inv true t (turn m s).1 ∧ (turn m s).1.t.dom = m.t.dom ∧
    (m.t.find s = none → turn m s = (m, [])) ∧ ∀ x, m.t.find s = some x → TurnOk t m s x := by
  cases hf : m.t.find s with
  | none => exact ⟨by simp only [turn, hf]; exact h, by simp only [turn, hf], fun _ => by simp only [turn, hf], by simp⟩
  | some x =>
    obtain ⟨hx, hs⟩ := find_mem s t [] [] m.t x h.good hf
    obtain ⟨d1, d2, _⟩ := dec_ok h.wf hx.known
    have hw1 := d1.wf h.wf
    have hk : s.k ≠ .pre := fun hk => by have := hx.kind.mp (hs ▸ hk); cases this
    have he : x.e = fnExp s.fn := by rw [← hs]; rfl
    cases hd : (dec x.e x.x m.S).2 with
    | false =>
      have hturn : turn m s = (⟨(dec x.e x.x m.S).1, m.t.map (withE .id s x.ran { x.x with st := .clean })⟩, []) := by
        simp only [turn, hf, hd, Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_, by simp, fun y hy => ?_⟩
      · rw [hturn]
        refine inv_map h hw1 (with_ok (idle_ok d1) hk ?_) fun c _ hc => by rw [src_kept d1 hc (by simp)]
        have hx' := ei_step d1 hx
        refine ⟨by simp [hk], fun d hd => by have := hx.known d hd; rw [he] at this; exact this, fun _ => hx.ran (dec_dirty hd), fun q => ?_,
          fun hr => hs ▸ hx'.last hr⟩
        rcases d2 hd with hc | hc
        · exact (hx.held ⟨hc, q.2⟩).step d1
        · exact hc
      · rw [hturn]; exact dom_map (fun _ => ⟨rfl, rfl, rfl⟩) m.t
      · cases hy
        exact ⟨fun _ => by rw [hturn]; exact ⟨rfl, rfl⟩, fun h => (by rw [hd] at h; cases h), fun _ => by rw [hturn]⟩
    | true =>
      by_cases hk' : s.k = .destroy
      · have hturn : turn m s = (⟨(dec x.e x.x m.S).1, m.t.map (withE .id s true ⟨.clean, none, [], false, none⟩)⟩, []) := by
          simp only [turn, hf, hd, hk', ite_true]
        refine ⟨?_, ?_, by simp, fun y hy => ?_⟩
        · rw [hturn]
          refine inv_map h hw1 (with_ok (idle_ok d1) hk ?_) fun c _ hc => by rw [src_kept d1 hc (by simp)]
          exact ⟨by simp [hk], by simp, fun _ => rfl, fun _ => .nil _, fun _ => ⟨_, hw1, .refl _, by simp [depsOf, hk']⟩⟩
        · rw [hturn]; exact dom_map (fun _ => ⟨rfl, rfl, rfl⟩) m.t
        · cases hy
          exact ⟨fun h => (by rw [hd] at h; cases h), fun _ h => absurd hk' h, fun _ => by rw [hturn]⟩
      · have d1 := d1.then (sync_step (dec x.e x.x m.S).1 m.t)
        have hw1 := d1.wf h.wf
        let S := (dec x.e x.x m.S).1.sync m.t
        obtain ⟨f1, f2, f3, _⟩ := runFn_ok (some s.t) true s.fn S hw1
        let r := runFn (some s.t) true s.fn S
        let ds := if s.k = .user then r.deps else []
        let t' := m.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)
        let l := eloop ((t'.size + 1) * (t'.size + 1)) (S.eager r.ws) ⟨r.S.sync t', t'⟩
        have hturn : turn m s = (⟨l.1.S, l.1.t.map calmM⟩, x.stop ++ .run s.t s.l m.t.dom :: r.evs ++ l.2) := by
          simp only [turn, hf, hd, hk', ite_true, ite_false]; rfl
        have h1 : Inv true t ⟨r.S, t'⟩ := by
          refine inv_map h (f1.wf hw1) (with_ok (mark_after hw1 d1 f1) hk ?_) fun c ha hc => ?_
          · refine ⟨by simp [hk], fun d hd => ?_, fun _ => rfl, fun q => self_ok (keep_clean (q.2 rfl)), fun _ => ⟨_, hw1, f1.grow, by simp only [depsOf, hk, ite_false]; rfl⟩⟩
            by_cases hu : s.k = .user
            · exact f2 d (by simpa only [ds, hu, ite_true] using hd)
            · simp only [ds, hu, ite_false] at hd; cases hd
          · rw [keep_gets f1 f3 c ha hc, src_kept d1 hc (by simp)]
        obtain ⟨e1, e2, e3⟩ := eloop_ok ((t'.size + 1) * (t'.size + 1)) (S.eager r.ws) (inv_sync h1)
        have hdom : t'.dom = m.t.dom := dom_map (fun _ => ⟨rfl, rfl, rfl⟩) m.t
        refine ⟨?_, ?_, by simp, fun y hy => ?_⟩
        · rw [hturn]; exact inv_map e1 e1.wf (calm_ok _) fun _ _ _ => rfl
        · rw [hturn]; exact (dom_map (fun _ => ⟨rfl, rfl, rfl⟩) _).trans (e2.trans hdom)
        · cases hy
          exact ⟨fun h => (by rw [hd] at h; cases h), fun _ _ => ⟨_, e3, by rw [hturn]⟩, fun h => absurd h hk'⟩

/-- When an effect is dirty (sec-isdirty): if a change marked it `dirty`, or if it is `maybe-dirty` and, after its dependencies
    were brought up to date, one of them has another version than its last run read. -/
theorem chk_iff {T : Tbl} {e : CE} (ht : TblOk T e) : ∀ {ds : Deps} {S : Sto}, (∀ d ∈ ds, Known e d.1) → Wf S →
    ((chk T ds S).2 = true ↔ ∃ d ∈ ds, (chk T ds S).1.ver d.1 ≠ d.2)
  | [], S, _, _ => by simp [chk]
  | d :: ds, S, hk, hw => by
    obtain ⟨h1, h2, _⟩ := ht.op (hk d List.mem_cons_self) hw
    simp only [chk]
    split
    · rename_i hv
      have hk' : ∀ d ∈ ds, Known e d.1 := fun d h => hk d (List.mem_cons_of_mem _ h)
      rw [chk_iff ht hk' (h1.wf hw)]
      have := ((chk_ok ht hk' (h1.wf hw)).1.same h2).1
      simp [this, hv]
    · rename_i hv; simp [hv]

theorem dec_iff {e : CE} {x : Eff} {S : Sto} (hw : Wf S) (hk : ∀ d ∈ x.deps, Known e d.1) : (dec e x S).2 = true ↔
    x.st = .dirty ∨ (x.st = .maybe ∧ ∃ d ∈ x.deps, (dec e x S).1.ver d.1 ≠ d.2) := by
  cases hs : x.st with
  | clean => simp [dec, hs]
  | dirty => simp [dec, hs]
  | maybe => simp only [dec, hs]; rw [chk_iff (subs_ok e) hk hw]; simp

/-- **What a user effect writes marks the others for the next batch** (reactivity.effect.invalidated-during-user-effects, step 3 of sec-scheduleeffect):
    the status with which another user effect has its turn stays, so one that nothing marked before does not run now; and an
    effect that depends on the write has a mark afterwards. -/
theorem user_mark (S : Sto) (ws : List CE) (x : ENd) : ((markM .user S ws).e x).x.st = x.x.st ∧
    (hits S ws x.e x.x.deps = true → ((markM .user S ws).e x).x.busy = true ∨ ((markM .user S ws).e x).x.nx.isSome = true) := by
  simp only [markM, Eff.mark]
  split
  · split
    · rename_i hd; exact ⟨rfl, fun _ => .inl (by simp [Eff.busy, hd])⟩
    · exact ⟨rfl, fun _ => .inr rfl⟩
  · rename_i hh; exact ⟨rfl, fun h => absurd h hh⟩

/-- The turns: the effects that run are among `ss`, in its order, and see the document `d`. -/
theorem turns_ok {t : Tm} : ∀ (ss : List Spec) {m : M}, Inv true t m → Inv true t (turns ss m).1 ∧ (turns ss m).1.t.dom = m.t.dom ∧
    (seen (turns ss m).2).Sublist (ss.map fun s => (s.t, s.l, m.t.dom))
  | [], m, h => ⟨h, rfl, .slnil⟩
  | s :: ss, m, h => by
    obtain ⟨h1, h2, h3, h4⟩ := turn_ok h s
    obtain ⟨g1, g2, g3⟩ := turns_ok ss h1
    refine ⟨g1, g2.trans h2, ?_⟩
    rw [h2] at g3
    simp only [turns, seen_append, List.map_cons]
    have key : seen (turn m s).2 = [] ∨ seen (turn m s).2 = [(s.t, s.l, m.t.dom)] := by
      cases hf : m.t.find s with
      | none => rw [h3 hf]; exact .inl rfl
      | some x =>
        obtain ⟨a, b, c⟩ := h4 x hf
        by_cases hk : s.k = .destroy
        · rw [c hk]; exact .inl rfl
        · cases hd : (dec x.e x.x m.S).2 with
          | false => rw [(a hd).1]; exact .inl rfl
          | true =>
            obtain ⟨rest, e1, e2⟩ := b hd hk
            right
            rw [e2]
            simp only [List.append_assoc, List.cons_append, seen_append, seen_stop, List.nil_append]
            simp only [seen, List.filterMap_cons]
            have := seen_fn (some s.t) true s.fn ((dec x.e x.x m.S).1.sync m.t)
            simp only [seen] at this e1
            simp only [List.filterMap_append, this, e1, List.append_nil]
    rcases key with key | key <;> rw [key]
    · exact g3.cons _
    · exact g3.cons_cons _

/-! ## Batches and flushes -/

theorem env_nil (S : Sto) : EnvV S [] := fun _ h => by cases h

/-- **One batch of any component** (sec-processbatch, reactivity.effect.order-update, effect.order.siblings): its user
    effects see the DOM that is finished for the values that the traversal left, and run in the order in which the last round
    collected them, each at most once. -/
theorem batch_ok {t : Tm} {k : Nat} {m : M} (h : Inv true t m) (hb : (batch k m).2 = true) : Inv true t (batch k m).1.1 ∧
    ∃ (S1 : Sto) (coll : List Spec), ((seeA S1).tm t [] []).cur ∧ (batch k m).1.1.t.dom = ((seeA S1).tm t [] []).dom ∧
      (seen (batch k m).1.2).Sublist (coll.map fun s => (s.t, s.l, ((seeA S1).tm t [] []).dom)) ∧
      coll = (rounds k ⟨m.S, m.t.map openM⟩).1.coll := by
  have h0 : Inv false t ⟨m.S, m.t.map openM⟩ := inv_map h h.wf (open_ok _) fun _ _ _ => rfl
  obtain ⟨g1, g2, g3⟩ := rounds_ok k h0
  simp only [batch] at hb ⊢
  split at hb
  · rename_i hr
    simp only [hr, ite_true]
    obtain ⟨s1, _, _, s3⟩ := see_ok g1.wf t [] [] _ (env_nil _) g1.good (g3 hr)
    have h1 := inv_sync (⟨g1.wf, com_good t [] [] _ g1.good⟩ :
      Inv false t ⟨(rounds k ⟨m.S, m.t.map openM⟩).1.m.S, (comN (rounds k ⟨m.S, m.t.map openM⟩).1.m.t).2⟩)
    obtain ⟨u1, u2, u3⟩ := turns_ok (rounds k ⟨m.S, m.t.map openM⟩).1.coll (inv_true h1)
    refine ⟨u1, _, _, s3, u2.trans s1, ?_, rfl⟩
    simp only [seen_append, g2, seen_com, List.nil_append, ← s1]
    exact u3
  · cases hb

mutual
theorem com_idle : ∀ n : Nd, n.pends = false → comN n = ([], n)
  | .text _, _ => rfl
  | .el _ _ _ kids, h => by simp only [comN, com_idleL kids h]
  | .blk _ _ _ _ p _ items, h => by
    simp only [Nd.pends, Bool.or_eq_false_iff] at h
    simp only [comN, h.1, Bool.false_eq_true, ite_false, com_idleL items h.2]
  | .item _ _ _ _ kids, h => by simp only [comN, com_idleL kids h, ite_self]
  | .inst _ _ _ tpl _, h => by simp only [comN, com_idleL tpl h]

theorem com_idleL : ∀ ns : List Nd, pendsL ns = false → comL ns = ([], ns)
  | [], _ => rfl
  | n :: ns, h => by
    simp only [pendsL, Bool.or_eq_false_iff] at h
    simp only [comL, com_idle n h.1, com_idleL ns h.2, List.nil_append]
end

/-- Nothing marks an effect, in no batch. -/
def Off (_ : CE) (x : Eff) : Bool := x.busy || x.nx.isSome

theorem open_off {x : Eff} (h : (x.busy || x.nx.isSome) = false) : x.next = x := by
  simp only [Bool.or_eq_false_iff] at h
  unfold Eff.next
  split
  · rfl
  · rename_i s hs; rw [hs] at h; simp at h

mutual
theorem open_idle : ∀ n : Nd, n.any Off = false → n.map openM = n ∧ n.waitT = false ∧ ∀ x ∈ n.ends, Off x.e x.x = false
  | .text r, h => by
    simp only [Nd.any, Off] at h
    refine ⟨by simp only [Nd.map, openM, open_off h], (Bool.or_eq_false_iff.mp h).1, by simp [Nd.ends]⟩
  | .el _ as _ kids, h => by
    simp only [Nd.any, Bool.or_eq_false_iff] at h
    obtain ⟨g1, g2, g3⟩ := open_idleL kids h.2
    have ha := List.any_eq_false.mp h.1
    refine ⟨?_, ?_, g3⟩
    · simp only [Nd.map, g1]; congr 1
      refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
      simp only [openM, open_off (by simpa [Off] using ha r hr : (r.x.busy || r.x.nx.isSome) = false)]; rfl
    · simp only [Nd.waitT, g2, Bool.or_false]
      exact List.any_eq_false.mpr fun r hr => by have := ha r hr; simp only [Off, Bool.or_eq_true, not_or] at this; exact this.1
  | .blk _ _ _ _ _ r items, h => by
    simp only [Nd.any, Bool.or_eq_false_iff] at h
    obtain ⟨g1, g2, g3⟩ := open_idleL items h.2
    refine ⟨by simp only [Nd.map, g1]; simp only [openM, open_off h.1], ?_, g3⟩
    simp only [Nd.waitT, g2, Bool.or_false]; exact (Bool.or_eq_false_iff.mp h.1).1
  | .item _ _ _ _ kids, h => by
    obtain ⟨g1, g2, g3⟩ := open_idleL kids h
    exact ⟨by simp only [Nd.map, g1], by simp only [Nd.waitT, g2, Bool.and_false], g3⟩
  | .inst _ _ pres tpl lates, h => by
    simp only [Nd.any, Bool.or_eq_false_iff] at h
    obtain ⟨g1, g2, g3⟩ := open_idleL tpl h.1.2
    have ha := List.any_eq_false.mp h.1.1
    have hb := List.any_eq_false.mp h.2
    have hm : ∀ xs : List ENd, (∀ x ∈ xs, ¬ Off x.e x.x = true) → xs.map openM.e = xs := fun xs hx => by
      refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
      simp only [openM, open_off (by simpa [Off] using hx r hr : (r.x.busy || r.x.nx.isSome) = false)]; rfl
    refine ⟨by simp only [Nd.map, g1, hm _ ha, hm _ hb], ?_, fun x hx => ?_⟩
    · simp only [Nd.waitT, g2, Bool.or_false]
      exact List.any_eq_false.mpr fun r hr => by have := ha r hr; simp only [Off, Bool.or_eq_true, not_or] at this; exact this.1
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · simpa using ha x hx
        · exact g3 x hx
      · simpa using hb x hx

theorem open_idleL : ∀ ns : List Nd, anyL Off ns = false → mapL openM ns = ns ∧ waitTL ns = false ∧ ∀ x ∈ endsL ns, Off x.e x.x = false
  | [], _ => ⟨rfl, rfl, by simp [endsL]⟩
  | n :: ns, h => by
    simp only [anyL, Bool.or_eq_false_iff] at h
    obtain ⟨g1, g2, g3⟩ := open_idle n h.1
    obtain ⟨k1, k2, k3⟩ := open_idleL ns h.2
    refine ⟨by simp only [mapL, g1, k1], by simp only [waitTL, g2, k2]; rfl, fun x hx => ?_⟩
    exact (List.mem_append.mp hx).elim (g3 x) (k3 x)
end

/-- **Nothing is lost** (reactivity.inv.no-lost-updates, batch.inv.flush-completeness): the tree shows the DOM of the component `t`
    for the values of the state `S`, the effects are those of `t` for these values, and each of them has run and has read
    nothing that changed since: its dependencies, which are those of a run in an earlier state, have the versions that
    it read, and deriveds among them are up to date. -/
structure Settled (t : Tm) (S : Sto) (n : Nd) : Prop where
  dom : n.dom = ((seeA S).tm t [] []).dom
  cur : ((seeA S).tm t [] []).cur
  effs : n.ends.map (·.spec) = ((seeA S).tm t [] []).effs
  hands : ∀ up, n.handlers up = ((seeA S).tm t [] []).hands up
  ran : ∀ x ∈ n.ends, x.ran = true ∧ Held S x.x.deps ∧ ∃ S0, Wf S0 ∧ Grow S0 S ∧ x.x.deps = depsOf x.spec S0

theorem settled_ok {t : Tm} {m : M} (h : Inv true t m) (hn : m.t.waits = false) : Settled t m.S m.t := by
  simp only [Nd.waits, Bool.or_eq_false_iff] at hn
  obtain ⟨h1, h2, h3⟩ := open_idle m.t hn.1
  have h0 : Inv false t ⟨m.S, m.t.map openM⟩ := inv_map h h.wf (open_ok _) fun _ _ _ => rfl
  rw [h1] at h0
  obtain ⟨s1, s2, s4, s3⟩ := see_ok h0.wf t [] [] _ (env_nil _) h0.good h2
  rw [com_idle _ hn.2] at s1 s2 s4
  refine ⟨s1, s3, s2, s4, fun x hx => ?_⟩
  obtain ⟨pre, he⟩ := good_ends t [] [] _ h0.good x hx
  have hq := busy_clean (Bool.or_eq_false_iff.mp (h3 x hx)).1
  have hr := he.ran (by rw [hq]; simp)
  exact ⟨hr, he.held ⟨hq, by simp⟩, he.last hr⟩

theorem batch_inv {t : Tm} {k : Nat} {m : M} (h : Inv true t m) : Inv true t (batch k m).1.1 := by
  cases hb : (batch k m).2 with
  | true => exact (batch_ok h hb).1
  | false =>
    have h0 : Inv false t ⟨m.S, m.t.map openM⟩ := inv_map h h.wf (open_ok _) fun _ _ _ => rfl
    simp only [batch] at hb ⊢
    split at hb
    · cases hb
    · rename_i hr; simp only [hr]; exact inv_true (rounds_ok k h0).1

/-- **A flush** (sec-flushbatch): when it ends, nothing waits. -/
theorem flush_ok {t : Tm} : ∀ (r k : Nat) {m : M}, Inv true t m → Inv true t (flush r k m).1.1 ∧
    ((flush r k m).2 = true → (flush r k m).1.1.t.waits = false)
  | _, 0, m, h => ⟨by simpa only [flush] using h, by simp [flush]⟩
  | r, k + 1, m, h => by
    simp only [flush]
    split
    · split
      · obtain ⟨g1, g2⟩ := flush_ok _ k (batch_inv h)
        exact ⟨g1, g2⟩
      · rename_i hb; exact ⟨batch_inv h, fun h => absurd h hb⟩
    · rename_i hw; exact ⟨h, fun _ => by simpa using hw⟩

/-- The batches of a flush: each starts in the state that the one before left. -/
inductive Batches (r : Nat) : M → List (M × List Ev) → M → Prop
  | nil {m : M} : Batches r m [] m
  | cons {m m' : M} {bs : List (M × List Ev)} : m.t.waits = true → (batch r m).2 = true → Batches r (batch r m).1.1 bs m' →
      Batches r m ((m, (batch r m).1.2) :: bs) m'

/-- Rounds that end are the same with a larger bound. -/
theorem rounds_mono : ∀ {n k : Nat} {m : M}, n ≤ k → (rounds n m).2 = true → rounds k m = rounds n m
  | 0, _, _, _, h => by cases h
  | n + 1, 0, _, h, _ => by omega
  | n + 1, k + 1, m, hk, h => by
    simp only [rounds] at h ⊢
    split at h
    · rename_i hc; simp only [hc, ite_true]; rw [rounds_mono (by omega) h]
    · rename_i hc; simp only [hc, Bool.false_eq_true, ite_false]

theorem batch_mono {n k : Nat} {m : M} (hk : n ≤ k) (h : (batch n m).2 = true) : batch k m = batch n m := by
  have hr : (rounds n ⟨m.S, m.t.map openM⟩).2 = true := by
    simp only [batch] at h; split at h
    · assumption
    · cases h
  simp only [batch, rounds_mono hk hr]

/-- A flush that ends is a sequence of batches, and has their side effects. -/
theorem flush_batches {q : Nat} : ∀ (r k : Nat) (m : M), r ≤ q → (flush r k m).2 = true →
    ∃ bs, Batches q m bs (flush r k m).1.1 ∧ (flush r k m).1.2 = bs.flatMap (·.2)
  | r, 0, m, _, _ => ⟨[], by simp only [flush]; exact .nil, by simp only [flush]; rfl⟩
  | r, k + 1, m, hr, h => by
    simp only [flush] at h ⊢
    split at h
    · rename_i hw
      simp only [hw, ite_true]
      split at h
      · rename_i hb
        simp only [hb, ite_true]
        obtain ⟨bs, g1, g2⟩ := flush_batches (r - used r ⟨m.S, m.t.map openM⟩) k _ (Nat.le_trans (Nat.sub_le _ _) hr) h
        have e := batch_mono hr hb
        exact ⟨_ :: bs, .cons hw (by rw [e]; exact hb) (by rw [e]; exact g1), by simp only [List.flatMap_cons, g2, e]⟩
      · rename_i hb; exact absurd h hb
    · rename_i hw
      simp only [hw]
      exact ⟨[], .nil, rfl⟩

/-! ## Operations -/

/-- The state of a component of the client. -/
def StOk (t : Tm) (s : St) : Prop := Wf s.S ∧ ∀ n, s.tree = some n → Inv true t ⟨s.S, n⟩

theorem mount_ok (p : App) : StOk p.tm (mountApp p).1 := by
  obtain ⟨h1, _, h3⟩ := inst_ok (u := true) p.tm [] [] .empty wf_empty
  have h := inv_sync (⟨h1.wf wf_empty, h3⟩ : Inv true p.tm ⟨(inst p.tm [] [] .empty).S, (inst p.tm [] [] .empty).n⟩)
  exact ⟨h.wf, fun n hn => by cases hn; exact h⟩

/-- An operation keeps the state good; a click and a write do not change the document. -/
theorem op_ok {t : Tm} {s : St} (h : StOk t s) (o : Op) : StOk t (opRun o s).1.1 ∧
    ((∀ k, o ≠ .flush k) → o ≠ .unmount → ∀ n, s.tree = some n → ∃ n', (opRun o s).1.1.tree = some n' ∧ n'.dom = n.dom) := by
  obtain ⟨hw, hn⟩ := h
  unfold opRun
  split
  · rename_i ht
    split
    · exact ⟨⟨(set_step (c := .get _) rfl _ hw).wf hw, by simp [ht]⟩, by simp [ht]⟩
    · exact ⟨⟨hw, hn⟩, by simp [ht]⟩
  · rename_i n ht
    have hi := hn n ht
    split
    · rename_i i
      obtain ⟨g1, _, g3, _⟩ := runFn_ok none true (dispatch ⟨.el i, "click", true⟩ (n.handlers [])).flatten s.S hw
      exact ⟨⟨g1.wf hw, fun n' h => by cases h; exact inv_map hi (g1.wf hw) (mark_ok (by simp) hw g1) (keep_gets g1 g3)⟩,
        fun _ _ m h => by rw [ht] at h; cases h; exact ⟨_, rfl, dom_map (same_mark _ _ _) _⟩⟩
    · rename_i e
      obtain ⟨g1, _, g3, _⟩ := runFn_ok none true (dispatch e (n.handlers [])).flatten s.S hw
      exact ⟨⟨g1.wf hw, fun n' h => by cases h; exact inv_map hi (g1.wf hw) (mark_ok (by simp) hw g1) (keep_gets g1 g3)⟩,
        fun _ _ m h => by rw [ht] at h; cases h; exact ⟨_, rfl, dom_map (same_mark _ _ _) _⟩⟩
    · rename_i x v
      have g1 := set_step (c := .get x) rfl ⟨v, none⟩ hw
      exact ⟨⟨g1.wf hw, fun n' h => by
          cases h
          exact inv_map hi (g1.wf hw) (mark_ok (by simp) hw g1) (keep_gets g1 fun c hc => by cases set_ws hc; exact ⟨x, rfl⟩)⟩,
        fun _ _ m h => by rw [ht] at h; cases h; exact ⟨_, rfl, dom_map (same_mark _ _ _) _⟩⟩
    · rename_i k
      have g := (flush_ok k k hi).1
      exact ⟨⟨g.wf, fun n' h => by cases h; exact g⟩, fun h => absurd rfl (h k)⟩
    · exact ⟨⟨hw, by simp⟩, fun _ h => absurd rfl h⟩

theorem ops_ok {t : Tm} : ∀ (os : List Op) {s : St}, StOk t s → StOk t (runOps os s).1.1
  | [], _, h => h
  | o :: os, s, h => by
    simp only [runOps]
    split
    · exact ops_ok os (op_ok h o).1
    · exact (op_ok h o).1

/-- A state that the component reaches on the client. -/
def Reached (p : App) (s : St) : Prop := ∃ os, s = (runOps os (mountApp p).1).1.1

theorem reach_ok {p : App} {s : St} (h : Reached p s) : StOk p.tm s := by obtain ⟨os, rfl⟩ := h; exact ops_ok os (mount_ok p)

/-- **Any component on the client, after a flush** (conformance.runtime.client): in every state that a component reaches, a
    flush that ends leaves it settled, whatever its effects write. -/
theorem client_settled {p : AppX} {s : St} (h : Reached p.lower s) {n : Nd} (hn : s.tree = some n) (k : Nat)
    (he : (flush k k ⟨s.S, n⟩).2 = true) : Settled p.lower.tm (flush k k ⟨s.S, n⟩).1.1.S (flush k k ⟨s.S, n⟩).1.1.t := by
  obtain ⟨g1, g2⟩ := flush_ok k k ((reach_ok h).2 n hn)
  exact settled_ok g1 (g2 he)

/-- **Any component on the client, its user effects** (conformance.runtime.client): a flush that ends is a sequence of batches; in each
    of them the user effects run in the order in which the last round of the traversal collected them, each at most once,
    and see the DOM for the values that the traversal left, which no user effect of the batch changes. -/
theorem client_batches {p : AppX} {s : St} (h : Reached p.lower s) {n : Nd} (hn : s.tree = some n) (k : Nat)
    (he : (flush k k ⟨s.S, n⟩).2 = true) : ∃ bs, Batches k ⟨s.S, n⟩ bs (flush k k ⟨s.S, n⟩).1.1 ∧
      (flush k k ⟨s.S, n⟩).1.2 = bs.flatMap (·.2) ∧ ∀ b ∈ bs, ∃ S1 : Sto, (p.sem (seeA S1)).cur ∧
        (batch k b.1).1.1.t.dom = (p.sem (seeA S1)).dom ∧
        (seen b.2).Sublist ((rounds k ⟨b.1.S, b.1.t.map openM⟩).1.coll.map fun s => (s.t, s.l, (p.sem (seeA S1)).dom)) := by
  obtain ⟨bs, h1, h2⟩ := flush_batches k k _ (Nat.le_refl k) he
  refine ⟨bs, h1, h2, ?_⟩
  have hi := (reach_ok h).2 n hn
  generalize (⟨s.S, n⟩ : M) = m at h1 hi
  generalize (flush k k _).1.1 = m' at h1
  clear h2 he
  induction h1 with
  | nil => simp
  | @cons m m' bs hw hb _ ih =>
    obtain ⟨g1, S1, coll, a, b, c, d⟩ := batch_ok hi hb
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨S1, ?_, ?_, ?_⟩
      · rw [← app_ok]; exact a
      · rw [← app_ok]; exact b
      · rw [← app_ok, ← d]; exact c
    · exact ih g1 x hx

/-- What the statement `Settled` says for the source text of the component. -/
theorem settled_source {p : AppX} {S : Sto} {n : Nd} (h : Settled p.lower.tm S n) : n.dom = (p.sem (seeA S)).dom ∧ (p.sem (seeA S)).cur ∧
    n.ends.map (·.spec) = (p.sem (seeA S)).effs := by
  rw [← app_ok]; exact ⟨h.dom, h.cur, h.effs⟩

/-! ## Clicks and writes -/

/-- **What the statements of a function do**, one after the other (reactivity.set.value, sec-get): `Acts S as ls S'` says that `as` logs
    the values `ls` and leaves the state `S'`. A statement first evaluates its expression: this changes no `$state` variable,
    and brings the deriveds up to date that the expression reads, so the value `pv S1 e` is the current one. A log records it,
    and an assignment gives it to the variable, and to no other. -/
inductive Acts : Sto → List CAct → List (Nat × Val) → Sto → Prop
  | nil {S : Sto} : Acts S [] [] S
  | log {S S1 S' : Sto} {l : Nat} {e : CE} {as : List CAct} {ls : List (Nat × Val)} : (∀ y, S1.val (.get y) = S.val (.get y)) →
      (∀ c ∈ sigs S1 e, Fresh S1 c) → Acts S1 as ls S' → Acts S (.log l e :: as) ((l, (pv S1 e).v) :: ls) S'
  | set {S S1 S2 S' : Sto} {x : Src} {e : CE} {as : List CAct} {ls : List (Nat × Val)} : (∀ y, S1.val (.get y) = S.val (.get y)) →
      (∀ c ∈ sigs S1 e, Fresh S1 c) → (S2.val (.get x)).v = (pv S1 e).v →
      ((pv S1 e).v.isArr = true → (pv S1 e).id = none ∨ (S2.val (.get x)).id = (pv S1 e).id) →
      (∀ y, y ≠ x → S2.val (.get y) = S.val (.get y)) → Acts S2 as ls S' → Acts S (.set x e :: as) ls S'
  | skip {S S' : Sto} {as : List CAct} {ls : List (Nat × Val)} : Acts S as ls S' → Acts S (.skip :: as) ls S'

/-- The labels and values that a list of side effects logs. -/
def logged (evs : List Ev) : List (Nat × Val) := evs.filterMap fun e => match e with
  | .log _ l v => some (l, v)
  | _ => none

/-- A write gives the variable the value, and no other one. -/
theorem set_val (S : Sto) (x : Src) (v : V) : ((S.set (.get x) v).1.val (.get x)).v = v.v ∧
    (v.v.isArr = true → v.id = none ∨ ((S.set (.get x) v).1.val (.get x)).id = v.id) ∧
    ∀ y, y ≠ x → (S.set (.get x) v).1.val (.get y) = S.val (.get y) := by
  unfold Sto.set
  split
  · rename_i h; exact ⟨(same_eq h).1, fun ha => .inr ((same_eq h).2 ha), fun _ _ => rfl⟩
  · exact ⟨by simp [Sto.put, named_v], fun ha => by simpa [Sto.put] using named_id (S.now + 1) v ha, fun y hy => by simp [Sto.put, hy]⟩

theorem fn_acts (t : Option Tag) : ∀ (as : List CAct) (S : Sto), Wf S → Acts S as (logged (runFn t true as S).evs) (runFn t true as S).S
  | [], _, _ => .nil
  | .log l e :: as, S, hw => by
    have h := run_ok (e := e) hw
    have := fn_acts t as _ (h.step.wf hw)
    simp only [runFn, logged, List.filterMap_cons, ← h.val] at this ⊢
    exact .log (fun y => (h.step.same (.src rfl)).2.1) (fun c hc => by obtain ⟨n, hn⟩ := h.sigs c hc; exact (h.held _ hn).2) this
  | .set s e :: as, S, hw => by
    have h := run_ok (e := e) hw
    have hw1 := h.step.wf hw
    have hk : ∀ y : Src, (run e S).1.val (.get y) = S.val (.get y) := fun y => (h.step.same (.src rfl)).2.1
    obtain ⟨a, b, c⟩ := set_val (run e S).1 s (run e S).2.1
    have := fn_acts t as _ ((set_step (c := .get s) rfl (run e S).2.1 hw1).wf hw1)
    simp only [runFn, ite_true]
    exact .set hk (fun c hc => by obtain ⟨n, hn⟩ := h.sigs c hc; exact (h.held _ hn).2) (by rw [h.val]; exact a) (by rw [h.val]; exact b)
      (fun y hy => (c y hy).trans (hk y)) this
  | .skip :: as, S, hw => .skip (fn_acts t as S hw)

mutual
/-- A mark changes no handler. -/
theorem hands_map {m : Mk} (h : Same m) : ∀ (n : Nd) (up : Row (List CAct)), (n.map m).handlers up = n.handlers up
  | .text r, _ => by simp only [Nd.map, Nd.handlers, (h r).1, (h r).2.2]
  | .el _ _ _ kids, up => by simp only [Nd.map, Nd.handlers, hands_mapL h kids]
  | .blk _ _ _ _ _ _ items, up => hands_mapL h items up
  | .item _ _ _ _ kids, up => hands_mapL h kids up
  | .inst _ _ _ tpl _, up => hands_mapL h tpl up

theorem hands_mapL {m : Mk} (h : Same m) : ∀ (ns : List Nd) (up : Row (List CAct)), handlersL up (mapL m ns) = handlersL up ns
  | [], _ => rfl
  | n :: ns, up => by simp only [mapL, handlersL, hands_map h n, hands_mapL h ns]
end

/-- **An event on any component** (conformance.runtime.client, sec-event-attributes-client): after a flush that has ended, an event of
    any type on an element, the body, the document or the window runs the statements of the handlers that the source has for
    it, in the order of `dispatch` (`dispatch_el`, `dispatch_still`, `dispatch_outer` and `dispatch_window` of package 00-front-23
    say which these are): the values that they log and the values of the `$state` variables afterwards are those that `Acts`
    gives. -/
theorem client_event {p : AppX} {s : St} {n : Nd} (hw : Wf s.S) (hn : s.tree = some n) (h : Settled p.lower.tm s.S n) {o : Op}
    {e : Event} (ho : o.fires = some e) :
    Acts s.S (dispatch e ((p.sem (seeA s.S)).hands [])).flatten (logged (opRun o s).1.2) (opRun o s).1.1.S := by
  have h1 : n.handlers [] = (p.sem (seeA s.S)).hands [] := by rw [← app_ok]; exact h.hands []
  have := fn_acts none (dispatch e (n.handlers [])).flatten s.S hw
  cases o <;> cases ho <;> (simp only [opRun, hn, ← h1]; exact this)

/-- **A click on any component** (conformance.runtime.client, sec-event-attributes-client): `client_event` for a click on the element `i`
    of the document. -/
theorem client_click {p : AppX} {s : St} {n : Nd} (hw : Wf s.S) (hn : s.tree = some n) (h : Settled p.lower.tm s.S n) (i : Nat) :
    Acts s.S (dispatch ⟨.el i, "click", true⟩ ((p.sem (seeA s.S)).hands [])).flatten (logged (opRun (.click i) s).1.2)
      (opRun (.click i) s).1.1.S := client_event hw hn h rfl

/-- **A write from outside** (reactivity.set.value): the variable has the value, and the others have theirs. -/
theorem client_write (s : St) (x : Src) (v : Val) : ((opRun (.write x v) s).1.1.S.val (.get x)).v = v ∧
    ∀ y, y ≠ x → (opRun (.write x v) s).1.1.S.val (.get y) = s.S.val (.get y) := by
  obtain ⟨a, _, c⟩ := set_val s.S x ⟨v, none⟩
  unfold opRun
  cases s.tree <;> exact ⟨a, c⟩

/-- Until the next flush the handlers stay those of the document (sec-event-attributes-client). -/
theorem client_hands {s : St} {n : Nd} (hn : s.tree = some n) {o : Op} (h : ∀ k, o ≠ .flush k) (h' : o ≠ .unmount) :
    ∃ n', (opRun o s).1.1.tree = some n' ∧ ∀ up, n'.handlers up = n.handlers up := by
  unfold opRun
  simp only [hn]
  cases o with
  | click i => exact ⟨_, rfl, fun up => hands_map (same_mark _ _ _) n up⟩
  | event e => exact ⟨_, rfl, fun up => hands_map (same_mark _ _ _) n up⟩
  | write x v => exact ⟨_, rfl, fun up => hands_map (same_mark _ _ _) n up⟩
  | flush k => exact absurd rfl (h k)
  | unmount => exact absurd rfl h'

end SvelteSSR.Pkg00Front22
