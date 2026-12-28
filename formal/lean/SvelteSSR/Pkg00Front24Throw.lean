/-
  Annex D.7 (SvelteSSR), work package 00-front-24: `effect_update_depth_exceeded` as an outcome of a flush, and the component after it
  (conformance.runtime.client).

  The machine of package 00-front-22 stops at a flush that does not end within its limit. `opRunT` goes on: the flush throws, the
  batches are dropped, the effects that were scheduled stay `maybe-dirty` (step 3.b of sec-flushbatch), and nothing is scheduled until
  a write reaches an effect that is not dirty (`StT.idle`).

  * `flush_throws_iff`: a flush throws exactly when its batches use up the rounds of the limit and effects are still scheduled after each
    round of the last one; `flush_mono`: a flush that ends does the same with every larger limit;
  * `client_same`: without a throw the machine is that of package 00-front-22;
  * `throw_rest`: after a throw, a flush without a write before it does nothing; `throw_settled`: after any number of throws, a flush that
    ends, and that had something scheduled, leaves the component settled, so no update is lost for good. That such a flush also runs the
    effects in branches that no later write reached is a choice that Annex E leaves open; `round_enters` and `openOps` say where it shows.
-/
import SvelteSSR.Pkg00Front22Mount

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## When a flush throws -/

/-- The machine after `i` rounds. -/
def after : Nat → M → M
  | 0, m => m
  | i + 1, m => after i (round m).m

/-- After the round that starts in `m` effects are scheduled again. -/
def goesOn (m : M) : Bool := (round m).again || (round m).m.t.waitT

/-- The rounds of a batch do not end within `n` if and only if after each of these rounds effects are scheduled again. -/
theorem rounds_throws : ∀ {n : Nat} {m : M}, (rounds n m).2 = false ↔ ∀ i, i < n → goesOn (after i m) = true
  | 0, m => by simp [rounds]
  | n + 1, m => by
    simp only [rounds]
    split
    · rename_i hc
      rw [rounds_throws]
      constructor
      · intro h i hi
        cases i with
        | zero => exact hc
        | succ i => exact h i (by omega)
      · intro h i hi; exact h (i + 1) (by omega)
    · rename_i hc
      simp only [Bool.true_eq_false, false_iff]
      intro h; exact hc (h 0 (by omega))

theorem used_mono : ∀ {n k : Nat} {m : M}, n ≤ k → (rounds n m).2 = true → used k m = used n m ∧ 1 ≤ used n m ∧ used n m ≤ n
  | 0, _, _, _, h => by cases h
  | n + 1, 0, _, h, _ => by omega
  | n + 1, k + 1, m, hk, h => by
    simp only [rounds] at h; simp only [used]
    split at h
    · rename_i hc; simp only [hc, ite_true]
      obtain ⟨a, b, c⟩ := used_mono (k := k) (by omega) h
      exact ⟨by rw [a], by omega, by omega⟩
    · rename_i hc; simp only [hc, Bool.false_eq_true, ite_false]; exact ⟨trivial, Nat.le_refl _, by omega⟩

theorem batch_rounds {r : Nat} {m : M} : (batch r m).2 = (rounds r ⟨m.S, m.t.map openM⟩).2 := by
  simp only [batch]; split <;> simp_all

/-- **The limit does not change a flush that ends** (batch.depth-limit): with a larger one it does the same. -/
theorem flush_mono : ∀ {r k r' k' : Nat} {m : M}, r ≤ r' → k ≤ k' → (flush r k m).2 = true → flush r' k' m = flush r k m
  | r, 0, r', k', m, _, _, h => by
    have hw : m.t.waits = false := by simpa [flush] using h
    cases k' <;> simp [flush, hw]
  | r, k + 1, r', 0, m, _, hk, _ => by omega
  | r, k + 1, r', k' + 1, m, hr, hk, h => by
    simp only [flush] at h ⊢
    split at h
    · rename_i hw
      simp only [hw, ite_true]
      split at h
      · rename_i hb
        have e := batch_mono hr hb
        have hr2 := batch_rounds ▸ hb
        have hu := (used_mono hr hr2).1
        simp only [e, hb, ite_true, hu]
        rw [flush_mono (Nat.sub_le_sub_right hr _) (by omega) h]
      · rename_i hb; exact absurd h hb
    · rename_i hw; simp only [hw]; rfl

/-- The rounds that the batches of a flush use. -/
def spent (r : Nat) : List (M × List Ev) → Nat
  | [] => 0
  | b :: bs => used r ⟨b.1.S, b.1.t.map openM⟩ + spent r bs

/-- **When a flush throws `effect_update_depth_exceeded`** (batch.depth-exceeded, reactivity.inv.termination): some batches end, and the
    next one uses all rounds that are left of the limit `r`, and effects are scheduled again after each of them. -/
theorem flush_throws {q : Nat} : ∀ {r k : Nat} {m : M}, r ≤ k → r ≤ q → (flush r k m).2 = false →
    ∃ bs m' l, Batches q m bs m' ∧ m'.t.waits = true ∧ spent q bs + l = r ∧ ∀ i, i < l → goesOn (after i ⟨m'.S, m'.t.map openM⟩) = true
  | r, 0, m, hr, _, h => by
    have hw : m.t.waits = true := by simpa [flush] using h
    exact ⟨[], m, 0, .nil, hw, by simp [spent]; omega, fun i hi => by omega⟩
  | r, k + 1, m, hr, hq, h => by
    simp only [flush] at h
    split at h
    · rename_i hw
      split at h
      · rename_i hb
        have e := batch_mono hq hb
        obtain ⟨u1, u2, u3⟩ := used_mono hq (batch_rounds ▸ hb)
        obtain ⟨bs, m', l, g1, g2, g3, g4⟩ := flush_throws (q := q) (by omega) (by omega) h
        exact ⟨_ :: bs, m', l, .cons hw (by rw [e]; exact hb) (by rw [e]; exact g1), g2, by simp only [spent, u1]; omega, g4⟩
      · rename_i hb
        have hb : (batch r m).2 = false := by simpa using hb
        rw [batch_rounds] at hb
        exact ⟨[], m, r, .nil, hw, by simp [spent], rounds_throws.mp hb⟩
    · cases h

/-- Rounds that end do so within the number of rounds that they use. -/
theorem used_ends : ∀ {q r : Nat} {m : M}, (rounds q m).2 = true → used q m ≤ r → (rounds r m).2 = true
  | 0, _, _, h, _ => by cases h
  | q + 1, r, m, h, hu => by
    simp only [rounds] at h; simp only [used] at hu
    cases r with
    | zero => split at hu <;> omega
    | succ r =>
      simp only [rounds]
      split at h
      · rename_i hc; simp only [hc, ite_true] at hu ⊢; exact used_ends h (by omega)
      · rename_i hc; simp [hc]

/-- The other direction of `flush_throws`: a flush whose batches use up the limit like that throws. -/
theorem throws_of {q : Nat} {m m' : M} {bs : List (M × List Ev)} (hB : Batches q m bs m') {l : Nat} (hw : m'.t.waits = true)
    (hl : ∀ i, i < l → goesOn (after i ⟨m'.S, m'.t.map openM⟩) = true) : ∀ k : Nat, (flush (spent q bs + l) k m).2 = false := by
  induction hB with
  | nil =>
    intro k
    cases k with
    | zero => simp [flush, hw]
    | succ k =>
      have hb := batch_rounds.trans (rounds_throws.mpr hl)
      simp only [flush, hw, ite_true, spent, Nat.zero_add, hb, Bool.false_eq_true, ite_false]
  | @cons m m' bs hm hb hB ih =>
    intro k
    cases k with
    | zero => simp [flush, hm]
    | succ k =>
      have hq := batch_rounds ▸ hb
      have hr := used_ends (r := used q ⟨m.S, m.t.map openM⟩ + spent q bs + l) hq (by omega)
      have hr' : (batch (used q ⟨m.S, m.t.map openM⟩ + spent q bs + l) m).2 = true := batch_rounds.trans hr
      have he : batch (used q ⟨m.S, m.t.map openM⟩ + spent q bs + l) m = batch q m ∧
          used (used q ⟨m.S, m.t.map openM⟩ + spent q bs + l) ⟨m.S, m.t.map openM⟩ = used q ⟨m.S, m.t.map openM⟩ := by
        rcases Nat.le_total (used q ⟨m.S, m.t.map openM⟩ + spent q bs + l) q with h | h
        · exact ⟨(batch_mono h hr').symm, (used_mono h hr).1.symm⟩
        · exact ⟨batch_mono h hb, (used_mono h hq).1⟩
      simp only [flush, hm, ite_true, spent, he.1, he.2, hb]
      rw [show used q ⟨m.S, m.t.map openM⟩ + spent q bs + l - used q ⟨m.S, m.t.map openM⟩ = spent q bs + l by omega]
      exact ih hw hl k

/-- **A flush throws exactly then** (batch.depth-exceeded, batch.depth-limit): if and only if batches that end use a part of the limit, and
    effects are scheduled again after each of the rounds that are left. So it neither throws earlier nor goes on for longer. -/
theorem flush_throws_iff {q r k : Nat} {m : M} (hk : r ≤ k) (hq : r ≤ q) : (flush r k m).2 = false ↔
    ∃ bs m' l, Batches q m bs m' ∧ m'.t.waits = true ∧ spent q bs + l = r ∧ ∀ i, i < l → goesOn (after i ⟨m'.S, m'.t.map openM⟩) = true :=
  ⟨flush_throws hk hq, fun ⟨_, _, _, h1, h2, h3, h4⟩ => h3 ▸ throws_of h1 h2 h4 k⟩

/-! ## The machine that goes on -/

/-- The status after a throw (step 3.b of sec-flushbatch): an effect that is dirty and has run becomes `maybe-dirty`. -/
def Stat.quit : Stat → Stat
  | .dirty => .maybe
  | s => s

/-- Step 3.b of sec-flushbatch for each effect. The effects of the signals keep their dependencies. -/
def quitM : Mk :=
  ⟨fun r => { r with x := { r.x with st := Stat.quit r.x.st } }, fun r => { r with x := { r.x with st := Stat.quit r.x.st } },
    fun x => if x.ran then { x with x := { x.x with st := Stat.quit x.x.st } } else x⟩

/-- The tree after a throw. The status that an effect has for the next batch, which is dropped, is its status in the document. -/
def Nd.quit (n : Nd) : Nd := (n.map openM).map quitM

/-- The state of a component whose flushes can throw. `idle`: a flush has thrown and no write has scheduled an effect since. -/
structure StT where
  s : Pkg00Front22.St
  idle : Bool := false

/-- The sources that an operation writes. -/
def wrote (o : Op) (s : Pkg00Front22.St) : List CE := match s.tree with
  | none => []
  | some n => match o.fires with
    | some e => (n.fire e s.S).ws
    | none => match o with
      | .write x v => (s.S.set (.get x) ⟨v, none⟩).2
      | _ => []

/-- A write reaches an effect that is not dirty, which schedules it (steps 1.d and 1.e of sec-markreactions). -/
def wakes (o : Op) (s : Pkg00Front22.St) : Bool := match s.tree with
  | none => false
  | some n => n.any fun e x => hits s.S (wrote o s) e x.deps && x.st != .dirty

/-- The operation is a flush. -/
def isFlush : Op → Bool
  | .flush _ => true
  | _ => false

/-- What an operation does: the state, the side effects, the children of the target, and whether it threw `effect_update_depth_exceeded`. -/
structure Did where
  x : StT
  evs : List Ev
  threw : Bool

/-- An operation. A flush after a throw does nothing until something is scheduled (step 3.b.ii of sec-flushbatch). A write that reaches
    only an effect that waited when the flush threw schedules it here; svelte 5.59.2 does not (sec-annex-f-update-depth-waiting). -/
def opRunT (o : Op) (x : StT) : Did :=
  if x.idle && isFlush o then ⟨x, [], false⟩
  else
    let r := opRun o x.s
    if r.2 then ⟨⟨r.1.1, x.idle && !wakes o x.s⟩, r.1.2, false⟩
    else ⟨⟨{ r.1.1 with tree := r.1.1.tree.map Nd.quit }, true⟩, r.1.2, true⟩

/-- A step of a trace. -/
structure Seen where
  evs : List Ev
  dom : List (DNode Unit)
  threw : Bool

/-- The operations one after the other. -/
def runOpsT : List Op → StT → StT × List Seen
  | [], x => (x, [])
  | o :: os, x =>
    let r := opRunT o x
    let y := runOpsT os r.x
    (y.1, ⟨r.evs, r.x.s.dom, r.threw⟩ :: y.2)

/-- A component on the client: `mount`, then the operations. -/
def runClientT (p : App) (ops : List Op) : StT × List Seen :=
  let m := mountApp p
  let r := runOpsT ops ⟨m.1, false⟩
  (r.1, ⟨m.2, m.1.dom, false⟩ :: r.2)

/-- A component that is hydrated: `hydrate`, then the operations. -/
def runHydrateT (M : Markers) (p : App) (ns : List (DNode Unit)) (ops : List Op) (hs : List (List (DNode Unit)) := []) :
    Option (StT × List Seen) :=
  (hydrateApp M p ns hs).map fun h =>
    let r := runOpsT ops ⟨h.1, false⟩
    (r.1, ⟨h.2, h.1.dom, false⟩ :: r.2)

/-! ## The state after a throw -/

theorem quiet_quit {u : Bool} {x : Eff} (h : Quiet u { x with st := Stat.quit x.st }) : Quiet u x := by
  refine ⟨?_, h.2⟩
  have := h.1
  cases hs : x.st <;> simp [hs, Stat.quit] at this ⊢

theorem quit_ok (u : Bool) (S : Sto) : MkOk u u S S quitM :=
  ⟨fun _ _ h => ⟨⟨h.same, h.hist, fun q => h.held (quiet_quit q)⟩, rfl, rfl⟩, fun _ _ h => ⟨⟨h.same, h.hist, fun q => h.held (quiet_quit q)⟩, rfl⟩,
    fun _ x h => by
      simp only [quitM]
      split
      · rename_i hr; exact ⟨⟨h.kind, h.known, fun _ => hr, fun q => h.held (quiet_quit q), h.last⟩, rfl⟩
      · exact ⟨h, rfl⟩⟩

theorem quit_dom (n : Nd) : (Nd.quit n).dom = n.dom :=
  (dom_map (fun _ => ⟨rfl, rfl, rfl⟩) _).trans (dom_map (fun _ => ⟨rfl, rfl, rfl⟩) n)

/-- After a throw no effect has a status for a batch that was dropped, and none that has run is dirty (step 3.b.ii of sec-flushbatch):
    so the next write to one of its dependencies schedules it. -/
theorem quit_eff (x : ENd) (hr : x.ran = true) : (quitM.e (openM.e x)).x.st ≠ .dirty ∧ (quitM.e (openM.e x)).x.nx = none := by
  have h : ∀ s, Stat.quit s ≠ .dirty := by intro s; cases s <;> simp [Stat.quit]
  simp only [quitM, openM, hr, ite_true]
  refine ⟨h _, ?_⟩
  unfold Eff.next; split <;> simp_all

/-- A state that the operations reach is good, also after throws. -/
theorem opT_ok {t : Tm} {x : StT} (h : StOk t x.s) (o : Op) : StOk t (opRunT o x).x.s := by
  unfold opRunT
  split
  · exact h
  · have g := (op_ok h o).1
    dsimp only
    split
    · exact g
    · refine ⟨g.1, fun n hn => ?_⟩
      obtain ⟨n0, h0, rfl⟩ := Option.map_eq_some_iff.mp hn
      exact inv_true (inv_map (inv_map (g.2 n0 h0) g.1 (open_ok _) fun _ _ _ => rfl) g.1 (quit_ok false _) fun _ _ _ => rfl)

theorem opsT_ok {t : Tm} : ∀ (os : List Op) {x : StT}, StOk t x.s → StOk t (runOpsT os x).1.s
  | [], _, h => h
  | o :: os, _, h => opsT_ok os (opT_ok h o)

/-- A state that the component reaches on the client, also after flushes that throw. -/
def ReachedT (p : App) (x : StT) : Prop := ∃ os, x = (runClientT p os).1

theorem reachT_ok {p : App} {x : StT} (h : ReachedT p x) : StOk p.tm x.s := by obtain ⟨os, rfl⟩ := h; exact opsT_ok os (mount_ok p)

/-- **Without a throw** the machine is that of package 00-front-22, so what is proved for it holds: the state and each step are the same. -/
theorem ops_same : ∀ (os : List Op) (s : Pkg00Front22.St), (runOps os s).2 = true →
    runOpsT os ⟨s, false⟩ = (⟨(runOps os s).1.1, false⟩, (runOps os s).1.2.map fun x => ⟨x.1, x.2, false⟩)
  | [], _, _ => rfl
  | o :: os, s, h => by
    simp only [runOps] at h ⊢
    split at h
    · rename_i ho
      have he : opRunT o ⟨s, false⟩ = ⟨⟨(opRun o s).1.1, false⟩, (opRun o s).1.2, false⟩ := by simp [opRunT, ho]
      simp only [runOpsT, he, ho, ite_true, ops_same os _ h, List.map_cons]
    · cases h

theorem client_same (p : App) (ops : List Op) (h : (runClient p ops).2 = true) :
    runClientT p ops = (⟨(runClient p ops).1.1, false⟩, (runClient p ops).1.2.map fun x => ⟨x.1, x.2, false⟩) := by
  have := ops_same ops (mountApp p).1 h
  simp only [runClientT, this]; rfl

theorem hydrate_same (M : Markers) (p : App) (ns : List (DNode Unit)) (ops : List Op) (hs : List (List (DNode Unit)))
    {r : (Pkg00Front22.St × Trace) × Bool} (h : runHydrate M p ns ops hs = some r) (h' : r.2 = true) :
    runHydrateT M p ns ops hs = some (⟨r.1.1, false⟩, r.1.2.map fun x => ⟨x.1, x.2, false⟩) := by
  unfold runHydrate at h; unfold runHydrateT
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [ha, Option.map_some, ops_same ops a.1 h', List.map_cons]

/-- A step throws only if it is a flush whose limit is reached; `flush_throws` says when that is. -/
theorem throw_flush {o : Op} {x : StT} (h : (opRunT o x).threw = true) :
    ∃ k n, o = .flush k ∧ x.s.tree = some n ∧ x.idle = false ∧ (flush k k ⟨x.s.S, n⟩).2 = false ∧ (opRunT o x).x.idle = true := by
  unfold opRunT at h ⊢
  split at h
  · cases h
  · rename_i hi
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hr
      simp only [hi, hr, Bool.false_eq_true, ite_false]
      unfold opRun at hr
      cases ht : x.s.tree with
      | none => simp only [ht] at hr; split at hr <;> simp at hr
      | some n =>
        simp only [ht] at hr
        cases o with
        | flush k => exact ⟨k, n, rfl, rfl, by simpa [isFlush] using hi, by simpa using hr, trivial⟩
        | _ => simp at hr

/-- **After a throw nothing is scheduled** (step 3.b of sec-flushbatch): a flush runs nothing and does not throw again, until a write
    schedules an effect. -/
theorem throw_rest {x : StT} (h : x.idle = true) (k : Nat) : opRunT (.flush k) x = ⟨x, [], false⟩ := by simp [opRunT, h, isFlush]

/-- A write that reaches an effect which is not dirty ends that. -/
theorem throw_wake {x : StT} {o : Op} (ho : isFlush o = false) (h : wakes o x.s = true) : (opRunT o x).x.idle = false := by
  have hr : (opRun o x.s).2 = true := by
    unfold opRun; cases x.s.tree <;> cases o <;> simp_all [isFlush]
  simp [opRunT, ho, hr, h]

/-! ## What the document leaves open after a throw -/

mutual
/-- `resN` for a traversal that enters a branch if it has an effect with `p`. -/
def enterN (p : CE → Eff → Bool) (on : Bool) : Nd → Nd
  | .text r => .text ((todoM on).r r)
  | .el tag as click kids => .el tag (as.map (todoM on).r) click (enterL p on kids)
  | .blk b L env n q r items => .blk b L env n q ((todoM on).b r) (enterL p on items)
  | .item k n s h kids => .item k n s h (enterL p (anyL p kids) kids)
  | .inst L n pres tpl lates => .inst L n (pres.map (todoM on).e) (enterL p on tpl) (lates.map (todoM on).e)

/-- `enterN` of each node. -/
def enterL (p : CE → Eff → Bool) (on : Bool) : List Nd → List Nd
  | [] => []
  | n :: ns => enterN p on n :: enterL p on ns
end

mutual
/-- A branch has an effect that waits and none with `p`, or the other way round. -/
def leavesN (p : CE → Eff → Bool) : Nd → Bool
  | .text _ => false
  | .el _ _ _ kids => leavesL p kids
  | .blk _ _ _ _ _ _ items => leavesL p items
  | .item _ _ _ _ kids => anyL (fun _ x => x.busy) kids != anyL p kids || leavesL p kids
  | .inst _ _ _ tpl _ => leavesL p tpl

/-- `leavesN` of some node. -/
def leavesL (p : CE → Eff → Bool) : List Nd → Bool
  | [] => false
  | n :: ns => leavesN p n || leavesL p ns
end

mutual
theorem enter_same {p : CE → Eff → Bool} : ∀ (n : Nd) (on : Bool), leavesN p n = false → enterN p on n = resN on n
  | .text _, _, _ => rfl
  | .el _ _ _ kids, on, h => by simp only [enterN, resN, enter_sameL kids on h]
  | .blk _ _ _ _ _ _ items, on, h => by simp only [enterN, resN, enter_sameL items on h]
  | .item _ _ _ _ kids, on, h => by
    simp only [leavesN, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    simp only [enterN, resN, enter_sameL kids _ h.2, h.1]
  | .inst _ _ _ tpl _, on, h => by simp only [enterN, resN, enter_sameL tpl on h]

theorem enter_sameL {p : CE → Eff → Bool} : ∀ (ns : List Nd) (on : Bool), leavesL p ns = false → enterL p on ns = resL on ns
  | [], _, _ => rfl
  | n :: ns, on, h => by
    simp only [leavesL, Bool.or_eq_false_iff] at h
    simp only [enterL, resL, enter_same n on h.1, enter_sameL ns on h.2]
end

/-- **Where the traversal after a throw is that of the document** (reactivity.effect.traversal-skips-clean-branches): `round` enters every
    branch in which an effect waits. After a throw, ResolveRoots enters only the branches with an effect that was scheduled since (`p`),
    because step 3.b.i of sec-flushbatch removes the marks of the others; Annex E leaves open whether effects in the others run too
    (reactivity.error.effect-no-boundary-ends-flush). If each branch has effects of both kinds or none, the round is the same. -/
theorem round_enters {p : CE → Eff → Bool} {m : M} (h1 : leavesN p m.t = false) (h2 : m.t.any p = m.t.any fun _ x => x.busy) :
    round m = visits m.t.size ⟨⟨m.S, enterN p (m.t.any p) m.t⟩, [], [], false⟩ := by
  rw [enter_same _ _ h1, h2]; rfl

/-- After a flush that threw, a flush of the operations runs an effect that no write since the throw scheduled, in a branch without an effect
    that one did: whether it runs is implementation-defined, and 5.59.2 does not run it. `ws`: the sources written since the throw;
    `thrown`: a flush threw, and none has ended since. The command gives it, and no generated test has it. -/
def openOps : List Op → StT → List CE → Bool → Bool
  | [], _, _, _ => false
  | o :: os, x, ws, thrown =>
    let r := opRunT o x
    if isFlush o && !x.idle then
      (thrown && x.s.tree.any (leavesN fun e y => hits x.s.S ws e y.deps)) || openOps os r.x [] r.threw
    else openOps os r.x (if thrown then ws ++ wrote o x.s else []) thrown

/-- **After a throw no update is lost for good** (reactivity.inv.no-lost-updates): in every state that the component reaches, also after
    flushes that threw, a flush that has something scheduled and does not throw leaves the component settled. This includes the effects that
    the flush which threw left waiting: that they all run in the next flush is a choice of this machine that Annex E allows; where
    `round_enters` applies, the document has no other. -/
theorem throw_settled {p : AppX} {x : StT} (h : ReachedT p.lower x) {n : Nd} (hn : x.s.tree = some n) (hi : x.idle = false) (k : Nat)
    (ht : (opRunT (.flush k) x).threw = false) : ∃ n', (opRunT (.flush k) x).x.s.tree = some n' ∧
      Settled p.lower.tm (opRunT (.flush k) x).x.s.S n' := by
  have hb : (flush k k ⟨x.s.S, n⟩).2 = true := by
    cases hf : (flush k k ⟨x.s.S, n⟩).2 with
    | true => rfl
    | false => simp [opRunT, hi, opRun, hn, hf] at ht
  obtain ⟨g1, g2⟩ := flush_ok k k ((reachT_ok h).2 n hn)
  have he : opRunT (.flush k) x = ⟨⟨{ x.s with S := (flush k k ⟨x.s.S, n⟩).1.1.S, tree := some (flush k k ⟨x.s.S, n⟩).1.1.t }, false⟩,
      (flush k k ⟨x.s.S, n⟩).1.2, false⟩ := by simp [opRunT, hi, opRun, hn, hb]
  rw [he]
  exact ⟨_, rfl, settled_ok g1 (g2 hb)⟩

end SvelteSSR.Pkg00Front24
