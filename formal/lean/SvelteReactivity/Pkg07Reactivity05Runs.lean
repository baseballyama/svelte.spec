/-
  Annex D.1, package 07-reactivity-05: what the operations do to the runs in progress (sec-updatereaction). An operation
  restores them; only the code of the innermost run, reading and creating signals, changes its record; and code that
  is called while ActiveReaction is null (a teardown function, a listener of an abort signal, an event handler) changes no
  record, so its reads record no dependency (reactivity.get.teardown-untracked).

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Machine

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V}

/-! ### The runs after a primitive change -/

@[simp] theorem emit_runs (st : St V) (e : Ev V) : (st.emit e).runs = st.runs := rfl
@[simp] theorem setE_runs (st : St V) (e : Nat) (r : ER V) : (st.setE e r).runs = st.runs := rfl
@[simp] theorem setD_runs (st : St V) (d : Nat) (r : DR V) : (st.setD d r).runs = st.runs := rfl
@[simp] theorem top_runs (st : St V) (f : Run → Run) : (st.top f).runs = onTop f st.runs := rfl
@[simp] theorem setSrc_runs (td : Bool) (i : Nat) (v : V) (st : St V) : (setSrc td i v st).runs = st.runs := rfl
@[simp] theorem assignSrc_runs (td : Bool) (i : Nat) (v : V) (st : St V) : (assignSrc cf td i v st).runs = st.runs := by
  unfold assignSrc; split <;> rfl
@[simp] theorem addOwned_runs (ar : Option Rx) (k : EKind) (e : Nat) (st : St V) : (addOwned ar k e st).runs = st.runs := by
  unfold addOwned; repeat' split
  all_goals rfl
@[simp] theorem newEff_runs (k : EKind) (fn : Prog V) (h : Err V → Prog V) (ae : Option Nat) (st : St V) :
    (newEff k fn h ae st).runs = st.runs := rfl
@[simp] theorem attach_runs (p : Option Nat) (e : Nat) (st : St V) : (attach p e st).runs = st.runs := by
  unfold attach; split <;> rfl
@[simp] theorem pushD_runs (d : Nat) (st : St V) : (pushD d st).runs = { id := st.nr, rx := .der d } :: st.runs := rfl
@[simp] theorem pushE_runs (e : Nat) (w : Why) (st : St V) :
    (pushE e w st).runs = { id := st.nr, rx := .eff e, called := true } :: st.runs := rfl
@[simp] theorem abortCtl_runs (x : Rx) (s : Nat) (w : AWhy) (st : St V) : (abortCtl x s w st).runs = st.runs := by
  unfold abortCtl; cases x <;> rfl
@[simp] theorem abortIf_runs (x : Rx) (w : AWhy) (st : St V) : (abortIf x w st).runs = st.runs := by
  unfold abortIf; split
  · rfl
  · exact abortCtl_runs _ _ _ _
@[simp] theorem abortTop_runs (s : Nat) (w : AWhy) (st : St V) :
    (abortTop s w st).runs = onTop (fun F => { F with ctl := none }) st.runs := rfl
@[simp] theorem addListener_runs (s : Nat) (p : Prog V) (st : St V) : (addListener s p st).runs = st.runs := by
  unfold addListener; split <;> rfl
@[simp] theorem commitE_runs (e : Nat) (F : Run) (st : St V) : (commitE e F st).runs = st.runs := rfl
@[simp] theorem commitD_runs (d : Nat) (F : Run) (st : St V) : (commitD d F st).runs = st.runs := rfl
@[simp] theorem popRun_runs (st : St V) : (popRun st).runs = st.runs.tail := rfl
@[simp] theorem setVal_runs (d : Nat) (r : Except (Err V) V) (st : St V) : (setVal cf d r st).runs = st.runs := by
  unfold setVal; dsimp only; split <;> rfl
@[simp] theorem storeD_runs (d : Nat) (r : Except (Err V) V) (st : St V) : (storeD cf d r st).runs = st.runs := by
  unfold storeD; simp
@[simp] theorem inertD_runs (d : Nat) (st : St V) : (inertD d st).runs = st.runs := rfl
@[simp] theorem setClean_runs (d : Nat) (st : St V) : (setClean d st).runs = st.runs := rfl
@[simp] theorem addReact_runs (rx : Rx) (s : Sig) (st : St V) : (addReact rx s st).runs = st.runs := by
  unfold addReact; repeat' split
  all_goals rfl
@[simp] theorem addReacts_runs (rx : Rx) (ss : List Sig) : ∀ (st : St V), (addReacts rx ss st).runs = st.runs := by
  unfold addReacts
  induction ss with
  | nil => intro st; rfl
  | cons s ss ih => intro st; rw [List.foldl_cons, ih]; exact addReact_runs _ _ _
@[simp] theorem delReact_runs (rx : Rx) (k : Nat) (st : St V) : (delReact rx k st).runs = st.runs := rfl
@[simp] theorem staleIf_runs (k : Nat) (st : St V) : (staleIf k st).runs = st.runs := by unfold staleIf; split <;> rfl
@[simp] theorem staleLate_runs (k : Nat) (s : Option Nat) (st : St V) : (staleLate k s st).runs = st.runs := by
  unfold staleLate; split <;> rfl
@[simp] theorem cutRun_runs (k : Nat) (st : St V) : (cutRun k st).runs = st.runs := rfl
@[simp] theorem disconnect_runs (k : Nat) (st : St V) : (disconnect k st).runs = st.runs := rfl
@[simp] theorem connect_runs (k : Nat) (st : St V) : (connect k st).runs = st.runs := rfl
@[simp] theorem takeTd_runs (e : Nat) (st : St V) : (takeTd e st).runs = st.runs := rfl
@[simp] theorem suspE_runs (e : Nat) (st : St V) : (suspE e st).runs = st.runs := rfl
@[simp] theorem clearKids_runs (e : Nat) (st : St V) : (clearKids e st).runs = st.runs := rfl
@[simp] theorem beginDestroy_runs (e : Nat) (st : St V) : (beginDestroy e st).runs = st.runs := rfl
@[simp] theorem detach_runs (e : Nat) (st : St V) : (detach e st).runs = st.runs := rfl
@[simp] theorem clearDeps_runs (e : Nat) (st : St V) : (clearDeps e st).runs = st.runs := rfl
@[simp] theorem markDead_runs (e : Nat) (st : St V) : (markDead e st).runs = st.runs := rfl
@[simp] theorem popOwned_runs (d e : Nat) (st : St V) : (popOwned d e st).runs = st.runs := rfl
@[simp] theorem catchB_runs (b : Nat) (x : Err V) (st : St V) : (catchB b x st).runs = st.runs := rfl
@[simp] theorem beginRound_runs (st : St V) : (beginRound st).runs = st.runs := rfl
@[simp] theorem endTrav_runs (st : St V) : (endTrav st).runs = st.runs := rfl
@[simp] theorem endFlush_runs (st : St V) : (endFlush st).runs = st.runs := rfl
@[simp] theorem reach_runs (e : Nat) (st : St V) : (reach e st).runs = st.runs := rfl

theorem finish_runs {st : St V} {F : Run} {rest : List Run} (h : st.runs = F :: rest) :
    (finish st).runs = { F with done := true } :: rest := by unfold finish; rw [h]; rfl
theorem callD_runs {d : Nat} {st : St V} {F : Run} {rest : List Run} (h : st.runs = F :: rest) :
    (callD d st).runs = { F with called := true } :: rest := by unfold callD; rw [h]; rfl
theorem popD_runs {d : Nat} {st : St V} {F : Run} {rest : List Run} (h : st.runs = F :: rest) :
    (popD d st).runs = rest := by unfold popD; rw [h]; rfl
theorem popE_runs {e : Nat} {td : Option (Prog V)} {r : Bool} {st : St V} {F : Run} {rest : List Run} (h : st.runs = F :: rest) :
    (popE e td r st).runs = rest := by unfold popE; rw [h]; rfl
theorem abortLate_runs {s : Option Nat} {w : AWhy} {st : St V} {F : Run} {rest : List Run} (h : st.runs = F :: rest) :
    ∃ G, (abortLate s w st).runs = G :: rest := by
  unfold abortLate; split
  · exact ⟨F, h⟩
  · exact ⟨_, by simp [h, onTop]; rfl⟩

/-! ### The relation -/

/-- The same runs are in progress; only the record of the innermost one may differ, in its reads, its owned signals and
  its controller. A read that has a version stays recorded, with that version. -/
def Top : List Run → List Run → Prop
  | [], b => b = []
  | F :: r, b => ∃ G, b = G :: r ∧ G.id = F.id ∧ G.rx = F.rx ∧ G.called = F.called ∧ G.done = F.done ∧
    ∀ s v, (s, some v) ∈ F.acc → (s, some v) ∈ G.acc

theorem Top.refl : ∀ (a : List Run), Top a a
  | [] => rfl
  | F :: _ => ⟨F, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩

theorem Top.trans {a b c : List Run} (h1 : Top a b) (h2 : Top b c) : Top a c := by
  cases a with
  | nil => unfold Top at h1; subst h1; exact h2
  | cons F r =>
    obtain ⟨G, rfl, a1, a2, a3, a4, a5⟩ := h1
    obtain ⟨H, rfl, b1, b2, b3, b4, b5⟩ := h2
    exact ⟨H, rfl, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun s v h => b5 s v (a5 s v h)⟩

theorem Top.onTop {a : List Run} {f : Run → Run} (h : ∀ F, (f F).id = F.id ∧ (f F).rx = F.rx ∧ (f F).called = F.called ∧ (f F).done = F.done ∧
    ∀ s v, (s, some v) ∈ F.acc → (s, some v) ∈ (f F).acc) :
    Top a (onTop f a) := by
  cases a with
  | nil => rfl
  | cons F r => exact ⟨f F, rfl, h F⟩

/-- Whether an operation changes no run record: every operation but the call of a function and a read while there is an
  active reaction. -/
def silent : Task V → Bool
  | .exec c _ | .get c _ _ => c.ar.isNone
  | _ => true

/-- What an operation does to the runs in progress. -/
def Rel (t : Task V) (a b : St V) : Prop := if silent t then b.runs = a.runs else Top a.runs b.runs

theorem Rel.eq {t : Task V} {a b : St V} (h : Rel t a b) (hs : silent t = true) : b.runs = a.runs := by
  unfold Rel at h; rwa [ite_eq_left hs] at h

theorem Rel.top {t : Task V} {a b : St V} (h : Rel t a b) : Top a.runs b.runs := by
  unfold Rel at h; split at h
  · rw [h]; exact .refl _
  · exact h

/-- The relation for the operations that `body` calls. -/
def RunsOk (rec : Task V → St V → Res V) : Prop := ∀ t st, Rel t st (rec t st).1

theorem RunsOk.eq {rec : Task V → St V → Res V} (H : RunsOk rec) (t : Task V) (st : St V) (hs : silent t = true) :
    (rec t st).1.runs = st.runs := (H t st).eq hs

theorem andThen_runs {r : Res V} {f : Out V → St V → Res V} {l : List Run} (h : r.1.runs = l)
    (hf : ∀ o st, r = (st, .ok o) → st.runs = l → (f o st).1.runs = l) : (andThen r f).1.runs = l := by
  obtain ⟨st, x⟩ := r
  cases x with
  | ok o => exact hf o st rfl h
  | error x => exact h

theorem andThen_top {r : Res V} {f : Out V → St V → Res V} {l : List Run} (h : Top l r.1.runs)
    (hf : ∀ o st, r = (st, .ok o) → Top l st.runs → Top l (f o st).1.runs) : Top l (andThen r f).1.runs := by
  obtain ⟨st, x⟩ := r
  cases x with
  | ok o => exact hf o st rfl h
  | error x => exact h

theorem note_keeps (acc : Acc) (s x : Sig) (v : Nat) (h : (x, some v) ∈ acc) : (x, some v) ∈ note acc s := by
  unfold note; split
  · exact h
  · exact List.mem_append_left _ h

theorem stamp_keeps (acc : Acc) (s x : Sig) (w : Option Nat) (v : Nat) (h : (x, some v) ∈ acc) : (x, some v) ∈ stamp acc s w := by
  unfold stamp; refine List.mem_map.mpr ⟨(x, some v), h, ?_⟩; split <;> rfl

theorem track_top (s : Sig) (st : St V) : Top st.runs (track s st).runs := .onTop (fun _ => ⟨rfl, rfl, rfl, rfl, note_keeps _ _⟩)
theorem stampS_top (s : Sig) (st : St V) : Top st.runs (stampS s st).runs := .onTop (fun _ => ⟨rfl, rfl, rfl, rfl, fun x v => stamp_keeps _ _ x _ v⟩)
theorem ownS_top (tr : Bool) (s : Sig) (st : St V) : Top st.runs (ownS tr s st).runs := by
  unfold ownS; split
  · exact .onTop (fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩)
  · exact .refl _

theorem newSrc_top (tr : Bool) (v : V) (st : St V) : Top st.runs (newSrc tr v st).runs := by
  unfold newSrc; exact ownS_top tr _ { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }
theorem newDer_top (tr : Bool) (fn : Prog V) (ae : Option Nat) (st : St V) : Top st.runs (newDer tr fn ae st).runs := by
  unfold newDer; exact ownS_top tr _ { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 }

theorem getSig_top {F : Run} {rest : List Run} {st : St V} (h : st.runs = F :: rest) : Top st.runs (getSig F rest st).2.runs := by
  unfold getSig; rw [h]; split
  · exact ⟨F, h, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩

theorem execB_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (p : Prog V) (st : St V) :
    Rel (.exec c p) st (execB cf rec c p st).1 := by
  cases har : c.ar with
  | none =>
    have hE : ∀ q s, (rec (.exec c q) s).1.runs = s.runs := fun q s => H.eq _ _ (by simp [silent, har])
    have hG : ∀ u s t, (rec (.get c u s) t).1.runs = t.runs := fun u s t => H.eq _ _ (by simp [silent, har])
    unfold Rel; rw [ite_eq_left (by simp [silent, har])]
    unfold execB
    cases p with
    | ret v => rfl
    | retTd p => rfl
    | throw x => rfl
    | read u s k => dsimp only; rw [hE, hG]
    | write u i v k => dsimp only; split <;> rw [hE]; simp
    | mkSrc v k => dsimp only; rw [hE, har]; rfl
    | mkDer fn k => dsimp only; rw [hE, har]; rfl
    | mkEff kind fn h k => dsimp only; rw [hE]; exact H.eq _ _ rfl
    | stop e k =>
      dsimp only; split
      · rw [hE]; exact H.eq _ _ rfl
      · rw [hE]
    | signal k =>
      dsimp only; split
      · rename_i h1 _; rw [har] at h1; cases h1
      · rw [hE]
    | listen s p next => dsimp only; rw [hE]; simp
    | aborted s k => dsimp only; rw [hE]
    | say v next => dsimp only; rw [hE]; rfl
  | some x =>
    unfold Rel; rw [ite_eq_right (by simp [silent, har])]
    have hE : ∀ q s, Top s.runs (rec (.exec c q) s).1.runs := fun q s => (H _ _).top
    unfold execB
    cases p with
    | ret v => exact .refl _
    | retTd p => exact .refl _
    | throw x => exact .refl _
    | read u s k => exact (H (.get c u s) st).top.trans (hE _ _)
    | write u i v k =>
      dsimp only; split
      · exact hE _ _
      · exact (by simpa using Top.refl st.runs : Top st.runs (assignSrc cf c.td i v st).runs).trans (hE _ _)
    | mkSrc v k => exact (newSrc_top _ _ _).trans (hE _ _)
    | mkDer fn k => exact (newDer_top _ _ _ _).trans (hE _ _)
    | mkEff kind fn h k => exact (H _ st).top.trans (hE _ _)
    | stop e k =>
      dsimp only; split
      · exact (H _ st).top.trans (hE _ _)
      · exact hE _ _
    | signal k =>
      dsimp only; split
      · rename_i F rest _ h2; exact (getSig_top h2).trans (hE _ _)
      · exact hE _ _
    | listen s p next =>
      exact (by simpa using Top.refl st.runs : Top st.runs (addListener s p st).runs).trans (hE _ _)
    | aborted s k => exact hE _ _
    | say v next => exact hE next (st.emit (.say v))

theorem getB_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (u : Bool) (s : Sig) (st : St V) :
    Rel (.get c u s) st (getB cf rec c u s st).1 := by
  have hu : ∀ d t, (rec (.update c d) t).1.runs = t.runs := fun d t => H.eq _ _ rfl
  have hr : ∀ d t, (rec (.reconn c d) t).1.runs = t.runs := fun d t => H.eq _ _ rfl
  cases har : c.ar with
  | none =>
    have ht : tracks c u s st = false := by simp [tracks, har]
    unfold Rel; rw [ite_eq_left (by simp [silent, har])]
    unfold getB
    cases s with
    | src i => simp [ht]
    | der d =>
      dsimp only; split
      · simp only [ht, har, St.connected, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        refine andThen_runs (by rw [hu]; rfl) (fun o s1 _ h1 => andThen_runs h1 (fun o s2 _ h2 => h2))
      · rfl
  | some x =>
    unfold Rel; rw [ite_eq_right (by simp [silent, har])]
    unfold getB
    cases s with
    | src i =>
      dsimp only; split
      · exact (track_top _ _).trans (stampS_top _ _)
      · exact .refl _
    | der d =>
      dsimp only; split
      · have h0 : Top st.runs (if tracks c u (.der d) st then track (.der d) (st.emit (.get d)) else st.emit (.get d)).runs := by
          split
          · exact track_top _ _
          · exact .refl _
        refine andThen_top ?_ (fun o s1 _ h1 => andThen_top ?_ (fun o s2 _ h2 => ?_))
        · rw [hu]; split
          · exact h0
          · exact h0
        · split
          · rw [hr]; exact h1
          · exact h1
        · split
          · exact h2.trans (stampS_top _ _)
          · exact h2
      · exact .refl _

theorem top_cons {F : Run} {rest b : List Run} (h : Top (F :: rest) b) : ∃ G, b = G :: rest ∧ G.id = F.id ∧ G.rx = F.rx ∧
    G.called = F.called ∧ G.done = F.done := by
  obtain ⟨G, a, b, c, d, e, _⟩ := h; exact ⟨G, a, b, c, d, e⟩

theorem handled_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (o : Option Nat) (q : Res V) {G : Run}
    {rest : List Run} (h : q.1.runs = G :: rest) : (handled rec c o q).1.runs = { G with done := true } :: rest := by
  unfold handled; split
  · exact finish_runs h
  · exact (H.eq _ _ rfl).trans (finish_runs h)

theorem settleD_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (d : Nat) (F : Run) (st : St V) :
    (settleD rec c d F st).1.runs = st.runs := by
  unfold settleD; split
  · exact (H.eq _ _ rfl).trans (by simp)
  · rfl

theorem settleE_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (e : Nat) (F : Run) (st : St V) :
    (settleE rec c e F st).1.runs = st.runs := by
  unfold settleE; split
  · rfl
  · exact (H.eq _ _ rfl).trans (by simp)

theorem evalTail_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (d : Nat) (owner : Option Nat) (fn : Prog V)
    {st : St V} {F : Run} {rest : List Run} (h1 : st.runs = F :: rest) : (evalTail cf rec c d owner fn st).1.runs = rest := by
  unfold evalTail; dsimp only
  have h2 := (H (.exec (ctxD c owner d) fn) st).top
  rw [h1] at h2
  generalize rec (.exec (ctxD c owner d) fn) st = q at h2 ⊢
  obtain ⟨G, hG, _⟩ := top_cons h2
  rw [hG]; dsimp only
  have h3 := handled_runs H c owner q hG
  generalize handled rec c owner q = h at h3 ⊢
  have h4 := (settleD_runs H c d G h.1).trans h3
  generalize settleD rec c d G h.1 = r at h4 ⊢
  refine andThen_runs ?_ (fun o s1 _ h => by simpa using h)
  refine (H.eq _ _ rfl).trans ?_
  obtain ⟨K, hK⟩ := abortLate_runs (s := lateD G r.1) (w := .cut d) ((staleLate_runs d (lateD G r.1) r.1).trans h4)
  exact popD_runs hK

theorem evalB_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (d : Nat) (st : St V) :
    (evalB cf rec c d st).1.runs = st.runs := by
  unfold evalB; dsimp only
  split
  · rfl
  split
  · rfl
  have h0 := H.eq (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st) rfl
  generalize rec (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st) = q0 at h0 ⊢
  split
  · simp [h0]
  · refine evalTail_runs (F := { id := st.nr, rx := .der d, called := true }) H _ _ _ _ ((H.eq _ _ rfl).trans ?_)
    exact callD_runs (F := { id := st.nr, rx := .der d }) (by rw [abortIf_runs, h0]; rfl)

theorem runTail_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (e : Nat) (kind : EKind) (fn : Prog V)
    {st : St V} {F : Run} {rest : List Run} (h1 : st.runs = F :: rest) : (runTail rec c e kind fn st).1.runs = rest := by
  unfold runTail; dsimp only
  have h2 := (H (.exec (ctxE c e kind) fn) st).top
  rw [h1] at h2
  generalize rec (.exec (ctxE c e kind) fn) st = q at h2 ⊢
  obtain ⟨G, hG, _⟩ := top_cons h2
  rw [hG]; dsimp only
  have h3 := handled_runs H c (some e) q hG
  generalize handled rec c (some e) q = h at h3 ⊢
  have h4 := (settleE_runs H ⟨some e, none, c.td, c.vw⟩ e G h.1).trans h3
  generalize settleE rec ⟨some e, none, c.td, c.vw⟩ e G h.1 = r at h4 ⊢
  refine andThen_runs ?_ (fun o s3 _ h5 => andThen_runs h5 (fun o s4 _ h6 => ?_))
  · refine (H.eq _ _ rfl).trans ?_
    obtain ⟨K, hK⟩ := abortLate_runs (s := lateE e G r.1) (w := .late e) h4
    exact popE_runs hK
  · split
    · exact (H.eq _ _ rfl).trans h6
    · exact h6

theorem runGo_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (e : Nat) (w : Why) (st : St V) :
    (runGo rec c e w st).1.runs = st.runs := by
  unfold runGo; split
  · rfl
  · exact runTail_runs (F := { id := (abortIf (.eff e) .rerun st).nr, rx := .eff e, called := true }) H _ _ _ _
      ((H.eq _ _ rfl).trans (by rw [pushE_runs, abortIf_runs]))

theorem runB_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (e : Nat) (w : Why) (st : St V) :
    (runB rec c e w st).1.runs = st.runs := by
  unfold runB; dsimp only
  split
  · rfl
  refine andThen_runs ((H.eq _ _ rfl).trans rfl) (fun o s1 _ h1 => andThen_runs ?_ (fun o s2 _ h2 => (runGo_runs H c e w s2).trans h2))
  split
  · exact (H.eq _ _ rfl).trans h1
  · exact h1

theorem suspB_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (d e : Nat) (st : St V) :
    (suspB rec c d e st).1.runs = st.runs := by
  unfold suspB; dsimp only
  split
  · rfl
  refine andThen_runs ?_ (fun o s1 _ h1 => andThen_runs ?_ (fun o s2 _ h2 => (H.eq _ _ rfl).trans h2))
  · unfold suspTd; split
    · rfl
    · exact (H.eq _ _ (by simp [silent, ctxS])).trans rfl
  · refine (H.eq _ _ rfl).trans ((H.eq _ _ rfl).trans ?_)
    split
    · simpa using h1
    · exact h1

theorem dropB_runs {rec : Task V → St V → Res V} (H : RunsOk rec) (c : Ctx) (rx : Rx) (k : Nat) (st : St V) :
    (dropB rec c rx k st).1.runs = st.runs := by
  unfold dropB; dsimp only
  split
  · refine andThen_runs ?_ (fun o s1 _ h1 => (H.eq _ _ rfl).trans h1)
    exact (H.eq _ _ rfl).trans ((H.eq _ _ rfl).trans (by simp))
  · rfl

theorem body_runs {rec : Task V → St V → Res V} (H : RunsOk rec) : RunsOk (body cf rec) := by
  have E : ∀ {t : Task V} {a b : St V}, silent t = true → b.runs = a.runs → Rel t a b := by
    intro t a b hs h; unfold Rel; rw [ite_eq_left hs]; exact h
  have Q : ∀ (t : Task V) (st : St V), silent t = true → (rec t st).1.runs = st.runs := fun t st hs => H.eq t st hs
  intro t st
  unfold body
  split
  · exact execB_runs H _ _ _
  · exact E rfl rfl
  · refine E rfl ?_; rw [Q _ _ rfl, Q _ _ (by simp [silent, ctxA])]
  · exact getB_runs H _ _ _ _
  · -- update
    refine E rfl ?_
    unfold updateB; split
    · rfl
    split
    · rfl
    split
    · exact Q _ _ rfl
    · refine andThen_runs ((Q _ _ rfl).trans rfl) (fun o s1 _ h1 => ?_)
      split
      · exact (Q _ _ rfl).trans h1
      · simpa using h1
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · split
      · exact Q _ _ rfl
      · rfl
    · refine andThen_runs (Q _ _ rfl) (fun o s1 _ h1 => ?_)
      split
      · exact (Q _ _ rfl).trans h1
      · exact h1
  · exact E rfl (evalB_runs H _ _ _)
  · refine E rfl ?_
    split
    · rfl
    · exact andThen_runs (Q _ _ rfl) (fun o s1 _ h1 => (Q _ _ rfl).trans (by simpa using h1))
  · exact E rfl (runB_runs H _ _ _ _)
  · refine E rfl ?_
    split
    · rfl
    · dsimp only; split
      · simp
      · split
        · simp [Q _ _ (rfl : silent (.runE _ _ _ : Task V) = true)]
        · exact andThen_runs ((Q _ _ rfl).trans ((Q _ _ rfl).trans (by simp))) (fun o s1 _ h1 => h1)
  · refine E rfl ?_
    split
    · rfl
    · exact andThen_runs ((Q _ _ rfl).trans rfl) (fun o s1 _ h1 => andThen_runs ((Q _ _ rfl).trans (by simpa using h1))
        (fun o s2 _ h2 => andThen_runs ((Q _ _ rfl).trans h2) (fun o s3 _ h3 => by simpa using h3)))
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · exact Q _ _ rfl
    · dsimp only; split
      · refine (Q _ _ rfl).trans ?_; simp [Q _ _ (rfl : silent (.fire _ _ : Task V) = true)]
      · exact andThen_runs ((Q _ _ rfl).trans ((Q _ _ rfl).trans (by simp))) (fun o s1 _ h1 => (Q _ _ rfl).trans h1)
  · refine E rfl ?_
    split
    · rfl
    · dsimp only
      have h : ∀ (c : Ctx) (p : Prog V) (e : Nat), (rec (.exec (ctxT c) p) (takeTd e st)).1.runs = st.runs :=
        fun c p e => (Q _ _ (by simp [silent, ctxT])).trans rfl
      split
      · exact h _ _ _
      · exact (Q _ _ rfl).trans (h _ _ _)
  · exact E rfl rfl
  · exact E rfl (Q _ _ rfl)
  · exact E rfl (andThen_runs (dropB_runs H _ _ _ _) (fun o s1 _ h1 => (Q _ _ rfl).trans h1))
  · exact E rfl rfl
  · exact E rfl (andThen_runs (suspB_runs H _ _ _ _) (fun o s1 _ h1 => (Q _ _ rfl).trans h1))
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · exact andThen_runs (Q _ _ rfl) (fun o s1 _ h1 => (Q _ _ rfl).trans h1)
    · exact Q _ _ rfl
  · exact E rfl (andThen_runs ((Q _ _ rfl).trans rfl) (fun o s1 _ h1 => (Q _ _ rfl).trans (by simpa using h1)))
  · exact E rfl rfl
  · refine E rfl ?_
    dsimp only
    split
    · exact (Q _ _ rfl).trans (by simp)
    · split
      · exact (Q _ _ rfl).trans (by simp)
      · exact andThen_runs ((Q _ _ rfl).trans (by simp)) (fun o s1 _ h1 => (Q _ _ rfl).trans h1)
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · rfl
    · exact Q _ _ rfl
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact andThen_runs ((Q _ _ rfl).trans rfl) (fun o s1 _ h1 => h1)
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · exact Q _ _ rfl
    · dsimp only; split
      · refine andThen_runs ((Q _ _ rfl).trans (by simp)) (fun o s1 _ h1 => andThen_runs ?_ (fun o s2 _ h2 => (Q _ _ rfl).trans h2))
        unfold runDirty; split
        · exact (Q _ _ rfl).trans h1
        · exact h1
      · exact (Q _ _ rfl).trans (by simp)
  · exact E rfl rfl
  · refine E rfl ?_
    split
    · exact Q _ _ rfl
    split
    · exact andThen_runs (Q _ _ rfl) (fun o s1 _ h1 => (Q _ _ rfl).trans h1)
    · refine andThen_runs (Q _ _ rfl) (fun o s1 _ h1 => andThen_runs ?_ (fun o s2 _ h2 => (Q _ _ rfl).trans h2))
      unfold runDirty; split
      · exact (Q _ _ rfl).trans h1
      · exact h1
  · exact E rfl rfl
  · exact E rfl (andThen_runs (Q _ _ rfl) (fun o s1 _ h1 => (Q _ _ rfl).trans h1))
  · refine E rfl (andThen_runs ((Q _ _ rfl).trans (by simp)) (fun o s1 _ h1 => andThen_runs ((Q _ _ rfl).trans h1)
      (fun o s2 _ h2 => (Q _ _ rfl).trans (by simpa using h2))))
  · refine E rfl (andThen_runs ((Q _ _ rfl).trans rfl) (fun o s1 _ h1 => andThen_runs ((Q _ _ rfl).trans h1) (fun o s2 _ h2 => ?_)))
    split
    · exact h2
    · exact (Q _ _ rfl).trans h2

/-- Every operation restores the runs in progress, and those that are not `silent` change the record of the innermost
  one only. -/
theorem go_runs (cf : Cfg V) : ∀ (n : Nat), RunsOk (go cf n)
  | 0 => fun t st => by unfold Rel; split; exact rfl; exact .refl _
  | n + 1 => body_runs (go_runs cf n)

theorem go_silent {n : Nat} {t : Task V} (hs : silent t = true) (st : St V) : (go cf n t st).1.runs = st.runs :=
  (go_runs cf n).eq t st hs

theorem go_top (n : Nat) (t : Task V) (st : St V) : Top st.runs (go cf n t st).1.runs := (go_runs cf n t st).top

end SvelteReactivity.Pkg07Reactivity05
