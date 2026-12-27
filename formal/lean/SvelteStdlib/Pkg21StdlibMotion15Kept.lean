/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-15: the `MediaQuery` objects and the media query lists that exist stay the same ones
  whatever code runs (`Kept`), so `prefersReducedMotion` is one object with one list in every state of a program (`reduced_object`).
-/
import SvelteStdlib.Pkg21StdlibMotion15Rel

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion15

open Pkg20StdlibReactivity06 hiding run step
open Pkg20StdlibReactivity07

variable {E : Env} {P : Prog}

/-- The objects of `h` are still there in `h'`, each with its [[List]], and so are the lists, each with its media. Only `matches` can differ. -/
def Kept (h h' : Host Val) : Prop := h.objs <+: h'.objs ∧ h.lists.map MediaList.media <+: h'.lists.map MediaList.media

theorem Kept.refl (h : Host Val) : Kept h h := ⟨List.prefix_refl _, List.prefix_refl _⟩
theorem Kept.trans {a b d : Host Val} (h1 : Kept a b) (h2 : Kept b d) : Kept a d := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
theorem Kept.of_eq {h h' : Host Val} (e : h' = h) : Kept h h' := e ▸ .refl _

theorem op_kept (op : HostOp Val) (h : Host Val) : Kept h (op.apply h) := by
  cases op
  case matchMedia m => exact ⟨List.prefix_refl _, by simp [HostOp.apply]⟩
  case object o => exact ⟨List.prefix_append _ _, List.prefix_refl _⟩
  case setMatches l b =>
    refine ⟨List.prefix_refl _, ?_⟩
    have : (h.lists.modify l ({ · with isMatch := b })).map MediaList.media = h.lists.map MediaList.media := by
      refine List.ext_getElem? fun i => ?_
      simp only [List.getElem?_map, List.getElem?_modify]
      cases h.lists[i]? <;> simp <;> split <;> rfl
    show _ <+: (h.lists.modify l ({ · with isMatch := b })).map MediaList.media
    rw [this]; exact List.prefix_refl _
  all_goals exact .refl _

/-- The same between two states of an execution. -/
abbrev K (a b : St) : Prop := Kept a.c.host b.c.host

theorem write_k (x : Nat) (v : Val) (w : St) : K w (write x v w).2 := by
  unfold write; split
  · exact .refl _
  · split <;> exact .refl _

theorem callVal_k (f : Val) (w : St) : K w (callVal f w).2 := by
  unfold callVal
  split
  · unfold update; split <;> exact .refl _
  · exact .refl _
  · exact op_kept _ _
  · exact .refl _

theorem record_k (w : St) (x : Sig) : K w (w.on (·.record x)) := .of_eq (record_eqs w.c x).1

structure LvlK (L : Lvl) : Prop where
  call : ∀ b w, K w (L.call b w).2
  refresh : ∀ d w, K w (L.refresh d w)
  connect : ∀ d w, K w (L.connect d w).2

theorem effectFn_k {L : Lvl} (hL : LvlK L) (x : Rx) (s : Nat) (w : St) : K w (effectFn E L x s w).2 := by
  unfold effectFn
  split
  · have h := hL.call (E.start s [.update s]) (w.on ({ · with untracking := true }))
    dsimp only
    split <;> exact h
  · exact .refl _

theorem subscribe_k {L : Lvl} (hL : LvlK L) (s : Nat) (w : St) : K w (subscribe E L s w).2 := by
  unfold subscribe
  split
  · exact (record_k w _).trans (effectFn_k hL _ s _)
  · exact .refl _

theorem checkDeps_k {L : Lvl} (hL : LvlK L) : ∀ l w, K w (checkDeps L l w).2
  | [], w => .refl _
  | (x, v) :: l, w => by
    have h : K w (bring L x w) := by
      cases x with
      | der d => exact hL.refresh d w
      | _ => exact .refl _
    unfold checkDeps
    split
    · exact h.trans (checkDeps_k hL l _)
    · exact h

theorem commitDer_k (c : Core) (d : Nat) (r : Res) (u : Bool) : (c.commitDer d r u).host = c.host := by unfold Core.commitDer; split <;> rfl
theorem commitEff_k (c : Core) (e : Nat) (u : Bool) : (c.commitEff e u).host = c.host := by unfold Core.commitEff; split <;> rfl

theorem evaluate_k {L : Lvl} (hL : LvlK L) (d : Nat) (w : St) : K w (evaluate E L d w) := by
  have h := hL.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)
  exact Kept.trans (b := (L.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).2.c.host) h
    (.of_eq ((Calm.settle E _).host.trans (commitDer_k _ _ _ _)))

theorem refresh_k {L : Lvl} (hL : LvlK L) (d : Nat) (w : St) : K w (refresh E L d w) := by
  unfold refresh
  split
  · exact .refl _
  · split
    · exact evaluate_k hL d w
    · dsimp only
      split
      · exact (checkDeps_k hL _ w).trans (evaluate_k hL d _)
      · exact checkDeps_k hL _ w

theorem each_k {α : Type} (g : α → Act) (h : ∀ a w, K w (g a w).2) : ∀ l w, K w (each g l w).2
  | [], w => .refl _
  | a :: l, w => by
    have h1 := h a w
    unfold each
    split
    · next heq => rw [heq] at h1; exact h1.trans (each_k g h l _)
    · next heq => rw [heq] at h1; exact h1

theorem connect_k {L : Lvl} (hL : LvlK L) (d : Nat) (w : St) : K w (connect E L d w).2 := by
  unfold connect
  split
  · exact .refl _
  · dsimp only
    have h1 := each_k (effectFn E L (.der d)) (effectFn_k hL (.der d)) ((w.c.susp.filter (·.1 = d)).map (·.2))
      (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) })
    split
    · next heq => rw [heq] at h1; exact h1
    · next heq =>
      rw [heq] at h1
      refine Kept.trans h1 (each_k _ (fun a w => ?_) _ _)
      split
      · exact .refl _
      · exact hL.connect a w

theorem getDerived_k {L : Lvl} (hL : LvlK L) (d : Nat) (w : St) : K w (getDerived L d w).2 := by
  unfold getDerived
  split
  · exact record_k w _
  · dsimp only
    have h0 : K w (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) := by
      refine .of_eq ?_
      simp only [St.on]
      split
      · exact ((Calm.note w.c d).trans (Calm.setConn _ d true)).host
      · exact (Calm.note w.c d).host
    generalize (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = w1 at h0
    have h1 := Kept.trans h0 (hL.refresh d w1)
    generalize L.refresh d w1 = w2 at h1
    have h2 : ∀ b : Bool, K w (if b = true then L.connect d w2 else (.ok .undef, w2)).2 := by
      intro b; split
      · exact Kept.trans h1 (hL.connect d w2)
      · exact h1
    have h3 := Kept.trans (h2 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)) (record_k _ (.der d))
    split <;> exact h3

/-- Any code keeps them, in a reaction, in `untrack` or outside. -/
theorem exec_k {L : Lvl} (hL : LvlK L) : ∀ (b : Code) (w : St), K w (exec E L b w).2 := by
  intro b
  induction b with
  | ret v => exact fun w => .refl _
  | throw e => exact fun w => .refl _
  | state x k ih => exact fun w => (record_k w _).trans (ih _ _)
  | write x v k ih => exact fun w => (write_k x v w).trans (ih _ _)
  | derived d k ih => exact fun w => (getDerived_k hL d w).trans (ih _ _)
  | ext x k ih => exact fun w => ih _ w
  | assign x v k ih => exact fun w => ih (w.on fun c => { c with exts := put c.exts x v })
  | subscribe s k ih =>
    exact fun w => Kept.trans (subscribe_k (E := E) hL s w) (ih (subscribe E L s w).1 ((subscribe E L s w).2.emit
      (.subscribed w.c s ((subscribe E L s w).2.tr.drop w.tr.length) (subscribe E L s w).1 (subscribe E L s w).2.c)))
  | call f k ih => exact fun w => (callVal_k f w).trans (ih _ _)
  | untrack b k ihb ih =>
    exact fun w => Kept.trans (ihb (w.on ({ · with untracking := true }))) (ih (exec E L b (w.on ({ · with untracking := true }))).1
      ((exec E L b (w.on ({ · with untracking := true }))).2.on ({ · with untracking := w.c.untracking })))
  | host op k ih => exact fun w => Kept.trans (op_kept op w.c.host) (ih _ (w.browser op))

theorem lvl_k : ∀ n, LvlK (lvl E n)
  | 0 => ⟨fun _ _ => .refl _, fun _ _ => .refl _, fun _ _ => .refl _⟩
  | n + 1 => ⟨exec_k (lvl_k n), refresh_k (lvl_k n), connect_k (lvl_k n)⟩

/-! ### Effects and programs -/

abbrev KN (a b : NSt) : Prop := Kept a.st.c.host b.st.c.host

theorem runWith_k (e : Nat) (run : NSt → Res × NSt) (h : ∀ w, KN w (run w).2) (w : NSt) : KN w (runWith E e run w) :=
  Kept.trans (h { w with st := (w.st.on (·.dropOwned (.eff e))).push (.eff e) true }) (.of_eq ((Calm.settle E _).host.trans (commitEff_k _ _ _)))

/-- Any code of an effect keeps them, also while it creates effects that run. -/
theorem execN_k (n : Nat) : ∀ (b : NCode) (e : Nat) (w : NSt), KN w (execN E (lvl E n) b e w).2 := by
  intro b
  induction b with
  | ret r => exact fun _ _ => .refl _
  | seq c k ih =>
    intro e w
    exact Kept.trans (exec_k (lvl_k n) (c.code E.variant) w.st) (ih (exec E (lvl E n) (c.code E.variant) w.st).1 e
      { w with st := (exec E (lvl E n) (c.code E.variant) w.st).2 })
  | untrack b k ihb ih =>
    intro e w
    have h := ihb e { w with st := w.st.on ({ · with untracking := true }) }
    generalize hr : execN E (lvl E n) b e { w with st := w.st.on ({ · with untracking := true }) } = r at h
    have h2 := ih r.1 e { r.2 with st := r.2.st.on ({ · with untracking := w.st.c.untracking }) }
    unfold execN
    rw [hr]
    exact Kept.trans h h2
  | effect sync b k ihb ih =>
    intro e w
    refine Kept.trans ?_ (ih e _)
    split
    · exact runWith_k _ _ (ihb _) (w.create sync b (some e))
    · exact .refl _

theorem callN_k (b : NCode) (e : Nat) (w : NSt) : KN w (callN E b e w).2 := by
  unfold callN; split
  · exact .refl _
  · exact execN_k _ b e w

theorem foldl_k {α β : Type} (host : β → Host Val) (g : β → α → β) (h : ∀ w a, Kept (host w) (host (g w a))) : ∀ (l : List α) (w : β), Kept (host w) (host (l.foldl g w))
  | [], _ => .refl _
  | a :: l, w => (h w a).trans (foldl_k host g h l _)

theorem destroyAll_k (l : List Nat) (w : NSt) : KN w (w.destroyAll E l) :=
  foldl_k (fun s : St => s.c.host) _ (fun _ _ => .of_eq (Calm.settle E _).host) l w.st

theorem runEffN_k (e : Nat) (w : NSt) : KN w (runEffN E e w) := (destroyAll_k _ w).trans (runWith_k e _ (callN_k _ e) _)

theorem visitN_k (w : NSt) (e : Nat) : KN w (visitN E w e) := by
  unfold visitN
  split
  · exact .refl _
  · next x _ =>
    split
    · split
      · dsimp only
        split
        · exact Kept.trans (checkDeps_k (lvl_k E.depth) x.deps w.st) (runEffN_k e { w with st := (checkDeps (lvl E E.depth) x.deps w.st).2 })
        · exact checkDeps_k (lvl_k E.depth) x.deps w.st
      · exact runEffN_k e w
    · exact .refl _

theorem runTasks_k : ∀ n (w : St), K w (runTasks n w)
  | 0, _ => .refl _
  | n + 1, w => by
    refine Kept.trans ?_ (runTasks_k n (runTask w))
    unfold runTask
    split
    · exact .refl _
    · next s ts _ =>
      dsimp only
      split
      · split
        · next f _ =>
          exact callVal_k f (w.on fun c => { c with tasks := ts, count := put c.count s (c.count s - 1) })
        · exact .refl _
      · exact .refl _

theorem visitT_k : ∀ (n : Nat) (w : NSt) (e : Nat), KN w (visitT E n w e)
  | 0, w, e => visitN_k w e
  | n + 1, w, e => Kept.trans (visitN_k w e) (foldl_k (fun w : NSt => w.st.c.host) (visitT E n) (visitT_k n) _ _)

theorem passN_k (w : NSt) : KN w (passN E w) :=
  Kept.trans (foldl_k (fun w : NSt => w.st.c.host) (visitT E E.limit) (visitT_k _) _ w) (foldl_k (fun w : NSt => w.st.c.host) (visitN E) visitN_k _ _)

theorem flushN_k : ∀ n (w : NSt), KN w (flushN E n w).2
  | 0, _ => .refl _
  | n + 1, w => by
    unfold flushN
    dsimp only
    split
    · split
      · exact passN_k w
      · exact ((passN_k w).trans (runTasks_k _ (passN E w).st)).trans
          (flushN_k n { passN E w with st := runTasks (passN E w).st.c.tasks.length (passN E w).st })
    · exact (passN_k w).trans (flushN_k n _)

theorem flushSyncN_k (w : NSt) : KN w (flushSyncN E w).2 :=
  Kept.trans (runTasks_k _ w.st) (flushN_k _ { w with st := runTasks w.st.c.tasks.length w.st })

theorem stepN_k (w : NSt) (o : NStmt) : KN w (stepN P w o) := by
  cases o with
  | act b => exact (lvl_k P.env.depth).call (b.code P.variant) w.st
  | effect sync b =>
    unfold stepN; dsimp only
    split
    · split
      · exact runWith_k _ _ (callN_k b _) (w.create sync b none)
      · exact .refl _
    · exact .refl _
  | destroy e => exact destroyAll_k _ w
  | flush =>
    unfold stepN; dsimp only
    split
    · exact flushSyncN_k w
    · exact .refl _

theorem runN_k (P : Prog) (p : List NStmt) : KN (start P) (runN P p) := foldl_k (fun w : NSt => w.st.c.host) (stepN P) stepN_k p _

/-! ### The object -/

/-- The query of sec-prefers-reduced-motion. -/
def reduceQuery : List Nat := units "(prefers-reduced-motion: reduce)"

/-- The number of the media query list of `prefersReducedMotion`, in the order of the calls of `matchMedia`: the list 0 is that of
    `svelte/reactivity/window`. -/
def reducedList : Nat := 1

/-- `prefersReducedMotion` is the first object, in both variants: `svelte/motion` creates one, with the query, and exports it. -/
theorem reduced_first (v : Variant) : reducedMotion v = some 0 ∧ created v = [("prefersReducedMotion", reduceQuery)] := by
  cases v <;> decide

/-- What the evaluation of the two modules leaves in a browser. -/
theorem start_objs (P : Prog) (hv : P.variant = .client) (hd : P.depth ≠ 0) :
    (start P).st.c.host.objs = [.list reducedList] ∧ ∃ m, ((start P).st.c.host.lists.map MediaList.media) = [m, reduceQuery] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hq : normalize reduceQuery = reduceQuery := by decide
  have hc : created .client = [("prefersReducedMotion", reduceQuery)] := (reduced_first .client).2
  have he : P.env.depth = n + 1 := hn
  have hb : (write 0 (P.props 9) (init.browser (.begin P.props P.matching))).2.c.host = (HostOp.begin P.props P.matching).apply init.c.host := by
    unfold write; split
    · rfl
    · split <;> rfl
  have h1 : (Pkg20StdlibReactivity06.step P.env init (.act (bootCode P))).c.host.objs = [] ∧
      ∃ m, (Pkg20StdlibReactivity06.step P.env init (.act (bootCode P))).c.host.lists.map MediaList.media = [m] := by
    simp only [Pkg20StdlibReactivity06.step, he, lvl, bootCode, hv, watchCode, exec, St.browser, St.on, St.emit]
    simp only [St.browser, St.on, St.emit] at hb
    simp only [hb]
    exact ⟨rfl, _, rfl⟩
  have h2 : (start P).st = Pkg20StdlibReactivity06.step P.env (Pkg20StdlibReactivity06.step P.env init (.act (bootCode P)))
      (.act ((motionCode (created .client)).code .client)) := by simp only [start, runP, Prog.stmts, Pkg20StdlibReactivity06.run, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, UStmt.stmt, hv]
  rw [h2]
  generalize Pkg20StdlibReactivity06.step P.env init (.act (bootCode P)) = w at h1 ⊢
  obtain ⟨h3, m, h4⟩ := h1
  have h5 : w.c.host.lists.length = 1 := by simpa using congrArg List.length h4
  rw [hc]
  simp only [Pkg20StdlibReactivity06.step, he, lvl, motionCode, UCode.code, constructCode, exec, St.browser, St.on, St.emit, HostOp.apply, h3, h5, hq,
    List.map_append, h4]
  exact ⟨rfl, m, rfl⟩

/-- In every state that a program of the client variant has after the evaluation of `svelte/motion` (`KN (start P) w`: `runN_k` for its statements, `exec_k` and
    `execN_k` for the states while functions run), `prefersReducedMotion` is the same object, and its [[List]] is the list that `matchMedia` returned for the query. -/
theorem reduced_object (P : Prog) (hv : P.variant = .client) (hd : P.depth ≠ 0) {h : Host Val} (hk : Kept (start P).st.c.host h) :
    h.objs[0]? = some (.list reducedList) ∧ ∃ m, h.lists[reducedList]? = some m ∧ m.media = reduceQuery := by
  obtain ⟨h1, m, h2⟩ := start_objs P hv hd
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hk
  rw [h1] at ha
  rw [h2] at hb
  refine ⟨by rw [← ha]; rfl, ?_⟩
  have h3 := congrArg (·[reducedList]?) hb
  simp only [List.getElem?_map] at h3
  exact Option.map_eq_some_iff.mp h3.symm

end Pkg21StdlibMotion15
end SvelteStdlib
