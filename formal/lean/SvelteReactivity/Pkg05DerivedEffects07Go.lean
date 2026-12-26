/-
  Annex D.1, package 05-derived-effects-07: every operation keeps the agreement of the machine with the view of its log
  (`go_ok`), and so do the operations of the host (`reach_inv`): in every reachable state every event of the log is
  one that `Good` allows, and the dependencies of an effect are what its last run read synchronously.
-/
import SvelteReactivity.Pkg05DerivedEffects07Inv

namespace SvelteReactivity.Pkg05DerivedEffects07

/-! ### Executions: their start and their end -/

/-- Pushing a frame: the agreement of the state is kept. -/
theorem inv_enter {st st' : St} {f : Fr} {c : Call} (h : Inv st) (hl : st'.log = st.log ++ [.enter f c])
    (hg : Good st.view (.enter f c)) (h1 : ∀ e, (st'.effs e).dead = (st.effs e).dead ∧ (st'.effs e).deps = (st.effs e).deps ∧
      (st'.effs e).kind = (st.effs e).kind ∧ (st'.effs e).bnd = (st.effs e).bnd)
    (h2 : ∀ e, st'.view.tdOk e = (st'.effs e).td.isSome) (h3 : st'.ne = st.ne) (h4 : st'.ver = st.ver)
    (h5 : st'.maker = st.maker) (h6 : st'.ders = st.ders) (h7 : st'.opened = st.opened) (h8 : st'.cval = st.cval) :
    Inv st' := by
  have hv : st'.view = vstep st.view (.enter f c) := by simp only [St.view, hl, view_snoc]
  have a1 : st'.view.last = st.view.last := by rw [hv]; cases f <;> rfl
  have a2 : st'.view.writes = st.view.writes := by rw [hv]; cases f <;> rfl
  have a3 : st'.view.maker = st.view.maker := by rw [hv]; cases f <;> rfl
  have a4 : st'.view.owner = st.view.owner := by rw [hv]; cases f <;> rfl
  have a5 : st'.view.kind = st.view.kind := by rw [hv]; cases f <;> rfl
  have a6 : st'.view.bnd = st.view.bnd := by rw [hv]; cases f <;> rfl
  have a7 : st'.view.opened = st.view.opened := by rw [hv]; cases f <;> rfl
  exact ⟨fun e he => by rw [a1, (h1 e).2.1]; exact h.last e (by rw [← (h1 e).1]; exact he), h2,
    fun s => by have := h.rd s; simp only [View.rd, a2, h4] at this ⊢; exact this,
    fun s => by rw [a3, h5]; exact h.maker s, fun d => by rw [a4, h6]; exact h.owner d,
    fun e => by rw [a5, (h1 e).2.2.1]; exact h.kind e, fun e => by rw [a6, (h1 e).2.2.2]; exact h.bnd e,
    by rw [a7, h7]; exact h.opened, by rw [h7, h8]; exact h.cnt, fun e he => by rw [(h1 e).1]; exact h.fresh e (h3 ▸ he),
    by rw [hl]; exact h.good.snoc hg⟩

theorem view_enter {st st' : St} {f : Fr} {c : Call} (hl : st'.log = st.log ++ [.enter f c]) :
    st'.view.stack = st.view.frame f :: st.view.stack := by
  simp only [St.view, hl, view_snoc]; cases f <;> rfl

/-- The execution that has just started agrees with its agent state. -/
theorem rel_enter {st' : St} {f : Fm} {fs : List Fm} {c : Ctx} (hs : st'.view.stack = f :: fs) (hae : f.ae = c.ae)
    (har : f.ar = c.ar) (hut : f.ut = c.ut) (hr : f.reads = []) (ha : c.tracks = true → st'.acc = []) : Rel c st' := by
  have hc := cur_cons hs
  exact ⟨by rw [hs]; simp, by rw [hc]; exact hae, by rw [hc]; exact har, by rw [hc]; exact hut,
    fun h1 _ => by rw [hc, hr, ha h1]; rfl⟩

/-- An execution that ends: the frame below is the innermost again. -/
theorem leave_stack {st0 st1 : St} {f : Fm} {fs : List Fm} {c : Ctx} (h0 : st0.view.stack = f :: fs) (x : X c st0 st1) :
    ∃ ds, st1.view.stack = { f with reads := f.reads ++ ds } :: fs := by
  obtain ⟨ds, h⟩ := x.stack
  exact ⟨ds, by rw [h, h0]; rfl⟩

/-- The end of an execution other than the function of an effect. -/
theorem inv_leave {st st' : St} {f : Fm} {fs : List Fm} {r : Ended} (h : Inv st) (hl : st'.log = st.log ++ [.leave r])
    (hs : st.view.stack = f :: fs) (hf : ∀ e n, f.fr ≠ .effect e n) (h1 : st'.effs = st.effs) (h3 : st'.ne = st.ne)
    (h4 : ∀ s, Dp.rd ⟨s, st'.ver s⟩ = Dp.rd ⟨s, st.ver s⟩)
    (h5 : st'.maker = st.maker) (h6 : ∀ d, (st'.ders d).owner = (st.ders d).owner) (h7 : st'.opened = st.opened)
    (h8 : st'.cval = st.cval) : Inv st' ∧ st'.view.stack = fs := by
  have hv : st'.view = { st.view with stack := fs } := by
    simp only [St.view, hl, view_snoc]
    show vstep st.view _ = _
    simp only [vstep, hs]
    cases hh : f.fr <;> first | rfl | exact absurd hh (hf _ _)
  refine ⟨⟨?_, ?_, fun s => ?_, ?_, fun d => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hv]⟩
  · rw [hv, h1]; exact h.last
  · rw [hv, h1]; exact h.td
  · rw [h4, hv]; exact h.rd s
  · rw [hv, h5]; exact h.maker
  · rw [hv, h6]; exact h.owner d
  · rw [hv, h1]; exact h.kind
  · rw [hv, h1]; exact h.bnd
  · rw [hv, h7]; exact h.opened
  · rw [h7, h8]; exact h.cnt
  · rw [h1, h3]; exact h.fresh
  · rw [hl]; exact h.good.snoc trivial

theorem inv_beginE {st : St} (h : Inv st) (e : Nat)
    (hg : st.view.ran e = true ∨ st.view.kind e = .user → st.view.inFlush) : Inv (beginE e st) := by
  refine inv_enter h (f := .effect e st.nr) (c := .plain) rfl ⟨rfl, hg⟩ (fun x => ?_) (fun x => ?_) rfl rfl rfl rfl rfl rfl
  · show (upd st.effs _ _ x).dead = _ ∧ (upd st.effs _ _ x).deps = _ ∧ (upd st.effs _ _ x).kind = _ ∧ (upd st.effs _ _ x).bnd = _
    simp only [upd]
    split
    · next hh => subst hh; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · have : (beginE e st).view.tdOk = st.view.tdOk := (congrArg View.tdOk (view_emit _ _) : _)
    rw [this]
    show _ = (upd st.effs _ _ x).td.isSome
    simp only [upd]
    split
    · next hh => subst hh; exact h.td _
    · exact h.td x

theorem dead_beginE (e : Nat) (st : St) : DeadLe st (beginE e st) := by
  intro x hx
  show (upd st.effs _ _ x).dead = true
  simp only [upd]; split
  · next hh => subst hh; exact hx
  · exact hx

theorem rel_beginE {st : St} (h : Inv st) (c : Ctx) (e : Nat) :
    Rel (ctxE c e (st.effs e).kind st.nr) (beginE e st) := by
  refine rel_enter (view_enter (f := .effect e st.nr) (c := .plain) rfl) rfl ?_ rfl rfl (fun _ => rfl)
  show (if (st.view.kind e).reactive then _ else _) = _
  rw [h.kind]; rfl

theorem endE_ok {st st1 : St} {c : Ctx} {e : Nat} (h1 : Inv st1) (r : Except Err Out) (b : Bool)
    (x : X (ctxE c e (st.effs e).kind st.nr) (beginE e st) st1) :
    Inv (endE e st.acc b r st1) ∧ Q st (endE e st.acc b r st1) := by
  have h0 := view_enter (st := st) (st' := beginE e st) (f := .effect e st.nr) (c := .plain) rfl
  obtain ⟨ds, hs⟩ := leave_stack h0 x
  have hv : (endE e st.acc b r st1).view = { st1.view with
      stack := st.view.stack, last := upd st1.view.last e ds, tdOk := upd st1.view.tdOk e (decide (endOf r = .value true)) } := by
    have : (endE e st.acc b r st1).view = vstep st1.view (.leave (endOf r)) := view_snoc _ _
    rw [this]
    simp only [vstep, hs]
    rfl
  have hacc : (st1.effs e).dead = false → ds = st1.acc.map Dp.rd := by
    intro hd
    have hcur : st1.view.cur.reads = ds := by rw [cur_cons hs]; simp [View.frame]
    by_cases ht : (ctxE c e (st.effs e).kind st.nr).tracks = true
    · rw [← hcur]; exact x.rel.reads ht hd
    · have q := x.quiet (by simpa using ht)
      have a : st1.acc = [] := q.acc
      have b : st1.view.cur = (beginE e st).view.cur := by simp [View.cur, q.stack]
      rw [a, ← hcur, b, cur_cons h0]; rfl
  have he : ∀ x, (endE e st.acc b r st1).effs x = upd st1.effs e
      { st1.effs e with deps := if (st1.effs e).dead then (st1.effs e).deps else st1.acc, td := tdOf r, pending := false, running := b } x := fun _ => rfl
  have htd : decide (endOf r = .value true) = (tdOf r).isSome := by
    rcases r with x | o
    · rfl
    · cases o with
      | val v => cases v <;> rfl
      | _ => rfl
  refine ⟨⟨fun y hy => ?_, fun y => ?_, ?_, ?_, ?_, fun y => ?_, fun y => ?_, ?_, h1.cnt, fun y hy => ?_, h1.good.snoc trivial⟩,
    by rw [hv], rfl, fun y hy => ?_⟩
  · rw [he] at hy ⊢
    rw [hv]
    show upd _ _ _ y = _
    simp only [upd] at hy ⊢
    split at hy
    · next hh =>
      have hy' : (st1.effs e).dead = false := hy
      rw [ite_eq_left hh, ite_eq_left hh, hacc hy']; simp [hy']
    · next hh => rw [ite_eq_right hh, ite_eq_right hh]; exact h1.last y hy
  · rw [he, hv]
    show upd _ _ _ y = _
    simp only [upd]; split
    · exact htd
    · exact h1.td y
  · rw [hv]; exact h1.rd
  · rw [hv]; exact h1.maker
  · rw [hv]; exact h1.owner
  · rw [he, hv]
    simp only [upd]; split
    · next hh => subst hh; exact h1.kind _
    · exact h1.kind y
  · rw [he, hv]
    simp only [upd]; split
    · next hh => subst hh; exact h1.bnd _
    · exact h1.bnd y
  · rw [hv]; exact h1.opened
  · rw [he]
    simp only [upd]; split
    · next hh => subst hh; exact h1.fresh _ hy
    · exact h1.fresh y hy
  · have := x.dead y (dead_beginE e st y hy)
    rw [he]
    simp only [upd]; split
    · next hh => subst hh; exact this
    · exact this

/-! ### The operations -/

/-- What an operation needs. A flush runs effects directly (`inFlush`); the function of a new effect may be called
  anywhere, unless it belongs to `$effect`. -/
def Pre : Task → St → Prop
  | .exec c _, st | .get c _, st | .mk c _ _, st => Rel c st
  | .runF _ e, st => st.view.ran e = true ∨ st.view.kind e = .user → st.view.inFlush
  | .runE _ _, st | .visit _ _, st | .loop, st => st.view.inFlush
  | .flush false, st => st.view.stack = []
  | _, _ => True

/-- What it gives. -/
def Post : Task → St → St → Prop
  | .exec c _, st, st' | .get c _, st, st' => X c st st'
  | _, st, st' => Q st st'

theorem inFlush_q {st st' : St} (q : Q st st') (h : st.view.inFlush) : st'.view.inFlush := by
  obtain ⟨b, hb⟩ := h; exact ⟨b, by rw [q.stack]; exact hb⟩

theorem andThen_q {st : St} {r : Res} {f : Out → St → Res} (h : Inv r.1 ∧ Q st r.1)
    (hf : ∀ o st1, r = (st1, .ok o) → Inv (f o st1).1 ∧ Q st1 (f o st1).1) :
    Inv (andThen r f).1 ∧ Q st (andThen r f).1 := by
  rcases r with ⟨st1, x | o⟩
  · exact h
  · have := hf o st1 rfl
    exact ⟨this.1, h.2.trans this.2⟩

section
variable {rec : Task → St → Res} (ih : ∀ t st, Inv st → Pre t st → Inv (rec t st).1 ∧ Post t st (rec t st).1)
include ih

/-- An operation, and then the rest of the code. -/
theorem seq_x {c : Ctx} {st st1 : St} (h : Inv st1) (x : X c st st1) (p : Prog) :
    Inv (rec (.exec c p) st1).1 ∧ X c st (rec (.exec c p) st1).1 :=
  have := ih (.exec c p) st1 h x.rel
  ⟨this.1, x.trans this.2⟩

theorem seq_q {c : Ctx} {st st1 : St} (h : Inv st1) (r : Rel c st) (q : Q st st1) (p : Prog) :
    Inv (rec (.exec c p) st1).1 ∧ X c st (rec (.exec c p) st1).1 := seq_x ih h (q.x r) p

theorem exec_ok {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (p : Prog) :
    Inv (body rec (.exec c p) st).1 ∧ X c st (body rec (.exec c p) st).1 := by
  cases p with
  | ret v => exact ⟨h, (Q.refl st).x r⟩
  | throw x => exact ⟨h, (Q.refl st).x r⟩
  | say p next => exact seq_q ih (h.emit (ev := .say p) rfl trivial) r (.emit rfl) _
  | read s k =>
    have a := ih (.get c s) st h r
    exact seq_x ih a.1 a.2 _
  | write i v k =>
    simp only [body]
    split
    · split
      · split
        · exact seq_q ih h r (.refl _) _
        · exact seq_q ih (inv_setSrc h i v) r (q_setSrc st i v) _
      · exact seq_q ih h r (.refl _) _
    · exact seq_q ih h r (.refl _) _
  | mkSrc v k => exact seq_q ih (inv_newSrc h r v) r (q_newSrc c v st) _
  | mkDer fn k => exact seq_q ih (inv_newDer h r fn) r (q_newDer c fn st) _
  | mkEff kind fn k =>
    have a := ih (.mk c kind fn) st h r
    exact seq_q ih a.1 r a.2 _
  | stop e k =>
    simp only [body]
    split
    · have a := ih (.destroy c e) st h trivial
      exact seq_q ih a.1 r a.2 _
    · exact seq_q ih h r (.refl _) _
  | tracking k => exact seq_q ih (h.emit (ev := .tracked c.tracks) rfl r.tracking.symm) r (.emit rfl) _
  | pending k =>
    have hp : st.view.pending = match c.ae with
        | none => if c.ar.isSome then some 0 else none
        | some e => some (match (st.effs e).bnd with
          | none => 0 | some b => st.cval b) := by
      simp only [View.pending, r.ae, r.ar, h.bnd, h.opened]
      cases c.ae with
      | none => rfl
      | some e =>
        cases hb : (st.effs e).bnd with
        | none => simp [hb]
        | some b => simpa [hb] using h.cnt b
    simp only [body]
    split
    · next hc =>
      split
      · next ha =>
        exact seq_q ih (h.emit (ev := .pend (some 0)) rfl (by show _ = _; rw [hp, hc]; simp [ha])) r (.emit rfl) _
      · next ha =>
        exact seq_q ih (h.emit (ev := .pend none) rfl (by show _ = _; rw [hp, hc]; simp [ha])) r (.emit rfl) _
    · next e hc =>
      split
      · next hb =>
        exact seq_q ih (h.emit (ev := .pend (some 0)) rfl (by show _ = _; rw [hp, hc]; simp [hb])) r (.emit rfl) _
      · next b hb =>
        have a := inv_note h (c := c) (.cnt b)
        have x := x_note h r (.cnt b)
        have hp' : (note c (.cnt b) st).view.pending = st.view.pending := by
          have h1 := x.rel.ae
          have h2 : (note c (.cnt b) st).view.bnd = st.view.bnd := (congrArg View.bnd (view_emit _ _) : _)
          have h3 : (note c (.cnt b) st).view.opened = st.view.opened := (congrArg View.opened (view_emit _ _) : _)
          simp only [View.pending, h1, x.rel.ar, r.ae, r.ar, h2, h3]
        have hq : Q (note c (.cnt b) st) ((note c (.cnt b) st).emit (.pend (some (st.cval b)))) := .emit rfl
        exact seq_x ih (a.emit rfl (by show _ = _; rw [hp', hp, hc]; simp [hb])) (x.trans (hq.x x.rel)) _
  | call u f cl k =>
    simp only [body]
    split
    · have hl : (st.emit (.enter .untrack cl)).log = st.log ++ [.enter .untrack cl] := rfl
      have i0 : Inv (st.emit (.enter .untrack cl)) :=
        inv_enter h hl trivial (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
          (fun e => by rw [view_emit]; exact h.td e) rfl rfl rfl rfl rfl rfl
      have s0 := view_enter hl
      have r0 : Rel (ctxU c) (st.emit (.enter .untrack cl)) :=
        rel_enter s0 r.ae r.ar rfl rfl (fun ht => by simp [Ctx.tracks, ctxU] at ht)
      have a := ih (.exec (ctxU c) (bodyOf f cl)) _ i0 r0
      have q := (show X _ _ _ from a.2).quiet (by simp [Ctx.tracks, ctxU])
      obtain ⟨i2, s2⟩ := inv_leave (r := endOf (rec (.exec (ctxU c) (bodyOf f cl)) (st.emit (.enter .untrack cl))).2)
        (st' := St.emit _ _) a.1 rfl (q.stack.trans s0) (fun _ _ => nofun) rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl rfl
      exact seq_q ih i2 r ⟨s2, q.acc, q.dead⟩ _
    · have a := ih (.exec c (bodyOf f cl)) st h r
      exact seq_x ih a.1 a.2 _
  | await k =>
    refine ⟨h.core ?_ ?_, Q.x (Q.core ?_ ?_) r⟩ <;> rfl
  | micro f k => exact seq_q (st1 := { st with jobs := st.jobs ++ [.call f] }) ih (h.core rfl rfl) r (.core rfl rfl) _
  | on f k => exact seq_q (st1 := { st with cbs := st.cbs ++ [f] }) ih (h.core rfl rfl) r (.core rfl rfl) _
  | start k => exact seq_q ih (inv_startWork h r) r (q_startWork c st) _
  | flushSync k =>
    have a := ih (.flush true) st h trivial
    exact seq_q ih a.1 r a.2 _

theorem get_ok {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (s : Sig) :
    Inv (body rec (.get c s) st).1 ∧ X c st (body rec (.get c s) st).1 := by
  cases s with
  | src i =>
    simp only [body]
    split
    · exact ⟨inv_note h _, x_note h r _⟩
    · exact ⟨h, (Q.refl st).x r⟩
  | der d =>
    have a := ih (.update c d) st h trivial
    have q : Q st _ := a.2
    exact ⟨inv_note a.1 _, (q.x r).trans (x_note a.1 (r.q q) _)⟩
  | cnt b => exact ⟨h, (Q.refl st).x r⟩

theorem evalD_ok {st0 st : St} (h : Inv st) (q : Q st0 st) (c : Ctx) (d : Nat) :
    Inv (evalD rec c d st).1 ∧ Q st0 (evalD rec c d st).1 := by
  have hl : (beginD d st).log = st.log ++ [.enter (.derived d st.nr) .plain] := rfl
  have i0 : Inv (beginD d st) := inv_enter h hl trivial (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun e => by
      have : (beginD d st).view.tdOk = st.view.tdOk := (congrArg View.tdOk (view_emit _ _) : _)
      rw [this]; exact h.td e) rfl rfl rfl rfl rfl rfl
  have s0 := view_enter hl
  have r0 : Rel (ctxD c (st.ders d).owner st.nr) (beginD d st) :=
    rel_enter s0 (h.owner d) rfl rfl rfl (fun _ => rfl)
  have a := ih (.exec (ctxD c (st.ders d).owner st.nr) (bodyOf (st.ders d).fn .plain)) _ i0 r0
  have x : X _ _ _ := a.2
  obtain ⟨ds, s1⟩ := leave_stack s0 x
  unfold evalD
  generalize hq : rec (.exec (ctxD c (st.ders d).owner st.nr) (bodyOf (st.ders d).fn .plain)) (beginD d st) = w at a x s1
  obtain ⟨i2, s2⟩ := inv_leave (st' := endD d st.acc w.2 w.1) (r := endOf w.2) a.1 rfl s1 (fun _ _ => nofun) rfl rfl
    (fun s => by
      simp only [endD, St.emit]
      split
      · rfl
      · simp only [upd]
        cases s with
        | der k => rfl
        | _ => rfl) rfl
    (fun k => by
      show (upd w.1.ders _ _ k).owner = _
      simp only [upd]; split
      · next hh => subst hh; rfl
      · rfl) rfl rfl
  have q2 : Q st (endD d st.acc w.2 w.1) := ⟨s2, rfl, x.dead⟩
  exact ⟨i2.core rfl rfl, q.trans (q2.trans (.core rfl rfl))⟩

theorem update_ok {c : Ctx} {st : St} (h : Inv st) (d : Nat) :
    Inv (body rec (.update c d) st).1 ∧ Q st (body rec (.update c d) st).1 := by
  simp only [body]
  split
  · exact ⟨h.core rfl rfl, .core rfl rfl⟩
  · split
    · exact ⟨h.core rfl rfl, .core rfl rfl⟩
    · have i0 : Inv (push d st) := h.core rfl rfl
      have q0 : Q st (push d st) := .core rfl rfl
      have a : ∀ r : Res, r = (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
          else rec (.check c (st.ders d).deps) (push d st)) → Inv r.1 ∧ Q st r.1 := by
        intro r hr
        subst hr
        split
        · exact ⟨i0, q0⟩
        · have a := ih (.check c (st.ders d).deps) _ i0 trivial
          exact ⟨a.1, q0.trans a.2⟩
      generalize (if (st.ders d).val.isNone then ((push d st, .ok (.dirty true)) : Res)
          else rec (.check c (st.ders d).deps) (push d st)) = r at a ⊢
      obtain ⟨i1, q1⟩ := a r rfl
      split
      · exact ⟨i1.core rfl rfl, q1.trans (.core rfl rfl)⟩
      · exact evalD_ok ih i1 q1 c d
      · exact ⟨i1.core rfl rfl, q1.trans (.core rfl rfl)⟩

theorem check_ok {c : Ctx} {st : St} (h : Inv st) (ps : List Dp) :
    Inv (body rec (.check c ps) st).1 ∧ Q st (body rec (.check c ps) st).1 := by
  cases ps with
  | nil => exact ⟨h, .refl _⟩
  | cons p ps =>
    simp only [body]
    split
    · next k hk =>
      refine andThen_q (ih (.update c k) st h trivial) (fun o st1 h1 => ?_)
      have i1 := (ih (.update c k) st h trivial).1
      rw [h1] at i1
      split
      · exact ih (.check c ps) st1 i1 trivial
      · exact ⟨i1, .refl _⟩
    · split
      · exact ih (.check c ps) st h trivial
      · exact ⟨h, .refl _⟩

theorem runF_ok {c : Ctx} {st : St} (h : Inv st) (e : Nat) (hp : Pre (.runF c e) st) :
    Inv (body rec (.runF c e) st).1 ∧ Q st (body rec (.runF c e) st).1 := by
  have a := ih (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) _ (inv_beginE h e hp)
    (rel_beginE h c e)
  have b := endE_ok a.1 (rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st)).2
    (st.effs e).running a.2
  simp only [body]
  split
  · exact b
  · split
    · have t := ih (.tear c e) _ b.1 trivial
      exact ⟨t.1, b.2.trans t.2⟩
    · exact b

theorem runE_ok {c : Ctx} {st : St} (h : Inv st) (e : Nat) (hp : st.view.inFlush) :
    Inv (body rec (.runE c e) st).1 ∧ Q st (body rec (.runE c e) st).1 := by
  simp only [body]
  have a := ih (.destroyL { c with ae := some e } (st.effs e).kids) _ (inv_clearKids h e) trivial
  have qa := (q_clearKids st e).trans a.2
  refine andThen_q ⟨a.1, qa⟩ (fun o st1 h1 => ?_)
  rw [h1] at a qa
  have b := ih (.tear { c with ae := some e } e) st1 a.1 trivial
  refine andThen_q b (fun o st2 h2 => ?_)
  rw [h2] at b
  split
  · exact ⟨b.1, .refl _⟩
  · exact ih (.runF c e) st2 b.1 (fun _ => inFlush_q (qa.trans b.2) hp)

theorem mk_ok {c : Ctx} {st : St} (h : Inv st) (r : Rel c st) (kind : EKind) (fn : Val) :
    Inv (body rec (.mk c kind fn) st).1 ∧ Q st (body rec (.mk c kind fn) st).1 := by
  simp only [body]
  split
  · exact ⟨h, .refl _⟩
  · split
    · exact ⟨h, .refl _⟩
    · have i0 := inv_newEff h r kind fn
      have q0 := q_newEff h c kind fn
      split
      · exact ⟨i0, q0⟩
      · next hk =>
        have a := ih (.runF c st.ne) _ i0 (fun hh => by
          have := newEff_new c kind fn st
          rw [this.1, this.2] at hh
          rcases hh with hh | hh
          · cases hh
          · exact absurd hh hk)
        have qa := q0.trans a.2
        split
        · exact ⟨a.1, qa⟩
        · have b := ih (.destroy c st.ne) _ a.1 trivial
          refine andThen_q ⟨b.1, qa.trans b.2⟩ (fun o st1 h1 => ?_)
          rw [h1] at b
          exact ⟨b.1, .refl _⟩

theorem destroy_ok {c : Ctx} {st : St} (h : Inv st) (e : Nat) :
    Inv (body rec (.destroy c e) st).1 ∧ Q st (body rec (.destroy c e) st).1 := by
  simp only [body]
  split
  · exact ⟨h, .refl _⟩
  · next hc =>
    have he : e < st.ne := by simp at hc; exact hc.2
    have a := ih (.destroyL c (st.effs e).kids) _ (inv_kill h he) trivial
    refine andThen_q ⟨a.1, (q_kill st e).trans a.2⟩ (fun o st1 h1 => ?_)
    rw [h1] at a
    exact ih (.tear c e) st1 a.1 trivial

theorem destroyL_ok {c : Ctx} {st : St} (h : Inv st) (es : List Nat) :
    Inv (body rec (.destroyL c es) st).1 ∧ Q st (body rec (.destroyL c es) st).1 := by
  cases es with
  | nil => exact ⟨h, .refl _⟩
  | cons e es =>
    simp only [body]
    split
    · exact ih (.destroyL c es) st h trivial
    · have a := ih (.destroy c e) st h trivial
      refine andThen_q a (fun o st1 h1 => ?_)
      rw [h1] at a
      exact ih (.destroyL c es) st1 a.1 trivial

theorem tear_ok {c : Ctx} {st : St} (h : Inv st) (e : Nat) :
    Inv (body rec (.tear c e) st).1 ∧ Q st (body rec (.tear c e) st).1 := by
  simp only [body]
  split
  · exact ⟨h, .refl _⟩
  · next f hf =>
    have hl : (beginT e c.ae st).log = st.log ++ [.enter (.teardown e c.ae) .teardown] := rfl
    have hx : ∀ x, ((beginT e c.ae st).effs x) = upd st.effs e { st.effs e with td := none } x := fun _ => rfl
    have i0 : Inv (beginT e c.ae st) := by
      refine inv_enter h hl ⟨rfl, by rw [h.td, hf]; rfl⟩ (fun x => ?_) (fun x => ?_) rfl rfl rfl rfl rfl rfl
      · rw [hx]; simp only [upd]; split
        · next hh => subst hh; exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      · have : (beginT e c.ae st).view.tdOk = upd st.view.tdOk e false := (congrArg View.tdOk (view_emit _ _) : _)
        rw [this, hx]; simp only [upd]; split
        · rfl
        · exact h.td x
    have s0 := view_enter hl
    have r0 : Rel (ctxT c) (beginT e c.ae st) := rel_enter s0 rfl rfl rfl rfl (fun ht => by cases ht)
    have a := ih (.exec (ctxT c) (f .teardown)) _ i0 r0
    have q := (show X _ _ _ from a.2).quiet rfl
    obtain ⟨i2, s2⟩ := inv_leave (r := endOf (rec (.exec (ctxT c) (f .teardown)) (beginT e c.ae st)).2)
      (st' := St.emit _ _) a.1 rfl (q.stack.trans s0) (fun _ _ => nofun) rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl rfl
    refine ⟨i2, s2, q.acc, fun x hx' => q.dead x ?_⟩
    rw [hx]; simp only [upd]; split
    · next hh => subst hh; exact hx'
    · exact hx'

theorem visit_ok {st : St} (h : Inv st) (u : Bool) (es : List Nat) (hp : st.view.inFlush) :
    Inv (body rec (.visit u es) st).1 ∧ Q st (body rec (.visit u es) st).1 := by
  cases es with
  | nil => exact ⟨h, .refl _⟩
  | cons e es =>
    have run : ∀ st0, Inv st0 → st0.view.inFlush →
        Inv (andThen (rec (.runE .top e) st0) fun _ st => rec (.visit u es) st).1 ∧
        Q st0 (andThen (rec (.runE .top e) st0) fun _ st => rec (.visit u es) st).1 := by
      intro st0 h0 hf
      have a := ih (.runE .top e) st0 h0 hf
      refine andThen_q a (fun o st1 h1 => ?_)
      rw [h1] at a
      exact ih (.visit u es) st1 a.1 (inFlush_q a.2 hf)
    simp only [body]
    split
    · exact ih (.visit u es) st h hp
    · split
      · exact run st h hp
      · have a := ih (.check .top (st.effs e).deps) st h trivial
        refine andThen_q a (fun o st1 h1 => ?_)
        rw [h1] at a
        split
        · exact run st1 a.1 (inFlush_q a.2 hp)
        · exact ih (.visit u es) st1 a.1 (inFlush_q a.2 hp)

theorem loop_ok {st : St} (h : Inv st) (hp : st.view.inFlush) :
    Inv (body rec .loop st).1 ∧ Q st (body rec .loop st).1 := by
  simp only [body]
  have a := ih (.visit false (order st)) st h hp
  refine andThen_q a (fun o st1 h1 => ?_)
  rw [h1] at a
  have hp1 := inFlush_q a.2 hp
  have b := ih (.visit true (order st1)) st1 a.1 hp1
  refine andThen_q b (fun o st2 h2 => ?_)
  rw [h2] at b
  split
  · exact ⟨b.1, .refl _⟩
  · exact ih .loop st2 b.1 (inFlush_q b.2 hp1)

theorem flush_ok {st : St} (h : Inv st) (sync : Bool) (hp : Pre (.flush sync) st) :
    Inv (body rec (.flush sync) st).1 ∧ Q st (body rec (.flush sync) st).1 := by
  let s0 : St := { st with armed := false }.emit (.enter (.flush sync) .plain)
  have hl : s0.log = st.log ++ [.enter (.flush sync) .plain] := rfl
  have i0 : Inv s0 := by
    refine inv_enter h hl ?_ (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun e => ?_) rfl rfl rfl rfl rfl rfl
    · cases sync with
      | true => trivial
      | false => exact hp
    · have : s0.view.tdOk = st.view.tdOk := (congrArg View.tdOk (view_emit _ _) : _)
      rw [this]; exact h.td e
  have hs := view_enter hl
  have a := ih .loop s0 i0 ⟨sync, by rw [hs]; rfl⟩
  have q : Q s0 _ := a.2
  have e1 : Inv ({ (rec .loop s0).1 with armed := false }) := a.1.core rfl rfl
  obtain ⟨i2, s2⟩ := inv_leave (r := endOf (rec .loop s0).2)
    (st' := St.emit { (rec .loop s0).1 with armed := false } _) e1 rfl (q.stack.trans hs) (fun _ _ => nofun) rfl rfl
    (fun _ => rfl) rfl (fun _ => rfl) rfl rfl
  have q2 : Q st (St.emit { (rec .loop s0).1 with armed := false } (.leave (endOf (rec .loop s0).2))) :=
    ⟨s2, q.acc, q.dead⟩
  simp only [body]
  split
  · exact ⟨i2, q2⟩
  · exact ⟨i2.core rfl rfl, q2.trans (.core rfl rfl)⟩

theorem body_ok (t : Task) (st : St) (h : Inv st) (hp : Pre t st) :
    Inv (body rec t st).1 ∧ Post t st (body rec t st).1 := by
  cases t with
  | exec c p => exact exec_ok ih h hp p
  | get c s => exact get_ok ih h hp s
  | update c d => exact update_ok ih h d
  | check c ps => exact check_ok ih h ps
  | runE c e => exact runE_ok ih h e hp
  | runF c e => exact runF_ok ih h e hp
  | mk c kind fn => exact mk_ok ih h hp kind fn
  | destroy c e => exact destroy_ok ih h e
  | destroyL c es => exact destroyL_ok ih h es
  | tear c e => exact tear_ok ih h e
  | visit u es => exact visit_ok ih h u es hp
  | loop => exact loop_ok ih h hp
  | flush sync => exact flush_ok ih h sync hp

end

/-- Every operation keeps the agreement, whatever the resources of the host. -/
theorem go_ok : ∀ (n : Nat) (t : Task) (st : St), Inv st → Pre t st → Inv (go n t st).1 ∧ Post t st (go n t st).1
  | 0, t, st, h, hp => by
    have q : Q st st.setBad := .core rfl rfl
    refine ⟨h.core rfl rfl, ?_⟩
    cases t <;> first | exact q | exact q.x hp
  | n + 1, t, st, h, hp => body_ok (go_ok n) t st h hp

/-! ### The host -/

theorem inv_init : Inv init :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun s => by cases s <;> rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun _ => rfl, fun _ _ => rfl, logGood_nil⟩

theorem hostCall_ok {n : Nat} {p : Prog} {st : St} (h : Inv st) (hs : st.view.stack = []) :
    Inv (hostCall n p st) ∧ (hostCall n p st).view.stack = [] := by
  have hl : (st.emit (.enter .callback .plain)).log = st.log ++ [.enter .callback .plain] := rfl
  have i0 : Inv (st.emit (.enter .callback .plain)) :=
    inv_enter h hl hs (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun e => by rw [view_emit]; exact h.td e) rfl rfl rfl rfl rfl rfl
  have s0 := view_enter hl
  have a := go_ok n (.exec .top p) _ i0 (rel_enter s0 rfl rfl rfl rfl (fun ht => by cases ht))
  have q := (show X _ _ _ from a.2).quiet rfl
  obtain ⟨i2, s2⟩ := inv_leave (r := endOf (go n (.exec .top p) (st.emit (.enter .callback .plain))).2)
    (st' := St.emit _ _) a.1 rfl (q.stack.trans s0) (fun _ _ => nofun) rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl rfl
  exact ⟨i2.emit rfl trivial, by show (St.emit _ _).view.stack = _; rw [view_emit]; exact s2.trans hs⟩

theorem step_ok {n : Nat} {o : Op} {st : St} (h : Inv st) (hs : st.view.stack = []) :
    Inv (step n o st) ∧ (step n o st).view.stack = [] := by
  cases o with
  | run p => exact hostCall_ok h hs
  | fire i =>
    simp only [step]; split
    · exact hostCall_ok h hs
    · exact ⟨h, hs⟩
  | settle w => exact ⟨inv_endWork h w, (q_endWork st w).stack.trans hs⟩
  | job =>
    simp only [step]; split
    · exact ⟨h, hs⟩
    · next js hj =>
      have a := go_ok n (.flush false) { st with jobs := js, armed := false } (h.core rfl rfl) hs
      have q : Q _ _ := a.2
      exact ⟨a.1.emit rfl trivial, by show (St.emit _ _).view.stack = _; rw [view_emit]; exact q.stack.trans hs⟩
    · next f js hj => exact hostCall_ok (st := { st with jobs := js }) (h.core rfl rfl) hs

theorem steps_snoc (n : Nat) (os : List Op) (o : Op) (st : St) : steps n (os ++ [o]) st = step n o (steps n os st) := by
  simp [steps, List.foldl_append]

theorem Reach.step {n : Nat} {st : St} (h : Reach n st) (o : Op) : Reach n (step n o st) := by
  obtain ⟨os, rfl⟩ := h; exact ⟨os ++ [o], (steps_snoc _ _ _ _).symm⟩

/-- An invariant of the operations of the host holds in every reachable state. -/
theorem reach_ind {n : Nat} {P : St → Prop} (h0 : P init) (hs : ∀ o st, P st → P (Pkg05DerivedEffects07.step n o st)) {st : St}
    (h : Reach n st) : P st := by
  obtain ⟨os, rfl⟩ := h
  suffices ∀ (os : List Op) (st : St), P st → P (steps n os st) from this os init h0
  intro os
  induction os with
  | nil => exact fun _ h => h
  | cons o os ih => exact fun st h => ih _ (hs o st h)

/-- In every reachable state the machine agrees with its log, and nothing is executing. -/
theorem reach_inv {n : Nat} {st : St} (h : Reach n st) : Inv st ∧ st.view.stack = [] :=
  reach_ind (P := fun st => Inv st ∧ st.view.stack = []) ⟨inv_init, rfl⟩ (fun _ _ h => step_ok h.1 h.2) h

end SvelteReactivity.Pkg05DerivedEffects07
