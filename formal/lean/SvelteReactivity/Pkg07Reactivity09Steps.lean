/-
  Annex D.1, package 07-reactivity-09: every operation of the machine is a sequence of primitive changes (`go_steps`), and
  it leaves the runs in progress in place (`go_shape`). The invariants of the package are proved for the primitive changes.

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Machine

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-- The scheduled effects that are destroyed are removed (the start of a round of a flush). -/
def prune (st : St V) : St V := { st with sched := st.sched.filter (fun e => !(st.effs e).dead) }

/-- A primitive change. `fl`: a flush is in progress, and may run any effect again; otherwise only a new effect or an eager
  effect starts a run. -/
inductive Step (cf : Cfg V) (fl : Bool) : St V → St V → Prop
  | say {st : St V} (v : V) : Step cf fl st (st.emit (.say v))
  | newSrc {st : St V} (v : V) : Step cf fl st (newSrc v st)
  | newDer {st : St V} (fn : Prog V) : Step cf fl st (newDer fn st)
  | newEff {st : St V} (kind : EKind) (fn : Prog V) : Step cf fl st (newEff kind fn st)
  | attach {st : St V} (e : Nat) : Step cf fl st (attach e st)
  | record {st : St V} (u : Bool) (s : Sig) (h : st.has s = true) : Step cf fl st (record u s st)
  | wr {st : St V} (i : Nat) (v : V) (h : i < st.ns) : Step cf fl st (wr i v st)
  | beginD {st : St V} (d : Nat) : Step cf fl st (beginD d st)
  | beginE {st : St V} (e : Nat) (h : fl = true ∨ fresh (st.effs e) = true) (hd : (st.effs e).dead = false) : Step cf fl st (beginE e st)
  | endD {st : St V} (v : Except (Err V) V) : Step cf fl st (endD cf v st)
  | endE {st : St V} : Step cf fl st (endE st)
  | endErr {st : St V} : Step cf fl st (endErr st)
  | kill {st : St V} (self : Bool) (e : Nat) : Step cf fl st (kill self e st)
  | drop {st : St V} (e : Nat) : Step cf fl st (drop e st)
  | settle {st : St V} (e : Nat) : Step cf fl st (settle e st)
  | prune {st : St V} : Step cf fl st (prune st)
  | takeUsers {st : St V} : Step cf fl st (takeUsers st)

/-- A sequence of primitive changes. -/
inductive Steps (cf : Cfg V) (fl : Bool) : St V → St V → Prop
  | refl {st : St V} : Steps cf fl st st
  | snoc {a b c : St V} : Steps cf fl a b → Step cf fl b c → Steps cf fl a c

theorem Step.one {fl : Bool} {a b : St V} (h : Step cf fl a b) : Steps cf fl a b := .snoc .refl h

theorem Steps.trans {fl : Bool} {a b c : St V} (h1 : Steps cf fl a b) (h2 : Steps cf fl b c) : Steps cf fl a c := by
  induction h2 with
  | refl => exact h1
  | snoc _ s ih => exact .snoc ih s

theorem Step.up {fl : Bool} {a b : St V} (h : Step cf false a b) : Step cf fl a b := by
  cases h with
  | beginE e h hd => exact .beginE e (.inr (h.resolve_left (by simp))) hd
  | say v => exact .say v
  | newSrc v => exact .newSrc v
  | newDer fn => exact .newDer fn
  | newEff k fn => exact .newEff k fn
  | attach e => exact .attach e
  | record u s h => exact .record u s h
  | wr i v h => exact .wr i v h
  | beginD d => exact .beginD d
  | endD v => exact .endD v
  | endE => exact .endE
  | endErr => exact .endErr
  | kill s e => exact .kill s e
  | drop e => exact .drop e
  | settle e => exact .settle e
  | prune => exact .prune
  | takeUsers => exact .takeUsers

theorem Steps.up {fl : Bool} {a b : St V} (h : Steps cf false a b) : Steps cf fl a b := by
  induction h with
  | refl => exact .refl
  | snoc _ s ih => exact .snoc ih s.up

/-- Whether the operation is part of a flush. -/
def lvl : Task V → Bool
  | .runE fl _ | .visit fl _ => fl
  | .trav _ | .users | .flush => true
  | _ => false

/-- What `go` guarantees for the operations that an operation calls. -/
def Good (cf : Cfg V) (rec : Task V → St V → Res V) : Prop := ∀ t st, Steps cf (lvl t) st (rec t st).1

theorem andThen_steps {fl : Bool} {a : St V} {r : Res V} {f : Out V → St V → Res V} (h1 : Steps cf fl a r.1)
    (h2 : ∀ o, r.2 = .ok o → Steps cf fl r.1 (f o r.1).1) : Steps cf fl a (andThen r f).1 := by
  obtain ⟨st, o | o⟩ := r
  · exact h1
  · exact h1.trans (h2 o rfl)

theorem next_steps {rec : Task V → St V → Res V} (G : Good cf rec) {p p' : Prog V} {st st' : St V}
    (h : next cf rec p st = some (p', st')) : Steps cf false st st' := by
  cases p with
  | ret v => cases h
  | throw x => cases h
  | read u s k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact G (.get u s) st
  | write u i v k =>
    simp only [next] at h
    split at h
    · cases h; exact .refl
    · split at h
      · rename_i hi
        split at h
        · cases h; exact .refl
        · have g := G (.eagers (eagerHits i st)) (wr i v st)
          split at h <;> (rename_i he; cases h; rw [he] at g; exact (Step.wr i v hi).one.trans g)
      · cases h; exact .refl
  | mkSrc v k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact (Step.newSrc v).one
  | mkDer fn k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact (Step.newDer fn).one
  | mkEff kind fn k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact G (.mk kind fn) st
  | say v p => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact (Step.say v).one

theorem run_steps {fl : Bool} {rec : Task V → St V → Res V} (G : Good cf rec) (e : Nat) (st : St V) (p : Prog V)
    (h : fl = true ∨ fresh (st.effs e) = true) (hd : (st.effs e).dead = false) :
    Steps cf fl st (rec (.exec p) (beginE e st)).1 :=
  (Step.beginE e h hd).one.trans (Steps.up (G (.exec p) (beginE e st)))

theorem body_steps {rec : Task V → St V → Res V} (G : Good cf rec) (t : Task V) (st : St V) :
    Steps cf (lvl t) st (body cf rec t st).1 := by
  cases t with
  | exec p =>
    simp only [body]; split
    · rename_i p' st' h; exact (next_steps G h).trans (G (.exec p') st')
    · exact .refl
  | get u s =>
    simp only [body]; split
    · rename_i h
      cases s with
      | src i => exact (Step.record u _ h).one
      | der d =>
        refine andThen_steps (G (.update d) st) (fun o ho => ?_)
        by_cases hh : ((rec (.update d) st).1).has (.der d) = true
        · exact (Step.record u _ hh).one
        · exact absurd (steps_has (G (.update d) st) h) hh
    · exact .refl
  | update d =>
    simp only [body]; split
    · exact G (.evalD d) st
    · refine andThen_steps (G (.check _) st) (fun o ho => ?_)
      split
      · exact G (.evalD d) _
      · exact .refl
  | check ps =>
    cases ps with
    | nil => exact .refl
    | cons p ps =>
      simp only [body]; split
      · split
        · exact G (.check ps) st
        · exact .refl
      · rename_i k _
        refine andThen_steps (G (.update k) st) (fun o ho => ?_)
        split
        · exact G (.check ps) _
        · exact .refl
  | evalD d =>
    simp only [body]; split
    · exact .refl
    · exact ((Step.beginD d).one.trans (G (.exec _) _)).trans (Step.endD _).one
  | runE fl e =>
    simp only [body]; split
    · exact .refl
    · rename_i h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at h
      have r := run_steps G e st (st.effs e).fn h.2 h.1
      split
      · exact r.trans Step.endE.one
      · exact r.trans Step.endErr.one
  | mk kind fn =>
    simp only [body]; split
    · exact .refl
    · skip
      have h0 : Steps cf false st (newEff kind fn st) := (Step.newEff kind fn).one
      split
      · exact h0.trans (Step.attach _).one
      · have r := h0.trans (G (.runE false st.ne) (newEff kind fn st))
        split
        · exact r.trans (Step.attach _).one
        · exact r.trans (Step.kill true _).one
  | eagers es =>
    cases es with
    | nil => exact .refl
    | cons e es => simp only [body]; exact andThen_steps (G (.visit false e) st) (fun o _ => G (.eagers es) _)
  | visit fl e =>
    have R : ∀ st, Steps cf fl st (rec (.runE fl e) (if fl then kill false e st else st)).1 := by
      intro st; cases fl
      · exact G (.runE false e) st
      · exact (Step.kill false e).one.trans (G (.runE true e) _)
    simp only [body]; split
    · exact (Step.drop e).one
    · split
      · exact (Step.drop e).one
      · exact R st
      · refine andThen_steps (Steps.up (G (.check _) st)) (fun o _ => ?_)
        have S : ∀ st : St V, Steps cf fl st (settleIf e o st) := by
          intro st; unfold settleIf; split
          · exact .refl
          · exact (Step.settle e).one
        refine (S _).trans ?_
        split
        · exact .refl
        · exact R _
  | trav es =>
    cases es with
    | nil => exact .refl
    | cons e es =>
      simp only [body]
      refine andThen_steps ?_ (fun o _ => G (.trav es) _)
      split
      · exact G (.visit true e) st
      · exact .refl
  | users =>
    simp only [body]; split
    · exact .refl
    · rename_i e _ _; exact andThen_steps (G (.visit true e) st) (fun o _ => G .users _)
  | flush =>
    simp only [body]
    have h0 : Steps cf true st (prune st) := Step.prune.one
    split
    · exact h0
    · refine h0.trans (andThen_steps (G (.trav _) (prune st)) (fun o _ => ?_))
      split
      · exact G .flush _
      · exact Step.takeUsers.one.trans (andThen_steps (G .users _) (fun o _ => G .flush _))
where
  steps_has {a b : St V} {fl : Bool} {s : Sig} (h : Steps cf fl a b) (ha : a.has s = true) : b.has s = true := by
    have S : ∀ {a b : St V}, Step cf fl a b → a.ns ≤ b.ns ∧ a.nd ≤ b.nd := by
      intro a b h
      cases h <;> simp only [St.emit, newSrc, newDer, newEff, attach, record, wr, put, noteWrite, mark, beginD, beginE, endD, endE, endErr,
        kill, drop, settle, prune, takeUsers, ownS, St.setE] <;> (repeat' split) <;> simp <;> omega
    have T : a.ns ≤ b.ns ∧ a.nd ≤ b.nd := by
      induction h with
      | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | snoc _ s ih => have := S s; omega
    cases s <;> simp only [St.has, decide_eq_true_eq] at ha ⊢ <;> omega

/-- **An operation is a sequence of primitive changes.** -/
theorem go_steps (cf : Cfg V) : ∀ (n : Nat), Good cf (go cf n)
  | 0 => fun _ _ => .refl
  | n + 1 => fun t st => body_steps (go_steps cf n) t st

/-! ### The runs in progress -/

/-- The fields of a run that do not change while it is in progress. -/
def Run.key (F : Run) : Nat × Rx × Option Nat × Nat := (F.id, F.rx, F.ae, F.start)

/-- The same runs are in progress. -/
def Shape (a b : St V) : Prop := b.runs.map Run.key = a.runs.map Run.key

theorem Shape.trans {a b c : St V} (h1 : Shape a b) (h2 : Shape b c) : Shape a c := Eq.trans h2 h1

theorem pass_key (ws : List Nat) (l : List Run) : (pass ws l).map Run.key = l.map Run.key := by
  cases l <;> rfl

/-- The changes that start and end no run. -/
theorem ownS_shape (s : Sig) (st : St V) : Shape st (ownS s st) := by
  unfold Shape ownS; split
  · rename_i h; rw [h]; rfl
  · rfl

theorem record_shape (u : Bool) (s : Sig) (st : St V) : Shape st (record u s st) := by
  unfold Shape record; split
  · rename_i h; rw [h]; rfl
  · rfl

theorem noteWrite_shape (i : Nat) (st : St V) : Shape st (noteWrite i st) := by
  unfold Shape noteWrite; split
  · rename_i h; rw [h]; rfl
  · rfl

theorem wr_shape (i : Nat) (v : V) (st : St V) : Shape st (wr i v st) := noteWrite_shape i _

theorem attach_shape (e : Nat) (st : St V) : Shape st (attach e st) := by unfold Shape attach; split <;> rfl

theorem drop_shape (e : Nat) (st : St V) : Shape st (drop e st) := by unfold Shape drop; split <;> rfl

theorem settle_shape (e : Nat) (st : St V) : Shape st (settle e st) := by
  unfold settle; split
  · exact drop_shape e _
  · rfl

theorem endD_shape (v : Except (Err V) V) {st : St V} {d : Nat} {q : St V} (h : Shape (beginD d st) q) : Shape st (endD cf v q) := by
  unfold Shape at h ⊢
  cases hr : q.runs with
  | nil => rw [hr] at h; simp [beginD, St.emit] at h
  | cons F rest =>
    rw [hr] at h
    simp only [beginD, St.emit, List.map_cons, List.cons.injEq, Run.key, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    obtain ⟨id, rx, ae, s, acc, own, ws⟩ := F
    dsimp only at h2; subst h2
    unfold endD; rw [hr]; dsimp only
    split
    · rw [pass_key]; exact h5
    · exact h5

theorem endE_shape {st : St V} {e : Nat} {q : St V} (h : Shape (beginE e st) q) : Shape st (endE q) ∧ Shape st (endErr q) := by
  unfold Shape at h ⊢
  cases hr : q.runs with
  | nil => rw [hr] at h; simp [beginE, St.emit] at h
  | cons F rest =>
    rw [hr] at h
    simp only [beginE, St.emit, List.map_cons, List.cons.injEq, Run.key, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    unfold endE endErr; rw [hr]; dsimp only; rw [h2]; dsimp only
    exact ⟨by rw [pass_key]; exact h5, h5⟩

theorem andThen_shape {a : St V} {r : Res V} {f : Out V → St V → Res V} (h1 : Shape a r.1)
    (h2 : ∀ o, Shape r.1 (f o r.1).1) : Shape a (andThen r f).1 := by
  obtain ⟨st, o | o⟩ := r
  · exact h1
  · exact h1.trans (h2 o)

theorem next_shape {rec : Task V → St V → Res V} (G : ∀ t st, Shape st (rec t st).1) {p p' : Prog V} {st st' : St V}
    (h : next cf rec p st = some (p', st')) : Shape st st' := by
  cases p with
  | ret v => cases h
  | throw x => cases h
  | read u s k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact G _ st
  | write u i v k =>
    simp only [next] at h
    split at h
    · cases h; rfl
    · split at h
      · split at h
        · cases h; rfl
        · have g := G (.eagers (eagerHits i st)) (wr i v st)
          split at h <;> (rename_i he; cases h; rw [he] at g; exact (wr_shape i v st).trans g)
      · cases h; rfl
  | mkSrc v k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ownS_shape _ _
  | mkDer fn k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ownS_shape _ _
  | mkEff kind fn k => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact G _ st
  | say v p => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; rfl

theorem body_shape {rec : Task V → St V → Res V} (G : ∀ t st, Shape st (rec t st).1) (t : Task V) (st : St V) :
    Shape st (body cf rec t st).1 := by
  cases t with
  | exec p =>
    simp only [body]; split
    · rename_i p' st' h; exact (next_shape G h).trans (G _ st')
    · rfl
  | get u s =>
    simp only [body]; split
    · cases s with
      | src i => exact record_shape _ _ _
      | der d => exact andThen_shape (G _ st) (fun o => record_shape _ _ _)
    · rfl
  | update d =>
    simp only [body]; split
    · exact G _ st
    · refine andThen_shape (G _ st) (fun o => ?_)
      split
      · exact G _ _
      · rfl
  | check ps =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [body]; split
      · split
        · exact G _ st
        · rfl
      · refine andThen_shape (G _ st) (fun o => ?_)
        split
        · exact G _ _
        · rfl
  | evalD d =>
    simp only [body]; split
    · rfl
    · exact endD_shape _ (G _ (beginD d st))
  | runE fl e =>
    simp only [body]; split
    · rfl
    · have r := endE_shape (G (.exec (st.effs e).fn) (beginE e st))
      split
      · exact r.1
      · exact r.2
  | mk kind fn =>
    simp only [body]; split
    · rfl
    · skip
      split
      · exact Shape.trans (b := newEff kind fn st) rfl (attach_shape _ _)
      · have r : Shape st _ := Shape.trans (b := newEff kind fn st) rfl (G (.runE false st.ne) (newEff kind fn st))
        split
        · exact r.trans (attach_shape _ _)
        · exact r
  | eagers es =>
    cases es with
    | nil => rfl
    | cons e es => simp only [body]; exact andThen_shape (G _ st) (fun o => G _ _)
  | visit fl e =>
    have R : ∀ st, Shape st (rec (.runE fl e) (if fl then kill false e st else st)).1 := by
      intro st; cases fl
      · exact G _ st
      · exact Shape.trans (b := kill false e st) rfl (G _ _)
    simp only [body]; split
    · exact drop_shape _ _
    · split
      · exact drop_shape _ _
      · exact R st
      · refine andThen_shape (G _ st) (fun o => ?_)
        have S : ∀ st : St V, Shape st (settleIf e o st) := by
          intro st; unfold settleIf; split
          · rfl
          · exact settle_shape _ _
        refine (S _).trans ?_
        split
        · rfl
        · exact R _
  | trav es =>
    cases es with
    | nil => rfl
    | cons e es =>
      simp only [body]
      refine andThen_shape ?_ (fun o => G _ _)
      split
      · exact G _ st
      · rfl
  | users =>
    simp only [body]; split
    · rfl
    · exact andThen_shape (G _ st) (fun o => G _ _)
  | flush =>
    simp only [body]
    split
    · rfl
    · refine Shape.trans (b := prune st) rfl (andThen_shape (G _ (prune st)) (fun o => ?_))
      split
      · exact G _ _
      · exact Shape.trans (b := takeUsers _) rfl (andThen_shape (G _ _) (fun o => G _ _))

/-- **An operation leaves the runs in progress in place**: a run that it starts has ended when it ends. -/
theorem go_shape (cf : Cfg V) : ∀ (n : Nat) (t : Task V) (st : St V), Shape st (go cf n t st).1
  | 0, _, _ => rfl
  | n + 1, t, st => body_shape (go_shape cf n) t st

theorem Shape.nil {a b : St V} (h : Shape a b) (ha : a.runs = []) : b.runs = [] := by
  unfold Shape at h; rw [ha] at h; simpa using h

theorem Shape.cons {a b : St V} (h : Shape a b) {F : Run} {rest : List Run} (ha : a.runs = F :: rest) :
    ∃ G rest', b.runs = G :: rest' ∧ G.key = F.key ∧ rest'.map Run.key = rest.map Run.key := by
  unfold Shape at h; rw [ha] at h
  cases hb : b.runs with
  | nil => rw [hb] at h; cases h
  | cons G rest' => rw [hb] at h; simp only [List.map_cons, List.cons.injEq] at h; exact ⟨G, rest', rfl, h.1, h.2⟩

end SvelteReactivity.Pkg07Reactivity09
