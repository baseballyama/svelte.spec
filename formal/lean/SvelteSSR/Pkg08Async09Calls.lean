/-
  Annex D.7 (SvelteSSR), package 08-async-09: `$effect.pending()`, `getAbortSignal()` and `fork()` during server
  rendering (async.ssr.effect-pending, async.ssr.abort-signal, async.fork.server).

  What a call evaluates to is stated by replacing it in the source: a program in which every `$effect.pending()` is
  replaced by the literal 0, or every `getAbortSignal()` by the signal of the render, renders the same, wherever the
  calls are (in tags, attributes, conditions, scripts, snippets, components), and whatever is waiting then.
-/
import SvelteSSR.Pkg08Async09World

namespace SvelteSSR.Pkg08Async09

open SvelteSSR

set_option linter.unusedSectionVars false

variable {V A B : Type}

/-! ## Replacing calls in the source -/

/-- The expression with `$effect.pending()` replaced by the constant `z`. -/
def Expr.pendingAs (z : V) : Expr V → Expr V
  | .pending => .lit z
  | .op f a b => .op f (a.pendingAs z) (b.pendingAs z)
  | .cond c a b => .cond (c.pendingAs z) (a.pendingAs z) (b.pendingAs z)
  | .say a => .say (a.pendingAs z)
  | .await a => .await (a.pendingAs z)
  | .run a => .run (a.pendingAs z)
  | e => e

/-- The expression with `getAbortSignal()` replaced by the constant `g`. -/
def Expr.signalAs (g : V) : Expr V → Expr V
  | .call .getAbortSignal => .lit g
  | .op f a b => .op f (a.signalAs g) (b.signalAs g)
  | .cond c a b => .cond (c.signalAs g) (a.signalAs g) (b.signalAs g)
  | .say a => .say (a.signalAs g)
  | .await a => .await (a.signalAs g)
  | .run a => .run (a.signalAs g)
  | e => e

/-- The statements with every expression replaced. -/
def mapStmts (f : Expr V → Expr V) (ss : List (Stmt V)) : List (Stmt V) := ss.map fun st => (st.1, f st.2)

/-- The template with every expression replaced, also those of scripts and snippets. -/
def T.mapE (f : Expr V → Expr V) : T V → T V
  | .nil => .nil
  | .seq a b => .seq (a.mapE f) (b.mapE f)
  | .text s => .text s
  | .expr e => .expr (f e)
  | .el tag a cs => .el tag (a.map fun a => (a.1, f a.2)) (cs.mapE f)
  | .ifb e t u => .ifb (f e) (t.mapE f) (u.mapE f)
  | .each e x t => .each (f e) x (t.mapE f)
  | .await e p x t => .await (f e) (p.mapE f) x (t.mapE f)
  | .comp x e ss t => .comp x (f e) (mapStmts f ss) (t.mapE f)
  | .boundary hasF x u hasP p cs => .boundary hasF x (u.mapE f) hasP (p.mapE f) (cs.mapE f)

/-! ## Computations without the calls of `getAbortSignal` in what can be observed -/

/-- The act is a call of `getAbortSignal`, and `b`. -/
def Act.dropped (b : Bool) : Act V → Bool
  | .signal => b
  | _ => false

/-- The computation, in which calls of `getAbortSignal` cannot be observed if `b`. -/
def Comp.drop (b : Bool) : Comp V A → Comp V A
  | .ret a => .ret a
  | .throw e => .throw e
  | .await p k => .await p fun r => (k r).drop b
  | .act a k => if a.dropped b then k.drop b else .act a (k.drop b)

/-- The content, in which calls of `getAbortSignal` cannot be observed if `b`. -/
def Proc.drop (b : Bool) : Proc V → Proc V
  | .done h => .done h
  | .fail e => .fail e
  | .await p k => .await p fun r => (k r).drop b
  | .act a k => if a.dropped b then k.drop b else .act a (k.drop b)
  | .asyn p => .asyn (p.drop b)
  | .join s a c => .join s (a.drop b) (c.drop b)
  | .guard a h => .guard (a.drop b) fun e => (h e).drop b
  | .bg c => .bg (c.drop b)

theorem act_dropped_false (a : Act V) : a.dropped false = false := by cases a <;> rfl

theorem comp_drop_false (c : Comp V A) : c.drop false = c := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih => simp only [Comp.drop, ih]
  | act a k ih => simp [Comp.drop, act_dropped_false, ih]

theorem proc_drop_false (p : Proc V) : p.drop false = p := by
  induction p with
  | done h => rfl
  | fail e => rfl
  | await p k ih => simp only [Proc.drop, ih]
  | act a k ih => simp [Proc.drop, act_dropped_false, ih]
  | asyn p ih => simp only [Proc.drop, ih]
  | join s a c iha ihc => simp only [Proc.drop, iha, ihc]
  | guard a h iha ihh => simp only [Proc.drop, iha, ihh]
  | bg c => simp only [Proc.drop, comp_drop_false]

theorem drop_bind (b : Bool) (c : Comp V A) (f : A → Comp V B) : (c.bind f).drop b = (c.drop b).bind fun a => (f a).drop b := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih => simp only [Comp.bind, Comp.drop, ih]
  | act a k ih =>
    simp only [Comp.bind, Comp.drop]
    split
    · exact ih
    · simp only [Comp.bind, ih]

theorem drop_detach (b : Bool) (v : B) (c : Comp V A) : (c.detach v).drop b = (c.drop b).detach v := by
  induction c with
  | act a k ih =>
    simp only [Comp.detach, Comp.drop]
    split
    · exact ih
    · simp only [Comp.detach, ih]
  | _ => rfl

theorem drop_toProc (b : Bool) (c : Comp V A) (k : A → Proc V) :
    (c.toProc k).drop b = (c.drop b).toProc fun a => (k a).drop b := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p f ih => simp only [Comp.toProc, Comp.drop, Proc.drop, ih]
  | act a k ih =>
    simp only [Comp.toProc, Comp.drop, Proc.drop]
    split
    · exact ih
    · simp only [Comp.toProc, ih]

theorem mute_drop (b : Bool) (c : Comp V A) : (c.drop b).mute = c.mute := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih => simp only [Comp.drop, Comp.mute, ih]
  | act a k ih =>
    simp only [Comp.drop, Comp.mute]
    split
    · exact ih
    · exact ih

theorem drop_mute (b : Bool) (c : Comp V A) : c.mute.drop b = c.mute := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih => simp only [Comp.mute, Comp.drop, ih]
  | act a k ih => exact ih

theorem out_drop (H : Host V) (σ : Store V) (b : Bool) (c : Comp V A) : (c.drop b).out H σ = c.out H σ := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih =>
    simp only [Comp.drop, Comp.out]
    cases ready H σ p with
    | none => rfl
    | some r => exact ih r
  | act a k ih =>
    simp only [Comp.drop]
    split
    · exact ih
    · exact ih

theorem start_drop (b : Bool) (c : Comp V A) : (c.drop b).start.2 = c.start.2 := by
  induction c with
  | ret a => rfl
  | throw e => rfl
  | await p k ih => rfl
  | act a k ih =>
    simp only [Comp.drop]
    split
    · exact ih
    · exact ih

theorem sync_drop (b : Bool) (w : Option V) (p : Proc V) : ((p.drop b).sync w).2 = (p.sync w).2 := by
  induction p with
  | done h => rfl
  | fail e => rfl
  | await p k ih => rfl
  | act a k ih =>
    simp only [Proc.drop]
    split
    · exact ih
    · exact ih
  | asyn p ih => rfl
  | join s a c iha ihc => simp only [Proc.drop, sync_join, iha, ihc]
  | guard a h iha ihh => simp only [Proc.drop, sync_guard, iha, ihh]
  | bg c => simp only [Proc.drop, sync_bg, start_drop]

theorem ends_drop (H : Host V) (σ : Store V) (b : Bool) (p : Proc V) (o : Except V Html) :
    (p.drop b).Ends H σ o ↔ p.Ends H σ o := by
  induction p generalizing o with
  | done h => exact Iff.rfl
  | fail e => exact Iff.rfl
  | await p k ih => simp only [Proc.drop, Proc.Ends, ih]
  | act a k ih =>
    simp only [Proc.drop]
    split
    · exact ih o
    · exact ih o
  | asyn p ih => exact ih o
  | join s a c iha ihc => simp only [Proc.drop, Proc.Ends, iha, ihc]
  | guard a h iha ihh => simp only [Proc.drop, Proc.Ends, iha, ihh]
  | bg c => simp only [Proc.drop, Proc.Ends, out_drop]

/-! ## The rendering of a changed source -/

/-- The replacement `f` keeps what an expression reads and whether it is an async expression, and its evaluation is the same
    except for the calls of `getAbortSignal` that can be observed, if `b`. -/
structure Keeps (H : Host V) (s : Nat) (b : Bool) (f : Expr V → Expr V) : Prop where
  reads : ∀ e, (f e).reads = e.reads
  await : ∀ e, (f e).hasAwait = e.hasAwait
  eval : ∀ ρ e, evalE H s ρ (f e) = (evalE H s ρ e).drop b
  run : ∀ e, f (.run e) = .run (f e)

section
variable {H : Host V} {s : Nat} {b : Bool} {f : Expr V → Expr V} (hf : Keeps H s b f)
include hf

theorem operand_map (e : Expr V) : (f e).operand = f e.operand := by
  unfold Expr.operand
  rw [hf.await]
  split
  · exact (hf.run e).symm
  · rfl

theorem before_map (ss : List (Stmt V)) : before (mapStmts f ss) = mapStmts f (before ss) := by
  unfold before mapStmts
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    simp only [List.map_cons, List.takeWhile_cons, hf.await]
    split
    · simp only [List.map_cons, ih]
    · rfl

theorem steps_map (ss : List (Stmt V)) : steps (mapStmts f ss) = mapStmts f (steps ss) := by
  unfold steps mapStmts
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    simp only [List.map_cons, List.dropWhile_cons, hf.await]
    split
    · exact ih
    · rfl

omit hf in
theorem sets_map (ss : List (Stmt V)) (x : Nat) : sets (mapStmts f ss) x = sets ss x := by
  simp [sets, mapStmts, List.any_map, Function.comp_def]

theorem runStmts_map : ∀ (ss : List (Stmt V)) (ρ : Nat → V), runStmts H s (mapStmts f ss) ρ = (runStmts H s ss ρ).drop b
  | [], _ => rfl
  | st :: ss, ρ => by
    simp only [mapStmts, List.map_cons, runStmts, drop_bind, hf.eval]
    congr 1
    funext v
    exact runStmts_map ss _

theorem valueOf_map (x : Nat) : ∀ (ss : List (Stmt V)) (ρ : Nat → V),
    valueOf H s x (mapStmts f ss) ρ = (valueOf H s x ss ρ).drop b
  | [], _ => rfl
  | st :: ss, ρ => by
    have h := sets_map (f := f) (st :: ss) x
    simp only [mapStmts, List.map_cons] at h ⊢
    simp only [valueOf, h]
    split
    · simp only [drop_bind, hf.eval]
      congr 1
      funext v
      exact valueOf_map x ss _
    · rfl

theorem scope_map (ss : List (Stmt V)) (ρ : Nat → V) : scope H s (mapStmts f ss) ρ = scope H s ss ρ := by
  funext x
  simp only [scope, steps_map hf, sets_map, valueOf_map hf, mute_drop]

end

/-- The computations of the values of script steps make no calls that can be observed. -/
def Quiet (b : Bool) (env : Env V) : Prop := ∀ x c, env x = .step c → c.drop b = c

theorem Quiet.upd {b : Bool} {env : Env V} (h : Quiet b env) (x : Nat) (v : V) : Quiet b (upd env x (.val v)) := by
  intro y c hc
  unfold Pkg08Async09.upd at hc
  split at hc
  · cases hc
  · exact h y c hc

theorem scope_quiet (H : Host V) (s : Nat) (b : Bool) (ss : List (Stmt V)) (ρ : Nat → V) : Quiet b (scope H s ss ρ) := by
  intro x c hc
  simp only [scope] at hc
  split at hc
  · cases hc; exact drop_mute b _
  · cases hc

theorem deps_quiet {b : Bool} {env : Env V} (h : Quiet b env) : ∀ (xs : List Nat) (ρ : Nat → V),
    (deps env xs ρ).drop b = deps env xs ρ
  | [], _ => rfl
  | x :: xs, ρ => by
    unfold deps
    split
    · exact deps_quiet h xs _
    · rename_i c hc
      rw [drop_bind, h x c hc]
      congr 1
      funext v
      exact deps_quiet h xs _

theorem seqs_drop (b : Bool) : ∀ ps : List (Proc V), (seqs ps).drop b = seqs (ps.map (·.drop b))
  | [] => rfl
  | p :: ps => by simp only [seqs, Proc.drop, List.map_cons, seqs_drop b ps]

theorem textP_drop (H : Host V) (b : Bool) (v : V) : (textP H v).drop b = textP H v := by
  unfold textP; split <;> rfl

theorem node_map {H : Host V} {s : Nat} {b : Bool} {f : Expr V → Expr V} (hf : Keeps H s b f) {env : Env V}
    (hq : Quiet b env) (e : Expr V) {k k' : V → Proc V} (hk : ∀ v, k' v = (k v).drop b) :
    node H s env (f e) k' = (node H s env e k).drop b := by
  have h1 : exprC H s env (f e) = (exprC H s env e).drop b := by
    unfold exprC
    rw [drop_bind, deps_quiet hq, hf.reads]
    congr 1
    funext ρ
    exact hf.eval ρ e
  have h2 : k' = fun v => (k v).drop b := funext hk
  unfold node
  rw [h1, h2, hf.await, blocked, hf.reads]
  unfold blocked
  split
  · simp only [Proc.drop, drop_toProc]
  · split
    · simp only [Proc.drop, drop_toProc]
    · rw [drop_toProc]

/-- **The changed template is rendered in the same way**, except for the calls of `getAbortSignal` that can be observed. -/
theorem den_map {H : Host V} {s : Nat} {b : Bool} {f : Expr V → Expr V} (hf : Keeps H s b f)
    (tf : Option (V → Except V V)) : ∀ (t : T V) (env : Env V), Quiet b env →
      den H s tf (t.mapE f) env = (den H s tf t env).drop b := by
  intro t
  induction t with
  | nil => intros; rfl
  | text _ => intros; rfl
  | seq a c iha ihc => intro env hq; simp only [T.mapE, den, Proc.drop, iha env hq, ihc env hq]
  | expr e =>
    intro env hq
    exact node_map hf hq e fun v => (textP_drop H b v).symm
  | el tag a cs ih =>
    intro env hq
    cases a with
    | none => simp only [T.mapE, Option.map_none, den, Proc.drop, ih env hq]
    | some a =>
      simp only [T.mapE, Option.map_some, den, Proc.drop, ih env hq]
      rw [node_map hf hq a.2 fun v => (textP_drop H b v).symm]
  | ifb e t u iht ihu =>
    intro env hq
    refine node_map hf hq e fun v => ?_
    split
    · exact iht env hq
    · exact ihu env hq
  | each e x t ih =>
    intro env hq
    refine node_map hf hq e fun v => ?_
    split
    · rw [seqs_drop, List.map_map]
      congr 1
      refine List.map_congr_left fun u _ => ?_
      exact ih _ (hq.upd x u)
    · rfl
  | await e p x t ihp iht =>
    intro env hq
    simp only [T.mapE, den]
    rw [operand_map hf]
    refine node_map hf hq _ fun v => ?_
    split
    · exact ihp env hq
    · exact iht _ (hq.upd x v)
  | comp x e ss t ih =>
    intro env hq
    refine node_map hf hq e fun v => ?_
    rw [drop_toProc, before_map hf, runStmts_map hf]
    congr 1
    funext ρ
    simp only [Proc.drop, steps_map hf, runStmts_map hf, scope_map hf]
    rw [ih _ (scope_quiet H s b ss ρ)]
  | boundary hasF x u hasP p cs ihu ihp ihcs =>
    intro env hq
    simp only [T.mapE, den]
    split
    · exact ihp env hq
    · rw [ihcs env hq]
      unfold handled
      split
      · simp only [Proc.drop]
        congr 1
        funext e
        split
        · exact ihu _ (hq.upd x _)
        · rfl
      · rfl

theorem env0_quiet (H : Host V) (b : Bool) : Quiet b (env0 H) := fun _ _ h => (nomatch h)

/-! ## `$effect.pending()` -/

theorem pendingAs_keeps (H : Host V) (s : Nat) : Keeps H s false (Expr.pendingAs H.zero) := by
  refine ⟨fun e => ?_, fun e => ?_, fun ρ e => ?_, fun _ => rfl⟩
  · induction e <;> simp_all [Expr.pendingAs, Expr.reads]
  · induction e <;> simp_all [Expr.pendingAs, Expr.hasAwait]
  · rw [comp_drop_false]
    induction e <;> simp_all [Expr.pendingAs, evalE]

/-- The program with every `$effect.pending()` replaced by `0`. -/
def T.pendingZero (H : Host V) (t : T V) : T V := t.mapE (Expr.pendingAs H.zero)

/-- The same happenings, with the templates changed. -/
def In.pendingZero (H : Host V) : In V → In V
  | .read t tf => .read (t.pendingZero H) tf
  | .await t tf => .await (t.pendingZero H) tf
  | x => x

/-- The same state, with the templates changed. -/
def W.pendingZero (H : Host V) (w : W V) : W V := { w with rds := w.rds.map fun rd => { rd with t := rd.t.pendingZero H } }

theorem den_pending (H : Host V) (s : Nat) (tf : Option (V → Except V V)) (t : T V) :
    den H s tf (t.pendingZero H) (env0 H) = den H s tf t (env0 H) := by
  rw [T.pendingZero, den_map (pendingAs_keeps H s) tf t _ (env0_quiet H _), proc_drop_false]

theorem adv_t (H : Host V) (σ : Store V) (i : Nat) (rd : Rd V) (t : T V) :
    Rd.adv H σ i { rd with t := t } = ({ (rd.adv H σ i).1 with t := t }, (rd.adv H σ i).2) := by
  unfold Rd.adv
  split
  · rfl
  · simp only
    split <;> rfl

theorem advAll_pending (H : Host V) (σ : Store V) : ∀ (rds : List (Rd V)) (i : Nat),
    advAll H σ i (rds.map fun rd => { rd with t := rd.t.pendingZero H }) =
      ((advAll H σ i rds).1.map fun rd => { rd with t := rd.t.pendingZero H }, (advAll H σ i rds).2)
  | [], _ => rfl
  | rd :: rds, i => by
    have ht : (rd.adv H σ i).1.t = rd.t := by
      unfold Rd.adv
      split
      · rfl
      · simp only
        split <;> rfl
    simp only [List.map_cons, advAll, advAll_pending H σ rds (i + 1), adv_t, ht]

theorem step_pending (H : Host V) (w : W V) (x : In V) :
    step H (w.pendingZero H) (x.pendingZero H) = (step H w x).pendingZero H := by
  cases x with
  | read t tf =>
    simp only [step, In.pendingZero, W.pendingZero, List.length_map, den_pending, List.map_append, List.map_cons, List.map_nil]
    rfl
  | await t tf =>
    have := adv_t H w.σ w.rds.length { t, tf, mode := .async, p := den H w.rds.length tf t (env0 H) } (t.pendingZero H)
    simp only at this
    have ht : (Rd.adv H w.σ w.rds.length { t, tf, mode := .async, p := den H w.rds.length tf t (env0 H) }).1.t = t := by
      unfold Rd.adv
      split
      · rfl
      · simp only
        split <;> rfl
    simp only [step, In.pendingZero, W.pendingZero, List.length_map, den_pending, List.map_append, List.map_cons, List.map_nil,
      this, ht]
  | settle p r =>
    simp only [step, In.pendingZero, W.pendingZero, advAll_pending]
    split <;> rfl
  | outside => rfl

/-- **`$effect.pending()` is 0 on the server** (async.ssr.effect-pending). Take any reads and awaited renders, any order in which
    promises settle, and replace every `$effect.pending()` of the programs (in tags, attributes, blocks, scripts, components,
    and `pending` and `failed` snippets) by the number 0: every render has the same result, every promise is requested at the
    same moment, and all that can be observed is the same, also while async work is pending. -/
theorem effect_pending (H : Host V) (is : List (In V)) :
    (run H (is.map (In.pendingZero H))).log = (run H is).log ∧
      (run H (is.map (In.pendingZero H))).rds.map (·.res) = (run H is).rds.map (·.res) := by
  have key : ∀ (is : List (In V)) (w : W V),
      (is.map (In.pendingZero H)).foldl (step H) (w.pendingZero H) = (is.foldl (step H) w).pendingZero H := by
    intro is
    induction is with
    | nil => intro w; rfl
    | cons x is ih => intro w; simp only [List.map_cons, List.foldl_cons, step_pending, ih]
  have h : run H (is.map (In.pendingZero H)) = (run H is).pendingZero H := key is {}
  rw [h]
  exact ⟨rfl, by simp [W.pendingZero, List.map_map, Function.comp_def]⟩

/-! ## `getAbortSignal()` -/

theorem signalAs_keeps (H : Host V) (s : Nat) : Keeps H s true (Expr.signalAs (H.signal s)) := by
  refine ⟨fun e => ?_, fun e => ?_, fun ρ e => ?_, fun _ => rfl⟩
  · induction e with
    | call f => cases f <;> rfl
    | _ => simp_all [Expr.signalAs, Expr.reads]
  · induction e with
    | call f => cases f <;> rfl
    | _ => simp_all [Expr.signalAs, Expr.hasAwait]
  · induction e with
    | call f => cases f <;> rfl
    | lit v => rfl
    | var x => rfl
    | load p => rfl
    | pending => rfl
    | op f a b iha ihb =>
      simp only [Expr.signalAs, evalE, drop_bind, iha, ihb]
      congr 1; funext u; congr 1; funext v
      split <;> rfl
    | cond c a b ihc iha ihb =>
      simp only [Expr.signalAs, evalE, drop_bind, ihc, iha, ihb]
      congr 1; funext u
      split <;> rfl
    | say a ih =>
      simp only [Expr.signalAs, evalE, drop_bind, ih]
      rfl
    | await a ih =>
      simp only [Expr.signalAs, evalE, drop_bind, ih]
      congr 1; funext v
      simp only [Comp.drop]
      congr 1; funext r
      split <;> rfl
    | run a ih => simp only [Expr.signalAs, evalE, drop_detach, ih]

/-- **`getAbortSignal()` returns the signal of the render and never throws** (async.ssr.abort-signal). Replace every
    `getAbortSignal()` of the program (in scripts, tags, attributes, blocks, components and snippets, before and after awaits)
    by the signal of the render as a constant: a read has the same result, and an awaited render ends in the same ways. -/
theorem signal_value (H : Host V) (s : Nat) (tf : Option (V → Except V V)) (w : Option V) (t : T V) :
    syncOut H s tf w (t.mapE (Expr.signalAs (H.signal s))) (env0 H) = syncOut H s tf w t (env0 H) ∧
      ∀ σ o, (den H s tf (t.mapE (Expr.signalAs (H.signal s))) (env0 H)).Ends H σ o ↔ (den H s tf t (env0 H)).Ends H σ o := by
  have h := den_map (signalAs_keeps H s) tf t (env0 H) (env0_quiet H _)
  exact ⟨by rw [syncOut, h, sync_drop, syncOut], fun σ o => by rw [h, ends_drop]⟩

/-! ## `fork()` -/

/-- The evaluation of the expression reaches a call of the function `f`: what comes before it has a value. -/
inductive Calls (H : Host V) (σ : Store V) (s : Nat) (ρ : Nat → V) (f : Fn) : Expr V → Prop where
  | here : Calls H σ s ρ f (.call f)
  | opL {g a b} (h : Calls H σ s ρ f a) : Calls H σ s ρ f (.op g a b)
  | opR {g a b u} (ha : (evalE H s ρ a).out H σ = some (.ok u)) (h : Calls H σ s ρ f b) : Calls H σ s ρ f (.op g a b)
  | cond {c a b} (h : Calls H σ s ρ f c) : Calls H σ s ρ f (.cond c a b)
  | condT {c a b u} (hc : (evalE H s ρ c).out H σ = some (.ok u)) (hu : H.truthy u = true) (h : Calls H σ s ρ f a) :
      Calls H σ s ρ f (.cond c a b)
  | condF {c a b u} (hc : (evalE H s ρ c).out H σ = some (.ok u)) (hu : H.truthy u = false) (h : Calls H σ s ρ f b) :
      Calls H σ s ρ f (.cond c a b)
  | say {a} (h : Calls H σ s ρ f a) : Calls H σ s ρ f (.say a)
  | arg {a} (h : Calls H σ s ρ f a) : Calls H σ s ρ f (.await a)

/-- **`fork()` throws** (async.fork.server): an expression whose evaluation during server rendering reaches a call of `fork`
    (or of another function that the server does not have) ends with `lifecycle_function_unavailable`. -/
theorem calls_throws {H : Host V} {σ : Store V} {s : Nat} {ρ : Nat → V} {f : Fn} (hf : f.unavailable = true) {e : Expr V}
    (h : Calls H σ s ρ f e) : (evalE H s ρ e).out H σ = some (.error (H.err "lifecycle_function_unavailable")) := by
  rw [stops_iff]
  induction h with
  | here => exact .unavailable hf
  | opL _ ih => exact .opL ih
  | opR ha _ ih => exact .opR ha ih
  | cond _ ih => exact .cond ih
  | condT hc hu _ ih => exact .condT hc hu ih
  | condF hc hu _ ih => exact .condF hc hu ih
  | say _ ih => exact .say ih
  | arg _ ih => exact .arg ih

/-- A statement that throws ends the script (sec-runscriptsteps step 4). -/
theorem runStmts_stops (H : Host V) (σ : Store V) (s : Nat) (r : V) : ∀ (ss : List (Stmt V)) (st : Stmt V) (ss' : List (Stmt V))
    (ρ ρ' : Nat → V), (runStmts H s ss ρ).out H σ = some (.ok ρ') → (evalE H s ρ' st.2).out H σ = some (.error r) →
      (runStmts H s (ss ++ st :: ss') ρ).out H σ = some (.error r)
  | [], st, ss', ρ, ρ', h, he => by
    cases h
    simp only [List.nil_append, runStmts, out_bind, he]
  | st0 :: ss, st, ss', ρ, ρ', h, he => by
    simp only [List.cons_append, runStmts, out_bind] at h ⊢
    split at h
    · rename_i v hv
      exact runStmts_stops H σ s r ss st ss' _ ρ' h he
    · cases h
    · cases h

/-- **`fork()` in a script** (async.fork.server): when a statement of an instance script reaches a call of `fork`, before the steps or
    in one of them, the component fails with `lifecycle_function_unavailable`. -/
theorem fork_script {H : Host V} {σ : Store V} {s : Nat} {tf : Option (V → Except V V)} {f : Fn} (hf : f.unavailable = true)
    {x : Nat} {e : Expr V} {ss : List (Stmt V)} {t : T V} {env : Env V} {v : V}
    (hv : (exprC H s env e).out H σ = some (.ok v)) {pre post : List (Stmt V)} {st : Stmt V} {ρ' : Nat → V}
    (h : (before ss = pre ++ st :: post ∧
        (runStmts H s pre (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ')) ∨
      (∃ ρ, (runStmts H s (before ss) (upd (fun _ => H.undef) x v)).out H σ = some (.ok ρ) ∧
        steps ss = pre ++ st :: post ∧ (runStmts H s pre ρ).out H σ = some (.ok ρ')))
    (hc : Calls H σ s ρ' f st.2) : Escapes H σ s tf (.comp x e ss t) env (H.err "lifecycle_function_unavailable") := by
  rcases h with ⟨hb, h⟩ | ⟨ρ, hρ, hb, h⟩
  · refine .before hv ?_
    rw [hb]
    exact runStmts_stops H σ s _ pre st post _ ρ' h (calls_throws hf hc)
  · refine .step hv hρ ?_
    rw [hb]
    exact runStmts_stops H σ s _ pre st post _ ρ' h (calls_throws hf hc)

/-- **`fork()` in a template** (async.fork.server): an expression tag, an attribute or the expression of a block that reaches a call of
    `fork` fails with `lifecycle_function_unavailable`; `ρ` are the values of the names that it reads. -/
theorem fork_template {H : Host V} {σ : Store V} {s : Nat} {f : Fn} (hf : f.unavailable = true) {env : Env V} {e : Expr V}
    {ρ : Nat → V} (hρ : Gives H σ env e.reads ρ) (hc : Calls H σ s ρ f e) :
    (exprC H s env e).out H σ = some (.error (H.err "lifecycle_function_unavailable")) := by
  rw [exprC_out H σ s env e ρ hρ, calls_throws hf hc]

theorem now_out {H : Host V} {σ : Store V} {c : Comp V A} (h : c.now.isSome = true) : c.now = c.out H σ := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  rw [hr, out_now H σ hr]

/-- The scripts and the templates of a synchronous read that calls `fork`: the read ends with the exception, unless it had to wait before.
    -/
theorem fork_read {H : Host V} {s : Nat} {tf : Option (V → Except V V)} {w : Option V} {f : Fn} (hf : f.unavailable = true) {env : Env V}
    {e : Expr V} (ha : isAsync env e = false) {ρ : Nat → V} (hρ : Gives H (fun _ => none) env e.reads ρ)
    (hc : Calls H (fun _ => none) s ρ f e) : syncOut H s tf w (.expr e) env = .threw (H.err "lifecycle_function_unavailable") := by
  have h := fork_template (s := s) hf hρ hc
  rw [← now_out (exprC_now H s env e ha)] at h
  rcases sync_node H s (textP H) ha with ⟨v, hv, _⟩ | ⟨r, hr, hk⟩
  · cases h.symm.trans hv.2
  · cases h.symm.trans hr; exact hk

/-- **`fork()` in a script during a synchronous read** (async.fork.server): when a statement before the script steps reaches a call of `fork`,
    the read of the component ends with `lifecycle_function_unavailable`, not with `await_invalid`, whatever the template contains. -/
theorem fork_read_script {H : Host V} {s : Nat} {tf : Option (V → Except V V)} {w : Option V} {f : Fn} (hf : f.unavailable = true) {env : Env V}
    {x : Nat} {e : Expr V} {ss : List (Stmt V)} {t : T V} {v : V} (hv : Val H s env e v) {pre post : List (Stmt V)} {st : Stmt V}
    {ρ' : Nat → V} (hb : before ss = pre ++ st :: post)
    (h : (runStmts H s pre (upd (fun _ => H.undef) x v)).out H (fun _ => none) = some (.ok ρ'))
    (hc : Calls H (fun _ => none) s ρ' f st.2) :
    syncOut H s tf w (.comp x e ss t) env = .threw (H.err "lifecycle_function_unavailable") := by
  have h1 := runStmts_stops H (fun _ => none) s _ pre st post _ ρ' h (calls_throws hf hc)
  rw [← hb, ← now_out (before_now H s ss _)] at h1
  rw [syncOut, den, sync_node_val H s _ hv, sync_toProc _ h1]

/-- **`fork()` during an awaited render** (async.fork.server): when the expression of a tag that the render renders, in no boundary that can
    handle exceptions, reaches a call of `fork`, the promise of the render is rejected, and with `lifecycle_function_unavailable` if
    nothing else fails. -/
theorem fork_awaited {H : Host V} {is : List (In V)} {i : Nat} {rd : Rd V} {r : Res V} (h : (run H is).rds[i]? = some rd)
    (hm : rd.mode = .async) (hr : rd.res = some r)
    (he : Escapes H (run H is).σ i rd.tf rd.t (env0 H) (H.err "lifecycle_function_unavailable")) :
    (∃ e, r = .error (.user e)) ∧
      ((∀ e, May H (run H is).σ i rd.tf rd.t (env0 H) e → e = H.err "lifecycle_function_unavailable") →
        r = .error (.user (H.err "lifecycle_function_unavailable"))) := by
  obtain ⟨⟨e, h1, _⟩, h2⟩ := (await_rejects H is h hm hr).2 _ he
  exact ⟨⟨e, h1⟩, h2⟩

end SvelteSSR.Pkg08Async09
