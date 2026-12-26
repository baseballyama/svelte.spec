/-
  Annex D.1, package 05-derived-effects-07: what the log of the machine says by itself. `View` is computed from the
  events alone, without the state of the machine: which executions are in progress and which one is the innermost
  (`stack`), and what each of them read. The requirements are stated on it: `Good v ev` says which event may follow a
  log with view `v`, and `last` gives the values that the most recent run of an effect read synchronously.
-/
import SvelteReactivity.Pkg05DerivedEffects07Machine

namespace SvelteReactivity.Pkg05DerivedEffects07

/-- A read: the signal and, for a source and for the count of a boundary, the number of its changes before the read. -/
abbrev Rd := Sig × Nat

/-- An execution in progress: the current effect in it, the run that is the active reaction, whether it is the function
  passed to `untrack`, and the reads made directly in it (not by an execution inside it) that `$effect.tracking()`
  announces, except those of the signals that the run itself created. -/
structure Fm where
  fr : Fr
  ae : Option Nat
  ar : Option Nat
  ut : Bool
  reads : List Rd

/-- `last e`: the reads of the last completed run of effect `e`; `writes s`: how often `s` changed; `maker s`: the run
  that created `s`; `tdOk e`: the last completed run of `e` returned a function, which has not been called; `ran e`: the
  function of `e` has been called; `owner d`: the current effect where derived `d` was declared; `bnd e`: the nearest
  boundary around `e`; `opened`: the pending work, with its boundary. -/
structure View where
  stack : List Fm := []
  last : Nat → List Rd := fun _ => []
  writes : Sig → Nat := fun _ => 0
  maker : Sig → Option Nat := fun _ => none
  tdOk : Nat → Bool := fun _ => false
  ran : Nat → Bool := fun _ => false
  owner : Nat → Option Nat := fun _ => none
  kind : Nat → EKind := fun _ => .user
  bnd : Nat → Option Nat := fun _ => none
  opened : List (Nat × Nat) := []

/-- The innermost execution. -/
def View.cur (v : View) : Fm := v.stack.headD ⟨.callback, none, none, false, []⟩

/-- Whether the innermost execution is the function of a reaction: of `$effect`, `$effect.pre`, a template expression or
  a derived (`ar`), and not of `untrack`. -/
def View.tracking (v : View) : Bool := v.cur.ar.isSome && !v.cur.ut

/-- A flush is the innermost execution: whatever starts now is started by the flush itself. -/
def View.inFlush (v : View) : Prop := ∃ b, v.stack.head?.map (·.fr) = some (.flush b)

/-- A read of `s` now. -/
def View.rd (v : View) (s : Sig) : Rd := (s, match s with | .der _ => 0 | _ => v.writes s)

/-- The pending work of the current boundary (sec-evaluateeffectpending): 0 without a boundary; without a current effect 0
  in a reaction (a derived that was created where there was no current effect), and `none` outside every reaction. -/
def View.pending (v : View) : Option Nat :=
  match v.cur.ae with
  | none => if v.cur.ar.isSome then some 0 else none
  | some e => some (match v.bnd e with
    | none => 0
    | some b => v.opened.countP (fun p => decide (p.2 = b)))

/-- Adds reads to the innermost execution. -/
def addR (ds : List Rd) : List Fm → List Fm
  | [] => []
  | f :: fs => { f with reads := f.reads ++ ds } :: fs

/-- The execution that an event starts. -/
def View.frame (v : View) : Fr → Fm
  | f@(.effect e r) => ⟨f, some e, if (v.kind e).reactive then some r else none, false, []⟩
  | f@(.derived d r) => ⟨f, v.owner d, some r, false, []⟩
  | f@(.teardown _ a) => ⟨f, a, none, false, []⟩
  | .untrack => ⟨.untrack, v.cur.ae, v.cur.ar, true, []⟩
  | f => ⟨f, none, none, false, []⟩

/-- The view after one more event. -/
def vstep (v : View) : Ev → View
  | .enter f _ =>
    let v1 := { v with stack := v.frame f :: v.stack }
    match f with
    | .effect e _ => { v1 with ran := upd v.ran e true }
    | .teardown e _ => { v1 with tdOk := upd v.tdOk e false }
    | _ => v1
  | .leave r =>
    match v.stack with
    | [] => v
    | f :: fs => match f.fr with
      | .effect e _ => { v with stack := fs, last := upd v.last e f.reads, tdOk := upd v.tdOk e (decide (r = .value true)) }
      | _ => { v with stack := fs }
  | .made s =>
    let v1 := { v with maker := upd v.maker s v.cur.ar }
    match s with
    | .der d => { v1 with owner := upd v.owner d v.cur.ae }
    | _ => v1
  | .madeE e k =>
    { v with last := upd v.last e [], tdOk := upd v.tdOk e false, ran := upd v.ran e false, kind := upd v.kind e k,
             bnd := upd v.bnd e (if k = .boundary then some e else v.cur.ae.bind v.bnd) }
  | .read s => { v with stack := if v.tracking && decide (v.maker s ≠ v.cur.ar) then addR [v.rd s] v.stack else v.stack }
  | .wrote s => { v with writes := upd v.writes s (v.writes s + 1) }
  | .work w => match v.cur.ae.bind v.bnd with
    | some b => { v with opened := v.opened ++ [(w, b)] }
    | none => v
  | .done w b => { v with opened := v.opened.erase (w, b) }
  | _ => v

/-- The view of a log. -/
def view (log : List Ev) : View := log.foldl vstep {}

theorem view_snoc (l : List Ev) (ev : Ev) : view (l ++ [ev]) = vstep (view l) ev := by
  simp [view, List.foldl_append]

/-- Which event may follow a log with view `v`:
  * the function of an effect is called without arguments; if it was called before, or belongs to `$effect`, the flush
    itself calls it;
  * a teardown function is called with `this` = `null` and no arguments, and only if the last run returned it;
  * the host calls a callback, or starts a flush in a microtask, only when nothing else is executing;
  * `$effect.tracking()` tells whether the innermost execution is the function of a reaction;
  * `$effect.pending()` is the number of pending works of the nearest boundary around the current effect, 0 in a
    reaction without a current effect, and throws if there is neither. -/
def Good (v : View) : Ev → Prop
  | .enter (.effect e _) c => c = .plain ∧ (v.ran e = true ∨ v.kind e = .user → v.inFlush)
  | .enter (.teardown e _) c => c = .teardown ∧ v.tdOk e = true
  | .enter .callback _ => v.stack = []
  | .enter (.flush false) _ => v.stack = []
  | .tracked b => b = v.tracking
  | .pend r => r = v.pending
  | _ => True

/-- Every event of the log may follow the events before it. -/
def LogGood (log : List Ev) : Prop := ∀ l1 ev l2, log = l1 ++ ev :: l2 → Good (view l1) ev

theorem logGood_nil : LogGood [] := by
  intro l1 ev l2 h; simp at h

theorem LogGood.snoc {l : List Ev} {ev : Ev} (h : LogGood l) (hg : Good (view l) ev) : LogGood (l ++ [ev]) := by
  intro l1 ev' l2 heq
  rcases List.eq_nil_or_concat l2 with rfl | ⟨l3, x, rfl⟩
  · have : l = l1 ∧ [ev] = [ev'] := List.append_inj' heq rfl
    obtain ⟨rfl, h2⟩ := this
    cases h2; exact hg
  · have : l ++ [ev] = (l1 ++ ev' :: l3) ++ [x] := by simpa using heq
    have := List.append_inj' this rfl
    exact h _ _ _ this.1

end SvelteReactivity.Pkg05DerivedEffects07
