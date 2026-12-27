/-
  Annex D.1, package 07-reactivity-11: the teardown view with nested flushes.

  A `flushSync()` that an effect calls during a flush starts another FlushBatch, whose teardown view is
  initialized from the one of the enclosing flush (step 1 of sec-flushbatch). This file has the part of
  the state that the view depends on (`Core`): the sources, the deriveds, CurrentBatch with its
  [[Previous]], and one teardown view for each FlushBatch in progress; and the operations of the
  specification on it. Programs of effects use these operations in any order; `Run` are the states that
  they reach. `Pkg07Reactivity11Machine.lean` is a machine whose programs do so.

  Every operation records an event (`Ev`), so a state has the history of all writes, batches and flushes
  since the start. The theorems say what a teardown reads as a function of this history.

  Clause references: sec-ensurebatch, sec-recordpreviousvalue, sec-internalset, sec-teardownwrite,
  sec-teardownvalue, sec-flushbatch, sec-processbatch, sec-teardown-view.
-/
import SvelteReactivity.Pkg07Reactivity02Reqs

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity02 (Known tdValue)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- The entries of a teardown view, or of [[Previous]] of a batch: a value and a version for a source
  (sec-teardown-view, sec-reactivity-batches). -/
abbrev View (V : Type) := Nat → Option (V × Nat)

/-- What happened (instrumentation, not in the specification):
  * `rd s v`: a teardown reads the signal `s` and gets `v` (sec-teardownvalue);
  * `tw b i w`: a teardown writes source `i`, whose value is `w` afterwards; `b` is the batch that
    received the write, `none` if the value did not change (step 1.a of sec-internalset);
  * `uw b i w`: any other code writes `w` to source `i` and changes it; `b` is the batch that received
    the write;
  * `batch b`: a new batch, with the number `b`, becomes CurrentBatch (sec-ensurebatch);
  * `drop`: CurrentBatch becomes null at the end of the traversals of a batch (step 6 of
    sec-processbatch);
  * `openF b`: a flush starts with batch `b` (step 1 of sec-flushbatch);
  * `next b`: the flush in progress goes on with batch `b` (steps 11 to 13 of sec-processbatch);
  * `closeF`: the flush in progress ends (step 4 of sec-flushbatch). -/
inductive Ev (V : Type) where
  | rd (s : Sig) (v : V)
  | tw (b : Option Nat) (i : Nat) (w : V)
  | uw (b : Nat) (i : Nat) (w : V)
  | batch (b : Nat)
  | drop
  | openF (b : Nat)
  | next (b : Nat)
  | closeF
  deriving DecidableEq

/-- The part of the agent state that teardown views depend on (sec-reactivity-agent-state): the sources
  and the deriveds; CurrentBatch (its number, `none` for null) with its [[Previous]], and the number of
  the next batch; for each FlushBatch in progress, innermost first, the batch that it processes and its
  teardown view (the first one is TeardownView, the others are those that FlushBatch saved); the
  history. -/
structure Core (V : Type) where
  src : Src V
  ds : DSt V
  cur : Option Nat
  nb : Nat
  prev : View V
  fl : List (Nat × View V)
  log : List (Ev V)

/-- The entries of TeardownView; none if no flush is in progress (step 1 of sec-teardownvalue). -/
def Core.top (c : Core V) : View V :=
  match c.fl with
  | [] => fun _ => none
  | (_, t) :: _ => t

section
variable (g : Graph V)

/-- The state at the start: the sources have the values `vals`, nothing is pending. -/
def Core.init (vals : Nat → V) : Core V :=
  ⟨⟨vals, fun _ => 0⟩, (SvelteReactivity.init g vals).ds, none, 0, fun _ => none, [], []⟩

/-- The state of the base machine with the same signals, the same [[Previous]] and the teardown view
  `t`. TeardownValue and Set are those of the base machine. -/
def base (c : Core V) (t : View V) : St V :=
  { SvelteReactivity.init g c.src.val with
    src := c.src, ds := c.ds, flushing := !c.fl.isEmpty, prev := c.prev, tview := t }

/-- A read by a teardown (step 2 of sec-get, sec-teardownvalue). -/
def Core.read (s : Sig) (c : Core V) : Core V × V :=
  let v := (tdValue g (base g c c.top) s).1
  ({ c with log := c.log ++ [.rd s v] }, v)

/-- EnsureBatch (sec-ensurebatch). -/
def Core.ensure (c : Core V) : Core V :=
  match c.cur with
  | some _ => c
  | none => { c with cur := some c.nb, nb := c.nb + 1, prev := fun _ => none, log := c.log ++ [.batch c.nb] }

/-- Steps 4, 5 and 7 of InternalSet (sec-internalset) without the effects: step 1 of
  RecordPreviousValue (sec-recordpreviousvalue), the new value and version of the source, and the
  statuses of the deriveds that depend on it. -/
def Core.store (i : Nat) (v : V) (c : Core V) : Core V :=
  let st := SvelteReactivity.set g (base g c (fun _ => none)) i v
  { c with src := st.src, ds := st.ds, prev := st.prev }

/-- Set (sec-set, sec-internalset) by any code but a teardown. Step 3 of RecordPreviousValue changes
  the entry of TeardownView, not those of the views of enclosing flushes. -/
def Core.write (i : Nat) (v : V) (c : Core V) : Core V :=
  if g.srcEquals i v (c.src.val i) = true then c else
  let c2 := (c.ensure).store g i v
  { c2 with
    fl := match c2.fl with
      | [] => []
      | (b, t) :: l => (b, fset t i (c2.prev i)) :: l
    log := c2.log ++ [.uw (c2.cur.getD 0) i v] }

/-- TeardownWrite (sec-teardownwrite): the entry of the source leaves TeardownView and every view that
  an enclosing FlushBatch saved. -/
def out (i : Nat) (l : List (Nat × View V)) : List (Nat × View V) := l.map (fun p => (p.1, fset p.2 i none))

/-- Set by a teardown (step 1.a of sec-internalset, step 2 of sec-recordpreviousvalue). -/
def Core.tdWrite (i : Nat) (v : V) (c : Core V) : Core V :=
  if g.srcEquals i v (c.src.val i) = true then
    { c with fl := out i c.fl, log := c.log ++ [.tw none i (c.src.val i)] }
  else
    let c2 := (c.ensure).store g i v
    { c2 with fl := out i c2.fl, log := c2.log ++ [.tw c2.cur i v] }

/-- Step 6 of ProcessBatch (sec-processbatch) for batch `b`. -/
def Core.unset (b : Nat) (c : Core V) : Core V :=
  if c.cur = some b then { c with cur := none, prev := fun _ => none, log := c.log ++ [.drop] } else c

/-- Step 1 of FlushBatch (sec-flushbatch) for CurrentBatch: a new teardown view with the entries of
  [[Previous]], which inherits those of TeardownView. -/
def Core.openF (c : Core V) : Core V :=
  match c.cur with
  | none => c
  | some b =>
    { c with
      fl := (b, fun i => match c.prev i with | some e => some e | none => c.top i) :: c.fl
      log := c.log ++ [.openF b] }

/-- Steps 11 to 13 of ProcessBatch (sec-processbatch): the flush goes on with CurrentBatch, if there is
  one, and the entries that it does not share leave TeardownView. (CurrentBatch is not the batch that
  the flush has processed, because of step 6.) -/
def Core.nextB (c : Core V) : Core V :=
  match c.cur, c.fl with
  | some b, (b0, t) :: l =>
    if b = b0 then c else { c with fl := (b, prune t c.prev) :: l, log := c.log ++ [.next b] }
  | _, _ => c

/-- Step 4 of FlushBatch (sec-flushbatch): TeardownView is the one of the enclosing flush again, and
  CurrentBatch is null. -/
def Core.closeF (c : Core V) : Core V :=
  match c.fl with
  | [] => c
  | _ :: l => { c with fl := l, cur := none, prev := fun _ => none, log := c.log ++ [.closeF] }

/-- **The states that programs reach**: the operations above in any order, and operations on deriveds
  (`frame`: Get, IsDirty, CommitDependencies and RemoveReaction), which keep the invariant of the
  versions (`Known`). Which effects run, in which order, and what their functions do, decides only which
  of these operations are performed. -/
inductive Run (vals : Nat → V) : Core V → Prop
  | init : Run vals (Core.init g vals)
  | read (s : Sig) {c : Core V} : Run vals c → Run vals (c.read g s).1
  | ensure {c : Core V} : Run vals c → Run vals c.ensure
  | write (i : Nat) (v : V) {c : Core V} : Run vals c → Run vals (c.write g i v)
  | tdWrite (i : Nat) (v : V) {c : Core V} : Run vals c → Run vals (c.tdWrite g i v)
  | unset (b : Nat) {c : Core V} : Run vals c → Run vals (c.unset b)
  | openF {c : Core V} : Run vals c → Run vals c.openF
  | nextB {c : Core V} : Run vals c → Run vals c.nextB
  | closeF {c : Core V} : Run vals c → Run vals c.closeF
  | frame {c : Core V} (ds : DSt V) (h : ∀ t, Known g (base g c t) → Known g (base g { c with ds := ds } t)) :
      Run vals c → Run vals { c with ds := ds }

end

/-! ### The history -/

/-- What a history says, event by event. `now`: the values of the sources; `cur` and `nb`: CurrentBatch
  and the number of the next batch; `wrs b i`: batch `b` has a write to source `i`; `sts b`: the values
  that the sources had when batch `b` was created; `ents`: for each flush in progress, innermost first,
  the batch that it processes and, for each source whose writes its teardown view undoes, the batch of
  these writes and the value from before that batch. It has no versions: `Pkg07Reactivity11Sim.lean`
  proves that the views of `Core` are these. -/
structure Tr (V : Type) where
  now : Nat → V
  cur : Option Nat
  nb : Nat
  wrs : Nat → Nat → Bool
  sts : Nat → Nat → V
  ents : List (Nat × (Nat → Option (Nat × V)))

/-- The entries of the innermost flush. -/
def Tr.hd (t : Tr V) : Nat → Option (Nat × V) :=
  match t.ents with
  | [] => fun _ => none
  | (_, e) :: _ => e

/-- Batch `b` has a write to source `i` from now on. -/
def mark2 (f : Nat → Nat → Bool) (b i : Nat) : Nat → Nat → Bool := fun b' j => (b' == b && j == i) || f b' j

/-- One event. -/
def Tr.step (t : Tr V) : Ev V → Tr V
  | .rd _ _ => t
  | .tw b i w =>
    { t with
      now := fset t.now i w
      wrs := match b with | some b => mark2 t.wrs b i | none => t.wrs
      ents := t.ents.map (fun p => (p.1, fset p.2 i none)) }
  | .uw b i w =>
    { t with
      now := fset t.now i w
      wrs := mark2 t.wrs b i
      ents := match t.ents with
        | [] => []
        | (p, e) :: l => (p, fset e i (some (b, t.sts b i))) :: l }
  | .batch b => { t with cur := some b, nb := b + 1, sts := fset t.sts b t.now }
  | .drop => { t with cur := none }
  | .openF b => { t with ents := (b, fun i => if t.wrs b i then some (b, t.sts b i) else t.hd i) :: t.ents }
  | .next b =>
    { t with ents := match t.ents with
        | [] => []
        | (_, e) :: l => (b, fun i => match e i with
            | some (b', v) => if b' = b then some (b', v) else none
            | none => none) :: l }
  | .closeF => { t with ents := t.ents.tail, cur := none }

/-- The start of a history. -/
def Tr.start (vals : Nat → V) : Tr V := ⟨vals, none, 0, fun _ _ => false, fun _ _ => default, []⟩

/-- What the history `A` says, from the initial values `vals` of the sources. -/
def tr (vals : Nat → V) (A : List (Ev V)) : Tr V := A.foldl Tr.step (Tr.start vals)

theorem tr_append (vals : Nat → V) (A B : List (Ev V)) : tr vals (A ++ B) = B.foldl Tr.step (tr vals A) := by
  unfold tr; rw [List.foldl_append]

theorem tr_snoc (vals : Nat → V) (A : List (Ev V)) (e : Ev V) : tr vals (A ++ [e]) = (tr vals A).step e := by
  rw [tr_append]; rfl

/-- What a teardown sees of source `i`: the value from before the undone writes, or the present one. -/
def Tr.seen (t : Tr V) (i : Nat) : V :=
  match t.hd i with
  | some (_, v) => v
  | none => t.now i

/-- When an event can happen. -/
def Tr.Ok (t : Tr V) : Ev V → Prop
  | .rd _ _ => True
  | .tw none i w => w = t.now i
  | .tw (some b) _ _ => t.cur = some b
  | .uw b _ _ => t.cur = some b
  | .batch b => t.cur = none ∧ b = t.nb
  | .drop => True
  | .openF b => t.cur = some b
  | .next b => t.cur = some b ∧ ∃ p l, t.ents = p :: l ∧ b ≠ p.1
  | .closeF => t.ents ≠ []

/-- Every event of the history was possible when it happened. -/
def Valid (vals : Nat → V) (A : List (Ev V)) : Prop := ∀ X e Y, A = X ++ e :: Y → (tr vals X).Ok e

theorem Valid.nil (vals : Nat → V) : Valid vals [] := fun X e Y h => by simp at h

/-- Induction from the end of a list. -/
theorem snocInd {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ A e, P A → P (A ++ [e])) (A : List α) : P A := by
  have : ∀ B : List α, P B.reverse := by
    intro B
    induction B with
    | nil => exact h0
    | cons e B ih => rw [List.reverse_cons]; exact h1 _ _ ih
  have := this A.reverse
  rwa [List.reverse_reverse] at this

/-- Splits of a list with one more element at the end. -/
theorem snoc_split {α : Type} {A X Y : List α} {a e : α} (h : A ++ [a] = X ++ e :: Y) :
    (Y = [] ∧ e = a ∧ X = A) ∨ ∃ Y', Y = Y' ++ [a] ∧ A = X ++ e :: Y' := by
  rcases List.eq_nil_or_concat Y with rfl | ⟨Y', a', rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact Or.inl ⟨rfl, h2.symm, h1.symm⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact Or.inr ⟨Y', by rw [List.concat_eq_append, h2], h1⟩

theorem Valid.snoc {vals : Nat → V} {A : List (Ev V)} {e : Ev V} (h : Valid vals A) (he : (tr vals A).Ok e) :
    Valid vals (A ++ [e]) := by
  intro X e' Y hs
  rcases snoc_split hs with ⟨_, rfl, rfl⟩ | ⟨Y', _, h2⟩
  · exact he
  · exact h X e' Y' h2

theorem Valid.prefix {vals : Nat → V} {A B : List (Ev V)} (h : Valid vals (A ++ B)) : Valid vals A :=
  fun X e Y hs => h X e (Y ++ B) (by rw [hs]; simp)

end SvelteReactivity.Pkg07Reactivity11
