/-
  Annex D.1, chapters 04 and 06 on the machine (sec-annex-d-lean-rows-04-06): the mutating methods of
  `Array.prototype` on array state proxies.

  ECMAScript is not formalized: the methods below are transcriptions of the steps of ECMA-262
  (23.1.3) that matter for state, written over the internal methods of the value they are called on
  ([[Get]], [[HasProperty]], [[Set]], [[Delete]] of `vGet`, `vHas`, `vSet`, `vDelete`), with
  natural numbers for the relative indices after clamping (`fill`, `reverse`, `shift`, `unshift`,
  `splice`, `copyWithin`, `push`, `pop`). `sort` needs a comparison and is not transcribed.

  Theorem U (`react_unsafe_run`) covers a reaction whose body assigns a proxy first, and
  `unsafe_after` an assignment after operations that keep the run. The methods read the array
  (`length`, `in`, indices), then write it, in loops whose length depends on the state. This file
  proves, for every method and every array, that in a derived, a block effect or an eager effect
  (sec-checkmutation), calling the method on an array state proxy that the run did not create
  performs no Set at all, on every path and whatever the user functions it reaches (getters) do,
  provided they perform no Set (`EnvNoSet`): the first write of the method throws
  `state_unsafe_mutation` (`lockSafe_*`, state.unsafe-mutation.proxy, derived.unsafe-mutation).
  On the machine, such a reaction leaves every source but the memory cell unchanged
  (`react_method_unchanged`), in every state that programs reach (`treach_method_unchanged`).
  The methods also keep the run (`Keeps`), so the theorems of `Rows46Track.lean` apply to reads
  after them.
  How the run ends (it throws exactly when the method reaches a write) is `Rows46ArrayRun.lean`.
  At the top level, state.array.methods (the same contents as on an ordinary array, and the re-runs
  of the readers) is not proved for these transcriptions; only the general Theorem W applies.

  Clause references: sec-checkmutation, sec-state-unsafe-mutation, sec-stateproxyset,
  sec-stateproxydelete, sec-stateproxyget, sec-stateproxyhas, sec-updatereaction,
  state.unsafe-mutation.proxy, state.unsafe-mutation.template, state.unsafe-mutation.eager,
  derived.unsafe-mutation, state.array.methods (whose methods are transcribed, not proved).
-/
import SvelteReactivity.Rows46Track

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### The methods -/

section methods
variable (E : Env P)

/-- A loop over a list of indices (the `Repeat` steps of ECMA-262 23.1.3, for the methods of
  state.array.methods). -/
def forL (f : Nat → M P Unit) : List Nat → M P Unit
  | [] => M.pure ()
  | n :: ns => M.bind (f n) (fun _ => forL f ns)

/-- LengthOfArrayLike(O) (ECMA-262 7.3.18) for the values of the model: the ToUint32 of a primitive
  `length`, 0 otherwise (sec-stateproxyget, state.array.length). -/
def lenOfJ : XJ P → Nat
  | .prim q => E.O.toU32 q
  | _ => 0

/-- Reads `length` (sec-stateproxyget, state.array.length). -/
def aLen (o : XJ P) : M P Nat := M.bind (vGet E o PKey.length) (fun l => M.pure (lenOfJ E l))

/-- `Set(O, "length", n, true)` (sec-stateproxyset, state.array.length). -/
def setLenA (o : XJ P) (n : Nat) : M P Unit := vSet E o PKey.length (.prim (E.O.ofNat n))

/-- The move of one element in `shift`, `unshift`, `splice` and `copyWithin`: if `from` is present,
  [[Set]] of `to` with its value, otherwise [[Delete]] of `to` (ECMA-262 23.1.3; sec-stateproxyhas,
  sec-stateproxyget, sec-stateproxyset, sec-stateproxydelete; state.array.methods). -/
def moveA (o : XJ P) (fr to : Nat) : M P Unit :=
  M.bind (vHas E o (.idx fr)) (fun b =>
    if b then M.bind (vGet E o (.idx fr)) (fun x => vSet E o (.idx to) x)
    else vDelete E o (.idx to))

/-- `o.fill(v)` (ECMA-262 23.1.3.7, from 0 to the length; state.array.methods). -/
def fillA (o v : XJ P) : M P Unit :=
  M.bind (aLen E o) (fun n => forL (fun j => vSet E o (.idx j) v) (List.range n))

/-- One step of `reverse` (ECMA-262 23.1.3.26 step 5) for the lower index `lo` of a length `n`
  (state.array.methods). -/
def revStep (o : XJ P) (n lo : Nat) : M P Unit :=
  M.bind (vHas E o (.idx lo)) (fun le =>
  M.bind (if le then vGet E o (.idx lo) else M.pure .undef) (fun lv =>
  M.bind (vHas E o (.idx (n - 1 - lo))) (fun ue =>
  M.bind (if ue then vGet E o (.idx (n - 1 - lo)) else M.pure .undef) (fun uv =>
    if le && ue then M.bind (vSet E o (.idx lo) uv) (fun _ => vSet E o (.idx (n - 1 - lo)) lv)
    else if ue then M.bind (vSet E o (.idx lo) uv) (fun _ => vDelete E o (.idx (n - 1 - lo)))
    else if le then M.bind (vDelete E o (.idx lo)) (fun _ => vSet E o (.idx (n - 1 - lo)) lv)
    else M.pure ()))))

/-- `o.reverse()` (ECMA-262 23.1.3.26; state.array.methods). -/
def reverseA (o : XJ P) : M P Unit :=
  M.bind (aLen E o) (fun n => forL (revStep E o n) (List.range (n / 2)))

/-- `o.shift()` (ECMA-262 23.1.3.27; state.array.methods). -/
def shiftA (o : XJ P) : M P (XJ P) :=
  M.bind (aLen E o) (fun n =>
    if n = 0 then M.bind (setLenA E o 0) (fun _ => M.pure .undef)
    else M.bind (vGet E o (.idx 0)) (fun first =>
      M.bind (forL (fun k => moveA E o k (k - 1)) (List.range' 1 (n - 1))) (fun _ =>
      M.bind (vDelete E o (.idx (n - 1))) (fun _ =>
      M.bind (setLenA E o (n - 1)) (fun _ => M.pure first)))))

/-- `o.unshift(...items)` (ECMA-262 23.1.3.34; state.array.methods). -/
def unshiftA (o : XJ P) (items : List (XJ P)) : M P Nat :=
  M.bind (aLen E o) (fun n =>
    M.bind (if items.length = 0 then M.pure ()
        else forL (fun k => moveA E o k (k + items.length)) (List.range n).reverse) (fun _ =>
    M.bind (forL (fun j => vSet E o (.idx j) (items.getD j .undef)) (List.range items.length)) (fun _ =>
    M.bind (setLenA E o (n + items.length)) (fun _ => M.pure (n + items.length)))))

/-- `o.push(...items)` (ECMA-262 23.1.3.23; state.array.methods, state.array.length). -/
def pushA (o : XJ P) (items : List (XJ P)) : M P Nat :=
  M.bind (aLen E o) (fun n =>
    M.bind (forL (fun j => vSet E o (.idx (n + j)) (items.getD j .undef)) (List.range items.length)) (fun _ =>
    M.bind (setLenA E o (n + items.length)) (fun _ => M.pure (n + items.length))))

/-- `o.pop()` (ECMA-262 23.1.3.22; state.array.methods, state.array.length). -/
def popA (o : XJ P) : M P (XJ P) :=
  M.bind (aLen E o) (fun n =>
    if n = 0 then M.bind (setLenA E o 0) (fun _ => M.pure .undef)
    else M.bind (vGet E o (.idx (n - 1))) (fun x =>
      M.bind (vDelete E o (.idx (n - 1))) (fun _ =>
      M.bind (setLenA E o (n - 1)) (fun _ => M.pure x))))

/-- The values of the indices of a list that are present, in order (the removed elements of
  `splice`, ECMA-262 23.1.3.31 step 11; sec-stateproxyhas, sec-stateproxyget; state.array.methods). -/
def getsA (o : XJ P) : List Nat → M P (List (XJ P))
  | [] => M.pure []
  | k :: ks => M.bind (vHas E o (.idx k)) (fun b =>
      M.bind (if b then vGet E o (.idx k) else M.pure .undef) (fun x =>
      M.bind (getsA o ks) (fun rest => M.pure (if b then x :: rest else rest))))

/-- `o.splice(start, deleteCount, ...items)` (ECMA-262 23.1.3.31), with `start` and `deleteCount`
  already clamped to natural numbers; the result is the list of removed elements (state.array.methods). -/
def spliceA (o : XJ P) (start del : Nat) (items : List (XJ P)) : M P (List (XJ P)) :=
  M.bind (aLen E o) (fun n =>
    let s := min start n
    let dc := min del (n - s)
    let c := items.length
    M.bind (getsA E o (List.range' s dc)) (fun removed =>
    M.bind (if c < dc then
        M.bind (forL (fun k => moveA E o (k + dc) (k + c)) (List.range' s (n - dc - s))) (fun _ =>
          forL (fun k => vDelete E o (.idx k)) (List.range' (n - dc + c) (dc - c)).reverse)
      else if dc < c then forL (fun k => moveA E o (k + dc) (k + c)) (List.range' s (n - dc - s)).reverse
      else M.pure ()) (fun _ =>
    M.bind (forL (fun j => vSet E o (.idx (s + j)) (items.getD j .undef)) (List.range c)) (fun _ =>
    M.bind (setLenA E o (n - dc + c)) (fun _ => M.pure removed)))))

/-- `o.copyWithin(target, start, end)` (ECMA-262 23.1.3.4; state.array.methods), with the relative
  indices already clamped to natural numbers; `end` is `none` when it is undefined, which stands for
  the length (step 7). -/
def copyWithinA (o : XJ P) (target start : Nat) (fin : Option Nat) : M P Unit :=
  M.bind (aLen E o) (fun n =>
    let to := min target n
    let fr := min start n
    let count := min (min (fin.getD n) n - fr) (n - to)
    forL (fun j => moveA E o (fr + j) (to + j))
      (if fr < to ∧ to < fr + count then (List.range count).reverse else List.range count))

end methods

/-! ### Mutations that throw -/

/-- The memory of a run in which a mutation of the proxy `i` throws (sec-checkmutation): the running
  reaction is a derived, a block effect or an eager effect (`Guarded`), and the proxy exists with a
  [[Version]] that the run does not own and that is below the next source (it existed when the run
  started). -/
def Locked (i : Nat) (h : H P) : Prop :=
  Guarded h ∧ ∃ r, prxAt h i = some r ∧ r.version ∉ h.owned ∧ r.version < h.nsrc

/-- Operations of the same run keep the proxy locked: the run only comes to own the sources it
  creates (sec-createsource step 3). -/
theorem Locked.same {i : Nat} {h h' : H P} (hl : Locked i h) (hs : SameRun h h') : Locked i h' := by
  obtain ⟨hg, r, hr, ho, hlt⟩ := hl
  obtain ⟨r', hr', hv⟩ := hs.ver i r hr
  refine ⟨guarded_same hs hg, r', hr', ?_, ?_⟩
  · rw [hv]
    intro hin
    rcases hs.newOwned _ hin with h1 | h1
    · exact ho h1
    · omega
  · rw [hv]; exact Nat.lt_of_lt_of_le hlt hs.nsrc

/-- A program that performs no Set, each of whose results satisfies `Q`, followed by programs that
  perform no Set from the results that satisfy `Q` (sec-set). -/
theorem Prg.NoSet.bindAll {S α β : Type} {Q : α → Prop} {f : α → Prg S β} (hf : ∀ a, Q a → (f a).NoSet) :
    ∀ (p : Prg S α), p.NoSet → p.All Q → (p.bind f).NoSet
  | .ret _, _, hq => hf _ hq
  | .get _ k, h, hq => fun v => Prg.NoSet.bindAll hf (k v) (h v) (hq v)
  | .peek _ k, h, hq => fun v => Prg.NoSet.bindAll hf (k v) (h v) (hq v)
  | .set _ _ _, h, _ => h.elim

/-- An operation that keeps the run and, from a memory in which the proxy `i` is locked, performs no
  Set on any path (sec-checkmutation). -/
def LockSafe {α : Type} (i : Nat) (m : M P α) : Prop := Keeps m ∧ ∀ h, Locked i h → (m h).NoSet

namespace LockSafe

theorem bind {α β : Type} {i : Nat} {m : M P α} {f : α → M P β} (hm : LockSafe i m)
    (hf : ∀ a, LockSafe i (f a)) : LockSafe i (M.bind m f) := by
  refine ⟨Keeps.bind hm.1 (fun a => (hf a).1), fun h hl => ?_⟩
  unfold M.bind
  refine Prg.NoSet.bindAll (Q := fun r => SameRun h r.mem) (fun r hr => ?_) (m h) (hm.2 h hl) (hm.1 h)
  cases r with
  | ok a h' => exact (hf a).2 h' (hl.same hr)
  | err e h' => trivial

theorem ofNoSet {α : Type} {i : Nat} {m : M P α} (hk : Keeps m) (hn : NoSet m) : LockSafe i m :=
  ⟨hk, fun h _ => hn h⟩

theorem pure {α : Type} (i : Nat) (a : α) : LockSafe i (M.pure a : M P α) :=
  ofNoSet (Keeps.pure a) (NoSet.pure a)

theorem ite {α : Type} {i : Nat} (c : Prop) [Decidable c] {m m' : M P α} (hm : LockSafe i m)
    (hm' : LockSafe i m') : LockSafe i (if c then m else m') := by
  split
  · exact hm
  · exact hm'

theorem forL {i : Nat} {f : Nat → M P Unit} (hf : ∀ n, LockSafe i (f n)) :
    ∀ ns, LockSafe i (Rows46.forL f ns)
  | [] => pure i ()
  | n :: ns => bind (hf n) (fun _ => forL hf ns)

end LockSafe

section safe
variable {E : Env P} (hK : EnvKeeps E) (hN : EnvNoSet E)
include hK hN

theorem lockSafe_vGet (i : Nat) (o : XJ P) (k : PKey) : LockSafe i (vGet E o k) :=
  LockSafe.ofNoSet (keeps_vGet hK o k) (noset_vGet hN o k)

theorem lockSafe_vHas (i : Nat) (o : XJ P) (k : PKey) : LockSafe i (vHas E o k) :=
  LockSafe.ofNoSet (keeps_vHas hK o k) (noset_vHas hN o k)

omit hN in
/-- **A write throws (state.unsafe-mutation.proxy).** [[Set]] of the locked proxy throws before any
  Set. -/
theorem lockSafe_vSet (i : Nat) (k : PKey) (x : XJ P) : LockSafe i (vSet E (.prx i) k x) := by
  refine ⟨keeps_vSet hK _ k x, fun h hl => ?_⟩
  obtain ⟨hg, r, hr, ho, _⟩ := hl
  have : vSet E (.prx i) k x = proxySet E i k x := rfl
  rw [this, unsafe_set E h i r k x hr hg ho]
  trivial

omit hN in
/-- **A deletion throws (state.unsafe-mutation.proxy).** -/
theorem lockSafe_vDelete (i : Nat) (k : PKey) : LockSafe i (vDelete E (.prx i) k) := by
  refine ⟨keeps_vDelete hK _ k, fun h hl => ?_⟩
  obtain ⟨hg, r, hr, ho, _⟩ := hl
  have : vDelete E (.prx i) k = pdelete E i k := rfl
  rw [this, unsafe_delete E h i r k hr hg ho]
  trivial

theorem lockSafe_aLen (i : Nat) (o : XJ P) : LockSafe i (aLen E o) :=
  LockSafe.bind (lockSafe_vGet hK hN i o _) (fun _ => LockSafe.pure i _)

theorem lockSafe_setLenA (i : Nat) (n : Nat) : LockSafe i (setLenA E (.prx i) n) :=
  lockSafe_vSet hK i _ _

theorem lockSafe_moveA (i : Nat) (fr to : Nat) : LockSafe i (moveA E (.prx i) fr to) :=
  LockSafe.bind (lockSafe_vHas hK hN i _ _) (fun b => LockSafe.ite _
    (LockSafe.bind (lockSafe_vGet hK hN i _ _) (fun x => lockSafe_vSet hK i _ x))
    (lockSafe_vDelete hK i _))

theorem lockSafe_fill (i : Nat) (v : XJ P) : LockSafe i (fillA E (.prx i) v) :=
  LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => LockSafe.forL (fun j => lockSafe_vSet hK i _ v) _)

theorem lockSafe_revStep (i n lo : Nat) : LockSafe i (revStep E (.prx i) n lo) := by
  unfold revStep
  refine LockSafe.bind (lockSafe_vHas hK hN i _ _) (fun le => ?_)
  refine LockSafe.bind (LockSafe.ite _ (lockSafe_vGet hK hN i _ _) (LockSafe.pure i _)) (fun lv => ?_)
  refine LockSafe.bind (lockSafe_vHas hK hN i _ _) (fun ue => ?_)
  refine LockSafe.bind (LockSafe.ite _ (lockSafe_vGet hK hN i _ _) (LockSafe.pure i _)) (fun uv => ?_)
  refine LockSafe.ite _ (LockSafe.bind (lockSafe_vSet hK i _ _) (fun _ => lockSafe_vSet hK i _ _))
    (LockSafe.ite _ (LockSafe.bind (lockSafe_vSet hK i _ _) (fun _ => lockSafe_vDelete hK i _))
      (LockSafe.ite _ (LockSafe.bind (lockSafe_vDelete hK i _) (fun _ => lockSafe_vSet hK i _ _))
        (LockSafe.pure i _)))

theorem lockSafe_reverse (i : Nat) : LockSafe i (reverseA E (.prx i)) :=
  LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => LockSafe.forL (fun lo => lockSafe_revStep hK hN i n lo) _)

theorem lockSafe_shift (i : Nat) : LockSafe i (shiftA E (.prx i)) := by
  unfold shiftA
  refine LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => LockSafe.ite _ ?_ ?_)
  · exact LockSafe.bind (lockSafe_setLenA hK hN i 0) (fun _ => LockSafe.pure i _)
  · refine LockSafe.bind (lockSafe_vGet hK hN i _ _) (fun first => ?_)
    refine LockSafe.bind (LockSafe.forL (fun k => lockSafe_moveA hK hN i k (k - 1)) _) (fun _ => ?_)
    refine LockSafe.bind (lockSafe_vDelete hK i _) (fun _ => ?_)
    exact LockSafe.bind (lockSafe_setLenA hK hN i _) (fun _ => LockSafe.pure i _)

theorem lockSafe_unshift (i : Nat) (items : List (XJ P)) : LockSafe i (unshiftA E (.prx i) items) := by
  unfold unshiftA
  refine LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => ?_)
  refine LockSafe.bind (LockSafe.ite _ (LockSafe.pure i _)
    (LockSafe.forL (fun k => lockSafe_moveA hK hN i k _) _)) (fun _ => ?_)
  refine LockSafe.bind (LockSafe.forL (fun j => lockSafe_vSet hK i _ _) _) (fun _ => ?_)
  exact LockSafe.bind (lockSafe_setLenA hK hN i _) (fun _ => LockSafe.pure i _)

theorem lockSafe_push (i : Nat) (items : List (XJ P)) : LockSafe i (pushA E (.prx i) items) := by
  unfold pushA
  refine LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => ?_)
  refine LockSafe.bind (LockSafe.forL (fun j => lockSafe_vSet hK i _ _) _) (fun _ => ?_)
  exact LockSafe.bind (lockSafe_setLenA hK hN i _) (fun _ => LockSafe.pure i _)

theorem lockSafe_pop (i : Nat) : LockSafe i (popA E (.prx i)) := by
  unfold popA
  refine LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => LockSafe.ite _ ?_ ?_)
  · exact LockSafe.bind (lockSafe_setLenA hK hN i 0) (fun _ => LockSafe.pure i _)
  · refine LockSafe.bind (lockSafe_vGet hK hN i _ _) (fun x => ?_)
    refine LockSafe.bind (lockSafe_vDelete hK i _) (fun _ => ?_)
    exact LockSafe.bind (lockSafe_setLenA hK hN i _) (fun _ => LockSafe.pure i _)

theorem lockSafe_getsA (i : Nat) (o : XJ P) : ∀ ks, LockSafe i (getsA E o ks)
  | [] => LockSafe.pure i _
  | k :: ks => LockSafe.bind (lockSafe_vHas hK hN i _ _) (fun b =>
      LockSafe.bind (LockSafe.ite _ (lockSafe_vGet hK hN i _ _) (LockSafe.pure i _)) (fun x =>
      LockSafe.bind (lockSafe_getsA i o ks) (fun rest => LockSafe.pure i _)))

theorem lockSafe_splice (i : Nat) (start del : Nat) (items : List (XJ P)) :
    LockSafe i (spliceA E (.prx i) start del items) := by
  unfold spliceA
  refine LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => ?_)
  refine LockSafe.bind (lockSafe_getsA hK hN i _ _) (fun removed => ?_)
  refine LockSafe.bind (LockSafe.ite _ ?_ (LockSafe.ite _ ?_ (LockSafe.pure i _))) (fun _ => ?_)
  · exact LockSafe.bind (LockSafe.forL (fun k => lockSafe_moveA hK hN i _ _) _)
      (fun _ => LockSafe.forL (fun k => lockSafe_vDelete hK i _) _)
  · exact LockSafe.forL (fun k => lockSafe_moveA hK hN i _ _) _
  · refine LockSafe.bind (LockSafe.forL (fun j => lockSafe_vSet hK i _ _) _) (fun _ => ?_)
    exact LockSafe.bind (lockSafe_setLenA hK hN i _) (fun _ => LockSafe.pure i _)

theorem lockSafe_copyWithin (i : Nat) (target start : Nat) (fin : Option Nat) :
    LockSafe i (copyWithinA E (.prx i) target start fin) :=
  LockSafe.bind (lockSafe_aLen hK hN i _) (fun n => LockSafe.forL (fun j => lockSafe_moveA hK hN i _ _) _)

end safe

/-! ### On the machine -/

/-- A run of a reaction whose body performs no Set from the memory it starts with changes no source
  but the memory cell (sec-updatereaction, sec-set). -/
theorem react_noset_at (g : Graph (SV P)) (e : Nat) (k : RK) (body : M P Unit)
    (hge : g.eff e = react k body) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h)
    (hb : (body (startRun k h)).NoSet) :
    ∀ s, s ≠ cell → (runEff g e st).src.val s = st.src.val s := by
  intro s hs
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, h3, _⟩ := execEff_toEff g e finish (body (startRun k h)) [] []
    { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  have hσ := (Prg.NoSet.exec g.srcEquals (runStart e st).src.val _ hb).1
  have hs' : st'.src.val = ((body (startRun k h)).exec g.srcEquals (runStart e st).src.val).2.2 := h3
  rw [hσ] at hs'
  generalize ((body (startRun k h)).exec g.srcEquals (runStart e st).src.val).1 = res
  cases res with
  | ok a h' =>
    simp only [finish, execEff, setBy_src, set_src_val_eq]
    split
    · rw [hs']; rfl
    · rw [fset_ne _ _ hs, hs']; rfl
  | err x h' =>
    simp only [finish, execEff, setBy_src, set_src_val_eq]
    split
    · rw [hs']; rfl
    · rw [fset_ne _ _ hs, hs']; rfl

/-- **Theorem AM (the mutating array methods in deriveds, block and eager effects;
  state.unsafe-mutation.proxy, derived.unsafe-mutation, state.unsafe-mutation.eager).** On the
  machine, a run of a derived-kind, block or eager reaction whose body performs operations that keep
  the run and perform no Set while the proxy is locked (reads of state, other array methods on it),
  then calls any operation that is `LockSafe` for an array state proxy `i` (each method of this file:
  `fill`, `reverse`, `shift`, `unshift`, `splice`, `copyWithin`, `push`, `pop`), on an array that
  existed when the run started, leaves every source of the machine other than the memory cell
  unchanged, whatever the length and contents of the array: the first write of the method throws
  `state_unsafe_mutation` before any Set. -/
theorem react_method_unchanged {α β : Type} (g : Graph (SV P)) (e : Nat) (k : RK)
    (hk : k = .derived ∨ k = .block ∨ k = .eager) (i : Nat) (pre : M P α) (hpre : LockSafe i pre)
    (meth : M P β) (hmeth : LockSafe i meth)
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind meth (fun _ => M.pure ()))))
    (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) (r : PR P) (hr : prxAt h i = some r)
    (hlt : r.version < h.nsrc) :
    ∀ s, s ≠ cell → (runEff g e st).src.val s = st.src.val s := by
  have hl : Locked i (startRun k h) := ⟨startRun_guarded h k hk, r, hr, List.not_mem_nil, hlt⟩
  have hsafe : LockSafe i (M.bind pre (fun _ => M.bind meth (fun _ => M.pure ()))) :=
    LockSafe.bind hpre (fun _ => LockSafe.bind hmeth (fun _ => LockSafe.pure i ()))
  exact react_noset_at g e k _ hge st h hm (hsafe.2 _ hl)

/-- **Theorem AM in every reachable state.** In every state that programs reach with teardowns, a
  derived-kind, block or eager reaction that calls a mutating array method on any array state proxy
  of the memory (after `LockSafe` operations) leaves every source but the memory cell unchanged: the
  [[Version]] of every proxy of a well-formed memory is below its next source (Theorem F'). -/
theorem treach_method_unchanged {α β : Type} {E : Env P} {n0 : Nat} {g : Graph (SV P)}
    (hg : TGraph E n0 g) {st : St (SV P)} (hreach : TReach E n0 g st) (e : Nat) (k : RK)
    (hk : k = .derived ∨ k = .block ∨ k = .eager) (i : Nat) (pre : M P α) (hpre : LockSafe i pre)
    (meth : M P β) (hmeth : LockSafe i meth)
    (hge : g.eff e = react k (M.bind pre (fun _ => M.bind meth (fun _ => M.pure ()))))
    {h : H P} (hm : st.src.val cell = .mem h) (r : PR P) (hr : prxAt h i = some r) :
    ∀ s, s ≠ cell → (runEff g e st).src.val s = st.src.val s := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hlt := (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2
  exact react_method_unchanged g e k hk i pre hpre meth hmeth hge st h hm r hr hlt

end SvelteReactivity.StateExt.Rows46
