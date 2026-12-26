/-
  Annex D.6 (SvelteRender), package 15-components-08: pages that satisfy the hypotheses of the theorems of
  `Pkg15Components08Reqs.lean`, and what the machine does on them.
-/
import SvelteRender.Pkg15Components08Reqs

namespace SvelteRender.Pkg15Components08.Examples

/-- A script with a state, an `onMount` callback that reads and writes it, `onDestroy`, and a `$effect` that
    reads it (lifecycle.onmount.untracked). -/
def script : List Stmt := [.state 1, .onMount [.read 0, .write 0 5] .func, .onDestroy, .effect [.read 0] .undefined]

/-- A component with an element that has an action, and a second component with an async `onMount` callback
    in a block (lifecycle.onmount.cleanup). -/
def body : List Tmpl :=
  [.el true [⟨false, [], .func⟩], .iff 0 [.comp [] [.onMount [] .promise, .onDestroy] []] []]

/-- The page after `mount` (sec-mount). -/
def mounted : World := mount {} [] script body

/-- The page after the next flush (sec-flush). -/
def flushed : World := (flush 5 mounted).getD {}

/-- The page after a handler of the instance 0 has set its state to 0 and a flush has hidden the block.
    See sec-flush. -/
def hidden : World := (flush 5 (act flushed 0 [.write 0 0])).getD {}

/-- The page while the outro of the tree plays (sec-pauseeffect). -/
def leaving : World := unmount hidden 0 true

/-- The page after the end of this outro (sec-pauseeffect). -/
def finished : World := leaving.pass .finish

/-- The same tree unmounted before a flush. See sec-component-mount. -/
def dropped : World := unmount mounted 0 false

theorem ended {o : Option World} (h : o.isSome = true) : o = some (o.getD {}) := by
  cases o with
  | none => cases h
  | some w => rfl

theorem mounted_reach : Reach 5 mounted := .step (.mount [] script body) .refl rfl
theorem mounted_flush : stepW 5 mounted .flush = some flushed := ended (by decide +kernel)
theorem flushed_reach : Reach 5 flushed := .step .flush mounted_reach mounted_flush
theorem hidden_later : Later 5 flushed hidden :=
  .step .flush (.step (.act 0 [.write 0 0]) .refl rfl) (ended (o := flush 5 (act flushed 0 [.write 0 0])) (by decide +kernel))
theorem finished_later : Later 5 flushed finished :=
  .step .finish (.step (.unmount 0 true) hidden_later rfl) rfl
theorem dropped_unflushed : Unflushed 5 mounted dropped := .step (.unmount 0 false) .refl (by simp) rfl

/-- The nodes: 0 is the root instance, 1 the element, 2 the child. After `mount` all are in the document and
    nothing has run (`mount_defers`). -/
example : mounted.s.doc = [0, 2, 1] ∨ mounted.s.doc = [0, 1, 2] := by decide +kernel
example : runs mounted.s.log ⟨0, 1⟩ = 0 ∧ runs mounted.s.log ⟨1, 0⟩ = 0 ∧ runs mounted.s.log ⟨2, 0⟩ = 0 := by decide +kernel

/-- Whether statement `k.r` of the script of `k.n` is the given one. See sec-onmount. -/
def isStmt (w : World) (k : Key) (p : Stmt → Bool) : Bool :=
  match w.s.made[k.n]? with
  | some ⟨_, _, .inst _ ss⟩ => (ss[k.r]?).any p
  | _ => false

theorem isStmt_iff {w : World} {k : Key} {p : Stmt → Bool} (h : isStmt w k p = true) :
    ∃ m ps ss x, w.s.made[k.n]? = some m ∧ m.what = .inst ps ss ∧ ss[k.r]? = some x ∧ p x = true := by
  unfold isStmt at h
  split at h
  · rename_i ps ss hm
    cases hx : ss[k.r]? with
    | none => simp [hx] at h
    | some x => exact ⟨_, ps, ss, x, hm, rfl, hx, by simpa [hx] using h⟩
  · cases h

theorem isOnMount_of {w : World} {k : Key} {i v : Nat} {t : Ret} (h : isStmt w k (fun
    | .onMount [.read i', .write j' v'] t' => i' = i ∧ j' = i ∧ v' = v ∧ t' = t
    | _ => false) = true) : IsOnMount w k [.read i, .write i v] t := by
  obtain ⟨m, ps, ss, x, h1, h2, h3, h4⟩ := isStmt_iff h
  split at h4
  · simp only [decide_eq_true_eq] at h4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    exact ⟨m, ps, ss, h1, h2, h3⟩
  · cases h4

theorem isOnMount_nil {w : World} {k : Key} {t : Ret} (h : isStmt w k (fun
    | .onMount [] t' => t' = t
    | _ => false) = true) : IsOnMount w k [] t := by
  obtain ⟨m, ps, ss, x, h1, h2, h3, h4⟩ := isStmt_iff h
  split at h4
  · simp only [decide_eq_true_eq] at h4
    subst h4
    exact ⟨m, ps, ss, h1, h2, h3⟩
  · cases h4

theorem isOnDestroy_of {w : World} {k : Key} (h : isStmt w k (fun
    | .onDestroy => true
    | _ => false) = true) : IsOnDestroy w k := by
  obtain ⟨m, ps, ss, x, h1, h2, h3, h4⟩ := isStmt_iff h
  split at h4
  · exact ⟨m, ps, ss, h1, h2, h3⟩
  · cases h4

/-- The hypotheses of `onMount_runs`, `onMount_stays` and `onMount_cleanup`, for a returned function and for a
    promise. -/
example : IsOnMount flushed ⟨0, 1⟩ [.read 0, .write 0 5] .func ∧ 0 ∈ flushed.s.doc ∧ 0 ∉ flushed.leaving :=
  ⟨isOnMount_of (by decide +kernel), by decide +kernel, by decide +kernel⟩
example : IsOnMount flushed ⟨2, 0⟩ [] .promise ∧ 2 ∈ flushed.s.doc ∧ 2 ∉ flushed.leaving :=
  ⟨isOnMount_nil (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- The hypotheses of `onDestroy_once`. -/
example : IsOnDestroy flushed ⟨2, 1⟩ ∧ 2 ∈ flushed.s.doc ∧ 2 ∉ flushed.leaving :=
  ⟨isOnDestroy_of (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- The `onMount` callback has run once, although it has written the state that it reads, and the state changes
    again; the `$effect` with the same read runs again. -/
example : runs hidden.s.log ⟨0, 1⟩ = 1 ∧ runs hidden.s.log ⟨0, 3⟩ = 2 := by decide +kernel

/-- The block has destroyed the child: its `onDestroy` callback has been called and the function to which the
    promise of its `onMount` callback resolves has not. The root is still there. -/
example : 2 ∉ hidden.s.doc ∧ cleans hidden.s.log ⟨2, 1⟩ = 1 ∧ cleans hidden.s.log ⟨2, 0⟩ = 0 ∧ cleans hidden.s.log ⟨0, 1⟩ = 0 := by
  decide +kernel

/-- While the outro plays the root is in the document and its cleanup has not run; at its end it has, and it did
    not find the node (`called_after_removal`). -/
example : 0 ∈ leaving.s.doc ∧ 0 ∈ leaving.leaving ∧ cleans leaving.s.log ⟨0, 1⟩ = 0 := by decide +kernel
example : 0 ∉ finished.s.doc ∧ cleans finished.s.log ⟨0, 1⟩ = 1 ∧ cleans finished.s.log ⟨0, 2⟩ = 1 ∧
    Ev.clean ⟨0, 2⟩ false ∈ finished.s.log := by decide +kernel

/-- The hypotheses of `destroyed_before_flush`, `never_called` and `gone_forever`. -/
example : 0 ∈ mounted.s.doc ∧ 0 ∉ dropped.s.doc ∧ runs dropped.s.log ⟨0, 1⟩ = 0 ∧ cleans dropped.s.log ⟨0, 2⟩ = 0 := by decide +kernel

/-- Two instances of one component (component.instance.independent): a handler of the first changes its own
    variable only. -/
def two : World := mount {} [] [] [.comp [3] [.prop 0, .state 1] [], .comp [4] [.prop 0, .state 1] []]
example : (two.s.made[1]?).map Made.isInst = some true ∧ (two.s.made[2]?).map Made.isInst = some true ∧
    (two.s.made[1]?).map (·.env.vars) = some [0, 1] ∧ (two.s.made[2]?).map (·.env.vars) = some [2, 3] := by decide +kernel
example : let s := (act two 1 [.inc 0, .write 1 9]).s
    [s.val 0, s.val 1, s.val 2, s.val 3] = [4, 9, 4, 1] ∧ hist s.log 1 0 = [3, 4] ∧ hist s.log 2 0 = [4] := by decide +kernel

/-- A flush that does not end gives no page: a `$effect` that reads and changes a variable
    (batch.depth-exceeded). -/
example : (flush 20 (mount {} [] [.state 0, .effect [.inc 0] .undefined] [])).isNone = true := by decide +kernel

/-- The element 1 belongs to the instance 0, in no block (`nodes_together`); an instance with an element in a block
    owns it, but not directly. If only this element were left, the instance would still be partly in the
    document (`called_after_removal`), and without its element it would not be whole (`callback_in_document`). -/
def nested : World := mount {} [] [.state 1] [.el false [], .iff 0 [.el false []] []]
example : direct flushed.s.made 0 1 = true ∧ direct nested.s.made 0 1 = true ∧ owns nested.s.made 0 2 = true ∧
    direct nested.s.made 0 2 = false := by decide +kernel
example : ({ nested.s with doc := [2] } : St).partly 0 = true ∧ ({ nested.s with doc := [0, 2] } : St).whole 0 = false ∧
    ({ nested.s with doc := [0, 1] } : St).whole 0 = true := by decide +kernel

/-- The effect of the first instance is dirty after a handler of it, and not after one of the second instance
    (`reruns_own`). -/
def pair : World := (flush 5 (mount {} [] [] [.comp [] [.state 1, .effect [.read 0] .undefined] [], .comp [] [.state 1, .effect [.read 0] .undefined] []])).getD {}
example : (usersSL pair.roots).map (fun u => (u.key.n, u.env.inst)) = [(1, 1), (2, 2)] ∧
    (usersSL pair.roots).map (dirty (act pair 1 [.inc 0]).s) = [true, false] := by decide +kernel

end SvelteRender.Pkg15Components08.Examples
