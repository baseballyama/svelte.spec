/-
  Annex D.6 (SvelteRender), components: the client API around instances.

  * `createContext` (sec-createcontext): keys that no other call and no user value can produce,
    and the functions `get`, `set` and `has` (context.create.*).
  * The context and lifecycle functions without a current component context throw
    `lifecycle_outside_component` (context.outside, lifecycle.outside).
  * `mount`, `hydrate` and `unmount` on the children of the target (sec-mount, sec-unmount): where
    the content goes (component.mount.target, component.mount.anchor), that `unmount` leaves the
    target as it was (component.unmount.no-residue) and keeps the other nodes and the other
    mounted roots (component.unmount), and that a second `unmount` does nothing but warn
    (component.unmount.not-mounted).
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-components).
-/
import SvelteRender.ComponentsLaws

namespace SvelteRender.Comp

set_option linter.unusedSectionVars false

/-! ## createContext -/

/-- A context key (sec-createcontext): a value of user code, or the key of a `createContext` call
    (a new object, which is SameValueZero to no value that exists before the call). -/
inductive CKey (K : Type) where
  | user (k : K)
  | created (n : Nat)
deriving DecidableEq, Repr

/-- `createContext()` (sec-createcontext step 1): the key of the call number `next`, and the
    number of the next call. -/
def createContext {K : Type} (next : Nat) : CKey K × Nat := (.created next, next + 1)

/-- The keys of `n` calls of `createContext` from the call number `next` (sec-createcontext,
    context.create.key). -/
def createMany {K : Type} (next : Nat) : Nat → List (CKey K)
  | 0 => []
  | n + 1 => (createContext next).1 :: createMany (next + 1) n

variable {K V : Type} [DecidableEq K]

/-- `get()` of `createContext` (sec-createcontext step 2): `missing_context` when the key has
    not been set, the value otherwise. -/
def ctxGet (m : CMap (CKey K) V) (key : CKey K) : Except String V :=
  match cget key m with
  | some v => .ok v
  | none => .error "missing_context"

theorem createMany_mem {next n : Nat} {k : CKey K} (h : k ∈ createMany next n) :
    ∃ i, next ≤ i ∧ i < next + n ∧ k = .created i := by
  induction n generalizing next with
  | zero => simp [createMany] at h
  | succ n ih =>
    simp only [createMany, createContext, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨next, Nat.le_refl _, by omega, rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih h; exact ⟨i, by omega, by omega, h3⟩

/-- context.create.key: the keys of different `createContext` calls are different. -/
theorem createMany_nodup (next n : Nat) : (createMany (K := K) next n).Nodup := by
  induction n generalizing next with
  | zero => simp [createMany]
  | succ n ih =>
    simp only [createMany, createContext, List.nodup_cons]
    refine ⟨fun h => ?_, ih (next + 1)⟩
    obtain ⟨i, h1, _, h3⟩ := createMany_mem h
    cases h3; omega

/-- context.create: a key of `createContext` is no value of user code. This holds by the choice of
    the type `CKey` (a separate constructor encodes "a new object"), not by a property of the
    operations: it is a modelling assumption stated as a theorem. -/
theorem created_ne_user (n : Nat) (k : K) : (CKey.created n : CKey K) ≠ .user k := by
  intro h; cases h

/-- context.create.set, context.create.get: `set(v)` then `get()` gives `v`. -/
theorem ctxGet_set (m : CMap (CKey K) V) (key : CKey K) (v : V) :
    ctxGet (cset key v m) key = .ok v := by
  simp [ctxGet, cget_cset]

/-- context.create.key: setting the context of one key does not set the context of another. -/
theorem ctxGet_set_other (m : CMap (CKey K) V) (key key' : CKey K) (v : V) (h : key' ≠ key) :
    ctxGet (cset key' v m) key = ctxGet m key := by
  simp [ctxGet, cget_cset, h]

/-- context.create.missing, context.create.has: `get()` throws `missing_context` exactly when
    `has()` is false. -/
theorem ctxGet_missing (m : CMap (CKey K) V) (key : CKey K) :
    ctxGet m key = .error "missing_context" ↔ (cget key m).isSome = false := by
  unfold ctxGet
  cases cget key m <;> simp

/-! ## Outside a component -/

/-- GetContextMap and onMount without a current component context (sec-getcontextmap step 2,
    sec-onmount step 2): `none` is a null CurrentComponentContext(). -/
def withContext {α : Type} (ctx : Option (CMap K V)) (f : CMap K V → α) : Except String α :=
  match ctx with
  | none => .error "lifecycle_outside_component"
  | some m => .ok (f m)

/-- context.outside, lifecycle.outside: the context and lifecycle functions throw
    `lifecycle_outside_component` when no component context is current (an event handler, a timer
    callback, code after an `await`). A transcription that holds by `rfl`: the instance tree never
    calls `withContext`, since `stepStmt` runs only during an initialization, so these two
    requirements are not formalized beyond this restatement. -/
theorem outside_throws {α : Type} (f : CMap K V → α) :
    withContext (K := K) (V := V) none f = .error "lifecycle_outside_component" := rfl

/-! ## The target of mount -/

/-- A child node of the target: a node that was there (`old`), a node of the content of the
    mounted root `root`, or an auxiliary node that `mount` inserted for it (sec-mount step 2.a). -/
inductive TNode (α : Type) where
  | old (a : α)
  | content (root : Nat) (i : Nat)
  | aux (root : Nat)
deriving DecidableEq, Repr

/-- Whether a node belongs to the mounted root `root` (sec-mount step 2.a, sec-unmount step 5). -/
def TNode.of {α : Type} (root : Nat) : TNode α → Bool
  | .content r _ => r == root
  | .aux r => r == root
  | .old _ => false

/-- The nodes of the content of the root `root`, `n` of them (sec-mount step 2.d,
    component.mount.target). -/
def contentNodes {α : Type} (root n : Nat) : List (TNode α) := (List.range n).map (.content root)

/-- `mount` on the children of the target (sec-mount step 2.a and 2.d): without an anchor, the
    content and an auxiliary anchor node are appended (whether the auxiliary node exists is
    implementation-defined; the model has one); with the anchor at position `j`, the content is
    inserted before it. -/
def mountTarget {α : Type} (target : List (TNode α)) (root n : Nat) : Option Nat → List (TNode α)
  | none => target ++ contentNodes root n ++ [.aux root]
  | some j => target.take j ++ contentNodes root n ++ target.drop j

/-- DestroyEffect of the root effect on the target (sec-unmount step 5): the nodes of the root are
    removed, with the auxiliary node. -/
def unmountTarget {α : Type} (target : List (TNode α)) (root : Nat) : List (TNode α) :=
  target.filter (fun x => !x.of root)

theorem contentNodes_of {α : Type} (root n : Nat) :
    (contentNodes (α := α) root n).filter (fun x => !x.of root) = [] := by
  simp [contentNodes, List.filter_map, TNode.of, Function.comp_def]

/-- component.mount.target: without an anchor the content is appended after the existing nodes,
    which are kept. -/
theorem mount_appends {α : Type} (target : List (TNode α)) (root n : Nat) :
    mountTarget target root n none = target ++ (contentNodes root n ++ [.aux root]) := by
  simp [mountTarget]

/-- component.mount.anchor: with an anchor, the content is inserted immediately before it. -/
theorem mount_anchor {α : Type} (target : List (TNode α)) (root n j : Nat) (a : TNode α)
    (h : target[j]? = some a) :
    ∃ pre post, mountTarget target root n (some j) = pre ++ contentNodes root n ++ a :: post ∧
      target = pre ++ a :: post := by
  refine ⟨target.take j, target.drop (j + 1), ?_, ?_⟩
  · simp only [mountTarget]
    rw [List.drop_eq_getElem_cons (by
      rcases Nat.lt_or_ge j target.length with hj | hj
      · exact hj
      · rw [List.getElem?_eq_none hj] at h; cases h)]
    simp [List.getElem?_eq_some_iff.mp h |>.2]
  · have hj : j < target.length := by
      rcases Nat.lt_or_ge j target.length with hj | hj
      · exact hj
      · rw [List.getElem?_eq_none hj] at h; cases h
    have ha : target[j] = a := (List.getElem?_eq_some_iff.mp h).2
    calc target = target.take j ++ target.drop j := (List.take_append_drop j target).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hj, ha]

/-- component.unmount.no-residue, component.unmount: `unmount` after `mount` leaves the target
    with exactly the nodes it had, when they belong to no other mount of the same root. -/
theorem unmount_mount {α : Type} (target : List (TNode α)) (root n : Nat) (anchor : Option Nat)
    (h : ∀ x ∈ target, x.of root = false) :
    unmountTarget (mountTarget target root n anchor) root = target := by
  have hk : target.filter (fun x => !x.of root) = target :=
    List.filter_eq_self.mpr (fun x hx => by simp [h x hx])
  cases anchor with
  | none =>
    simp only [mountTarget, unmountTarget, List.filter_append, hk, contentNodes_of]
    simp [TNode.of]
  | some j =>
    simp only [mountTarget, unmountTarget, List.filter_append, contentNodes_of, List.append_nil]
    rw [← List.filter_append, List.take_append_drop, hk]

/-- component.unmount: unmounting one root keeps the nodes of the other mounted roots. -/
theorem unmount_keeps_other {α : Type} (target : List (TNode α)) (root root' : Nat)
    (h : root ≠ root') (x : TNode α) (hx : x ∈ target) (hof : x.of root' = true) :
    x ∈ unmountTarget target root := by
  simp only [unmountTarget, List.mem_filter]
  refine ⟨hx, ?_⟩
  cases x with
  | old a => simp [TNode.of] at hof
  | content r i =>
    simp [TNode.of] at hof ⊢; subst hof; exact fun e => h e.symm
  | aux r =>
    simp [TNode.of] at hof ⊢; subst hof; exact fun e => h e.symm

/-! ## The registry of mounted roots -/

/-- The result of `unmount` (sec-unmount): whether it destroyed a root, and whether it warned
    `lifecycle_double_unmount` (development mode). The promise is resolved in both cases. -/
structure UnmountResult where
  destroyed : Bool
  warned : Bool
deriving DecidableEq, Repr

/-- `unmount(exports)` on the set of the exports of the mounted roots (sec-unmount steps 1 and 2). -/
def unmountReg (mounted : List Nat) (x : Nat) : List Nat × UnmountResult :=
  if x ∈ mounted then (mounted.filter (· != x), ⟨true, false⟩) else (mounted, ⟨false, true⟩)

/-- component.unmount.not-mounted: a second `unmount` of the same exports destroys nothing and
    warns. -/
theorem unmount_twice (mounted : List Nat) (x : Nat) :
    (unmountReg (unmountReg mounted x).1 x).2 = ⟨false, true⟩ := by
  unfold unmountReg
  split
  · simp
  · simp_all

end SvelteRender.Comp
