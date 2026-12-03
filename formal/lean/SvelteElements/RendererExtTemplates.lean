/-
  Annex D.12 (SvelteElements): programs of the implementation for templates with event
  attributes, their destruction, and boundaries that catch renderer errors
  (sec-annex-d-elements-rext).

  `mountList` is a program that mounts a template of text and elements with attributes and event
  attributes into a parent: each node is created, its attributes are set, a listener is added for
  each event attribute (renderer.event.listener), its children are mounted, and it is inserted
  into the parent. `unmountProg` is the destruction of the content: it removes the top-level
  nodes (renderer.mount.unmount) and makes no other call (renderer.event.no-remove-on-destroy:
  "an element and its listeners are discarded together"). The exact sequence of calls is
  implementation-defined (sec-renderer-objects, last paragraph); these programs are one
  admissible sequence, and the theorems hold for every renderer that satisfies the contract.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-rext).
-/
import SvelteElements.RendererExtProofs

namespace SvelteElements.Ext

open SvelteElements

set_option linter.unusedSectionVars false

/-! ## Templates and their programs -/

/-- A template of renderer content (sec-custom-renderer-nodes, sec-custom-renderer-events): a
    text, or an element with its name, its attributes with their values, its event attributes
    (type, `capture`, listener) and its children. -/
inductive TNode (V : Type) where
  | text (s : String)
  | elem (name : String) (attrs : List (String × V)) (events : List (String × Bool × Nat))
      (children : List (TNode V))

/-- `setAttribute` for each attribute of an element, in order (sec-custom-renderer-attributes,
    renderer.attr.value-as-is). -/
def attrsProg {V E : Type} (x : Nat) : List (String × V) → XProg V E → XProg V E
  | [], next => next
  | (k, v) :: as, next => .setAttribute x k v (attrsProg x as next)

/-- `addEventListener` once for each event attribute of an element (renderer.event.listener,
    renderer.event.capture). -/
def evsProg {V E : Type} (x : Nat) : List (String × Bool × Nat) → XProg V E → XProg V E
  | [], next => next
  | (t, c, l) :: es, next => .addListener x t c l (evsProg x es next)

mutual
/-- The program that mounts a node of a template at the end of the parent `p`, when `len`
    variables are bound; the continuation receives the number of variables bound after it
    (sec-custom-renderer-nodes, renderer.mount.target, renderer.event.listener). -/
def mountNode {V E : Type} (p : Nat) : TNode V → Nat → (Nat → XProg V E) → XProg V E
  | .text s, len, k => .create (.text s) (.insert p len none (k (len + 1)))
  | .elem name as evs cs, len, k =>
    .create (.element name)
      (attrsProg len as (evsProg len evs
        (mountList len cs (len + 1) (fun len' => .insert p len none (k len')))))

/-- The program that mounts the nodes of a template, in order, at the end of the parent `p`
    (sec-custom-renderer-nodes, renderer.mount.target). -/
def mountList {V E : Type} (p : Nat) : List (TNode V) → Nat → (Nat → XProg V E) → XProg V E
  | [], len, k => k len
  | t :: ts, len, k => mountNode p t len (fun len' => mountList p ts len' k)
end

/-- The destruction of mounted content (sec-unmount, renderer.mount.unmount,
    renderer.event.no-remove-on-destroy): `remove` for each top-level node, and no other call. -/
def unmountProg {V E : Type} : List Nat → XProg V E
  | [] => .done
  | r :: rs => .remove r (unmountProg rs)

/-- The listener calls that a program can make, as a list of `(add, element variable, type,
    capture, listener)` (sec-annex-d-elements-rext): those of the straight-line part, of both
    branches of a connection (the true branch first), and of the body and the continuation of a
    boundary (its handler is not followed). It stops at the first read (`getNodeType` …
    `getParent`), whose continuation depends on the value read, and at `raise`; so it lists every
    call only for programs without reads, such as `mountNode`, `mountList` and `unmountProg`. -/
def listenerCalls {V E : Type} : XProg V E → List (Bool × Nat × String × Bool × Nat)
  | .addListener x t c l next => (true, x, t, c, l) :: listenerCalls next
  | .removeListener x t c l next => (false, x, t, c, l) :: listenerCalls next
  | .create _ next => listenerCalls next
  | .setText _ _ next => listenerCalls next
  | .setAttribute _ _ _ next => listenerCalls next
  | .removeAttribute _ _ next => listenerCalls next
  | .insert _ _ _ next => listenerCalls next
  | .remove _ next => listenerCalls next
  | .boundary body _ next => listenerCalls body ++ listenerCalls next
  | .connect _ _ next => listenerCalls (next true) ++ listenerCalls (next false)
  | _ => []

/-! ## Destruction keeps the listeners -/

section destroy
variable {N V S E : Type} [DecidableEq N]

theorem unmount_listenerCalls (rs : List Nat) : listenerCalls (unmountProg rs : XProg V E) = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [unmountProg, listenerCalls, ih]

theorem unmount_env_tr (R : XRenderer V S N E) (ko : S → N → Kind V) :
    ∀ (rs : List Nat) (s : S) (env : List N),
      (execX R ko (unmountProg rs) s env).env = env ∧ (execX R ko (unmountProg rs) s env).tr = []
  | [], s, env => ⟨rfl, rfl⟩
  | r :: rs, s, env => by
    simp only [unmountProg, execX]
    cases env[r]? with
    | none => exact ⟨rfl, rfl⟩
    | some n => exact unmount_env_tr R ko rs _ env

theorem unmountRef_lis :
    ∀ (rs : List Nat) (B : XRef V) (len : Nat) (τ : List (Out V E)) (B' : XRef V) (len' : Nat)
      (e : Option E) (τ' : List (Out V E)),
      execRefX (unmountProg rs) B len τ = some (B', len', e, τ') → B'.2 = B.2 ∧ len' = len
  | [], B, len, τ, B', len', e, τ', h => by
    simp only [unmountProg, execRefX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _, _⟩ := h
    exact ⟨rfl, rfl⟩
  | r :: rs, B, len, τ, B', len', e, τ', h => by
    simp only [unmountProg, execRefX] at h
    split at h
    · exact unmountRef_lis rs (B.1.remove r, B.2) len τ B' len' e τ' h
    · exact absurd h (by simp)

/-- **Destruction does not remove listeners** (renderer.event.no-remove-on-destroy,
    renderer.mount.unmount; sec-annex-d-elements-rext): for every renderer that satisfies the
    contract, the destruction program `unmountProg`, whose removals are valid, makes no listener
    call (no outcome is recorded and `unmountProg` has no listener call), binds no variable, and
    leaves the registered listeners exactly as they were: the listeners of the removed elements
    stay with them. The requirement constrains the calls of the implementation; `unmountProg` is
    the model's destruction program, which has no listener call by definition, so the theorem
    shows only that such a destruction is consistent with the contract (`remove_lis`), not that
    the implementation makes no such call. -/
theorem unmount_keeps_listeners (R : XRenderer V S N E) (L : XLawful R) (rs : List Nat) (s : S)
    (env : List N) (B : XRef V) (hs : L.inv s) (hc : XCorr env (L.abs s) (L.labs s) B)
    (B' : XRef V) (len' : Nat) (e : Option E)
    (h : execRefX (unmountProg rs) B env.length [] = some (B', len', e, [])) :
    listenerCalls (unmountProg rs : XProg V E) = [] ∧
      (execX R (koOf L) (unmountProg rs) s env).tr = [] ∧
      (execX R (koOf L) (unmountProg rs) s env).env = env ∧
      L.labs (execX R (koOf L) (unmountProg rs) s env).st = L.labs s := by
  obtain ⟨henv, htr⟩ := unmount_env_tr R (koOf L) rs s env
  have h' : execRefX (unmountProg rs) B env.length
      ((execX R (koOf L) (unmountProg rs) s env).tr ++ []) = some (B', len', e, []) := by
    rw [htr]; exact h
  obtain ⟨_, _, _, hc', _⟩ := x_exec_corr R L (unmountProg rs) s env B [] B' len' e [] hs hc h'
  obtain ⟨hB, _⟩ := unmountRef_lis rs B env.length [] B' len' e [] h
  have hl := hc'.lis
  rw [henv, hB] at hl
  exact ⟨unmount_listenerCalls rs, htr, henv, lrel_reg_unique _ _ _ hl hc.lis⟩

end destroy

/-! ## Mounting adds one listener per event attribute -/

theorem evsProg_calls {V E : Type} (x : Nat) :
    ∀ (es : List (String × Bool × Nat)) (next : XProg V E),
      listenerCalls (evsProg x es next) = es.map (fun e => (true, x, e.1, e.2.1, e.2.2)) ++
        listenerCalls next
  | [], _ => rfl
  | (t, c, l) :: es, next => by
    simp only [evsProg, listenerCalls, List.map_cons, List.cons_append, evsProg_calls x es next]

theorem attrsProg_calls {V E : Type} (x : Nat) :
    ∀ (as : List (String × V)) (next : XProg V E),
      listenerCalls (attrsProg x as next) = listenerCalls next
  | [], _ => rfl
  | (_, _) :: as, next => by simp only [attrsProg, listenerCalls, attrsProg_calls x as next]

/-- **One listener per event attribute, never removed** (renderer.event.listener,
    renderer.event.capture, renderer.event.no-remove-on-destroy; sec-annex-d-elements-rext): the
    program `mountNode` of an element with event attributes, followed by `unmountProg`, adds
    exactly one listener per event attribute, on the element, with its type and option, and
    removes none. Both programs are the model's admissible sequence, not derived from the
    compiler, so this checks that the sequence is one the requirements allow. -/
theorem mount_unmount_calls {V E : Type} (p len : Nat) (name : String) (as : List (String × V))
    (evs : List (String × Bool × Nat)) :
    listenerCalls (mountNode p (.elem name as evs []) len (fun _ => unmountProg [len]) : XProg V E) =
      evs.map (fun e => (true, len, e.1, e.2.1, e.2.2)) := by
  simp [mountNode, mountList, listenerCalls, attrsProg_calls, evsProg_calls, unmountProg]

/-! ## Boundaries catch renderer errors -/

section boundary
variable {N V S E : Type} [DecidableEq N]

/-- **A boundary catches an exception of a connection, and no node is inserted**
    (renderer.cross.connection-error, renderer.cross.boundary, renderer.construct.boundary;
    sec-annex-d-elements-rext): when `embed` or `host` throws inside a boundary, the handler of the
    boundary runs with that exception, from the state before the call (no node of the crossing is
    created or inserted), and the outcome is recorded. This holds by the definition of `execX`;
    what it adds is that the same holds for every lawful renderer that throws there, by
    `x_exec_corr`. -/
theorem boundary_catches_connect (R : XRenderer V S N E) (ko : S → N → Kind V) (pa : Option Nat)
    (a : Nat) (k : Bool → XProg V E) (hd : E → Nat → XProg V E) (next : XProg V E) (s : S)
    (env : List N) (na : N) (npa : Option N) (e : E) (ha : env[a]? = some na)
    (hp : optNode env pa = some npa) (hc : R.connect npa na s = .error e)
    (hok : (execX R ko (hd e env.length) s env).stop = none) :
    execX R ko (.boundary (.connect pa a k) hd next) s env =
      { execX R ko next (execX R ko (hd e env.length) s env).st
          (execX R ko (hd e env.length) s env).env with
        tr := .err e :: (execX R ko (hd e env.length) s env).tr ++
          (execX R ko next (execX R ko (hd e env.length) s env).st
            (execX R ko (hd e env.length) s env).env).tr } := by
  simp only [execX, ha, hp, hc, hok, List.singleton_append]

end boundary

end SvelteElements.Ext
