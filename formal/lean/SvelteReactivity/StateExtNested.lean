/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the defect of step 4.a of StateProxyGet
  (sec-stateproxyget) as a theorem about the dependencies of a reaction.

  `pgetSpec` is StateProxyGet as the specification wrote it before the correction of step 4.a
  (state.proxy.get-deep-tracked): the CreateStateProxy of step 4.a is
  evaluated by the running reaction, so in non-async mode step 3 of CreateSource
  (sec-createsource) makes the sources of the nested proxy owned by that reaction, and Get of an
  owned source records nothing (sec-reactivity-owned-sources). `pget` is the model, which
  evaluates it as if by the reaction in which the proxy was created (`initial`), as the reference
  implementation does (`with_parent` in `internal/client/proxy.js`). `nested_length_spec` compares
  the two on `p.a.length` read by a reaction that did not create `p`, when `a` is a writable data
  property of the target whose value is an array: as written, the reaction records only the source
  of `a`, not the `length` of the nested proxy, so (Theorem D, `react_run_deps`, and Theorem E'',
  `propagation_exact`) `p.a.push(4)` does not re-run it; with the correction it also records the
  `length`, so (Theorem W, `top_write_schedules`) it does.

  Clause references: sec-stateproxyget, sec-createstateproxy, sec-createsource,
  sec-createpropertysource, sec-reactivity-owned-sources, sec-get.
-/
import SvelteReactivity.StateExtWrite

namespace SvelteReactivity.StateExt

open SvelteReactivity
open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] (E : Env P)

/-- The initial value of a property source as step 4.a of sec-stateproxyget wrote it before its correction:
  CreateStateProxy(Get(target, key)) evaluated by the running reaction (`proxify`). -/
def initialSpec (t : XJ P) (k : PKey) (has : Bool) : M P (SV P) :=
  if has then do
    let x ← tGet E t k t
    let x ← proxify E x
    pure (.js x)
  else pure .missing

/-- StateProxyGet(P, key, receiver) as sec-stateproxyget wrote it before the correction of step 4.a
  (step 4.a with `initialSpec`);
  otherwise the same as `pget`. -/
def pgetSpec (i : Nat) (k : PKey) : M P (XJ P) := fun h =>
  match prxAt h i with
  | none => M.pure .undef h
  | some r =>
    let ex := tHas E h.objs r.target k
    match srcOf r.sources k with
    | some s => M.bind (getS s) (fun v => M.pure (decode v)) h
    | none =>
      if !ex || tracked E h.objs r.target k then
        M.bind (initialSpec E r.target k ex) (fun init =>
          M.bind (createProp i k init) (fun s =>
            M.bind (getS s) (fun v => M.pure (decode v)))) h
      else tGet E r.target k (.prx i) h

theorem initOf_append_skip (l1 l2 : List (Nat × SV P)) (n : Nat) (h : ∀ q ∈ l1, q.1 ≠ n) :
    M.initOf (l1 ++ l2) n = M.initOf l2 n := by
  induction l1 with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨m, w⟩ := a
    have hm : m ≠ n := h (m, w) (by simp)
    simp only [List.cons_append, M.initOf, hm, ↓reduceIte]
    exact ih (fun q hq => h q (by simp [hq]))

/-- **The defect of step 4.a of sec-stateproxyget, on the dependencies of a reaction.** A reaction
  (`h.rx` is a reaction, outside `untrack`) that did not create the proxy `p` (numbered `i`) reads
  `p.a.length` for the first time, where `a` is an own writable data property of the target whose
  value is an array outside the runtime, from a fresh memory. As the specification was written before
  the correction (`pgetSpec`), the run reads with Get only the new source of `a` (`nsrc + 2`, after the
  [[Version]] and `length` of the nested proxy): the `length` of the nested proxy is an owned source
  of the reaction, read without a dependency. With the correction, which the model follows (`pget`), it reads
  the source of `a` and then the `length` of the nested proxy (`nsrc + 1`). -/
theorem nested_length_spec (hT : TLaws E.T) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)
    (h : H P) (i : Nat) (r : PR P) (a : PKey) (b : Nat) (en c : Bool) (rk : RK) (hf : Fresh h σ)
    (hrx : h.rx = some rk) (hu : h.untrack = false) (hr : prxAt h i = some r)
    (hs : srcOf r.sources a = none) (hd : tGop E h.objs r.target a = some (.data (.ext b) true en c))
    (hkind : E.T.kind b = .array) (hb : r.born ≠ h.run) :
    Prg.Act.tracked ((M.bind (pgetSpec E i a) (fun x => vGet E x PKey.length) h).exec eq σ).2.1 =
      [h.nsrc + 2] ∧
    Prg.Act.tracked ((M.bind (pget E i a) (fun x => vGet E x PKey.length) h).exec eq σ).2.1 =
      [h.nsrc + 2, h.nsrc + 1] := by
  have hx : tHas E h.objs r.target a = true := tHas_of_gop E hT h r.target a _ hd
  have htr : tracked E h.objs r.target a = true := by simp [tracked, hd]
  have hr' : h.prx[i]? = some r := hr
  have hi : i < h.prx.length := lt_of_getElem?_some hr'
  have hji : h.prx.length ≠ i := Nat.ne_of_gt hi
  have hσ : σ (h.nsrc + 2) = .unset := hf.unset _ (by omega)
  have hσ1 : σ (h.nsrc + 1) = .unset := hf.unset _ (by omega)
  have hin : ∀ q ∈ h.inits, q.1 ≠ h.nsrc + 2 := fun q hq => by have := hf.inits q hq; omega
  have ho2 : h.nsrc + 2 ∉ h.owned := fun hm => by have := hf.owned _ hm; omega
  have ho1 : h.nsrc + 1 ∉ h.owned := fun hm => by have := hf.owned _ hm; omega
  have hob : ownAs h r.born = false := by simp [ownAs, hb]
  have hnot : isStateProxy E (XJ.ext b : XJ P) = false := by simp [isStateProxy, hkind]
  have hn1 : ¬ (h.nsrc + 1 + 1 = h.nsrc) := by omega
  have hn2 : ¬ (h.nsrc + 1 + 1 = h.nsrc + 1) := by omega
  have hn3 : ¬ (h.nsrc + 1 = h.nsrc) := by omega
  constructor
  · simp [hn1, hn2, hn3, pgetSpec, hr, hs, hx, htr, initialSpec, tGet, hd, proxify, proxifyO, hnot, kindOf, hkind,
      mkProxyO, inReaction, hrx, createProp, prxAt, hr', List.getElem?_append_left hi, ownAs, hb,
      pure, bind, M.bind, M.newSrc, M.getH, M.setH, M.pure, Prg.bind, addSource, getS, hu, ho2, Prg.exec,
      Prg.Act.tracked, M.resolve, hσ, initOf_append_skip _ _ _ hin, M.initOf, decode, vGet, proxyOf,
      pget, lset_getElem?_ne _ _ _ _ hji, srcOf, PKey.length]
  · simp [hn1, hn2, hn3, pget, hr, hs, hx, htr, initial, tGet, hd, proxifyO, hnot, kindOf, hkind, hob,
      mkProxyO, createProp, prxAt, hr', List.getElem?_append_left hi, ownAs, hb,
      pure, bind, M.bind, M.newSrc, M.getH, M.setH, M.pure, Prg.bind, addSource, getS, hu, ho2, ho1, Prg.exec,
      Prg.Act.tracked, M.resolve, hσ, initOf_append_skip _ _ _ hin, M.initOf, decode, vGet, proxyOf,
      lset_getElem?_ne _ _ _ _ hji, srcOf, PKey.length]

end SvelteReactivity.StateExt
