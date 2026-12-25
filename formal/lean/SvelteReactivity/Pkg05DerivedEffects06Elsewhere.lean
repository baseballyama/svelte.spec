/-
  Annex D.1, package 05-derived-effects-06: no operation of a state proxy writes the source of a
  state variable (req effect.deps.granularity, second sentence), whatever the key and the value
  assigned: an array index or `length`, a new key, a deleted key, an object that becomes a proxy.

  `Away x m`: from every memory in which the source `x` exists and belongs to no proxy, every run
  of the operation `m` writes other sources only, and keeps the memory so. It is a property of the
  operations of `StateExtProxy.lean`, composed as they are. With `writes_elsewhere` it gives
  `variable_any_write` and `variable_any_delete`.

  Clause references: sec-stateproxyset, sec-stateproxydelete, sec-createstateproxy,
  sec-createpropertysource, sec-createsource, sec-state-variables, sec-markreactions.
-/
import SvelteReactivity.Pkg05DerivedEffects06Granularity
import SvelteReactivity.StateExtFresh

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-- The source `x` exists and is not a source of a proxy (sec-state-proxy-records). -/
def Out (x : Nat) (h : H P) : Prop := x < h.nsrc ∧ x ∉ allSrcs h.prx

/-- Every run of `m` from a memory with `Out x` writes no source `x`, ends with `Out x`, and a
  normal result satisfies `R`. -/
def AwayR {α : Type} (x : Nat) (R : α → Prop) (m : M P α) : Prop :=
  ∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P), Out x h →
    Out x ((m h).exec eq σ).1.mem ∧ x ∉ Prg.Act.written ((m h).exec eq σ).2.1 ∧
    ∀ a h', ((m h).exec eq σ).1 = .ok a h' → R a

/-- `AwayR` without a condition on the result. -/
def Away {α : Type} (x : Nat) (m : M P α) : Prop := AwayR x (fun _ => True) m

theorem acts_written_append {S : Type} : ∀ (l l' : List (Prg.Act S)),
    Prg.Act.written (l ++ l') = Prg.Act.written l ++ Prg.Act.written l'
  | [], _ => rfl
  | .get _ :: l, l' => acts_written_append l l'
  | .peek _ :: l, l' => acts_written_append l l'
  | .set s _ :: l, l' => by
    simp only [List.cons_append, Prg.Act.written]
    rw [acts_written_append l l']

namespace AwayR

variable {x : Nat}

theorem weaken {α : Type} {R : α → Prop} {m : M P α} (h : AwayR x R m) : Away x m :=
  fun eq σ h' ho => ⟨(h eq σ h' ho).1, (h eq σ h' ho).2.1, fun _ _ _ => trivial⟩

theorem pure {α : Type} {R : α → Prop} {a : α} (ha : R a) : AwayR x R (M.pure a : M P α) :=
  fun _ _ _ ho => ⟨ho, by simp [M.pure, Prg.exec, Prg.Act.written], fun b h' e => by
    simp only [M.pure, Prg.exec, Res.ok.injEq] at e; exact e.1 ▸ ha⟩

theorem throw {α : Type} {R : α → Prop} (e : Err) : AwayR x R (M.throw e : M P α) :=
  fun _ _ _ ho => ⟨ho, by simp [M.throw, Prg.exec, Prg.Act.written], fun b h' e => by
    simp [M.throw, Prg.exec] at e⟩

theorem getH : Away x (M.getH : M P (H P)) :=
  fun _ _ _ ho => ⟨ho, by simp [M.getH, Prg.exec, Prg.Act.written], fun _ _ _ => trivial⟩

theorem peekS (s : Nat) : Away x (M.peekS s : M P (SV P)) :=
  fun _ _ _ ho => ⟨ho, by simp [M.peekS, Prg.exec, Prg.Act.written], fun _ _ _ => trivial⟩

theorem setS {s : Nat} (hs : s ≠ x) (v : SV P) : Away x (M.setS s v : M P Unit) := by
  intro eq σ h ho
  simp only [M.setS, Prg.exec]
  split
  · exact ⟨ho, by simp [Prg.exec, Prg.Act.written, Ne.symm hs], fun _ _ _ => trivial⟩
  · exact ⟨ho, by simp [Prg.exec, Prg.Act.written], fun _ _ _ => trivial⟩

/-- CreateSource gives a source that did not exist (sec-createsource). -/
theorem newSrc (v : SV P) (own : Bool) : AwayR x (fun s => s ≠ x) (M.newSrc v own : M P Nat) := by
  intro eq σ h ho
  simp only [M.newSrc, Prg.exec, Res.mem]
  refine ⟨⟨Nat.lt_succ_of_lt ho.1, ho.2⟩, by simp [Prg.Act.written], fun a h' e => ?_⟩
  simp only [Res.ok.injEq] at e
  have := ho.1
  omega

theorem bind {α β : Type} {R : α → Prop} {T : β → Prop} {m : M P α} {f : α → M P β} (hm : AwayR x R m)
    (hf : ∀ a, R a → AwayR x T (f a)) : AwayR x T (M.bind m f) := by
  intro eq σ h ho
  have h1 := hm eq σ h ho
  unfold M.bind
  rw [Prg.exec_bind]
  revert h1
  generalize (m h).exec eq σ = r
  obtain ⟨res, acts, σ1⟩ := r
  intro h1
  cases res with
  | ok a h' =>
    obtain ⟨p1, p2, p3⟩ := hf a (h1.2.2 a h' rfl) eq σ1 h' h1.1
    refine ⟨p1, ?_, p3⟩
    simp only [acts_written_append, List.mem_append, not_or]
    exact ⟨h1.2.1, p2⟩
  | err e h' =>
    refine ⟨h1.1, ?_, fun a h'' e => by simp [Prg.exec] at e⟩
    simp only [acts_written_append, List.mem_append, not_or]
    exact ⟨h1.2.1, by simp [Prg.exec, Prg.Act.written]⟩

end AwayR

section ops
variable {x : Nat} {E : Env P}

theorem out_src {h : H P} (ho : Out x h) {i : Nat} {r : PR P} (hr : prxAt h i = some r) :
    r.version ≠ x ∧ ∀ k s, srcOf r.sources k = some s → s ≠ x := by
  have hm := allSrcs_mem (show h.prx[i]? = some r from hr)
  exact ⟨fun h => ho.2 (h ▸ hm.1), fun k s hs h => ho.2 (h ▸ hm.2 _ (srcOf_mem _ _ _ hs))⟩

theorem away_createProp (i : Nat) (k : PKey) (v : SV P) : AwayR x (fun s => s ≠ x) (createProp i k v : M P Nat) := by
  intro eq σ h ho
  unfold createProp
  refine AwayR.bind (AwayR.newSrc v _) (fun s hs => ?_) eq σ h ho
  refine AwayR.bind (R := fun _ => True) (fun eq σ h ho => ?_) (fun _ _ => AwayR.pure hs)
  rw [addSource_eq]
  refine ⟨?_, by simp [Prg.exec, Prg.Act.written], fun _ _ _ => trivial⟩
  simp only [Prg.exec, Res.mem, addSrcH]
  split
  · rename_i r hr
    refine ⟨ho.1, fun hm => ?_⟩
    rcases List.mem_append.mp ((allSrcs_lset_perm h.prx i r k s hr).mem_iff.mp hm) with hm | hm
    · exact ho.2 hm
    · simp at hm; exact hs hm.symm
  · exact ho

theorem away_checkMutation (s : Nat) : Away x (checkMutation s : M P Unit) := by
  intro eq σ h ho
  unfold checkMutation
  split <;> (try split) <;> (try split) <;>
    exact ⟨ho, by simp [Prg.exec, Prg.Act.written], fun _ _ _ => trivial⟩

/-- Steps 6 and 7 of CreateStateProxy (sec-createstateproxy): the sources of the new proxy are new. -/
theorem away_mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : Away x (mkProxyO E own t arr) := by
  simp only [mkProxyO, M.bind_eq]
  refine AwayR.bind AwayR.getH (fun _ _ => AwayR.bind (AwayR.newSrc (P := P) _ _) (fun ver hver => ?_))
  have last : ∀ srcs : List (PKey × Nat), x ∉ srcs.map (·.2) → Away x (M.bind M.getH (fun h =>
      M.bind (M.setH { h with prx := h.prx ++ [⟨t, srcs, ver, arr, if own then h.run else 0⟩] })
        (fun _ => Pure.pure (XJ.prx h.prx.length))) : M P (XJ P)) := by
    intro srcs hs eq σ h ho
    refine ⟨⟨ho.1, ?_⟩, by simp [M.bind, M.getH, M.setH, Prg.exec, Prg.Act.written, Pure.pure, M.pure], fun _ _ _ => trivial⟩
    show x ∉ allSrcs (h.prx ++ [_])
    rw [allSrcs_append]
    simp only [allSrcs, List.append_nil, List.mem_append, List.mem_cons, not_or]
    exact ⟨ho.2, Ne.symm hver, hs⟩
  split
  · exact AwayR.bind (AwayR.newSrc _ _) (fun ls hls => last _ (by simpa using Ne.symm hls))
  · exact last _ (by simp)

theorem away_proxify (v : XJ P) : Away x (proxify E v) := by
  intro eq σ h ho
  unfold proxify proxifyO
  split
  · exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho
  · split
    · exact away_mkProxyO _ _ _ eq σ h ho
    · exact away_mkProxyO _ _ _ eq σ h ho
    · exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho

theorem away_bumpVersion {r : PR P} (h : r.version ≠ x) : Away x (bumpVersion r : M P Unit) := by
  unfold bumpVersion
  exact AwayR.bind (AwayR.peekS _) (fun _ _ => AwayR.setS h _)

theorem away_extendLen {r : PR P} (h : ∀ k s, srcOf r.sources k = some s → s ≠ x) (k : PKey) :
    Away x (extendLen E r k) := by
  unfold extendLen
  split
  · rename_i hl
    split
    · refine AwayR.bind (AwayR.peekS _) (fun _ _ => ?_)
      split
      · exact AwayR.setS (h _ _ hl) _
      · exact AwayR.pure trivial
    · exact AwayR.pure trivial
  · exact AwayR.pure trivial

/-- The user functions of the program (setters, ToPrimitive of an object) do not assign the variable
  `x`: a hypothesis about the program (sec-stateproxyset). -/
structure EnvAway (E : Env P) (x : Nat) : Prop where
  fns : ∀ f t args, Away x (E.fns f t args)
  toPrim : ∀ v, Away x (E.toPrim v)

variable (hE : EnvAway E x)
include hE

theorem away_toLen (v : XJ P) : Away x (toLen E v) := by
  unfold toLen
  split
  · split
    · exact AwayR.pure trivial
    · exact AwayR.throw _
  · exact AwayR.throw _
  · refine AwayR.bind (hE.toPrim v) (fun _ _ => AwayR.bind (hE.toPrim v) (fun _ _ => ?_))
    split
    · exact AwayR.pure trivial
    · exact AwayR.throw _

omit hE in
theorem away_truncOne (i n : Nat) : Away x (truncOne E i n) := by
  intro eq σ h ho
  unfold truncOne
  split
  · exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho
  · rename_i r hr
    split
    · rename_i s hs
      exact AwayR.bind (AwayR.peekS s) (fun _ _ => AwayR.bind (AwayR.setS ((out_src ho hr).2 _ _ hs) _)
        (fun _ _ => AwayR.pure trivial)) eq σ h ho
    · split
      · exact AwayR.bind (away_createProp _ _ _) (fun _ _ => AwayR.pure trivial) eq σ h ho
      · exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho

omit hE in
theorem away_truncate (i : Nat) : ∀ ns : List Nat, Away x (truncate E i ns)
  | [] => AwayR.pure trivial
  | n :: ns => by
    unfold truncate
    exact AwayR.bind (away_truncOne i n) (fun _ _ => AwayR.bind (away_truncate i ns) (fun _ _ => AwayR.pure trivial))

theorem away_psetTail (i : Nat) {r : PR P} (hr : ∀ k s, srcOf r.sources k = some s → s ≠ x) (k : PKey)
    (v : XJ P) (has0 : Bool) : Away x (psetTail E i r k v has0) := by
  unfold psetTail
  have last : ∀ b : Bool, Away x (if b = true then (do
      let h ← M.getH
      match prxAt h i with
      | some r' => do extendLen E r' k; bumpVersion r'
      | none => Pure.pure ()) else Pure.pure () : M P Unit) := by
    intro b
    split
    · intro eq σ h ho
      simp only [M.bind_eq, M.bind, M.getH, Prg.bind]
      cases hr' : prxAt h i with
      | some r' =>
        exact AwayR.bind (away_extendLen (out_src ho hr').2 k)
          (fun _ _ => away_bumpVersion (out_src ho hr').1) eq σ h ho
      | none => exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho
    · exact AwayR.pure trivial
  have rest : ∀ has : Bool, Away x (do
      let h ← M.getH
      match tGop E h.objs r.target k with
      | some (.acc _ (some f) _ _) => do
        let _ ← E.fns f (.prx i) [v]
        if (!has) = true then (do
          let h ← M.getH
          match prxAt h i with
          | some r' => do extendLen E r' k; bumpVersion r'
          | none => Pure.pure ()) else Pure.pure ()
      | _ => if (!has) = true then (do
          let h ← M.getH
          match prxAt h i with
          | some r' => do extendLen E r' k; bumpVersion r'
          | none => Pure.pure ()) else Pure.pure () : M P Unit) := by
    intro has
    refine AwayR.bind AwayR.getH (fun h1 _ => ?_)
    split
    · exact AwayR.bind (hE.fns _ _ _) (fun _ _ => last _)
    · exact last _
  dsimp only
  split
  · refine AwayR.bind AwayR.getH (fun h1 _ => ?_)
    split
    · exact AwayR.bind (away_createProp _ _ _) (fun s hs => AwayR.bind (away_proxify v)
        (fun _ _ => AwayR.bind (AwayR.setS hs _) (fun _ _ => rest has0)))
    · exact rest has0
  · rename_i s hs
    exact AwayR.bind (AwayR.peekS s) (fun _ _ => AwayR.bind (away_proxify v)
      (fun _ _ => AwayR.bind (AwayR.setS (hr _ _ hs) _) (fun _ _ => rest _)))

/-- StateProxySet (sec-stateproxyset) writes no source outside the proxies. -/
theorem away_pset (i : Nat) (k : PKey) (v : XJ P) : Away x (pset E i k v) := by
  intro eq σ h ho
  unfold pset
  split
  · exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho
  · rename_i r hr
    obtain ⟨h1, h2⟩ := out_src ho hr
    refine AwayR.bind (away_checkMutation r.version) (fun _ _ => AwayR.bind AwayR.getH (fun h' _ => ?_)) eq σ h ho
    dsimp only
    split
    · refine AwayR.bind (away_toLen hE v) (fun n _ => ?_)
      have rest : ∀ l b, Away x (do
          let removed ← truncate E i (List.range' n (lenOfSV E l - n))
          if removed then do
            bumpVersion r
            psetTail E i r k (.prim (E.O.ofNat n)) b
          else psetTail E i r k (.prim (E.O.ofNat n)) b : M P Unit) := by
        intro l b
        refine AwayR.bind (away_truncate i _) (fun rm _ => ?_)
        split
        · exact AwayR.bind (away_bumpVersion h1) (fun _ _ => away_psetTail hE i h2 _ _ _)
        · exact away_psetTail hE i h2 _ _ _
      split
      · exact AwayR.bind (AwayR.peekS _) (fun l _ => rest l _)
      · exact rest _ _
    · exact away_psetTail hE i h2 _ _ _

theorem away_vSet (p : XJ P) (k : PKey) (v : XJ P) : Away x (vSet E p k v) := by
  unfold vSet
  split
  · unfold proxySet
    refine AwayR.bind (away_pset hE _ k v) (fun _ _ => AwayR.bind AwayR.getH (fun h _ => ?_))
    split
    · split
      · exact AwayR.pure trivial
      · exact AwayR.throw _
    · exact AwayR.pure trivial
  · exact AwayR.pure trivial

omit hE in
theorem away_vDelete (p : XJ P) (k : PKey) : Away x (vDelete E p k) := by
  unfold vDelete
  split
  · intro eq σ h ho
    unfold pdelete
    split
    · exact (AwayR.pure trivial : AwayR x (fun _ => True) _) eq σ h ho
    · rename_i r hr
      obtain ⟨h1, h2⟩ := out_src ho hr
      have last : Away x (do
          let h ← M.getH
          if E.inv.del (tExt E r.target) (tGop E h.objs r.target k) then Pure.pure () else M.throw .typeError : M P Unit) := by
        refine AwayR.bind AwayR.getH (fun h _ => ?_)
        split
        · exact AwayR.pure trivial
        · exact AwayR.throw _
      refine AwayR.bind (away_checkMutation r.version) (fun _ _ => ?_) eq σ h ho
      split
      · refine AwayR.bind AwayR.getH (fun h' _ => ?_)
        split
        · exact AwayR.bind (away_createProp _ _ _) (fun _ _ => AwayR.bind (away_bumpVersion h1) (fun _ _ => last))
        · exact last
      · rename_i s hs
        exact AwayR.bind (AwayR.setS (h2 _ _ hs) _) (fun _ _ => AwayR.bind (away_bumpVersion h1) (fun _ _ => last))
  · exact AwayR.pure trivial

end ops

variable {g : Graph (SV P)}

/-- A read of a state variable writes nothing (sec-get). -/
theorem away_getVar {x : Nat} (y : Nat) : Away x (getVar y : M P (XJ P)) := by
  unfold getVar
  refine AwayR.bind (R := fun _ => True) (fun eq σ h ho => ?_) (fun _ _ => AwayR.pure trivial)
  unfold M.getS
  split <;> exact ⟨ho, by simp [Prg.exec, Prg.Act.written], fun _ _ _ => trivial⟩

/-- What `writes_elsewhere` needs of an operation. -/
theorem away_not_scheduled {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) {e x : Nat}
    (hx : IsVar h x) (hd : sigs (st.effDeps e) = [.src x]) {body : M P Unit} (hb : Away x body) :
    (topRun g (top body) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top body) st).sched → e ∈ st.sched) := by
  refine writes_elsewhere e [x] (by simpa using Ne.symm hx.1) body st h hm hd (fun t ht he => ?_)
  have : t = x := by simpa using he
  subst this
  exact (hb g.srcEquals st.src.val (endRun h) ⟨hx.2.1, hx.2.2⟩).2.1 ht

/-- **No assignment to a property reaches an effect that read only the variable**
  (req effect.deps.granularity, second sentence). The effect `e` depends on the state variable `x`
  only (`variable_deps`). An assignment `y[key] = v` from an event handler, where `y` is any state
  variable (`x` itself, or another one whose proxy is nested in that of `x`), with any key (an index
  or `length` of an array too) and any value (an object becomes a state proxy), changes neither the
  status of `e` nor its place in the schedule. The setters that it may call must not assign `x`
  (`EnvAway`). -/
theorem variable_any_write {E : Env P} {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) {e x : Nat}
    (hE : EnvAway E x) (hx : IsVar h x) (hd : sigs (st.effDeps e) = [.src x]) (y : Nat) (key : PKey) (v : XJ P) :
    (topRun g (top (M.bind (getVar y) (fun p => vSet E p key v))) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (M.bind (getVar y) (fun p => vSet E p key v))) st).sched → e ∈ st.sched) :=
  away_not_scheduled hm hx hd (AwayR.bind (away_getVar y) (fun p _ => away_vSet hE p key v))

/-- The same for `delete y[key]` (sec-stateproxydelete). -/
theorem variable_any_delete {E : Env P} {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h) {e x : Nat}
    (hx : IsVar h x) (hd : sigs (st.effDeps e) = [.src x]) (y : Nat) (key : PKey) :
    (topRun g (top (M.bind (getVar y) (fun p => vDelete E p key))) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (M.bind (getVar y) (fun p => vDelete E p key))) st).sched → e ∈ st.sched) :=
  away_not_scheduled hm hx hd (AwayR.bind (away_getVar y) (fun p _ => away_vDelete p key))

end SvelteReactivity.Pkg05DerivedEffects06
