/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the effect in which a child is
  instantiated depends on nothing (component.props.live, component.mount.props).

  InstantiateComponent runs with Untracking true. `quiet_instantiate`: the creation of the props object
  and an instance script that uses the props only through its access read nothing with a tracked Get;
  `instance_no_deps`: so the effect of the instance has no dependency after its run, which is what
  `Kept` asks of it, for every child whose user code respects Untracking.

  Clause references: sec-instantiatecomponent, sec-createcomponentprops, sec-get.
-/
import SvelteReactivity.Pkg15Components04Live

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt
open SvelteCore (AttrItem Chunk)

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] {E : Env P}

/-- The operator `in` on a state proxy reads nothing inside `untrack`. -/
theorem quiet_phas (hQ : EnvQuiet E) (i : Nat) (k : PKey) : Quiet (phas E i k) := by
  intro h hu
  simp only [phas]
  split
  · exact Quiet.pure _ h hu
  · refine Quiet.bind ?_ (fun has => ?_) h hu
    · split
      · exact Quiet.bind (Quiet.peekS _) (fun _ => Quiet.pure _)
      · exact Quiet.pure _
    · intro h hu
      show Prg.NoGet (if _ then _ else _) ∧ Prg.All _ (if _ then _ else _)
      split
      · refine Quiet.bind ?_ (fun _ => Quiet.bind (Quiet.getS _) (fun _ => Quiet.pure _)) h hu
        split
        · exact Quiet.pure _
        · exact Quiet.bind (quiet_initial hQ _ _ _ _) (fun _ => quiet_createProp _ _ _)
      · exact Quiet.pure _ h hu

theorem quiet_vHas (hQ : EnvQuiet E) (v : XJ P) (k : PKey) : Quiet (vHas E v k) := by
  intro h hu
  simp only [vHas]
  split
  · exact quiet_phas hQ _ _ h hu
  · exact Quiet.pure _ h hu

theorem quiet_pgop (hQ : EnvQuiet E) (i : Nat) (k : PKey) : Quiet (pgop E i k) := by
  simp only [pgop, M.bind_eq]
  refine Quiet.bind (quiet_phas hQ i k) (fun _ => Quiet.bind Quiet.getH (fun h => ?_))
  split
  · exact Quiet.pure _
  · repeat' first
      | exact Quiet.pure _
      | exact Quiet.throw _
      | exact Quiet.getS _
      | refine Quiet.bind ?_ (fun _ => ?_)
      | split

theorem quiet_vGop (hQ : EnvQuiet E) (v : XJ P) (k : PKey) : Quiet (vGop E v k) := by
  intro h hu
  simp only [vGop]
  split
  · exact quiet_pgop hQ _ _ h hu
  · exact Quiet.pure _ h hu

/-- The user code that the host performs respects Untracking (as `EnvQuiet` for the functions of the
  objects). A hypothesis about the program (sec-get). -/
structure HostQuiet (I : Host P) : Prop where
  ev : ∀ e, Quiet (I.ev e)
  toStr : ∀ v, Quiet (I.toStr v)
  bget : ∀ e, Quiet (I.bget e)
  bset : ∀ e v, Quiet (I.bset e v)

/-- A layer whose operations are quiet (sec-get). -/
def Entry.Quiets : Entry P → Prop
  | .prop _ d => Quiet d.get ∧ ∀ f, d.set = some f → ∀ v, Quiet (f v)
  | .spread o => Quiet o

theorem quiet_lookup (hQ : EnvQuiet E) (l : Entry P) (hl : l.Quiets) (k : PKey) : Quiet (lookup E l k) := by
  cases l with
  | prop k' d =>
    show Quiet (if k' = k then M.bind d.get (fun v => M.pure (some v)) else M.pure none)
    split
    · exact Quiet.bind hl.1 (fun _ => Quiet.pure _)
    · exact Quiet.pure _
  | spread o =>
    refine Quiet.bind hl (fun x => Quiet.bind (quiet_vHas hQ _ _) (fun b => ?_))
    split
    · exact Quiet.bind (quiet_vGet hQ _ _) (fun _ => Quiet.pure _)
    · exact Quiet.pure _

theorem quiet_getR (hQ : EnvQuiet E) (k : PKey) : ∀ L : List (Entry P), (∀ l ∈ L, l.Quiets) → Quiet (getR E L k)
  | [], _ => Quiet.pure _
  | l :: L, h => by
    refine Quiet.bind (quiet_lookup hQ l (h l (List.mem_cons_self ..)) k) (fun r => ?_)
    split
    · exact Quiet.pure _
    · exact quiet_getR hQ k L (fun l hl => h l (List.mem_cons_of_mem _ hl))

theorem quiet_setR (hQ : EnvQuiet E) (k : PKey) (v : XJ P) : ∀ L : List (Entry P), (∀ l ∈ L, l.Quiets) →
    Quiet (setR E L k v)
  | [], _ => Quiet.pure _
  | .prop k' d :: L, h => by
    have ih := quiet_setR hQ k v L (fun l hl => h l (List.mem_cons_of_mem _ hl))
    unfold setR
    split
    · rename_i f _ hf
      exact Quiet.bind ((h _ (List.mem_cons_self ..)).2 f hf v) (fun _ => Quiet.pure _)
    · exact ih
  | .spread o :: L, h => by
    have ih := quiet_setR hQ k v L (fun l hl => h l (List.mem_cons_of_mem _ hl))
    refine Quiet.bind (h _ (List.mem_cons_self ..)) (fun x => Quiet.bind (quiet_vGop hQ _ _) (fun d => ?_))
    split
    · exact Quiet.bind (hQ.fns _ _ _) (fun _ => Quiet.pure _)
    · exact ih

theorem quiet_concat {I : Host P} (hI : HostQuiet I) : ∀ cs : List Chunk, Quiet (concat I cs)
  | [] => Quiet.pure _
  | c :: cs => by
    refine Quiet.bind ?_ (fun _ => Quiet.bind (quiet_concat hI cs) (fun _ => Quiet.pure _))
    cases c with
    | text => exact Quiet.pure _
    | expression e _ =>
      refine Quiet.bind (hI.ev e) (fun v => ?_)
      split
      · exact Quiet.pure _
      · exact hI.toStr v

theorem quiet_attrVal {I : Host P} (hI : HostQuiet I) (v : SvelteCore.AttrValue) : Quiet (attrVal I v) := by
  unfold attrVal
  split
  · exact Quiet.pure _
  · exact hI.ev _
  · exact hI.ev _
  · exact Quiet.bind (quiet_concat hI _) (fun _ => Quiet.pure _)

theorem quiet_runAll : ∀ l : List (M P (XJ P)), (∀ m ∈ l, Quiet m) → Quiet (runAll l)
  | [], _ => Quiet.pure _
  | m :: l, h => Quiet.bind (h m (List.mem_cons_self ..)) (fun _ =>
      Quiet.bind (quiet_runAll l (fun x hx => h x (List.mem_cons_of_mem _ hx))) (fun _ => Quiet.pure _))

theorem quiet_onceOps {I : Host P} (hI : HostQuiet I) : ∀ (items : List AttrItem), ∀ m ∈ onceOps I items, Quiet m
  | [], m, hm => by simp [onceOps] at hm
  | .attribute a :: as, m, hm => by
    unfold onceOps at hm; split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact quiet_attrVal hI _
      · exact quiet_onceOps hI as m hm
    · exact quiet_onceOps hI as m hm
  | .spread e _ :: as, m, hm => by
    unfold onceOps at hm; split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hI.ev _
      · exact quiet_onceOps hI as m hm
    · exact quiet_onceOps hI as m hm
  | .attach e _ :: as, m, hm => by
    unfold onceOps at hm; split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hI.ev _
      · exact quiet_onceOps hI as m hm
    · exact quiet_onceOps hI as m hm
  | .directive _ :: as, m, hm => by
    unfold onceOps at hm; exact quiet_onceOps hI as m hm

theorem quiets_assemble {I : Host P} (hI : HostQuiet I) : ∀ (items : List AttrItem) (vs : List (XJ P)),
    ∀ l ∈ assemble I items vs, l.Quiets
  | [], _, l, hl => by simp [assemble] at hl
  | .attribute a :: as, vs, l, hl => by
    unfold assemble at hl
    split at hl
    · exact quiets_assemble hI as _ l hl
    · split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨Quiet.pure _, by simp⟩
      · exact quiets_assemble hI as _ l hl
      · exact ⟨quiet_attrVal hI _, by simp⟩
      · exact quiets_assemble hI as _ l hl
  | .spread e _ :: as, vs, l, hl => by
    unfold assemble at hl
    split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
    · exact Quiet.pure _
    · exact quiets_assemble hI as _ l hl
    · exact hI.ev _
    · exact quiets_assemble hI as _ l hl
  | .attach e _ :: as, vs, l, hl => by
    unfold assemble at hl
    split at hl <;> rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨Quiet.pure _, by simp⟩
    · exact quiets_assemble hI as _ l hl
    · exact ⟨hI.ev _, by simp⟩
    · exact quiets_assemble hI as _ l hl
  | .directive _ :: as, vs, l, hl => by
    unfold assemble at hl; exact quiets_assemble hI as _ l hl

/-- The instance script of the child reads and writes state only through operations that respect
  Untracking, given that the operations of its props do (sec-get). -/
def Child.Quiets (C : Child P) : Prop :=
  ∀ A : Access P, (∀ k, Quiet (A.get k)) → (∀ k v, Quiet (A.set k v)) → Quiet (C.script A)

/-- **The instantiation reads nothing inside `untrack`:** the creation of the props object, and the reads
  and writes of props by the instance script. -/
theorem quiet_instantiate (hQ : EnvQuiet E) {I : Host P} (hI : HostQuiet I) {C : Child P} (hC : C.Quiets)
    (items : List AttrItem) (content : List (Entry P)) (hc : ∀ l ∈ content, l.Quiets) :
    Quiet (instantiate E I C items content) := by
  unfold instantiate
  rw [create_evaluates_only, M_bind_assoc]
  refine Quiet.bind (quiet_runAll _ (quiet_onceOps hI items)) (fun vs => ?_)
  rw [M_pure_bind]
  have hL : ∀ l ∈ assemble I items vs ++ items.filterMap (bindEntry I) ++ content, l.Quiets := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact quiets_assemble hI items vs l hl
      · obtain ⟨i, _, hb⟩ := List.mem_filterMap.mp hl
        cases i with
        | directive d =>
          simp only [bindEntry] at hb
          split at hb
          · cases hb
            exact ⟨hI.bget _, fun f hf v => by cases hf; exact hI.bset _ v⟩
          · cases hb
        | _ => simp [bindEntry] at hb
    · exact hc l hl
  refine hC _ (fun k => ?_) (fun k v => ?_)
  · simp only [access]; split
    · exact quiet_getR hQ k _ (fun l hl => hL l (List.mem_reverse.mp hl))
    · exact Quiet.throw _
  · simp only [access]; split
    · exact quiet_setR hQ k v _ (fun l hl => hL l (List.mem_reverse.mp hl))
    · exact Quiet.throw _

/-- **The effect of an instance has no dependency (component.props.live).** After the run that creates the
  instance of a child, even if the instance script reads props that depend on state, the effect has no
  dependency: so no change of the state runs it again (`flush_kept`). -/
theorem instance_no_deps (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK) (hQ : EnvQuiet E)
    {I : Host P} (hI : HostQuiet I) {C : Child P} (hC : C.Quiets) (items : List AttrItem) (content : List (Entry P))
    (hc : ∀ l ∈ content, l.Quiets)
    (hge : g.eff e = react k (M.bind (untrack (instantiate E I C items content)) (fun _ => M.pure ())))
    (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) : (runEff g e st).effDeps e = [] :=
  untracked_no_deps g hv e k _ (quiet_instantiate hQ hI hC items content hc) hge st h hm

end SvelteReactivity.Pkg15Components04
