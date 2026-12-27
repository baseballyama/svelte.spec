/-
  Annex D.1, package 04-state-11: what the operations of Clone keep (sec-snapshot-clone).

  * `Prm.op`: a property of the steps of the runtime that sequencing and `try` keep holds of every operation of Clone (`Op`), and `goes_rel` of every sequence of them.
  * `SameK`, `is_unique`: no operation changes the prototype or the kind of an object, so at most one step of Clone applies to a value during a snapshot.
  * `Mute`: the operations of the runtime emit no warning; the only one of a snapshot is that of step 3 of sec-snapshot.
  * `still`: a snapshot that writes no source reads one state.

  Clause references: sec-snapshot-clone, sec-state-proxy-internal-methods.
-/
import SvelteReactivity.Pkg04State11Run
import SvelteReactivity.Pkg04State09Rep

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg04State06 (Prm Ev Stays StaysAt EnvStays prm_stays SrcAt SrcInv EnvSrc prm_src)
open SvelteReactivity.Pkg04State05 (objSet objDel)
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### Properties of the operations -/

section ops
variable {C : Ctx P} {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Prm C.E W)
include L

theorem Prm.pgop (i : Nat) (k : PKey) : Ev W (pgop C.E i k) := by
  have := Pkg04State09.prm_phas L
  simp only [StateExt.pgop, M.bind_eq, M.pure_eq]
  prm_auto L

theorem Prm.present (r : PR P) (h : H P) : ∀ ks : List PKey, Ev W (presentKeys r h ks)
  | [] => L.pure _
  | k :: ks => by
    have := Prm.present r h ks
    simp only [presentKeys, M.bind_eq, M.pure_eq]
    prm_auto L

theorem Prm.added (h : H P) (t : XJ P) : ∀ l : List (PKey × Nat), Ev W (addedKeys C.E h t l)
  | [] => L.pure _
  | (k, s) :: l => by
    have := Prm.added h t l
    simp only [addedKeys, M.bind_eq, M.pure_eq]
    prm_auto L

theorem Prm.pownKeys (i : Nat) : Ev W (pownKeys C.E i) := by
  intro h
  unfold StateExt.pownKeys
  split
  · exact L.pure _ h
  · rename_i r hr
    refine (?_ : Ev W _) h
    have h1 := Prm.present L r h
    have h2 := Prm.added L h r.target
    simp only [M.bind_eq, M.pure_eq]
    prm_auto L

theorem Prm.vGop (v : XJ P) (k : PKey) : Ev W (vGop C.E v k) := by
  intro h
  unfold StateExt.vGop
  split
  · exact Prm.pgop L _ _ h
  · exact L.pure _ h

theorem Prm.vOwnKeys (v : XJ P) : Ev W (vOwnKeys C.E v) := by
  intro h
  unfold StateExt.vOwnKeys
  split
  · exact Prm.pownKeys L _ h
  · exact L.pure _ h

theorem Prm.keysGo (v : XJ P) : ∀ ks : List PKey, Ev W (vKeys.go C.E v ks)
  | [] => L.pure _
  | k :: ks => by
    have h1 := Prm.keysGo v ks
    have h2 := Prm.vGop L v
    simp only [vKeys.go, M.bind_eq, M.pure_eq]
    prm_auto L

theorem Prm.vKeys (v : XJ P) : Ev W (vKeys C.E v) := L.bind (Prm.keysGo L v) (Prm.vOwnKeys L v)

theorem Prm.iterate (map : Bool) (v : XJ P) : Ev W (iterate C map v) := by
  intro h
  unfold Pkg04State11.iterate
  split
  · exact L.bind (f := fun r => M.bind M.getH (fun h' => M.pure (itemsOf h' r))) (fun _ => L.bind (fun _ => L.pure _) L.getH) (L.fns _ _ _) h
  · split
    · exact L.pure _ h
    · exact L.typeError h

theorem Prm.newMap (v : XJ P) : Ev W (newMap C v) := L.bind (fun _ => L.pure _) (Prm.iterate L true v)
theorem Prm.newSet (v : XJ P) : Ev W (newSet C v) := L.bind (fun _ => L.pure _) (Prm.iterate L false v)

theorem Prm.dateValue (v : XJ P) : Ev W (dateValue C v) := by
  intro h
  unfold Pkg04State11.dateValue
  split
  · split
    · exact L.pure _ h
    · exact L.bind (fun _ => L.pure _) (L.peekS _) h
    · exact L.pure _ h
  · exact L.pure _ h

theorem Prm.getTime (v : XJ P) : Ev W (getTime C v) := by
  unfold Pkg04State11.getTime
  split
  · exact L.bind (fun _ => L.pure _) (L.fns _ _ _)
  · split
    · split
      · exact L.bind (fun _ => L.pure _) (L.getS _)
      · exact L.pure _
    · exact L.pure _

theorem Prm.newDate (v : XJ P) : Ev W (newDate C v) := L.bind (fun _ => Prm.dateValue L v) (Prm.getTime L v)

theorem Prm.noDate (v : XJ P) : Ev W (noDate C v) := by
  unfold Pkg04State11.noDate
  split
  · exact L.bind (fun _ => L.pure _) (L.fns _ _ _)
  · exact L.typeError

theorem Prm.callFn (f this : XJ P) : Ev W (callFn C f this) := by
  unfold Pkg04State11.callFn
  split
  · split
    · exact L.fns _ _ _
    · exact L.typeError
  · exact L.typeError

theorem Prm.jsonOf (v : XJ P) : Ev W (jsonOf C v) := by
  unfold Pkg04State11.jsonOf
  split
  · refine L.bind (fun f => ?_) (L.vGet _ _)
    split
    · exact L.bind (fun g => L.bind (fun _ => L.pure _) (Prm.callFn L _ _)) (L.vGet _ _)
    · exact L.pure _
  · exact L.pure _

theorem Prm.lenOf (arr : Bool) (v : XJ P) : Ev W (lenOf C arr v) := by
  unfold Pkg04State11.lenOf
  split
  · exact L.bind (fun _ => L.pure _) (L.vGet _ _)
  · exact L.pure _

variable (A : ∀ {α : Type} {m : M P α}, Ev W m → Ev W (attempt m))
include A

theorem Prm.serList {rc : XJ P → SSt P → M P (Option (CV P × SSt P))} (hr : ∀ x st, Ev W (rc x st)) : ∀ (l : List (XJ P)) (st : SSt P), Ev W (serList rc l st)
  | [], st => L.pure _
  | x :: xs, st => by
    refine L.bind (fun r => ?_) (hr _ _)
    split
    · exact L.pure _
    · refine L.bind (fun r => ?_) (Prm.serList hr _ _)
      split <;> exact L.pure _

theorem Prm.serKeys {rc : XJ P → SSt P → M P (Option (CV P × SSt P))} (hr : ∀ x st, Ev W (rc x st)) (v : XJ P) : ∀ (l : List PKey) (st : SSt P), Ev W (serKeys C rc v l st)
  | [], st => L.pure _
  | x :: xs, st => by
    refine L.bind (fun r => ?_) (A (L.vGet _ _))
    split
    · exact L.pure _
    · refine L.bind (fun r => ?_) (hr _ _)
      split
      · exact L.pure _
      · refine L.bind (fun r => ?_) (Prm.serKeys hr _ _ _)
        split <;> exact L.pure _

theorem Prm.serial (base : Nat) : ∀ (n : Nat) (v : XJ P) (st : SSt P), Ev W (serial C base n v st)
  | 0, _, _ => L.rangeError
  | n + 1, v, st => by
    intro h
    unfold Pkg04State11.serial
    split
    · exact L.pure _ h
    · split <;> exact L.pure _ h
    · split
      · exact L.pure _ h
      · dsimp only
        split
        · exact L.pure _ h
        · exact L.bind (fun _ => L.pure _) (Prm.dateValue L _) h
        · exact L.pure _ h
        · refine L.bind (fun r => ?_) (Prm.serList L A (Prm.serial base n) _ _) h
          split <;> exact L.pure _
        · refine L.bind (fun r => ?_) (Prm.serList L A (Prm.serial base n) _ _) h
          split <;> exact L.pure _
        · refine L.bind (fun _ => L.bind (fun _ => L.bind (fun r => ?_) (Prm.serKeys L A (Prm.serial base n) _ _ _)) (Prm.vKeys L _)) (Prm.lenOf L _ _) h
          split <;> exact L.pure _

/-- **A property of the steps of the runtime that sequencing and `try` keep holds of the operations of Clone.** -/
theorem Prm.op {α : Type} {m : M P α} (o : Op C m) : Ev W m := by
  cases o with
  | get v k => exact L.vGet _ _
  | has v k => exact Pkg04State09.prm_vHas L _ _
  | keys v => exact Prm.vKeys L _
  | map v => exact Prm.newMap L _
  | set v => exact Prm.newSet L _
  | date v => exact Prm.newDate L _
  | gt v => exact Prm.noDate L _
  | dval v => exact Prm.dateValue L _
  | len arr v => exact Prm.lenOf L _ _
  | json v => exact Prm.jsonOf L _
  | structured b n v => exact L.bind (fun _ => L.pure _) (Prm.serial L A _ _ _ _)

theorem Prm.cloneIdx {rc : XJ P → CSt P → M P (CV P × CSt P)} (hr : ∀ x st, Ev W (rc x st)) (v : XJ P) : ∀ (ns : List Nat) (st : CSt P), Ev W (cloneIdx C rc v ns st)
  | [], _ => L.pure _
  | n :: ns, st => by
    refine L.bind (fun b => ?_) (Pkg04State09.prm_vHas L _ _)
    split
    · exact L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (Prm.cloneIdx hr v ns _)) (hr _ _)) (L.vGet _ _)
    · exact Prm.cloneIdx hr v ns _

theorem Prm.cloneKeys {rc : XJ P → CSt P → M P (CV P × CSt P)} (hr : ∀ x st, Ev W (rc x st)) (v : XJ P) : ∀ (ks : List PKey) (st : CSt P), Ev W (cloneKeys C rc v ks st)
  | [], _ => L.pure _
  | k :: ks, st => L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (Prm.cloneKeys hr v ks _)) (hr _ _)) (L.vGet _ _)

/-- **Such a property also holds of Clone**, whether it completes or throws. -/
theorem Prm.clone : ∀ (n : Nat) (v : XJ P) (o : Option (XJ P)) (st : CSt P), Ev W (clone C n v o st)
  | 0, _, _, _ => L.rangeError
  | n + 1, v, o, st => by
    intro h
    have ih := Prm.clone n
    unfold Pkg04State11.clone
    split
    · exact L.pure _ h
    · dsimp only
      split
      · exact L.bind (fun _ => L.pure _) (Prm.newMap L _) h
      · exact L.bind (fun _ => L.pure _) (Prm.newSet L _) h
      · exact L.bind (fun _ => L.bind (fun _ => L.pure _) (Prm.cloneIdx L A (fun x st => ih x none st) _ _ _)) (L.vGet _ _) h
      · exact L.bind (fun _ => L.bind (fun _ => L.pure _) (Prm.cloneKeys L A (fun x st => ih x none st) _ _ _)) (Prm.vKeys L _) h
      · exact L.bind (fun _ => L.pure _) (Prm.newDate L _) h
      · refine L.bind (fun _ => L.bind (fun r => ?_) (Prm.op L A (.structured _ _ _))) (Prm.noDate L _) h
        split
        · exact L.pure _
        · exact L.typeError
      · exact L.typeError h
      · refine L.bind (fun r => ?_) (Prm.jsonOf L _) h
        split
        · exact ih _ _ _
        · intro h
          dsimp only
          split
          · exact L.pure _ h
          · refine L.bind (fun r => ?_) (Prm.op L A (.structured _ _ _)) h
            split <;> exact L.pure _

end ops

/-- A relation of memories that the operations of Clone respect relates the ends of every sequence of them. -/
theorem goes_rel {C : Ctx P} {eq : Nat → SV P → SV P → Bool} {R : H P → H P → Prop} (hr : ∀ h, R h h) (ht : ∀ a b c, R a b → R b c → R a c)
    {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Prm C.E W) (A : ∀ {α : Type} {m : M P α}, Ev W m → Ev W (attempt m))
    (hW : ∀ {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) σ, W h p → R h (p.exec eq σ).1.mem) {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') : R s.h s'.h := by
  induction g with
  | refl s => exact hr _
  | step o r _ ih =>
    refine ht _ _ _ ?_ ih
    rename_i m s0 s1 _ _ _ _ _
    have := hW s0.h (m s0.h) s0.σ (Prm.op L A o _)
    unfold Run at r
    rw [r] at this
    exact this

/-- `try` keeps every property of the end of a run. -/
theorem all_attempt {α : Type} {m : M P α} {Q : H P → Prop} {h : H P} (hm : (m h).All (fun r => Q r.mem)) : (attempt m h).All (fun r => Q r.mem) :=
  Prg.All.bind (Q := fun r => Q r.mem) (fun r hr => by cases r <;> exact hr) _ hm

/-! ### The kinds of the objects -/

/-- The kind of an object of the memory. -/
def tag : HObj P → Nat
  | .ord false _ _ => 0
  | .ord true _ _ => 1
  | .mapOf _ => 2
  | .setOf _ => 3
  | .dateOf _ => 4

theorem tag_arr (a : Bool) (ps ps' : List (PKey × XJ P)) (l l' : Nat) : tag (.ord a ps l) = tag (.ord a ps' l') := by cases a <;> rfl

/-- The state proxies keep their target, and the objects of the memory their kind. -/
structure SameK (h h' : H P) : Prop where
  prx : ∀ i r, prxAt h i = some r → ∃ r', prxAt h' i = some r' ∧ r'.target = r.target ∧ r'.born = r.born
  obj : ∀ (i : Nat) o, h.objs[i]? = some o → ∃ o', h'.objs[i]? = some o' ∧ tag o' = tag o

theorem SameK.refl (h : H P) : SameK h h := ⟨fun _ r hr => ⟨r, hr, rfl, rfl⟩, fun _ o ho => ⟨o, ho, rfl⟩⟩
theorem SameK.trans {a b c : H P} (h1 : SameK a b) (h2 : SameK b c) : SameK a c := by
  refine ⟨fun i r hr => ?_, fun i o ho => ?_⟩
  · obtain ⟨r1, a1, a2, a3⟩ := h1.prx i r hr
    obtain ⟨r2, b1, b2, b3⟩ := h2.prx i r1 a1
    exact ⟨r2, b1, b2.trans a2, b3.trans a3⟩
  · obtain ⟨o1, a1, a2⟩ := h1.obj i o ho
    obtain ⟨o2, b1, b2⟩ := h2.obj i o1 a1
    exact ⟨o2, b1, b2.trans a2⟩

theorem SameK.same {h h' : H P} (h1 : h'.prx = h.prx) (h2 : h'.objs = h.objs) : SameK h h' :=
  ⟨fun i r hr => ⟨r, by unfold prxAt at hr ⊢; rw [h1]; exact hr, rfl, rfl⟩, fun i o ho => ⟨o, by rw [h2]; exact ho, rfl⟩⟩

/-- Every end of the run keeps them. -/
def KindAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := p.All (fun r => SameK h r.mem)

theorem KindAt.bind {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Ev KindAt (f a)) (hm : Ev KindAt m) : Ev KindAt (M.bind m f) := by
  intro h
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact Prg.All.imp (fun r a1 => SameK.trans hr a1) _ (hf a h')
  | err e h' => exact hr

theorem KindAt.addSource (i : Nat) (k : PKey) (s : Nat) : Ev KindAt (addSource i k s : M P Unit) := by
  intro h
  unfold StateExt.addSource
  split
  · rename_i r hr
    refine ⟨fun j r' hj => ?_, fun _ o ho => ⟨o, ho, rfl⟩⟩
    by_cases hji : j = i
    · subst hji
      rw [hr] at hj; cases hj
      exact ⟨_, lset_self h.prx j _ r hr, rfl, rfl⟩
    · exact ⟨r', by simp only [Res.mem, prxAt, lset_getElem?_ne _ _ _ _ hji]; exact hj, rfl, rfl⟩
  · exact .refl h

theorem KindAt.mkProxyO {E : Env P} (own : Bool) (t : XJ P) (arr : Bool) (h : H P) : KindAt h (mkProxyO E own t arr h) := by
  have key : ∀ (l : List (PR P)) {h' : H P}, h'.prx = h.prx ++ l → h'.objs = h.objs → SameK h h' := fun l h' h1 h2 =>
    ⟨fun i r hr => ⟨r, by unfold prxAt at hr ⊢; rw [h1, List.getElem?_append_left (some_lt hr)]; exact hr, rfl, rfl⟩, fun i o ho => ⟨o, by rw [h2]; exact ho, rfl⟩⟩
  cases arr <;>
    simp only [KindAt, StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All, Res.mem, Bool.false_eq_true, ↓reduceIte] <;>
    exact key _ rfl rfl

theorem KindAt.proxifyO {E : Env P} (own : Bool) (v : XJ P) (h : H P) : KindAt h (proxifyO E own v h) := by
  have hp : KindAt h (M.pure v h : Prg (SV P) (Res P (XJ P))) := .refl h
  unfold StateExt.proxifyO
  split
  · exact hp
  · split
    · exact KindAt.mkProxyO _ _ _ _
    · exact KindAt.mkProxyO _ _ _ _
    · exact hp

theorem SameK.write {h : H P} {i : Nat} {o o' : HObj P} (ho : h.objs[i]? = some o) (ht : tag o' = tag o) : SameK h { h with objs := lset h.objs i o' } := by
  refine ⟨fun _ r hr => ⟨r, hr, rfl, rfl⟩, fun j o1 hj => ?_⟩
  by_cases hji : j = i
  · subst hji; rw [ho] at hj; cases hj; exact ⟨o', lset_self h.objs j _ _ ho, ht⟩
  · exact ⟨o1, by simp only [lset_getElem?_ne _ _ _ _ hji]; exact hj, rfl⟩

/-- The user functions keep the kinds of the objects, as every function does whose steps are those of the runtime (`prm_kind`). -/
structure EnvKind (E : Env P) : Prop where
  fns : ∀ f t args, Ev KindAt (E.fns f t args)
  toPrim : ∀ v, Ev KindAt (E.toPrim v)

theorem prm_kind {E : Env P} (hE : EnvKind E) : Prm E KindAt where
  pure := fun _ h => .refl h
  typeError := fun h => .refl h
  rangeError := fun h => .refl h
  bind := .bind
  getH := fun h => .refl h
  getS := fun s h => by unfold M.getS; split <;> exact fun _ => .refl h
  peekS := fun s h _ => .refl h
  setS := fun s v h _ => by dsimp only; split <;> exact .same rfl rfl
  setSrc := fun s v h _ => by dsimp only; split <;> exact .same rfl rfl
  createProp := fun i k v h => KindAt.bind (m := M.newSrc v _) (f := fun s => M.bind (addSource i k s) (fun _ => M.pure s))
    (fun s => .bind (fun _ h => .refl h) (.addSource i k s)) (fun h => .same rfl rfl) h
  check := fun s h => by unfold checkMutation; split <;> (try split) <;> (try split) <;> exact .refl h
  proxify := fun v h => .proxifyO _ _ _
  nested := fun born v h => .proxifyO _ _ _
  newVar := fun v h => .same rfl rfl
  objSet := fun i k v h => by
    unfold objSet
    split
    · rename_i o ho
      refine .write ho ?_
      unfold Pkg04State05.ordSet
      repeat' split
      all_goals first | rfl | exact tag_arr _ _ _ _ _
    · exact .refl h
  objDel := fun i k h => by
    unfold objDel
    split
    · rename_i o ho
      refine .write ho ?_
      unfold Pkg04State05.ordDel
      repeat' split
      all_goals first | rfl | exact tag_arr _ _ _ _ _
    · exact .refl h
  fns := hE.fns
  toPrim := hE.toPrim

theorem goes_kind {C : Ctx P} (hE : EnvKind C.E) {eq : Nat → SV P → SV P → Bool} {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') : SameK s.h s'.h :=
  goes_rel SameK.refl (fun _ _ _ => .trans) (prm_kind hE) (fun hm h => all_attempt (hm h)) (fun h p σ hp => Prg.All.exec eq σ p hp) g

theorem tag_ord {o o' : HObj P} (h : tag o' = tag o) {arr : Bool} {ps : List (PKey × XJ P)} {len : Nat} (ho : o = .ord arr ps len) : ∃ ps' len', o' = .ord arr ps' len' := by
  subst ho
  cases o' with
  | ord a ps' len' => cases arr <;> cases a <;> first | exact ⟨_, _, rfl⟩ | (simp [tag] at h)
  | _ => cases arr <;> simp [tag] at h

section kinds
variable {C : Ctx P} {h h' : H P}

theorem protoO_kept (hs : SameK h h') {v : XJ P} (hv : ∀ j, v = .ho j → j < h.objs.length) :
    C.K.protoO h'.objs v = C.K.protoO h.objs v ∧ C.K.arrO h'.objs v = C.K.arrO h.objs v := by
  cases v with
  | ho j =>
    obtain ⟨o', h1, h2⟩ := hs.obj j _ (List.getElem?_eq_getElem (hv j rfl))
    simp only [Heap.protoO, Heap.arrO, h1, List.getElem?_eq_getElem (hv j rfl)]
    generalize h.objs[j]'(hv j rfl) = o at h2
    cases o with
    | ord a ps len => obtain ⟨_, _, rfl⟩ := tag_ord h2 rfl; exact ⟨rfl, rfl⟩
    | _ => cases o' <;> first | exact ⟨rfl, rfl⟩ | (rename_i a _ _; cases a <;> simp [tag] at h2) | (simp [tag] at h2)
  | _ => exact ⟨rfl, rfl⟩

theorem getProto_kept (hs : SameK h h') {v : XJ P} (hv : real C h v = true) :
    C.K.getProto h' v = C.K.getProto h v ∧ C.K.isArray h' v = C.K.isArray h v ∧ real C h' v = true := by
  have len : ∀ j, j < h.objs.length → j < h'.objs.length := fun j hj => by
    obtain ⟨o', h1, _⟩ := hs.obj j _ (List.getElem?_eq_getElem hj); exact some_lt h1
  unfold real at hv
  unfold Heap.getProto Heap.isArray real
  cases hb : C.K.base v with
  | prx i =>
    rw [hb] at hv
    simp only at hv ⊢
    cases hr : prxAt h i with
    | none => rw [hr] at hv; cases hv
    | some r =>
      obtain ⟨r', a1, a2, _⟩ := hs.prx i r hr
      rw [hr] at hv
      simp only [a1, a2] at hv ⊢
      have hj : ∀ j, C.K.base r.target = .ho j → j < h.objs.length := fun j e => by rw [e] at hv; simpa using hv
      obtain ⟨c1, c2⟩ := protoO_kept (C := C) hs hj
      refine ⟨c1, c2, ?_⟩
      cases hc : C.K.base r.target with
      | ho j => simpa using len j (hj j hc)
      | _ => rfl
  | ho j =>
    rw [hb] at hv
    have hj : j < h.objs.length := by simpa using hv
    obtain ⟨c1, c2⟩ := protoO_kept (C := C) (v := .ho j) hs (fun _ e => by cases e; exact hj)
    exact ⟨c1, c2, by simpa using len j hj⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem protoOf_kept (hs : SameK h h') {v : XJ P} (hv : real C h v = true) : protoOf C h' v = protoOf C h v ∧ hasDate C h' v = hasDate C h v := by
  obtain ⟨p1, _, _⟩ := getProto_kept hs hv
  cases v with
  | ho j =>
    have hj : j < h.objs.length := by simpa [real, Heap.base] using hv
    obtain ⟨o', h1, h2⟩ := hs.obj j _ (List.getElem?_eq_getElem hj)
    simp only [protoOf, hasDate, h1, List.getElem?_eq_getElem hj, p1]
    generalize h.objs[j]'hj = o at h2
    cases o with
    | ord a ps len => obtain ⟨_, _, rfl⟩ := tag_ord h2 rfl; exact ⟨rfl, rfl⟩
    | _ => cases o' <;> first | exact ⟨rfl, rfl⟩ | (rename_i a _ _; cases a <;> simp [tag] at h2) | (simp [tag] at h2)
  | _ => exact ⟨p1, rfl⟩

theorem instOf_kept (hs : SameK h h') {v : XJ P} (hv : real C h v = true) (p : Nat) : instOf C h' p v = instOf C h p v := by
  unfold instOf; rw [(protoOf_kept hs hv).1]

theorem cls_real {v : XJ P} (hv : cls C h v ≠ .void) (ho : isObj v = true) : real C h v = true := by
  cases hr : real C h v with
  | true => rfl
  | false => simp [cls, ho, hr] at hv

/-- **The step of Clone that applies to a value does not change.** -/
theorem cls_kept (hs : SameK h h') {v : XJ P} (hv : cls C h v ≠ .void) : cls C h' v = cls C h v := by
  cases ho : isObj v with
  | false => simp [cls, ho]
  | true =>
    have hr := cls_real hv ho
    obtain ⟨a1, a2, a3⟩ := getProto_kept hs hr
    obtain ⟨b1, b2⟩ := protoOf_kept hs hr
    unfold cls
    rw [a2, a3, b1, b2, instOf_kept hs hr, instOf_kept hs hr, instOf_kept hs hr, hr]

end kinds

section unique
variable {C : Ctx P} {eq : Nat → SV P → SV P → Bool} {W : Whole P}

theorem is_end (hE : EnvKind C.E) {x : XJ P} {k : Cls} (h : Is C eq W x k) (hk : k ≠ .void) : cls C W.s1.h x = k := by
  obtain ⟨s, A0, A1, _, g1, e⟩ := h
  rw [cls_kept (goes_kind hE g1) (by rw [e]; exact hk), e]

/-- **At most one step of Clone applies to a value during a snapshot.** -/
theorem is_unique (hE : EnvKind C.E) {x : XJ P} {k k' : Cls} (h : Is C eq W x k) (h' : Is C eq W x k') (hk : k ≠ .void) (hk' : k' ≠ .void) : k = k' :=
  (is_end hE h hk).symm.trans (is_end hE h' hk')

/-- Nor does the answer of step 2 change. -/
theorem evt_end (hE : EnvKind C.E) {x : XJ P} {b : Bool} (h : Evt C eq W x b) : instOf C W.s1.h C.S.evtP x = b := by
  obtain ⟨s, _, _, s', _, _, g1, g2, hc, hb⟩ := h
  rw [← hb]
  cases ho : isObj x with
  | false => cases x <;> first | rfl | cases ho
  | true =>
    have hr := cls_real (by rw [hc]; simp) ho
    have h1 := goes_kind hE g1
    exact instOf_kept (goes_kind hE g2) (getProto_kept h1 hr).2.2 _

end unique

/-! ### Warnings -/

/-- The run emits no warning. -/
def MuteAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := p.All (fun r => r.mem.warns = h.warns)

theorem MuteAt.bind {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Ev MuteAt (f a)) (hm : Ev MuteAt m) : Ev MuteAt (M.bind m f) := by
  intro h
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact Prg.All.imp (fun (r : Res P β) (a1 : r.mem.warns = h'.warns) => (a1.trans hr : r.mem.warns = h.warns)) _ (hf a h')
  | err e h' => exact hr

/-- The user functions emit no warning: they take no snapshot of a value that cannot be cloned, and do nothing else that warns. A hypothesis about the program. -/
structure Mute (E : Env P) : Prop where
  fns : ∀ f t args, Ev MuteAt (E.fns f t args)
  toPrim : ∀ v, Ev MuteAt (E.toPrim v)

theorem prm_mute {E : Env P} (hE : Mute E) : Prm E MuteAt where
  pure := fun _ h => rfl
  typeError := fun h => rfl
  rangeError := fun h => rfl
  bind := .bind
  getH := fun h => rfl
  getS := fun s h => by unfold M.getS; split <;> exact fun _ => rfl
  peekS := fun s h _ => rfl
  setS := fun s v h _ => by dsimp only; split <;> rfl
  setSrc := fun s v h _ => by dsimp only; split <;> rfl
  createProp := fun i k v h => MuteAt.bind (m := M.newSrc v _) (f := fun s => M.bind (addSource i k s) (fun _ => M.pure s))
    (fun s => .bind (fun _ h => rfl) (fun h => by unfold addSource; split <;> rfl)) (fun h => rfl) h
  check := fun s h => by unfold checkMutation; split <;> (try split) <;> (try split) <;> rfl
  proxify := fun v h => by
    unfold proxify proxifyO mkProxyO
    split
    · rfl
    · split <;> rfl
  nested := fun born v h => by
    dsimp only
    unfold proxifyO mkProxyO
    split
    · rfl
    · split <;> rfl
  newVar := fun v h => rfl
  objSet := fun i k v h => by unfold objSet; split <;> rfl
  objDel := fun i k h => by unfold objDel; split <;> rfl
  fns := hE.fns
  toPrim := hE.toPrim

theorem goes_mute {C : Ctx P} (hE : Mute C.E) {eq : Nat → SV P → SV P → Bool} {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') : s'.h.warns = s.h.warns :=
  goes_rel (R := fun h h' => h'.warns = h.warns) (fun _ => rfl) (fun _ _ _ a b => b.trans a) (prm_mute hE) (fun hm h => all_attempt (Q := fun h' => h'.warns = h.warns) (hm h))
    (fun h p σ hp => Prg.All.exec eq σ p hp) g

theorem mute_attempt {α : Type} {m : M P α} (hm : Ev MuteAt m) : Ev MuteAt (attempt m) := fun h => all_attempt (Q := fun h' => h'.warns = h.warns) (hm h)

/-- **A snapshot for which `warn` is false emits no warning**, whatever it copies, and whether it completes or throws. -/
theorem mute_snapshot {C : Ctx P} (hE : Mute C.E) (v : XJ P) : Ev MuteAt (snapshot C false v) := by
  refine MuteAt.bind (fun q h => ?_) (Prm.clone (prm_mute hE) mute_attempt _ _ _ _)
  show h.warns ++ _ = h.warns
  simp

/-- A snapshot keeps the kinds of the objects. -/
theorem kind_snapshot {C : Ctx P} (hE : EnvKind C.E) (w : Bool) (v : XJ P) : Ev KindAt (snapshot C w v) := by
  refine KindAt.bind (fun q h => ?_) (Prm.clone (prm_kind hE) (fun hm h => all_attempt (hm h)) _ _ _ _)
  refine ⟨fun _ r hr => ⟨r, hr, rfl, rfl⟩, fun i o ho => ⟨o, ?_, rfl⟩⟩
  show (h.objs ++ _)[i]? = _
  exact getElem?_app _ _ ho

/-! ### The state that a snapshot reads -/

theorem exec_still (eq : Nat → SV P → SV P → Bool) {α : Type} : ∀ (p : Prg (SV P) α) (σ : Nat → SV P), Prg.Act.written (p.exec eq σ).2.1 = [] → (p.exec eq σ).2.2 = σ
  | .ret _, _, _ => rfl
  | .get s k, σ, h => exec_still eq (k (σ s)) σ h
  | .peek s k, σ, h => exec_still eq (k (σ s)) σ h
  | .set s v k, σ, h => by simp [Prg.exec, Prg.Act.written] at h

/-- When a snapshot writes no source, every read of it is from the state that the program had when the snapshot started. -/
theorem still {C : Ctx P} {eq : Nat → SV P → SV P → Bool} {s s' : Cf P} {B : Acts P} (g : Goes C eq s B s') (hw : Prg.Act.written B = []) : s'.σ = s.σ := by
  induction g with
  | refl s => rfl
  | step o r _ ih =>
    rw [Pkg04State08.written_append, List.append_eq_nil_iff] at hw
    refine (ih hw.2).trans ?_
    have := exec_still eq _ _ (by unfold Run at r; rw [r]; exact hw.1)
    unfold Run at r; rw [r] at this
    exact this

end SvelteReactivity.Pkg04State11
