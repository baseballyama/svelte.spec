/-
  Annex D.1, package 04-state-07: the hypotheses about the memory hold in every memory that a program reaches.

  * `EnvOk`: the hypotheses about the user functions of a program that the theorems of this package use.
  * `Ok`: a memory is well formed (`WF`) and the numbers of the sources that will be created are free (`Fresh`).
  * `runActs_ok`: every sequence of operations keeps it.

  Clause references: sec-state-proxy-records, sec-createsource.
-/
import SvelteReactivity.Pkg04State07Ops

namespace SvelteReactivity.Pkg04State07

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays EnvSrc StaysAt prm_stays prm_src)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P}

/-- The user functions that the operations call (accessors of the targets, ToPrimitive of objects) do not write or create state and
  keep the memory well formed. A hypothesis about the program, which every function that reads no unread property of a proxy
  satisfies. -/
structure EnvOk (E : Env P) : Prop where
  foot : EnvFoot E
  stays : EnvStays E
  src : EnvSrc E
  good : EnvGood E
  fresh : EnvFresh E

/-- An operation keeps the memory well formed. -/
def GoodAt (E : Env P) {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := WF E h → p.All (fun r => WF E r.mem ∧ StateExt.Mono E h r.mem)

/-- An operation keeps the memory fresh. -/
def FreshAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := ∀ (eq : Nat → SV P → SV P → Bool) σ, Fresh h σ → Fresh (p.exec eq σ).1.mem (p.exec eq σ).2.2

theorem kindOf_lset (os : List (HObj P)) (i : Nat) (o o' : HObj P) (ho : os[i]? = some o) (hk : ∀ a p l, o = .ord a p l → ∃ p' l', o' = .ord a p' l')
    (hk' : (∀ a p l, o ≠ .ord a p l) → o' = o) (t : XJ P) : kindOf E (lset os i o') t = kindOf E os t := by
  cases t with
  | ho j =>
    by_cases hji : j = i
    · subst hji
      simp only [kindOf, lset_self os j _ o ho, ho]
      cases o with
      | ord a p l => obtain ⟨p', l', rfl⟩ := hk a p l rfl; cases a <;> rfl
      | _ => rw [hk' (fun _ _ _ h => by cases h)]
    · simp only [kindOf, lset_getElem?_ne os i j _ hji]
  | _ => rfl

theorem good_lset {h : H P} (i : Nat) {o o' : HObj P} (ho : h.objs[i]? = some o) (hk : ∀ a p l, o = .ord a p l → ∃ p' l', o' = .ord a p' l')
    (hk' : (∀ a p l, o ≠ .ord a p l) → o' = o) (hw : WF E h) : WF E { h with objs := lset h.objs i o' } ∧ StateExt.Mono E h { h with objs := lset h.objs i o' } := by
  have hk := kindOf_lset (E := E) h.objs i o o' ho hk hk'
  refine ⟨⟨hw.pos, fun j r hj => ?_, hw.srcs, hw.nodup⟩,
    ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o2 ho' => ?_, Nat.le_refl _⟩⟩
  · show kindOf E (lset h.objs i o') r.target = _
    rw [hk]; exact hw.prx j r hj
  · by_cases hji : j = i
    · subst hji
      exact ⟨o', lset_self h.objs j _ o ho, hk _⟩
    · exact ⟨o2, by show (lset h.objs i o')[j]? = _; rw [lset_getElem?_ne h.objs i j _ hji]; exact ho', hk _⟩

theorem prm_good (hE : EnvGood E) : Prm E (GoodAt E) where
  pure := fun a => Good.pure a
  typeError := Good.throw _
  rangeError := Good.throw _
  bind := fun hf hm => Good.bind hm hf
  getH := Good.getH
  getS := Good.getS
  peekS := Good.peekS
  setS := Good.setS
  setSrc := fun s v h hw c => by dsimp only; split <;> exact ⟨hw, StateExt.Mono.refl E h⟩
  createProp := good_createProp E
  check := good_checkMutation E
  proxify := good_proxify E
  nested := fun born v h => good_proxifyO E _ v h
  newVar := fun v h => Good.newSrc E v _ h
  objSet := fun i k v h hw => by
    unfold objSet
    split
    · rename_i o ho
      refine good_lset i ho (fun a p l hh => ?_) (fun hh => ?_) hw
      · subst hh
        simp only [ordSet]
        split
        · cases v <;> exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      · cases o with
        | ord a p l => exact absurd rfl (hh a p l)
        | _ => rfl
    · exact ⟨hw, StateExt.Mono.refl E h⟩
  objDel := fun i k h hw => by
    unfold objDel
    split
    · rename_i o ho
      refine good_lset i ho (fun a p l hh => ?_) (fun hh => ?_) hw
      · subst hh
        simp only [ordDel]
        split <;> exact ⟨_, _, rfl⟩
      · cases o with
        | ord a p l => exact absurd rfl (hh a p l)
        | _ => rfl
    · exact ⟨hw, StateExt.Mono.refl E h⟩
  fns := hE.fns
  toPrim := hE.toPrim

theorem prm_fresh (hE : EnvFresh E) : Prm E FreshAt where
  pure := fun a h eq σ hf => hf
  typeError := fun h eq σ hf => hf
  rangeError := fun h eq σ hf => hf
  bind := fun hf hm h eq σ hr => FreshOp.bind (fun eq σ h => hm h eq σ) (fun a eq σ h => hf a h eq σ) eq σ h hr
  getH := fun h eq σ hf => hf
  getS := fun s h eq σ => FreshOp.getS s eq σ h
  peekS := fun s h eq σ => FreshOp.peekS s eq σ h
  setS := fun s v h eq σ => FreshOp.setS s v eq σ h
  setSrc := fun s v h eq σ hf => by
    simp only [setSrc, Prg.exec]
    split
    · rename_i hc
      simp only [Prg.exec, Res.mem]
      refine ⟨fun t ht => ?_, hf.inits, hf.owned, hf.pos⟩
      have hts : t ≠ s := by have := hc.1; omega
      split
      · exact hf.unset t ht
      · rw [fset_ne _ _ hts]; exact hf.unset t ht
    · exact hf
  createProp := fun i k v h eq σ => fresh_createProp i k v eq σ h
  check := fun s h eq σ => fresh_checkMutation s eq σ h
  proxify := fun v h eq σ => fresh_proxify E v eq σ h
  nested := fun born v h eq σ => fresh_proxifyO E _ v eq σ h
  newVar := fun v h eq σ => FreshOp.newSrc v _ eq σ h
  objSet := fun i k v h eq σ hf => by unfold objSet; split <;> exact ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩
  objDel := fun i k h eq σ hf => by unfold objDel; split <;> exact ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩
  fns := fun f t args h eq σ => hE.fns f t args eq σ h
  toPrim := fun v h eq σ => hE.toPrim v eq σ h

/-- A memory in which a program can run. The empty memory is one (`Examples.ok_start0`), and every operation keeps it (`runActs_ok`). -/
structure Ok (E : Env P) (h : H P) (σ : Nat → SV P) : Prop where
  wf : WF E h
  fresh : Fresh h σ

variable {eq : Nat → SV P → SV P → Bool}

theorem Ok.op {α : Type} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {p : Prg (SV P) (Res P α)} (h1 : GoodAt E h p) (h2 : FreshAt h p) :
    Ok E (p.exec eq σ).1.mem (p.exec eq σ).2.2 := ⟨(Prg.All.exec eq σ p (h1 hk.wf)).1, h2 eq σ hk.fresh⟩

theorem attempt_exec {α : Type} (p : Prg (SV P) (Res P α)) (σ : Nat → SV P) :
    ((p.bind (fun r => (.ret (.ok () r.mem) : Prg (SV P) (Res P Unit)))).exec eq σ).1.mem = (p.exec eq σ).1.mem ∧
    ((p.bind (fun r => (.ret (.ok () r.mem) : Prg (SV P) (Res P Unit)))).exec eq σ).2.2 = (p.exec eq σ).2.2 := by
  rw [Prg.exec_bind]; exact ⟨rfl, rfl⟩

/-- **Every operation keeps the memory well formed and fresh.** -/
theorem act_ok (hE : EnvOk E) (a : Act P) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) :
    Ok E ((a.run E h).exec eq σ).1.mem ((a.run E h).exec eq σ).2.2 := by
  have G := prm_good hE.good
  have F := prm_fresh hE.fresh
  have at_ : ∀ {α : Type} (p : Prg (SV P) (Res P α)), GoodAt E h p → FreshAt h p →
      Ok E ((p.bind (fun r => (.ret (.ok () r.mem) : Prg (SV P) (Res P Unit)))).exec eq σ).1.mem
        ((p.bind (fun r => (.ret (.ok () r.mem) : Prg (SV P) (Res P Unit)))).exec eq σ).2.2 := fun p h1 h2 => by
    obtain ⟨e1, e2⟩ := attempt_exec (eq := eq) p σ
    rw [e1, e2]; exact hk.op h1 h2
  cases a with
  | get o k => exact at_ _ (G.vGet o k h) (F.vGet o k h)
  | set o k v => exact at_ _ (G.setVal o k v h) (F.setVal o k v h)
  | del o k => exact at_ _ (G.delVal o k h) (F.delVal o k h)
  | push o v => exact at_ _ (G.pushVal o v h) (F.pushVal o v h)
  | declare raw v => exact at_ _ (G.stateVar raw v h) (F.stateVar raw v h)
  | assign s raw v => exact at_ _ (G.setVarX s raw v h) (F.setVarX s raw v h)
  | alloc o => exact at_ _ (good_allocObj (E := E) o h) (fun eq σ => fresh_allocObj o eq σ h)
  | enter k => exact ⟨⟨hk.wf.pos, hk.wf.prx, hk.wf.srcs, hk.wf.nodup⟩, ⟨hk.fresh.unset, hk.fresh.inits, fun _ h => absurd h List.not_mem_nil, hk.fresh.pos⟩⟩
  | leave => exact ⟨⟨hk.wf.pos, hk.wf.prx, hk.wf.srcs, hk.wf.nodup⟩, ⟨hk.fresh.unset, hk.fresh.inits, fun _ h => absurd h List.not_mem_nil, hk.fresh.pos⟩⟩

/-- An operation does not throw out of the sequence. -/
theorem act_ret (a : Act P) (h : H P) (σ : Nat → SV P) : ∃ h' B σ', (a.run E h).exec eq σ = (.ok () h', B, σ') := by
  cases a <;> simp only [Act.run] <;> first
    | exact ⟨_, _, _, rfl⟩
    | (rw [Prg.exec_bind]; exact ⟨_, _, _, rfl⟩)

theorem runActs_cons (a : Act P) (as : List (Act P)) (h : H P) (σ : Nat → SV P) :
    ((runActs E (a :: as) h).exec eq σ).1.mem = ((runActs E as ((a.run E h).exec eq σ).1.mem).exec eq ((a.run E h).exec eq σ).2.2).1.mem ∧
    ((runActs E (a :: as) h).exec eq σ).2.2 = ((runActs E as ((a.run E h).exec eq σ).1.mem).exec eq ((a.run E h).exec eq σ).2.2).2.2 := by
  obtain ⟨h', B, σ', e⟩ := act_ret (E := E) (eq := eq) a h σ
  have : (runActs E (a :: as) h).exec eq σ = _ := Pkg04State06.bind_ok (f := fun _ => runActs E as) e
  rw [this, e]; exact ⟨rfl, rfl⟩

theorem runActs_ok (hE : EnvOk E) : ∀ (as : List (Act P)) {h : H P} {σ : Nat → SV P}, Ok E h σ →
    Ok E ((runActs E as h).exec eq σ).1.mem ((runActs E as h).exec eq σ).2.2
  | [], _, _, hk => hk
  | a :: as, h, σ, hk => by
    rw [(runActs_cons a as h σ).1, (runActs_cons a as h σ).2]
    exact runActs_ok hE as (act_ok hE a hk)

/-- Every operation keeps the proxies, their targets and the kind of every object. -/
theorem act_mono (hE : EnvOk E) (a : Act P) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) : StateExt.Mono E h ((a.run E h).exec eq σ).1.mem := by
  have G := prm_good hE.good
  have at_ : ∀ {α : Type} (p : Prg (SV P) (Res P α)), GoodAt E h p →
      StateExt.Mono E h ((p.bind (fun r => (.ret (.ok () r.mem) : Prg (SV P) (Res P Unit)))).exec eq σ).1.mem := fun p h1 => by
    rw [(attempt_exec (eq := eq) p σ).1]; exact (Prg.All.exec eq σ p (h1 hk.wf)).2
  cases a with
  | get o k => exact at_ _ (G.vGet o k h)
  | set o k v => exact at_ _ (G.setVal o k v h)
  | del o k => exact at_ _ (G.delVal o k h)
  | push o v => exact at_ _ (G.pushVal o v h)
  | declare raw v => exact at_ _ (G.stateVar raw v h)
  | assign s raw v => exact at_ _ (G.setVarX s raw v h)
  | alloc o => exact at_ _ (good_allocObj (E := E) o h)
  | enter k => exact ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ h => h⟩, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩
  | leave => exact ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ h => h⟩, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩

theorem runActs_mono (hE : EnvOk E) : ∀ (as : List (Act P)) {h : H P} {σ : Nat → SV P}, Ok E h σ → StateExt.Mono E h ((runActs E as h).exec eq σ).1.mem
  | [], h, _, _ => StateExt.Mono.refl E h
  | a :: as, h, σ, hk => by
    rw [(runActs_cons a as h σ).1]
    exact StateExt.Mono.trans E (act_mono hE a hk) (runActs_mono hE as (act_ok hE a hk))

/-- The prototype and IsArray of a value that is no state proxy do not change while the program runs (this package has no operation that sets
  the prototype of an ordinary object). -/
theorem kept_proto {K : Heap P} {h h' : H P} (hm : StateExt.Mono E h h') {w : XJ P} (hw : ∀ i, K.base w ≠ .prx i) (he : ∀ i, K.base w = .ho i → i < h.objs.length) :
    K.getProto h' w = K.getProto h w ∧ K.isArray h' w = K.isArray h w := by
  unfold Heap.getProto Heap.isArray
  cases hb : K.base w with
  | prx i => exact absurd hb (hw i)
  | ho i =>
    obtain ⟨o, ho⟩ : ∃ o, h.objs[i]? = some o := ⟨_, List.getElem?_eq_getElem (he i hb)⟩
    obtain ⟨o', ho', hkk⟩ := hm.objs i o ho
    simp only [kindOf, ho, ho'] at hkk
    simp only [Heap.protoO, Heap.arrO, ho, ho']
    cases o with
    | ord a p l =>
      cases o' with
      | ord a' p' l' => cases a <;> cases a' <;> simp_all
      | _ => cases a <;> simp at hkk
    | _ =>
      cases o' with
      | ord a' p' l' => cases a' <;> simp at hkk
      | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem Proxyable.mono {K : Heap P} {h h' : H P} (hm : StateExt.Mono E h h') {v : XJ P} (hK : K.Ok) (hp : Proxyable K h v) : Proxyable K h' v := by
  have hb : ∀ i, K.base v ≠ .prx i := by
    intro i hb
    cases v with
    | prx j => exact absurd hp.mark (by simp [isStateP])
    | ext a =>
      obtain ⟨b, hb'⟩ := hK.traps a ((mark_beq a).1 hp.mark)
      simp only [Heap.base] at hb; rw [hb'] at hb; cases hb
    | _ => cases hb
  have he : ∀ i, K.base v = .ho i → i < h.objs.length := by
    intro i hb
    by_cases hl : i < h.objs.length
    · exact hl
    · exfalso
      have := hp.proto
      unfold Heap.getProto at this
      rw [hb] at this
      simp only [Heap.protoO, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at this
      cases this
  exact ⟨hp.obj, hp.mark, hp.exports, hp.call, by rw [(kept_proto hm hb he).1]; exact hp.proto⟩

end SvelteReactivity.Pkg04State07
