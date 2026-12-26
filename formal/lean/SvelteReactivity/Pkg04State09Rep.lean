/-
  Annex D.1, package 04-state-09: what an array state proxy holds, and what every operation keeps.

  * `PLaws`, `Base`: the laws of the Number oracle and of the environment that the theorems use.
  * `Later`: the memory after an operation of the same run: proxies keep their target, their [[Version]] and their sources, and the objects outside the runtime are unchanged.
  * `Img`: a value that a state proxy holds stands for a value of an ordinary array: it is that value, or a state proxy whose target it is.
  * `RepR`: the state proxy `i` holds the contents of the ordinary array `A`; `RepR.new`: a new state proxy holds the contents of its target.

  Clause references: sec-state-proxy-records, sec-createstateproxy, sec-stateproxyget, sec-reactivity-owned-sources, sec-state-proxy-arrays.
-/
import SvelteReactivity.Pkg04State09

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08
open SvelteReactivity.Pkg04State05 (delVal cur MayWrite setTo setTo_ne cur_setTo svEq_obj)
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays Stays StaysAt prm_stays bind_ok changes_or_same)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### The hypotheses -/

/-- The laws of Numbers and of StrictEquals on primitives that the theorems use (ECMA-262 7.1.6, 7.1.7, 7.2.16): the Number of a natural number below 2³² converts to it, and StrictEquals is symmetric
  and transitive and finds only primitives equal that convert to the same length. -/
structure PLaws (O : POracle P) : Prop where
  natU32 : ∀ n, n < 2 ^ 32 → O.toU32 (O.ofNat n) = n
  natIs : ∀ n, n < 2 ^ 32 → O.numIs (O.ofNat n) n = true
  u32 : ∀ p, O.toU32 p < 2 ^ 32
  eqU32 : ∀ p q, O.strictEq p q = true → O.toU32 p = O.toU32 q
  symm : ∀ p q, O.strictEq p q = true → O.strictEq q p = true
  trans : ∀ p q r, O.strictEq p q = true → O.strictEq q r = true → O.strictEq p r = true

/-- The environment: ordinary objects, the invariants of Proxy objects, [[Equals]] of the sources, and user functions that perform operations of the runtime. -/
structure Base (E : Env P) (eq : Nat → SV P → SV P → Bool) : Prop where
  laws : TLaws E.T
  inv : E.inv = ecma E.O
  eqs : ∀ s v w, eq s v w = svEq E.O v w
  good : EnvGood E
  fresh : EnvFresh E
  stays : EnvStays E
  keeps : EnvKeeps E
  prim : PLaws E.O

/-! ### What every operation keeps -/

/-- Every end of the run is of the same run of the reaction. -/
def KeepsAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := p.All (fun r => SameRun h r.mem)

theorem prm_keeps (hE : EnvKeeps E) : Prm E KeepsAt where
  pure := fun a => Keeps.pure a
  typeError := Keeps.throw _
  rangeError := Keeps.throw _
  bind := fun hf hm => Keeps.bind hm hf
  getH := Keeps.getH
  getS := Keeps.getS
  peekS := Keeps.peekS
  setS := Keeps.setS
  setSrc := fun s v h _ => by dsimp only; split <;> exact SameRun.refl h
  createProp := keeps_createProp
  check := keeps_checkMutation
  proxify := keeps_proxify E
  nested := fun born v h => keeps_proxifyO E _ v h
  newVar := fun v h => Keeps.newSrc v _ h
  objSet := fun i k v h => by unfold Pkg04State05.objSet; split <;> exact ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_refl _, fun _ hs => .inl hs⟩
  objDel := fun i k h => by unfold Pkg04State05.objDel; split <;> exact ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_refl _, fun _ hs => .inl hs⟩
  fns := hE.fns
  toPrim := hE.toPrim

section prm
variable {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Prm E W)
include L

theorem prm_verify (b : Bool) : Ev W (verify b : M P Unit) := by unfold verify; split; exact L.pure _; exact L.typeError
theorem prm_put (s : Nat) {c : M P (XJ P)} (hc : Ev W c) : Ev W (put E s c) := L.bind (fun _ => L.setSrc _ _) hc
theorem prm_storeOld (s : Nat) {c : M P (XJ P)} (hc : Ev W c) : Ev W (storeOld E s c) := L.bind (fun _ => L.bind (fun _ => L.pure _) (prm_put L s hc)) (L.peekS _)
theorem prm_storeNew (i : Nat) (k : PKey) (v : XJ P) : Ev W (storeNew E i k v) := L.bind (fun s => prm_put L s (L.proxify v)) (L.createProp _ _ _)

theorem prm_grow (i : Nat) (k : PKey) : Ev W (grow E i k) := by
  refine L.bind (fun h => ?_) L.getH
  split
  · exact L.bind (fun _ => L.bumpVersion _) (L.extendLen _ _)
  · exact L.pure _

theorem prm_setTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : Ev W (setTail E i r k v has0) := by
  refine L.bind (fun has => L.bind (fun h => L.bind (fun _ => ?_) (L.callSetter _ _ _ _ _)) L.getH) ?_
  · split
    · exact L.pure _
    · exact prm_grow L i k
  · split
    · refine L.bind (fun h => ?_) L.getH
      split
      · exact L.bind (fun _ => L.pure _) (prm_storeNew L i k v)
      · exact L.pure _
    · exact prm_storeOld L _ (L.nested _ _)

theorem prm_cut (i : Nat) (r : PR P) (n : Nat) : Ev W (cut E i r n) := by
  refine L.bind (fun l => L.bind (fun b => ?_) (L.truncate _ _)) ?_
  · split
    · exact L.bumpVersion _
    · exact L.pure _
  · split
    · exact L.peekS _
    · exact L.pure _

theorem prm_setY (i : Nat) (k : PKey) (v : XJ P) : Ev W (setY E i k v) := by
  intro h
  unfold setY
  split
  · exact L.pure _ h
  · refine (?_ : Ev W _) h
    refine L.bind (fun _ => L.bind (fun h => ?_) L.getH) (L.check _)
    split
    · exact L.bind (fun n => L.bind (fun _ => prm_setTail L _ _ _ _ _) (prm_cut L _ _ _)) (L.toLen _)
    · exact prm_setTail L _ _ _ _ _

theorem prm_setValY (o : XJ P) (k : PKey) (v : XJ P) : Ev W (setValY E o k v) := by
  unfold setValY
  split
  · refine L.bind (fun _ => L.bind (fun h => ?_) L.getH) (prm_setY L _ _ _)
    split
    · exact prm_verify L _
    · exact L.pure _
  · split
    · exact L.objSet _ _ _
    · exact L.pure _

theorem prm_phas (i : Nat) (k : PKey) : Ev W (phas E i k) := by
  intro h
  unfold phas
  split
  · exact L.pure _ h
  · rename_i r hr
    dsimp only
    refine (?_ : Ev W (M.bind _ _)) h
    refine L.bind (fun has h1 => ?_) ?_
    · dsimp only
      split
      · refine (?_ : Ev W _) h1
        refine L.bind (fun s => L.bind (fun _ => L.pure _) (L.getS _)) ?_
        split
        · exact L.pure _
        · exact L.bind (fun _ => L.createProp _ _ _) (L.initial _ _ _ _)
      · exact L.pure _ h1
    · split
      · exact L.bind (fun _ => L.pure _) (L.peekS _)
      · exact L.pure _

theorem prm_vHas (o : XJ P) (k : PKey) : Ev W (vHas E o k) := by
  intro h
  unfold vHas
  split
  · exact prm_phas L _ _ h
  · exact L.pure _ h

end prm

/-- An operation of the runtime: every property that its steps have and that sequencing keeps. -/
def Fit (E : Env P) {α : Type} (m : M P α) : Prop := Ev (GoodAt E) m ∧ Ev FreshAt m ∧ Ev StaysAt m ∧ Ev KeepsAt m

theorem fit_of (hB : Base E eq) {α : Type} {m : M P α} (hm : ∀ {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop}, Prm E W → Ev W m) : Fit E m :=
  ⟨hm (prm_good hB.good), hm (prm_fresh hB.fresh), hm (prm_stays hB.stays), hm (prm_keeps hB.keeps)⟩

/-- The memory after operations of the same run that change no object outside the runtime. -/
structure Later (h h' : H P) : Prop where
  stays : Stays h h'
  run : SameRun h h'
  tgt : ∀ j r, prxAt h j = some r → ∃ r', prxAt h' j = some r' ∧ r'.target = r.target
  objs : h'.objs = h.objs

theorem Later.refl (h : H P) : Later h h := ⟨.refl h, .refl h, fun _ r hr => ⟨r, hr, rfl⟩, rfl⟩

theorem Later.trans {h1 h2 h3 : H P} (a : Later h1 h2) (b : Later h2 h3) : Later h1 h3 :=
  ⟨a.stays.trans b.stays, a.run.trans b.run, fun j r hr => by
    obtain ⟨r2, h2, e2⟩ := a.tgt j r hr
    obtain ⟨r3, h3, e3⟩ := b.tgt j r2 h2
    exact ⟨r3, h3, e3.trans e2⟩, b.objs.trans a.objs⟩

theorem Fit.later {α : Type} {m : M P α} (hf : Fit E m) {h : H P} {σ σ' : Nat → SV P} {res : Res P α} {A : List (Prg.Act (SV P))} (he : (m h).exec eq σ = (res, A, σ')) (hk : Ok E h σ)
    (ho : res.mem.objs = h.objs) : Later h res.mem ∧ Ok E res.mem σ' := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have a1 := Prg.All.exec eq σ _ (f1 h hk.wf)
  have a3 := Prg.All.exec eq σ _ (f3 h)
  have a4 := Prg.All.exec eq σ _ (f4 h)
  have a2 := hk.op (eq := eq) (f1 h) (f2 h)
  rw [he] at a1 a2 a3 a4
  exact ⟨⟨a3, a4, fun j r hr => by obtain ⟨r', h1, h2, _⟩ := a1.2.prx j r hr; exact ⟨r', h1, h2⟩, ho⟩, a2⟩

theorem Later.may {h h' : H P} (hl : Later h h') {s : Nat} (hw : MayWrite s h) : MayWrite s h' := by
  unfold MayWrite checkMutation at hw ⊢
  rw [hl.run.rx, hl.run.untrack]
  cases hr : h.rx with
  | none => rfl
  | some q =>
    simp only [hr] at hw ⊢
    split
    · rfl
    · rename_i h1
      simp only [h1, ite_false] at hw
      split
      · rename_i h2
        by_cases h3 : s ∈ h.owned
        · exact absurd (hl.run.owned _ h3) h2.2
        · simp only [h2.1, h3, not_false_eq_true, and_self, ite_true] at hw; cases hw
      · rfl

theorem Later.cur {h h' : H P} (hl : Later h h') {σ σ' : Nat → SV P} {x : Nat} (hx : x < h.nsrc) (he : σ' x = σ x) : cur h' σ' x = cur h σ x := cur_same (hl.stays.inits x hx) he

/-! ### Values -/

/-- An object that is not a state proxy. -/
def IsObj : XJ P → Prop
  | .undef | .prim _ | .prx _ => False
  | _ => True

/-- The value `u` that a state proxy holds stands for the value `v` of an ordinary array: it is `v`, or a primitive that StrictEquals finds equal to it (`0` and `-0`), or a state proxy whose target is
  `v` (sec-createstateproxy). -/
def Img (O : POracle P) (h : H P) (u v : XJ P) : Prop := Pkg04State08.Same O u v ∨ ∃ n r, u = .prx n ∧ prxAt h n = some r ∧ r.target = v ∧ IsObj v

theorem Img.refl (O : POracle P) (h : H P) (v : XJ P) : Img O h v v := .inl (.inl rfl)

theorem Img.later {O : POracle P} {h h' : H P} (hl : Later h h') {u v : XJ P} (hi : Img O h u v) : Img O h' u v := by
  rcases hi with h1 | ⟨n, r, h1, h2, h3⟩
  · exact .inl h1
  · obtain ⟨r', h4, h5⟩ := hl.tgt n r h2
    exact .inr ⟨n, r', h1, h4, h5.trans h3.1, h3.2⟩

theorem same_obj_left {O : POracle P} {u v : XJ P} (h : Pkg04State08.Same O u v) (hu : ∀ p, u ≠ .prim p) : u = v := by
  rcases h with rfl | h
  · rfl
  · cases v <;> cases u <;> simp_all [xjEq]

theorem same_trans {O : POracle P} (hO : PLaws O) {x u v : XJ P} (h1 : Pkg04State08.Same O x u) (h2 : Pkg04State08.Same O u v) : Pkg04State08.Same O x v := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · refine .inr ?_
      cases v <;> cases u <;> cases x <;> simp_all [xjEq]
      exact hO.trans _ _ _ h2 h1

theorem Img.same {O : POracle P} (hO : PLaws O) {h : H P} {x u v : XJ P} (h1 : Pkg04State08.Same O x u) (h2 : Img O h u v) : Img O h x v := by
  rcases h2 with h2 | ⟨n, r, rfl, h3, h4⟩
  · exact .inl (same_trans hO h1 h2)
  · exact .inr ⟨n, r, h1.obj (fun p hp => (by cases hp)), h3, h4⟩

theorem not_prim {h : H P} {v : XJ P} (hp : Proxyable E h v) : ∀ p, v ≠ .prim p := by rintro p rfl; rcases hp.2 with h | h <;> cases h

theorem isObj {h : H P} {v : XJ P} (hp : Proxyable E h v) : IsObj v := by
  cases v <;> first | trivial | (rcases hp.2 with h | h <;> cases h) | (exact absurd hp.1 (by simp [isStateProxy]))

theorem Img.isU {O : POracle P} {h : H P} {u v : XJ P} (hi : Img O h u v) : isU u = isU v := by
  rcases hi with (rfl | h1) | ⟨n, r, rfl, h2, h3⟩
  · rfl
  · cases u <;> cases v <;> simp_all [xjEq, Pkg04State09.isU]
  · cases v <;> first | rfl | exact h3.2.elim

/-- The state proxy that CreateStateProxy makes for a value, or the value (sec-createstateproxy). -/
structure Wrap (E : Env P) (h h' : H P) (v pv : XJ P) : Prop where
  kept : ¬ Proxyable E h v → pv = v
  made : Proxyable E h v → ∃ n r', pv = .prx n ∧ prxAt h' n = some r' ∧ r'.target = v

theorem Wrap.img {h h' : H P} {u v pv : XJ P} (hw : Wrap E h h' u pv) (hl : Later h h') (hi : Img E.O h u v) : Img E.O h' pv v := by
  by_cases hp : Proxyable E h u
  · obtain ⟨n, r', h1, h2, h3⟩ := hw.made hp
    rcases hi with h4 | ⟨m, r, rfl, _, _⟩
    · have h5 := same_obj_left h4 (not_prim hp)
      exact .inr ⟨n, r', h1, h2, h3.trans h5, by rw [← h5]; exact isObj hp⟩
    · exact absurd hp.1 (by simp [isStateProxy])
  · rw [hw.kept hp]; exact hi.later hl

theorem Wrap.deep {h h' : H P} {v pv : XJ P} (hw : Wrap E h h' v pv) (ho : h'.objs = h.objs) : ¬ Proxyable E h' pv := by
  have he : ∀ w, Proxyable E h' w ↔ Proxyable E h w := fun w => by unfold Proxyable; rw [ho]
  rw [he]
  by_cases hp : Proxyable E h v
  · obtain ⟨n, r', h1, _⟩ := hw.made hp
    rw [h1]; exact fun h2 => absurd h2.1 (by simp [isStateProxy])
  · rw [hw.kept hp]; exact hp

/-! ### Contents -/

/-- The value of a source of a property, if the property is present. -/
def slotV : SV P → Option (XJ P)
  | .js v => some v
  | _ => none

/-- The element of a state proxy at the key `k`: the value of its source, or, before the key has a source, of the target. -/
def elem (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) : Option (XJ P) :=
  match srcOf r.sources k with
  | some s => slotV (cur h σ s)
  | none => match tGop E h.objs r.target k with
    | some (.data v _ _ _) => some v
    | _ => none

/-- Two optional values are both absent, or present and related. -/
def OptR {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem OptR.imp {α β : Type} {R S : α → β → Prop} {a : Option α} {b : Option β} (h : OptR R a b) (hi : ∀ a b, R a b → S a b) : OptR S a b := by
  cases a <;> cases b <;> first | trivial | exact h.elim | exact hi _ _ h

theorem OptR.isSome {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β} (h : OptR R a b) : a.isSome = b.isSome := by
  cases a <;> cases b <;> first | rfl | exact h.elim

/-- The target is an ordinary array (ECMA-262 10.4.2): it is extensible, its `length` is writable, its elements are writable, enumerable and configurable data properties, and its prototypes have
  no property whose name is an index. -/
structure ArrT (E : Env P) (os : List (HObj P)) (t : XJ P) : Prop where
  ext : tExt E t = true
  len : ∃ v e c, tGop E os t .length = some (.data v true e c)
  own : ∀ n d, tGop E os t (.idx n) = some d → ∃ v, d = .data v true true true
  inh : ∀ n, tHas E os t (.idx n) = (tGop E os t (.idx n)).isSome

/-- The primitive that the source of `length` holds is the Number of the length `n`, or one that StrictEquals finds equal to it. -/
def LenIs (O : POracle P) (q : P) (n : Nat) : Prop := q = O.ofNat n ∨ O.strictEq (O.ofNat n) q = true

theorem LenIs.u32 {O : POracle P} (hO : PLaws O) {q : P} {n : Nat} (hn : n < 2 ^ 32) (h : LenIs O q n) : O.toU32 q = n := by
  rcases h with rfl | h
  · exact hO.natU32 n hn
  · rw [← hO.eqU32 _ _ h, hO.natU32 n hn]

/-- The state proxy `i`, whose record is `r`, holds the contents of the ordinary array `A` (sec-state-proxy-arrays): the source of `length` holds its length, and each element stands for that of `A`.
  `deep`: no source holds a plain object or an array that is not a state proxy. -/
structure RepR (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (A : Arr (XJ P)) : Prop where
  rec_ : prxAt h i = some r
  arr : r.isArray = true
  tgt : ArrT E h.objs r.target
  len : ∃ ls q, srcOf r.sources .length = some ls ∧ cur h σ ls = .js (.prim q) ∧ LenIs E.O q A.len
  small : A.len < 2 ^ 32
  els : ∀ n, OptR (Img E.O h) (elem E h σ r (.idx n)) (A.el n)
  wf : ∀ n, A.len ≤ n → A.el n = none
  vals : ∀ n s, srcOf r.sources (.idx n) = some s → cur h σ s = .missing ∨ ∃ v, cur h σ s = .js v ∧ ¬ Proxyable E h v

/-- The state of a run in which a program may change the array state proxy `i`, whose contents are `A`: a memory of the runtime (`Ok`), and CheckMutation of the proxy passes (outside
  reactions, in an effect, or in a reaction that created the array itself). -/
structure Holding (E : Env P) (i : Nat) (h : H P) (σ : Nat → SV P) (A : Arr (XJ P)) : Prop where
  ok : Ok E h σ
  rep : ∃ r, RepR E h σ i r A ∧ MayWrite r.version h

/-- Two keys of a proxy that differ do not share the source. -/
theorem src_ne {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k k' : PKey} {s s' : Nat} (hs : srcOf r.sources k = some s) (hs' : srcOf r.sources k' = some s')
    (hne : k ≠ k') : s ≠ s' := by rintro rfl; exact hne (hk.inj hr hs hs')

theorem len_ne (n : Nat) : PKey.length ≠ .idx n := by unfold PKey.length; exact fun h => (by cases h)

theorem elem_same {h h' : H P} {σ σ' : Nat → SV P} {r r' : PR P} {k : PKey} (hs : srcOf r'.sources k = srcOf r.sources k) (ht : r'.target = r.target) (ho : h'.objs = h.objs)
    (hv : ∀ s, srcOf r.sources k = some s → cur h' σ' s = cur h σ s) : elem E h' σ' r' k = elem E h σ r k := by
  unfold elem
  rw [hs, ht, ho]
  cases hc : srcOf r.sources k with
  | none => rfl
  | some s => simp only [hv s hc]

theorem ArrT.untracked {h : H P} {r : PR P} (ht : ArrT E h.objs r.target) (n : Nat) : tHas E h.objs r.target (.idx n) = false ∨ tracked E h.objs r.target (.idx n) = true := by
  cases hg : tGop E h.objs r.target (.idx n) with
  | none => exact .inl (by rw [ht.inh, hg]; rfl)
  | some d => obtain ⟨v, rfl⟩ := ht.own n d hg; exact .inr (by simp [tracked, hg])

theorem ArrT.elem {h : H P} {r : PR P} (ht : ArrT E h.objs r.target) {σ : Nat → SV P} {n : Nat} (hs : srcOf r.sources (.idx n) = none) :
    (elem E h σ r (.idx n)).isSome = (tGop E h.objs r.target (.idx n)).isSome := by
  unfold Pkg04State09.elem
  simp only [hs]
  cases hg : tGop E h.objs r.target (.idx n) with
  | none => rfl
  | some d => obtain ⟨v, rfl⟩ := ht.own n d hg; rfl

theorem RepR.had {h : H P} {σ : Nat → SV P} {i : Nat} {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) (n : Nat) : had E h σ r (.idx n) = (A.el n).isSome := by
  rw [← (R.els n).isSome]
  cases hs : srcOf r.sources (.idx n) with
  | none => rw [R.tgt.elem hs]; simp only [Pkg04State08.had, hs]
  | some s =>
    simp only [Pkg04State08.had, elem, hs]
    rcases R.vals n s hs with h1 | ⟨v, h1, _⟩ <;> rw [h1] <;> simp [slotV]

/-! ### The first read of an element -/

theorem first_wrap {h h' : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} {v : XJ P} {e c : Bool}
    (hd : tGop E h.objs r.target k = some (.data v true e c)) (hh : tHas E h.objs r.target k = true)
    (he : M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init) h = .ret (.ok s h')) : ∃ pv, cur h' σ s = .js pv ∧ Wrap E h h' v pv := by
  have hg : tGet E r.target k r.target h = .ret (.ok v h) := by simp only [tGet, hd]; rfl
  obtain ⟨pv, h1, e1, ht⟩ := proxifyO_took (E := E) (ownAs h r.born) v h
  have hf1 : Fresh h1 σ := by
    have := fresh_proxifyO E (ownAs h r.born) v (fun _ _ _ => true) σ h hf
    rw [e1] at this; exact this
  obtain ⟨h2, e2, hm⟩ := createProp_made (P := P) k (.js pv) (ht.prx i r hr)
  have : createProp i k (.js pv) h1 = .ret (.ok s h') := by
    simp only [initial, hh, ite_true, M.bind_eq, M.pure_eq, M.bind, hg, Prg.bind, e1, M.pure] at he
    exact he
  rw [e2] at this
  injection this with this
  injection this with h3 h4
  subst h3 h4
  refine ⟨pv, hm.new hf1, ht.kept, fun hp => ?_⟩
  obtain ⟨h5, h6, r', h7, h8, _⟩ := ht.made hp
  have hne : h.prx.length ≠ i := by rintro h9; rw [h9, hr] at h6; cases h6
  exact ⟨_, r', h5, by rw [hm.others _ hne]; exact h7, h8⟩

/-- What a read of the element `n` leaves: its source `s`, found or created (`Seen`), and, when it was created for an element of the target, CreateStateProxy of that element. -/
structure Read1 (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (n s : Nat) (h' : H P) : Prop where
  seen : Seen E h σ i r (.idx n) s h'
  wrap : srcOf r.sources (.idx n) = none → ∀ v e c, tGop E h.objs r.target (.idx n) = some (.data v true e c) → ∃ pv, cur h' σ s = .js pv ∧ Wrap E h h' v pv
  made : srcOf r.sources (.idx n) = none → M.bind (initial E r.born r.target (.idx n) (tHas E h.objs r.target (.idx n))) (fun init => createProp i (.idx n) init) h = .ret (.ok s h')

theorem first_read (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (ht : ArrT E h.objs r.target) {n : Nat} (hs : srcOf r.sources (.idx n) = none) :
    ∃ s h', M.bind (initial E r.born r.target (.idx n) (tHas E h.objs r.target (.idx n))) (fun init => createProp i (.idx n) init) h = .ret (.ok s h') ∧ Read1 E h σ i r n s h' := by
  obtain ⟨s, h', e1, h1⟩ := first_seen (E := E) hT hf hr hs (ht.untracked n)
  exact ⟨s, h', e1, h1, fun _ v e c hd => first_wrap hf hr hd (tHas_of_gop E hT h _ _ _ hd) e1, fun _ => e1⟩

/-- **StateProxyGet of an element** (sec-stateproxyget): one Get, of the source of the element. -/
theorem get_read1 (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (ht : ArrT E h.objs r.target) (n : Nat) :
    ∃ s h' l, Read1 E h σ i r n s h' ∧ Reads eq (pget E i (.idx n)) h σ (decode (cur h' σ s)) h' l ∧ (Watch h r → l = [s]) := by
  have fin : ∀ {s h'}, Seen E h σ i r (.idx n) s h' → ∃ l, Reads eq (M.bind (M.getS s) (fun v => M.pure (decode v))) h' σ (decode (cur h' σ s)) h' l ∧ (Watch h r → l = [s]) := by
    intro s h' hs
    by_cases hw : Watch h r
    · obtain ⟨a, b⟩ := hs.watched hw
      exact ⟨[s] ++ [], .bind (.get σ a b) (.ret rfl σ), fun _ => rfl⟩
    · obtain ⟨l, hl⟩ := Reads.getAny (eq := eq) s h' σ
      exact ⟨l ++ [], .bind hl (.ret rfl σ), fun h => absurd h hw⟩
  cases hs : srcOf r.sources (.idx n) with
  | some s =>
    obtain ⟨l, ⟨A, e, c⟩, b⟩ := fin (.refl hr hs)
    exact ⟨s, h, l, ⟨.refl hr hs, fun h => (by rw [hs] at h; cases h), fun h => (by rw [hs] at h; cases h)⟩, ⟨A, by simp only [pget, hr, hs]; exact e, c⟩, b⟩
  | none =>
    obtain ⟨s, h', e1, h1⟩ := first_read (E := E) hT hf hr ht hs
    have hc : (!(tHas E h.objs r.target (.idx n)) || tracked E h.objs r.target (.idx n)) = true := by rcases ht.untracked n with h | h <;> simp [h]
    obtain ⟨l, ⟨A, e, c⟩, b⟩ := fin h1.seen
    refine ⟨s, h', l, h1, ⟨A, ?_, c⟩, b⟩
    rw [← e]
    have : pget E i (.idx n) h = M.bind (M.bind (initial E r.born r.target (.idx n) (tHas E h.objs r.target (.idx n))) (fun init => createProp i (.idx n) init))
        (fun s => M.bind (M.getS s) (fun v => M.pure (decode v))) h := by
      rw [Pkg04State08.bind_assoc]
      simp only [pget, hr, hs, hc, ite_true]
    rw [this]
    unfold M.bind at e1 ⊢
    rw [e1]; rfl

/-- **StateProxyHas of an element** (sec-stateproxyhas): in a reaction one Get, of the source of the element; outside reactions, an element without a source is looked up in the target. -/
theorem has_read1 (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (ht : ArrT E h.objs r.target) (n : Nat)
    (hk : (srcOf r.sources (.idx n)).isSome = true ∨ h.rx.isSome = true) :
    ∃ s h' l, Read1 E h σ i r n s h' ∧ Reads eq (phas E i (.idx n)) h σ (decide (cur h' σ s ≠ .missing)) h' l ∧ (Watch h r → l = [s]) := by
  obtain ⟨s, h', l, a, b, c⟩ := has_reads (eq := eq) hT hf hr (hk.imp id (fun h1 => ⟨h1, ht.untracked n⟩))
  have key : srcOf r.sources (.idx n) = none → Read1 E h σ i r n s h' := fun hs => ?_
  · exact ⟨s, h', l, ⟨a, fun hs => (key hs).wrap hs, fun hs => (key hs).made hs⟩, b, c⟩
  obtain ⟨s1, h1, e1, h2⟩ := first_read (E := E) hT hf hr ht hs
  have hrx : h.rx.isSome = true := hk.resolve_left (by rw [hs]; exact Bool.noConfusion)
  have hc : (inReaction h && (!(tHas E h.objs r.target (.idx n)) || tracked E h.objs r.target (.idx n))) = true := by
    unfold inReaction; rcases ht.untracked n with h | h <;> simp [h, hrx]
  -- the memory at the end is that after the source was created
  obtain ⟨A, e2, _⟩ := b
  obtain ⟨l2, A2, e3, _⟩ := Reads.getAny (eq := eq) s1 h1 σ
  have : (phas E i (.idx n) h).exec eq σ = (.ok (if cur h1 σ s1 = .missing then false else tHas E h.objs r.target (.idx n)) h1, A2 ++ [], σ) := by
    have h5 : phas E i (.idx n) h = M.bind (M.bind (initial E r.born r.target (.idx n) (tHas E h.objs r.target (.idx n))) (fun init => createProp i (.idx n) init))
        (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else tHas E h.objs r.target (.idx n)))) h := by
      simp only [phas, hr, hs, Option.isSome_none, Bool.false_or, M.bind, M.pure, Prg.bind, hc, ite_true]
    rw [h5]
    unfold M.bind at e1 ⊢
    rw [e1]
    exact (bind_ok (f := fun v => M.pure (if v = .missing then false else tHas E h.objs r.target (.idx n))) e3)
  rw [this] at e2
  have h6 : h1 = h' := by
    have := congrArg (fun x : Res P Bool × _ × _ => x.1.mem) e2
    exact this
  subst h6
  have h7 : s1 = s := by
    have p1 := h2.seen.rec_; have p2 := a.rec_
    rw [p1] at p2
    have := congrArg (fun x : Option (PR P) => x.bind (fun r => srcOf r.sources (.idx n))) p2
    simp only [Option.bind_some, h2.seen.srcOf, a.srcOf] at this
    exact Option.some.inj this
  subst h7
  exact h2

/-- A read of an element keeps the contents. -/
theorem RepR.read {h h' : H P} {σ : Nat → SV P} {i : Nat} {r : PR P} {A : Arr (XJ P)} (R : RepR E h σ i r A) (hk : Ok E h σ) {n s : Nat} (hs : Read1 E h σ i r n s h') (hl : Later h h') :
    RepR E h' σ i { r with sources := addKey r.sources (.idx n) s } A := by
  have hcur : ∀ {k x}, srcOf r.sources k = some x → cur h' σ x = cur h σ x := fun hx => hs.seen.cur _ (hk.src R.rec_ hx)
  have hpr : ∀ w, Proxyable E h' w ↔ Proxyable E h w := fun w => by unfold Proxyable; rw [hl.objs]
  have hkeep : ∀ m, (m ≠ n ∨ (srcOf r.sources (.idx n)).isSome = true) → srcOf (addKey r.sources (.idx n) s) (.idx m) = srcOf r.sources (.idx m) := by
    intro m hm
    by_cases h1 : m = n
    · subst h1
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hm.resolve_left (fun h => h rfl))
      rw [addKey_some ht]
    · exact addKey_ne (fun h => h1 (by cases h; rfl))
  have hnew : ∀ m, ¬ (m ≠ n ∨ (srcOf r.sources (.idx n)).isSome = true) → m = n ∧ srcOf r.sources (.idx n) = none := by
    intro m hm
    refine ⟨Classical.byContradiction (fun h => hm (.inl h)), ?_⟩
    cases h1 : srcOf r.sources (.idx n) with
    | none => rfl
    | some t => exact absurd (.inr (by rw [h1]; rfl)) hm
  -- the source that was created
  have hval : srcOf r.sources (.idx n) = none → (tGop E h.objs r.target (.idx n) = none ∧ cur h' σ s = .missing) ∨
      ∃ v pv, tGop E h.objs r.target (.idx n) = some (.data v true true true) ∧ cur h' σ s = .js pv ∧ Wrap E h h' v pv := by
    intro h1
    cases hg : tGop E h.objs r.target (.idx n) with
    | none => exact .inl ⟨rfl, (hs.seen.val h1).2 (by rw [R.tgt.inh, hg]; rfl)⟩
    | some d =>
      obtain ⟨v, rfl⟩ := R.tgt.own n d hg
      obtain ⟨pv, h2, h3⟩ := hs.wrap h1 v _ _ hg
      exact .inr ⟨v, pv, rfl, h2, h3⟩
  refine ⟨hs.seen.rec_, R.arr, by rw [hl.objs]; exact R.tgt, ?_, R.small, fun m => ?_, R.wf, fun m x hx => ?_⟩
  · obtain ⟨ls, q, h1, h2, h3⟩ := R.len
    exact ⟨ls, q, by rw [← h1]; exact addKey_ne (len_ne n), (hcur h1).trans h2, h3⟩
  · by_cases hm : m ≠ n ∨ (srcOf r.sources (.idx n)).isSome = true
    · rw [elem_same (h := h) (σ := σ) (r := r) (r' := { r with sources := addKey r.sources (.idx n) s }) (hkeep m hm) rfl hl.objs (fun x hx => hcur hx)]
      exact (R.els m).imp (fun _ _ h => h.later hl)
    · obtain ⟨rfl, h1⟩ := hnew m hm
      have h2 := R.els m
      unfold elem at h2 ⊢
      simp only [h1] at h2
      simp only [hs.seen.srcOf]
      rcases hval h1 with ⟨h3, h4⟩ | ⟨v, pv, h3, h4, h5⟩
      · rw [h4]; rw [h3] at h2
        cases ha : A.el m with
        | none => trivial
        | some w => rw [ha] at h2; exact h2.elim
      · rw [h4]; rw [h3] at h2
        cases ha : A.el m with
        | none => rw [ha] at h2; exact h2.elim
        | some w => rw [ha] at h2; exact h5.img hl h2
  · by_cases hm : m ≠ n ∨ (srcOf r.sources (.idx n)).isSome = true
    · have h1 : srcOf r.sources (.idx m) = some x := by rw [← hkeep m hm]; exact hx
      rw [hcur h1]
      rcases R.vals m x h1 with h2 | ⟨v, h2, h3⟩
      · exact .inl h2
      · exact .inr ⟨v, h2, by rw [hpr]; exact h3⟩
    · obtain ⟨rfl, h1⟩ := hnew m hm
      have : s = x := by have h2 := hs.seen.srcOf; exact Option.some.inj (h2.symm.trans hx)
      subst this
      rcases hval h1 with ⟨_, h4⟩ | ⟨v, pv, _, h4, h5⟩
      · exact .inl h4
      · exact .inr ⟨pv, h4, h5.deep hl.objs⟩

/-! ### A new array -/

/-- The contents of an ordinary array outside the runtime, or created by the program: its elements as they are. -/
def arrOf (E : Env P) (os : List (HObj P)) (t : XJ P) : Arr (XJ P) :=
  ⟨tLen E os t, fun n => match tGop E os t (.idx n) with | some (.data v _ _ _) => some v | _ => none⟩

/-- Every array that a program of the runtime creates is such a target, when no array inherits an index. -/
theorem ArrT.ord {os : List (HObj P)} {j : Nat} {props : List (PKey × XJ P)} {n : Nat} (ho : os[j]? = some (.ord true props n)) (hp : ∀ n, E.T.has E.T.arrProto (.idx n) = false) : ArrT E os (.ho j) where
  ext := rfl
  len := ⟨.prim (E.O.ofNat n), false, false, by simp only [tGop, ho, and_self, ite_true]⟩
  own := fun m d hd => by
    simp only [tGop, ho, (Ne.symm (len_ne m) : PKey.idx m ≠ .length), and_false, ite_false] at hd
    cases h1 : propOf props (.idx m) with
    | none => rw [h1] at hd; cases hd
    | some v => rw [h1] at hd; cases hd; exact ⟨v, rfl⟩
  inh := fun m => by simp only [tHas, hoProto, ho, hp, Bool.or_false]

/-- **A new state proxy holds the contents of its target** (sec-createstateproxy): `$state(t)` for an ordinary array `t`. -/
theorem RepR.new (hO : PLaws E.O) {h h' : H P} {σ : Nat → SV P} (hk : Ok E h σ) (own : Bool) {t : XJ P} (ht : ArrT E h.objs t) (hn : tLen E h.objs t < 2 ^ 32)
    (hw : ∀ n, tLen E h.objs t ≤ n → tGop E h.objs t (.idx n) = none) {i : Nat} (he : mkProxyO E own t true h = .ret (.ok (.prx i) h')) :
    ∃ r, RepR E h' σ i r (arrOf E h.objs t) := by
  have hf := hk.fresh
  have e1 : mkProxyO E own t true h = .ret (.ok (.prx h.prx.length) { h with
      nsrc := h.nsrc + 1 + 1
      owned := if own then (if own then h.owned ++ [h.nsrc] else h.owned) ++ [h.nsrc + 1] else (if own then h.owned ++ [h.nsrc] else h.owned)
      inits := (h.inits ++ [(h.nsrc, .ver 0)]) ++ [(h.nsrc + 1, .js (.prim (E.O.ofNat (tLen E h.objs t))))]
      prx := h.prx ++ [⟨t, [(PKey.length, h.nsrc + 1)], h.nsrc, true, if own then h.run else 0⟩] }) := by
    simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true]
    rfl
  rw [e1] at he
  injection he with he
  injection he with h1 h2
  injection h1 with h1
  subst h1 h2
  have hc : cur { h with
      nsrc := h.nsrc + 1 + 1
      owned := if own then (if own then h.owned ++ [h.nsrc] else h.owned) ++ [h.nsrc + 1] else (if own then h.owned ++ [h.nsrc] else h.owned)
      inits := (h.inits ++ [(h.nsrc, .ver 0)]) ++ [(h.nsrc + 1, .js (.prim (E.O.ofNat (tLen E h.objs t))))]
      prx := h.prx ++ [⟨t, [(PKey.length, h.nsrc + 1)], h.nsrc, true, if own then h.run else 0⟩] } σ (h.nsrc + 1) = .js (.prim (E.O.ofNat (tLen E h.objs t))) := by
    unfold Pkg04State05.cur M.resolve
    rw [hf.unset _ (Nat.le_succ _)]
    exact initOf_append_fresh _ _ _ (fun q hq => by
      rcases List.mem_append.1 hq with h1 | h1
      · have := hf.inits q h1; omega
      · simp at h1; subst h1; simp)
  have hnone : ∀ n, srcOf [(PKey.length, h.nsrc + 1)] (.idx n) = none := fun n => by simp [srcOf, len_ne n]
  refine ⟨⟨t, [(PKey.length, h.nsrc + 1)], h.nsrc, true, if own then h.run else 0⟩, by simp [prxAt], rfl, ht, ⟨h.nsrc + 1, _, by simp [srcOf], hc, .inl rfl⟩, hn, fun n => ?_, fun n hn => ?_, fun n s hs => ?_⟩
  · unfold elem arrOf
    simp only [hnone]
    cases tGop E h.objs t (.idx n) with
    | none => trivial
    | some d => cases d with
      | data v w e c => exact Img.refl _ _ v
      | acc => trivial
  · unfold arrOf; simp only [hw n hn]
  · rw [hnone] at hs; cases hs

end SvelteReactivity.Pkg04State09
