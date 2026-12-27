/-
  Annex D.1, package 04-state-11: the requirements of sec-state-snapshot on the copy, over `Pkg04State11Taken.lean`.

  * `proxy_step`, `kept_after` (req state.snapshot.copy), `plain_keys`, `getter_value` (req state.snapshot.plain-objects).
  * `map_step`, `set_step`, `not_a_map`, `not_a_set`, `iteration_throws`, `never_copied`, `foreign_map` (req state.snapshot.map-set-detection), `new_map`, `new_set` (req state.snapshot.map-set), `new_date`,
    `new_svelte_date` (req state.snapshot.date).
  * `json_steps`, `json_copied` (req state.snapshot.tojson), `plain_not_called`, `flat_copied` (req state.snapshot.plain-tojson).
  * `cloned_obj`, `instance_copied`, `instance_flat`, `prim_copied` (req state.snapshot.structured-clone), `target_returned`, `target_kept` (req state.snapshot.event-target), `uncloneable_kept` (req state.snapshot.uncloneable).
  * `warned`, `one_warning`, `lost_recorded` (req state.snapshot.warning), `prod_silent` (req state.snapshot.warning-prod), `ignored_silent` (req state.snapshot.warning-ignored).

  Clause references: sec-state-snapshot, sec-state-snapshot-runtime, sec-snapshot, sec-snapshot-clone, sec-svelte-ignore.
-/
import SvelteReactivity.Pkg04State11Taken
import SvelteReactivity.Pkg04State07Ops

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {eq : Nat → SV P → SV P → Bool}
variable {warn : Bool} {v r : XJ P} {s s' : Cf P} {A : Acts P} {W : Whole P} {c : CV P}

/-! ### Prototype chains (req state.snapshot.map-set-detection) -/

/-- The object `p` is the object `b` or on its prototype chain. -/
inductive OnChain (K : Heap P) (p : Nat) : Nat → Prop
  | here : OnChain K p p
  | up {b c : Nat} : K.proto b = some (.ext c) → OnChain K p c → OnChain K p b

theorem strip_le {K : Heap P} (hK : K.Layered) : ∀ {a b : Nat}, K.strip a = .ext b → b ≤ a := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b h
    unfold Heap.strip at h
    split at h
    · split at h
      · rename_i c _ _ hc; exact Nat.le_trans (ih c hc h) (Nat.le_of_lt hc)
      · cases h
    · rename_i t _ hn hp
      subst h
      exact (hn b (by rfl)).elim
    · cases h; exact Nat.le_refl _

theorem proto_lt {K : Heap P} (hK : K.Layered) {a b : Nat} (h : K.proto a = some (.ext b)) : b < a := by
  unfold Heap.proto at h
  split at h
  · rename_i c hc; exact Nat.lt_of_lt_of_le (hK.proto _ _ h) (strip_le hK hc)
  · cases h

theorem up_iff {K : Heap P} (hK : K.Layered) (p : Nat) : ∀ b, up K p b = true ↔ OnChain K p b := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    unfold up
    cases hp : K.proto b with
    | none =>
      simp only [Bool.or_false, beq_iff_eq]
      exact ⟨fun h => h ▸ .here, fun h => by cases h with | here => rfl | up h _ => rw [hp] at h; cases h⟩
    | some w =>
      cases w with
      | ext c =>
        have hc := proto_lt hK hp
        simp only [hc, dite_true, Bool.or_eq_true, beq_iff_eq, ih c hc]
        exact ⟨fun h => h.elim (fun h => h ▸ .here) (.up hp), fun h => by cases h with | here => exact .inl rfl | up h h' => rw [hp] at h; cases h; exact .inr h'⟩
      | _ =>
        simp only [Bool.or_false, beq_iff_eq]
        exact ⟨fun h => h ▸ .here, fun h => by cases h with | here => rfl | up h _ => rw [hp] at h; cases h⟩

/-- `v instanceof F` for the function `F` whose `prototype` is the object `p`: `p` is on the prototype chain of `v`. -/
def Inst (C : Ctx P) (h : H P) (p : Nat) (v : XJ P) : Prop := ∃ b, protoOf C h v = some (.ext b) ∧ OnChain C.K p b

theorem inst_iff (hK : C.K.Layered) (h : H P) (p : Nat) (v : XJ P) : instOf C h p v = true ↔ Inst C h p v := by
  unfold instOf Inst
  split
  · rename_i b hb; rw [hb]; exact (up_iff hK p b).trans ⟨fun h => ⟨b, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  · rename_i hn; simp only [Bool.false_eq_true, false_iff]; rintro ⟨b, h1, _⟩; exact hn b h1

/-- **An object that is no function is copied as a Map exactly when %Map.prototype% is on its prototype chain** (req state.snapshot.map-set-detection), whatever its internal slots are, and also if it is a state proxy, an array or a plain object otherwise. -/
theorem map_step (hK : C.K.Layered) {h : H P} {v : XJ P} (ho : isObj v = true) (hf : callable C.K v = false) (hr : real C h v = true) : cls C h v = .map ↔ Inst C h C.S.mapP v := by
  rw [← inst_iff hK]
  unfold cls
  simp only [ho, hf, hr, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  cases instOf C h C.S.mapP v with
  | true => simp
  | false => simp only [Bool.false_eq_true, ite_false, iff_false]; repeat' split
             all_goals simp

/-- **A value is copied as a Set exactly when %Set.prototype% is on its prototype chain** and %Map.prototype% is not (req state.snapshot.map-set-detection). -/
theorem set_step (hK : C.K.Layered) {h : H P} {v : XJ P} (ho : isObj v = true) (hf : callable C.K v = false) (hr : real C h v = true) : cls C h v = .set ↔ Inst C h C.S.setP v ∧ ¬ Inst C h C.S.mapP v := by
  rw [← inst_iff hK, ← inst_iff hK]
  unfold cls
  simp only [ho, hf, hr, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  cases instOf C h C.S.mapP v with
  | true => simp
  | false =>
    cases instOf C h C.S.setP v with
    | true => simp
    | false => simp only [Bool.false_eq_true, ite_false, not_false_eq_true, and_true, iff_false]; repeat' split
               all_goals simp

/-- **A value is copied as a Date if %Date.prototype% is on its prototype chain** and no earlier step applies (req state.snapshot.date): step 1.f applies to it, with or without a [[DateValue]]. -/
theorem date_step (hK : C.K.Layered) {h : H P} {v : XJ P} (ho : isObj v = true) (hf : callable C.K v = false) (hr : real C h v = true) (hm : ¬ Inst C h C.S.mapP v) (hs : ¬ Inst C h C.S.setP v) (ha : C.K.isArray h v = false)
    (hp : protoOf C h v ≠ some (.ext 0)) : (cls C h v = .date ↔ Inst C h C.S.dateP v ∧ hasDate C h v = true) ∧ (cls C h v = .nodate ↔ Inst C h C.S.dateP v ∧ hasDate C h v = false) ∧ (cls C h v = .rest ↔ ¬ Inst C h C.S.dateP v) := by
  rw [← inst_iff hK] at hm hs ⊢
  unfold cls
  simp only [ho, hf, hr, ha, hp, Bool.not_eq_true _ ▸ hm, Bool.not_eq_true _ ▸ hs, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  cases instOf C h C.S.dateP v <;> cases hasDate C h v <;> simp

/-! ### State proxies, arrays and plain objects (req state.snapshot.copy, state.snapshot.plain-objects) -/

/-- What the theorems need of the realm: the objects of `K` are the oracle of the runtime, and neither %Map.prototype% nor %Set.prototype% is on the prototype chains of the plain objects and arrays. -/
structure Realm (C : Ctx P) : Prop where
  types : C.E.T = C.K.toT
  layered : C.K.Layered
  map : up C.K C.S.mapP 0 = false ∧ up C.K C.S.mapP 1 = false
  set : up C.K C.S.setP 0 = false ∧ up C.K C.S.setP 1 = false

/-- An array, or an object whose prototype is %Object.prototype%, is copied by step 1.d or 1.e. -/
theorem step_of (hR : Realm C) {h : H P} {v : XJ P} {arr : Bool} (ho : isObj v = true) (hf : callable C.K v = false) (hr : real C h v = true) (hp : protoOf C h v = some (.ext 0) ∨ (arr = true ∧ protoOf C h v = some (.ext 1)))
    (ha : C.K.isArray h v = arr) : cls C h v = if arr then .array else .plain := by
  have hi : instOf C h C.S.mapP v = false ∧ instOf C h C.S.setP v = false := by
    rcases hp with h1 | ⟨_, h1⟩ <;> simp only [instOf, h1, hR.map, hR.set, and_self]
  unfold cls
  simp only [ho, hf, hr, hi.1, hi.2, ha, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  cases arr with
  | true => rfl
  | false =>
    rcases hp with h1 | ⟨h1, _⟩
    · simp only [h1, Bool.false_eq_true, ite_false, ite_true]
    · cases h1

/-- **A state proxy whose target is an array or a plain object of the program is copied as an array or as a plain object** (req state.snapshot.copy), as its target is: [[GetPrototypeOf]] and IsArray are forwarded to the target. -/
theorem proxy_step (hR : Realm C) {h : H P} {i j : Nat} {rc : PR P} (hr : prxAt h i = some rc) (ht : rc.target = .ho j) {arr : Bool} {ps : List (PKey × XJ P)} {len : Nat} (hj : h.objs[j]? = some (.ord arr ps len)) :
    cls C h (.prx i) = (if arr then .array else .plain) ∧ cls C h (.ho j) = (if arr then .array else .plain) := by
  have hl : j < h.objs.length := some_lt hj
  constructor
  · refine step_of hR rfl rfl ?_ ?_ ?_
    · simp only [real, Heap.base, hr, ht]; simpa using hl
    · simp only [protoOf, Heap.getProto, Heap.base, hr, ht, Heap.protoO, hj]; cases arr <;> simp
    · simp only [Heap.isArray, Heap.base, hr, ht, Heap.arrO, hj]
  · refine step_of hR rfl rfl ?_ ?_ ?_
    · simp only [real, Heap.base]; simpa using hl
    · simp only [protoOf, Heap.getProto, Heap.base, hj, Heap.protoO]; cases arr <;> simp
    · simp only [Heap.isArray, Heap.base, Heap.arrO, hj]

/-- The same for a target outside the runtime, for example a frozen object, or one with an accessor. -/
theorem proxy_step_ext (hR : Realm C) {h : H P} {i a : Nat} {rc : PR P} (hr : prxAt h i = some rc) (ht : rc.target = .ext a) (hx : (C.K a).pxy = none) (hf : C.K.call a = false)
    (hp : (C.K a).proto = some (.ext 0) ∨ ((C.K a).arr = true ∧ (C.K a).proto = some (.ext 1))) :
    cls C h (.prx i) = (if (C.K a).arr then .array else .plain) ∧ cls C h (.ext a) = (if (C.K a).arr then .array else .plain) := by
  have hs := Heap.strip_self (K := C.K) hx
  constructor
  · refine step_of hR rfl rfl ?_ ?_ ?_
    · simp only [real, Heap.base, hr, ht, hs]
    · simpa only [protoOf, Heap.getProto, Heap.base, hr, ht, hs, Heap.protoO] using hp
    · simp only [Heap.isArray, Heap.base, hr, ht, hs, Heap.arrO]
  · refine step_of hR rfl hf ?_ ?_ ?_
    · simp only [real, Heap.base, hs]
    · simpa only [protoOf, Heap.getProto, Heap.base, hs, Heap.protoO] using hp
    · simp only [Heap.isArray, Heap.base, hs, Heap.arrO]

/-- **Later changes to the state do not change the snapshot** (req state.snapshot.copy). After the snapshot the program performs any reads, assignments, deletions and `push` through state proxies, assignments of
  variables and runs of reactions (`as`). Every object `t` that the snapshot made, at any depth, keeps its properties and its length, unless the program writes that object itself (`hw`). -/
theorem kept_after (hE : EnvFoot C.E) (T : Taken C eq warn v s r A s' W c) {t : Nat} (h1 : W.s1.h.objs.length ≤ t) (h2 : t < s'.h.objs.length) {as : List (Act P)}
    (hw : ∀ a ∈ as, (∀ k v, a ≠ .set (.ho t) k v) ∧ (∀ k, a ≠ .del (.ho t) k) ∧ ∀ v, a ≠ .push (.ho t) v) :
    ((runActs C.E as s'.h).exec eq s'.σ).1.mem.objs[t]? = s'.h.objs[t]? := by
  rw [List.getElem?_eq_getElem h2]
  exact target_unchanged hE hw eq s'.σ (List.getElem?_eq_getElem h2)

/-- The state and the objects that the program had are not changed by making the copies: the snapshot only adds objects (`Taken.old`), and it writes a source only if a getter, `toJSON` or an iterator of the program does. -/
theorem reads_only (T : Taken C eq warn v s r A s' W c) (hw : Prg.Act.written A = []) : s'.σ = s.σ := by
  rw [T.vals]; exact still T.goes hw

/-- **Only own enumerable properties with a String key are copied** (req state.snapshot.plain-objects): for an object that is no proxy, the keys of `plain_copied` are these. `k` is any key, also `__proto__`. -/
theorem plain_keys {x : XJ P} (hx : proxyOf C.E x = none) {ks : List PKey} (hd : Rd C eq W x (vKeys C.E x) ks) :
    During C eq W (fun h => ks = (tKeys C.E h.objs x).filter (enumK C.E h.objs x)) := by
  obtain ⟨s, A0, B, A1, s1, g0, hr, g1, _⟩ := hd.did
  have o : Op C (vKeys C.E x) := .keys x
  exact ⟨s, A0, B ++ A1, g0, (Goes.one o hr).trans g1, (Run.of_ret (keys_of hx _) hr).1⟩

/-- **The value of an accessor property is what its getter returns** (req state.snapshot.plain-objects), called with the object as `this`; the copy has a data property (`HObj.ord`) with the copy of that value. -/
theorem getter_value (hT : C.E.T = C.K.toT) {a g : Nat} (ha : proxyOf C.E (.ext a) = none) {k : PKey} {st : Option Nat} {e cf : Bool} (hg : C.K.gop a k = some (.acc (some g) st e cf)) (h : H P) :
    vGet C.E (.ext a) k h = C.E.fns g (.ext a) [] h := by
  have : tGop C.E h.objs (.ext a) k = some (.acc (some g) st e cf) := by show C.E.T.gop a k = _; rw [hT]; exact hg
  simp only [vGet, ha, tGet, this]

/-- The copy of a plain object has own data properties that are writable, enumerable and configurable, and accepts new ones: it is not frozen (req state.snapshot.plain-objects). -/
theorem copy_open (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .plain) (h : Cp C eq W x y) :
    tExt C.E y = true ∧ ∀ k d, tGop C.E s'.h.objs y k = some d → ∃ z, d = .data z true true true := by
  obtain ⟨t, ps, ks, ⟨rfl, _⟩, ht, _⟩ := plain_copied hE T hx h
  refine ⟨rfl, fun k d hd => ?_⟩
  simp only [tGop, ht] at hd
  revert hd
  cases hp : propOf ps k <;> simp
  exact fun h => ⟨_, h.symm⟩

/-! ### The content of Map, Set and Date (req state.snapshot.map-set, state.snapshot.date) -/

/-- The keys of a Map are pairwise different under SameValueZero, as they are in every [[MapData]] (ECMA-262 24.1). -/
def Distinct (C : Ctx P) (l : List (XJ P)) : Prop := l.Pairwise (fun a b => svz C C.E.O a b = false)

theorem putEntry_new {k v : XJ P} : ∀ {l : List (XJ P × XJ P)}, (∀ e ∈ l, svz C C.E.O e.1 k = false) → putEntry C k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (k', v') :: l, h => by
    simp only [putEntry, h (k', v') List.mem_cons_self, Bool.false_eq_true, ite_false, List.cons_append]
    rw [putEntry_new (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem buildMap_go : ∀ (l acc : List (XJ P × XJ P)), Distinct C ((acc ++ l).map (·.1)) → l.foldl (fun acc e => putEntry C e.1 e.2 acc) acc = acc ++ l
  | [], acc, _ => by simp
  | e :: l, acc, h => by
    have h1 : ∀ e' ∈ acc, svz C C.E.O e'.1 e.1 = false := fun e' he => by
      unfold Distinct at h
      rw [List.map_append, List.pairwise_append] at h
      exact h.2.2 _ (List.mem_map_of_mem he) _ (by simp)
    simp only [List.foldl_cons, putEntry_new h1]
    rw [buildMap_go l (acc ++ [e]) (by simpa using h)]
    simp

theorem buildMap_same {l : List (XJ P × XJ P)} (h : Distinct C (l.map (·.1))) : buildMap C l = l := by
  unfold buildMap; rw [buildMap_go l [] (by simpa using h)]; rfl

theorem buildSet_go : ∀ (l acc : List (XJ P)), Distinct C (acc ++ l) → l.foldl (fun acc x => if acc.any (fun y => svz C C.E.O y x) then acc else acc ++ [x]) acc = acc ++ l
  | [], acc, _ => by simp
  | e :: l, acc, h => by
    have h1 : acc.any (fun y => svz C C.E.O y e) = false := by
      rw [List.any_eq_false]
      intro y hy
      unfold Distinct at h
      rw [List.pairwise_append] at h
      rw [h.2.2 y hy e (by simp)]; simp
    simp only [List.foldl_cons, h1, Bool.false_eq_true, ite_false]
    rw [buildSet_go l (acc ++ [e]) (by simpa using h)]
    simp

theorem buildSet_same {l : List (XJ P)} (h : Distinct C l) : buildSet C l = l := by
  unfold buildSet; rw [buildSet_go l [] (by simpa using h)]; rfl

/-- **`new Map(x)` has the entries of the Map `x`: the same keys with the same values, in the same order** (req state.snapshot.map-set). `x` is a Map that the program made or one outside the runtime, without an own
  iterator. No entry is cloned, so a state proxy in the Map is one in the copy. -/
theorem new_map {x : XJ P} {h : H P} {l : List (XJ P × XJ P)} (hi : ownOf C.S.iter x = none) (hs : slotItems C true h x = some (flat l)) (hd : Distinct C (l.map (·.1))) : newMap C x h = .ret (.ok l h) := by
  simp only [newMap, M.bind, iterate, hi, hs, M.pure, Prg.bind, pairs_flat, buildMap_same hd]

/-- **`new Set(x)` has the elements of the Set `x`, the same values in the same order** (req state.snapshot.map-set). -/
theorem new_set {x : XJ P} {h : H P} {l : List (XJ P)} (hi : ownOf C.S.iter x = none) (hs : slotItems C false h x = some l) (hd : Distinct C l) : newSet C x h = .ret (.ok l h) := by
  simp only [newSet, M.bind, iterate, hi, hs, M.pure, Prg.bind, buildSet_same hd]

/-- **The copy of a Map outside the runtime has its entries** (req state.snapshot.map-set). -/
theorem map_same (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {a : Nat} {l : List (XJ P × XJ P)} {y : XJ P} (hx : Is C eq W (.ext a) .map) (h : Cp C eq W (.ext a) y)
    (hp : (C.K a).pxy = none) (hi : C.S.iter a = none) (hs : C.S.slot a = .map l) (hd : Distinct C (l.map (·.1))) : ∃ t, Newly W y t ∧ mapData s'.h.objs y = some l := by
  obtain ⟨t, l', h1, ⟨_, _, _, _, _, _, hr, _⟩, h3⟩ := map_copied hE T hx h
  obtain ⟨rfl, _⟩ := Run.of_ret (new_map (x := .ext a) hi (by simp only [slotItems, hp, hs]) hd) hr
  exact ⟨t, h1, h3⟩

/-- **The copy of a Set outside the runtime has its elements** (req state.snapshot.map-set). -/
theorem set_same (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {a : Nat} {l : List (XJ P)} {y : XJ P} (hx : Is C eq W (.ext a) .set) (h : Cp C eq W (.ext a) y)
    (hp : (C.K a).pxy = none) (hi : C.S.iter a = none) (hs : C.S.slot a = .set l) (hd : Distinct C l) : ∃ t, Newly W y t ∧ setData s'.h.objs y = some l := by
  obtain ⟨t, l', h1, ⟨_, _, _, _, _, _, hr, _⟩, h3⟩ := set_copied hE T hx h
  obtain ⟨rfl, _⟩ := Run.of_ret (new_set (x := .ext a) hi (by simp only [slotItems, hp, hs]) hd) hr
  exact ⟨t, h1, h3⟩

/-- **The new Date has the time value of the Date `x`** (req state.snapshot.date), whatever its own `getTime` returns, which is called once and only for its effects. -/
theorem new_date {a : Nat} {t : P} (hs : C.S.slot a = .date t) {s s' : Cf P} {d : XJ P} {B : Acts P} (hr : Run eq (newDate C (.ext a)) s d B s') : d = .prim t := by
  obtain ⟨_, _, _, _, _, r2, _⟩ := hr.bind
  exact (Run.ret (Run.congr (m' := M.pure (.prim t)) (by simp only [dateValue, hs]) r2)).1

/-- A Date that the program made. -/
theorem new_date_ho {j d : Nat} {t : XJ P} {h : H P} (hj : h.objs[j]? = some (.dateOf d)) (hd : h.objs[d]? = some (pack [t])) : newDate C (.ho j) h = .ret (.ok t h) := by
  simp only [newDate, getTime, ownOf, M.bind, M.pure, Prg.bind, dateValue, dateData, hj, unpack_pack hd, Option.bind_some, List.head?_cons, Option.getD_some]

/-- **The new Date of a `SvelteDate` has its time value, and the snapshot reads the source that holds it** (req state.snapshot.date, step 1.f of sec-snapshot-clone): in a reaction, outside `untrack`, with a Get. -/
theorem new_svelte_date {a n : Nat} (hs : C.S.slot a = .sdate n) (hg : C.S.getTime a = none) {h : H P} (σ : Nat → SV P) (hu : h.untrack = false) (ho : n ∉ h.owned) :
    Run eq (newDate C (.ext a)) ⟨h, σ⟩ (decode (M.resolve h n (σ n))) [.get n, .peek n] ⟨h, σ⟩ := by
  simp [Run, newDate, getTime, ownOf, hg, hs, dateValue, M.bind, M.getS, hu, ho, M.peekS, M.pure, Prg.bind, Prg.exec]

/-! ### Errors while iterating (req state.snapshot.map-set-detection) -/

theorem snapshot_map (hf : C.fuel ≠ 0) {h : H P} {x : XJ P} (hc : cls C h x = .map) :
    snapshot C warn x h = M.bind (M.bind (newMap C x) (fun l => M.pure (CV.node 0, (⟨[], [.map (l.map (fun e => (.val e.1, .val e.2)))], []⟩ : CSt P)))) (fun q h => .ret (.ok (out C h.objs.length q.2.ns q.1)
      { h with objs := commit C q.2.ns h.objs, warns := h.warns ++ (if warn = true ∧ q.2.unc ≠ [] then [uncloneable] else []) })) h := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  unfold snapshot M.bind
  rw [hn]
  simp only [clone, seen, ite_self, hc]
  rfl

theorem snapshot_set (hf : C.fuel ≠ 0) {h : H P} {x : XJ P} (hc : cls C h x = .set) :
    snapshot C warn x h = M.bind (M.bind (newSet C x) (fun l => M.pure (CV.node 0, (⟨[], [.set (l.map .val)], []⟩ : CSt P)))) (fun q h => .ret (.ok (out C h.objs.length q.2.ns q.1)
      { h with objs := commit C q.2.ns h.objs, warns := h.warns ++ (if warn = true ∧ q.2.unc ≠ [] then [uncloneable] else []) })) h := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  unfold snapshot M.bind
  rw [hn]
  simp only [clone, seen, ite_self, hc]
  rfl

theorem exec_err {α β : Type} {m : M P α} {f : α → M P β} {h h' : H P} {σ σ' : Nat → SV P} {e : Err} {B : Acts P} (hm : (m h).exec eq σ = (.err e h', B, σ')) : (M.bind m f h).exec eq σ = (.err e h', B, σ') := by
  unfold M.bind
  rw [Prg.exec_bind, hm]
  simp [Prg.exec]

/-- **An error thrown while iterating the value propagates** (req state.snapshot.map-set-detection): `$state.snapshot(x)` throws what the iteration of `new Map(x)` or `new Set(x)` throws, and does nothing else. `hf`: the call
  stack is not full. -/
theorem iteration_throws (hf : C.fuel ≠ 0) {h h' : H P} {σ σ' : Nat → SV P} {x : XJ P} {map : Bool} (hc : cls C h x = if map then .map else .set) {e : Err} {B : Acts P}
    (hi : (iterate C map x h).exec eq σ = (.err e h', B, σ')) : (snapshot C warn x h).exec eq σ = (.err e h', B, σ') := by
  cases map with
  | true =>
    rw [snapshot_map hf hc]
    exact exec_err (exec_err (exec_err hi))
  | false =>
    rw [snapshot_set hf hc]
    exact exec_err (exec_err (exec_err hi))

/-- **`$state.snapshot(Object.create(Map.prototype))` throws a `TypeError`** (req state.snapshot.map-set-detection), and so does the snapshot of any object with %Map.prototype% on its prototype chain that has no [[MapData]] and
  no own iterator. -/
theorem not_a_map (hf : C.fuel ≠ 0) {h : H P} {x : XJ P} (hc : cls C h x = .map) (hi : ownOf C.S.iter x = none) (hs : slotItems C true h x = none) : snapshot C warn x h = .ret (.err .typeError h) := by
  rw [snapshot_map hf hc]
  simp only [newMap, M.bind, iterate, hi, hs, M.throw, Prg.bind]

/-- The same for %Set.prototype% and [[SetData]]. -/
theorem not_a_set (hf : C.fuel ≠ 0) {h : H P} {x : XJ P} (hc : cls C h x = .set) (hi : ownOf C.S.iter x = none) (hs : slotItems C false h x = none) : snapshot C warn x h = .ret (.err .typeError h) := by
  rw [snapshot_set hf hc]
  simp only [newSet, M.bind, iterate, hi, hs, M.throw, Prg.bind]

/-- **`$state.snapshot(Object.create(Date.prototype))` throws a `TypeError`** (req state.snapshot.date), and so does the snapshot of any object with %Date.prototype% on its prototype chain that has no [[DateValue]] and no own `getTime`. -/
theorem not_a_date (hf : C.fuel ≠ 0) {h : H P} {x : XJ P} (hc : cls C h x = .nodate) (hi : ownOf C.S.getTime x = none) : snapshot C warn x h = .ret (.err .typeError h) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  unfold snapshot M.bind
  rw [hn]
  simp only [clone, seen, ite_self, hc, noDate, hi, M.bind, M.throw, Prg.bind]

/-- Neither has a completed snapshot met such an object below the argument. -/
theorem date_never_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x : XJ P} (hi : ownOf C.S.getTime x = none) (hu : Under C eq W v x) : ¬ Is C eq W x .nodate := by
  intro hx
  obtain ⟨y, hy⟩ := under_copied hu ⟨r, T.root⟩
  obtain ⟨⟨_, _, _, _, _, _, hr, _⟩, _⟩ := nodate_copied hE T hx hy
  simp [Run, noDate, hi, M.throw, Prg.exec] at hr

/-- **Such an error also ends the snapshot when the value is met below the argument** (req state.snapshot.map-set-detection): no completed snapshot has met a value whose iteration throws. -/
theorem never_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x : XJ P} {map : Bool} (hi : ∀ s l B s', ¬ Run eq (iterate C map x) s l B s') (hu : Under C eq W v x) :
    ¬ Is C eq W x (if map then .map else .set) := by
  intro hx
  obtain ⟨y, hy⟩ := under_copied hu ⟨r, T.root⟩
  cases map with
  | true =>
    obtain ⟨_, _, _, ⟨_, _, _, _, _, _, hr, _⟩, _⟩ := map_copied hE T hx hy
    obtain ⟨_, _, _, _, r1, _⟩ := hr.bind
    exact hi _ _ _ _ r1
  | false =>
    obtain ⟨_, _, _, ⟨_, _, _, _, _, _, hr, _⟩, _⟩ := set_copied hE T hx hy
    obtain ⟨_, _, _, _, r1, _⟩ := hr.bind
    exact hi _ _ _ _ r1

/-! ### `toJSON` (req state.snapshot.tojson, state.snapshot.plain-tojson) -/

/-- **Step 1.g** for an object that is no function: `toJSON` is read; if the value is callable it is read again and called with the object as `this`. -/
theorem json_steps {x : XJ P} (ho : isObj x = true) (hfn : callable C.K x = false) {s s' : Cf P} {o : Option (XJ P)} {B : Acts P} (h : Run eq (jsonOf C x) s o B s') :
    ∃ f B1 s1, Run eq (vGet C.E x PKey.toJSON) s f B1 s1 ∧ ((callable C.K f = false ∧ o = none) ∨
      (callable C.K f = true ∧ ∃ g B2 s2 w B3, Run eq (vGet C.E x PKey.toJSON) s1 g B2 s2 ∧ Run eq (callFn C g x) s2 w B3 s' ∧ o = some w)) := by
  unfold jsonOf at h
  simp only [ho, hfn, Bool.not_false, Bool.and_self, ite_true] at h
  obtain ⟨f, B1, s1, B2, r1, r2, _⟩ := h.bind
  refine ⟨f, B1, s1, r1, ?_⟩
  cases hc : callable C.K f with
  | false => simp only [hc, Bool.false_eq_true, ite_false] at r2; exact .inl ⟨rfl, (Run.ret r2).1⟩
  | true =>
    simp only [hc, ite_true] at r2
    obtain ⟨g, B3, s2, B4, r3, r4, _⟩ := r2.bind
    obtain ⟨w, B5, s3, B6, r5, r6, _⟩ := r4.bind
    obtain ⟨e, _, rfl⟩ := Run.ret r6
    exact .inr ⟨rfl, g, B3, s2, w, B5, r3, r5, e⟩

/-- The object `x`, which is no function, has the callable `toJSON` property `f`, own or inherited, a data property. -/
def HasJSON (C : Ctx P) (x : XJ P) (f : Nat) : Prop := (isObj x = true ∧ callable C.K x = false) ∧ C.K.call f = true ∧ ∀ h, vGet C.E x PKey.toJSON h = .ret (.ok (.ext f) h)

/-- Step 1.g gives nothing for the value `x`: it is no object, it is a function (step 1), or it has no callable `toJSON` property. -/
def NoJSON (C : Ctx P) (x : XJ P) : Prop := isObj x = false ∨ callable C.K x = true ∨ ∀ h, ∃ f, vGet C.E x PKey.toJSON h = .ret (.ok f h) ∧ callable C.K f = false

/-- **Step 1 does not apply to a function** (req state.snapshot.uncloneable, state.snapshot.tojson): steps 2 to 5 do, whatever its prototype chain and its `toJSON` property are. -/
theorem fun_step {h : H P} {a : Nat} (hf : C.K.call a = true) (hr : real C h (.ext a) = true) : cls C h (.ext a) = .rest ∧ NoJSON C (.ext a) := by
  refine ⟨?_, .inr (.inl hf)⟩
  have : callable C.K (.ext a) = true := hf
  unfold cls
  simp only [isObj, hr, this, Bool.true_eq_false, ite_false, ite_true]

/-- `HasJSON` and `NoJSON` for the objects outside the runtime, by their prototype chains. -/
theorem ext_json (hT : C.E.T = C.K.toT) {a : Nat} (ha : proxyOf C.E (.ext a) = none) :
    (∀ f w e cf, C.K.chain a PKey.toJSON = some (.data (.ext f) w e cf) → C.K.call f = true → C.K.call a = false → HasJSON C (.ext a) f) ∧ (C.K.chain a PKey.toJSON = none → NoJSON C (.ext a)) := by
  have key : ∀ d, C.K.chain a PKey.toJSON = d → ∀ h, vGet C.E (.ext a) PKey.toJSON h = (match d with
      | some (.data v _ _ _) => M.pure v | some (.acc (some g) _ _ _) => C.E.fns g (.ext a) [] | _ => M.pure .undef) h := by
    intro d hd h
    have h1 : tGop C.E h.objs (.ext a) PKey.toJSON = C.K.gop a PKey.toJSON := by show C.E.T.gop a _ = _; rw [hT]; rfl
    have h2 : tInh C.E h.objs (.ext a) PKey.toJSON = if (C.K.gop a PKey.toJSON).isSome then none else C.K.chain a PKey.toJSON := by show C.E.T.inh a _ = _; rw [hT]; rfl
    simp only [vGet, ha, tGet, h1, h2]
    cases hg : C.K.gop a PKey.toJSON with
    | some d' => rw [Heap.chain_own hg] at hd; subst hd; rfl
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, hd]; rfl
  exact ⟨fun f w e cf hc hf ha => ⟨⟨rfl, ha⟩, hf, fun h => by rw [key _ hc h]; rfl⟩, fun hc => .inr <| .inr fun h => ⟨.undef, by rw [key _ hc h]; rfl, rfl⟩⟩

theorem json_has {x : XJ P} {f : Nat} (hj : HasJSON C x f) (h : H P) : jsonOf C x h = M.bind (C.E.fns (C.S.code f) x []) (fun w => M.pure (some w)) h := by
  obtain ⟨⟨h1, h0⟩, h2, h3⟩ := hj
  have c1 : callable C.K (.ext f) = true := h2
  have c2 : callFn C (.ext f) x = C.E.fns (C.S.code f) x [] := by simp only [callFn, h2, ite_true]
  simp only [jsonOf, h1, h0, Bool.not_false, Bool.and_self, ite_true]
  unfold M.bind
  rw [h3]
  simp only [Prg.bind, c1, ite_true, M.bind, h3, c2]

theorem json_no {x : XJ P} (hj : NoJSON C x) (h : H P) : jsonOf C x h = .ret (.ok none h) := by
  unfold jsonOf
  rcases hj with h1 | h1 | h1
  · simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false]; rfl
  · simp only [h1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]; rfl
  · cases ho : isObj x && !callable C.K x with
    | false => simp only [Bool.false_eq_true, ite_false]; rfl
    | true =>
      obtain ⟨f, h2, h3⟩ := h1 h
      simp only [ite_true, M.bind, h2, Prg.bind, h3, Bool.false_eq_true, ite_false]; rfl

/-- **An object that is no function, plain object, array, Map, Set or Date and has a callable `toJSON` is replaced by the copy of what `toJSON()` returned** (req state.snapshot.tojson), also if it is an EventTarget (req
  state.snapshot.event-target). `w` is that value, and `y` its copy. -/
theorem json_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} {f : Nat} (hx : Is C eq W x .rest) (hj : HasJSON C x f) (h : Cp C eq W x y) :
    ∃ w, Did C eq W (jsonOf C x) (some w) ∧ Cp C eq W w y ∧ ∃ s1 B s2, Run eq (C.E.fns (C.S.code f) x []) s1 w B s2 := by
  rcases rest_copied hE T hx h with ⟨w, hd, hw⟩ | ⟨⟨_, _, _, _, _, _, hr, _⟩, _⟩
  · refine ⟨w, hd, hw, ?_⟩
    obtain ⟨s1, _, _, _, _, _, hr, _⟩ := hd
    obtain ⟨w', B1, s2, _, r1, r2, _⟩ := (Run.congr (json_has hj _) hr).bind
    obtain ⟨e, _, _⟩ := Run.ret r2
    cases e
    exact ⟨s1, B1, s2, r1⟩
  · obtain ⟨_, _, _, _, _, r2, _⟩ := (Run.congr (json_has hj _) hr).bind
    exact absurd (Run.ret r2).1 (by simp)

/-- **Step 1.g is not applied to a plain object** (req state.snapshot.plain-tojson), nor to an array, a Map, a Set or a Date: `toJSON` is not called by it. `plain_copied` says what is done instead: the property is copied like any other. -/
theorem plain_not_called (hE : EnvKind C.E) {x : XJ P} {k : Cls} (hx : Is C eq W x k) (hk : k ≠ .rest ∧ k ≠ .void) : ¬ Is C eq W x .rest :=
  fun h => hk.1 (is_unique hE hx h hk.2 (by simp))

/-! ### Values that Clone returns unchanged -/

/-- Clone returns the value `x` itself, wherever it meets it, and does nothing else; `u` says whether it puts `x` in `uncloned`. -/
def Leaf (C : Ctx P) (x : XJ P) (u : Bool) : Prop :=
  ∀ n h (st : CSt P), seen st.cl x = none → clone C (n + 2) x none st h = .ret (.ok (.val x, { st with unc := st.unc ++ (if u then [x] else []) }) h)

theorem rest_clone {x : XJ P} {h : H P} (hc : cls C h x = .rest) (hj : NoJSON C x) {n : Nat} {st : CSt P} (hs : seen st.cl x = none) :
    clone C (n + 1) x none st h = if instOf C h C.S.evtP x then .ret (.ok (.val x, st) h) else M.bind (structured C st.ns.length n x) (fun r => match r with
      | some q => M.pure (q.1, { st with ns := st.ns ++ q.2 })
      | none => M.pure (.val x, { st with unc := st.unc ++ [x] })) h := by
  simp only [clone, hs, ite_self, hc, M.bind, json_no hj, Prg.bind]
  split <;> rfl

/-- **An EventTarget without a callable `toJSON` is returned as it is** (req state.snapshot.event-target): `$state.snapshot(x)` is `x`, it emits no warning, and it does nothing else. -/
theorem target_returned (hf : C.fuel ≠ 0) {h : H P} {x : XJ P} (hc : cls C h x = .rest) (hj : NoJSON C x) (he : instOf C h C.S.evtP x = true) : snapshot C warn x h = .ret (.ok x h) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  unfold snapshot M.bind
  rw [hn, rest_clone hc hj rfl]
  simp [he, Prg.bind, out, commit]
  cases h; rfl

/-- **An EventTarget without a callable `toJSON` that is met below the argument is kept at its position, and is not in `uncloned`** (req state.snapshot.event-target). -/
theorem target_kept (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .rest) (hj : NoJSON C x) (he : instOf C W.s1.h C.S.evtP x = true) (h : Cp C eq W x y) :
    y = x ∧ x ∉ W.st.unc := by
  constructor
  · rcases rest_copied hE T hx h with ⟨w, ⟨_, _, _, _, _, _, hr, _⟩, _⟩ | ⟨_, h | ⟨h, _⟩⟩
    · exact absurd (Run.of_ret (json_no hj _) hr).1 (by simp)
    · exact h.2
    · rw [he] at h; cases h
  · intro hu
    have := evt_end hE (T.unc x hu).2.2.2.1
    rw [he] at this; cases this

/-! ### Structured cloning (req state.snapshot.structured-clone) -/

/-- The clone `y` of the value `x` in the run `W'` of structured cloning, as a value of the memory. -/
def SCp (C : Ctx P) (W W' : Whole P) (x y : XJ P) : Prop := ∃ c, SVal C W' x c ∧ y = out C W.s1.h.objs.length W.st.ns c

/-- A list of values and the list of their clones. -/
def SCps (C : Ctx P) (W W' : Whole P) (l zs : List (XJ P)) : Prop := zs.length = l.length ∧ ∀ (i : Nat) z z', l[i]? = some z → zs[i]? = some z' → SCp C W W' z z'

/-- What the structured clone `y` of the object `x` is, by the internal slots of `x`: an array or a plain object, whatever the prototype of `x` is, with one property for each own enumerable String key of `x`, whose value is the clone of the
  value read of it; a Map or a Set with the clones of its entries or elements; a Date with its time value; or the clone of an object with other internal slots. -/
inductive SObj (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W W' : Whole P) (os : List (HObj P)) (x y : XJ P) : Prop
  | ord {t len : Nat} {arr : Bool} {ps : List (PKey × XJ P)} {ks : List PKey} : During C eq W' (fun h => shape C h x = .ord arr) → Newly W y t → os[t]? = some (.ord arr ps len) → Did C eq W' (lenOf C arr x) len →
      Did C eq W' (vKeys C.E x) ks → ps.map (·.1) = ks → (∀ k z', (k, z') ∈ ps → ∃ z, Did C eq W' (vGet C.E x k) z ∧ SCp C W W' z z') → SObj C eq W W' os x y
  | map {t : Nat} {l : List (XJ P × XJ P)} {zs : List (XJ P)} : During C eq W' (fun h => shape C h x = .map l) → Newly W y t → mapData os y = some (pairs zs) → SCps C W W' (flat l) zs → SObj C eq W W' os x y
  | set {t : Nat} {l zs : List (XJ P)} : During C eq W' (fun h => shape C h x = .set l) → Newly W y t → setData os y = some zs → SCps C W W' l zs → SObj C eq W W' os x y
  | date {t : Nat} {d : XJ P} : During C eq W' (fun h => shape C h x = .date) → Newly W y t → Did C eq W' (dateValue C x) d → dateData os y = some d → SObj C eq W W' os x y
  | blob {a n : Nat} : During C eq W' (fun h => shape C h x = .blob a) → y = .ext (C.S.twin a n) → SObj C eq W W' os x y

theorem SVals.scps {W' : Whole P} : ∀ {l : List (XJ P)} {cs : List (CV P)}, SVals C W' l cs → SCps C W W' l (cs.map (out C W.s1.h.objs.length W.st.ns))
  | _, _, .nil => ⟨rfl, fun _ _ _ h _ => by simp at h⟩
  | _, _, .cons h1 h2 => by
    obtain ⟨a, b⟩ := h2.scps
    refine ⟨by simp only [List.map_cons, List.length_cons, a], fun i z z' hz hz' => ?_⟩
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hz hz'
      subst hz; subst hz'; exact ⟨_, h1, rfl⟩
    | succ i => exact b i z z' (by simpa using hz) (by simpa using hz')

theorem SProps.keys {W' : Whole P} {x : XJ P} : ∀ {ks : List PKey} {ps : List (PKey × CV P)}, SProps C eq W' x ks ps → ps.map (·.1) = ks
  | _, _, .nil => rfl
  | _, _, .cons _ _ h => by simp only [List.map_cons, h.keys]

theorem SProps.vals {W' : Whole P} {x : XJ P} : ∀ {ks : List PKey} {ps : List (PKey × CV P)}, SProps C eq W' x ks ps → ∀ q ∈ ps, ∃ z, Did C eq W' (vGet C.E x q.1) z ∧ SVal C W' z q.2
  | _, _, .nil, _, h => (by cases h)
  | _, _, .cons h1 h2 h3, q, h => (List.mem_cons.1 h).elim (fun e => by rw [e]; exact ⟨_, h1, h2⟩) (h3.vals q)

theorem pairs_map {α β : Type} (f : α → β) : ∀ l : List α, (pairs l).map (fun e => (f e.1, f e.2)) = pairs (l.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp only [pairs, List.map_cons, pairs_map f l]

theorem pairs_flat_pairs {α : Type} : ∀ l : List α, pairs (flat (pairs l)) = pairs l := fun l => pairs_flat _

theorem node_out {j : Nat} {nd : Nd P} (hn : W.st.ns[j]? = some nd) (h : ∀ a, nd ≠ .host a) : out C W.s1.h.objs.length W.st.ns (.node j) = .ho (W.s1.h.objs.length + j) := by
  simp only [out, hn]
  cases nd <;> first | rfl | exact absurd rfl (h _)

/-- **Structured cloning gives new objects, at every depth** (req state.snapshot.structured-clone). `W'` is the run of it (`structured_post`). -/
theorem cloned_obj (T : Taken C eq warn v s r A s' W c) {W' : Whole P} {b : Nat} (hb : Block W.st.ns b W'.st.ns) (he : ∀ y d, seen W'.st.cl y = some d → SEnt C eq b W' y d) {x y : XJ P} (ho : isObj x = true)
    (h : SCp C W W' x y) : SObj C eq W W' s'.h.objs x y := by
  obtain ⟨d, hv, rfl⟩ := h
  cases hv with
  | undef => cases ho
  | prim => cases ho
  | obj _ hs =>
    cases he _ _ hs with
    | date hd ht hn =>
      have hn := hb _ _ hn
      have e := node_out (C := C) (W := W) hn (fun _ => by simp)
      refine .date hd ⟨e, Nat.le_add_right _ _⟩ ht ?_
      rw [e]
      simp only [dateData, T.node hn, Nd.obj, unpack_pack (T.data hn)]; rfl
    | blob hd hn =>
      have hn := hb _ _ hn
      exact .blob (n := W.s1.h.objs.length + (b + _)) hd (by simp only [out, hn]; rfl)
    | map hd hv hn =>
      have hn := hb _ _ hn
      have e := node_out (C := C) (W := W) hn (fun _ => by simp)
      refine .map hd ⟨e, Nat.le_add_right _ _⟩ ?_ hv.scps
      rw [e]
      simp only [mapData, T.node hn, Nd.obj, unpack_pack (T.data hn), Option.map_some, pairs_flat, pairs_map]
    | set hd hv hn =>
      have hn := hb _ _ hn
      have e := node_out (C := C) (W := W) hn (fun _ => by simp)
      refine .set hd ⟨e, Nat.le_add_right _ _⟩ ?_ hv.scps
      rw [e]
      simp only [setData, T.node hn, Nd.obj, unpack_pack (T.data hn)]
    | ord hd hl hk hp hn =>
      have hn := hb _ _ hn
      have e := node_out (C := C) (W := W) hn (fun _ => by simp)
      refine .ord hd ⟨e, Nat.le_add_right _ _⟩ (T.node hn) hl hk (by rw [List.map_map]; exact hp.keys) (fun k z' hq => ?_)
      obtain ⟨q', a, e⟩ := List.mem_map.1 hq
      cases e
      obtain ⟨z, a1, a2⟩ := hp.vals q' a
      exact ⟨z, a1, q'.2, a2, rfl⟩

/-- **The other objects are replaced by their structured clone, or kept if structured cloning throws** (req state.snapshot.structured-clone, state.snapshot.uncloneable): objects without a callable `toJSON` that are no EventTarget. -/
theorem other_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .rest) (hj : NoJSON C x) (he : instOf C W.s1.h C.S.evtP x = false) (h : Cp C eq W x y) :
    (∃ W', Goes C eq W'.s0 W'.A W'.s1 ∧ SCp C W W' x y ∧ ∀ z z', isObj z = true → SCp C W W' z z' → SObj C eq W W' s'.h.objs z z') ∨ (y = x ∧ x ∈ W.st.unc ∧ ∃ b n, Did C eq W (structured C b n x) none) := by
  rcases rest_copied hE T hx h with ⟨w, ⟨_, _, _, _, _, _, hr, _⟩, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h | ⟨b, n, h1, h2, h3⟩⟩⟩
  · exact absurd (Run.of_ret (json_no hj _) hr).1 (by simp)
  · rw [he] at h; cases h
  · obtain ⟨b, n, d, l, ⟨_, _, _, _, _, _, hr, _⟩, hb, rfl⟩ := h
    obtain ⟨W', e1, e2, e3, rfl, h5, h6⟩ := structured_post hr
    refine .inl ⟨W', ?_, ⟨d, h5, rfl⟩, fun z z' ho hz => cloned_obj T hb h6 ho hz⟩
    subst e1; subst e2; subst e3
    -- the run of structured cloning is a sequence of the same operations
    unfold structured at hr
    obtain ⟨a, B1, s1, B2, r1, r2, e⟩ := hr.bind
    obtain ⟨h, rfl, h7⟩ := Run.ret r2
    cases a with
    | none => cases h
    | some q => rw [e, h7, List.append_nil]; exact (serial_post (C := C) (eq := eq) b n x _ _ _ _ _ r1).1
  · exact .inr ⟨h2, h3, b, n, h1⟩

/-- **A class instance, or an object with a `null` prototype, becomes a plain object with its own enumerable properties** (req state.snapshot.structured-clone): `x` is an object outside the runtime without internal slots, with any
  prototype and no callable `toJSON`. Its copy is a new object of the memory (whose prototype is %Object.prototype%) with exactly the own enumerable String keys of `x`; the value of a data property is the clone of its value. Or structured cloning
  threw, and `x` is kept. -/
theorem instance_copied (hE : EnvKind C.E) (hT : C.E.T = C.K.toT) (T : Taken C eq warn v s r A s' W c) {a : Nat} {y : XJ P} (hx : Is C eq W (.ext a) .rest) (hj : NoJSON C (.ext a))
    (he : instOf C W.s1.h C.S.evtP (.ext a) = false) (ha : proxyOf C.E (.ext a) = none) (hs : C.S.slot a = .none) (h : Cp C eq W (.ext a) y) :
    (∃ W' t ps len, Newly W y t ∧ s'.h.objs[t]? = some (.ord (C.K a).arr ps len) ∧
      (∀ k, k ∈ ps.map (·.1) ↔ k.isStr = true ∧ ∃ d, C.K.gop a k = some d ∧ (match d with | .data _ _ e _ => e | .acc _ _ e _ => e) = true) ∧
      ∀ k z w e cf z', C.K.gop a k = some (.data z w e cf) → (k, z') ∈ ps → SCp C W W' z z') ∨ (y = .ext a ∧ (.ext a) ∈ W.st.unc) := by
  rcases other_copied hE T hx hj he h with ⟨W', _, h1, h2⟩ | ⟨h1, h2, _⟩
  · refine .inl ⟨W', ?_⟩
    have nos : ∀ {Q : Shape P → Prop}, During C eq W' (fun h => Q (shape C h (.ext a))) → Q .bad ∨ Q (.ord (C.K a).arr) := by
      rintro Q ⟨s, _, _, _, _, q⟩
      simp only [shape, hs] at q
      split at q
      · exact .inl q
      · exact .inr q
    cases h2 _ _ rfl h1 with
    | @ord t len arr ps ks hd hn ho _ hk hks hp =>
      rcases nos (Q := (· = .ord arr)) hd with e | e
      · cases e
      · cases e
        refine ⟨t, ps, len, hn, ho, fun k => ?_, fun k z w e cf z' hg hq => ?_⟩
        · obtain ⟨_, _, _, _, _, _, hr, _⟩ := hk
          rw [hks]; exact ext_keys hT ha hr k
        · obtain ⟨z1, ⟨_, _, _, _, _, _, hr, _⟩, h3⟩ := hp k z' hq
          rw [(Run.of_ret (ext_data hT ha hg _) hr).1] at h3
          exact h3
    | map hd => rcases nos (Q := (· = .map _)) hd with e | e <;> cases e
    | set hd => rcases nos (Q := (· = .set _)) hd with e | e <;> cases e
    | date hd => rcases nos (Q := (· = .date)) hd with e | e <;> cases e
    | blob hd => rcases nos (Q := (· = .blob _)) hd with e | e <;> cases e
  · exact .inr ⟨h1, h2⟩

/-- **A Map of another realm is not copied by step 1.b, and is structured-cloned** (req state.snapshot.map-set-detection): it has [[MapData]], but %Map.prototype% of this realm is not on its prototype chain, so step 1.g or a later one applies to it
  (`map_step`). Its copy is a new Map with the clones of its keys and values, or it is kept if one of them cannot be cloned. -/
theorem foreign_map (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {a : Nat} {l : List (XJ P × XJ P)} {y : XJ P} (hx : Is C eq W (.ext a) .rest) (hj : NoJSON C (.ext a))
    (he : instOf C W.s1.h C.S.evtP (.ext a) = false) (hs : C.S.slot a = .map l) (h : Cp C eq W (.ext a) y) :
    (∃ W' t zs, Newly W y t ∧ mapData s'.h.objs y = some (pairs zs) ∧ SCps C W W' (flat l) zs) ∨ (y = .ext a ∧ (.ext a) ∈ W.st.unc) := by
  rcases other_copied hE T hx hj he h with ⟨W', _, h1, h2⟩ | ⟨h1, h2, _⟩
  · refine .inl ⟨W', ?_⟩
    have nos : ∀ {Q : Shape P → Prop}, During C eq W' (fun h => Q (shape C h (.ext a))) → Q .bad ∨ Q (.map l) := by
      rintro Q ⟨s, _, _, _, _, q⟩
      simp only [shape, hs] at q
      split at q
      · exact .inl q
      · exact .inr q
    cases h2 _ _ rfl h1 with
    | ord hd => rcases nos (Q := (· = .ord _)) hd with e | e <;> cases e
    | @map t l' zs hd hn hm hz =>
      rcases nos (Q := (· = .map l')) hd with e | e <;> cases e
      exact ⟨t, zs, hn, hm, hz⟩
    | set hd => rcases nos (Q := (· = .set _)) hd with e | e <;> cases e
    | date hd => rcases nos (Q := (· = .date)) hd with e | e <;> cases e
    | blob hd => rcases nos (Q := (· = .blob _)) hd with e | e <;> cases e
  · exact .inr ⟨h1, h2⟩

/-- **A Set of another realm is structured-cloned** (req state.snapshot.map-set-detection). -/
theorem foreign_set (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {a : Nat} {l : List (XJ P)} {y : XJ P} (hx : Is C eq W (.ext a) .rest) (hj : NoJSON C (.ext a))
    (he : instOf C W.s1.h C.S.evtP (.ext a) = false) (hs : C.S.slot a = .set l) (h : Cp C eq W (.ext a) y) :
    (∃ W' t zs, Newly W y t ∧ setData s'.h.objs y = some zs ∧ SCps C W W' l zs) ∨ (y = .ext a ∧ (.ext a) ∈ W.st.unc) := by
  rcases other_copied hE T hx hj he h with ⟨W', _, h1, h2⟩ | ⟨h1, h2, _⟩
  · refine .inl ⟨W', ?_⟩
    have nos : ∀ {Q : Shape P → Prop}, During C eq W' (fun h => Q (shape C h (.ext a))) → Q .bad ∨ Q (.set l) := by
      rintro Q ⟨s, _, _, _, _, q⟩
      simp only [shape, hs] at q
      split at q
      · exact .inl q
      · exact .inr q
    cases h2 _ _ rfl h1 with
    | ord hd => rcases nos (Q := (· = .ord _)) hd with e | e <;> cases e
    | @set t l' zs hd hn hm hz =>
      rcases nos (Q := (· = .set l')) hd with e | e <;> cases e
      exact ⟨t, zs, hn, hm, hz⟩
    | map hd => rcases nos (Q := (· = .map _)) hd with e | e <;> cases e
    | date hd => rcases nos (Q := (· = .date)) hd with e | e <;> cases e
    | blob hd => rcases nos (Q := (· = .blob _)) hd with e | e <;> cases e
  · exact .inr ⟨h1, h2⟩

/-! ### Values that cannot be cloned (req state.snapshot.uncloneable) -/

/-- **A value that cannot be structured-cloned is returned as it is at its position in the copy, and is in `uncloned`** (req state.snapshot.uncloneable): a function (`fun_step`; also one with a `toJSON` property, which is not called), a symbol, or an object that is no plain object, array, Map, Set or Date and
  contains one (`Un`), without a callable `toJSON` and not an EventTarget. -/
theorem uncloneable_kept (hE : EnvKind C.E) (hT : C.E.T = C.K.toT) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .rest) (hj : NoJSON C x) (he : instOf C W.s1.h C.S.evtP x = false) (hu : Un C x)
    (h : Cp C eq W x y) : y = x ∧ x ∈ W.st.unc := by
  rcases rest_copied hE T hx h with ⟨w, ⟨_, _, _, _, _, _, hr, _⟩, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h | ⟨_, _, _, h2, h3⟩⟩⟩
  · exact absurd (Run.of_ret (json_no hj _) hr).1 (by simp)
  · rw [he] at h; cases h
  · obtain ⟨b, n, d, l, ⟨_, _, _, _, _, _, hr, _⟩, _⟩ := h
    exact absurd (un_fails hT hu hr) (by simp)
  · exact ⟨h2, h3⟩

/-! ### The warning -/

/-- **The warnings of a snapshot** (step 3 of sec-snapshot): one if `warn` is true and `uncloned` is not empty, however many values it has, and none otherwise. `hM`: the functions of the program that the snapshot calls emit none. -/
theorem warned (hM : Mute C.E) (T : Taken C eq warn v s r A s' W c) : s'.h.warns = s.h.warns ++ (if warn = true ∧ W.st.unc ≠ [] then [uncloneable] else []) := by
  rw [T.mem]
  show W.s1.h.warns ++ _ = _
  rw [goes_mute hM T.goes]

/-- The snapshot meets the value `x`, which could not be cloned: it is no Map, Set, array, plain object, Date or EventTarget, it is a function or has no callable `toJSON`, and structured cloning of it throws whenever it is tried. -/
def Fails (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W : Whole P) (x : XJ P) : Prop :=
  Under C eq W W.v x ∧ Is C eq W x .rest ∧ (∀ o, Did C eq W (jsonOf C x) o → o = none) ∧ instOf C W.s1.h C.S.evtP x = false ∧ ∀ b n q, Did C eq W (structured C b n x) q → q = none

/-- Such a value is recorded. -/
theorem lost_recorded (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x : XJ P} (hx : Fails C eq W x) : x ∈ W.st.unc := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  rw [T.arg] at h1
  obtain ⟨y, hy⟩ := under_copied h1 ⟨r, T.root⟩
  rcases rest_copied hE T h2 hy with ⟨w, hd, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h | ⟨_, _, _, _, h3⟩⟩⟩
  · cases h3 _ hd
  · rw [h4] at h; cases h
  · obtain ⟨b, n, d, l, hd, _⟩ := h
    cases h5 _ _ _ hd
  · exact h3

/-- The values of `Un` are such values. -/
theorem un_fails_all (hE : EnvKind C.E) (hT : C.E.T = C.K.toT) {x : XJ P} (h1 : Under C eq W W.v x) (hx : Is C eq W x .rest) (hj : NoJSON C x) (he : instOf C W.s1.h C.S.evtP x = false) (hu : Un C x) : Fails C eq W x :=
  ⟨h1, hx, fun o ⟨_, _, _, _, _, _, hr, _⟩ => (Run.of_ret (json_no hj _) hr).1, he, fun b n q ⟨_, _, _, _, _, _, hr, _⟩ => un_fails hT hu hr⟩

/-- **In development mode a snapshot in which one or more values could not be cloned emits exactly one warning, `state_snapshot_uncloneable`, and another snapshot emits none** (req state.snapshot.warning). The call is covered by no `svelte-ignore` comment
  with that code (`hi`). When the warning is emitted, structured cloning of a value that the snapshot met threw (`Lost`); when it is not, there is no such value (`Fails`). -/
theorem one_warning (hE : EnvKind C.E) (hM : Mute C.E) (hd : C.E.dev = true) {ign : List String} (hi : ign.contains uncloneable = false) (h : Run eq (snapshotCall C ign v) s r A s') :
    ∃ W : Whole P, W.v = v ∧ W.s0 = s ∧ W.A = A ∧
      ((s'.h.warns = s.h.warns ++ [uncloneable] ∧ ∃ x, Under C eq W v x ∧ Lost C eq W x) ∨ (s'.h.warns = s.h.warns ∧ ∀ x, ¬ Fails C eq W x)) := by
  obtain ⟨W, c, T⟩ := snapshot_taken C eq h
  refine ⟨W, T.arg, T.s0, T.acts, ?_⟩
  have hw := warned hM T
  simp only [hd, hi, Bool.not_false, Bool.and_self, true_and] at hw
  cases hu : W.st.unc with
  | nil =>
    refine .inr ⟨by rw [hw, hu]; simp, fun x hx => ?_⟩
    have := lost_recorded hE T hx
    rw [hu] at this; cases this
  | cons x l => exact .inl ⟨by rw [hw, hu]; simp, x, T.unc x (by rw [hu]; exact List.mem_cons_self)⟩

/-- **One warning for a snapshot that meets a function, a symbol, or an object with one that is structured-cloned** (req state.snapshot.warning), wherever it is and however many there are. -/
theorem warns_once (hE : EnvKind C.E) (hT : C.E.T = C.K.toT) (hM : Mute C.E) (T : Taken C eq true v s r A s' W c) {x : XJ P} (h1 : Under C eq W v x) (hx : Is C eq W x .rest) (hj : NoJSON C x)
    (he : instOf C W.s1.h C.S.evtP x = false) (hu : Un C x) : s'.h.warns = s.h.warns ++ [uncloneable] := by
  have := lost_recorded hE T (un_fails_all hE hT (by rw [T.arg]; exact h1) hx hj he hu)
  rw [warned hM T, ite_eq_left ⟨rfl, fun h => by rw [h] at this; cases this⟩]

/-- **In production mode a snapshot emits no warning** (req state.snapshot.warning-prod), whatever it copies and whether it completes or throws. -/
theorem prod_silent (hM : Mute C.E) (hd : C.E.dev = false) (ign : List String) (v : XJ P) (h : H P) (σ : Nat → SV P) : ((snapshotCall C ign v h).exec eq σ).1.mem.warns = h.warns := by
  unfold snapshotCall
  rw [hd, Bool.false_and]
  exact Prg.All.exec eq σ _ (mute_snapshot hM v h)

/-- **A call that a `svelte-ignore state_snapshot_uncloneable` comment covers emits no warning** (req state.snapshot.warning-ignored), in development mode too, whatever it copies and whether it completes or throws. -/
theorem ignored_silent (hM : Mute C.E) {ign : List String} (hi : uncloneable ∈ ign) (v : XJ P) (h : H P) (σ : Nat → SV P) : ((snapshotCall C ign v h).exec eq σ).1.mem.warns = h.warns := by
  have hf : (C.E.dev && !(ign.contains uncloneable)) = false := by simp [hi]
  unfold snapshotCall
  rw [hf]
  exact Prg.All.exec eq σ _ (mute_snapshot hM v h)

end SvelteReactivity.Pkg04State11
