/-
  Annex D.1, package 04-state-11: a completed snapshot in the memory of the program (sec-snapshot).

  * `Taken`, `snapshot_taken`: a completed `$state.snapshot(v)`: what it did, the copies in the memory after it, and the warning.
  * `Cp W x y`: the value `x`, met during the snapshot, has the copy `y`.
  * `array_copied` (req state.snapshot.copy, plain-objects, array-holes), `plain_copied` (req state.snapshot.copy, plain-objects), `same_copy`, `cycle` (req state.snapshot.cycles), `map_copied`,
    `set_copied` (req state.snapshot.map-set), `date_copied` (req state.snapshot.date), `rest_copied` (steps 1.g to 5).

  Clause references: sec-snapshot, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg04State11Serial

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### The new objects of the memory -/

theorem unpack_pack {os : List (HObj P)} {d : Nat} {l : List (XJ P)} (h : os[d]? = some (pack l)) : unpack os d = some l := by
  simp only [unpack, h, pack, List.map_map]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

theorem pairs_flat {α : Type} : ∀ l : List (α × α), pairs (flat l) = l
  | [] => rfl
  | (a, b) :: l => by simp only [flat, pairs, pairs_flat l]

section commit
variable (C : Ctx P) {ns : List (Nd P)} {os : List (HObj P)}

theorem commit_old {i : Nat} (h : i < os.length) : (commit C ns os)[i]? = os[i]? := List.getElem?_append_left h

theorem commit_node {j : Nat} {nd : Nd P} (h : ns[j]? = some nd) : (commit C ns os)[os.length + j]? = some (nd.obj C os.length ns.length ns j) := by
  unfold commit
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using some_lt h), List.getElem?_mapIdx, h]
  rfl

theorem commit_data {j : Nat} {nd : Nd P} (h : ns[j]? = some nd) : (commit C ns os)[os.length + ns.length + j]? = some (nd.data C os.length ns) := by
  unfold commit
  rw [List.getElem?_append_right (by omega), show os.length + ns.length + j - os.length = ns.length + j by omega, List.getElem?_append_right (by simp),
    List.length_mapIdx, Nat.add_sub_cancel_left, List.getElem?_map, h]
  rfl

end commit

/-! ### A completed snapshot -/

variable (C : Ctx P) (eq : Nat → SV P → SV P → Bool)

/-- **A completed Snapshot(v, warn)** (sec-snapshot): from `s` it did `W`, returned `r` and left `s'`. `c` is the copy of `v`; every entry of `cloned` is described (`Entry`); every value of `uncloned` was met below
  `v`, and structured cloning of it threw; the copies are new objects of the memory; and one warning is emitted if `warn` is true and `uncloned` is not empty. -/
structure Taken (warn : Bool) (v : XJ P) (s : Cf P) (r : XJ P) (A : Acts P) (s' : Cf P) (W : Whole P) (c : CV P) : Prop where
  arg : W.v = v
  s0 : W.s0 = s
  acts : W.A = A
  goes : Goes C eq s A W.s1
  img : Img C eq W v c
  cl : ∀ x d, seen W.st.cl x = some d → Entry C eq W x d
  unc : ∀ x, x ∈ W.st.unc → Under C eq W v x ∧ Lost C eq W x
  res : r = out C W.s1.h.objs.length W.st.ns c
  mem : s'.h = { W.s1.h with objs := commit C W.st.ns W.s1.h.objs, warns := W.s1.h.warns ++ (if warn = true ∧ W.st.unc ≠ [] then [uncloneable] else []) }
  vals : s'.σ = W.s1.σ

/-- **Every completed snapshot is such a run**, whatever the functions of the program do. -/
theorem snapshot_taken {warn : Bool} {v r : XJ P} {s s' : Cf P} {A : Acts P} (h : Run eq (snapshot C warn v) s r A s') : ∃ W c, Taken C eq warn v s r A s' W c := by
  unfold snapshot at h
  obtain ⟨q, B1, s1, B2, r1, r2, rfl⟩ := h.bind
  obtain ⟨g, k, p⟩ := clone_post C.fuel v none _ s q B1 s1 r1 (fun _ h => by cases h)
  let W : Whole P := ⟨v, s, B1, s1, q.2⟩
  have hp : Part C eq W s B1 s1 := ⟨[], [], .refl _, .refl _, by simp [W]⟩
  obtain ⟨n1, i1⟩ := p W (fun _ => False) hp (fun _ h => h.elim) (.refl _ _) (fun _ h => by cases h)
  unfold Run at r2
  simp only [Prg.exec, Prod.mk.injEq, Res.ok.injEq] at r2
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := r2
  subst h3
  rw [List.append_nil]
  exact ⟨W, q.1, rfl, rfl, rfl, g, i1, fun x d h => (n1.cl x d h).resolve_left (by simp [seen]), fun x h => (n1.unc x h).resolve_left (by simp), h1.symm, h2.symm, h4.symm⟩

/-- The value `x`, met during the snapshot, has the copy `y`. -/
def Cp (W : Whole P) (x y : XJ P) : Prop := ∃ c, Img C eq W x c ∧ y = out C W.s1.h.objs.length W.st.ns c

variable {C} {eq}
variable {warn : Bool} {v r : XJ P} {s s' : Cf P} {A : Acts P} {W : Whole P} {c : CV P}

/-- The snapshot returns the copy of its argument. -/
theorem Taken.root (T : Taken C eq warn v s r A s' W c) : Cp C eq W v r := ⟨c, T.img, T.res⟩

/-- The step of Clone that applies to the argument is the one that applies when the snapshot starts. -/
theorem Taken.start (T : Taken C eq warn v s r A s' W c) {x : XJ P} {k : Cls} (h : cls C s.h x = k) : Is C eq W x k :=
  ⟨s, [], A, by rw [T.s0]; exact .refl _, T.goes, h⟩

theorem Taken.node (T : Taken C eq warn v s r A s' W c) {j : Nat} {nd : Nd P} (h : W.st.ns[j]? = some nd) :
    s'.h.objs[W.s1.h.objs.length + j]? = some (nd.obj C W.s1.h.objs.length W.st.ns.length W.st.ns j) := by
  rw [T.mem]; exact commit_node C h

theorem Taken.data (T : Taken C eq warn v s r A s' W c) {j : Nat} {nd : Nd P} (h : W.st.ns[j]? = some nd) :
    s'.h.objs[W.s1.h.objs.length + W.st.ns.length + j]? = some (nd.data C W.s1.h.objs.length W.st.ns) := by
  rw [T.mem]; exact commit_data C h

/-- The objects that existed are unchanged by the end of the snapshot: the copies are new. -/
theorem Taken.old (T : Taken C eq warn v s r A s' W c) {i : Nat} (h : i < W.s1.h.objs.length) : s'.h.objs[i]? = W.s1.h.objs[i]? := by
  rw [T.mem]; exact commit_old C h

/-- A new object of the memory: it did not exist before the snapshot returned. It is no state proxy. -/
def Newly (W : Whole P) (y : XJ P) (t : Nat) : Prop := y = .ho t ∧ W.s1.h.objs.length ≤ t

/-! ### Arrays and plain objects -/

theorem propOf_map {α : Type} (f : α → XJ P) : ∀ (ps : List (PKey × α)) (k : PKey), (∀ q ∈ ps, q.1 ≠ k) → propOf (ps.map (fun q => (q.1, f q.2))) k = none
  | [], _, _ => rfl
  | q :: ps, k, h => by
    simp only [List.map_cons, propOf, h q List.mem_cons_self, ite_false]
    exact propOf_map f ps k (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Elems.keys {x : XJ P} : ∀ {ns : List Nat} {ps : List (PKey × CV P)}, Elems C eq W x ns ps → ∀ q ∈ ps, ∃ n ∈ ns, q.1 = .idx n
  | _, _, .nil, _, h => (by cases h)
  | _, _, .hole _ h2, q, h => let ⟨n, a, b⟩ := h2.keys q h; ⟨n, List.mem_cons_of_mem _ a, b⟩
  | _, _, .elem _ _ _ h2, q, h => (List.mem_cons.1 h).elim (fun e => ⟨_, List.mem_cons_self, by rw [e]⟩) (fun h => let ⟨n, a, b⟩ := h2.keys q h; ⟨n, List.mem_cons_of_mem _ a, b⟩)

/-- What the copy has at the index `n`: nothing, and then `x` did not have `n` (HasProperty was false); or the copy of the value `x[n]`, and then `x` had `n`. -/
def At (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (W : Whole P) (x : XJ P) (ps : List (PKey × XJ P)) (n : Nat) : Prop :=
  (Rd C eq W x (vHas C.E x (.idx n)) false ∧ propOf ps (.idx n) = none) ∨
  (Rd C eq W x (vHas C.E x (.idx n)) true ∧ ∃ z z', Rd C eq W x (vGet C.E x (.idx n)) z ∧ Cp C eq W z z' ∧ propOf ps (.idx n) = some z')

theorem Elems.at {x : XJ P} : ∀ {ns : List Nat} {ps : List (PKey × CV P)}, Elems C eq W x ns ps → ns.Nodup → ∀ n ∈ ns,
    At C eq W x (ps.map (fun q => (q.1, out C W.s1.h.objs.length W.st.ns q.2))) n
  | _, _, .nil, _, _, h => (by cases h)
  | _, _, .hole (n := m) h1 h2, hd, n, h => by
    obtain ⟨d1, d2⟩ := List.nodup_cons.1 hd
    rcases List.mem_cons.1 h with rfl | h
    · refine .inl ⟨h1, propOf_map _ _ _ (fun q hq e => ?_)⟩
      obtain ⟨m, a, b⟩ := h2.keys q hq
      rw [b] at e; cases e; exact d1 a
    · exact h2.at d2 n h
  | _, _, .elem (n := m) (y := z) (c := c) h1 h2 h3 h4, hd, n, h => by
    obtain ⟨d1, d2⟩ := List.nodup_cons.1 hd
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr ⟨h1, z, _, h2, ⟨c, h3, rfl⟩, by simp [propOf]⟩
    · have hn : PKey.idx m ≠ .idx n := fun e => by cases e; exact d1 h
      have := h4.at d2 n h
      unfold At at this ⊢
      simp only [List.map_cons, propOf, hn, ite_false]
      exact this

/-- The entry of `cloned` of an array or plain object, and its copy. -/
theorem entry_of (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} {k : Cls} (hk : k = .array ∨ k = .plain) (hx : Is C eq W x k) (h : Cp C eq W x y) :
    ∃ d, seen W.st.cl x = some d ∧ y = out C W.s1.h.objs.length W.st.ns d := by
  have no : ∀ {k'}, Is C eq W x k' → k' ≠ .void → k = k' := fun h' hv => is_unique hE hx h' (by rcases hk with h | h <;> rw [h] <;> simp) hv
  obtain ⟨d, hi, e⟩ := h
  cases hi with
  | entry _ hs => exact ⟨d, hs, e⟩
  | map h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | set h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | date h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | nodate h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | json h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | target h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | cloned h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this
  | kept h' => have := no h' (by simp); rcases hk with h | h <;> rw [h] at this <;> cases this

/-- **An object that is reached again gives the same copy** (req state.snapshot.cycles): an array or a plain object has one copy in a snapshot. -/
theorem same_copy (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y y' : XJ P} {k : Cls} (hk : k = .array ∨ k = .plain) (hx : Is C eq W x k) (h : Cp C eq W x y) (h' : Cp C eq W x y') : y = y' := by
  obtain ⟨d, a, rfl⟩ := entry_of hE T hk hx h
  obtain ⟨d', a', rfl⟩ := entry_of hE T hk hx h'
  rw [a] at a'; cases a'; rfl

/-- **The copy of an array** (req state.snapshot.copy, state.snapshot.plain-objects, state.snapshot.array-holes), which is a state proxy or not: a new array, which is no state proxy, whose length is the value read
  of `x.length`; it has the property `n` exactly when `x` had it, and its value is the copy of the value read of `x[n]`; and it has no other property. -/
theorem array_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .array) (h : Cp C eq W x y) :
    ∃ t ps l, Newly W y t ∧ s'.h.objs[t]? = some (.ord true ps (lenJ C.E l)) ∧ Rd C eq W x (vGet C.E x PKey.length) l ∧
      (∀ n, n < lenJ C.E l → At C eq W x ps n) ∧ ∀ q ∈ ps, ∃ n, n < lenJ C.E l ∧ q.1 = .idx n := by
  obtain ⟨d, hs, rfl⟩ := entry_of hE T (.inl rfl) hx h
  cases T.cl _ _ hs with
  | @array l j ps _ _ hl hn he =>
    refine ⟨_, _, l, ⟨by simp only [out, hn], Nat.le_add_right _ _⟩, T.node hn, hl, fun n h => he.at List.nodup_range n (List.mem_range.2 h), fun q hq => ?_⟩
    obtain ⟨q', a, rfl⟩ := List.mem_map.1 hq
    obtain ⟨n, a1, a2⟩ := he.keys q' a
    exact ⟨n, List.mem_range.1 a1, a2⟩
  | plain _ h' => have := is_unique hE hx h' (by simp) (by simp); cases this
  | orig _ h' => have := is_unique hE hx h' (by simp) (by simp); cases this

theorem Props.keys {x : XJ P} : ∀ {ks : List PKey} {ps : List (PKey × CV P)}, Props C eq W x ks ps → ps.map (·.1) = ks
  | _, _, .nil => rfl
  | _, _, .cons _ _ h => by simp only [List.map_cons, h.keys]

theorem Props.vals {x : XJ P} : ∀ {ks : List PKey} {ps : List (PKey × CV P)}, Props C eq W x ks ps → ∀ q ∈ ps, ∃ z, Rd C eq W x (vGet C.E x q.1) z ∧ Img C eq W z q.2
  | _, _, .nil, _, h => (by cases h)
  | _, _, .cons h1 h2 h3, q, h => (List.mem_cons.1 h).elim (fun e => by rw [e]; exact ⟨_, h1, h2⟩) (h3.vals q)

/-- **The copy of a plain object** (req state.snapshot.copy, state.snapshot.plain-objects), which is a state proxy or not: a new plain object, which is no state proxy, whose properties are the keys that
  EnumerableOwnProperties gave (`plain_keys`), in that order, each with the copy of the value read of it, which for an accessor is what the getter returned. The key `__proto__` is a key like any other. -/
theorem plain_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .plain) (h : Cp C eq W x y) :
    ∃ t ps ks, Newly W y t ∧ s'.h.objs[t]? = some (.ord false ps 0) ∧ Rd C eq W x (vKeys C.E x) ks ∧ ps.map (·.1) = ks ∧
      ∀ k z', (k, z') ∈ ps → ∃ z, Rd C eq W x (vGet C.E x k) z ∧ Cp C eq W z z' := by
  obtain ⟨d, hs, rfl⟩ := entry_of hE T (.inr rfl) hx h
  cases T.cl _ _ hs with
  | array _ h' => have := is_unique hE hx h' (by simp) (by simp); cases this
  | @plain j ks ps _ _ hk hn hp =>
    refine ⟨_, _, ks, ⟨by simp only [out, hn], Nat.le_add_right _ _⟩, T.node hn, hk, by rw [List.map_map]; exact hp.keys, fun k z' hq => ?_⟩
    obtain ⟨q', a, e⟩ := List.mem_map.1 hq
    cases e
    obtain ⟨z, a1, a2⟩ := hp.vals q' a
    exact ⟨z, a1, q'.2, a2, rfl⟩
  | orig _ h' => have := is_unique hE hx h' (by simp) (by simp); cases this

/-- **Cycles are preserved** (req state.snapshot.cycles): when the object `x` is reached again as the value `z` of a property of an object below it, or of its own, the property of the copy is the copy of `x`. -/
theorem cycle (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y z z' : XJ P} {k : Cls} (hk : k = .array ∨ k = .plain) (hx : Is C eq W x k) (h : Cp C eq W x y) (hz : Cp C eq W z z') (e : z = x) : z' = y :=
  same_copy hE T hk hx (e ▸ hz) h

/-! ### Map, Set and Date -/

/-- The nodes that are no array or plain object, for a value of the class `k`. -/
theorem other_of (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} {k : Cls} (hk : k = .map ∨ k = .set ∨ k = .date) (hx : Is C eq W x k) (h : Cp C eq W x y) :
    (k = .map ∧ ∃ l j, Did C eq W (newMap C x) l ∧ W.st.ns[j]? = some (.map (l.map (fun e => (.val e.1, .val e.2)))) ∧ y = .ho (W.s1.h.objs.length + j)) ∨
    (k = .set ∧ ∃ l j, Did C eq W (newSet C x) l ∧ W.st.ns[j]? = some (.set (l.map .val)) ∧ y = .ho (W.s1.h.objs.length + j)) ∨
    (k = .date ∧ ∃ t j, Did C eq W (newDate C x) t ∧ W.st.ns[j]? = some (.date t) ∧ y = .ho (W.s1.h.objs.length + j)) := by
  have hv : k ≠ .void := by rcases hk with h | h | h <;> rw [h] <;> simp
  have no : ∀ {k'}, Is C eq W x k' → k' ≠ .void → k = k' := fun h' hv' => is_unique hE hx h' hv hv'
  have bad : ∀ {k'}, Is C eq W x k' → k' = .array ∨ k' = .plain ∨ k' = .rest ∨ k' = .nodate → False := by
    intro k' h' hk'
    have := no h' (by rcases hk' with h | h | h | h <;> rw [h] <;> simp)
    subst this
    rcases hk with h | h | h <;> rcases hk' with h' | h' | h' | h' <;> rw [h] at h' <;> cases h'
  obtain ⟨d, hi, rfl⟩ := h
  cases hi with
  | entry _ hs =>
    cases T.cl _ _ hs with
    | array _ h' => exact (bad h' (.inl rfl)).elim
    | plain _ h' => exact (bad h' (.inr (.inl rfl))).elim
    | orig _ h' => exact (bad h' (.inr (.inr (.inl rfl)))).elim
  | map h' hd hn => exact .inl ⟨no h' (by simp), _, _, hd, hn, by simp only [out, hn]⟩
  | set h' hd hn => exact .inr (.inl ⟨no h' (by simp), _, _, hd, hn, by simp only [out, hn]⟩)
  | date h' hd hn => exact .inr (.inr ⟨no h' (by simp), _, _, hd, hn, by simp only [out, hn]⟩)
  | nodate h' => exact (bad h' (.inr (.inr (.inr rfl)))).elim
  | json h' => exact (bad h' (.inr (.inr (.inl rfl)))).elim
  | target h' => exact (bad h' (.inr (.inr (.inl rfl)))).elim
  | cloned h' => exact (bad h' (.inr (.inr (.inl rfl)))).elim
  | kept h' => exact (bad h' (.inr (.inr (.inl rfl)))).elim

/-- **A Map is copied to a new Map with the entries of `new Map(x)`, the same values** (req state.snapshot.map-set, state.snapshot.map-set-detection); `new_map` says that these are the entries of `x`. -/
theorem map_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .map) (h : Cp C eq W x y) :
    ∃ t l, Newly W y t ∧ Did C eq W (newMap C x) l ∧ mapData s'.h.objs y = some l := by
  rcases other_of hE T (.inl rfl) hx h with ⟨_, l, j, hd, hn, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · refine ⟨_, l, ⟨rfl, Nat.le_add_right _ _⟩, hd, ?_⟩
    simp only [mapData, T.node hn, Nd.obj, unpack_pack (T.data hn), Option.map_some, pairs_flat, List.map_map]
    congr 1
    exact (List.map_congr_left (fun e _ => rfl)).trans (List.map_id l)
  · cases h
  · cases h

/-- **A Set is copied to a new Set with the elements of `new Set(x)`, the same values** (req state.snapshot.map-set, state.snapshot.map-set-detection); `new_set` says that these are the elements of `x`. -/
theorem set_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .set) (h : Cp C eq W x y) :
    ∃ t l, Newly W y t ∧ Did C eq W (newSet C x) l ∧ setData s'.h.objs y = some l := by
  rcases other_of hE T (.inr (.inl rfl)) hx h with ⟨h, _⟩ | ⟨_, l, j, hd, hn, rfl⟩ | ⟨h, _⟩
  · cases h
  · refine ⟨_, l, ⟨rfl, Nat.le_add_right _ _⟩, hd, ?_⟩
    simp only [setData, T.node hn, Nd.obj, unpack_pack (T.data hn), List.map_map]
    congr 1
    exact (List.map_congr_left (fun e _ => rfl)).trans (List.map_id l)
  · cases h

/-- **A Date is copied to a new Date with the time value of `x`** (req state.snapshot.date); `new_date` and `new_svelte_date` say which value this is. -/
theorem date_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .date) (h : Cp C eq W x y) :
    ∃ t d, Newly W y t ∧ Did C eq W (newDate C x) d ∧ dateData s'.h.objs y = some d := by
  rcases other_of hE T (.inr (.inr rfl)) hx h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, d, j, hd, hn, rfl⟩
  · cases h
  · cases h
  · exact ⟨_, d, ⟨rfl, Nat.le_add_right _ _⟩, hd, by simp only [dateData, T.node hn, Nd.obj, unpack_pack (T.data hn)]; rfl⟩

/-- **An object that has %Date.prototype% on its prototype chain and no [[DateValue]] is copied only if its own `getTime` returned, and then the copy is its structured clone** (req state.snapshot.date, step 1.f of sec-snapshot-clone); `not_a_date` is about
  one without an own `getTime`. -/
theorem nodate_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .nodate) (h : Cp C eq W x y) :
    Did C eq W (noDate C x) () ∧ ∃ b n d l, Did C eq W (structured C b n x) (some (d, l)) ∧ Block W.st.ns b l ∧ y = out C W.s1.h.objs.length W.st.ns d := by
  have no : ∀ {k'}, Is C eq W x k' → k' ≠ .void → Cls.nodate = k' := fun h' hv' => is_unique hE hx h' (by simp) hv'
  obtain ⟨d, hi, rfl⟩ := h
  cases hi with
  | entry _ hs =>
    cases T.cl _ _ hs with
    | array _ h' => cases no h' (by simp)
    | plain _ h' => cases no h' (by simp)
    | orig _ h' => cases no h' (by simp)
  | nodate _ h1 h2 h3 => exact ⟨h1, _, _, _, _, h2, h3, rfl⟩
  | map h' => cases no h' (by simp)
  | set h' => cases no h' (by simp)
  | date h' => cases no h' (by simp)
  | json h' => cases no h' (by simp)
  | target h' => cases no h' (by simp)
  | cloned h' => cases no h' (by simp)
  | kept h' => cases no h' (by simp)

/-! ### The other values -/

/-- **The copy of a value that is a function, or no array, plain object, Map, Set or Date** (steps 1.g to 5 of sec-snapshot-clone): the copy of what `toJSON()` returned; or, for a function and a value without a callable `toJSON`, the value itself if it is an EventTarget, and
  otherwise its structured clone, or the value itself when structured cloning throws, and then it is in `uncloned`. -/
theorem rest_copied (hE : EnvKind C.E) (T : Taken C eq warn v s r A s' W c) {x y : XJ P} (hx : Is C eq W x .rest) (h : Cp C eq W x y) :
    (∃ w, Did C eq W (jsonOf C x) (some w) ∧ Cp C eq W w y) ∨
    (Did C eq W (jsonOf C x) none ∧
      ((instOf C W.s1.h C.S.evtP x = true ∧ y = x) ∨
       (instOf C W.s1.h C.S.evtP x = false ∧
        ((∃ b n d l, Did C eq W (structured C b n x) (some (d, l)) ∧ Block W.st.ns b l ∧ y = out C W.s1.h.objs.length W.st.ns d) ∨
         (∃ b n, Did C eq W (structured C b n x) none ∧ y = x ∧ x ∈ W.st.unc))))) := by
  have no : ∀ {k'}, Is C eq W x k' → k' ≠ .void → Cls.rest = k' := fun h' hv' => is_unique hE hx h' (by simp) hv'
  obtain ⟨d, hi, rfl⟩ := h
  cases hi with
  | entry _ hs =>
    cases T.cl _ _ hs with
    | array _ h' => cases no h' (by simp)
    | plain _ h' => cases no h' (by simp)
    | orig _ _ hd hr _ hs' => exact .inl ⟨_, hd, _, .entry hr hs', rfl⟩
  | map h' => cases no h' (by simp)
  | set h' => cases no h' (by simp)
  | date h' => cases no h' (by simp)
  | nodate h' => cases no h' (by simp)
  | json _ hd hi => exact .inl ⟨_, hd, _, hi, rfl⟩
  | target _ hd he => exact .inr ⟨hd, .inl ⟨evt_end hE he, rfl⟩⟩
  | cloned _ hd he hs hb => exact .inr ⟨hd, .inr ⟨evt_end hE he, .inl ⟨_, _, _, _, hs, hb, rfl⟩⟩⟩
  | kept _ hd he hs hu => exact .inr ⟨hd, .inr ⟨evt_end hE he, .inr ⟨_, _, hs, rfl, hu⟩⟩⟩

/-- Every value that the snapshot meets has a copy. -/
theorem under_copied : ∀ {x z : XJ P}, Under C eq W x z → (∃ y, Cp C eq W x y) → ∃ y, Cp C eq W z y := by
  intro x z h
  induction h with
  | refl => exact id
  | prop _ _ _ _ hi _ ih => exact fun _ => ih ⟨_, _, hi, rfl⟩
  | json _ _ hi _ ih => exact fun _ => ih ⟨_, _, hi, rfl⟩

end SvelteReactivity.Pkg04State11
