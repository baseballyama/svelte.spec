/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-03: the requirements on the results of
  `set`, `add` and `delete`, on `getOrInsert` and `getOrInsertComputed`, and on the values that a map or
  a set stores, as theorems about every state of every program (`after_inv`: every program
  satisfies `SInv`).
-/
import SvelteStdlib.Pkg20StdlibReactivity03Frame

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity03

/-! ### Preliminaries -/

theorem set_self {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) : w.set i o = w := by
  apply List.ext_getElem?
  intro j
  by_cases hj : i = j
  · subst hj; simp [getElem?_lt h]; exact (List.getElem?_eq_some_iff.mp h).2.symm
  · simp [hj]

theorem get_set {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (o' : Obj) : (w.set i o')[i]? = some o' := by
  simp [getElem?_lt h]

theorem seq_eq {a b : Val} (h : Val.seq a b = true) : a = b := by
  cases a <;> simp_all [Val.seq, Pkg20StdlibReactivity01.Val.seq]

theorem seq_trans (a b c : Val) (h : Val.seq a b = true) (h' : Val.seq b c = true) : Val.seq a c = true := by
  rw [seq_eq h]; exact h'

theorem useq_trans (a b c : Unit) (_ : SSet.useq a b = true) (_ : SSet.useq b c = true) : SSet.useq a c = true := rfl

/-! ### `set` returns the map (lib.reactivity.map.set-returns) -/

/-- The list of calls `o.c1(...).c2(...)...`: each call after the first is made on the result of the one
    before it. -/
def chain (t : Target) (n : Nat) : List Call → List BCall
  | [] => []
  | c :: cs => ⟨t, c⟩ :: chain (.res n) (n + 1) cs

theorem chain_self {i : Nat} (P : World → Prop) (hl : ∀ w, P w → i < w.length) (cs : List Call)
    (h : ∀ w, ∀ c ∈ cs, P w → (call w i c).out = .val (.ref i) ∧ P (call w i c).w) :
    ∀ (ρ : Run) (t : Target) (n : Nat), P ρ.w → resolve ρ.w ρ.outs t = some i → ρ.outs.length = n →
      ((chain t n cs).foldl Run.step ρ).outs = ρ.outs ++ cs.map (fun _ => .val (.ref i)) ∧
      ((chain t n cs).foldl Run.step ρ).w = cs.foldl (fun w c => (call w i c).w) ρ.w := by
  induction cs with
  | nil => intro ρ t n _ _ _; simp [chain]
  | cons c cs ih =>
    intro ρ t n hP hr hn
    obtain ⟨h1, h2⟩ := h ρ.w c (List.mem_cons_self ..) hP
    have e : ρ.step ⟨t, c⟩ = ⟨(call ρ.w i c).w, ρ.outs ++ [.val (.ref i)], ρ.trace ++ [(i, c)], ρ.deps ++ tracked ρ.own (call ρ.w i c).deps, ρ.own⟩ := by
      simp [Run.step, hr, h1]
    simp only [chain, List.foldl_cons, e]
    have := ih (fun w c hc => h w c (List.mem_cons_of_mem _ hc))
      ⟨(call ρ.w i c).w, ρ.outs ++ [.val (.ref i)], ρ.trace ++ [(i, c)], ρ.deps ++ tracked ρ.own (call ρ.w i c).deps, ρ.own⟩ (.res n) (n + 1) h2
      (by simp [resolve, ← hn, Option.filter, hl _ h2]) (by simp [hn])
    simpa [List.append_assoc] using this

/-- The object `i` is a `SvelteMap` with the entries `d`. -/
def IsMap (w : World) (i : Nat) (d : List (Val × Val)) : Prop :=
  ∃ m p, w[i]? = some ⟨.map m, p⟩ ∧ m.data = d

/-- The object `i` is a `SvelteSet` with the elements `l`. -/
def IsSet (w : World) (i : Nat) (l : List Val) : Prop :=
  ∃ m p, w[i]? = some ⟨.set m, p⟩ ∧ SSet.elems m = l

theorem isMap_set {w : World} {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) (k v : Val) (b : Bool) :
    (call w i (.set k v b)).out = .val (.ref i) ∧ IsMap (call w i (.set k v b)).w i (aset d k v) := by
  obtain ⟨m, p, h, rfl⟩ := h
  simp only [call, h, mapCall]
  exact ⟨trivial, _, p, get_set h _, SMap.write_data ..⟩

/-- lib.reactivity.map.set-returns: `map.set(k1, v1).set(k2, v2)...`, with any number of calls, each made on
    what the one before it returned: every call returns the map, and all of them write the same
    map, which then has the entries that the calls set, one after the other. -/
theorem map_set_returns (w : World) (i : Nat) (d : List (Val × Val)) (h : IsMap w i d) (l : List (Val × Val × Bool)) :
    let ρ := exec w (chain (.obj i) 0 (l.map fun x => .set x.1 x.2.1 x.2.2))
    ρ.outs = l.map (fun _ => .val (.ref i)) ∧ IsMap ρ.w i (l.foldl (fun d x => aset d x.1 x.2.1) d) := by
  have hl : ∀ w, (∃ d, IsMap w i d) → i < w.length := fun w ⟨_, _, _, h, _⟩ => getElem?_lt h
  have := chain_self (fun w => ∃ d, IsMap w i d) hl (l.map fun x => .set x.1 x.2.1 x.2.2)
    (fun w c hc ⟨d, hd⟩ => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨(isMap_set hd ..).1, _, (isMap_set hd ..).2⟩)
    ⟨w, [], [], [], w.length⟩ (.obj i) 0 ⟨d, h⟩ (by simp [resolve, Option.filter, hl w ⟨d, h⟩]) rfl
  refine ⟨by simpa [exec, Function.comp_def] using this.1, ?_⟩
  rw [exec, this.2]
  clear this
  induction l generalizing w d with
  | nil => exact h
  | cons x l ih => exact ih _ _ (isMap_set h ..).2

/-! ### Writes that change nothing -/

theorem call_mdelete_absent {w : World} (hw : WInv w) {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) {k : Val}
    (hk : k ∉ akeys d) : call w i (.delete k) = ⟨w, .val (.bool false), []⟩ := by
  obtain ⟨m, p, h, rfl⟩ := h
  have := (SMap.delete_absent_clear_empty Val.seq m (hw i _ h) k).1 hk
  simp [call, h, mapCall, this, set_self h, hk]

theorem call_sdelete_absent {w : World} (hw : WInv w) {i : Nat} {l : List Val} (h : IsSet w i l) {k : Val}
    (hk : k ∉ l) : call w i (.delete k) = ⟨w, .val (.bool false), []⟩ := by
  obtain ⟨m, p, h, rfl⟩ := h
  have := (SSet.delete_absent_clear_empty m (hw i _ h) k).1 hk
  simp [call, h, setCall, this, set_self h, hk]

theorem call_sclear_empty {w : World} (hw : WInv w) {i : Nat} (h : IsSet w i []) :
    call w i .clear = ⟨w, .val .undef, []⟩ := by
  obtain ⟨m, p, h, he⟩ := h
  have := (SSet.delete_absent_clear_empty m (hw i _ h) .undef).2 he
  simp [call, h, setCall, this, set_self h]

/-- A statement with one call that returns `x` and leaves the world as it is. -/
theorem act_same {s : Sys} (hs : s.stable = true) {i : Nat} (hi : i < s.w.length) {c : Call} {x : Out} {D : List WDep}
    (h : call s.w i c = ⟨s.w, x, D⟩) : s.step (.act [⟨.obj i, c⟩]) = (s, ⟨[x], []⟩) := by
  obtain ⟨h1, h2⟩ := exec_one s.w i hi c
  rw [act_quiet s hs _ (fun R _ hv => by rw [h1, h]; exact hv), h1, h2, h]

theorem IsMap.lt {w : World} {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) : i < w.length :=
  let ⟨_, _, h, _⟩ := h; getElem?_lt h

theorem IsSet.lt {w : World} {i : Nat} {l : List Val} (h : IsSet w i l) : i < w.length :=
  let ⟨_, _, h, _⟩ := h; getElem?_lt h

/-- lib.reactivity.map.delete-absent: in every state of every program, with any reactions, `delete(k)` where
    `k` is not a key returns false, the flush after it runs no reaction, and nothing changes. -/
theorem map_delete_absent {s : Sys} (h : SInv s) (hs : s.stable = true) {i : Nat} {d : List (Val × Val)}
    (hm : IsMap s.w i d) {k : Val} (hk : k ∉ akeys d) :
    s.step (.act [⟨.obj i, .delete k⟩]) = (s, ⟨[.val (.bool false)], []⟩) :=
  act_same hs hm.lt (call_mdelete_absent h.w hm hk)

/-- lib.reactivity.set.delete-absent: in every state of every program, with any reactions, `delete(v)` where
    `v` is not an element returns false, `clear()` of an empty set returns undefined, the flush after
    them runs no reaction, and nothing changes. -/
theorem set_delete_absent {s : Sys} (h : SInv s) (hs : s.stable = true) {i : Nat} {l : List Val} (hm : IsSet s.w i l) :
    (∀ k, k ∉ l → s.step (.act [⟨.obj i, .delete k⟩]) = (s, ⟨[.val (.bool false)], []⟩)) ∧
    (l = [] → s.step (.act [⟨.obj i, .clear⟩]) = (s, ⟨[.val .undef], []⟩)) :=
  ⟨fun _ hk => act_same hs hm.lt (call_sdelete_absent h.w hm hk),
   fun e => act_same hs hm.lt (call_sclear_empty h.w (e ▸ hm))⟩

/-- `map_delete_absent` for a call at any point of any list of calls, also in the body of a reaction and on the
    result of an earlier call: it returns false, leaves every object as it is and records no
    dependency. So a statement that ends with it runs the reactions that it runs without it. -/
theorem map_delete_absent_anywhere {w : World} (hw : WInv w) (pre : List BCall) {t : Target} {i : Nat}
    (ht : resolve (exec w pre).w (exec w pre).outs t = some i) {d : List (Val × Val)} (hm : IsMap (exec w pre).w i d)
    {k : Val} (hk : k ∉ akeys d) :
    let ρ := exec w (pre ++ [⟨t, .delete k⟩])
    ρ.outs = (exec w pre).outs ++ [.val (.bool false)] ∧ ρ.w = (exec w pre).w ∧ ρ.deps = (exec w pre).deps ∧
      ∀ rs, (Sys.step ⟨w, rs⟩ (.act (pre ++ [⟨t, .delete k⟩]))).2.runs = (Sys.step ⟨w, rs⟩ (.act pre)).2.runs := by
  have e := call_mdelete_absent ((exec_inv hw pre).later.2 hw) hm hk
  have h : exec w (pre ++ [⟨t, .delete k⟩]) = _ := exec_snoc w pre _
  simp only [Run.step, ht, e] at h
  simp [h, tracked, Sys.step, Sys.flush]

/-- `set_delete_absent` for a call at any point of any list of calls. -/
theorem set_delete_absent_anywhere {w : World} (hw : WInv w) (pre : List BCall) {t : Target} {i : Nat}
    (ht : resolve (exec w pre).w (exec w pre).outs t = some i) {l : List Val} (hm : IsSet (exec w pre).w i l)
    {c : Call} {x : Out} (hc : (∃ k, k ∉ l ∧ c = .delete k ∧ x = .val (.bool false)) ∨ (l = [] ∧ c = .clear ∧ x = .val .undef)) :
    let ρ := exec w (pre ++ [⟨t, c⟩])
    ρ.outs = (exec w pre).outs ++ [x] ∧ ρ.w = (exec w pre).w ∧ ρ.deps = (exec w pre).deps ∧
      ∀ rs, (Sys.step ⟨w, rs⟩ (.act (pre ++ [⟨t, c⟩]))).2.runs = (Sys.step ⟨w, rs⟩ (.act pre)).2.runs := by
  have hw' := (exec_inv hw pre).later.2 hw
  have e : call (exec w pre).w i c = ⟨(exec w pre).w, x, []⟩ := by
    rcases hc with ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact call_sdelete_absent hw' hm hk
    · exact call_sclear_empty hw' hm
  have h : exec w (pre ++ [⟨t, c⟩]) = _ := exec_snoc w pre _
  simp only [Run.step, ht, e] at h
  simp [h, tracked, Sys.step, Sys.flush]

/-- Two worlds that differ in the object `i`, whose sources in the first one kept their versions. -/
theorem wvalid_set {w : World} {i : Nat} {o : Obj} (h : w[i]? = some o) (o' : Obj)
    (hv : ∀ s, s < o.body.heap.next → o'.body.heap.ver s = o.body.heap.ver s) {D : List WDep} (hr : WRecorded w D)
    (hD : WValid w D) : WValid (w.set i o') D := by
  intro d hd
  have h1 := hD d hd
  have h2 := (hr d hd).1
  by_cases hi : d.obj = i
  · rw [hi, heapAt_of (get_set h o')]
    rw [hi, heapAt_of h] at h1 h2
    rw [hv _ h2]; exact h1
  · have : heapAt (w.set i o') d.obj = heapAt w d.obj := by simp [heapAt, Ne.symm hi]
    rw [this]; exact h1

/-- A statement with one call that gives no new version to a source that existed. -/
theorem act_silent {s : Sys} (h : SInv s) (hs : s.stable = true) {i : Nat} {o : Obj} (hi : s.w[i]? = some o) {c : Call}
    {o' : Obj} {x : Out} {D : List WDep} (hc : call s.w i c = ⟨s.w.set i o', x, D⟩)
    (hv : ∀ n, n < o.body.heap.next → o'.body.heap.ver n = o.body.heap.ver n) :
    s.step (.act [⟨.obj i, c⟩]) = (⟨s.w.set i o', s.rs⟩, ⟨[x], []⟩) := by
  obtain ⟨h1, h2⟩ := exec_one s.w i (getElem?_lt hi) c
  rw [act_quiet s hs _ (fun R hR hR' => by rw [h1, hc]; exact wvalid_set hi o' hv (h.rs R hR).recd hR'), h1, h2, hc]

/-- lib.reactivity.set.add-present: in every state of every program, with any reactions, `add(v)` where `v` is
    an element returns the set, the flush after it runs no reaction, and the elements stay the same. -/
theorem set_add_present {s : Sys} (h : SInv s) (hs : s.stable = true) {i : Nat} {l : List Val} (hm : IsSet s.w i l)
    {k : Val} (hk : k ∈ l) :
    (s.step (.act [⟨.obj i, .add k⟩])).2 = ⟨[.val (.ref i)], []⟩ ∧
    (s.step (.act [⟨.obj i, .add k⟩])).1.rs = s.rs ∧
    IsSet (s.step (.act [⟨.obj i, .add k⟩])).1.w i l := by
  obtain ⟨m, p, hm, rfl⟩ := hm
  have hc : call s.w i (.add k) = ⟨s.w.set i ⟨.set (SSet.write m (.add k)), p⟩, .val (.ref i), []⟩ := by
    simp [call, hm, setCall]
  rw [act_silent h hs hm hc fun n hn => SSet.add_present_ver m (h.w i _ hm) k hk n hn]
  refine ⟨rfl, rfl, _, p, get_set hm _, ?_⟩
  show akeys (SMap.write SSet.useq m _).data = _
  rw [SMap.write_data]
  exact akeys_aset_mem _ _ hk

/-- `set_add_present` for a call at any point of any list of calls: it returns the set, keeps its elements,
    records no dependency, and no reaction (any list `D` of recorded dependencies) is notified by it. -/
theorem set_add_present_anywhere {w : World} (hw : WInv w) (pre : List BCall) {t : Target} {i : Nat}
    (ht : resolve (exec w pre).w (exec w pre).outs t = some i) {l : List Val} (hm : IsSet (exec w pre).w i l)
    {k : Val} (hk : k ∈ l) :
    let ρ := exec w (pre ++ [⟨t, .add k⟩])
    ρ.outs = (exec w pre).outs ++ [.val (.ref i)] ∧ IsSet ρ.w i l ∧ ρ.deps = (exec w pre).deps ∧
      ∀ D, WRecorded (exec w pre).w D → WValid (exec w pre).w D → WValid ρ.w D := by
  have hw' := (exec_inv hw pre).later.2 hw
  obtain ⟨m, p, hm, rfl⟩ := hm
  have hc : call (exec w pre).w i (.add k) =
      ⟨(exec w pre).w.set i ⟨.set (SSet.write m (.add k)), p⟩, .val (.ref i), []⟩ := by simp [call, hm, setCall]
  have h : exec w (pre ++ [⟨t, .add k⟩]) = _ := exec_snoc w pre _
  simp only [Run.step, ht, hc] at h
  simp only [h]
  refine ⟨trivial, ⟨_, p, get_set hm _, ?_⟩, by simp [tracked], fun D hr hv =>
    wvalid_set hm ⟨.set (SSet.write m (.add k)), p⟩ (fun n hn => SSet.add_present_ver m (hw' i _ hm) k hk n hn) hr hv⟩
  show akeys (SMap.write SSet.useq m _).data = _
  rw [SMap.write_data]
  exact akeys_aset_mem _ _ hk

/-- `set.add(v1).add(v2)...`: every call returns the set, whether the element is new or not. -/
theorem set_add_returns (w : World) (i : Nat) (l : List Val) (h : IsSet w i l) (ks : List Val) :
    (exec w (chain (.obj i) 0 (ks.map .add))).outs = ks.map fun _ => .val (.ref i) := by
  have hl : ∀ w, (∃ d, IsSet w i d) → i < w.length := fun w ⟨_, _, _, h, _⟩ => getElem?_lt h
  have := chain_self (fun w => ∃ d, IsSet w i d) hl (ks.map .add)
    (fun w c hc ⟨d, hd⟩ => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨m, p, h, rfl⟩ := hd
      simp only [call, h, setCall]
      exact ⟨trivial, _, _, p, get_set h _, rfl⟩)
    ⟨w, [], [], [], w.length⟩ (.obj i) 0 ⟨l, h⟩ (by simp [resolve, Option.filter, hl w ⟨l, h⟩]) rfl
  simpa [exec, Function.comp_def] using this.1

/-! ### `getOrInsert` -/

/-- The value of a key, or undefined. -/
def valOf (d : List (Val × Val)) (k : Val) : Val := (alookup d k).getD .undef

theorem read_get_after_set (m : SMap.St Val Val) (hi : SMap.Inv m) (k v : Val) (b : Bool) (hk : k ∉ akeys m.data) :
    (SMap.read (SMap.write Val.seq m (.set k v b)) (.get k)).2.2 = SMap.write Val.seq m (.set k v b) := by
  have hn : alookup m.ks k = none := by
    cases h : alookup m.ks k with
    | none => rfl
    | some s => exact absurd (hi.ksSub k s h) hk
  have : alookup (SMap.write Val.seq m (.set k v b)).ks k = some m.heap.next := by
    simp [SMap.write, hn, alookup_append, Option.or, alookup_cons]
  simp [SMap.read, SMap.keySource, this]

/-- `getOrInsert(k, v)` where `k` is not a key: the world after it is the world after `set(k, v)`, and it
    returns `v`. -/
theorem call_getOrInsert_absent {w : World} (hw : WInv w) {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) {k : Val}
    (hk : k ∉ akeys d) (v : Val) (b : Bool) :
    (call w i (.getOrInsert k v b)).w = (call w i (.set k v b)).w ∧ (call w i (.getOrInsert k v b)).out = .val v := by
  obtain ⟨m, p, h, rfl⟩ := h
  have hi := hw i _ h
  have h1 := SMap.getOrInsert_spec Val.seq m hi k v b
  simp only [call, h, mapCall]
  refine ⟨?_, ?_⟩
  · simp only [SMap.getOrInsert, hk, ite_false, read_get_after_set m hi k v b hk]
  · rw [h1.1, h1.2]; simp [hk, resOut, alookup_aset_self]

/-- `getOrInsert(k, v)` where `k` is a key is `get(k)`. -/
theorem call_getOrInsert_present {w : World} {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) {k : Val}
    (hk : k ∈ akeys d) (v : Val) (b : Bool) : call w i (.getOrInsert k v b) = call w i (.read (.get k)) := by
  obtain ⟨m, p, h, rfl⟩ := h
  simp [call, h, mapCall, readObj, SMap.getOrInsert, hk]

theorem call_get {w : World} (hw : WInv w) {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) (k : Val) :
    ∃ m p m', w[i]? = some ⟨.map m, p⟩ ∧ m.data = d ∧ m'.data = d ∧
      (∀ n, n < m.heap.next → m'.heap.ver n = m.heap.ver n) ∧
      (call w i (.read (.get k))).w = w.set i ⟨.map m', p⟩ ∧ (call w i (.read (.get k))).out = .val (valOf d k) := by
  obtain ⟨m, p, h, rfl⟩ := h
  refine ⟨m, p, (SMap.read m (.get k)).2.2, h, rfl, SMap.read_data .., fun n hn => ?_, ?_, ?_⟩
  · have := SMap.keySource_ver m k n hn
    simp only [SMap.read]
    split <;> (rename_i heq; rw [heq] at this; exact this)
  · simp [call, h, mapCall, readObj]
  · simp only [call, h, mapCall, readObj, SMap.read_builtin m (hw i _ h)]
    rfl

/-- lib.reactivity.map.getorinsert. In every state of every program, with any reactions:
    - when `k` is not a key, the statement `map.getOrInsert(k, v)` leaves exactly the state that
      `map.set(k, v)` leaves, and the flush after it runs the same reactions, which see the same
      values; it returns `v`;
    - when `k` is a key, it returns the value of `k`, no reaction runs, and the entries stay the same;
    - in both cases it returns the value that `get(k)` returns after it. -/
theorem getOrInsert_like_set {s : Sys} (h : SInv s) {i : Nat} {d : List (Val × Val)} (hm : IsMap s.w i d)
    (k v : Val) (b : Bool) :
    (k ∉ akeys d →
      (s.step (.act [⟨.obj i, .getOrInsert k v b⟩])).1 = (s.step (.act [⟨.obj i, .set k v b⟩])).1 ∧
      (s.step (.act [⟨.obj i, .getOrInsert k v b⟩])).2.runs = (s.step (.act [⟨.obj i, .set k v b⟩])).2.runs ∧
      (s.step (.act [⟨.obj i, .getOrInsert k v b⟩])).2.outs = [.val v]) ∧
    (k ∈ akeys d → s.stable = true →
      (s.step (.act [⟨.obj i, .getOrInsert k v b⟩])).2 = ⟨[.val (valOf d k)], []⟩ ∧
      IsMap (s.step (.act [⟨.obj i, .getOrInsert k v b⟩])).1.w i d) ∧
    (call (call s.w i (.getOrInsert k v b)).w i (.read (.get k))).out = (call s.w i (.getOrInsert k v b)).out := by
  refine ⟨fun hk => ?_, fun hk hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := call_getOrInsert_absent h.w hm hk v b
    obtain ⟨a1, a2⟩ := exec_one s.w i hm.lt (.getOrInsert k v b)
    obtain ⟨b1, b2⟩ := exec_one s.w i hm.lt (.set k v b)
    simp only [Sys.step, Sys.flush, a1, a2, b1, h1, h2, and_self]
  · obtain ⟨m, p, m', h1, h2, h3, h4, h5, h6⟩ := call_get h.w hm k
    have hc : call s.w i (.getOrInsert k v b) = ⟨s.w.set i ⟨.map m', p⟩, .val (valOf d k), (call s.w i (.read (.get k))).deps⟩ := by
      rw [call_getOrInsert_present hm hk, ← h5, ← h6]
    rw [act_silent h hs h1 hc h4]
    exact ⟨rfl, m', p, get_set h1 _, h3⟩
  · have hw' := (call_good s.w i (.getOrInsert k v b)).1.2 h.w
    by_cases hk : k ∈ akeys d
    · obtain ⟨m, p, m', h1, h2, h3, h4, h5, h6⟩ := call_get h.w hm k
      rw [call_getOrInsert_present hm hk] at hw' ⊢
      have hm' : IsMap (call s.w i (.read (.get k))).w i d := ⟨m', p, by rw [h5]; exact get_set h1 _, h3⟩
      obtain ⟨_, _, _, _, _, _, _, _, h6'⟩ := call_get hw' hm' k
      rw [h6, h6']
    · obtain ⟨h1, h2⟩ := call_getOrInsert_absent h.w hm hk v b
      have hm' := (isMap_set hm k v b).2
      rw [h1] at hw' ⊢
      obtain ⟨_, _, _, _, _, _, _, _, h6'⟩ := call_get hw' hm' k
      rw [h6', h2]; simp [valOf, alookup_aset_self]

/-! ### Later changes notify a reaction -/

/-- A read whose facts say that a write bumps one of its sources: the write notifies the reaction, whatever
    ran in between. -/
theorem read_then {K V : Type} [DecidableEq K] {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : SMap.St K V) (hi : SMap.Inv m) (r : SMap.Read K) (ops : List (SMap.Op K V)) (x : SMap.Write K V)
    (hb : SMap.Facts seq r (SMap.read m r).1 (SMap.read m r).2.1 (SMap.run seq (SMap.read m r).2.2 ops) →
      ∃ s n, (⟨s, n⟩ : Dep) ∈ (SMap.read m r).2.1 ∧ (SMap.run seq (SMap.read m r).2.2 ops).heap.ver s <
        (SMap.write seq (SMap.run seq (SMap.read m r).2.2 ops) x).heap.ver s) :
    Notified (SMap.write seq (SMap.run seq (SMap.read m r).2.2 ops) x).heap (SMap.read m r).2.1 := by
  obtain ⟨_, ht⟩ := SMap.track_run htr _ (SMap.read_inv m hi r) ops r _ _ (SMap.track_read seq m hi r)
  by_cases hv : Valid (SMap.run seq (SMap.read m r).2.2 ops).heap (SMap.read m r).2.1
  · obtain ⟨s, n, h1, h2⟩ := hb (ht.2 hv)
    exact not_valid_of_bumped h1 hv h2
  · exact fun hv' => hv (hv'.back ht.1 (SMap.write_le ..))

/-- The call `c` changes the value of the key `k` of the map `i`: it sets a value that is not
    IsStrictlyEqual to the value of `k`, or it removes the entry. -/
inductive ValueChange (w : World) (i : Nat) (k : Val) : Call → Prop where
  | set {d : List (Val × Val)} (h : IsMap w i d) (v : Val) (b : Bool) (hv : SMap.sameVal Val.seq d k v = false) :
      ValueChange w i k (.set k v b)
  | delete {d : List (Val × Val)} (h : IsMap w i d) (hk : k ∈ akeys d) : ValueChange w i k (.delete k)
  | clear {d : List (Val × Val)} (h : IsMap w i d) (hk : k ∈ akeys d) : ValueChange w i k .clear

/-- A read of a key that is there: any later change of its value notifies the reaction. -/
theorem get_then (m : SMap.St Val Val) (hi : SMap.Inv m) (k : Val) (hk : k ∈ akeys m.data)
    (ops : List (SMap.Op Val Val)) :
    let D := (SMap.read m (.get k)).2.1
    let m' := SMap.run Val.seq (SMap.read m (.get k)).2.2 ops
    (∀ v b, SMap.sameVal Val.seq m'.data k v = false → Notified (SMap.write Val.seq m' (.set k v b)).heap D) ∧
    (k ∈ akeys m'.data → Notified (SMap.write Val.seq m' (.delete k)).heap D) ∧
    (k ∈ akeys m'.data → Notified (SMap.write Val.seq m' .clear).heap D) := by
  intro D m'
  have hi' : SMap.Inv m' := smap_run_inv _ _ _ (SMap.read_inv m hi _)
  have hsome : ∀ n, (SMap.read m (.get k)).1 ≠ .opt none ∨ n = n + 1 := by
    intro n; left
    rw [SMap.read_builtin m hi]
    obtain ⟨x, hx⟩ := alookup_isSome.mpr hk
    simp [SMap.builtin, hx]
  have hf : ∀ {P : Prop}, (∀ s n, D = [⟨s, n⟩] → alookup m'.ks k = some s → P) →
      SMap.Facts Val.seq (.get k) (SMap.read m (.get k)).1 D m' → P := by
    intro P h hf
    rcases hf with ⟨s, n, h1, h2, _⟩ | ⟨n, _, _, h3⟩
    · exact h s n h1 h2
    · rcases hsome n with h | h
      · exact absurd h3 h
      · omega
  refine ⟨fun v b hv => ?_, fun hk' => ?_, fun hk' => ?_⟩
  · refine read_then seq_trans m hi (.get k) ops _ (hf fun s n h1 h2 => ⟨s, n, ?_, ?_⟩)
    · show _ ∈ D; rw [h1]; simp
    · exact SMap.set_src_bumps Val.seq m' hi' k v b s h2 hv
  · refine read_then seq_trans m hi (.get k) ops _ (hf fun s n h1 h2 => ⟨s, n, ?_, ?_⟩)
    · show _ ∈ D; rw [h1]; simp
    · exact (SMap.delete_bumps Val.seq m' hi' k hk').2.2 s h2
  · refine read_then seq_trans m hi (.get k) ops _ (hf fun s n h1 h2 => ⟨s, n, ?_, ?_⟩)
    · show _ ∈ D; rw [h1]; simp
    · refine (SMap.clear_bumps Val.seq m' hi' ?_).2.2 k s h2
      intro e; rw [e] at hk'; simp at hk'

theorem evo_map_inv {m : SMap.St Val Val} {b : Body} (h : Evo (.map m) b) :
    ∃ ops, b = .map (SMap.run Val.seq m ops) := by
  cases h with | map _ ops => exact ⟨ops, rfl⟩

theorem evo_set_inv {m : SSet.St Val} {b : Body} (h : Evo (.set m) b) :
    ∃ ops, b = .set (SMap.run SSet.useq m ops) := by
  cases h with | set _ ops => exact ⟨ops, rfl⟩

/-- An object that is a map now was a map before. -/
theorem was_map {w w' : World} (h : Later w w') {i : Nat} (hi : i < w.length) {d : List (Val × Val)} (hm : IsMap w' i d) :
    ∃ d', IsMap w i d' := by
  obtain ⟨m', p', hm, _⟩ := hm
  obtain ⟨o, ho⟩ : ∃ o, w[i]? = some o := ⟨w[i], List.getElem?_eq_getElem hi⟩
  obtain ⟨o', ho', e⟩ := h.1 i o ho
  rw [hm] at ho'; cases ho'
  obtain ⟨b, p⟩ := o
  cases e with | map m ops => exact ⟨_, m, p, ho, rfl⟩

/-- An object that is a set now was a set before. -/
theorem was_set {w w' : World} (h : Later w w') {i : Nat} (hi : i < w.length) {l : List Val} (hm : IsSet w' i l) :
    ∃ l', IsSet w i l' := by
  obtain ⟨m', p', hm, _⟩ := hm
  obtain ⟨o, ho⟩ : ∃ o, w[i]? = some o := ⟨w[i], List.getElem?_eq_getElem hi⟩
  obtain ⟨o', ho', e⟩ := h.1 i o ho
  rw [hm] at ho'; cases ho'
  obtain ⟨b, p⟩ := o
  cases e with | set m ops => exact ⟨_, m, p, ho, rfl⟩

theorem get_then_world {w w' : World} (hw : WInv w) {i : Nat} {m : SMap.St Val Val} {p : List (String × Val)}
    (h : w[i]? = some ⟨.map m, p⟩) {k : Val} (hk : k ∈ akeys m.data)
    (hl : Later (w.set i ⟨.map (SMap.read m (.get k)).2.2, p⟩) w') {c : Call} (hc : ValueChange w' i k c) :
    WNotified (call w' i c).w (tag i (SMap.read m (.get k)).2.1) := by
  obtain ⟨o', ho', e⟩ := hl.1 i _ (get_set h _)
  obtain ⟨ops, hb⟩ := evo_map_inv e
  obtain ⟨b, p'⟩ := o'
  simp only at hb; subst hb
  have := get_then m (hw i _ h) k hk ops
  unfold WNotified
  cases hc with
  | set h' v b hv =>
    obtain ⟨m1, p1, h1, rfl⟩ := h'
    rw [ho'] at h1; cases h1
    simp only [call, ho', mapCall]
    rw [wvalid_tag (get_set ho' _)]
    exact this.1 v b hv
  | delete h' hk' =>
    obtain ⟨m1, p1, h1, rfl⟩ := h'
    rw [ho'] at h1; cases h1
    simp only [call, ho', mapCall]
    rw [wvalid_tag (get_set ho' _)]
    exact this.2.1 hk'
  | clear h' hk' =>
    obtain ⟨m1, p1, h1, rfl⟩ := h'
    rw [ho'] at h1; cases h1
    simp only [call, ho', mapCall]
    rw [wvalid_tag (get_set ho' _)]
    exact this.2.2 hk'

/-- A call of `getOrInsert` with the key `k`, or of `getOrInsertComputed` with `k` and any callback. -/
inductive Inserts (k : Val) : Call → Prop where
  | value (v : Val) (b : Bool) : Inserts k (.getOrInsert k v b)
  | computed (f : Val → Val) (b : Bool) : Inserts k (.getOrInsertComputed k f b)

/-- The value that such a call inserts: the second argument, or what the callback returns for the key. -/
def Call.inserted (k : Val) : Call → Val
  | .getOrInsert _ v _ => v
  | .getOrInsertComputed _ f _ => f k
  | _ => .undef

/-- `getOrInsert` and `getOrInsertComputed` read the key as `get` does: the result, the world after them and
    the dependencies that they record are those of a call of `get(k)`, made after `set(k, v)` with the value
    to insert if `k` was not a key. -/
theorem inserts_reads {w : World} {i : Nat} {d : List (Val × Val)} (h : IsMap w i d) {k : Val} {c : Call}
    (hc : Inserts k c) :
    ∃ b, call w i c =
      call (if k ∈ akeys d then w else (call w i (.set k (c.inserted k) b)).w) i (.read (.get k)) := by
  obtain ⟨m, p, h, rfl⟩ := h
  have key : ∀ v b, let w1 := if k ∈ akeys m.data then w else (call w i (.set k v b)).w
      call w i (.getOrInsert k v b) = call w1 i (.read (.get k)) := by
    intro v b
    by_cases hk : k ∈ akeys m.data
    · simp only [hk, ite_true]; exact call_getOrInsert_present ⟨m, p, h, rfl⟩ hk v b
    · have h1 : (call w i (.set k v b)).w = w.set i ⟨.map (SMap.write Val.seq m (.set k v b)), p⟩ := by
        simp [call, h, mapCall]
      simp only [hk, ite_false, h1]
      have h2 := get_set h ⟨.map (SMap.write Val.seq m (.set k v b)), p⟩
      simp [call, h, h2, mapCall, readObj, SMap.getOrInsert, hk]
  cases hc with
  | value v b => exact ⟨b, key v b⟩
  | computed f b =>
    have : call w i (.getOrInsertComputed k f b) = call w i (.getOrInsert k (f k) b) := by
      simp only [call, h, mapCall, computed_eq]
    exact ⟨b, this.trans (key (f k) b)⟩

theorem inserts_then {w w' : World} (hw : WInv w) {i : Nat} (hi : i < w.length) {k : Val} {c : Call} (hc : Inserts k c)
    (hl : Later (call w i c).w w') {c' : Call} (hc' : ValueChange w' i k c') :
    WNotified (call w' i c').w (onObj i (call w i c).deps) := by
  have hm : ∃ d, IsMap w' i d := by cases hc' <;> exact ⟨_, ‹IsMap w' i _›⟩
  obtain ⟨d', hm⟩ := hm
  obtain ⟨d, hd⟩ := was_map ((call_good w i c).1.trans hl) hi hm
  obtain ⟨b, he⟩ := inserts_reads hd hc
  have h1 : ∃ w1 d1, call w i c = call w1 i (.read (.get k)) ∧ WInv w1 ∧ IsMap w1 i d1 ∧ k ∈ akeys d1 := by
    by_cases hk : k ∈ akeys d
    · simp only [hk, ite_true] at he; exact ⟨w, d, he, hw, hd, hk⟩
    · simp only [hk, ite_false] at he
      exact ⟨_, _, he, (call_good w i _).1.2 hw, (isMap_set hd k _ b).2,
        mem_akeys_of_alookup (alookup_aset_self d k _)⟩
  obtain ⟨w1, d1, he, hw1, ⟨m, p, h, rfl⟩, hk⟩ := h1
  rw [he] at hl ⊢
  have h2 : call w1 i (.read (.get k)) = ⟨w1.set i ⟨.map (SMap.read m (.get k)).2.2, p⟩, resOut (SMap.read m (.get k)).1,
      tag i (SMap.read m (.get k)).2.1⟩ := by simp [call, h, mapCall, readObj]
  rw [h2] at hl ⊢
  have h3 : onObj i (tag i (SMap.read m (.get k)).2.1) = tag i (SMap.read m (.get k)).2.1 := by
    simp [onObj, tag]
  rw [h3]
  exact get_then_world hw1 h hk hl hc'

/-- lib.reactivity.map.getorinsert-tracks. Let a reaction of a program have called `getOrInsert(k, ...)` or
    `getOrInsertComputed(k, ...)` on the map `i` in its last run, among any other calls, whether or not `k` was
    a key then, on a map that this run did not create itself (`i < R.own`; the sources of the others are its
    own, `own_untracked`). After any later statements, when a statement (any list of calls) contains a call that
    changes the value of `k`, the flush after the statement runs the reaction again. -/
theorem getOrInsert_tracks (cs : List Stmt) (j : Nat) (R : Reaction) (hj : (after cs).rs[j]? = some R)
    (i : Nat) (k : Val) (c : Call) (hc : Inserts k c) (hR : (i, c) ∈ R.trace) (ho : i < R.own) (pre post : List BCall) (c' : Call)
    (hc' : ValueChange (exec (after cs).w pre).w i k c') :
    j ∈ ((after cs).step (.act (pre ++ ⟨.obj i, c'⟩ :: post))).2.runs.map (·.1) := by
  have h := after_inv cs
  have hlt : i < (exec (after cs).w pre).w.length := by
    cases hc' <;> exact IsMap.lt ‹_›
  exact act_runs_made h pre post i c' c j R hj hlt hR ho fun w0 hw0 hi hl => inserts_then hw0 hi hc hl hc'

/-! ### Objects that a run creates -/

/-- `setCall` and `mapCall` on `add`, `set`, `delete` and `clear`, and a write of a property, replace the object `i` only. -/
theorem heapAt_write (w : World) (i : Nat) {c : Call}
    (hc : (∃ k, c = .add k) ∨ (∃ k v b, c = .set k v b) ∨ (∃ k, c = .delete k) ∨ c = .clear ∨ ∃ n v, c = .setProp n v)
    {j : Nat} (hj : j ≠ i) : heapAt (call w i c).w j = heapAt w j := by
  have hs : ∀ o, heapAt (w.set i o) j = heapAt w j := fun o => by simp [heapAt, Ne.symm hj]
  unfold call
  rcases hc with ⟨k, rfl⟩ | ⟨k, v, b, rfl⟩ | ⟨k, rfl⟩ | rfl | ⟨n, v, rfl⟩ <;> split <;> try rfl
  all_goals first
    | (simp only [setProp]; split <;> (try split) <;> exact hs _)
    | (dsimp only; split <;> first | rfl | exact hs _)

/-- A reaction does not depend on a map or a set that its last run created, for example the result of `union`
    in its body (sec-createinstancesource): in every state of every program, writing such an object
    notifies nothing that the reaction read. -/
theorem own_untracked {s : Sys} (h : SInv s) {R : Reaction} (hR : R ∈ s.rs) {i : Nat} (ho : R.own ≤ i) {c : Call}
    (hc : (∃ k, c = .add k) ∨ (∃ k v b, c = .set k v b) ∨ (∃ k, c = .delete k) ∨ c = .clear ∨ ∃ n v, c = .setProp n v) :
    (∀ d ∈ R.deps, d.obj ≠ i) ∧ (WValid s.w R.deps → WValid (call s.w i c).w R.deps) := by
  have h1 : ∀ d ∈ R.deps, d.obj ≠ i := fun d hd => by have := (h.rs R hR).low d hd; omega
  exact ⟨h1, fun hv d hd => by rw [heapAt_write s.w i hc (h1 d hd)]; exact hv d hd⟩

/-! ### Stored values (lib.reactivity.builtins.shallow) -/

/-- The object `i` is not a `$state` proxy. -/
def Ordinary (w : World) (i : Nat) : Prop := ∃ o, w[i]? = some o ∧ ∀ s, o.body ≠ .state s

/-- No program makes an object reactive that was created as an ordinary one: not by storing it in a map or a
    set, nor in any other way. -/
theorem ordinary_later {w w' : World} (h : Later w w') {i : Nat} (ho : Ordinary w i) : Ordinary w' i := by
  obtain ⟨o, h1, h2⟩ := ho
  obtain ⟨o', h3, e⟩ := h.1 i o h1
  refine ⟨o', h3, fun s hs => ?_⟩
  rw [hs] at e
  cases hb : o.body with
  | state s' => exact h2 s' hb
  | map | set | alike | plain => rw [hb] at e; cases e

/-- A write of a property of an ordinary object changes no source of any object. -/
theorem setProp_heap {w : World} {i : Nat} (h : Ordinary w i) (n : String) (v : Val) (j : Nat) :
    heapAt (call w i (.setProp n v)).w j = heapAt w j := by
  obtain ⟨o, h1, h2⟩ := h
  have : (call w i (.setProp n v)).w = w.set i ⟨o.body, aset o.props n v⟩ := by
    simp only [call, h1, setProp]
  rw [this]
  by_cases hj : j = i
  · subst hj; rw [heapAt_of (get_set h1 _), heapAt_of h1]
  · simp [heapAt, Ne.symm hj]

/-- A value is stored in the object `i`: as the value of the key `k` of a map, or as an element of a set. -/
def Stored (w : World) (i : Nat) (v : Val) : Prop :=
  (∃ d k, IsMap w i d ∧ alookup d k = some v) ∨ (∃ l, IsSet w i l ∧ v ∈ l)

/-- What was stored comes out: `get(k)` returns the stored value itself, and the iteration of a map or of a set
    gives it. (sec-sveltemap-get, sec-sveltemap-values, sec-svelteset-values) -/
theorem stored_as_given {w : World} (hw : WInv w) (i : Nat) :
    (∀ d k v, IsMap w i d → alookup d k = some v →
      (call w i (.read (.get k))).out = .val v ∧
      ∃ l, (call w i (.read .values)).out = .entries l ∧ (k, v) ∈ l) ∧
    (∀ l v, IsSet w i l → v ∈ l →
      (call w i (.read (.has v))).out = .val (.bool true) ∧ (call w i (.read .values)).out = .keys l) := by
  refine ⟨fun d k v h hk => ⟨?_, d, ?_, alookup_mem hk⟩, fun l v h hv => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, h6⟩ := call_get hw h k
    rw [h6]; simp [valOf, hk]
  · obtain ⟨m, p, h, rfl⟩ := h
    simp only [call, h, mapCall, readObj, SMap.read_builtin m (hw i _ h)]; rfl
  · obtain ⟨m, p, h, rfl⟩ := h
    have hb := fun r => SMap.read_builtin m (hw i _ h) r
    refine ⟨?_, ?_⟩
    · simp only [call, h, setCall, readObj, setRead, SSet.read, SSet.Read.toMap, hb]
      simp only [SMap.builtin, resOutS]
      simp [show v ∈ akeys m.data from hv]
    · simp only [call, h, setCall, readObj, setRead, SSet.read, SSet.Read.toMap, hb]; rfl

/-- What the writing methods and the constructors store is their argument. -/
theorem stores_argument (w : World) (i : Nat) (k v : Val) (b : Bool) :
    ((∃ d, IsMap w i d) → Stored (call w i (.set k v b)).w i v) ∧
    ((∃ l, IsSet w i l) → Stored (call w i (.add v)).w i v) ∧
    (∀ l, (k, v) ∈ l → (∀ p ∈ l, p.1 = k → p = (k, v)) →
      Stored (w ++ [(Init.map l).obj]) w.length v) ∧
    (∀ l, v ∈ l → Stored (w ++ [(Init.set l).obj]) w.length v) := by
  have hf : ∀ (l d : List (Val × Val)), (∀ p ∈ l, p.1 = k → p = (k, v)) →
      (alookup d k = some v ∨ (k, v) ∈ l) → alookup (l.foldl (fun d p => aset d p.1 p.2) d) k = some v := by
    intro l
    induction l with
    | nil => intro d _ h; simpa using h
    | cons p l ih =>
      intro d hp h
      refine ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ?_
      by_cases e : p.1 = k
      · have := hp p (List.mem_cons_self ..) e
        subst this; exact Or.inl (alookup_aset_self ..)
      · rw [alookup_aset_other _ _ (Ne.symm e)]
        rcases h with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h | h
          · subst h; exact absurd rfl e
          · exact Or.inr h
  have hs : ∀ (l : List Val) (d : List (Val × Unit)), (v ∈ akeys d ∨ v ∈ l) →
      v ∈ akeys ((l.map fun k => (k, ())).foldl (fun d p => aset d p.1 p.2) d) := by
    intro l
    induction l with
    | nil => intro d h; simpa using h
    | cons x l ih =>
      intro d h
      refine ih _ ?_
      by_cases e : v = x
      · subst e; exact Or.inl (mem_akeys_of_alookup (alookup_aset_self d v ()))
      · rcases h with h | h
        · obtain ⟨u, hu⟩ := alookup_isSome.mpr h
          exact Or.inl (mem_akeys_of_alookup ((alookup_aset_other d () e).trans hu))
        · simp [e] at h; exact Or.inr h
  refine ⟨fun ⟨d, h⟩ => Or.inl ⟨_, k, (isMap_set h k v b).2, alookup_aset_self ..⟩, fun ⟨l, h⟩ => Or.inr ?_,
    fun l hl hu => Or.inl ⟨_, k, ⟨SMap.create l, [], by simp [Init.obj], rfl⟩, hf l [] hu (Or.inr hl)⟩,
    fun l hl => Or.inr ⟨_, ⟨SSet.create l, [], by simp [Init.obj], rfl⟩, hs l [] (Or.inr hl)⟩⟩
  obtain ⟨m, p, h, rfl⟩ := h
  refine ⟨SSet.elems (SSet.write m (.add v)), ⟨_, p, by simp only [call, h, setCall]; exact get_set h _, rfl⟩, ?_⟩
  show v ∈ akeys (SMap.write SSet.useq m _).data
  rw [SMap.write_data]
  exact mem_akeys_of_alookup (alookup_aset_self m.data v ())

/-- lib.reactivity.builtins.shallow. Let `r` be an object that is not a `$state` proxy at some state `s` of a
    program. After any later statements, which can store it in any maps and sets (`stores_argument`), a
    statement that writes any property of it runs no reaction, whatever the reactions have called: also
    those that read the object from a map or a set and its property from the object. -/
theorem shallow {s : Sys} (h : SInv s) {r : Nat} (ho : Ordinary s.w r)
    (cs : List Stmt) (hs : (run s cs).1.stable = true) (n : String) (v : Val) :
    ((run s cs).1.step (.act [⟨.obj r, .setProp n v⟩])).2.runs = [] ∧
    ((run s cs).1.step (.act [⟨.obj r, .setProp n v⟩])).1.rs = (run s cs).1.rs := by
  obtain ⟨_, hl⟩ := run_inv h cs
  have ho' := ordinary_later hl ho
  obtain ⟨o, h1, _⟩ := id ho'
  obtain ⟨e, _⟩ := exec_one (run s cs).1.w r (getElem?_lt h1) (.setProp n v)
  rw [act_quiet _ hs _ fun R _ hv d hd => by rw [e, setProp_heap ho']; exact hv d hd]
  exact ⟨rfl, rfl⟩

/-- Reading a value from a map or a set records dependencies on sources of the map or the set only, never on the
    object that is the value. -/
theorem read_deps (w : World) (i : Nat) (r : SMap.Read Val) : ∀ d ∈ (call w i (.read r)).deps, d.obj = i := by
  have ht : ∀ D : List Dep, ∀ d ∈ tag i D, d.obj = i := fun D d hd => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl
  have hr : ∀ d ∈ (readObj w i r).deps, d.obj = i := by
    unfold readObj
    split
    · exact ht _
    · split
      · exact ht _
      · exact fun _ h => nomatch h
    · exact fun _ h => nomatch h
  unfold call
  split
  · exact fun _ h => nomatch h
  · dsimp only
    split
    · exact hr
    · exact hr
    · exact fun _ h => nomatch h

/-- lib.reactivity.builtins.shallow, for a stored object of any kind, also one that is reactive by itself: a
    write of a property of `r` runs a reaction only if some reaction read a source of `r` itself. Storing
    `r` in maps and sets and reading it from them (`read_deps`) is not enough. -/
theorem shallow_any {s : Sys} (hs : s.stable = true) {r : Nat} (hr : r < s.w.length)
    (hd : ∀ R ∈ s.rs, ∀ d ∈ R.deps, d.obj ≠ r) (n : String) (v : Val) :
    (s.step (.act [⟨.obj r, .setProp n v⟩])).2.runs = [] := by
  obtain ⟨e, _⟩ := exec_one s.w r hr (.setProp n v)
  rw [act_quiet s hs _ fun R hR hv d hd' => by
    rw [e, heapAt_write s.w r (.inr (.inr (.inr (.inr ⟨n, v, rfl⟩)))) (hd R hR d hd')]; exact hv d hd']

/-- lib.reactivity.builtins.shallow, for a write through the map: `map.get(k).n = v` runs no reaction when the
    value of `k` is an object that is not a `$state` proxy, and it writes the property of the object that was
    stored. -/
theorem shallow_through_get {s : Sys} (h : SInv s) (hs : s.stable = true) {i r : Nat} {d : List (Val × Val)}
    (hm : IsMap s.w i d) {k : Val} (hk : alookup d k = some (.ref r)) (ho : Ordinary s.w r) (n : String) (v : Val) :
    let x := s.step (.act [⟨.obj i, .read (.get k)⟩, ⟨.res 0, .setProp n v⟩])
    x.2 = ⟨[.val (.ref r), .val v], []⟩ ∧
      ∃ o o' : Obj, s.w[r]? = some o ∧ x.1.w[r]? = some o' ∧ o'.props = aset o.props n v := by
  obtain ⟨m, p, m', h1, h2, h3, h4, h5, h6⟩ := call_get h.w hm k
  have hg := (call_good s.w i (.read (.get k))).1
  have ho' := ordinary_later hg ho
  obtain ⟨o', g1, g2⟩ := ho'
  have hval : (call s.w i (.read (.get k))).out = .val (.ref r) := by rw [h6]; simp [valOf, hk]
  have hout : ∀ w : World, w[r]? = some o' → (call w r (.setProp n v)).out = .val v ∧
      (call w r (.setProp n v)).w = w.set r ⟨o'.body, aset o'.props n v⟩ := by
    intro w hw
    simp only [call, hw, setProp, and_self]
  have hx : (exec s.w [⟨.obj i, .read (.get k)⟩, ⟨.res 0, .setProp n v⟩]).w =
        (call (call s.w i (.read (.get k))).w r (.setProp n v)).w ∧
      (exec s.w [⟨.obj i, .read (.get k)⟩, ⟨.res 0, .setProp n v⟩]).outs = [.val (.ref r), .val v] := by
    simp [exec, Run.step, resolve, Option.filter, hm.lt, hval, getElem?_lt g1, (hout _ g1).1]
  intro x
  have hxe : x = (⟨_, s.rs⟩, ⟨_, []⟩) := act_quiet s hs _ fun R hR hv => by
    rw [hx.1]
    intro e he
    rw [setProp_heap ⟨o', g1, g2⟩, h5]
    exact wvalid_set h1 ⟨.map m', p⟩ h4 (h.rs R hR).recd hv e he
  obtain ⟨o, q1, q2⟩ := ho
  have hp : o'.props = o.props := by
    rw [h5] at g1
    by_cases hir : i = r
    · subst hir
      rw [get_set h1] at g1; cases g1
      rw [h1] at q1; cases q1; rfl
    · simp [hir, q1] at g1; subst g1; rfl
  refine ⟨by rw [hxe, hx.2], o, ⟨o'.body, aset o'.props n v⟩, q1, ?_, by simp [hp]⟩
  rw [hxe]
  show (exec s.w _).w[r]? = _
  rw [hx.1, (hout _ g1).2]
  exact get_set g1 _

end Pkg20StdlibReactivity03
end SvelteStdlib
