/-
  Annex D.6 (SvelteRender), package 15-components-06: the context functions at every point of every
  program (`run cs`, where `cs` is any list of steps).

  * context.set.returns: `set_returns`, `set_only`.
  * context.key: `read_after_set`, `same_key`, `svz_num`, `svz_types`, `new_object_key`.
  * context.all: `all_entries`, `all_order`, `all_inherited_first`.
-/
import SvelteRender.Pkg15Components06Laws

namespace SvelteRender.Pkg15Components06

open SvelteRender.Comp (CMap cset cget ckeys applySets)
open SvelteRender.Pkg09ControlFlow05 (JNum)

/-- [[Contexts]] of the current context `c` after a context function that sets nothing
    (sec-getcontextmap step 3). -/
def Ctx.touch (x : Ctx) (c : Nat) : Ctx := { x with recs := setMap x.recs c (mapOf x.recs c) }

theorem touch_gp (x : Ctx) (c i : Nat) : ((x.touch c).recs[i]?.map fun r : Rec => (r.given, r.parent)) =
    x.recs[i]?.map fun r : Rec => (r.given, r.parent) := setMap_gp _ _ _ _

theorem setsOf_touch (x : Ctx) (c a : Nat) : (x.touch c).setsOf a = x.setsOf a := by
  simp only [Ctx.setsOf, givenOf_congr a (touch_gp x c a)]; rfl

theorem nearest_touch {x : Ctx} (h : Inv x) (c d : Nat) (k : Val) :
    (x.touch c).nearest d k = x.nearest d k := by
  simp only [Ctx.nearest, chain_congr h.wf d fun i _ => touch_gp x c i, setsOf_touch]

theorem touch_touch {x : Ctx} (h : Inv x) {c : Nat} (hc : x.cur = some c) :
    (x.touch c).touch c = x.touch c := by
  have hl := h.lt c (by simp [hc])
  have : mapOf (setMap x.recs c (mapOf x.recs c)) c = mapOf x.recs c := by
    simp [mapOf, nearF, setMap_get, List.getElem?_eq_getElem hl]
  simp only [Ctx.touch, setMap_setMap, this]

/-- The result of a function of `createContext` (sec-createcontext) in closed form. -/
theorem callFn_get {x : Ctx} (h : Inv x) {c : Nat} (hc : x.cur = some c) (K : Nat) (args : List Val) :
    callFn x K args .get = (x.touch c, match x.nearest c (.obj K) with
      | some v => .val v
      | none => .err "missing_context") := by
  have h1 : x.has (.obj K) = (x.touch c, .val (.bool (x.nearest c (.obj K)).isSome)) := has_eq h hc _
  simp only [callFn, h1]
  cases hn : x.nearest c (.obj K) with
  | none => rfl
  | some v =>
    simp only [Option.isSome_some]
    have h2 : Inv (x.touch c) := inv_acts h (.touch hc)
    have h3 : (x.touch c).get (.obj K) = ((x.touch c).touch c, _) := get_eq h2 hc _
    rw [h3, touch_touch h hc, nearest_touch h, hn]
    rfl

theorem acts_callFn {x : Ctx} (h : Inv x) (K : Nat) (args : List Val) (f : FnKind) :
    Acts x (callFn x K args f).1 := by
  cases f with
  | set => exact acts_set h _ _
  | has => exact acts_has h _
  | get =>
    cases hc : x.cur with
    | none => simp only [callFn, Ctx.has, getMap_none hc, outside]; exact .same
    | some c => rw [callFn_get h hc]; exact .touch hc

theorem acts_evalOp {s : St} (h : Inv s.ctx) (o : Op) : Acts s.ctx (evalOp s o).1.ctx := by
  cases o with
  | copy | object | create | elem => exact .same
  | set k v => exact acts_set h _ _
  | get k => exact acts_get h _
  | has k => exact acts_has h _
  | all => exact acts_all h
  | keyAt i =>
    have := acts_all h
    simp only [evalOp]; split <;> simp_all
  | valAt i =>
    have := acts_all h
    simp only [evalOp]; split <;> simp_all
  | call f args =>
    simp only [evalOp]
    split
    · split
      · exact acts_callFn h _ _ _
      · exact .same
    · exact .same

theorem inv_step {s : St} (h : Inv s.ctx) (c : Cmd) : Inv (step s c).ctx := by
  cases c with
  | op d o => exact inv_acts h (acts_evalOp h o)
  | enter => exact inv_push h _
  | mount opt => exact inv_push h _
  | leave => exact inv_pop h

theorem inv_foldl (cs : List Cmd) : ∀ {s : St}, Inv s.ctx → Inv (cs.foldl step s).ctx := by
  induction cs with
  | nil => exact fun h => h
  | cons c cs ih => exact fun h => ih (inv_step h c)

/-- The invariant holds at every point of every program (sec-getcontextmap). -/
theorem inv_run (cs : List Cmd) : Inv (run cs).ctx := inv_foldl cs inv_init

theorem run_append (cs ds : List Cmd) : run (cs ++ ds) = ds.foldl step (run cs) := by
  simp [run, List.foldl_append]

theorem run_snoc (cs : List Cmd) (c : Cmd) : run (cs ++ [c]) = step (run cs) c := by
  simp [run_append]

/-! ## setContext -/

/-- What the nearest contexts have set is what is visible, read from its end (context.get.nearest). -/
theorem nearest_visible (x : Ctx) (c : Nat) (k : Val) : x.nearest c k = lastSet k (x.visible c) := by
  rw [Ctx.visible, lastSet_flatMap, Ctx.nearest]

/-- After `setContext(k, v)`, a key that is SameValueZero to `k` has the value `v` in the current
    context, and every other key has the value that it had (context.set.own-component, context.key). -/
theorem nearest_set {x : Ctx} (h : Inv x) {c : Nat} (hc : x.cur = some c) (k v k' : Val) :
    (x.set k v).1.nearest c k' = if svz k k' then some v else x.nearest c k' := by
  rw [set_eq h hc, nearest_visible,
    visible_set h hc k v _ fun i => setMap_gp x.recs c i _, lastSet_append, lastSet_one,
    ← nearest_visible]
  split <;> rfl

/-- **`setContext` returns its second argument** (context.set.returns): at every point of every program
    where a component context is current, the result of `x_d = setContext(k, v)` is the value of `v`,
    which the variable `x_d` then holds, for all values `k` and `v`; without a current component context
    the call throws and the variable keeps its value. -/
theorem set_returns (cs : List Cmd) (d : Nat) (k v : Arg) :
    let s := run cs
    let t := run (cs ++ [.op d (.set k v)])
    (∀ c, s.ctx.cur = some c → t.log = s.log ++ [.val (s.arg v)] ∧ t.vars d = s.arg v) ∧
    (s.ctx.cur = none → t.log = s.log ++ [outside] ∧ t.vars d = s.vars d ∧ t.ctx = s.ctx) := by
  intro s t
  have ht : t = step s (.op d (.set k v)) := run_snoc _ _
  rw [ht]
  constructor
  · intro c hc
    have h1 := set_eq (inv_run cs) hc (s.arg k) (s.arg v)
    simp only [step, evalOp]
    rw [h1]
    simp [assign]
  · intro hc
    simp [step, evalOp, Ctx.set, getMap_none hc, outside, assign]

/-- **What `setContext(k, v)` changes** (context.set.returns, context.create.set): it records the entry
    for the current context and nothing else: the heap and the current context stay, and the values of
    all keys in the current context are those of `nearest_set`. -/
theorem set_only (cs : List Cmd) (k v : Arg) (c : Nat) (hc : (run cs).ctx.cur = some c) :
    let s := run cs
    let r := evalOp s (.set k v)
    r.2 = .val (s.arg v) ∧ r.1.heap = s.heap ∧ r.1.vars = s.vars ∧ r.1.ctx.cur = s.ctx.cur ∧
      r.1.ctx.sets = s.ctx.sets ++ [(c, s.arg k, s.arg v)] ∧
      ∀ k', r.1.ctx.nearest c k' = if svz (s.arg k) k' then some (s.arg v) else s.ctx.nearest c k' := by
  intro s r
  refine ⟨?_, rfl, rfl, ?_, ?_, fun k' => nearest_set (inv_run cs) hc _ _ k'⟩
  · show (s.ctx.set _ _).2 = _; rw [set_eq (inv_run cs) hc]
  · show (s.ctx.set _ _).1.cur = _; rw [set_eq (inv_run cs) hc]
  · show (s.ctx.set _ _).1.sets = _; rw [set_eq (inv_run cs) hc]

/-! ## Keys -/

/-- `getContext(k)` and `hasContext(k)` at every point of every program (context.get, context.has,
    context.key): the value that the nearest context has set last under a key that is SameValueZero to
    `k`, and whether there is one. -/
theorem read_nearest (cs : List Cmd) (k : Arg) (c : Nat) (hc : (run cs).ctx.cur = some c) :
    let s := run cs
    (evalOp s (.get k)).2 = .val ((s.ctx.nearest c (s.arg k)).getD .undef) ∧
      (evalOp s (.has k)).2 = .val (.bool (s.ctx.nearest c (s.arg k)).isSome) := by
  intro s
  constructor
  · show (s.ctx.get _).2 = _; rw [get_eq (inv_run cs) hc]
  · show (s.ctx.has _).2 = _; rw [has_eq (inv_run cs) hc]

/-- **Any value is a key, and keys are compared with SameValueZero** (context.key): for every value of
    `k` and `k'`, `getContext(k')` after `setContext(k, v)` gives the value of `v` when the keys are
    SameValueZero, and otherwise what it gave before; the same for `hasContext`. -/
theorem read_after_set (cs : List Cmd) (k v k' : Arg) (c : Nat) (hc : (run cs).ctx.cur = some c) :
    let s := run cs
    let t := (evalOp s (.set k v)).1
    (evalOp t (.get k')).2 = (if svz (s.arg k) (s.arg k') then .val (s.arg v) else (evalOp s (.get k')).2) ∧
      (evalOp t (.has k')).2 =
        (if svz (s.arg k) (s.arg k') then .val (.bool true) else (evalOp s (.has k')).2) := by
  intro s t
  have hi : Inv t.ctx := inv_acts (inv_run cs) (acts_evalOp (inv_run cs) (.set k v))
  have ht : t.ctx.cur = some c := by rw [(set_only cs k v c hc).2.2.2.1, hc]
  have hn := (set_only cs k v c hc).2.2.2.2.2 (s.arg k')
  have ha : t.arg k' = s.arg k' := by cases k' <;> rfl
  have h1 : (evalOp t (.get k')).2 = .val ((t.ctx.nearest c (s.arg k')).getD .undef) := by
    show (t.ctx.get _).2 = _; rw [get_eq hi ht, ha]
  have h2 : (evalOp t (.has k')).2 = .val (.bool (t.ctx.nearest c (s.arg k')).isSome) := by
    show (t.ctx.has _).2 = _; rw [has_eq hi ht, ha]
  rw [h1, h2, hn, (read_nearest cs k' c hc).1, (read_nearest cs k' c hc).2]
  constructor <;> split <;> rfl

/-- **Two keys that are SameValueZero are one key** (context.key): both are read alike at every
    point. -/
theorem same_key (cs : List Cmd) (k k' : Arg) (h : svz ((run cs).arg k) ((run cs).arg k') = true) :
    (evalOp (run cs) (.get k)).2 = (evalOp (run cs) (.get k')).2 ∧
      (evalOp (run cs) (.has k)).2 = (evalOp (run cs) (.has k')).2 := by
  cases hc : (run cs).ctx.cur with
  | none => simp [evalOp, Ctx.get, Ctx.has, getMap_none hc]
  | some c =>
    have hs : ∀ a, svz a ((run cs).arg k) = svz a ((run cs).arg k') := fun a => by
      rw [svz_eq, svz_eq, (svz_iff _ _).mp h]
    have : (run cs).ctx.nearest c ((run cs).arg k) = (run cs).ctx.nearest c ((run cs).arg k') := by
      simp only [Ctx.nearest, lastSet, hs]
    simp only [read_nearest cs _ c hc, this, and_self]

/-- SameValueZero on Numbers (context.key): NaN is the same key as NaN, 0 as -0, and no two other
    different Numbers are the same. -/
theorem svz_num (x y : JNum) : svz (.num x) (.num y) = true ↔
    x = y ∨ (x = .negZero ∧ y = .fin 0) ∨ (x = .fin 0 ∧ y = .negZero) := by
  cases x <;> cases y <;> simp [svz, numSvz]

/-- SameValueZero on other values (context.key): objects are the same key exactly when they are the
    same object, Symbols when they are the same Symbol, Strings when they have the same code units, and
    a Number is no String, BigInt, Boolean or object. -/
theorem svz_types (a b : Nat) (u w : List UInt16) (x : JNum) (n : Int) (q : Bool) :
    (svz (.obj a) (.obj b) = true ↔ a = b) ∧ (svz (.sym a) (.sym b) = true ↔ a = b) ∧
      (svz (.str u) (.str w) = true ↔ u = w) ∧ svz (.num x) (.str u) = false ∧
      svz (.num x) (.big n) = false ∧ svz (.num x) (.bool q) = false ∧ svz (.num x) (.obj a) = false ∧
      svz .undef .null = false := by
  simp [svz]

/-! ## getAllContexts -/

theorem cget_iff_mem {m : CMap Val Val} (hn : (ckeys m).Nodup) (k v : Val) :
    (k, v) ∈ m ↔ cget k m = some v := by
  induction m with
  | nil => simp [cget]
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    simp only [ckeys, List.map_cons, List.nodup_cons] at hn
    by_cases hk : k' = k
    · subst hk
      simp only [cget, ite_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hn.1
      · intro h; exact .inl h.symm
    · simp only [cget, hk, ite_false, List.mem_cons, Prod.mk.injEq, Ne.symm hk, false_and, false_or]
      exact ih hn.2

theorem cget_mem_ckeys {m : CMap Val Val} {k v : Val} (h : cget k m = some v) : k ∈ ckeys m := by
  induction m with
  | nil => simp [cget] at h
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    by_cases hk : k' = k
    · simp [ckeys, hk]
    · simp only [cget, hk, ite_false] at h
      simp only [ckeys, List.map_cons, List.mem_cons]
      exact .inr (ih h)

theorem nodup_eraseDups (n : Nat) : ∀ l : List Val, l.length ≤ n → l.eraseDups.Nodup := by
  induction n with
  | zero => intro l h; simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
  | succ n ih =>
    intro l h
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      have := List.length_filter_le (fun b => !b == a) l
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_⟩
      simp only [List.length_cons] at h
      omega

theorem canon_canon (k : Val) : canon (canon k) = canon k := by
  cases k with
  | num x => cases x <;> rfl
  | _ => rfl

/-- **The entries of `getAllContexts()`** (context.all): at every point of every program where a
    component context is current, the call returns a Map in which no two keys are SameValueZero, and
    whose value for a key is the one that `getContext` gives for it; so it has an entry for a key exactly
    when the instance or an ancestor has set the key. -/
theorem all_entries (cs : List Cmd) (c : Nat) (hc : (run cs).ctx.cur = some c) :
    ∃ m, (evalOp (run cs) .all).2 = .map m ∧
      (m.Pairwise fun e e' => svz e.1 e'.1 = false) ∧
      (∀ e ∈ m, (run cs).ctx.nearest c e.1 = some e.2) ∧
      (∀ k v, (run cs).ctx.nearest c k = some v → (canon k, v) ∈ m) := by
  refine ⟨_, by show ((run cs).ctx.all).2 = _; rw [all_eq (inv_run cs) hc], ?_⟩
  have hk := ckeys_mapSets ((run cs).ctx.visible c)
  have hn : (ckeys (mapSets ((run cs).ctx.visible c) [])).Nodup := by
    rw [hk]; exact nodup_eraseDups _ _ (Nat.le_refl _)
  have hcan : ∀ e ∈ mapSets ((run cs).ctx.visible c) [], canon e.1 = e.1 := by
    intro e he
    have h1 : e.1 ∈ ckeys (mapSets ((run cs).ctx.visible c) []) := List.mem_map_of_mem (f := Prod.fst) he
    rw [hk, List.mem_eraseDups] at h1
    obtain ⟨e', _, h2⟩ := List.mem_map.mp h1
    rw [← h2, canon_canon]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (mapSets ((run cs).ctx.visible c) []).Pairwise fun e e' => e.1 ≠ e'.1 :=
      List.pairwise_map.mp hn
    refine List.Pairwise.imp_of_mem ?_ h1
    intro a b ha hb hab
    rw [svz_eq, hcan a ha, hcan b hb]
    simp [hab]
  · intro e he
    have := (cget_iff_mem hn e.1 e.2).mp he
    rw [← hcan e he, cget_visible] at this
    exact this
  · intro k v h
    rw [← cget_visible] at h
    exact (cget_iff_mem hn _ _).mpr h

/-- **The order of the entries of `getAllContexts()`** (context.all): the keys are those of the entries
    of the `context` option at the root of the chain and then of the `setContext` calls of the instance
    and its ancestors, in time order, each key at its first place (with -0 stored as +0). -/
theorem all_order (cs : List Cmd) (c : Nat) (hc : (run cs).ctx.cur = some c) :
    let x := (run cs).ctx
    ∃ m, (evalOp (run cs) .all).2 = .map m ∧
      m.map Prod.fst = (((chain x.recs c).reverse.flatMap (givenOf x.recs) ++
        setBy x.sets (chain x.recs c)).map fun e => canon e.1).eraseDups := by
  intro x
  refine ⟨_, by show ((run cs).ctx.all).2 = _; rw [all_eq (inv_run cs) hc], ?_⟩
  rw [← (inv_run cs).time c (by simp [hc])]
  exact ckeys_mapSets _

/-- **The inherited entries come first** (context.all): the keys that the ancestors of the instance have
    set, in the order in which they were first set, and then the keys that only the instance has set,
    in the order in which it first set them. -/
theorem all_inherited_first (cs : List Cmd) (c : Nat) (hc : (run cs).ctx.cur = some c) :
    let x := (run cs).ctx
    ∃ m anc, (evalOp (run cs) .all).2 = .map m ∧ chain x.recs c = c :: anc ∧ (∀ a ∈ anc, a < c) ∧
      let inherited := ((anc.reverse.flatMap x.setsOf).map fun e => canon e.1).eraseDups
      m.map Prod.fst = inherited ++
        (((x.setsOf c).map fun e => canon e.1).filter fun k => !inherited.contains k).eraseDups := by
  intro x
  obtain ⟨anc, h1, h2⟩ := chain_cons (inv_run cs).wf ((inv_run cs).lt c (by simp [hc]))
  refine ⟨_, anc, by show ((run cs).ctx.all).2 = _; rw [all_eq (inv_run cs) hc], h1, h2, ?_⟩
  have h3 : ∀ m : CMap Val Val, m.map Prod.fst = ckeys m := fun _ => rfl
  rw [h3, ckeys_mapSets]
  simp only [Ctx.visible, h1, List.reverse_cons, List.flatMap_append, List.map_append,
    List.eraseDups_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 2
  simp only [List.removeAll]
  apply List.filter_congr
  intro k _
  simp [x]

end SvelteRender.Pkg15Components06
