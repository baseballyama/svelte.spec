/-
  Annex D.1, package 04-state-11: the hypotheses of the theorems hold of the programs that the executable runs.

  * `env_kind`, `env_mute`, `env_keeps`: for every list of objects and every list of functions of the input, the environment of the executable satisfies `EnvKind`, `Mute` and `Keeps`: the functions of the input print a line and evaluate an
    expression, which can read state, or throw. `foot_ok`: `EnvFoot`, for the environment without functions.
  * `heap_layered`: the objects of every input are layered.
  * `graph_ok`, `clonable_C`, and the snapshot of a state proxy with a cycle: the hypotheses of `Pkg04State11Total.lean`.
  * examples: objects for every step of Clone, on which snapshots complete, among them one with a cycle; the hypotheses of the theorems about them; and a snapshot in a reaction.

  Clause references: sec-snapshot, sec-snapshot-clone.
-/
import SvelteReactivity.Pkg04State11Command
import SvelteReactivity.Pkg04State11Flat
import SvelteReactivity.Pkg04State11Track
import SvelteReactivity.Pkg04State11Total

namespace SvelteReactivity.Pkg04State11.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07 SvelteReactivity.Pkg04State11 SvelteReactivity.Pkg04State11.Cmd
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg04State07.Cmd (h0 σ0)
open SvelteReactivity.Pkg04State06 (Prm Ev EnvStays EnvSrc StaysAt SrcAt prm_stays prm_src)

set_option linter.unusedVariables false

/-! ### The environments of the executable -/

section env
variable (l : List Obj) (dev : Bool) (fs : List Fn)

/-- What the steps of the runtime keep, the functions of the input keep. -/
theorem fns_keep {W : ∀ {α : Type}, H PV → Prg (SV PV) (Res PV α) → Prop} (mk : ∀ E : Env PV, (∀ f t a, Ev W (E.fns f t a)) → (∀ v, Ev W (E.toPrim v)) → Prm E W) (hA : ∀ o : HObj PV, Ev W (allocObj o))
    (hP : ∀ s : String, Ev W (printL s : M PV Unit)) (hX : ∀ {α : Type} (e : Err), Ev W (M.throw e : M PV α)) : ∀ n f t a, Ev W ((envOf l dev fs n).fns f t a)
  | 0, _, _, _ => hX _
  | n + 1, f, t, a => by
    have L : Prm (envOf l dev fs n) W := mk _ (fns_keep mk hA hP hX n) (fun _ => by cases n <;> exact hX _)
    show Ev W (match fs[f]? with | some f => callOf (envOf l dev fs n) l f t | none => M.pure .undef)
    split
    · rename_i g _
      unfold callOf
      refine L.bind (fun _ => ?_) ?_
      · split
        · exact hX _
        · exact prm_evalE (C := ⟨envOf l dev fs n, heapOf l, sideOf l 0 0 0 0, 0⟩) L hA (jsOf l) _ _
      · split
        · exact hP _
        · exact L.pure _
    · exact L.pure _

theorem prims_keep {W : ∀ {α : Type}, H PV → Prg (SV PV) (Res PV α) → Prop} (hX : ∀ {α : Type} (e : Err), Ev W (M.throw e : M PV α)) (n : Nat) (v : XJ PV) : Ev W ((envOf l dev fs n).toPrim v) := by
  cases n <;> exact hX _

theorem env_kind (n : Nat) : EnvKind (envOf l dev fs n) :=
  ⟨fns_keep l dev fs (fun E h1 h2 => prm_kind ⟨h1, h2⟩) kind_alloc (fun _ h => .same rfl rfl) (fun _ h => .refl h) n, prims_keep l dev fs (fun _ h => .refl h) n⟩

theorem env_mute (n : Nat) : Mute (envOf l dev fs n) :=
  ⟨fns_keep l dev fs (fun E h1 h2 => prm_mute ⟨h1, h2⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) n, prims_keep l dev fs (fun _ _ => rfl) n⟩

theorem stays_same {h h' : H PV} (h1 : h'.nsrc = h.nsrc) (h2 : h'.rx = h.rx) (h3 : h'.inits = h.inits) (h4 : h'.prx = h.prx) : Pkg04State06.Stays h h' :=
  ⟨by rw [h1]; exact Nat.le_refl _, h2, fun s _ => by rw [h3], fun i r hr => ⟨r, by unfold prxAt at hr ⊢; rw [h4]; exact hr, rfl, rfl, fun _ _ h => h⟩⟩

theorem env_stays (n : Nat) : EnvStays (envOf l dev fs n) :=
  ⟨fns_keep l dev fs (fun E h1 h2 => prm_stays ⟨h1, h2⟩) (fun _ h => stays_same rfl rfl rfl rfl) (fun _ h => stays_same rfl rfl rfl rfl) (fun _ h => .refl h) n, prims_keep l dev fs (fun _ h => .refl h) n⟩

theorem env_src (n : Nat) : EnvSrc (envOf l dev fs n) :=
  ⟨fns_keep l dev fs (fun E h1 h2 => prm_src ⟨h1, h2⟩) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) n,
    prims_keep l dev fs (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) n⟩

theorem env_keeps (n : Nat) : Keeps (envOf l dev fs n) := ⟨env_kind l dev fs n, env_src l dev fs n, env_stays l dev fs n⟩

theorem foot_ok : EnvFoot (envOf l dev fs 0) := ⟨fun A f t args h => .ret (.refl h), fun A v h => .ret (.refl h)⟩

theorem normal_back {a b : Nat} {o : Host PV} : ((normal a o).proto = some (.ext b) → b < a) ∧ ∀ t, (normal a o).pxy = some (.ext b, t) → b < a := by
  constructor
  · intro h
    simp only [normal] at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · intro t h
    simp only [normal] at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h

/-- The objects of every input refer to earlier ones as their prototypes and targets. -/
theorem heap_layered : (heapOf l).Layered := by
  constructor
  · intro a b h
    unfold heapOf at h
    split at h
    · exact normal_back.1 h
    · unfold outer at h
      split at h
      · cases h
      · split at h <;> cases h
  · intro a b t h
    unfold heapOf at h
    split at h
    · exact normal_back.2 t h
    · unfold outer at h
      split at h
      · cases h
      · split at h <;> cases h

end env

/-! ### Objects for every step of Clone -/

/-- An own enumerable data property. -/
def dat (s : String) (v : XJ PV) : PKey × Desc PV := (.str s, .data v true true true)

/-- 0 to 5: the prototypes of Object, Array, Map, Set, Date and EventTarget; 6: that of functions; 7: a function; 8: the prototype of a class with `toJSON() { return { v: 1 } }`; 9: an instance of it; 10: `Object.create(null)` with `a` and a function;
  11: a Map; 12: an EventTarget; 13: `{ v: 1 }`; 14: `Object.create(Map.prototype)`; 15: a Date; 16: a Map without %Map.prototype%; 17: a plain object with a function under the key `toJSON`; 18: an instance `{ a: 1 }` of another class; 19: `[ , 1]`; 20: a Set;
  21: a function with a `toJSON` method; 22: `Object.create(Date.prototype)`; 23: a Date of another realm, with `toJSON`; 24: `Object.create(Date.prototype)` with its own `getTime`, the function 7. -/
def objs : List Obj :=
  [{ host := {} }, { host := { proto := some (.ext 0), arr := true } }, { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 0) } },
    { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 6), call := true } }, { host := { proto := some (.ext 0), props := [(.str "toJSON", .data (.ext 7) true false true)] } },
    { host := { proto := some (.ext 8), props := [dat "a" (.prim (.num 1))] } }, { host := { props := [dat "a" (.prim (.num 1)), dat "f" (.ext 7)] } },
    { host := { proto := some (.ext 2) }, slot := .map [(.prim (.str "k"), .ext 13), (.ext 13, .prim (.num 1))] }, { host := { proto := some (.ext 5) }, slot := .closed },
    { host := { proto := some (.ext 0), props := [dat "v" (.prim (.num 1))] } }, { host := { proto := some (.ext 2) } }, { host := { proto := some (.ext 4) }, slot := .date (.num 5) }, { host := {}, slot := .map [(.prim (.str "k"), .ext 13)] },
    { host := { proto := some (.ext 0), props := [dat "a" (.prim (.num 1)), dat "toJSON" (.ext 7)] } }, { host := { proto := some (.ext 6), props := [dat "a" (.prim (.num 1))] } },
    { host := { proto := some (.ext 1), arr := true, props := [(.length, .data (.prim (.num 2)) true false false), (.idx 1, .data (.prim (.num 1)) true true true)] } }, { host := { proto := some (.ext 3) }, slot := .set [.ext 13, .ext 7] },
    { host := { proto := some (.ext 6), call := true, props := [dat "toJSON" (.ext 7)] } }, { host := { proto := some (.ext 4) } }, { host := { props := [(.str "toJSON", .data (.ext 7) true false true)] }, slot := .date (.num 5) },
    { host := { proto := some (.ext 4), props := [dat "a" (.prim (.num 1))] }, getTime := some 0 }]

/-- The function 7 returns `{ v: 1 }`, the object 13. -/
def C (dev : Bool) : Ctx PV := ctxOf objs dev [⟨none, .host 13, none⟩] 2 3 4 5

theorem env_C (dev : Bool) : Keeps (C dev).E ∧ Mute (C dev).E := ⟨env_keeps _ _ _ _, env_mute _ _ _ _⟩

theorem types_C (dev : Bool) : (C dev).E.T = (C dev).K.toT := rfl

theorem realm_C (dev : Bool) : Realm (C dev) :=
  ⟨rfl, heap_layered _, by cases dev <;> decide +kernel, by cases dev <;> decide +kernel⟩

/-- The memory of a program that made an object `o` with `o.self = o` and `o.l = [o, o]`. -/
def hc : H PV := { h0 with objs := [.ord false [(.str "self", .ho 0), (.str "l", .ho 1)] 0, .ord true [(.idx 0, .ho 0), (.idx 1, .ho 0)] 2] }

/-- Whether the snapshot of `v` completes, and its result, its memory and its warnings satisfy `Q`. -/
def check (dev : Bool) (h : H PV) (v : XJ PV) (Q : XJ PV → H PV → Acts PV → Bool) : Bool :=
  match (snapshot (C dev) dev v h).exec eq0 σ0 with
  | (.ok r h', A, _) => Q r h' A
  | _ => false

/-- Then it is a run of the theorems. -/
theorem check_taken {dev : Bool} {h : H PV} {v : XJ PV} {Q : XJ PV → H PV → Acts PV → Bool} (hh : check dev h v Q = true) :
    ∃ r A s' W c, Taken (C dev) eq0 dev v ⟨h, σ0⟩ r A s' W c ∧ Q r s'.h A = true := by
  unfold check at hh
  split at hh
  · rename_i r h' A σ' e
    obtain ⟨W, c, T⟩ := snapshot_taken (C := C dev) (eq := eq0) (s := ⟨h, σ0⟩) (s' := ⟨h', σ'⟩) e
    exact ⟨r, A, _, W, c, T, hh⟩
  · cases hh

/-- **A snapshot of an object with cycles completes** (req state.snapshot.cycles): the copy `r` has `r.self = r`, and `r.l` is an array whose elements are `r`. -/
theorem cycle_completes : ∃ r A s' W c, Taken (C true) eq0 true (.ho 0) ⟨hc, σ0⟩ r A s' W c ∧ r = .ho 2 ∧
    s'.h.objs = hc.objs ++ [.ord false [(.str "self", .ho 2), (.str "l", .ho 3)] 0, .ord true [(.idx 0, .ho 2), (.idx 1, .ho 2)] 2] ++ (s'.h.objs.drop 4) ∧ s'.h.warns = [] := by
  obtain ⟨r, A, s', W, c, T, h⟩ := check_taken (dev := true) (h := hc) (v := .ho 0)
    (Q := fun r h' _ => decide (r = .ho 2) && decide (h'.objs = hc.objs ++ [.ord false [(.str "self", .ho 2), (.str "l", .ho 3)] 0, .ord true [(.idx 0, .ho 2), (.idx 1, .ho 2)] 2] ++ (h'.objs.drop 4)) && decide (h'.warns = []))
    (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨r, A, s', W, c, T, h.1.1, h.1.2, h.2⟩

/-- The objects of `objs` for each step of Clone, in the order of the steps. -/
example : [(XJ.ext 11 : XJ PV), .ext 14, .ext 20, .ext 19, .ext 13, .ext 17, .ext 15, .ext 9, .ext 10, .ext 12, .ext 16, .ext 18, .ext 7, .undef, .ext 21, .ext 22, .ext 23, .ext 24].map (cls (C true) h0) =
    [.map, .map, .set, .array, .plain, .plain, .date, .rest, .rest, .rest, .rest, .rest, .rest, .rest, .rest, .nodate, .rest, .nodate] := by decide +kernel

/-- The snapshots of all but `Object.create(Map.prototype)` and `Object.create(Date.prototype)` complete, with a warning for the function and the object that contains it, so the hypothesis `Taken` holds for every step, and `Is` for the argument. -/
example : ∀ q ∈ [((.ext 11 : XJ PV), Cls.map, 0), (.ext 20, .set, 0), (.ext 19, .array, 0), (.ext 13, .plain, 0), (.ext 17, .plain, 1), (.ext 15, .date, 0), (.ext 9, .rest, 0), (.ext 10, .rest, 1), (.ext 12, .rest, 0), (.ext 16, .rest, 0), (.ext 18, .rest, 0),
      (.ext 7, .rest, 1), (.ext 21, .rest, 1), (.ext 23, .rest, 0), (.ext 24, .nodate, 0)],
    ∃ r A s' W c, Taken (C true) eq0 true q.1 ⟨h0, σ0⟩ r A s' W c ∧ Is (C true) eq0 W q.1 q.2.1 ∧ s'.h.warns.length = q.2.2 := by
  intro q hq
  have h : check true h0 q.1 (fun _ h _ => decide (h.warns.length = q.2.2)) = true ∧ cls (C true) h0 q.1 = q.2.1 := by revert q; decide +kernel
  obtain ⟨r, A, s', W, c, T, h1⟩ := check_taken h.1
  exact ⟨r, A, s', W, c, T, T.start h.2, of_decide_eq_true h1⟩

/-- The hypotheses of `new_map`, `map_same`, `new_set` and `set_same`: the entries have distinct keys. -/
example : Distinct (C true) (([(.prim (.str "k"), .ext 13), (.ext 13, .prim (.num 1))] : List (XJ PV × XJ PV)).map (·.1)) ∧ Distinct (C true) ([.ext 13, .ext 7] : List (XJ PV)) ∧
    ownOf (C true).S.iter (.ext 11 : XJ PV) = none ∧ slotItems (C true) true h0 (.ext 11) = some (flat [(.prim (.str "k"), .ext 13), (.ext 13, .prim (.num 1))]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | (unfold Distinct; decide +kernel)

/-- `$state.snapshot(Object.create(Map.prototype))` throws a `TypeError`: the hypotheses of `not_a_map` hold. -/
example (dev : Bool) : snapshot (C dev) dev (.ext 14) h0 = .ret (.err .typeError h0) :=
  not_a_map (by simp [C, ctxOf]) (by cases dev <;> decide +kernel) rfl rfl

/-- `$state.snapshot(Object.create(Date.prototype))` throws a `TypeError`: the hypotheses of `not_a_date` hold. -/
example (dev : Bool) : snapshot (C dev) dev (.ext 22) h0 = .ret (.err .typeError h0) :=
  not_a_date (by simp [C, ctxOf]) (by cases dev <;> decide +kernel) rfl

/-- **A function with a `toJSON` method is returned as it is, with a warning** (req state.snapshot.uncloneable), and its `toJSON` is not called. -/
example : check true h0 (.ext 21) (fun r h' A => decide (r = .ext 21) && decide (h'.warns = [uncloneable]) && decide (A = [])) = true := by decide +kernel

/-- The hypotheses `HasJSON` and `NoJSON`, by `ext_json`: the object 9 has the function 7, the objects 10, 12 and 7 have none. -/
theorem has_json (dev : Bool) : HasJSON (C dev) (.ext 9) 7 :=
  (ext_json (types_C dev) (by cases dev <;> decide +kernel)).1 7 true false true (by cases dev <;> decide +kernel) (by cases dev <;> decide +kernel) (by cases dev <;> decide +kernel)

theorem no_json (dev : Bool) : NoJSON (C dev) (.ext 10) ∧ NoJSON (C dev) (.ext 12) ∧ NoJSON (C dev) (.ext 7) := by
  refine ⟨?_, ?_, ?_⟩ <;> exact (ext_json (types_C dev) (by cases dev <;> decide +kernel)).2 (by cases dev <;> decide +kernel)

/-- The object 10 contains a function: `Un`. -/
theorem un_10 (dev : Bool) : Un (C dev) (.ext 10) :=
  .prop (k := .str "f") (y := .ext 7) (w := true) (c := true) (by cases dev <;> decide +kernel) rfl rfl (by cases dev <;> decide +kernel) (.func (by cases dev <;> decide +kernel))

/-- The hypotheses of `uncloneable_kept` and `warns_once` hold together: the snapshot of the object 10 is the object, with one warning. -/
example : ∃ r A s' W c, Taken (C true) eq0 true (.ext 10) ⟨h0, σ0⟩ r A s' W c ∧ r = .ext 10 ∧ s'.h.warns = [uncloneable] := by
  obtain ⟨r, A, s', W, c, T, _⟩ := check_taken (dev := true) (h := h0) (v := .ext 10) (Q := fun _ _ _ => true) (by decide +kernel)
  have hi : Is (C true) eq0 W (.ext 10) .rest := T.start (by decide +kernel)
  have he : instOf (C true) W.s1.h (C true).S.evtP (.ext 10) = false := by
    rw [instOf_kept (goes_kind (env_C true).1.kind T.goes) (by decide +kernel)]
    decide +kernel
  exact ⟨r, A, s', W, c, T, (uncloneable_kept (env_C true).1.kind (types_C true) T hi (no_json true).1 he (un_10 true) T.root).1,
    warns_once (env_C true).1.kind (types_C true) (env_C true).2 T (.refl _) hi (no_json true).1 he (un_10 true)⟩

/-- The hypotheses of `target_returned` hold for the EventTarget 12. -/
example (dev : Bool) : snapshot (C dev) dev (.ext 12) h0 = .ret (.ok (.ext 12) h0) :=
  target_returned (by simp [C, ctxOf]) (by cases dev <;> decide +kernel) (no_json dev).2.1 (by cases dev <;> decide +kernel)

/-- A comment that has the code, one that has another code, and one that is no `svelte-ignore` comment: the hypothesis of `stm_silent`. -/
example : uncloneable ∈ commentCodes "svelte-ignore state_snapshot_uncloneable" ∧ uncloneable ∉ commentCodes "svelte-ignore state_referenced_locally" ∧ uncloneable ∉ commentCodes "state_snapshot_uncloneable" := by
  decide +kernel

/-! ### A snapshot in a reaction -/

/-- The memory after `let p = $state({ v: 1 })`, whose target is the object 13. -/
def hp : H PV := { h0 with prx := [⟨.ext 13, [], 1, false, 0⟩], nsrc := 2 }

/-- **The hypotheses of the theorems about reactions hold together** (`InRun`, `Keeps`, `copied_tracked`, `keys_tracked`): an effect takes the snapshot of `p`; the copy has the property `v`, whose source and [[Version]] are read with a Get. -/
example : ∃ r A s' W c rc, Taken (C true) eq0 true (.prx 0) ⟨startRun .effect hp, σ0⟩ r A s' W c ∧ prxAt W.s1.h 0 = some rc ∧ rc.born ≠ (startRun .effect hp).run ∧
    (∃ t ps, r = .ho t ∧ s'.h.objs[t]? = some (.ord false ps 0) ∧ ∀ k ∈ ps.map (·.1), Tracked (C true) eq0 W A 0 rc k) ∧ 1 ∈ Prg.Act.tracked A ∧ 2 ∈ Prg.Act.tracked A := by
  obtain ⟨r, A, s', W, c, T, h⟩ := check_taken (dev := true) (h := startRun .effect hp) (v := .prx 0) (Q := fun _ _ A => decide (1 ∈ Prg.Act.tracked A) && decide (2 ∈ Prg.Act.tracked A)) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rc, h1, h2, h3⟩ := (goes_kind (env_C true).1.kind T.goes).prx 0 ⟨.ext 13, [], 1, false, 0⟩ rfl
  have hb : rc.born ≠ (startRun .effect hp).run := by rw [h3]; decide +kernel
  have hi : InRun (startRun .effect hp) := InRun.start (fun i r h ks hk => by
    cases i with
    | zero => cases h; cases hk
    | succ i => simp [prxAt, hp] at h) _
  exact ⟨r, A, s', W, c, rc, T, h1, hb, (copied_tracked (env_C true).1 T hi (x := .prx 0) rfl rfl h1 hb T.root).1 (T.start (by decide +kernel)), h.1, h.2⟩

/-- The memory after `let p = $state({ n: { v: 1 } })`: the objects `{ n: o1 }` and `{ v: 1 }` of the program, and the state proxy of the first one. -/
def hn : H PV := { h0 with objs := [.ord false [(.str "n", .ho 1)] 0, .ord false [(.str "v", .prim (.num 1))] 0], prx := [⟨.ho 0, [], 1, false, 0⟩], nsrc := 2 }

/-- **The first read in the run creates the state proxy of the nested object, and the run depends on its properties too** (req state.snapshot.tracking): the state proxy 1 is new, its record does not say that this run created it (`born`), so `read_tracked` and
  `copied_tracked` apply to it, and its [[Version]] and the source of `v` were read with a Get. -/
example : ∃ r A s' W c, Taken (C true) eq0 true (.prx 0) ⟨startRun .effect hn, σ0⟩ r A s' W c ∧ (prxAt s'.h 1).any (fun rc => decide (rc.born ≠ (startRun .effect hn).run) && decide (rc.version ∈ Prg.Act.tracked A) &&
    (match srcOf rc.sources (.str "v") with | some n => decide (n ∈ Prg.Act.tracked A) | none => false)) = true := by
  obtain ⟨r, A, s', W, c, T, h⟩ := check_taken (dev := true) (h := startRun .effect hn) (v := .prx 0) (Q := fun _ h' A => (prxAt h' 1).any (fun rc => decide (rc.born ≠ (startRun .effect hn).run) && decide (rc.version ∈ Prg.Act.tracked A) &&
    (match srcOf rc.sources (.str "v") with | some n => decide (n ∈ Prg.Act.tracked A) | none => false))) (by decide +kernel)
  exact ⟨r, A, s', W, c, T, h⟩

/-! ### The hypotheses of `Pkg04State11Total.lean` -/

/-- `graph_completes` for the object with cycles of `cycle_completes`. -/
theorem graph_ok (dev warn : Bool) : ∃ r A s' W c, Taken (C dev) eq0 warn (.ho 0) ⟨hc, σ0⟩ r A s' W c := by
  refine graph_completes (realm_C dev) (h := hc) ?_ (fun n => ?_) (by simp [C, ctxOf, hc]) (by simp [hc]) σ0
  · intro o ho
    simp only [hc, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨_, _, _, rfl, by simp [hc]⟩
    · exact ⟨_, _, _, rfl, by simp [hc]⟩
  · unfold Heap.chain; simp [C, ctxOf, heapOf, objs, normal, Heap.gop, Heap.strip, Pkg04State06.find]; try (unfold Heap.chain; simp [Heap.gop, Heap.strip, Pkg04State06.find, heapOf, normal])

/-- The memory of a program with a state proxy `p` whose property `self` is `p`, after a read of it. -/
def hs : H PV := { h0 with objs := [.ord false [(.str "self", .undef)] 0], prx := [⟨.ho 0, [(.str "self", 2)], 1, false, 0⟩], nsrc := 3 }

/-- The values of its sources. -/
def σs : Nat → SV PV := fun n => if n = 2 then .js (.prx 0) else .ver 0

/-- **The hypothesis `Closed` holds for a state proxy that contains itself**, so `snapshot_completes` gives a completed snapshot of it. -/
example (dev warn : Bool) : ∃ r A s' W c, Taken (C dev) eq0 warn (.prx 0) ⟨hs, σs⟩ r A s' W c := by
  refine snapshot_completes (I := fun s => s = ⟨hs, σs⟩) (k := 0) (S := [.prx 0]) ?_ List.mem_cons_self (by simp [C, ctxOf]) rfl
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  refine .inr ⟨fun s hs => by rw [hs]; cases dev <;> decide +kernel, ?_⟩
  rintro s rfl
  refine ⟨[.str "self"], [.get 1, .peek 2, .peek 2, .peek 2, .get 2, .get 2], _, by cases dev <;> rfl, rfl, ?_⟩
  intro key hk
  obtain rfl := List.mem_singleton.1 hk
  rintro s rfl
  exact ⟨.prx 0, [.get 2], _, by cases dev <;> rfl, rfl, .inl List.mem_cons_self⟩

/-- **The hypothesis `Clonable`**, for the instance 18, the Map 16 of another realm, the Date 15 and the plain object 13. -/
theorem clonable_C (dev : Bool) : Clonable (C dev) (fun a => a = 18 ∨ a = 16 ∨ a = 15 ∨ a = 13) := by
  constructor
  · rintro a (rfl | rfl | rfl | rfl) <;> refine ⟨by cases dev <;> decide +kernel, by cases dev <;> decide +kernel, by cases dev <;> decide +kernel, by intro h; cases h⟩
  · rintro a (rfl | rfl | rfl | rfl) hs k d hg hk he
    · obtain ⟨rfl, rfl⟩ : k = .str "a" ∧ d = .data (.prim (.num 1)) true true true := by
        have : (C dev).K.gop 18 k = if PKey.str "a" = k then some (.data (.prim (.num 1)) true true true) else none := by
          unfold Heap.gop
          rw [Heap.strip_self (K := (C dev).K) rfl]
          rfl
        rw [this] at hg; split at hg <;> simp_all
      exact ⟨_, _, _, _, rfl, rfl⟩
    · cases hs
    · cases hs
    · obtain ⟨rfl, rfl⟩ : k = .str "v" ∧ d = .data (.prim (.num 1)) true true true := by
        have : (C dev).K.gop 13 k = if PKey.str "v" = k then some (.data (.prim (.num 1)) true true true) else none := by
          unfold Heap.gop
          rw [Heap.strip_self (K := (C dev).K) rfl]
          rfl
        rw [this] at hg; split at hg <;> simp_all
      exact ⟨_, _, _, _, rfl, rfl⟩
  · rintro a l (rfl | rfl | rfl | rfl) hs y hy <;> cases hs
    simp only [flat, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact rfl
    · exact .inr (.inr (.inr rfl))
  · rintro a l (rfl | rfl | rfl | rfl) hs y hy <;> cases hs

/-- **A Map, a Set, a Date and an instance that an array has twice have two copies, and a plain object has one** (sec-snapshot-clone, `copied_twice`, `same_copy`). -/
example : check true { h0 with objs := [.ord true ([11, 11, 20, 20, 15, 15, 18, 18, 13, 13].zipIdx.map (fun q => (.idx q.2, .ext q.1))) 10] } (.ho 0) (fun r h' _ => match r with
    | .ho i => (match h'.objs[i]? with
      | some (.ord true ps 10) => let at_ := fun n => propOf ps (.idx n)
        decide (at_ 0 ≠ at_ 1) && decide (at_ 2 ≠ at_ 3) && decide (at_ 4 ≠ at_ 5) && decide (at_ 6 ≠ at_ 7) && decide (at_ 8 = at_ 9) && decide (h'.warns = [])
      | _ => false)
    | _ => false) = true := by decide +kernel

end SvelteReactivity.Pkg04State11.Examples
