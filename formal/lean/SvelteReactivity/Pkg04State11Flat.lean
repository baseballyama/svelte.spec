/-
  Annex D.1, package 04-state-11: snapshots that are computed completely, and the programs of the command.

  * `prim_copied` (req state.snapshot.structured-clone), `leaf_sym`, `leaf_func` (req state.snapshot.uncloneable): what Clone does with a primitive and with a function.
  * `flat_copied` (req state.snapshot.plain-objects, state.snapshot.plain-tojson): the snapshot of a plain object whose properties are primitives and functions, for every environment. The result does not mention the functions of the
    environment, so no function runs, neither `toJSON` nor another one.
  * `instance_flat` (req state.snapshot.structured-clone): the snapshot of a class instance whose properties are primitives.
  * `stm_silent` (req state.snapshot.warning-ignored): a statement below a `svelte-ignore` comment with the code emits no warning.
  * `prm_evalE`, `prm_evalStm`: the programs keep what the steps of the runtime keep, so they are functions of the environments that the theorems assume.

  Clause references: sec-snapshot, sec-snapshot-clone, sec-svelte-ignore-scope.
-/
import SvelteReactivity.Pkg04State11Reqs

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg04State06 (Prm Ev)
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {C : Ctx P} {eq : Nat → SV P → SV P → Bool}

/-! ### Values that are returned -/

theorem rest_of_prim {x : XJ P} (hx : isObj x = false) (h : H P) : cls C h x = .rest ∧ instOf C h C.S.evtP x = false := by
  refine ⟨by simp [cls, hx], ?_⟩
  cases x <;> first | rfl | cases hx

theorem leaf_of {x : XJ P} {u : Bool} (hc : ∀ h, cls C h x = .rest) (hj : NoJSON C x) (he : ∀ h, instOf C h C.S.evtP x = false)
    (hs : ∀ b n h, structured C b (n + 1) x h = .ret (.ok (if u then none else some (.val x, [])) h)) : Leaf C x u := by
  intro n h st hst
  rw [rest_clone (hc h) hj hst]
  simp only [he, Bool.false_eq_true, ite_false, M.bind, hs, Prg.bind]
  cases u <;> simp [M.pure]

/-- A primitive that is no Symbol. -/
theorem leaf_prim {p : P} (hp : C.E.O.isSymbol p = false) : Leaf C (.prim p) false :=
  leaf_of (fun h => (rest_of_prim rfl h).1) (.inl rfl) (fun h => (rest_of_prim rfl h).2) (fun b n h => by simp [structured, serial, M.bind, hp, M.pure, Prg.bind])

theorem leaf_undef : Leaf C (.undef : XJ P) false :=
  leaf_of (fun h => (rest_of_prim rfl h).1) (.inl rfl) (fun h => (rest_of_prim rfl h).2) (fun b n h => by simp [structured, serial, M.bind, M.pure, Prg.bind])

/-- **A Symbol is returned as it is, and is in `uncloned`** (req state.snapshot.uncloneable). -/
theorem leaf_sym {p : P} (hp : C.E.O.isSymbol p = true) : Leaf C (.prim p) true :=
  leaf_of (fun h => (rest_of_prim rfl h).1) (.inl rfl) (fun h => (rest_of_prim rfl h).2) (fun b n h => by simp [structured, serial, M.bind, hp, M.pure, Prg.bind])

/-- **A function is returned as it is, and is in `uncloned`** (req state.snapshot.uncloneable): a function without a callable `toJSON` of its own, whose prototype is that of functions. -/
theorem leaf_func {f : Nat} (hf : C.K.call f = true) (hc : ∀ h, cls C h (.ext f) = .rest) (hj : NoJSON C (.ext f)) (he : ∀ h, instOf C h C.S.evtP (.ext f) = false) : Leaf C (.ext f) true :=
  leaf_of hc hj he (fun b n h => by simp [structured, serial, M.bind, seen, shape, hf, M.pure, Prg.bind])

/-- The memory after a snapshot that did nothing but make the copies `ns`. -/
def after (C : Ctx P) (warn : Bool) (ns : List (Nd P)) (unc : List (XJ P)) (h : H P) : H P :=
  { h with objs := commit C ns h.objs, warns := h.warns ++ (if warn = true ∧ unc ≠ [] then [uncloneable] else []) }

theorem snapshot_ret {warn : Bool} {x : XJ P} {h : H P} {c : CV P} {st : CSt P} (hc : clone C C.fuel x none ⟨[], [], []⟩ h = .ret (.ok (c, st) h)) :
    snapshot C warn x h = .ret (.ok (out C h.objs.length st.ns c) (after C warn st.ns st.unc h)) := by
  unfold snapshot M.bind; rw [hc]; rfl

/-- **The snapshot of a value that Clone returns** (req state.snapshot.structured-clone, state.snapshot.uncloneable, state.snapshot.warning): the value itself, with one warning if it cannot be cloned and `warn` is true. -/
theorem leaf_snapshot (hf : 2 ≤ C.fuel) {warn u : Bool} {x : XJ P} (hx : Leaf C x u) (h : H P) :
    snapshot C warn x h = .ret (.ok x (after C warn [] (if u then [x] else []) h)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hf
  have := hx n h ⟨[], [], []⟩ rfl
  rw [← hn] at this
  rw [snapshot_ret this]
  rfl

/-- **The snapshot of a primitive is the primitive** (req state.snapshot.structured-clone), and nothing else happens. -/
theorem prim_copied (hf : 2 ≤ C.fuel) {warn : Bool} {p : P} (hp : C.E.O.isSymbol p = false) (h : H P) : snapshot C warn (.prim p) h = .ret (.ok (.prim p) h) := by
  rw [leaf_snapshot hf (leaf_prim hp) h]
  simp [after, commit]
  cases h; rfl

/-! ### Plain objects with primitives and functions -/

theorem flat_keys {x : XJ P} {h : H P} {g : PKey → XJ P} {u : PKey → Bool} {n : Nat} : ∀ (ks : List PKey) (st : CSt P), (∀ k ∈ ks, vGet C.E x k h = .ret (.ok (g k) h) ∧ Leaf C (g k) (u k) ∧ seen st.cl (g k) = none) →
    cloneKeys C (fun x st => clone C (n + 2) x none st) x ks st h = .ret (.ok (ks.map (fun k => (k, .val (g k))), { st with unc := st.unc ++ (ks.filter u).map g }) h)
  | [], st, _ => by simp [cloneKeys, M.pure]
  | k :: ks, st, hk => by
    obtain ⟨h1, h2, h3⟩ := hk k List.mem_cons_self
    have ih := flat_keys (n := n) (g := g) (u := u) (x := x) (h := h) ks { st with unc := st.unc ++ (if u k then [g k] else []) } (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    simp only [cloneKeys, M.bind, h1, Prg.bind, h2 n h st h3, ih, M.pure, List.map_cons]
    cases hu : u k <;> simp [hu, List.filter_cons]

/-- **The snapshot of a plain object whose properties are primitives and functions, for every environment** (req state.snapshot.plain-objects, state.snapshot.plain-tojson): a new plain object with the same keys and the same values, also under
  the key `toJSON` and under `__proto__`. Nothing else happens but the warning for the functions: no source is read or written, no line is printed, no other object changes, and the result is the same whatever the functions of the program
  (`C.E.fns`) do, so none of them is called. `g k` is the value of the property `k`, and `u k` says whether it is a function or a Symbol. -/
theorem flat_copied (hf : 3 ≤ C.fuel) {warn : Bool} {x : XJ P} {h : H P} (hx : cls C h x = .plain) {ks : List PKey} (hk : vKeys C.E x h = .ret (.ok ks h)) {g : PKey → XJ P} {u : PKey → Bool}
    (hg : ∀ k ∈ ks, vGet C.E x k h = .ret (.ok (g k) h) ∧ Leaf C (g k) (u k) ∧ g k ≠ x) :
    ∃ h', snapshot C warn x h = .ret (.ok (.ho h.objs.length) h') ∧ h'.objs[h.objs.length]? = some (.ord false (ks.map (fun k => (k, g k))) 0) ∧
      (∀ i, i < h.objs.length → h'.objs[i]? = h.objs[i]?) ∧ h'.warns = h.warns ++ (if warn = true ∧ ks.any u = true then [uncloneable] else []) ∧ h'.log = h.log ∧ h'.prx = h.prx := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hf
  have ho : isObj x = true := isObj_of_cls hx (by simp)
  let nd : Nd P := .ord false (ks.map (fun k => (k, CV.val (g k)))) 0
  have hc : clone C C.fuel x none ⟨[], [], []⟩ h = .ret (.ok (.node 0, ⟨[(x, .node 0)], [nd], (ks.filter u).map g⟩) h) := by
    rw [hn]
    have := flat_keys (C := C) (n := n) (u := u) ks ⟨[(x, .node 0)], [.open], []⟩ (fun k hk' => ⟨(hg k hk').1, (hg k hk').2.1, by simp [seen, (hg k hk').2.2.symm]⟩)
    unfold clone
    simp only [seen, ite_self, hx, M.bind, hk, Prg.bind, addCl, List.length_nil, List.nil_append, this, M.pure, lset]
    rfl
  refine ⟨after C warn [nd] ((ks.filter u).map g) h, snapshot_ret hc, ?_, fun i hi => commit_old C hi, ?_, rfl, rfl⟩
  · have := commit_node C (os := h.objs) (ns := [nd]) (j := 0) rfl
    simp only [Nat.add_zero] at this
    show (commit C [nd] h.objs)[h.objs.length]? = _
    rw [this]
    simp only [nd, Nd.obj, List.map_map]
    rfl
  · show h.warns ++ _ = _
    congr 1
    have : ((ks.filter u).map g ≠ []) ↔ ks.any u = true := by
      rw [Ne, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.any_eq_true]
      simp
    simp only [this]

/-! ### Class instances with primitives -/

theorem flat_ser {x : XJ P} {h : H P} {g : PKey → XJ P} {b n : Nat} : ∀ (ks : List PKey) (st : SSt P), (∀ k ∈ ks, vGet C.E x k h = .ret (.ok (g k) h) ∧ (g k = .undef ∨ ∃ p, g k = .prim p ∧ C.E.O.isSymbol p = false)) →
    serKeys C (serial C b (n + 1)) x ks st h = .ret (.ok (some (ks.map (fun k => (k, .val (g k))), st)) h)
  | [], st, _ => rfl
  | k :: ks, st, hk => by
    obtain ⟨h1, h2⟩ := hk k List.mem_cons_self
    have ih := flat_ser (b := b) (n := n) (g := g) (x := x) (h := h) ks st (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    have h3 : serial C b (n + 1) (g k) st h = .ret (.ok (some (.val (g k), st)) h) := by
      rcases h2 with h2 | ⟨p, h2, hp⟩
      · rw [h2]; rfl
      · rw [h2]; simp [serial, hp, M.pure]
    simp only [serKeys, M.bind, attempt, h1, Prg.bind, h3, ih, M.pure, List.map_cons]

/-- **The snapshot of a class instance whose own enumerable properties are primitives** (req state.snapshot.structured-clone), or of an object with a `null` prototype: a new plain object with the same keys and values, and no warning. `x` has no internal
  slots and no callable `toJSON`, and is no EventTarget; its prototype can be any other object. -/
theorem instance_flat (hf : 4 ≤ C.fuel) {warn : Bool} {x : XJ P} {h : H P} (hx : cls C h x = .rest) (ho : isObj x = true) (hj : NoJSON C x) (he : instOf C h C.S.evtP x = false) (hs : shape C h x = .ord false)
    {ks : List PKey} (hk : vKeys C.E x h = .ret (.ok ks h)) {g : PKey → XJ P} (hg : ∀ k ∈ ks, vGet C.E x k h = .ret (.ok (g k) h) ∧ (g k = .undef ∨ ∃ p, g k = .prim p ∧ C.E.O.isSymbol p = false)) :
    ∃ h', snapshot C warn x h = .ret (.ok (.ho h.objs.length) h') ∧ h'.objs[h.objs.length]? = some (.ord false (ks.map (fun k => (k, g k))) 0) ∧
      (∀ i, i < h.objs.length → h'.objs[i]? = h.objs[i]?) ∧ h'.warns = h.warns ∧ h'.log = h.log ∧ h'.prx = h.prx := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hf
  let nd : Nd P := .ord false (ks.map (fun k => (k, CV.val (g k)))) 0
  have h1 : structured C 0 (n + 3) x h = .ret (.ok (some (.node 0, [nd])) h) := by
    have := flat_ser (C := C) (b := 0) (n := n + 1) ks ([(x, .node 0)], [.open]) hg
    unfold structured M.bind serial
    cases x with
    | undef => cases ho
    | prim => cases ho
    | _ => simp only [seen, hs, List.length_nil, Nat.add_zero, List.nil_append, lenOf, Bool.false_eq_true, ite_false, M.bind, M.pure, Prg.bind, hk, this, Option.map_some, lset]; rfl
  have hc : clone C C.fuel x none ⟨[], [], []⟩ h = .ret (.ok (.node 0, ⟨[], [nd], []⟩) h) := by
    rw [hn, rest_clone hx hj rfl]
    simp only [he, Bool.false_eq_true, ite_false, M.bind, List.length_nil, h1, Prg.bind, List.nil_append]; rfl
  refine ⟨after C warn [nd] [] h, snapshot_ret hc, ?_, fun i hi => commit_old C hi, by simp [after], rfl, rfl⟩
  have := commit_node C (os := h.objs) (ns := [nd]) (j := 0) rfl
  simp only [Nat.add_zero] at this
  show (commit C [nd] h.objs)[h.objs.length]? = _
  rw [this]
  simp only [nd, Nd.obj, List.map_map]
  rfl

/-! ### Programs -/

section programs
variable {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Prm C.E W) (hA : ∀ o : HObj P, Ev W (allocObj o)) (J : Js P)
include L hA

theorem prm_evalE (ρ : Bds P) : ∀ e : Ex P, Ev W (evalE C.E C.K J ρ e)
  | .prim _ | .undef | .host _ => L.pure _
  | .obj _ => hA _
  | .fld o k e => by
    refine L.bind (fun w => L.bind (fun v => ?_) (prm_evalE ρ e)) (prm_evalE ρ o)
    split
    · exact L.bind (fun _ => L.pure _) (L.objSet _ _ _)
    · exact L.pure _
  | .var x => by
    unfold evalE
    split
    · exact L.pure _
    · exact L.getVar _
    · exact L.typeError
  | .get o k => L.bind (fun w => L.vGet _ _) (prm_evalE ρ o)
  | .has o k => L.bind (fun w => L.bind (fun _ => L.pure _) (Pkg04State09.prm_vHas L _ _)) (prm_evalE ρ o)
  | .same a b => L.bind (fun w => L.bind (fun _ => L.pure _) (prm_evalE ρ b)) (prm_evalE ρ a)
  | .proto e => L.bind (fun w => L.bind (fun _ => L.pure _) L.getH) (prm_evalE ρ e)
  | .isArr e => L.bind (fun w => L.bind (fun _ => L.pure _) L.getH) (prm_evalE ρ e)
  | .wrap e => by
    refine L.bind (fun w => ?_) (prm_evalE ρ e)
    split
    · exact L.pure _
    · exact L.typeError
  | .create e => by
    refine L.bind (fun w => ?_) (prm_evalE ρ e)
    split
    · exact L.pure _
    · exact L.typeError

theorem prm_evalL (ρ : Bds P) : ∀ l : List (Ex P), Ev W (evalL C J ρ l)
  | [] => L.pure _
  | e :: es => L.bind (fun _ => L.bind (fun _ => L.pure _) (prm_evalL ρ es)) (prm_evalE L hA J ρ e)

variable (hP : ∀ s : String, Ev W (printL s)) (hX : ∀ {α : Type} (e : Err), Ev W (M.throw e : M P α)) (hT : ∀ {α β : Type} {m : M P α} {f : α → M P β} {g : Err → M P β}, Ev W m → (∀ a, Ev W (f a)) → (∀ e, Ev W (g e)) →
  Ev W (fun h => (m h).bind (fun r => match r with | .ok a h' => f a h' | .err e h' => g e h')))
include hP hX hT

theorem prm_evalS (ρ : Bds P) : ∀ s : Sm P, Ev W (evalS C.E C.K J ρ s)
  | .const x e => L.bind (fun _ => L.pure _) (prm_evalE L hA J ρ e)
  | .state x e => L.bind (fun _ => L.bind (fun _ => L.pure _) (L.stateVar _ _)) (prm_evalE L hA J ρ e)
  | .asg x e => by
    refine L.bind (fun v => ?_) (prm_evalE L hA J ρ e)
    split
    · exact L.bind (fun _ => L.pure _) (L.setVarX _ _ _)
    · exact L.typeError
  | .set o k e => L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (L.setVal _ _ _)) (prm_evalE L hA J ρ e)) (prm_evalE L hA J ρ o)
  | .del o k => L.bind (fun _ => L.bind (fun _ => L.pure _) (L.delVal _ _)) (prm_evalE L hA J ρ o)
  | .push o e => L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (L.pushVal _ _)) (prm_evalE L hA J ρ e)) (prm_evalE L hA J ρ o)
  | .setProto r o v => by
    refine L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) ?_) (prm_evalE L hA J ρ v)) (prm_evalE L hA J ρ o)
    unfold setProtoOf
    split
    · split
      · exact hX _
      · exact L.pure _
    · exact L.typeError
  | .print e => L.bind (fun _ => L.bind (fun _ => L.pure _) (hP _)) (prm_evalE L hA J ρ e)
  | .attempt s => by
    have h0 := hT (f := fun _ => M.pure ρ) (g := fun x => M.bind (printL (J.thrown x)) (fun _ => M.pure ρ)) (prm_evalS ρ s) (fun _ => L.pure _) (fun _ => L.bind (fun _ => L.pure _) (hP _))
    refine Eq.mpr (congrArg (fun m => Ev W m) (funext fun h => ?_)) h0
    exact congrArg (Prg.bind (evalS C.E C.K J ρ s h)) (funext fun r => by cases r <;> rfl)

/-- A program keeps a property of the steps of the runtime, if its snapshots do. -/
theorem prm_evalStm (print : H P → List (String × XJ P) → XJ P → String) (Q : List String → Prop) (hQ : ∀ t ign, Q ign → Q (commentCodes t ++ ign)) (hS : ∀ ign, Q ign → ∀ v, Ev W (snapshotCall C ign v)) :
    ∀ (s : Stm P) (ign : List String) (ρ : Bds P), Q ign → Ev W (evalStm C J print ign s ρ)
  | .base s, _, ρ, _ => prm_evalS L hA J hP hX hT ρ s
  | .newMap x l, _, ρ, _ => L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (hA _)) (hA _)) (prm_evalL L hA J ρ _)
  | .newSet x l, _, ρ, _ => L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (hA _)) (hA _)) (prm_evalL L hA J ρ _)
  | .snap x e, ign, ρ, h => L.bind (fun _ => L.bind (fun _ => L.pure _) (hS ign h _)) (prm_evalE L hA J ρ e)
  | .dump e known, _, ρ, _ => L.bind (fun v => L.bind (fun vs h => (L.bind (fun _ => L.pure _) (hP _)) h) (prm_evalL L hA J ρ _)) (prm_evalE L hA J ρ e)
  | .comment t s, ign, ρ, h => prm_evalStm print Q hQ hS s _ ρ (hQ t ign h)
  | .skip, _, ρ, _ => L.pure _
  | .seq a b, ign, ρ, h => L.bind (fun ρ' => prm_evalStm print Q hQ hS b ign ρ' h) (prm_evalStm print Q hQ hS a ign ρ h)
  | .attempt s, ign, ρ, h => by
    have h0 := hT (f := fun _ => M.pure ρ) (g := fun x => M.bind (printL (J.thrown x)) (fun _ => M.pure ρ)) (prm_evalStm print Q hQ hS s ign ρ h) (fun _ => L.pure _) (fun _ => L.bind (fun _ => L.pure _) (hP _))
    refine Eq.mpr (congrArg (fun m => Ev W m) (funext fun h => ?_)) h0
    exact congrArg (Prg.bind (evalStm C J print ign s ρ h)) (funext fun r => by cases r <;> rfl)

end programs

theorem mute_catch {α β : Type} {m : M P α} {f : α → M P β} {g : Err → M P β} (hm : Ev MuteAt m) (hf : ∀ a, Ev MuteAt (f a)) (hg : ∀ e, Ev MuteAt (g e)) :
    Ev MuteAt (fun h => (m h).bind (fun r => match r with | .ok a h' => f a h' | .err e h' => g e h')) := by
  intro h
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact Prg.All.imp (fun (r : Res P β) (a1 : r.mem.warns = h'.warns) => (a1.trans hr : r.mem.warns = h.warns)) _ (hf a h')
  | err a h' => exact Prg.All.imp (fun (r : Res P β) (a1 : r.mem.warns = h'.warns) => (a1.trans hr : r.mem.warns = h.warns)) _ (hg a h')

theorem kind_catch {α β : Type} {m : M P α} {f : α → M P β} {g : Err → M P β} (hm : Ev KindAt m) (hf : ∀ a, Ev KindAt (f a)) (hg : ∀ e, Ev KindAt (g e)) :
    Ev KindAt (fun h => (m h).bind (fun r => match r with | .ok a h' => f a h' | .err e h' => g e h')) := by
  intro h
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact Prg.All.imp (fun (r : Res P β) a1 => SameK.trans hr a1) _ (hf a h')
  | err a h' => exact Prg.All.imp (fun (r : Res P β) a1 => SameK.trans hr a1) _ (hg a h')

theorem kind_alloc (o : HObj P) : Ev KindAt (allocObj o) :=
  fun h => ⟨fun _ r hr => ⟨r, hr, rfl, rfl⟩, fun i o' ho => ⟨o', getElem?_app _ _ ho, rfl⟩⟩

/-- **A `svelte-ignore` comment with the code covers every call in the statement that it precedes** (req state.snapshot.warning-ignored, sec-svelte-ignore-scope): the statement, with every snapshot in it at any depth of blocks, comments and `try`, emits
  no warning, in development mode too, whatever is copied. `ign` are the codes ignored by the comments around it. `hc`: the text of the comment has the code (`SvelteStatic.Ctx.ignoreCodes`, sec-svelteignorecodes). -/
theorem stm_silent (hM : Mute C.E) (J : Js P) (print : H P → List (String × XJ P) → XJ P → String) {t : String} (hc : uncloneable ∈ commentCodes t) (s : Stm P) (ign : List String) (ρ : Bds P) :
    Ev MuteAt (evalStm C J print ign (.comment t s) ρ) := by
  refine prm_evalStm (prm_mute hM) (fun _ _ => rfl) J (fun _ _ => rfl) (fun _ _ => rfl) mute_catch print (fun ign => uncloneable ∈ ign) (fun _ _ h => List.mem_append_right _ h) (fun ign h v => ?_) s _ ρ (List.mem_append_left _ hc)
  have hf : (C.E.dev && !(ign.contains uncloneable)) = false := by simp [h]
  unfold snapshotCall
  rw [hf]
  exact mute_snapshot hM v

/-- **In production mode no program emits a warning by its snapshots** (req state.snapshot.warning-prod). -/
theorem stm_prod (hM : Mute C.E) (hd : C.E.dev = false) (J : Js P) (print : H P → List (String × XJ P) → XJ P → String) (s : Stm P) (ign : List String) (ρ : Bds P) : Ev MuteAt (evalStm C J print ign s ρ) :=
  prm_evalStm (prm_mute hM) (fun _ _ => rfl) J (fun _ _ => rfl) (fun _ _ => rfl) mute_catch print (fun _ => True) (fun _ _ h => h) (fun ign _ v => by unfold snapshotCall; rw [hd, Bool.false_and]; exact mute_snapshot hM v) s _ ρ trivial

/-- Expressions of the programs keep the kinds of the objects and emit no warning: a function whose body is one satisfies `EnvKind` and `Mute`. -/
theorem evalE_keeps (hE : EnvKind C.E) (hM : Mute C.E) (J : Js P) (ρ : Bds P) (e : Ex P) : Ev KindAt (evalE C.E C.K J ρ e) ∧ Ev MuteAt (evalE C.E C.K J ρ e) :=
  ⟨prm_evalE (prm_kind hE) kind_alloc J ρ e, prm_evalE (prm_mute hM) (fun _ _ => rfl) J ρ e⟩

end SvelteReactivity.Pkg04State11
