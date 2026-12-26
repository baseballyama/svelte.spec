/-
  Annex D.10 (SvelteStdlib), work package 03-scoping-06: `bind:` directives (store.sub.bind), the mutation of a prop that
  is bound to a store subscription (store.sub.bind-component-mutation), and the updates that follow a call of `set`:
  which effects a flush runs.
-/
import SvelteStdlib.Pkg03Scoping06Assign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg03Scoping06

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs

variable {E : Env} {α β : Type}

/-! ## `bind:` directives -/

/-- store.sub.bind, `bind:x={$name}`: the [[Set]] of the binding with the value `v` calls `store.set(v)` once. The event
    listener of an input element (`Op.input`), and a child component that assigns the prop, call it. -/
theorem bind_store {md : Mode} {n s : Nat} {v : JV} {w w0 : W} {d0 : List Dep} (hc : E.cfg.callable s = true)
    (hs : refVal E md n w = (.ok (.obj s), d0, w0)) : Sets E md s v v w0 (bindSet E md ⟨.sub n, []⟩ v w) := by
  show Sets E md s v v w0 (assignSub E md (.eq (pure v)) n [] w)
  rw [assignSub_nil, bind_ok hs, bind_ok (a := (v, v, true)) (ds := []) (w1 := w0) rfl]
  exact setStore_sets hc md v v w0

/-- An evaluation of `$name` changes only the state of the machine. -/
theorem readSub_data {md : Mode} {n : Nat} {w w' : W} {r : Except Exn JV} {d : List Dep} (h : readSub E md n w = (r, d, w')) :
    w' = { w with st := w'.st } := by
  have rf : (refVal E md n w).2.2 = { w with st := (refVal E md n w).2.2.st } := by
    cases e : (E.sub n).ref with
    | const v => rw [refVal_const e]; rfl
    | sig k => rw [refVal_sig e]; rfl
    | var x => rw [refVal_var e]
  rcases e : refVal E md n w with ⟨q, d0, w0⟩
  rw [e] at rf; simp only at rf
  cases q with
  | error x =>
    unfold readSub at h; rw [bind_err e] at h
    simp only [Prod.mk.injEq] at h; rw [← h.2.2]; exact rf
  | ok s =>
    rcases e2 : storeGet E.cfg md (E.sub n).inst (E.sub n).n s w0.st with ⟨q, ds, st⟩
    rw [readSub_eq e e2] at h
    simp only [Prod.mk.injEq] at h; rw [← h.2.2]; rw [rf]

/-- store.sub.bind, `bind:x={$name.k...}`: the [[Set]] of the binding writes the value `v` to the property that the
    expression names, in the current value `root` of the store, and then calls `store.set` once with the
    current value of `$name`. -/
theorem bind_store_member {md : Mode} {n s o : Nat} {k q : String} {ks : List String} {v root cur : JV} {w w0 w1 w3 : W}
    {d0 d1 d3 : List Dep} (hc : E.cfg.callable s = true) (hs : refVal E md n w = (.ok (.obj s), d0, w0))
    (hr : readSub E md.untrack n w0 = (.ok root, d1, w1)) (ht : Target w1.heap root k ks o q)
    (hu : readSub E md.untrack n { w1 with heap := upd w1.heap o ((w1.heap o).put q v) } = (.ok cur, d3, w3)) :
    Sets E md s cur v w3 (bindSet E md ⟨.sub n, k :: ks⟩ v w) ∧ (w3.heap o).get q = v := by
  obtain ⟨d', h1, _⟩ := assignMem_eq (rhs := pure v) ks ht rfl
  refine ⟨mutate_store hc hs hr h1 hu, ?_⟩
  rw [readSub_data hu]; simp [upd, get_put]

/-- A computation after which the value `y` is returned. -/
theorem Sets.then {md : Mode} {s : Nat} {v x y : JV} {w w' : W} {m : M JV} (h : Sets E md s v x w (m w')) :
    Sets E md s v y w ((do let _ ← m; pure y : M JV) w') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases e : m w' with ⟨r, d, w1⟩
  rw [e] at h1 h2 h3 h4; simp only at h1 h2 h3 h4
  cases r with
  | ok a =>
    rw [bind_ok e]
    refine ⟨h1, h2, h3, ?_⟩
    show Except.ok y = _
    cases c : (callSet E.cfg md s (enc v) w.st).1 with
    | ok _ => rfl
    | err _ => rw [c] at h4; simp at h4
  | error a =>
    rw [bind_err e]
    refine ⟨h1, h2, h3, ?_⟩
    show Except.error a = _
    cases c : (callSet E.cfg md s (enc v) w.st).1 with
    | ok _ => rw [c] at h4; simp at h4
    | err _ => rw [c] at h4; exact h4

theorem assignProp_nil (md : Mode) (h : How) (p : Nat) : assignProp E md h p [] = (do
    let x ← compute (readPlace E md (E.prop p)) h
    if x.2.2 then do let _ ← bindSet E md (E.prop p) x.1; pure x.2.1 else pure x.2.1) := rfl

/-- store.sub.bind, `<Child bind:x={$name} />`: an assignment `x = e` in the child calls `store.set` once with the value
    of `e`, which is the value of the expression. -/
theorem bind_component {md : Mode} {p n s : Nat} {e : Expr} {v : JV} {w w1 w2 : W} {d1 d2 : List Dep} (hp : E.prop p = ⟨.sub n, []⟩)
    (hc : E.cfg.callable s = true) (he : eval E md e w = (.ok v, d1, w1)) (hs : refVal E md n w1 = (.ok (.obj s), d2, w2)) :
    Sets E md s v v w2 (eval E md (.assign .eq (.prop p) [] e) w) := by
  have h : eval E md (.assign .eq (.prop p) [] e) w = assignProp E md (.eq (eval E md e)) p [] w := by rw [eval_assign]; rfl
  rw [h, assignProp_nil, bind_ok (a := (v, v, true)) (ds := d1 ++ []) (w1 := w1) (by rw [compute_eq]; exact bind_ok he), hp]
  exact Sets.then (bind_store hc hs)

/-! ## Mutations of a bound prop -/

theorem readPlace_ok {md : Mode} {n : Nat} {w w1 : W} {v : JV} {d : List Dep} (h : readSub E md n w = (.ok v, d, w1)) :
    readPlace E md ⟨.sub n, []⟩ w = (.ok v, d ++ [], w1) := by
  show (do let v ← readSub E md n; getPath v [] : M JV) w = _
  rw [bind_ok h]; rfl

/-- store.sub.bind-component-mutation: with `<Child bind:form={$form} />`, an assignment in the child to a member
    expression rooted at the prop (with any operator, `++` or `--`) is performed on the value `root` of the prop; then
    `set` of the store is called once with the current value `cur` of the prop, which is that of `$form`. -/
theorem prop_mutate_store {md : Mode} {h : How} {p n s : Nat} {k : String} {ks : List String} {root v cur : JV} {w w1 w2 w3 w4 : W}
    {d1 d2 d3 d4 : List Dep} (hp : E.prop p = ⟨.sub n, []⟩) (hc : E.cfg.callable s = true)
    (hr : readSub E md n w = (.ok root, d1, w1)) (ha : assignMem h root k ks w1 = (.ok v, d2, w2))
    (hu : readSub E md n w2 = (.ok cur, d3, w3)) (hs : refVal E md n w3 = (.ok (.obj s), d4, w4)) :
    Sets E md s cur v w4 (assignTo E md h (.prop p) (k :: ks) w) := by
  have e : assignTo E md h (.prop p) (k :: ks) = (do
      let root ← readPlace E md ⟨.sub n, []⟩
      let v ← assignMem h root k ks
      let cur ← readPlace E md ⟨.sub n, []⟩
      let _ ← bindSet E md ⟨.sub n, []⟩ cur
      pure v) := by
    show assignProp E md h p (k :: ks) = _
    unfold assignProp; rw [hp]
  rw [e, bind_ok (readPlace_ok hr), bind_ok ha, bind_ok (readPlace_ok hu)]
  exact Sets.then (bind_store hc hs)

/-- The exception is the store subscription (props.mutate.plain): if the prop is bound to a place that is not a store subscription, a
    `$state.raw` variable or a member expression `$name.k` for example, the same assignment writes the object and does nothing else. -/
theorem prop_mutate_plain {md : Mode} {h : How} {p : Nat} {k : String} {ks : List String} {w w1 : W} {root : JV} {d1 : List Dep}
    (hp : ∀ n, E.prop p ≠ ⟨.sub n, []⟩) (hr : readPlace E md (E.prop p) w = (.ok root, d1, w1)) :
    (assignTo E md h (.prop p) (k :: ks) w).1 = (assignMem h root k ks w1).1 ∧
    (assignTo E md h (.prop p) (k :: ks) w).2.2 = (assignMem h root k ks w1).2.2 := by
  have e : assignTo E md h (.prop p) (k :: ks) = (readPlace E md (E.prop p) >>= fun root => assignMem h root k ks >>= fun v => pure v) := by
    show assignProp E md h p (k :: ks) = _
    unfold assignProp
    cases hq : E.prop p with
    | mk b path =>
      rw [hq] at hp
      cases b <;> cases path <;> first | rfl | exact absurd (rfl : (_ : Place) = _) (hp _)
  rw [e, bind_ok hr]
  rcases a : assignMem h root k ks w1 with ⟨r, d, w2⟩
  cases r with
  | ok v => rw [bind_ok a]; exact ⟨rfl, rfl⟩
  | error x => rw [bind_err a]; exact ⟨rfl, rfl⟩

/-! ## Flushes -/

theorem noteExn_grow (heap : Nat → Obj) (r : Except Exn α) (st : St) : Grow st (noteExn heap r st) := by
  cases r
  · exact grow_note _ _
  · exact Grow.refl _

theorem fresh_grow (ds : List Dep) (st : St) : Grow st (fresh E ds st).2 :=
  (steps_depsOk (C := []) (fun j st => steps_readDer _ _ _ _) ds st).grow

theorem runEffect_grow (j : Nat) (w : W) : Grow (note (.runE j) w.st) (runEffect E j w).st :=
  (eval_grow .effect (E.eff j) { w with st := note (.runE j) w.st }).trans (noteExn_grow _ _ _)

theorem runEffect_other (j : Nat) (w : W) (i : Nat) (h : i ≠ j) : (runEffect E j w).eff i = w.eff i := by
  unfold runEffect; dsimp only; rw [eval_eff]; simp [upd, h]

theorem visit_grow (w : W) (j : Nat) : Grow w.st (visit E w j).st := by
  unfold visit; dsimp only; split
  · split
    · split
      · exact fresh_grow _ _
      · exact (fresh_grow _ _).trans ((grow_note _ _).trans (runEffect_grow (E := E) j { w with st := (fresh E (w.eff j).deps w.st).2 }))
    · exact (grow_note _ _).trans (runEffect_grow j _)
  · exact Grow.refl _

theorem visit_other (w : W) (j i : Nat) (h : i ≠ j) : (visit E w j).eff i = w.eff i := by
  unfold visit; dsimp only; split
  · split
    · split
      · rfl
      · exact runEffect_other j _ i h
    · exact runEffect_other j _ i h
  · rfl

theorem visits_grow (es : List Nat) : ∀ w, Grow w.st (es.foldl (visit E) w).st := by
  induction es with
  | nil => exact fun w => Grow.refl _
  | cons j es ih => exact fun w => (visit_grow w j).trans (ih _)

/-- A dependency of the effect `j` has a newer version than the effect has seen. -/
def Outdated (w : W) (j : Nat) : Prop := (w.eff j).on = true ∧ Stale w.st (w.eff j).deps

theorem fresh_outdated {ds : List Dep} {st : St} (h : Stale st ds) : (fresh E ds st).1 = false :=
  depsOk_stale (fun j st => (steps_readDer (C := []) _ _ _ _).grow) ds st h

theorem visit_runs {w : W} {j : Nat} (h : Outdated w j) : New w.st (visit E w j).st (.runE j) := by
  unfold visit; dsimp only; rw [ite_eq_left h.1]
  split
  · rw [fresh_outdated h.2]
    exact New.left (fresh_grow _ _) ((new_note (.runE j) _).right (runEffect_grow (E := E) j { w with st := (fresh E (w.eff j).deps w.st).2 }))
  · exact (new_note (.runE j) _).right (runEffect_grow j w)

theorem visits_run {j : Nat} (es : List Nat) : ∀ w : W, Outdated w j → j ∈ es → New w.st (es.foldl (visit E) w).st (.runE j) := by
  induction es with
  | nil => intro w _ h; simp at h
  | cons i es ih =>
    intro w h hj
    by_cases e : j = i
    · subst e; exact (visit_runs h).right (visits_grow es _)
    · have hj := (List.mem_cons.1 hj).resolve_left e
      refine New.left (visit_grow w i) (ih _ ⟨?_, ?_⟩ hj)
      · rw [visit_other w i j e]; exact h.1
      · rw [visit_other w i j e]; exact h.2.grow (visit_grow w i)

theorem rounds_grow (k : Nat) : ∀ w : W, Grow w.st (rounds E k w).st := by
  induction k with
  | zero => exact fun w => Grow.refl _
  | succ k ih =>
    intro w; unfold rounds; dsimp only; split
    · exact visits_grow _ _
    · exact (visits_grow _ _).trans (ih _)

/-- A flush begins with a visit of every effect. -/
theorem batch_grow_flush (hl : 0 < E.limit) (w : W) : Grow (batch E w).st (flush E w).st := by
  unfold flush
  cases h : E.limit with
  | zero => omega
  | succ k =>
    unfold rounds; dsimp only; split
    · exact Grow.refl _
    · exact rounds_grow _ _

/-- A flush runs every effect that has a dependency with a newer version. -/
theorem flush_runs {w : W} {j : Nat} (hl : 0 < E.limit) (hj : j < E.nEff) (h : Outdated w j) : New w.st (flush E w).st (.runE j) :=
  (visits_run _ w h (List.mem_range.2 hj)).right (batch_grow_flush hl w)

/-- Every effect has run and has seen the newest versions. -/
def UpToDate (E : Env) (w : W) : Prop := ∀ j, (w.eff j).on = true → (w.eff j).ran = true ∧ fresh E (w.eff j).deps w.st = (true, w.st)

theorem visits_upToDate {w : W} (h : UpToDate E w) (es : List Nat) : es.foldl (visit E) w = w := by
  induction es with
  | nil => rfl
  | cons j es ih =>
    have v : visit E w j = w := by
      unfold visit; dsimp only; split
      · rename_i ho
        rw [ite_eq_left (h j ho).1, (h j ho).2]; rfl
      · rfl
    rw [List.foldl_cons, v, ih]

/-- A flush runs nothing when every effect is up to date. -/
theorem flush_upToDate {w : W} (h : UpToDate E w) : flush E w = w := by
  unfold flush
  cases E.limit with
  | zero => rfl
  | succ k =>
    unfold rounds; dsimp only
    have b : batch E w = w := visits_upToDate h _
    rw [b, ite_eq_left rfl]

/-! ## What a call of `set` updates -/

theorem safeEq_obj (a : Val) (o : Nat) : Pkg03Scoping05.safeEq a (.obj o) = false := by
  cases a <;> simp [Pkg03Scoping05.safeEq, strictEq, Val.zero]

/-- The subscription `h` is the open one of the record of `n` in the table of instance `i`, to the store `s`. -/
def OpenTo (st : St) (i n s h : Nat) : Prop :=
  (st.tbl i n).cur = some h ∧ h < st.nsub ∧ (st.sub h).i = i ∧ (st.sub h).n = n ∧ (st.sub h).s = s ∧ (st.sub h).tmp = false ∧ (st.sub h).first = false

theorem OpenTo.frame {a b : St} {i n s h : Nat} (k : OpenTo a i n s h) (f : SFrame a b) : OpenTo b i n s h := by
  obtain ⟨v, hv⟩ := f.sub h
  unfold OpenTo; rw [f.tbl, f.nsub, hv]; exact k

/-- Outside deriveds, a call of a subscriber does not throw, and a call of the open subscriber of a record with an object
    gives its source a new version. -/
theorem passRun_object {cfg : Cfg} {md : Mode} (hd : md.der = false) (s g : Nat) (o : Nat) (st : St) :
    (∃ v, (passRun cfg md s g (.obj o) st).1 = .ok v) ∧
    ∀ i n, OpenTo st i n s g → (st.cell (.rcd i n)).ver < ((passRun cfg md s g (.obj o) st).2.cell (.rcd i n)).ver := by
  have ss : ∀ x : Nat × Nat, setSrc md st (.rcd x.1 x.2) (.obj o) = (.ok .undef, writeSrc md st (.rcd x.1 x.2) (.obj o)) := by
    intro x; unfold setSrc; simp only [hd, Bool.false_eq_true, ite_false, srcEq, safeEq_obj]
  constructor
  · unfold passRun; dsimp only; split
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · rw [ss (_, _)]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · intro i n h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    unfold passRun; dsimp only
    rw [ite_eq_left ⟨h2, h5⟩, h6, h3, h4, h7]
    simp only [Bool.false_eq_true, ite_false, h1, ne_eq, not_true_eq_false, and_false]
    rw [ss (i, n)]
    simp [note, writeSrc, upd]

theorem callAll_object {cfg : Cfg} {md : Mode} (hd : md.der = false) (b : By) (s o i n h : Nat) (l : List Nat) : ∀ st, OpenTo st i n s h → h ∈ l →
    (st.cell (.rcd i n)).ver < ((sexec cfg md b s (callAll (.obj o) l) st).2.2.cell (.rcd i n)).ver := by
  induction l with
  | nil => intro st _ h; simp at h
  | cons g l ih =>
    intro st ho hm
    obtain ⟨⟨u, hu⟩, hp⟩ := passRun_object (cfg := cfg) hd s g o st
    have f := passRun_frame cfg md s g (.obj o) st
    unfold callAll sexec; dsimp only
    rw [hu]; dsimp only
    by_cases e : h = g
    · subst e
      exact Nat.lt_of_lt_of_le (hp i n ho) ((sexec_frame _ _ _ _ _ _).ver _)
    · exact Nat.lt_of_le_of_lt (f.ver _) (ih _ (ho.frame f) ((List.mem_cons.1 hm).resolve_left e))

/-- `set` of a `writable` store with an object, also with the object that it holds already, gives the source of every store
    subscription to it a new version. -/
theorem callSet_object {cfg : Cfg} (hf : cfg.fixed = true) {s : Nat} (hw : cfg.sto s = writable) (hc : cfg.callable s = true) {md : Mode}
    (hd : md.der = false) (o i n : Nat) {st : St} (hr : Reach cfg st) (hn : NoRefused st) (hs : (st.tbl i n).store = .obj s) (hg : st.gone i = false) :
    (st.cell (.rcd i n)).ver < ((callSet cfg md s (.obj o) st).2.2.cell (.rcd i n)).ver := by
  have I := hr.inv hf
  cases hu : (st.tbl i n).unsub with
  | none => exact absurd hu (hr.opened hf hw hc i n hs hg)
  | some h =>
    have c1 := I.uns i n h hu
    have c2 := I.cur i n h c1.1
    have e : (st.sub h).s = s := by have := c2.2.2.2.2.1; rw [hs] at this; injection this with this; exact this.symm
    have op : OpenTo st i n s h := ⟨c1.1, c2.1, c2.2.1, c2.2.2.1, e, c2.2.2.2.1, c1.2.2.1⟩
    have mo := (hr.synced hf hw hn i n h hu e).1
    unfold callSet; rw [ite_eq_left hc, hw]
    simp only [writable, sexec, safeEq_obj, Bool.false_eq_true, ite_false]
    refine Nat.lt_of_le_of_lt ?_ (callAll_object hd _ s o i n h _ _ ?_ ?_)
    · exact Nat.le_refl _
    · exact op
    · simpa [upd, note] using mo

/-- store.sub.bind-component-mutation, "everything in the parent that reads `$form` is updated"; the same holds after every call of
    `set` with an object (store.sub.mutate, store.sub.each-item-mutation): the next flush runs every
    effect that has read `$name`, for stores of `writable`. -/
theorem sets_updates {md : Mode} {s o : Nat} {x : JV} {w : W} {r : Except Exn JV × List Dep × W} {i n j : Nat} {d : Dep}
    (h : Sets E md s (.obj o) x w r) (hr : Reach E.cfg w.st) (hf : E.cfg.fixed = true) (hw : E.cfg.sto s = writable) (hc : E.cfg.callable s = true)
    (hd : md.der = false) (hn : NoRefused w.st) (hs : (w.st.tbl i n).store = .obj s) (hg : w.st.gone i = false) (hl : 0 < E.limit)
    (hj : j < E.nEff) (ho : (w.eff j).on = true) (hm : d ∈ (w.eff j).deps) (hx : d.on = .src (.rcd i n)) (hv : d.ver ≤ (w.st.cell (.rcd i n)).ver) :
    New r.2.2.st (flush E r.2.2).st (.runE j) := by
  have k := callSet_object hf hw hc hd o i n hr hn hs hg
  refine flush_runs hl hj ⟨?_, d, ?_, _, hx, Nat.lt_of_le_of_lt hv ?_⟩
  · rw [h.2.2.1]; exact ho
  · rw [h.2.2.1]; exact hm
  · rw [h.2.2.1]; exact k

/-- store.sub.bind-component-mutation, the other direction: with a prop that is bound to a `$state.raw` variable, the assignment `prop.k... = v`
    leaves the state of all signals and effects as it was, so the next flush runs nothing. -/
theorem prop_mutate_plain_updates_nothing {md : Mode} {p j : Nat} {path : List String} {k : String} {ks : List String} {v : JV} {w : W}
    (hp : E.prop p = ⟨.sig j, path⟩) (hu : UpToDate E w) :
    let r := (eval E md (.assign .eq (.prop p) (k :: ks) (.lit v)) w).2.2
    r.st = w.st ∧ r.eff = w.eff ∧ flush E r = r := by
  let P : W → Prop := fun x => x.st = w.st ∧ x.eff = w.eff
  have hP : ∀ (x : W) heap, P x → P { x with heap := heap } := fun _ _ h => h
  have gk : ∀ v k, Keeps P (getKey v k) := fun v k w hw => by cases v <;> exact hw
  have gp : ∀ ks v, Keeps P (getPath v ks) := by
    intro ks; induction ks with
    | nil => exact fun v => .pure v
    | cons k ks ih => exact fun v => (gk v k).bind ih
  have rp : Keeps P (readPlace E md (E.prop p)) := by
    rw [hp]
    exact Keeps.bind (Keeps.bind (fun x hx => hx) fun _ => .pure _) fun v => gp _ v
  have lit : Keeps P (eval E md (.lit v)) := by unfold eval; exact .pure _
  have key : P (eval E md (.assign .eq (.prop p) (k :: ks) (.lit v)) w).2.2 := by
    have e : eval E md (.assign .eq (.prop p) (k :: ks) (.lit v)) = (readPlace E md (E.prop p) >>= fun root => assignMem (.eq (eval E md (.lit v))) root k ks >>= fun v => pure v) := by
      rw [eval_assign]
      show assignProp E md _ p (k :: ks) = _
      unfold assignProp; rw [hp]; rfl
    rw [e]
    exact (rp.bind fun root => (assignMem_keeps (P := P) hP (h := .eq _) lit root k ks).bind fun _ => .pure _) w ⟨rfl, rfl⟩
  refine ⟨key.1, key.2, flush_upToDate fun i hi => ?_⟩
  rw [key.2] at hi ⊢; rw [key.1]; exact hu i hi

/-! ## Readers -/

/-- The evaluation of the code from the world `w` evaluates `$n`, at any place, in the world `u`. -/
inductive Reads (E : Env) (md : Mode) (n : Nat) : Expr → W → W → Prop where
  | get (w : W) : Reads E md n (.get (.base (.sub n))) w w
  | prop (w : W) (p : Nat) (path : List String) : E.prop p = ⟨.sub n, path⟩ → Reads E md n (.get (.prop p)) w w
  | mem {e : Expr} {w u : W} (k : String) : Reads E md n e w u → Reads E md n (.mem e k) w u
  | say {e : Expr} {w u : W} : Reads E md n e w u → Reads E md n (.say e) w u
  | set {e : Expr} {w u : W} (s : Nat) : Reads E md n e w u → Reads E md n (.set s e) w u
  | each {e : Expr} {w u : W} (b : Nat) : Reads E md n e w u → Reads E md n (.each b e) w u
  | destr {e : Expr} {w u : W} (p : Pat) : Reads E md n e w u → Reads E md n (.destr p e) w u
  | left {a : Expr} {w u : W} (b : Expr) : Reads E md n a w u → Reads E md n (.seq a b) w u
  | right {a b : Expr} {v : JV} {d : List Dep} {w w1 u : W} : eval E md a w = (.ok v, d, w1) → Reads E md n b w1 u →
      Reads E md n (.seq a b) w u

theorem bind_starts {m : M α} {f : α → M β} {w : W} (h : ∀ a, ∀ w, Grow w.st (f a w).2.2.st) :
    Grow (m w).2.2.st ((m >>= f) w).2.2.st ∧ ∀ d ∈ (m w).2.1, d ∈ ((m >>= f) w).2.1 := by
  rcases e : m w with ⟨r, d, w1⟩
  cases r with
  | error x => rw [bind_err e]; exact ⟨Grow.refl _, fun _ h => h⟩
  | ok a => rw [bind_ok e]; exact ⟨h a w1, fun _ h => List.mem_append_left _ h⟩

theorem reads_before {md : Mode} {n : Nat} {e : Expr} {w u : W} (h : Reads E md n e w u) :
    Grow w.st u.st ∧ (Reach E.cfg w.st → Reach E.cfg u.st) := by
  induction h with
  | get | prop => exact ⟨Grow.refl _, id⟩
  | right ha _ ih =>
    rename_i a b v d w w1 u _
    have g := eval_grow (E := E) md a w
    have r := fun h => eval_reach (E := E) md a (w := w) h
    rw [ha] at g r
    exact ⟨g.trans ih.1, fun h => ih.2 (r h)⟩
  | _ => assumption

/-- The rest of the evaluation keeps what the evaluation of `$n` has done and recorded. -/
theorem reads_run {md : Mode} {n : Nat} {e : Expr} {w u : W} (h : Reads E md n e w u) :
    Grow (readSub E md n u).2.2.st (eval E md e w).2.2.st ∧ ∀ d ∈ (readSub E md n u).2.1, d ∈ (eval E md e w).2.1 := by
  have s := fun a => grow_stable (E := E) a
  have step : ∀ {α β : Type} {m : M α} {f : α → M β} {w u : W}, (∀ a, ∀ w, Grow w.st (f a w).2.2.st) →
      (Grow (readSub E md n u).2.2.st (m w).2.2.st ∧ ∀ d ∈ (readSub E md n u).2.1, d ∈ (m w).2.1) →
      Grow (readSub E md n u).2.2.st ((m >>= f) w).2.2.st ∧ ∀ d ∈ (readSub E md n u).2.1, d ∈ ((m >>= f) w).2.1 := by
    intro α β m f w u hf ih
    have b := bind_starts (m := m) (w := w) hf
    exact ⟨ih.1.trans b.1, fun d h => b.2 d (ih.2 d h)⟩
  induction h with
  | get w => rw [eval]; exact ⟨Grow.refl _, fun _ h => h⟩
  | prop w p path hp =>
    rw [eval]
    show _ ∧ ∀ d ∈ _, d ∈ (readPlace E md (E.prop p) w).2.1
    show Grow _ (readPlace E md (E.prop p) w).2.2.st ∧ _
    rw [hp]
    exact step (m := readSub E md n) (f := fun v => getPath v path) (fun v w => keeps_getPath (s w.st) path v w (Grow.refl _))
      ⟨Grow.refl _, fun _ h => h⟩
  | mem k _ ih => rw [eval]; exact step (fun v w => keeps_getKey (s w.st) v k w (Grow.refl _)) ih
  | say _ ih =>
    rw [eval]
    exact ⟨ih.1.trans (grow_doAct _ _ _ _), fun d h => List.mem_append_left _ (ih.2 d h)⟩
  | set x _ ih =>
    rw [eval]
    exact step (fun v w => (Keeps.bind (keeps_setStore (s w.st) md (.obj x) v) fun _ => .pure _) w (Grow.refl _)) ih
  | each b _ ih => rw [eval]; exact step (fun v w => Grow.refl _) ih
  | destr p _ ih =>
    rw [eval]
    exact step (fun v w => (Keeps.bind (keeps_assignPat (s w.st) (fun _ i h => h.trans (grow_close _ i _)) md p v) fun _ => .pure _) w (Grow.refl _)) ih
  | left b _ ih => rw [eval]; exact step (fun _ w => eval_grow md b w) ih
  | right ha _ ih => rw [eval, bind_ok ha]; exact ⟨ih.1, fun d h => List.mem_append_right _ (ih.2 d h)⟩

/-- An effect that has read `$n` in its last run, at any place of its code, depends on the source of the store subscription, in the version that is
    current at the end of the run or an older one: the hypotheses of `sets_updates`. -/
theorem reader_depends {j n : Nat} {w u w' : W} {y : JV} {ds : List Dep}
    (hs : Reads E .effect n (E.eff j) { w with st := note (.runE j) w.st } u) (hr : readSub E .effect n u = (.ok y, ds, w')) (hg : w'.st.gone (E.sub n).inst = false) :
    ((runEffect E j w).eff j).on = true ∧ ∃ d ∈ ((runEffect E j w).eff j).deps,
      d.on = .src (.rcd (E.sub n).inst (E.sub n).n) ∧ d.ver ≤ ((runEffect E j w).st.cell (.rcd (E.sub n).inst (E.sub n).n)).ver := by
  obtain ⟨g, k⟩ := reads_run hs
  have ed : ((runEffect E j w).eff j) = ⟨true, true, (eval E .effect (E.eff j) { w with st := note (.runE j) w.st }).2.1⟩ := by
    unfold runEffect; simp [upd]
  rw [ed]
  refine ⟨rfl, ?_⟩
  rw [hr] at g k
  have mem : ∃ d ∈ ds, d.on = .src (.rcd (E.sub n).inst (E.sub n).n) ∧ d.ver ≤ (w'.st.cell (.rcd (E.sub n).inst (E.sub n).n)).ver := by
    rcases e : refVal E .effect n u with ⟨q, d0, w0⟩
    cases q with
    | error x => unfold readSub at hr; rw [bind_err e] at hr; simp at hr
    | ok s =>
      rcases e2 : storeGet E.cfg .effect (E.sub n).inst (E.sub n).n s w0.st with ⟨q, dd, st⟩
      rw [readSub_eq e e2] at hr
      cases q with
      | err x => simp at hr
      | ok z =>
        simp only [Prod.mk.injEq, Except.ok.injEq] at hr
        have g0 : w0.st.gone (E.sub n).inst = false := by
          have := storeGet_gone_eq (cfg := E.cfg) .effect (E.sub n).inst (E.sub n).n s w0.st
          rw [e2] at this; rw [← this]; rw [← hr.2.2] at hg; exact hg
        obtain ⟨_, _, _, d, hd⟩ := storeGet_post e2 g0
        refine ⟨_, by rw [← hr.2.1, hd]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), rfl, ?_⟩
        rw [← hr.2.2]; exact Nat.le_refl _
  obtain ⟨d, h1, h2, h3⟩ := mem
  refine ⟨d, k d h1, h2, Nat.le_trans h3 (Nat.le_trans (g.ver _) ((noteExn_grow _ _ _).ver _))⟩

end Pkg03Scoping06
end SvelteStdlib
