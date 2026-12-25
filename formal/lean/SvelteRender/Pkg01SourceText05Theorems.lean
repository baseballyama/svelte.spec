/-
  Annex D.6 (SvelteRender), package 01-source-text-05: the requirements of the component module, of the
  instance exports object, and of the evaluation of modules and instances, on the functions that the
  command `component-modules` runs (`nsBnd`, `nsKeys`, `runOps`, `perform`).

  Every theorem about a state assumes `Good R w`; `good_run` proves it for every state of every run.
-/
import SvelteRender.Pkg01SourceText05Values

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Src St Dep Graph Event Kind trueVal)
open SvelteRender.Pkg15Components03 (RP Blocks Ran Recorded)

section
variable {R : Run}

/-! ## Evaluation (source.module-script.once, source.instance-script.per-instance,
      source.module.evaluation) -/

/-- **source.module-script.once**, source.module.evaluation: in every run, with any number of importers,
    instances, dynamic imports and flushes, the statements of the script of a module (for a component, of
    its module script) are evaluated once, in source order, if the module is evaluated, and not at all
    otherwise. The modules evaluated are, at least, all modules to which the imports of the entry lead. -/
theorem module_script_once (R : Run) (h : Nat) (ops : List Op) (m : Nat) :
    itemsOf (.mod m) (runOps R h ops).tr =
      (if m ∈ (runOps R h ops).evald then List.range (R.p.items m).length else []) ∧
    (Leads R.p h m → m ∈ (runOps R h ops).evald) := by
  obtain ⟨g, -, h0⟩ := good_run R h ops
  refine ⟨?_, fun hl => ?_⟩
  · split
    · rename_i hm; exact (g.order.done m hm).resolve_right (by simp)
    · rename_i hm; exact g.order.fresh m hm
  · have hc : ∀ x ∈ (runOps R h ops).evald, ∀ y ∈ requests R.p x, y ∈ (runOps R h ops).evald :=
      fun x hx => (g.order.closed x hx).resolve_left (by simp)
    have : ∀ {a b : Nat}, Leads R.p a b → a ∈ (runOps R h ops).evald → b ∈ (runOps R h ops).evald := by
      intro a b hl
      induction hl with
      | refl => exact id
      | step h1 _ ih => exact fun ha => ih (hc _ ha _ h1)
    exact this hl h0

/-- **Dependencies first** (source.module.evaluation; ECMA-262, 16.2.1.6.1.3): in every run, when a
    statement of the script of `m` starts, the script of each module that `m` requests has been evaluated
    completely, unless this module leads back to `m`. -/
theorem module_dependencies_first (R : Run) (h : Nat) (ops : List Op) : DepsFirst R (runOps R h ops).tr :=
  (good_run R h ops).1.order.deps

/-- **source.instance-script.per-instance**: in every run the statements of the instance script are
    evaluated once, in source order, for each instance, and when an expression of the template (or an
    effect) of the instance is output for the first time, all of them have been evaluated. -/
theorem instance_script_once (R : Run) (h : Nat) (ops : List Op) :
    (∀ i, itemsOf (.inst i) (runOps R h ops).tr =
      if i < (runOps R h ops).cnt then List.range (R.items (.inst i)).length else []) ∧
    ScriptFirst R (runOps R h ops).tr :=
  ⟨(good_run R h ops).1.insts, (good_run R h ops).1.script⟩

/-- The statements are evaluated when the instance is created (source.instance-script.per-instance): the
    creation adds them, once and in order, before the outputs of the template, and evaluates no statement
    of a module script (source.module-script.once). -/
theorem instance_script_at_creation {w : World} (h : Good R w) {c : Nat} (hc : R.insts[w.cnt]? = some c) :
    (instantiate R c w).cnt = w.cnt + 1 ∧
    itemsOf (.inst w.cnt) (instantiate R c w).tr = List.range (R.p.instItems c).length ∧
    ∀ m, itemsOf (.mod m) (instantiate R c w).tr = itemsOf (.mod m) w.tr := by
  obtain ⟨g, -, h1, -, -⟩ := instantiate_spec h hc
  have hmod : R.modOf w.cnt = c := by
    unfold Run.modOf; rw [List.getD_eq_getElem?_getD, hc]; rfl
  have he : (instantiate R c w).evald = w.evald := by
    have h2 := runItems_spec (R := R) (.inst w.cnt) (R.p.instItems c) 0 { w with cnt := w.cnt + 1 }
    unfold instantiate
    dsimp only
    split
    · exact (outs_spec (R := R) (effNo R w.cnt) (List.range (nTexts R.p c)) _
        (h2.gets.keep h.calm).1).2.1.trans h2.evald
    · exact h2.evald
  refine ⟨h1, ?_, fun m => ?_⟩
  · rw [g.insts, h1, ite_eq_left (Nat.lt_succ_self _)]
    show List.range (R.p.instItems (R.modOf w.cnt)).length = _
    rw [hmod]
  · by_cases hm : m ∈ w.evald
    · rw [show itemsOf (.mod m) w.tr = _ from (h.order.done m hm).resolve_right (by simp)]
      exact (g.order.done m (by rw [he]; exact hm)).resolve_right (by simp)
    · rw [h.order.fresh m hm, g.order.fresh m (by rw [he]; exact hm)]

/-- **The bindings of the module script are shared by all instances** (source.module-script.once): a name
    that the instance script does not declare denotes, in every instance of the component, the binding of
    the module scope, and what the script of one instance assigns to it, another instance reads. -/
theorem module_bindings_shared {c i j : Nat} (hi : R.modOf i = c) (hj : R.modOf j = c) {x : String}
    (hd : locate x (R.p.instItems c) 0 = none) :
    R.bnd (.inst i) x = R.bnd (.mod c) x ∧ R.bnd (.inst j) x = R.bnd (.mod c) x ∧
    ∀ (w : World) (V : Val) (k : Nat) (r : Rune), locate x (R.p.items c) 0 = some (k, .var false r) →
      r ≠ .derived → let w' := assign R (R.bnd (.inst i) x) V w
        Stored w'.st.src.val r V (now R w' (R.evalE (.inst j) [] (.var x))) := by
  have key : ∀ i, R.modOf i = c → R.bnd (.inst i) x = R.bnd (.mod c) x := by
    intro i hi
    show (match locate x (R.p.instItems (R.modOf i)) 0 with | some _ => _ | none => _) = _
    rw [hi, hd]; rfl
  refine ⟨key i hi, key j hj, fun w V k r hl hr => ?_⟩
  have hb : R.bnd (.mod c) x = some (.var (.mod c) x) := by
    show modBnd _ _ _ = _; unfold modBnd; rw [hl]
  dsimp only
  rw [now_var rfl ((key j hj).trans hb), key i hi, hb]
  exact assign_cur (R := R) (s := .mod c) V hl hr

/-! ### The order of the modules -/

/-- **InnerModuleEvaluation** (ECMA-262, 16.2.1.6.1.3), on the requests of the modules only:
    `Visit P S l S' o` says that the evaluation of the modules `l`, one after the other, when those of `S`
    have been evaluated or started, leaves `S'` evaluated or started, and evaluates the scripts of the
    modules `o`, in this order: a module that is not in `S` after the modules that it requests, in the
    order of the requests. -/
inductive Visit (P : Program) : List Nat → List Nat → List Nat → List Nat → Prop
  | nil {S} : Visit P S [] S []
  | seen {S m l S' o} : m ∈ S → Visit P S l S' o → Visit P S (m :: l) S' o
  | new {S m l S1 S' o o'} : m ∉ S → Visit P (m :: S) (requests P m) S1 o → Visit P S1 l S' o' →
      Visit P S (m :: l) S' (o ++ m :: o')

/-- The order is determined by the program. -/
theorem Visit.det {P : Program} {S l S' o : List Nat} (h : Visit P S l S' o) :
    ∀ {S2 o2}, Visit P S l S2 o2 → S2 = S' ∧ o2 = o := by
  induction h with
  | nil => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | seen hm _ ih =>
    intro _ _ h
    cases h with
    | seen _ h => exact ih h
    | new hn _ _ => exact absurd hm hn
  | new hn _ _ ih1 ih2 =>
    intro _ _ h
    cases h with
    | seen hm _ => exact absurd hm hn
    | new _ h1 h2 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      exact ⟨rfl, rfl⟩

theorem Visit.cons {P : Program} {S S1 S2 l o1 o2 : List Nat} {m : Nat} (h : Visit P S [m] S1 o1)
    (h' : Visit P S1 l S2 o2) : Visit P S (m :: l) S2 (o1 ++ o2) := by
  cases h with
  | seen hm h => cases h; exact .seen hm h'
  | new hn h1 h2 => cases h2; rw [List.append_assoc]; exact .new hn h1 h'

/-- The statements of module scripts in a trace, in the order in which they start, each with its module. -/
def modItems (tr : List Tr) : List (Nat × Nat) :=
  tr.filterMap (fun t => match t with | .item (.mod m) k => some (m, k) | _ => none)

/-- The statements of the script of module `m`, in source order. -/
def stmtsOf (P : Program) (m : Nat) : List (Nat × Nat) := (List.range (P.items m).length).map (m, ·)

theorem modItems_append (a b : List Tr) : modItems (a ++ b) = modItems a ++ modItems b :=
  List.filterMap_append

/-- If all statements in a trace are of the script of `m`, `modItems` gives their positions. -/
theorem modItems_one {m : Nat} : ∀ (L : List Tr), (∀ s, s ≠ .mod m → itemsOf s L = []) →
    modItems L = (itemsOf (.mod m) L).map (m, ·)
  | [], _ => rfl
  | t :: L, h => by
    have ih := modItems_one L (fun s hs => by
      have := h s hs
      rw [show t :: L = [t] ++ L from rfl, itemsOf_append] at this
      exact (List.append_eq_nil_iff.mp this).2)
    rw [show t :: L = [t] ++ L from rfl, modItems_append, itemsOf_append, List.map_append, ih]
    congr 1
    cases t with
    | item s k =>
      by_cases hs : s = .mod m
      · subst hs; simp [modItems, itemsOf]
      · have := h s hs
        simp [itemsOf] at this
    | log v => rfl
    | out e v => rfl

theorem evalModule_visit : ∀ (n m : Nat) (w : World), left R.p w.evald < n →
    ∃ o, Visit R.p w.evald [m] (evalModule R n m w).evald o ∧
      modItems (evalModule R n m w).tr = modItems w.tr ++ o.flatMap (stmtsOf R.p)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m, w, hn => by
    unfold evalModule
    split
    · rename_i hm; exact ⟨[], .seen hm .nil, by simp⟩
    · rename_i hm
      dsimp only
      have key : ∀ (l : List Nat) (w1 : World), (l ≠ [] → left R.p w1.evald < n) →
          ∃ o, Visit R.p w1.evald l (l.foldl (fun w m' => evalModule R n m' w) w1).evald o ∧
            modItems (l.foldl (fun w m' => evalModule R n m' w) w1).tr =
              modItems w1.tr ++ o.flatMap (stmtsOf R.p) := by
        intro l
        induction l with
        | nil => intro w1 _; exact ⟨[], .nil, by simp⟩
        | cons a l ih =>
          intro w1 hlt
          have hlt := hlt (by simp)
          obtain ⟨o1, a1, a2⟩ := evalModule_visit n a w1 hlt
          obtain ⟨o2, b1, b2⟩ := ih (evalModule R n a w1)
            (fun _ => Nat.lt_of_le_of_lt (left_le (evalModule_spec (R := R) n a w1).grow) hlt)
          exact ⟨o1 ++ o2, a1.cons b1, by
            rw [List.foldl_cons, b2, a2, List.flatMap_append, List.append_assoc]⟩
      obtain ⟨o, k1, k2⟩ := key (requests R.p m) { w with evald := m :: w.evald } (fun hne => by
        by_cases hlt : m < R.p.mods.length
        · have := left_lt hlt hm
          show left R.p (m :: w.evald) < n
          omega
        · exact absurd (requests_out hlt) hne)
      change ∃ o, Visit R.p w.evald [m] (runItems R (.mod m) 0 (R.p.items m)
        ((requests R.p m).foldl (fun w m' => evalModule R n m' w) { w with evald := m :: w.evald })).evald o ∧
        modItems (runItems R (.mod m) 0 (R.p.items m)
        ((requests R.p m).foldl (fun w m' => evalModule R n m' w) { w with evald := m :: w.evald })).tr = _
      generalize (requests R.p m).foldl _ _ = w1 at k1 k2 ⊢
      have h' := runItems_spec (R := R) (.mod m) (R.p.items m) 0 w1
      obtain ⟨L, h1, h2, h3, -⟩ := h'.tr
      refine ⟨o ++ [m], ?_, ?_⟩
      · rw [h'.evald]; exact .new hm k1 .nil
      · rw [h1, modItems_append, k2, modItems_one L h3, h2, ← List.range_eq_range', List.flatMap_append,
          ← List.append_assoc]
        simp [stmtsOf]

/-- **The modules are evaluated in the order of ECMA-262** (source.module.evaluation): the evaluation of
    the entry (`start`, with `w` the state `boot`) or of a dynamically imported module `m` evaluates the
    statements of the scripts of exactly the modules `o` that InnerModuleEvaluation visits, script after
    script in this order, each in source order. `Visit.det`: there is one such list. -/
theorem module_order {w : World} (m : Nat) :
    ∃ o, Visit R.p w.evald [m] (loadModule R m w).evald o ∧
      modItems (loadModule R m w).tr = modItems w.tr ++ o.flatMap (stmtsOf R.p) := by
  have hle : left R.p w.evald ≤ R.p.mods.length := by
    unfold left
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨o, h1, h2⟩ := evalModule_visit (R := R) R.p.fuel m w (by unfold Program.fuel; omega)
  refine ⟨o, ?_⟩
  unfold loadModule
  dsimp only
  split
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

/-- The order at the start of a program (source.module.evaluation). -/
theorem start_order (R : Run) (h : Nat) : ∃ o, Visit R.p [] [h] (start R h).evald o ∧
    modItems (start R h).tr = o.flatMap (stmtsOf R.p) := by
  obtain ⟨o, h1, h2⟩ := module_order (R := R) (w := boot R) h
  exact ⟨o, h1, h2⟩

/-- **`$effect` in the script of a module** (source.module.evaluation, sec-effects): the `j`-th effect
    `$effect(() => { console.log(x) })` that the script of an evaluated module creates in an effect root
    exists on the client. The next flush has output the value of `x` for the current values of the signals,
    and when scripts change the value of a signal that the effect reads, the flush after it runs the effect
    again, which outputs the new value. `instance_script_once` (`ScriptFirst`) says that the whole script
    was evaluated before the first output. -/
theorem module_effects {w : World} (h : Good R w) (hs : R.p.server = false) {m : Nat} (hm : m ∈ w.evald)
    {j : Nat} {kd : Kind} {x : Expr} (hj : (modEffects (R.p.items m))[j]? = some (kd, x)) :
    let e := effNo R (R.insts.length + m) j
    (SignalsOnly R (flush R w) (R.evalE (.mod m) [] x) →
      (flush R w).shown e = some (now R (flush R w) (R.evalE (.mod m) [] x))) ∧
    ∀ (w2 : World) (sg : Sig),
      (∀ u, sg ∈ (R.evalE (.mod m) [] x).reads (trueVal R.graph (flush R w).st.src) u) →
      Steps R (Asg R) (flush R w) w2 → trueVal R.graph w2.st.src sg ≠ trueVal R.graph (flush R w).st.src sg →
      ∃ A B, (flush R w2).tr = w2.tr ++ A ++ .out e (now R w2 (R.evalE (.mod m) [] x)) :: B ∧
        (flush R w2).shown e = some (now R w2 (R.evalE (.mod m) [] x)) := by
  dsimp only
  have heff : R.effects (R.insts.length + m) = modEffects (R.p.items m) := by
    unfold Run.effects; rw [owner_mod]; rfl
  have hjl : j < (R.effects (R.insts.length + m)).length := by
    rw [heff]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hml : m < R.p.mods.length := Nat.lt_of_not_le fun hle => by
    have : R.p.mods[m]? = none := List.getElem?_eq_none hle
    simp [Program.items, this, modEffects] at hj
  have hsp := Nat.lt_trans hjl (effects_lt R _)
  obtain ⟨q1, q2⟩ := effNo_div (R := R) (i := R.insts.length + m) hsp
  have he : effNo R (R.insts.length + m) j < R.graph.nEff := effNo_lt (by omega) hsp
  have hp : R.prog (effNo R (R.insts.length + m) j) = R.evalE (.mod m) [] x := by
    unfold Run.prog; rw [q1, q2, heff, hj, owner_mod]
  have ha : Alive R w (effNo R (R.insts.length + m) j) := by
    unfold Alive; rw [q1, q2, owner_mod]; exact ⟨hs, hm, hjl⟩
  refine ⟨fun hso => ?_, fun w2 sg hr h2 hv => ?_⟩
  · rw [(flush_shows h he ha).2 (by rw [hp]; exact hso), hp]
  · have := tracked h he ha (s := sg) (by rw [hp]; exact hr) h2 hv
    rw [hp] at this; exact this

/-! ## The default export (source.interface.default-export) -/

/-- What an import denotes (source.module-script.scope): the binding that the other module exports. -/
theorem import_denotes (hu : R.p.Unique) {m m' : Nat} {x i : String} {b : Bnd}
    (hl : locate x (R.p.items m) 0 = none) (hi : importIn (R.p.allItems m) x = some (m', some i))
    (hb : ∀ b', Exports R.p m' i b' ↔ b' = b) : R.bnd (.mod m) x = some b := by
  show modBnd R.p m x = _
  unfold modBnd
  rw [hl, hi]
  dsimp only
  rw [(resolve_found hu).mpr hb]

/-- **The default export is the component** (source.interface.default-export): it is the only binding of
    `default` that a component module exports, whatever its scripts are. -/
theorem default_is_component {P : Program} (hu : P.Unique) {c : Nat} (hc : (P.comp c).isSome) :
    (∀ b, Exports P c "default" b ↔ b = .comp c) ∧ nsBnd P c "default" = some (.comp c) := by
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hc
  have key : ∀ b, Exports P c "default" b ↔ b = .comp c := by
    intro b
    refine ⟨fun h => ?_, fun h => h ▸ .component hC⟩
    obtain ⟨n, h⟩ := via_of_exports h
    have hu' : ((record P c).filterMap Entry.name).Nodup := by rw [record_names]; exact hu c
    have hm : Entry.bnd "default" (.comp c) ∈ record P c := mem_record.mpr (.inr ⟨rfl, hc⟩)
    cases h with
    | bnd h => have := entry_unique hu' h hm rfl rfl; injection this
    | ind h _ => have := entry_unique hu' h hm rfl rfl; cases this
    | star _ h _ _ => exact absurd rfl h
  exact ⟨key, (nsBnd_iff hu).mpr key⟩

/-- **The same value for every import** (source.interface.default-export): every module that imports the
    default export of `c`, itself or a name that re-exports lead to it, reads the component of `c`; the
    components of two modules are different values. -/
theorem default_same (hu : R.p.Unique) {c : Nat} (hc : (R.p.comp c).isSome) {m m' : Nat} {x i : String}
    (w : World) (hl : locate x (R.p.items m) 0 = none)
    (hi : importIn (R.p.allItems m) x = some (m', some i))
    (he : m' = c ∧ i = "default" ∨ ∀ b, Exports R.p m' i b ↔ Exports R.p c "default" b) :
    now R w (R.evalE (.mod m) [] (.var x)) = .comp c := by
  have key := (default_is_component hu hc).1
  rw [now_var rfl (import_denotes hu hl hi (b := .comp c) (by
    rcases he with ⟨rfl, rfl⟩ | he
    · exact key
    · exact fun b => (he b).trans (key b)))]
  rfl

/-- **`mount` and `hydrate` create an instance** (source.interface.default-export): given the component of
    `c`, they create the next instance, an instance of the component of `c`, evaluate its instance script,
    and return its instance exports object, which the variable then holds. -/
theorem mount_creates {w : World} (h : Good R w) (hs : R.p.server = false) {c : Nat}
    (hc : R.insts[w.cnt]? = some c) (hC : (R.p.comp c).isSome) (s : Scope) (dst : String) (e : Expr)
    (hy : Bool) (he : now R w (R.evalE s [] e) = .comp c) :
    let w' := perform R w (.mount s dst e hy)
    w'.cnt = w.cnt + 1 ∧ R.modOf w.cnt = c ∧
      itemsOf (.inst w.cnt) w'.tr = List.range (R.p.instItems c).length ∧
      ∀ s' y k r, R.bnd s dst = some (.var s' y) → locate y (R.items s') 0 = some (k, .var false r) →
        r ≠ .derived → cur R w' (.var s' y) = .exp w.cnt := by
  have hmod : R.modOf w.cnt = c := by
    unfold Run.modOf; rw [List.getD_eq_getElem?_getD, hc]; rfl
  obtain ⟨g0, -⟩ := h.evalStep (R.evalE s [] e)
  have hw : perform R w (.mount s dst e hy) = flush R (assign R (R.bnd s dst) (.exp w.cnt)
      (flush R (instantiate R c (w.eval R (R.evalE s [] e)).1))) := by
    unfold perform
    dsimp only
    rw [eval_val h.calm, he]
    dsimp only
    rw [ite_eq_left (by rw [hs, Bool.not_false, Bool.true_and]; exact canCreate_iff.mpr ⟨hc, hC⟩)]
    rfl
  dsimp only
  rw [hw]
  obtain ⟨g1, -, c1, -, -⟩ := instantiate_spec (w := (w.eval R (R.evalE s [] e)).1) g0 hc
  have c1 : (instantiate R c (w.eval R (R.evalE s [] e)).1).cnt = w.cnt + 1 := c1
  generalize instantiate R c (w.eval R (R.evalE s [] e)).1 = w1 at g1 c1 ⊢
  obtain ⟨g2, -, -⟩ := g1.flush
  obtain ⟨_, _, -, -, -, -, -, -, -, c2, -⟩ := flush_spec g1
  have ha := assign_asg (R := R) (R.bnd s dst) (.exp w.cnt) (flush R w1)
  have g3 := g2.steps ha
  obtain ⟨g4, -, -⟩ := g3.flush
  obtain ⟨_, _, -, -, -, d2, -, d4, -, c4, -⟩ := flush_spec g3
  have hcnt : (flush R (assign R (R.bnd s dst) (.exp w.cnt) (flush R w1))).cnt = w.cnt + 1 := by
    rw [c4, ha.cnt, c2, c1]
  refine ⟨hcnt, hmod, ?_, fun s' y k r hb hl hr => ?_⟩
  · rw [g4.insts, hcnt, ite_eq_left (Nat.lt_succ_self _)]
    show List.range (R.p.instItems (R.modOf w.cnt)).length = _
    rw [hmod]
  · have hv := assign_cur (R := R) (w := flush R w1) (.exp w.cnt) hl hr
    rw [cur_var hl hr, d4, d2, ← cur_var hl hr, hb]
    cases r with
    | state => unfold Stored at hv; dsimp only at hv; unfold Mirror at hv; exact hv
    | derived => exact absurd rfl hr
    | none => exact hv
    | raw => exact hv

/-- **The instance that `mount` and `hydrate` create is rendered** (source.interface.default-export): after
    them each expression of the template of the component of `c`, and each effect of its script, has output
    its value in the scope of the new instance, for the current values of the signals. -/
theorem mount_shows {w : World} (h : Good R w) (hs : R.p.server = false) {c : Nat} {C : Comp}
    (hc : R.insts[w.cnt]? = some c) (hC : R.p.comp c = some C) (s : Scope) (dst : String) (e : Expr)
    (hy : Bool) (he : now R w (R.evalE s [] e) = .comp c) {j : Nat} {kd : Kind} {x : Expr}
    (hj : C.effects[j]? = some (kd, x)) :
    let w' := perform R w (.mount s dst e hy)
    (∃ u, w'.shown (effNo R w.cnt j) = some ((R.evalE (.inst w.cnt) [] x).run (trueVal R.graph w'.st.src) u)) ∧
      (SignalsOnly R w' (R.evalE (.inst w.cnt) [] x) →
        w'.shown (effNo R w.cnt j) = some (now R w' (R.evalE (.inst w.cnt) [] x))) := by
  have hlt : w.cnt < R.insts.length := (List.getElem?_eq_some_iff.mp hc).1
  have hmod : R.modOf w.cnt = c := by
    unfold Run.modOf; rw [List.getD_eq_getElem?_getD, hc]; rfl
  obtain ⟨g0, -⟩ := h.evalStep (R.evalE s [] e)
  have hw : perform R w (.mount s dst e hy) = flush R (assign R (R.bnd s dst) (.exp w.cnt)
      (flush R (instantiate R c (w.eval R (R.evalE s [] e)).1))) := by
    unfold perform
    dsimp only
    rw [eval_val h.calm, he]
    dsimp only
    rw [ite_eq_left (by rw [hs, Bool.not_false, Bool.true_and]; exact canCreate_iff.mpr ⟨hc, by rw [hC]; rfl⟩)]
    rfl
  dsimp only
  rw [hw]
  obtain ⟨g1, -, c1, -, -⟩ := instantiate_spec (w := (w.eval R (R.evalE s [] e)).1) g0 hc
  have c1 : (instantiate R c (w.eval R (R.evalE s [] e)).1).cnt = w.cnt + 1 := c1
  generalize instantiate R c (w.eval R (R.evalE s [] e)).1 = w1 at g1 c1 ⊢
  obtain ⟨g2, -, -⟩ := g1.flush
  obtain ⟨_, _, -, -, -, -, -, -, -, c2, -⟩ := flush_spec g1
  have ha := assign_asg (R := R) (R.bnd s dst) (.exp w.cnt) (flush R w1)
  have g3 := g2.steps ha
  have c3 : (assign R (R.bnd s dst) (.exp w.cnt) (flush R w1)).cnt = w.cnt + 1 := by rw [ha.cnt, c2, c1]
  have heff : R.effects w.cnt = C.effects := by
    unfold Run.effects Run.scopeEffects; rw [owner_lt hlt]; dsimp only; rw [hmod, hC]
  have hjl : j < (R.effects w.cnt).length := by rw [heff]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hsp := Nat.lt_trans hjl (effects_lt R _)
  obtain ⟨q1, q2⟩ := effNo_div (R := R) (i := w.cnt) hsp
  have hp : R.prog (effNo R w.cnt j) = R.evalE (.inst w.cnt) [] x := by
    unfold Run.prog; rw [q1, q2, heff, hj, owner_lt hlt]
  have := flush_shows g3 (effNo_lt (Nat.lt_add_right _ hlt) hsp) (by
    unfold Alive; rw [q1, q2, owner_lt hlt]
    exact ⟨hs, by show w.cnt < _; rw [c3]; exact Nat.lt_succ_self _, hjl⟩)
  rw [hp] at this
  exact this

/-- **`render` creates an instance** (source.interface.default-export): on the server, `render` of the
    component of `c` evaluates its instance script for a new instance and then outputs each expression of
    its template, in order. -/
theorem render_creates {w : World} (h : Good R w) (hs : R.p.server = true) {c : Nat}
    (hc : R.insts[w.cnt]? = some c) (hC : (R.p.comp c).isSome) (s : Scope) (e : Expr)
    (he : now R w (R.evalE s [] e) = .comp c) :
    let w' := perform R w (.render s e)
    w'.cnt = w.cnt + 1 ∧ R.modOf w.cnt = c ∧ ∃ L, itemsOf (.inst w.cnt) L = List.range (R.p.instItems c).length ∧
      w'.tr = w.tr ++ L ++ (List.range (nTexts R.p c)).map (fun j =>
        .out (effNo R w.cnt j) (now R w' (R.prog (effNo R w.cnt j)))) := by
  have hmod : R.modOf w.cnt = c := by
    unfold Run.modOf; rw [List.getD_eq_getElem?_getD, hc]; rfl
  obtain ⟨g0, -⟩ := h.evalStep (R.evalE s [] e)
  have hw : perform R w (.render s e) = instantiate R c (w.eval R (R.evalE s [] e)).1 := by
    unfold perform
    dsimp only
    rw [eval_val h.calm, he]
    dsimp only
    rw [ite_eq_left (by rw [hs, Bool.true_and]; exact canCreate_iff.mpr ⟨hc, hC⟩)]
  dsimp only
  rw [hw]
  obtain ⟨-, -, c1, L, h1, h2⟩ := instantiate_spec (w := (w.eval R (R.evalE s [] e)).1) g0 hc
  refine ⟨c1, hmod, L, ?_, by rw [h1, ite_eq_left hs]; rfl⟩
  rw [← hmod]; exact h2

/-! ## The named exports (source.interface.named-exports, source.module.evaluation) -/

/-- **The named exports are exactly those of the module script** (source.interface.named-exports, and for a
    Svelte module source.module.evaluation): the names of the namespace object of module `m` are the names
    with one binding that the statements of its script export (`Exports`), and `default` for a component;
    the property `x` has the current value of this binding (a live binding), and so has a name that
    another module imports. -/
theorem named_exports (hu : R.p.Unique) (m : Nat) (x : String) :
    (x ∈ nsKeys R.p m ↔ ∃ b, ∀ b', Exports R.p m x b' ↔ b' = b) ∧
    ∀ b, (∀ b', Exports R.p m x b' ↔ b' = b) → ∀ w : World,
      (∀ s loc e, now R w (R.evalE s loc e) = .ns m → now R w (R.evalE s loc (.mem e x)) = cur R w b) ∧
      ∀ m' y, locate y (R.p.items m') 0 = none → importIn (R.p.allItems m') y = some (m, some x) →
        now R w (R.evalE (.mod m') [] (.var y)) = cur R w b := by
  refine ⟨?_, fun b hb w => ⟨fun s loc e he => ?_, fun m' y hl hi => now_var rfl (import_denotes hu hl hi hb)⟩⟩
  · rw [mem_nsKeys]
    exact ⟨fun ⟨b, h⟩ => ⟨b, (nsBnd_iff hu).mp h⟩, fun ⟨b, h⟩ => ⟨b, (nsBnd_iff hu).mpr h⟩⟩
  · rw [now_mem, he]
    unfold Run.readMem
    dsimp only
    rw [(nsBnd_iff hu).mpr hb]; rfl

/-- **A component without a module script has no named exports** (source.interface.named-exports). -/
theorem no_named_exports {P : Program} (hu : P.Unique) {c : Nat} (hc : (P.comp c).isSome)
    (hi : P.items c = []) (x : String) : x ∈ nsKeys P c ↔ x = "default" := by
  rw [mem_nsKeys]
  refine ⟨fun ⟨b, h⟩ => ?_, fun h => ⟨_, by rw [h]; exact (default_is_component hu hc).2⟩⟩
  have := ((nsBnd_iff hu).mp h b).mpr rfl
  cases this <;> first | rfl | (rename_i h' _ _ _; rw [hi] at h'; cases h') |
    (rename_i h' _ _; rw [hi] at h'; cases h') | (rename_i h' _; rw [hi] at h'; cases h') |
    (rename_i h'; rw [hi] at h'; cases h')

/-! ## The instance exports object (sec-component-instance-exports) -/

/-- InstanceExports of the component of `m` has no name twice: an early error (sec-script-exports-early-errors). -/
def UniqueInst (P : Program) (m : Nat) : Prop := ((instanceExports P m).map (·.1)).Nodup

theorem lookup_mem {β : Type} {n : String} {v : β} : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup →
    (n, v) ∈ l → l.lookup n = some v
  | [], _, h => by cases h
  | (k, u) :: l, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have : n ≠ k := fun e => h1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      rw [show (n == k) = false by simpa using this]
      exact lookup_mem h2 h

/-- The property for the pair (*n*, *b*) of InstanceExports (sec-component-instance-exports). -/
theorem exportBnd_of_mem {i : Nat} (hu : UniqueInst R.p (R.modOf i)) {n l : String} {sp : Bool}
    (h : (n, l, sp) ∈ instanceExports R.p (R.modOf i)) :
    R.exportBnd i n = (R.bnd (.inst i) l).map (·, sp) := by
  unfold Run.exportBnd; rw [lookup_mem hu h]

theorem exp_read {w : World} {s : Scope} {loc : List (String × Val)} {o : Expr} {i : Nat} {n : String}
    {b : Bnd} {sp : Bool} (ho : now R w (R.evalE s loc o) = .exp i) (hb : R.exportBnd i n = some (b, sp)) :
    now R w (R.evalE s loc (.mem o n)) = cur R w b := by
  rw [now_mem, ho]
  unfold Run.readMem
  dsimp only
  rw [hb]; rfl

/-- **source.interface.instance-export-value**: a read `o.n` in any script, function or event handler, when
    `o` has as its value the instance exports object of instance `i`, returns the current value of the
    binding that the instance script exports as `n`. `cur_var`, `cur_derived` and `assign_cur` say what
    the current value is. -/
theorem export_value {w : World} (h : Good R w) {i : Nat} (hu : UniqueInst R.p (R.modOf i))
    {n l : String} {sp : Bool} {b : Bnd} (hm : (n, l, sp) ∈ instanceExports R.p (R.modOf i))
    (hb : R.bnd (.inst i) l = some b) (s : Scope) (loc : List (String × Val)) (o : Expr)
    (ho : now R w (R.evalE s loc o) = .exp i) :
    (w.eval R (R.evalE s loc (.mem o n))).2 = cur R w b := by
  rw [eval_val h.calm]
  exact exp_read ho (by rw [exportBnd_of_mem hu hm, hb]; rfl)

/-- The signal of a state or derived binding. -/
def sigOf (R : Run) (b : Bnd) : Option Sig := match R.read b with
  | .read s _ => some s
  | _ => none

theorem read_sig {b : Bnd} {sg : Sig} (h : sigOf R b = some sg) : R.read b = .read sg .pure := by
  unfold sigOf Run.read at h
  unfold Run.read
  cases b with
  | comp m => cases h
  | ns m => cases h
  | var s x =>
    dsimp only at h ⊢
    generalize locate x (R.items s) 0 = o at h ⊢
    rcases o with _ | ⟨k, ⟨c, r⟩ | _⟩
    · cases h
    · cases r <;> cases h <;> rfl
    · cases h

/-- **Reading an exported state or derived creates a dependency**
    (source.interface.instance-export-value): when the template or an effect of any component has the
    expression `o.n`, the binding behind `n` is a state or a derived, and scripts then change its value,
    the next flush runs the effect, which outputs the new value. -/
theorem export_tracked {w w2 : World} (h : Good R w) {e : Nat} (he : e < R.graph.nEff) (ha : Alive R w e)
    {s : Scope} {o : Expr} {n : String} (hp : R.prog e = R.evalE s [] (.mem o n)) {i : Nat} {b : Bnd}
    {sp : Bool} {sg : Sig} (hb : R.exportBnd i n = some (b, sp)) (hsg : sigOf R b = some sg)
    (ho : ∀ u, (R.evalE s [] o).run (trueVal R.graph (flush R w).st.src) u = .exp i)
    (h2 : Steps R (Asg R) (flush R w) w2) (ho2 : now R w2 (R.evalE s [] o) = .exp i)
    (hv : cur R w2 b ≠ cur R (flush R w) b) :
    ∃ A B, (flush R w2).tr = w2.tr ++ A ++ .out e (cur R w2 b) :: B ∧
      (flush R w2).shown e = some (cur R w2 b) := by
  have hr := read_sig hsg
  have := tracked h he ha (s := sg) (fun u => by
    rw [hp, Run.evalE, reads_bind, ho u]
    unfold Run.readMem
    dsimp only
    rw [hb]
    dsimp only
    rw [hr]; simp [RP.reads]) h2 (by
      unfold cur now at hv; rw [hr] at hv; exact hv)
  rw [hp, exp_read ho2 hb] at this
  exact this

/-- **source.interface.instance-export-functions**, functions: the property `n` that exports the function
    `f` of the instance script is the function of this instance, and a call `dst = o.n(args)` from any
    scope runs the body of `f` in the scope of this instance. -/
theorem export_function {w : World} (h : Good R w) {i : Nat} (hu : UniqueInst R.p (R.modOf i))
    {n f : String} {sp : Bool} (hm : (n, f, sp) ∈ instanceExports R.p (R.modOf i)) {k : Nat}
    (hf : locate f (R.items (.inst i)) 0 = some (k, .fn)) (s : Scope) (o : Expr)
    (ho : now R w (R.evalE s [] o) = .exp i) (dst : Option String) (args : List Init) :
    now R w (R.evalE s [] (.mem o n)) = .fn (.inst i) f ∧
    let q := buildArgs R s args (w.eval R (R.evalE s [] (.mem o n))).1
    let c := callFn R (.inst i) f q.2 q.1
    runStmt R s (.call dst (.mem o n) args) w =
      match dst with | some x => assign R (R.bnd s x) c.2 c.1 | none => c.1 := by
  have hb : R.bnd (.inst i) f = some (.var (.inst i) f) := by unfold Run.bnd; dsimp only; rw [hf]
  have hv : now R w (R.evalE s [] (.mem o n)) = .fn (.inst i) f := by
    rw [exp_read ho (b := .var (.inst i) f) (sp := sp) (by rw [exportBnd_of_mem hu hm, hb]; rfl), cur_fn hf]
  refine ⟨hv, ?_⟩
  show runStmt R s (.call dst (.mem o n) args) w = _
  unfold runStmt
  dsimp only
  rw [eval_val h.calm, hv]
  cases dst <;> rfl

/-- What the names of the scope of an instance denote is of this instance or of a module. -/
theorem bnd_own (hu : R.p.Unique) {i j : Nat} {x y : String} (h : R.bnd (.inst i) x = some (.var (.inst j) y)) :
    j = i := by
  unfold Run.bnd at h
  dsimp only at h
  split at h
  · cases h; rfl
  · unfold modBnd at h
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i b hr
          have := ((resolve_found hu).mp hr b).mpr rfl
          cases h
          exact absurd rfl (exports_scope this j y)
        · cases h
      · cases h
      · cases h

/-- **A function of an instance acts on its own instance** (source.interface.instance-export-functions): a
    call of a function of instance `i`, whose body assigns to variables, changes no variable of another
    instance, whatever the names in the body are. -/
theorem function_own_instance (hu : R.p.Unique) (w : World) (i j : Nat) (hij : j ≠ i) (f : String)
    (args : List Val)
    (hb : ∀ ps body ret, funcAt (R.items (.inst i)) f = some (ps, body, ret) → ∀ a ∈ body, a.varsOnly = true)
    {k : Nat} (hk : k < (R.items (.inst j)).length) :
    (callFn R (.inst i) f args w).1.st.src.val (R.cell (.inst j) k) = w.st.src.val (R.cell (.inst j) k) := by
  refine (callFn_own (.inst i) f args w hb).only _ fun hc => ?_
  rcases hc with ⟨n, e⟩ | ⟨x, s', x', k', r, h1, h2, e⟩
  · exact cell_prop R _ _ _ e
  · obtain ⟨rfl, -⟩ := cell_inj R (Nat.lt_trans hk (items_lt R _))
      (Nat.lt_trans (locate_lt h2) (items_lt R _)) e
    exact hij (bnd_own hu h1)

/-- **source.interface.instance-export-functions**, constants: when the instance `i` is created, its
    `const` variable at position `k`, with the initializer `v`, gets the value of `v` at the evaluation of
    the declaration (with `$state(v)`, the state proxy of this value if it is an object), and after any
    later operations the property `n` that exports it has this value. A constant state that an export
    specifier exports can be set through the exports object, so it is excluded
    (`export_assign_updates`). -/
theorem export_const {w : World} (h : Good R w) {c : Nat} (hc : R.insts[w.cnt]? = some c)
    (hu : UniqueInst R.p (R.modOf w.cnt)) {n x : String} {sp ex : Bool} {k : Nat} {r : Rune} {v : Init}
    (hr : r ≠ .derived) (hx : r = .none ∨ ¬ Exposed R (.inst w.cnt) x)
    (hm : (n, x, sp) ∈ instanceExports R.p (R.modOf w.cnt))
    (hl : locate x (R.items (.inst w.cnt)) 0 = some (k, .var true r))
    (hi : (R.items (.inst w.cnt))[k]? = some (.decl true r x v ex)) (ops : List Op)
    (s : Scope) (loc : List (String × Val)) (o : Expr)
    (ho : now R (ops.foldl (perform R) (instantiate R c w)) (R.evalE s loc o) = .exp w.cnt) :
    now R (ops.foldl (perform R) (instantiate R c w)) (R.evalE s loc (.mem o n)) =
      let q := build R (.inst w.cnt) [] v ((runItems R (.inst w.cnt) 0 ((R.items (.inst w.cnt)).take k)
        { w with cnt := w.cnt + 1 }).emit (.item (.inst w.cnt) k))
      (store R r q.2 q.1).2 := by
  have hmod : R.modOf w.cnt = c := by
    unfold Run.modOf; rw [List.getD_eq_getElem?_getD, hc]; rfl
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hb : R.bnd (.inst w.cnt) x = some (.var (.inst w.cnt) x) := by unfold Run.bnd; dsimp only; rw [hl]
  have hna : ¬ Asg R (R.cell (.inst w.cnt) k) := not_asg hi (by simp [Item.declares])
    (fun x' r' h1 h2 => by
      simp only [Item.declares, Option.some.injEq, Prod.mk.injEq, DK.var.injEq, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact hx.resolve_left (by rcases h2 with rfl | rfl <;> simp))
  obtain ⟨g1, -, c1, -⟩ := instantiate_spec h hc
  obtain ⟨-, l2⟩ := good_ops ops g1
  rw [exp_read ho (b := .var (.inst w.cnt) x) (sp := sp) (by rw [exportBnd_of_mem hu hm, hb]; rfl),
    cur_var hl hr, l2.only _ hna
      (fun m k' _ hk' e => by
        have := (cell_inj R (Nat.lt_trans hlt (items_lt R _))
          (Nat.lt_trans hk' (items_lt R (.mod m))) e).1
        cases this)
      (fun j k' hj hk' e => by
        have := (cell_inj R (Nat.lt_trans hlt (items_lt R _)) (Nat.lt_trans hk' (items_lt R _)) e).1
        cases this
        rw [c1] at hj; omega)]
  have hsplit : R.items (.inst w.cnt) =
      (R.items (.inst w.cnt)).take k ++ .decl true r x v ex :: (R.items (.inst w.cnt)).drop (k + 1) := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
    rw [← h2, List.getElem_cons_drop, List.take_append_drop]
  have hrun : (instantiate R c w).st.src = (runItems R (.inst w.cnt) 0 (R.items (.inst w.cnt))
      { w with cnt := w.cnt + 1 }).st.src := by
    have hk := (runItems_spec (R := R) (.inst w.cnt) (R.p.instItems c) 0 { w with cnt := w.cnt + 1 }).gets.keep
      h.calm
    have hit : R.p.instItems c = R.items (.inst w.cnt) := by
      show _ = R.p.instItems (R.modOf w.cnt); rw [hmod]
    rw [← hit]
    unfold instantiate
    dsimp only
    split
    · exact (outs_spec (R := R) (effNo R w.cnt) (List.range (nTexts R.p c)) _ hk.1).2.2.2.2.1
    · dsimp only
      have : ∀ (l : List Nat) (st : St Val), (l.foldl
          (fun st j => SvelteReactivity.createTop R.graph (w.cnt * R.p.span + j) st) st).src = st.src := by
        intro l
        induction l with
        | nil => intro st; rfl
        | cons a l ih =>
          intro st
          rw [List.foldl_cons, ih]
          unfold SvelteReactivity.createTop
          split <;> rfl
      exact this _ _
  rw [hrun]
  have hlen : ((R.items (.inst w.cnt)).take k).length = k := by rw [List.length_take]; omega
  conv => lhs; rw [hsplit, runItems_append, hlen, Nat.zero_add]
  have hs := runItems_spec (R := R) (.inst w.cnt) ((R.items (.inst w.cnt)).drop (k + 1)) (k + 1)
    (runItem R (.inst w.cnt) k (.decl true r x v ex)
      (runItems R (.inst w.cnt) 0 ((R.items (.inst w.cnt)).take k) { w with cnt := w.cnt + 1 }))
  show (runItems R (.inst w.cnt) (k + 1) _ _).st.src.val _ = _
  rw [hs.only _ hna (fun j h1 h2 e => by
    have := (cell_inj R (Nat.lt_trans hlt (items_lt R _)) (Nat.lt_trans (by
      rw [List.length_drop] at h2; omega) (items_lt R (.inst w.cnt))) e).2
    omega)]
  unfold runItem
  dsimp only
  rw [ite_eq_right hr, put_val, SvelteReactivity.fset_same]

/-- A name that a script declares denotes this variable. -/
theorem ownBnd_bnd {i : Nat} {l : String} {b : Bnd} (h : R.ownBnd i l = some b) : R.bnd (.inst i) l = some b := by
  unfold Run.ownBnd at h
  unfold Run.bnd
  dsimp only
  split at h
  · exact h
  · unfold modBnd
    split at h
    · exact h
    · cases h

/-- **source.interface.instance-export-assign-state**: the assignment `o.n = v` in any scope, when `o` has as
    its value the instance exports object of instance `i` and an export specifier exports as `n` the state
    `l` that the instance script or the module script declares with `let`, does what the assignment
    `l = p` does in the instance script, `p` being a name for the value of `v`. For a state declared with
    `const`, to which a script cannot assign, `export_assign_updates` says what happens. -/
theorem export_assign {w : World} (h : Good R w) {i : Nat} (hu : UniqueInst R.p (R.modOf i))
    {n l : String} {b : Bnd} (hm : (n, l, true) ∈ instanceExports R.p (R.modOf i))
    (hb : R.ownBnd i l = some b) (hst : isState R b = true)
    (hlet : ∀ s' y k c r, b = .var s' y → locate y (R.items s') 0 = some (k, .var c r) → c = false)
    (s : Scope) (loc : List (String × Val)) (o : Expr) (ho : now R w (R.evalE s loc o) = .exp i) (v : Init) (p : String) :
    let q := build R s loc v (w.eval R (R.evalE s loc o)).1
    runAct R s loc (.setMem o n v) w = runAct R (.inst i) [(p, q.2)] (.set l (.e (.var p))) q.1 := by
  dsimp only
  rw [runAct_set]
  have hbd : ∀ (V : Val) (w1 : World), build R (.inst i) [(p, V)] (.e (.var p)) w1 = (w1, V) := by
    intro V w1
    unfold build World.eval Run.evalE
    simp [List.lookup, getAll]
  rw [hbd]
  unfold runAct
  dsimp only
  rw [eval_val h.calm, ho]
  unfold setMember setExport
  dsimp only
  rw [lookup_mem hu hm]
  dsimp only
  rw [hb]
  dsimp only
  rw [ite_eq_left hst, ownBnd_bnd hb]
  cases b with
  | comp m => cases hst
  | ns m => cases hst
  | var s' y =>
    obtain ⟨k, c, r, hl, hr⟩ := isState_locate hst
    cases hlet _ _ _ _ _ rfl hl
    exact setState_assign hl (by rcases hr with rfl | rfl <;> simp) _ _

/-- **The state is set and the instance updates** (source.interface.instance-export-assign-state): after
    `o.n = v` the state, declared with `let` or `const`, has the value of `v`, for `$state` with a state
    proxy in the place of each object at every depth; and after the next flush every effect, of this instance or of another component,
    whose expression reads signals only shows the value for the new state. -/
theorem export_assign_updates {w : World} (h : Good R w) {i : Nat} (hu : UniqueInst R.p (R.modOf i))
    {n l : String} {s' : Scope} {y : String} {k : Nat} {c : Bool} {r : Rune}
    (hm : (n, l, true) ∈ instanceExports R.p (R.modOf i))
    (hb : R.ownBnd i l = some (.var s' y))
    (hl : locate y (R.items s') 0 = some (k, .var c r)) (hr : r = .state ∨ r = .raw)
    (s : Scope) (loc : List (String × Val)) (o : Expr) (ho : now R w (R.evalE s loc o) = .exp i) (v : Init) :
    let V := (build R s loc v (w.eval R (R.evalE s loc o)).1).2
    let w1 := runAct R s loc (.setMem o n v) w
    Good R w1 ∧ Stored w1.st.src.val r V (cur R w1 (.var s' y)) ∧
      cur R (flush R w1) (.var s' y) = cur R w1 (.var s' y) ∧
      ∀ e, e < R.graph.nEff → Alive R w1 e → SignalsOnly R (flush R w1) (R.prog e) →
        (flush R w1).shown e = some (now R (flush R w1) (R.prog e)) := by
  dsimp only
  have hst : isState R (.var s' y) = true := by
    unfold isState; dsimp only; rw [hl]; rcases hr with rfl | rfl <;> rfl
  have hnd : r ≠ .derived := by rcases hr with rfl | rfl <;> simp
  have hstep : runAct R s loc (.setMem o n v) w = setState R (.var s' y)
      (build R s loc v (w.eval R (R.evalE s loc o)).1).2 (build R s loc v (w.eval R (R.evalE s loc o)).1).1 := by
    unfold runAct
    dsimp only
    rw [eval_val h.calm, ho]
    unfold setMember setExport
    dsimp only
    rw [lookup_mem hu hm]
    dsimp only
    rw [hb]
    dsimp only
    rw [ite_eq_left hst]
  have g := h.steps (runAct_steps s loc (.setMem o n v) w)
  refine ⟨g, ?_, ?_, fun e he ha hs => (flush_shows g he ha).2 hs⟩
  · rw [hstep]; exact setState_cur _ hl hr
  · obtain ⟨_, _, -, -, -, d2, -, d4, -⟩ := flush_spec g
    rw [cur_var hl hnd, cur_var hl hnd, d4, d2]

/-- **source.interface.instance-export-module-binding**: when an export specifier of the instance script
    names `l`, which the instance script does not declare, the property `n` of every instance reads the
    current value of the binding `l` of the module scope: the variable of the module script, or an
    import. An assignment of the module script to this variable is seen by the next read. -/
theorem export_module_binding {w : World} (h : Good R w) {i : Nat} (hu : UniqueInst R.p (R.modOf i))
    {n l : String} (hm : (n, l, true) ∈ instanceExports R.p (R.modOf i))
    (hd : locate l (R.items (.inst i)) 0 = none) {b : Bnd} (hb : R.bnd (.mod (R.modOf i)) l = some b)
    (s : Scope) (loc : List (String × Val)) (o : Expr) (ho : now R w (R.evalE s loc o) = .exp i) :
    (w.eval R (R.evalE s loc (.mem o n))).2 = cur R w b ∧
    ∀ (k : Nat) (V : Val) (loc' : List (String × Val)) (p : String),
      locate l (R.p.items (R.modOf i)) 0 = some (k, .var false .none) → loc'.lookup p = some V →
      let w1 := runAct R (.mod (R.modOf i)) loc' (.set l (.e (.var p))) w
      now R w1 (R.evalE s loc o) = .exp i → now R w1 (R.evalE s loc (.mem o n)) = V := by
  have hbi : R.bnd (.inst i) l = some b := by
    rw [← hb]; show (match locate l (R.items (.inst i)) 0 with | some _ => _ | none => _) = _
    rw [hd]; rfl
  refine ⟨export_value h hu hm hbi s loc o ho, fun k V loc' p hl hV => ?_⟩
  dsimp only
  intro ho'
  have hbm : R.bnd (.mod (R.modOf i)) l = some (.var (.mod (R.modOf i)) l) := by
    show modBnd _ _ _ = _; unfold modBnd; rw [hl]
  rw [hbm] at hb; cases hb
  rw [exp_read ho' (by rw [exportBnd_of_mem hu hm, hbi]; rfl), runAct_set, hbm]
  have hbd : build R (.mod (R.modOf i)) loc' (.e (.var p)) w = (w, V) := by
    unfold build World.eval Run.evalE
    rw [hV]; rfl
  rw [hbd]
  exact assign_cur (R := R) (r := .none) V hl (by simp)

/-- What a statement of the instance script exports (sec-instanceexports). -/
theorem mem_instanceExports {P : Program} {m : Nat} {n : String} :
    n ∈ (instanceExports P m).map (·.1) ↔ ∃ it ∈ P.instItems m,
      (∃ r v, it = .decl true r n v true) ∨ (∃ ps b r, it = .func n ps b r true) ∨
      ∃ specs l, it = .exportList specs ∧ (l, n) ∈ specs := by
  unfold instanceExports
  simp only [List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨n', l, sp⟩, ⟨it, hi, h⟩, rfl⟩
    refine ⟨it, hi, ?_⟩
    cases it with
    | decl c r x v e =>
      cases c <;> cases e <;> simp [Item.instExports] at h
      obtain ⟨rfl, -, -⟩ := h; exact .inl ⟨r, v, rfl⟩
    | func f ps b r e =>
      cases e <;> simp [Item.instExports] at h
      obtain ⟨rfl, -, -⟩ := h; exact .inr (.inl ⟨ps, b, r, rfl⟩)
    | exportList specs =>
      obtain ⟨⟨l', n2⟩, hs, h⟩ := List.mem_map.mp h
      cases h; exact .inr (.inr ⟨specs, _, rfl, hs⟩)
    | _ => cases h
  · rintro ⟨it, hi, ⟨r, v, rfl⟩ | ⟨ps, b, r, rfl⟩ | ⟨specs, l, rfl, hs⟩⟩
    · exact ⟨(n, n, false), ⟨_, hi, by simp [Item.instExports]⟩, rfl⟩
    · exact ⟨(n, n, false), ⟨_, hi, by simp [Item.instExports]⟩, rfl⟩
    · exact ⟨(n, l, true), ⟨_, hi, List.mem_map.mpr ⟨_, hs, rfl⟩⟩, rfl⟩

/-- **source.interface.module-exports-not-instance**: the instance exports object has a property `n` only if
    a statement of the instance script exports `n`; an export of the module script with another name is no
    property: it reads as undefined, and an assignment to it does nothing. The properties are the same
    whatever the module script is. -/
theorem module_exports_not_instance {i : Nat} {n : String}
    (hn : ∀ it ∈ R.p.instItems (R.modOf i), (∀ r v, it ≠ .decl true r n v true) ∧
      (∀ ps b r, it ≠ .func n ps b r true) ∧ ∀ specs l, it = .exportList specs → (l, n) ∉ specs) :
    R.exportBnd i n = none ∧
    (∀ (w : World) (s : Scope) (loc : List (String × Val)) (o : Expr),
      now R w (R.evalE s loc o) = .exp i → now R w (R.evalE s loc (.mem o n)) = .undef) ∧
    (∀ (w : World) (v : Val), setMember R (.exp i) n v w = w) ∧
    ∀ (P' : Program), P'.comp (R.modOf i) = R.p.comp (R.modOf i) →
      n ∉ (instanceExports P' (R.modOf i)).map (·.1) := by
  have hno : n ∉ (instanceExports R.p (R.modOf i)).map (·.1) := by
    rw [mem_instanceExports]
    rintro ⟨it, hi, ⟨r, v, h⟩ | ⟨ps, b, r, h⟩ | ⟨specs, l, h, hs⟩⟩
    · exact (hn it hi).1 r v h
    · exact (hn it hi).2.1 ps b r h
    · exact (hn it hi).2.2 specs l h hs
  have hlk : (instanceExports R.p (R.modOf i)).lookup n = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    simp only [bne_iff_ne]
    first
      | exact fun e => hno (List.mem_map.mpr ⟨p, hp, e.symm⟩)
      | exact fun e => hno (List.mem_map.mpr ⟨p, hp, e⟩)
  have hb : R.exportBnd i n = none := by unfold Run.exportBnd; rw [hlk]
  refine ⟨hb, fun w s loc o ho => ?_, fun w v => ?_, fun P' hP => ?_⟩
  · rw [now_mem, ho]
    unfold Run.readMem
    dsimp only
    rw [hb]; rfl
  · unfold setMember setExport
    dsimp only
    rw [hlk]
  · unfold instanceExports Program.instItems at hno ⊢
    rw [hP]; exact hno

/-! ## State shared by the importers (source.module.state-sharing) -/

/-- No instance exports a variable of a module that is no component. -/
theorem not_exposed {m : Nat} (hc : R.p.comp m = none) (y : String) : ¬ Exposed R (.mod m) y := by
  rintro ⟨i, n, l, hm, hb⟩
  unfold Run.ownBnd at hb
  split at hb
  · cases hb
  · split at hb
    · cases hb
      unfold instanceExports Program.instItems at hm
      rw [hc] at hm; cases hm
    · cases hb

/-- **One source for every importer** (source.module.state-sharing): the names that two modules (or the
    instances of two components) import from the same export of module `m` denote the same variable, and
    once `m` has been evaluated a constant of `m`, such as an exported `$state` object, has the same value
    after any operations (`not_exposed`: the hypothesis `hx'` holds for every Svelte module). -/
theorem module_state_single (hu : R.p.Unique) {m : Nat} {x y : String} {k : Nat} {r : Rune} {v : Init}
    {ex : Bool} (hx : ∀ b, Exports R.p m x b ↔ b = .var (.mod m) y)
    (hl : locate y (R.p.items m) 0 = some (k, .var true r)) (hr : r ≠ .derived)
    (hx' : r = .none ∨ ¬ Exposed R (.mod m) y)
    (hi : (R.p.items m)[k]? = some (.decl true r y v ex)) :
    (∀ m' z, locate z (R.p.items m') 0 = none → importIn (R.p.allItems m') z = some (m, some x) →
      R.bnd (.mod m') z = some (.var (.mod m) y)) ∧
    ∀ {w : World} (_ : Good R w), m ∈ w.evald → ∀ ops : List Op,
      cur R (ops.foldl (perform R) w) (.var (.mod m) y) = cur R w (.var (.mod m) y) := by
  refine ⟨fun m' z h1 h2 => import_denotes hu h1 h2 hx, fun {w} g hm ops => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hl' : locate y (R.items (.mod m)) 0 = some (k, .var true r) := hl
  rw [cur_var hl' hr, cur_var hl' hr]
  refine (good_ops ops g).2.only _ (not_asg (s := .mod m) hi (by simp [Item.declares])
    (fun x' r' h1 h2 => by
      simp only [Item.declares, Option.some.injEq, Prod.mk.injEq, DK.var.injEq, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact hx'.resolve_left (by rcases h2 with rfl | rfl <;> simp))) (fun m' k' hm' hk' e => ?_)
    (fun j k' _ hk' e => ?_)
  · have := (cell_inj R (Nat.lt_trans hlt (items_lt R (.mod m))) (Nat.lt_trans hk' (items_lt R (.mod m'))) e).1
    cases this; exact hm' hm
  · have := (cell_inj R (Nat.lt_trans hlt (items_lt R (.mod m))) (Nat.lt_trans hk' (items_lt R _)) e).1
    cases this

/-- **A write to a property of a state proxy** (sec-stateproxyset): any scope performs `o.k = v`, where `o`
    has as its value a state proxy with the property `k`. After the next flush the property has the value
    `p` of `v` (a state proxy if it is an object) for every expression, of every scope, whose value is the
    same proxy, every effect that reads the property through such an expression shows `p`, and no variable
    was changed. -/
theorem proxy_write {w : World} (h : Good R w) {id : Nat} {ps : List (String × Nat)} {k : String} {c : Nat}
    (hk : ps.lookup k = some c) (s : Scope) (loc : List (String × Val)) (o : Expr)
    (ho : now R w (R.evalE s loc o) = .prx id ps) (v : Init) :
    let V := (build R s loc v (w.eval R (R.evalE s loc o)).1).2
    let w' := flush R (runAct R s loc (.setMem o k v) w)
    ∃ p, (V.isObj = false → p = V) ∧ (V.isObj = true → ∃ id' qs, p = .prx id' qs) ∧
      (∀ s2 loc2 o2, now R w' (R.evalE s2 loc2 o2) = .prx id ps → now R w' (R.evalE s2 loc2 (.mem o2 k)) = p) ∧
      (∀ e s2 o2, e < R.graph.nEff → Alive R w e → R.prog e = R.evalE s2 [] (.mem o2 k) →
        (∀ u, (R.evalE s2 [] o2).run (trueVal R.graph w'.st.src) u = .prx id ps) → w'.shown e = some p) ∧
      ∀ s2 i, w'.st.src.val (R.cell s2 i) = w.st.src.val (R.cell s2 i) := by
  have hst := runAct_steps (R := R) s loc (.setMem o k v) w
  have g := h.steps hst
  have hbs := build_steps (R := R) (A := Asg R) s loc v (w.eval R (R.evalE s loc o)).1
  have hes := eval_steps (R := R) (A := Asg R) (R.evalE s loc o) w
  have hw1 : runAct R s loc (.setMem o k v) w =
      (proxify R (build R s loc v (w.eval R (R.evalE s loc o)).1).2
        (build R s loc v (w.eval R (R.evalE s loc o)).1).1).1.put R (propCell c)
      (proxify R (build R s loc v (w.eval R (R.evalE s loc o)).1).2
        (build R s loc v (w.eval R (R.evalE s loc o)).1).1).2 := by
    unfold runAct
    dsimp only
    rw [eval_val h.calm, ho]
    unfold setMember
    dsimp only
    rw [hk]
  dsimp only
  have hsrc : (build R s loc v (w.eval R (R.evalE s loc o)).1).1.st.src = w.st.src := hbs.2.trans hes.2.1
  have hal : ∀ e, Alive R w e → Alive R (runAct R s loc (.setMem o k v) w) e := by
    intro e ha; exact (Alive.of_eq hst.cnt hst.evald e).mpr ha
  generalize build R s loc v (w.eval R (R.evalE s loc o)).1 = q at hw1 hsrc ⊢
  generalize runAct R s loc (.setMem o k v) w = w1 at g hw1 hal ⊢
  obtain ⟨_, _, -, -, -, d2, -, d4, -⟩ := flush_spec g
  have hval : ∀ a, (flush R w1).st.src.val a =
      SvelteReactivity.fset (proxify R q.2 q.1).1.st.src.val (propCell c) (proxify R q.2 q.1).2 a := by
    intro a; rw [d4, d2, hw1, put_val]
  have hrun : ∀ s2 loc2 o2 u, (R.evalE s2 loc2 o2).run (trueVal R.graph (flush R w1).st.src) u = .prx id ps →
      (R.evalE s2 loc2 (.mem o2 k)).run (trueVal R.graph (flush R w1).st.src) u = (proxify R q.2 q.1).2 := by
    intro s2 loc2 o2 u hz
    rw [Run.evalE, RP.run_bind, hz]
    unfold Run.readMem
    dsimp only
    rw [hk]
    show (flush R w1).st.src.val (propCell c) = _
    rw [hval, SvelteReactivity.fset_same]
  refine ⟨(proxify R q.2 q.1).2, fun ho => by rw [proxify_prim ho], fun ho => ?_,
    fun s2 loc2 o2 hz => hrun s2 loc2 o2 _ hz, fun e s2 o2 he ha hpr hz => ?_, fun s2 i => ?_⟩
  · revert ho
    generalize q.2 = V
    cases V with
    | obj a l => exact fun _ => ⟨_, _, by unfold proxify; rfl⟩
    | _ => exact fun ho => by cases ho
  · have hall := fun u => hrun s2 [] o2 u (hz u)
    rw [(flush_shows g he (hal e ha)).2 (fun u => by rw [hpr, hall u]; exact (hall _).symm), hpr]
    exact congrArg some (hall _)
  · rw [hval, SvelteReactivity.fset_ne _ _ (cell_prop R s2 i c),
      (proxify_steps q.2 q.1).only _ (fun ⟨n, _, e⟩ => cell_prop R s2 i n e), hsrc]

/-- **A write through one importer is observed by every other** (source.module.state-sharing): `b` is an
    exported `$state` variable of a module, whose value is a state proxy with the property `k`. A script of
    any scope `s` that calls it `x` performs `x.k = v`. After the next flush `b` has the same proxy, and
    every effect of every instance and of every module with the expression `z.k`, where `z` denotes `b` in
    its scope, shows the new value of the property. `proxy_write` says the same of the objects inside it. -/
theorem module_state_shared {w : World} (h : Good R w) {m : Nat} {y : String} {ky : Nat} {cst : Bool}
    (hl : locate y (R.p.items m) 0 = some (ky, .var cst .state)) {id : Nat} {ps : List (String × Nat)}
    {k : String} {c : Nat} (hb : cur R w (.var (.mod m) y) = .prx id ps) (hk : ps.lookup k = some c)
    (s : Scope) (loc : List (String × Val)) (x : String) (hx : R.bnd s x = some (.var (.mod m) y))
    (hloc : loc.lookup x = none) (v : Init) :
    let V := (build R s loc v (w.eval R (R.evalE s loc (.var x))).1).2
    let w' := flush R (runAct R s loc (.setMem (.var x) k v) w)
    cur R w' (.var (.mod m) y) = .prx id ps ∧
    ∃ p, (V.isObj = false → p = V) ∧ (V.isObj = true → ∃ id' qs, p = .prx id' qs) ∧
      (∀ s2 loc2 z, R.bnd s2 z = some (.var (.mod m) y) → loc2.lookup z = none →
        now R w' (R.evalE s2 loc2 (.mem (.var z) k)) = p) ∧
      ∀ s3 e z, e < R.graph.nEff → Alive R w e → R.prog e = R.evalE s3 [] (.mem (.var z) k) →
        R.bnd s3 z = some (.var (.mod m) y) → w'.shown e = some p := by
  have hl' : locate y (R.items (.mod m)) 0 = some (ky, .var cst .state) := hl
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := proxy_write h hk s loc (.var x) (by rw [now_var hloc hx, hb]) v
  have hc : (flush R (runAct R s loc (.setMem (.var x) k v) w)).st.src.val (R.cell (.mod m) ky) =
      .prx id ps := by rw [h5, ← cur_var hl' (by simp)]; exact hb
  have hrun : ∀ s2 loc2 z, R.bnd s2 z = some (.var (.mod m) y) → loc2.lookup z = none → ∀ u,
      (R.evalE s2 loc2 (.var z)).run (trueVal R.graph
        (flush R (runAct R s loc (.setMem (.var x) k v) w)).st.src) u = .prx id ps := by
    intro s2 loc2 z hz hlz u
    unfold Run.evalE
    rw [hlz, hz]
    unfold Run.read
    dsimp only
    rw [hl']; exact hc
  exact ⟨by rw [cur_var hl' (by simp)]; exact hc, p, h1, h2,
    fun s2 loc2 z hz hlz => h3 s2 loc2 _ (hrun s2 loc2 z hz hlz _),
    fun j e z he ha hpr hz => h4 e _ _ he ha hpr (hrun _ [] z hz rfl)⟩

end

end SvelteRender.Pkg01SourceText05
