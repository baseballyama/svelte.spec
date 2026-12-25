/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": theorems on the scope of the
  configuration expressions (ce.compile.config-scope), on the registration of a class by user code
  (ce.compile.no-define), on programs whose code throws nothing itself (ce.compile.define-twice,
  ce.compile.define-hmr as an exact condition on the whole program), and the relation with
  `defineComponentElement` of `Full/Class.lean`.
-/
import SvelteElements.Pkg19CustomElements01Proofs

namespace SvelteElements.Pkg19CustomElements01

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V W E S : Type}

/-! ## The scope of `shadow` and `extend` -/

theorem getAttr_append {β : Type} (n : String) :
    ∀ (a b : List (String × β)), getAttr n (a ++ b) = (getAttr n a).or (getAttr n b)
  | [], b => by simp [getAttr]
  | (x, v) :: a, b => by
    simp only [List.cons_append, getAttr]
    split
    · simp
    · exact getAttr_append n a b

theorem allocate_none {n : String} : ∀ (xs : List String) (k : Nat), n ∉ xs →
    getAttr n (allocate k xs) = none
  | [], _, _ => rfl
  | x :: xs, k, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [allocate, getAttr, Ne.symm h.1, ite_false]
    exact allocate_none xs _ h.2

theorem allocate_some {n : String} : ∀ (xs : List String) (k : Nat), n ∈ xs →
    ∃ l : Nat, getAttr n (allocate k xs) = some l ∧ k ≤ l ∧ l < k + xs.length
  | [], _, h => by cases h
  | x :: xs, k, h => by
    simp only [allocate, getAttr]
    by_cases e : x = n
    · exact ⟨k, by simp [e], Nat.le_refl _, by simp⟩
    · simp only [e, ite_false]
      obtain ⟨l, h1, h2, h3⟩ := allocate_some xs (k + 1) ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      exact ⟨l, h1, by omega, by simp only [List.length_cons]; omega⟩

theorem lookup_allocate (id n : String) (rest : List ((String × String) × SvelteCore.Loc)) :
    ∀ (xs : List String) (k : Nat) (l : SvelteCore.Loc), getAttr n (allocate k xs) = some l →
      ((allocate k xs).map (fun (p : String × SvelteCore.Loc) => ((id, p.1), p.2)) ++ rest).lookup (id, n) = some l
  | [], _, _, h => by cases h
  | x :: xs, k, l, h => by
    simp only [allocate, getAttr] at h
    simp only [allocate, List.map_cons, List.cons_append, List.lookup]
    by_cases e : x = n
    · subst e; simp only [ite_true] at h; simpa using h
    · simp only [e, ite_false] at h
      have : ((id, n) == (id, x)) = false := by simpa using Ne.symm e
      rw [this]; exact lookup_allocate id n rest xs (k + 1) l h

/-- ce.compile.config-scope, "a scope that contains the top-level bindings of the module script":
    a name that the module script declares is resolved to its binding, a new one for each module,
    which is also the one that other modules import from this module. -/
theorem scope_own (w : World V W S) (m : Mod W E) (n : String) (h : n ∈ m.own) :
    ∃ l : Nat, resolveIn (scopeOf w m) n = some l ∧ w.nextLoc ≤ l ∧ l < (enter w m).nextLoc ∧
      (enter w m).table.lookup (m.id, n) = some l := by
  obtain ⟨l, h1, h2, h3⟩ := allocate_some m.own w.nextLoc h
  exact ⟨l, by simp [resolveIn, scopeOf, getAttr_append, h1], h2, h3,
    lookup_allocate m.id n w.table m.own w.nextLoc l h1⟩

theorem getAttr_imports (w : World V W S) (n : String) (l : SvelteCore.Loc) :
    ∀ (is : List (String × (String × String))), 
      getAttr n (is.filterMap fun (x, k) => (w.table.lookup k).map fun loc => (x, loc)) = some l →
      ∃ k, (n, k) ∈ is ∧ w.table.lookup k = some l
  | [], h => by cases h
  | (x, k) :: is, h => by
    simp only [List.filterMap_cons] at h
    cases hk : w.table.lookup k with
    | none =>
      rw [hk] at h; simp only [Option.map_none] at h
      obtain ⟨k', h1, h2⟩ := getAttr_imports w n l is h
      exact ⟨k', by simp [h1], h2⟩
    | some loc =>
      rw [hk] at h; simp only [Option.map_some, getAttr] at h
      by_cases e : x = n
      · subst e; simp only [ite_true] at h; cases h; exact ⟨k, by simp, hk⟩
      · simp only [e, ite_false] at h
        obtain ⟨k', h1, h2⟩ := getAttr_imports w n l is h
        exact ⟨k', by simp [h1], h2⟩

theorem getAttr_imports_isSome (w : World V W S) (n : String) (k : String × String)
    (l : SvelteCore.Loc) (hk : w.table.lookup k = some l) :
    ∀ (is : List (String × (String × String))), (n, k) ∈ is →
      (getAttr n (is.filterMap fun (x, k) =>
        (w.table.lookup k).map fun loc => (x, loc))).isSome = true
  | [], h => by cases h
  | (x, k') :: is, h => by
    simp only [List.filterMap_cons]
    by_cases e : (n, k) = (x, k')
    · cases e; rw [hk]; simp [getAttr]
    · have h' := getAttr_imports_isSome w n k l hk is ((List.mem_cons.mp h).resolve_left e)
      cases hk' : w.table.lookup k' with
      | none => simpa using h'
      | some loc =>
        simp only [Option.map_some, getAttr]
        split
        · rfl
        · exact h'

/-- ce.compile.config-scope, "and the bindings introduced by the import declarations of the
    instance script": a name that an import declaration of either script introduces, for a binding
    that the imported module exports, is resolved to the binding of that module (import
    declarations are module-level in both scripts), when the names of the import declarations
    are distinct from each other and from the declared names, as ECMA-262 requires of a module. -/
theorem scope_import (w : World V W S) (m : Mod W E) (n : String) (k : String × String)
    (l : SvelteCore.Loc) (h : (n, k) ∈ m.imported) (hk : w.table.lookup k = some l)
    (hown : n ∉ m.own) (huniq : ∀ k', (n, k') ∈ m.imported → k' = k) :
    resolveIn (scopeOf w m) n = some l := by
  unfold resolveIn scopeOf
  rw [getAttr_append, allocate_none _ _ hown, Option.none_or]
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp (getAttr_imports_isSome w n k l hk m.imported h)
  obtain ⟨k', h1, h2⟩ := getAttr_imports w n l' m.imported hl'
  rw [huniq k' h1, hk] at h2; cases h2; exact hl'

/-- ce.compile.config-scope, "but no other binding of the instance script": a name is resolved to
    a binding only when the module script declares it or one of the two scripts imports it; any
    other name, for example of a variable, function or class that the instance script declares, is a
    global reference. -/
theorem scope_only (w : World V W S) (m : Mod W E) (n : String) (hown : n ∉ m.own)
    (himp : ∀ k, (n, k) ∉ m.imported) : resolveIn (scopeOf w m) n = none := by
  unfold resolveIn scopeOf
  rw [getAttr_append, allocate_none _ _ hown, Option.none_or]
  cases h : getAttr n (m.imported.filterMap fun (l, k) =>
      (w.table.lookup k).map fun loc => (l, loc)) with
  | none => rfl
  | some l => obtain ⟨k, h1, _⟩ := getAttr_imports w n l _ h; exact absurd h1 (himp k)

theorem evalMod_inst (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) (inst : List (Item E))
    (h : inst.flatMap Item.imported = m.inst.flatMap Item.imported) :
    evalMod O w { m with inst } = evalMod O w m := by
  have hs : scopeOf w { m with inst } = scopeOf w m := by
    simp only [scopeOf, Mod.own, Mod.imported, h]
  unfold evalMod
  rw [hs]
  rfl

/-- ce.compile.config-scope: the declarations and statements of the instance script other than
    its import declarations have no effect at all on the evaluation of the modules of a program:
    replacing them in one component, wherever its module is evaluated, gives the same state, the
    same classes, registry and events, and the same outcomes. -/
theorem instance_irrelevant (O : ModOracle V W E S) (w : World V W S) (pre post : List (Mod W E))
    (m : Mod W E) (inst : List (Item E))
    (h : inst.flatMap Item.imported = m.inst.flatMap Item.imported) :
    run O w (pre ++ { m with inst } :: post) = run O w (pre ++ m :: post) := by
  rw [run_append, run_append]
  simp only [run, evalMod_inst O _ m inst h]

/-- ce.compile.config-scope, "at the end of the evaluation of the client module": in every
    program, whatever a module throws, its events are the statements of its script followed by a
    part of the events of DefineComponentElement (all of them when nothing throws,
    `element_class`): no statement of the module runs after `shadow` or `extend` is evaluated,
    and both are evaluated in the scope of the module. -/
theorem config_after_script {O : ModOracle V W E S} {w0 w w1 w' : World V W S}
    {ms : List (Mod W E)} {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') :
    ∃ n tr, w1.trace = w.trace ++ List.replicate n (Ev.item m.id) ++ tr ∧
      ∀ e ∈ tr, (∃ which, e = .config m.id which (scopeOf w m)) ∨ ∃ c, e = .callExtend m.id c := by
  obtain ⟨n, hn⟩ := evalItems_trace O (scopeOf w m) m.id m.script (enter w m)
  have hn' : (afterScript O w m).trace = w.trace ++ List.replicate n (Ev.item m.id) := hn
  have he := a.eval
  by_cases h : ScriptOk O w m
  · cases hc : m.config with
    | none =>
      rw [evalMod_ordinary O w m h hc] at he; cases he
      exact ⟨n, [], by rw [hn']; simp, by simp⟩
    | some cfg =>
      rw [evalMod_ce O w m cfg h hc] at he
      refine ⟨n, ?_⟩
      rw [← hn']
      clear hn hn' a
      generalize afterScript O w m = ws at he ⊢
      generalize scopeOf w m = sc at he ⊢
      unfold defineCE at he
      split at he
      · cases he; exact ⟨[], by simp, by simp⟩
      · have t1 := evalShadow_trace O sc m.id ws cfg.shadow
        have p1 : ∀ e ∈ (match cfg.shadow with
            | .obj _ => [Ev.config m.id .shadow sc] | _ => []),
            (∃ which, e = .config m.id which sc) ∨ ∃ c, e = .callExtend m.id c := by
          intro e; cases cfg.shadow <;> simp <;> (intro h; exact .inl ⟨_, h⟩)
        split at he
        · rename_i w1' x h1; cases he; rw [h1] at t1; exact ⟨_, t1, p1⟩
        · rename_i w1' sv h1
          rw [h1] at t1
          have t2 := evalExtend_trace O sc m.id w1' cfg.extend
          have p2 : ∀ e ∈ (match cfg.extend with
              | some _ => [Ev.config m.id .extend sc] | none => []),
              (∃ which, e = .config m.id which sc) ∨ ∃ c, e = .callExtend m.id c := by
            intro e; cases cfg.extend <;> simp <;> (intro h; exact .inl ⟨_, h⟩)
          split at he
          · rename_i w2' x h2; cases he; rw [h2, t1, List.append_assoc] at t2
            exact ⟨_, t2, fun e he => (List.mem_append.mp he).elim (p1 e) (p2 e)⟩
          · rename_i w2' ext h2
            rw [h2, t1, List.append_assoc] at t2
            have t3 : ∃ tr, (createClass O w2' m cfg sv ext).1.trace = w2'.trace ++ tr ∧
                ∀ e ∈ tr, ∃ c, e = Ev.callExtend m.id c := by
              cases ext with
              | none => exact ⟨[], by simp [createClass], by simp⟩
              | some f => exact ⟨[.callExtend m.id w2'.classes.length],
                  by simp [createClass, absorb, emit], by simp⟩
            obtain ⟨tr, t3, p3⟩ := t3
            rw [t2, List.append_assoc] at t3
            have key : ∀ w4 : World V W S, w4.trace = (createClass O w2' m cfg sv ext).1.trace →
                ∃ tr, w4.trace = ws.trace ++ tr ∧ ∀ e ∈ tr,
                  (∃ which, e = .config m.id which sc) ∨ ∃ c, e = .callExtend m.id c := by
              intro w4 h4
              rw [h4, t3]
              refine ⟨_, rfl, fun e he => ?_⟩
              rcases List.mem_append.mp he with h | h
              · exact (List.mem_append.mp h).elim (p1 e) (p2 e)
              · exact .inr (p3 e h)
            split at he
            · rename_i w3 x h3; cases he; exact key _ (by rw [h3])
            · rename_i w3 v h3
              have hf : finish O (setElement w3 m v) cfg.tag v = (w1, o) := by
                rw [← he]; unfold finish setElement; cases cfg.tag <;> rfl
              have h4 := (finish_same O (setElement w3 m v) cfg.tag v).1
              rw [hf] at h4
              exact key _ (h4.trans (by rw [h3]; rfl))
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he
    exact ⟨n, [], by rw [hn']; simp, by simp⟩

/-- `b` is whether the value of `extend`, evaluated in the scope `sc` after `shadow`, is truthy
    (sec-createcustomelementclass step 6). -/
def Called (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E) (cfg : Config E)
    (b : Bool) : Prop :=
  ∀ x, cfg.extend = some x → ∀ f, (O.evaluate (resolveIn sc)
    (evalShadow O sc m.id w cfg.shadow).1.classes.length
    (evalShadow O sc m.id w cfg.shadow).1.st x).res = .ok f → b = O.toBoolean f

/-- The events of DefineComponentElement, whatever throws: a prefix of `ceTrace`, and all of it
    when the component has an `element`. -/
theorem defineCE_trace (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E)
    (cfg : Config E) : ∃ b c tr, (defineCE O sc w m cfg).1.trace = w.trace ++ tr ∧
      tr <+: ceTrace m cfg sc b c ∧
      ((defineCE O sc w m cfg).2.element.isSome = true →
        tr = ceTrace m cfg sc b c ∧ Called O sc w m cfg b) := by
  rcases defineCE_cases O sc w m cfg with ⟨_, h⟩ | ⟨hs, h | ⟨sv, ext, w2, w3, v, co, h⟩⟩
  · rw [h]; exact ⟨false, 0, [], by simp, List.nil_prefix, by simp⟩
  · obtain ⟨w', x, h, _⟩ := h
    rw [h]
    unfold defineCE at h
    simp only [hs, Bool.false_eq_true, ite_false] at h
    have t1 := evalShadow_trace O sc m.id w cfg.shadow
    split at h
    · rename_i w1 y h1
      cases h
      rw [h1] at t1
      exact ⟨false, 0, _, t1, List.prefix_append _ _, by simp⟩
    · rename_i w1 sv h1
      rw [h1] at t1
      have t2 := evalExtend_trace O sc m.id w1 cfg.extend
      split at h
      · rename_i w2 y h2
        cases h
        rw [h2, t1, List.append_assoc] at t2
        refine ⟨true, 0, _, t2, (List.prefix_append_right_inj _).mpr ?_, by simp⟩
        cases cfg.extend
        · exact List.nil_prefix
        · exact ⟨[.callExtend m.id 0], rfl⟩
      · rename_i w2 ext h2
        split at h
        · rename_i w3 y h3
          obtain rfl : w3 = w' := congrArg (·.1) h
          cases he : cfg.extend with
          | none =>
            rw [he] at h2; cases h2; simp [createClass] at h3
          | some e =>
            rw [h2, t1, List.append_assoc, he] at t2
            cases ext with
            | none => simp [createClass] at h3
            | some f =>
              have t3 : w3.trace = w2.trace ++ [.callExtend m.id w2.classes.length] := by
                have := congrArg (·.1.trace) h3
                simpa [createClass, absorb, emit] using this.symm
              refine ⟨true, w2.classes.length, ceTrace m cfg sc true w2.classes.length, ?_,
                List.prefix_refl _, by simp⟩
              rw [t3, t2]; simp [ceTrace, he]
        · rename_i w3 v h3
          exfalso
          revert h
          cases cfg.tag with
          | none => intro h; cases h
          | some t => simp only; split <;> (intro h; cases h)
  · rw [h]
    have h4 := (finish_same O (setElement w3 m v) cfg.tag v).1
    obtain ⟨_, b, hv, ht⟩ := co.spec
    refine ⟨b, w2.classes.length, _, ?_, List.prefix_refl _, fun _ => ⟨rfl, ?_⟩⟩
    · rw [h4]; exact ht
    · intro x hx f hf
      rw [hx] at hv
      obtain ⟨f', h1, h2, _⟩ := hv
      rw [hf] at h1; cases h1; exact h2

/-- ce.compile.config-scope and ce.class.extend, in every program and whatever a module throws: its
    events are the statements of its script and then a prefix of `shadow`, `extend`, the call of
    `extend` with one class, in this order. The prefix is empty when the script throws and when the
    component is not a custom element component, and is the whole sequence as soon as the component
    has an `element`, also when `customElements.define` throws afterwards. -/
theorem config_prefix {O : ModOracle V W E S} {w0 w w1 w' : World V W S}
    {ms : List (Mod W E)} {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') :
    ∃ n tr, w1.trace = w.trace ++ List.replicate n (Ev.item m.id) ++ tr ∧
      (¬ ScriptOk O w m → tr = []) ∧ (m.config = none → tr = []) ∧
      ∀ cfg, m.config = some cfg → ∃ b c, tr <+: ceTrace m cfg (scopeOf w m) b c ∧
        (o.element.isSome = true → tr = ceTrace m cfg (scopeOf w m) b c ∧
          Called O (scopeOf w m) (afterScript O w m) m cfg b) := by
  obtain ⟨n, hn⟩ := evalItems_trace O (scopeOf w m) m.id m.script (enter w m)
  have hn' : (afterScript O w m).trace = w.trace ++ List.replicate n (Ev.item m.id) := hn
  have he := a.eval
  by_cases h : ScriptOk O w m
  · cases hc : m.config with
    | none =>
      rw [evalMod_ordinary O w m h hc] at he; cases he
      exact ⟨n, [], by rw [hn']; simp, fun _ => rfl, fun _ => rfl, by simp⟩
    | some cfg =>
      rw [evalMod_ce O w m cfg h hc] at he
      obtain ⟨b, c, tr, h1, h2, h3⟩ := defineCE_trace O (scopeOf w m) (afterScript O w m) m cfg
      rw [he] at h1 h3
      refine ⟨n, tr, by rw [← hn']; exact h1, fun h' => absurd h h', by simp, fun cfg' e => ?_⟩
      cases e; exact ⟨b, c, h2, h3⟩
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he
    exact ⟨n, [], by rw [hn']; simp, fun _ => rfl, fun _ => rfl,
      fun cfg _ => ⟨false, 0, List.nil_prefix, by simp⟩⟩

/-- Whether an event is a call of `extend`. -/
def Ev.isCall : Ev → Bool
  | .callExtend _ _ => true
  | _ => false

/-- ce.class.extend, "called once": in every program, the evaluation of a module calls `extend` at
    most once, whatever throws, and exactly once when the component has an `element` and its
    configuration an `extend` with a truthy value, evaluated in the scope of the module after
    `shadow` (so also when the tag is already defined, ce.compile.define-twice). -/
theorem extend_calls {O : ModOracle V W E S} {w0 w w1 w' : World V W S}
    {ms : List (Mod W E)} {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') :
    ∃ evs, w1.trace = w.trace ++ evs ∧ (evs.filter Ev.isCall).length ≤ 1 ∧
      ∀ cfg e f, m.config = some cfg → cfg.extend = some e → o.element.isSome = true →
        (O.evaluate (resolveIn (scopeOf w m))
          (evalShadow O (scopeOf w m) m.id (afterScript O w m) cfg.shadow).1.classes.length
          (evalShadow O (scopeOf w m) m.id (afterScript O w m) cfg.shadow).1.st e).res = .ok f →
        O.toBoolean f = true → ∃ c, evs.filter Ev.isCall = [.callExtend m.id c] := by
  obtain ⟨n, tr, h1, _, h3, h4⟩ := config_prefix a
  have hr : (List.replicate n (Ev.item m.id)).filter Ev.isCall = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; rw [List.eq_of_mem_replicate he]; simp [Ev.isCall]
  have hct : ∀ cfg b c, (ceTrace m cfg (scopeOf w m) b c).filter Ev.isCall =
      if cfg.extend.isSome && b then [.callExtend m.id c] else [] := by
    intro cfg b c; unfold ceTrace
    cases cfg.shadow <;> cases cfg.extend <;> cases b <;> simp [Ev.isCall]
  refine ⟨_, by rw [h1, List.append_assoc], ?_, fun cfg e f hc hx ho hf ht => ?_⟩
  · rw [List.filter_append, hr, List.nil_append]
    cases hc : m.config with
    | none => rw [h3 hc]; simp
    | some cfg =>
      obtain ⟨b, c, hp, _⟩ := h4 cfg hc
      have := (hp.sublist.filter Ev.isCall).length_le
      rw [hct] at this
      refine Nat.le_trans this ?_
      split <;> simp
  · obtain ⟨b, c, _, hp⟩ := h4 cfg hc
    obtain ⟨h5, h6⟩ := hp ho
    have hb : b = true := (h6 e hx f hf).trans ht
    refine ⟨c, ?_⟩
    rw [List.filter_append, hr, List.nil_append, h5, hct]; simp [hx, hb]

/-! ## A component without a tag -/

theorem defineCE_no_tag (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E)
    (cfg : Config E) (h : cfg.tag = none) : (defineCE O sc w m cfg).1.registry = w.registry := by
  rcases defineCE_cases O sc w m cfg with ⟨_, h1⟩ | ⟨_, ⟨w', x, h1, _, h2, _⟩ | ⟨sv, ext, w2, w3, v, c, h1⟩⟩
  · rw [h1]
  · rw [h1]; exact h2
  · rw [h1, h]; exact c.good.2.2.2

/-- ce.compile.no-define, first sentence: in every program, the evaluation of the module of a
    component without a tag registers nothing beyond what its own script registers, whatever its
    configuration and whatever it throws; when the script registers nothing, the registry is the
    same before and after. -/
theorem no_tag_registry {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w')
    (htag : ∀ cfg, m.config = some cfg → cfg.tag = none) :
    w1.registry = (afterScript O w m).registry := by
  have he := a.eval
  by_cases h : ScriptOk O w m
  · cases hc : m.config with
    | none => rw [evalMod_ordinary O w m h hc] at he; cases he; rfl
    | some cfg =>
      rw [evalMod_ce O w m cfg h hc] at he
      have := defineCE_no_tag O (scopeOf w m) (afterScript O w m) m cfg (htag cfg hc)
      rw [he] at this; exact this
  · obtain ⟨x, hx⟩ := evalMod_script_error O w m h
    rw [hx] at he; cases he; rfl

/-- An item that does not register a class itself. -/
def Item.plain : Item E → Bool
  | .defineClass _ | .defineElement _ _ => false
  | _ => true

theorem evalItems_registry (O : ModOracle V W E S) (sc : Scope) (n : String) :
    ∀ (its : List (Item E)) (w : World V W S), (∀ it ∈ its, it.plain = true) →
      (evalItems O sc n w its).1.registry = w.registry
  | [], _, _ => rfl
  | it :: its, w, h => by
    have h1 : (evalItem O sc n w it).1.registry = w.registry := by
      have := h it (by simp)
      cases it <;> first | rfl | cases this
    unfold evalItems
    split
    · rename_i w1 e he; rw [he] at h1; exact h1
    · rename_i w1 e he; rw [he] at h1
      rw [evalItems_registry O sc n its w1 (fun it hi => h it (by simp [hi]))]; exact h1

theorem afterScript_registry (O : ModOracle V W E S) (w : World V W S) (m : Mod W E)
    (h : ∀ it ∈ m.script, it.plain = true) : (afterScript O w m).registry = w.registry :=
  evalItems_registry O (scopeOf w m) m.id m.script (enter w m) h

theorem getAttr_none_or {β : Type} (o : Option β) : o = none ∨ ∃ v, o = some v := by
  cases o <;> simp

/-- ce.compile.no-define, second sentence: after the module of a component without a tag, user code
    can register the class under any name that is not defined yet: the evaluation of a module
    whose script is `customElements.define(name, Component.element)` throws nothing, and from
    then on, whatever later modules do, `customElements.get(name)` is `Component.element`. The
    class is a new one (it is C, or a class that `extend` made: `hk`), so no name has it yet. -/
theorem no_tag_register {O : ModOracle V W E S} {w0 w w1 w' : World V W S} {ms : List (Mod W E)}
    {m : Mod W E} {o : Outcome V} (a : At O w0 ms m w w1 o w') (hwf : WF w0) {cfg : Config E}
    (hc : m.config = some cfg) (htag : cfg.tag = none) (hthrew : o.threw = none) {v : V} {k : Nat}
    (hel : o.element = some v) (hcl : classOf O w1 v = some k)
    (hk : (afterScript O w m).classes.length ≤ k) (name id : String)
    (hname : getAttr name w1.registry = none) (later : List (Mod W E)) :
    ∃ w2, evalMod O w1 { id, script := [.defineElement name m.id] } = (w2, ⟨none, none⟩) ∧
      getAttr name w2.registry = some k ∧
      getAttr name (run O w1 ({ id, script := [.defineElement name m.id] } :: later)).1.registry =
        some k := by
  have hreg : w1.registry = (afterScript O w m).registry :=
    no_tag_registry a (fun cfg' h => by rw [hc] at h; cases h; exact htag)
  have hwf1 : WF (afterScript O w m) := (a.good.1.trans (afterScript_good O w m)).wf hwf
  have hfree : w1.registry.any (·.2 == k) = false := by
    rw [hreg, List.any_eq_false]
    intro p hp e
    have := hwf1 p hp
    have e' : p.2 = k := by simpa using e
    omega
  have helem : getAttr m.id w1.elements = some v := by
    obtain ⟨_, ⟨_, _, h⟩ | ⟨_, sv, ext, w2, w3, v', co, h, hf⟩⟩ := ce_outcome a.eval hc hthrew
    · rw [hel] at h; cases h
    · rw [hel] at h; cases h
      rw [htag] at hf; simp only [finish, Prod.mk.injEq] at hf
      rw [← hf.1]; exact getAttr_setAttr_same _ _ _
  let u : Mod W E := { id, script := [.defineElement name m.id] }
  have hev : evalMod O w1 u = ({ (enter w1 u) with registry := (name, k) :: w1.registry }, ⟨none, none⟩) := by
    have hd : define O (enter w1 u) name v =
        ({ (enter w1 u) with registry := (name, k) :: w1.registry }, .ok ()) := by
      have h1 : classOf O (enter w1 u) v = some k := hcl
      have h2 : (enter w1 u).registry = w1.registry := rfl
      unfold define
      rw [h1]; simp only [h2, hname, hfree, Option.isSome_none, Bool.false_eq_true, ite_false]
    have hi : evalItem O (scopeOf w1 u) u.id (enter w1 u) (.defineElement name m.id) =
        ({ (enter w1 u) with registry := (name, k) :: w1.registry }, .ok ()) := by
      have h3 : getAttr m.id (enter w1 u).elements = some v := helem
      simp only [evalItem, h3, hd]
    unfold evalMod
    show (match evalItems O (scopeOf w1 u) u.id (enter w1 u) [.defineElement name m.id] with
      | (w1, .error x) => _ | (w1, .ok _) => _) = _
    unfold evalItems
    rw [hi]
    rfl
  refine ⟨_, hev, by simp [getAttr], ?_⟩
  simp only [run]
  have g := (run_good O later (evalMod O w1 u).1).grow.registry name k
  exact g (by rw [hev]; simp [getAttr])

/-! ## Programs whose code throws nothing itself -/

/-- The tag that the module of a component defines (sec-definecomponentelement). -/
def Mod.tagOf (m : Mod W E) : Option String := m.config.bind (·.tag)

/-- The code of an item that runs JavaScript. -/
def Item.code : Item E → Option E
  | .decl _ e | .stmt e => some e
  | _ => none

/-- The code that the evaluation of a module runs. -/
def Mod.code (m : Mod W E) : List E :=
  m.script.filterMap Item.code ++
  (match m.config with
   | some cfg => (match cfg.shadow with | .obj e => [e] | _ => []) ++ cfg.extend.toList
   | none => [])

/-- A module whose own code throws nothing, whose script registers no class itself, and whose
    `extend`, when it is truthy, returns C or a class that the call made. -/
structure Calm (O : ModOracle V W E S) (m : Mod W E) : Prop where
  plain : ∀ it ∈ m.script, it.plain = true
  ok : ∀ e ∈ m.code, ∀ r n st, ∃ v, (O.evaluate r n st e).res = .ok v
  extend : ∀ cfg e, m.config = some cfg → cfg.extend = some e → ∀ r n st f,
    (O.evaluate r n st e).res = .ok f → O.toBoolean f = true → ∀ c st', ∃ v k,
      (O.call (c + 1) st' f (O.ofClass c)).res = .ok v ∧ O.toClass v = some k ∧ c ≤ k ∧
        k < c + 1 + (O.call (c + 1) st' f (O.ofClass c)).classes.length

theorem evalItems_calm (O : ModOracle V W E S) (sc : Scope) (n : String) :
    ∀ (its : List (Item E)) (w : World V W S), (∀ it ∈ its, it.plain = true) →
      (∀ it ∈ its, ∀ e, it.code = some e →
        ∀ r n st, ∃ v, (O.evaluate r n st e).res = .ok v) →
      (evalItems O sc n w its).2 = .ok ()
  | [], _, _, _ => rfl
  | it :: its, w, h, hok => by
    have h1 : (evalItem O sc n w it).2 = .ok () := by
      have hp := h it (by simp)
      have hc := hok it (by simp)
      cases it with
      | imports => rfl
      | decl ns e =>
        obtain ⟨v, hv⟩ := hc e rfl (resolveIn sc) w.classes.length w.st
        simp [evalItem, absorb, hv]
      | stmt e =>
        obtain ⟨v, hv⟩ := hc e rfl (resolveIn sc) w.classes.length w.st
        simp [evalItem, absorb, hv]
      | defineClass => cases hp
      | defineElement => cases hp
    unfold evalItems
    split
    · rename_i w1 e he; rw [he] at h1; cases h1
    · rename_i w1 e he
      exact evalItems_calm O sc n its w1 (fun it hi => h it (by simp [hi]))
        (fun it hi => hok it (by simp [hi]))

theorem calm_script {O : ModOracle V W E S} {m : Mod W E} (h : Calm O m) (w : World V W S) :
    ScriptOk O w m := by
  refine evalItems_calm O _ _ _ _ h.plain (fun it hi e he => h.ok e ?_)
  unfold Mod.code
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨it, hi, he⟩)

/-- In a calm module nothing throws before `customElements.define`, and the class to define is
    one that the module made. -/
theorem calm_course {O : ModOracle V W E S} {m : Mod W E} (h : Calm O m) {cfg : Config E}
    (hc : m.config = some cfg) (sc : Scope) (w : World V W S) :
    ∃ sv ext w2 w3 v k, Course O sc w m cfg sv ext w2 w3 v ∧ classOf O w3 v = some k ∧
      w.classes.length ≤ k := by
  have h1 : ∃ sv, (evalShadow O sc m.id w cfg.shadow).2 = .ok sv := by
    cases hs : cfg.shadow with
    | obj e =>
      obtain ⟨v, hv⟩ := h.ok e (by simp [Mod.code, hc, hs]) (resolveIn sc) w.classes.length w.st
      exact ⟨some v, by simp [evalShadow, absorb, hv]⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨sv, h1⟩ := h1
  have g1 := (evalShadow_good O sc m.id w cfg.shadow).grow.length
  generalize hw1 : (evalShadow O sc m.id w cfg.shadow).1 = wa at g1
  cases he : cfg.extend with
  | none =>
    refine ⟨sv, none, wa, withClass wa m cfg sv, O.ofClass wa.classes.length, wa.classes.length,
      ⟨h1, by rw [hw1, he]; rfl, rfl⟩, ?_, g1⟩
    unfold classOf; rw [O.toClass_ofClass]; simp [withClass, Option.filter]
  | some e =>
    obtain ⟨f, hf⟩ := h.ok e (by simp [Mod.code, hc, he]) (resolveIn sc) wa.classes.length wa.st
    have g2 := (evalExtend_good O sc m.id wa (some e)).grow.length
    have h2 : (evalExtend O sc m.id wa (some e)).2 =
        .ok (if O.toBoolean f then some f else none) := by
      simp [evalExtend, absorb, hf]
    cases hb : O.toBoolean f with
    | false =>
      rw [hb] at h2
      generalize hw2 : (evalExtend O sc m.id wa (some e)).1 = wb at g2
      refine ⟨sv, none, wb, withClass wb m cfg sv, O.ofClass wb.classes.length, wb.classes.length,
        ⟨h1, by rw [hw1, he, ← hw2]; exact Prod.ext rfl h2, rfl⟩, ?_, by omega⟩
      unfold classOf; rw [O.toClass_ofClass]; simp [withClass, Option.filter]
    | true =>
    rw [hb] at h2
    replace h2 : (evalExtend O sc m.id wa (some e)).2 = .ok (some f) := h2
    generalize hw2 : (evalExtend O sc m.id wa (some e)).1 = wb at g2
    obtain ⟨v, k, hv, hk, hk1, hk2⟩ := h.extend cfg e hc he _ _ _ f hf hb wb.classes.length wb.st
    have h3 : (createClass O wb m cfg sv (some f)).2 = .ok v := by
      simp [createClass, absorb, hv, emit]
    refine ⟨sv, some f, wb, (createClass O wb m cfg sv (some f)).1, v, k,
      ⟨h1, by rw [hw1, he, ← h2, ← hw2], by rw [← h3]⟩, ?_, by omega⟩
    unfold classOf
    rw [hk]
    have : k < (createClass O wb m cfg sv (some f)).1.classes.length := by
      simp only [createClass, absorb, emit, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega
    simp [Option.filter, this]

/-- One calm module: it throws NotSupportedError exactly when it has a tag that is defined and
    `hmr` is false, and otherwise nothing; afterwards exactly its tag is defined besides those that
    were. -/
theorem calm_step {O : ModOracle V W E S} {m : Mod W E} (h : Calm O m) {w : World V W S}
    (hwf : WF w) :
    (∀ t, (getAttr t (evalMod O w m).1.registry).isSome = true ↔
      (getAttr t w.registry).isSome = true ∨ m.tagOf = some t) ∧
    ((m.hmr = false ∧ ∃ t, m.tagOf = some t ∧ (getAttr t w.registry).isSome = true) →
      (evalMod O w m).2.threw = some .notSupported) ∧
    (¬ (m.hmr = false ∧ ∃ t, m.tagOf = some t ∧ (getAttr t w.registry).isSome = true) →
      (evalMod O w m).2.threw = none) := by
  have hs := calm_script h w
  have hreg := afterScript_registry O w m h.plain
  cases hc : m.config with
  | none =>
    have ht : m.tagOf = none := by simp [Mod.tagOf, hc]
    rw [evalMod_ordinary O w m hs hc]
    simp [ht, hreg]
  | some cfg =>
    have ht : m.tagOf = cfg.tag := by simp [Mod.tagOf, hc]
    rw [ht, evalMod_ce O w m cfg hs hc]
    obtain ⟨sv, ext, w2, w3, v, k, co, hk, hk1⟩ := calm_course h hc (scopeOf w m) (afterScript O w m)
    have hwf1 : WF (afterScript O w m) := (afterScript_good O w m).wf hwf
    have hreg3 : (setElement w3 m v).registry = w.registry := co.good.2.2.2.trans hreg
    have hfree : w.registry.any (·.2 == k) = false := by
      rw [← hreg, List.any_eq_false]
      intro p hp e
      have := hwf1 p hp
      have e' : p.2 = k := by simpa using e
      omega
    rcases defineCE_cases O (scopeOf w m) (afterScript O w m) m cfg with
      ⟨hsk, hd⟩ | ⟨hsk, ⟨w', x, hd, _, hr, hno⟩ | ⟨sv', ext', w2', w3', v', co', hd⟩⟩
    · obtain ⟨hh, t, h1, h2⟩ := (skips_iff _ _ _).mp hsk
      rw [hreg] at h2
      rw [hd, hreg]
      refine ⟨fun t' => ⟨.inl, fun e => e.elim id fun e => ?_⟩, fun e => ?_, fun _ => rfl⟩
      · rw [h1] at e; cases e; exact h2
      · rw [hh] at e; cases e.1
    · exact absurd ⟨sv, ext, w2, w3, v, co⟩ hno
    · have e1 := co.shadow.symm.trans co'.shadow
      have e2 := co.extend.symm.trans co'.extend
      cases e1; cases e2
      have e3 := co.create.symm.trans co'.create
      cases e3
      rw [hd]
      cases htag : cfg.tag with
      | none => simp [finish, hreg3]
      | some t =>
        have hk' : classOf O (setElement w3 m v) v = some k := hk
        rcases getAttr_none_or (getAttr t w.registry) with hn | ⟨k0, hn⟩
        · simp only [finish, define, hk', hreg3, hn, hfree, Option.isSome_none,
            Bool.false_eq_true, ite_false]
          refine ⟨fun t' => ?_, ?_, fun _ => trivial⟩
          · simp only [getAttr]
            by_cases e : t = t'
            · simp [e]
            · simp [e]
          · rintro ⟨_, t', e, h'⟩; cases e; rw [hn] at h'; cases h'
        · simp only [finish, define, hk', hreg3, hn, Option.isSome_some, ite_true]
          refine ⟨fun t' => ⟨.inl, fun e => e.elim id fun e => ?_⟩, fun _ => trivial, fun e => ?_⟩
          · cases e; rw [hn]; rfl
          · refine absurd ⟨?_, t, rfl, by rw [hn]; rfl⟩ e
            cases hh : m.hmr with
            | false => rfl
            | true =>
              rw [hh, htag] at hsk
              simp [skips, hreg, hn] at hsk

/-- ce.compile.define-twice, ce.compile.define-hmr, ce.compile.define, over whole programs: when
    the code of the modules throws nothing itself (`Calm`), the module at position `i` throws
    exactly when `hmr` is false and its tag is defined at the start or is the tag of an earlier
    module of the program; the exception is the NotSupportedError, and every other module,
    including every module with `hmr`, throws nothing. -/
theorem run_throws_iff {O : ModOracle V W E S} :
    ∀ (ms : List (Mod W E)) (w : World V W S), WF w → (∀ m ∈ ms, Calm O m) →
      ∀ (i : Nat) (m : Mod W E), ms[i]? = some m → ∃ o, (run O w ms).2[i]? = some o ∧
        (o.threw = none ∨ o.threw = some .notSupported) ∧
        (o.threw = some .notSupported ↔ m.hmr = false ∧ ∃ t, m.tagOf = some t ∧
          ((getAttr t w.registry).isSome = true ∨
            ∃ j m', j < i ∧ ms[j]? = some m' ∧ m'.tagOf = some t))
  | [], _, _, _, i, m, h => by simp at h
  | m0 :: ms, w, hwf, hcalm, i, m, h => by
    obtain ⟨s1, s2, s3⟩ := calm_step (hcalm m0 (by simp)) hwf
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨(evalMod O w m0).2, by simp [run], ?_⟩
      by_cases hd : m0.hmr = false ∧ ∃ t, m0.tagOf = some t ∧ (getAttr t w.registry).isSome = true
      · refine ⟨.inr (s2 hd), fun _ => ⟨hd.1, ?_⟩, fun _ => s2 hd⟩
        obtain ⟨t, h1, h2⟩ := hd.2; exact ⟨t, h1, .inl h2⟩
      · refine ⟨.inl (s3 hd), fun e => (by rw [s3 hd] at e; cases e), fun ⟨h1, t, h2, h3⟩ => ?_⟩
        rcases h3 with h3 | ⟨j, _, hj, _⟩
        · exact absurd ⟨h1, t, h2, h3⟩ hd
        · omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨o, h1, h2, h3⟩ := run_throws_iff ms (evalMod O w m0).1 ((evalMod_good O w m0).wf hwf)
        (fun m hm => hcalm m (by simp [hm])) i m h
      refine ⟨o, by simpa [run] using h1, h2, h3.trans ⟨?_, ?_⟩⟩
      · rintro ⟨a1, t, a2, a3⟩
        refine ⟨a1, t, a2, ?_⟩
        rcases a3 with a3 | ⟨j, m', b1, b2, b3⟩
        · rcases (s1 t).mp a3 with a3 | a3
          · exact .inl a3
          · exact .inr ⟨0, m0, by omega, by simp, a3⟩
        · exact .inr ⟨j + 1, m', by omega, by simpa using b2, b3⟩
      · rintro ⟨a1, t, a2, a3⟩
        refine ⟨a1, t, a2, ?_⟩
        rcases a3 with a3 | ⟨j, m', b1, b2, b3⟩
        · exact .inl ((s1 t).mpr (.inl a3))
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at b2
            subst b2; exact .inl ((s1 t).mpr (.inr b3))
          | succ j => exact .inr ⟨j, m', by omega, by simpa using b2, b3⟩

/-! ## The relation with `Full/Class.lean` -/

/-- When the evaluation of a module throws nothing, the registry and the `element` are those of
    `defineComponentElement` (`Full/Class.lean`) for the numbers of the classes, applied to the
    registry that the script left: `c` is C, and `k` the class of `component.element`. -/
theorem define_full {O : ModOracle V W E S} {w w1 : World V W S} {m : Mod W E} {o : Outcome V}
    {cfg : Config E} (he : evalMod O w m = (w1, o)) (hc : m.config = some cfg)
    (ht : o.threw = none) (k : Nat) (hk : ∀ v, o.element = some v → O.toClass v = some k) :
    ∃ c r, defineComponentElement m.hmr cfg.tag c (cfg.extend.map fun _ (_ : Nat) => k)
        (afterScript O w m).registry = .ok r ∧
      r.registry = w1.registry ∧ r.element = o.element.bind O.toClass := by
  obtain ⟨_, ⟨hs, h1, h2⟩ | ⟨hs, sv, ext, w2, w3, v, co, hel, hf⟩⟩ := ce_outcome he hc ht
  · refine ⟨0, ⟨(afterScript O w m).registry, none, 0⟩, ?_, by rw [h1], by rw [h2]; rfl⟩
    obtain ⟨hh, t, h3, h4⟩ := (skips_iff _ _ _).mp hs
    simp [defineComponentElement, hh, h3, h4]
  · have hkv := hk v hel
    have hC : (match cfg.extend.map (fun _ (_ : Nat) => k) with
        | some f => f w2.classes.length | none => w2.classes.length) = k := by
      obtain ⟨_, _, this, _⟩ := co.spec
      cases hx : cfg.extend with
      | none =>
        rw [hx] at this
        have e : v = O.ofClass w2.classes.length := this.2
        rw [e, O.toClass_ofClass] at hkv; cases hkv; rfl
      | some x => rfl
    have hreg : (setElement w3 m v).registry = (afterScript O w m).registry := co.good.2.2.2
    refine ⟨w2.classes.length, ⟨w1.registry, some k, if cfg.extend.isSome then 1 else 0⟩, ?_, rfl,
      by rw [hel]; exact hkv.symm⟩
    unfold defineComponentElement
    simp only
    cases htag : cfg.tag with
    | none =>
      rw [htag] at hf; simp only [finish, Prod.mk.injEq] at hf
      rw [← hf.1, hreg]; simp only [Option.isSome_map, Bool.and_false, Bool.false_eq_true, ite_false]
      congr 2
      exact congrArg some hC
    | some t =>
      rw [htag] at hf
      unfold finish at hf
      simp only at hf
      split at hf
      · cases hf; cases ht
      · rename_i w5 u hd
        cases hf
        obtain ⟨k', hk', hn, _, rfl⟩ := define_ok hd
        rw [hreg] at hn
        have := (classOf_lt hk').1
        rw [hkv] at this; cases this
        simp only [hn, hreg, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false,
          Option.isSome_map]
        have hC' := hC
        congr 2
        · exact congrArg (fun x => (t, x) :: _) hC'
        · exact congrArg some hC'

end SvelteElements.Pkg19CustomElements01
