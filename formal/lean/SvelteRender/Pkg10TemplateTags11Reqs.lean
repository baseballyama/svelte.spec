/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the requirements of sec-const-tag-runtime,
  sec-const-tag-server and sec-snippets-children-const, for the model of
  `SvelteRender/Pkg10TemplateTags11.lean`.

  `Reach`: the instances of a component after its creation and any number of updates, each after any assignments;
  `At`: the fragments of an instance, at any depth, with the scope around each and its own scope.

  | Requirement | Theorems |
  |---|---|
  | const.value | `const_value`, `eager_values`, `tagVal_spec`, `tagVal_id`, `pick_bound` |
  | const.reactive | `const_value`, `const_update`, `const_update_new` |
  | const.before-use | `const_value`, `const_position` |
  | const.lazy | `const_runs`, `update_runs`, `first_read`, `no_change`, `write_sig`, `next_spec` |
  | const.legacy-order | `legacy_initializer`, `legacy_refs_before`, `legacy_order`, `legacy_creation`, `legacyOrder_sound`, `legacyOrder_cycle` |
  | const.forward-reference-runes | `forward_reference` |
  | const.forward-reference-runes.lazy | `forward_lazy` |
  | const.server | `server_runs`, `eager_values` |
  | snippet.props.const-reference | `snippet_reference`, `snippet_throws`, `nested_reference` |
  | snippet.props.boundary-const-reference | `boundary_failed`, `boundary_pending`, `const_value`, and `Pkg10TemplateTags11Decl.lean` |

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11Values

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat out asks truthy referenceError)

set_option autoImplicit false

/-! ## Runs of a component -/

/-- Assignments to state variables, in order. -/
def writes (C : Cfg) : List (Nat × Val) → Store → Store
  | [], s => s
  | (n, v) :: ws, s => writes C ws (write C n v s)

/-- The instances of a component with the template `ns`, whose state variables are in the scope `root` and have the
    initial values `σ`: the new instance, and the instance after each update, with the stores. -/
inductive Reach (C : Cfg) (ns : List Nd) (root : Scope) (σ : List Val) : In → Store → Prop
  | mount {i : In} {s : Store} : upF C ns root none (start σ) = (.ok i, s) → Reach C ns root σ i s
  | update {i i' : In} {s s' : Store} (ws : List (Nat × Val)) : Reach C ns root σ i s →
      upF C ns root (some i) (writes C ws s) = (.ok i', s') → Reach C ns root σ i' s'

/-- A scope of an instance script: state variables, and constant values. -/
def Root (env : Scope) : Prop := ∀ e ∈ env, (∃ n, e.2 = .sig n) ∨ ∃ v, e.2 = .value v

section
variable {C : Cfg}

theorem Root.good {s : Store} : ∀ {env : Scope}, Root env → Good s env
  | [], _ => ⟨by simp only [WfS], by simp only [RestS]⟩
  | (x, b) :: env, h => by
    have h1 := Root.good (s := s) (env := env) fun e he => h e (.tail _ he)
    have h2 : WfB s s.cells.length b ∧ Rest s b := by
      rcases h _ (.head _) with ⟨n, h2⟩ | ⟨v, h2⟩ <;> simp only at h2 <;> subst h2 <;> simp [WfB, Rest]
    exact ⟨by simp only [WfS]; exact ⟨h2.1, h1.1⟩, by simp only [RestS]; exact ⟨h2.2, h1.2⟩⟩

theorem start_inv (σ : List Val) : Inv C (start σ) :=
  ⟨fun _ _ _ _ h => by simp [start] at h, fun _ _ _ _ h => by simp [start] at h, fun _ _ => rfl⟩

theorem start_once (σ : List Val) : Once (start σ) := fun _ _ _ _ h => by simp [start] at h

theorem writes_inv : ∀ (ws : List (Nat × Val)) {s : Store}, Inv C s →
    Inv C (writes C ws s) ∧ (writes C ws s).cells = s.cells ∧ (writes C ws s).log = s.log
  | [], _, h => ⟨h, rfl, rfl⟩
  | (n, v) :: ws, s, h => by
    obtain ⟨h1, h2, h3⟩ := writes_inv ws (write_inv h n v)
    obtain ⟨h4, h5⟩ := write_cells (C := C) n v s
    exact ⟨h1, h2.trans h4, h3.trans h5⟩

theorem Good.of_cells {s s' : Store} (h : s'.cells = s.cells) {env : Scope} (hg : Good s env) : Good s' env :=
  hg.mono (fun _ _ _ m hc => ⟨m, by rw [h]; exact hc⟩) (by rw [h]; exact Nat.le_refl _)

theorem upF_spec {ns : List Nd} {env : Scope} {old : Option In} {s : Store} (hi : Inv C s) (hg : Good s env)
    (hw : ∀ i, old = some i → FragOk C (Good s) (tagsOf ns) env (OkL C (Good s) ns) i) :
    Ran C s erase (upF C ns env old s) (puF C ns (look C.late s.vals env) (old.map erase))
      (fun s' i => FragOk C (Good s') (tagsOf ns) env (OkL C (Good s') ns) i) :=
  frag_spec (upL_spec ns) env old s hi hg hw

theorem Reach.ok {ns : List Nd} {root : Scope} {σ : List Val} (hr : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) : Inv C s ∧ FragOk C (Good s) (tagsOf ns) root (OkL C (Good s) ns) i := by
  induction h with
  | mount h =>
    have h1 := upF_spec (ns := ns) (old := none) (start_inv (C := C) σ) hr.good (fun _ h => by cases h)
    rw [h] at h1
    exact ⟨h1.next.inv, h1.ok _ rfl⟩
  | @update i i' s s' ws _ h ih =>
    obtain ⟨h1, h2, _⟩ := writes_inv (C := C) ws ih.1
    have h3 := upF_spec (ns := ns) (old := some i) h1 hr.good (fun _ h => by
      cases h
      exact ih.2.mono (fun e he => he.of_cells h2) (OkL.mono (fun e he => he.of_cells h2) ns))
    rw [h] at h3
    exact ⟨h3.next.inv, h3.ok _ rfl⟩

/-- A part of a template. -/
inductive Part where
  | node (nd : Nd)
  | frag (ns : List Nd)
  | snippet (x : String) (ns : List Nd)

/-- The snippet that a boundary shows instead of its content: `failed`, and on the server `pending`. -/
def Shown (C : Cfg) (kids : List Nd) (b : Bool) (x : String) : Prop :=
  (b = true ∧ x = "failed") ∨ (b = false ∧ x = "pending" ∧ (C.server && hasSnippet "pending" kids) = true)

/-- `At C part env i tags env0 env'`: in the instance `i` of `part` in the scope `env` there is, at some depth, an
    instance of a fragment with the const tags `tags`, in the scope `env0`; its own scope is `env'`. For a snippet
    `failed` or `pending` of a boundary, `tags` are the const tags of the content of the boundary, and the snippet is
    a fragment in `env'`. -/
inductive At (C : Cfg) : Part → Scope → In → List Tag → Scope → Scope → Prop
  | here {ns : List Nd} {env env' : Scope} {kids : List In} : At C (.frag ns) env (.frag env' kids) (tagsOf ns) env env'
  | node {ns : List Nd} {env env' e0 e1 : Scope} {kids : List In} {ts : List Tag} {j : Nat} {nd : Nd} {i : In} :
      ns[j]? = some nd → kids[j]? = some i → At C (.node nd) env' i ts e0 e1 →
      At C (.frag ns) env (.frag env' kids) ts e0 e1
  | el {tag : String} {kids : List Nd} {env e0 e1 : Scope} {f : In} {ts : List Tag} :
      At C (.frag kids) env f ts e0 e1 → At C (.node (.el tag kids)) env (.el tag f) ts e0 e1
  | cons {t : TE} {a b : List Nd} {env e0 e1 : Scope} {f : In} {ts : List Tag} :
      At C (.frag a) env f ts e0 e1 → At C (.node (.ifb t a b)) env (.ifb true f) ts e0 e1
  | alt {t : TE} {a b : List Nd} {env e0 e1 : Scope} {f : In} {ts : List Tag} :
      At C (.frag b) env f ts e0 e1 → At C (.node (.ifb t a b)) env (.ifb false f) ts e0 e1
  | item {coll : TE} {pat : Pat} {idx : Option String} {body : List Nd} {env env' e0 e1 : Scope} {f : In}
      {fs : List In} {ts : List Tag} {j : Nat} : fs[j]? = some (.item env' f) → At C (.frag body) env' f ts e0 e1 →
      At C (.node (.each coll pat idx body)) env (.each fs) ts e0 e1
  | content {uses : List String} {kids : List Nd} {env e0 e1 : Scope} {f : In} {fs : List In} {ts : List Tag}
      {j : Nat} : uses[j]? = some "children" → hasSnippet "children" kids = false → fs[j]? = some f →
      At C (.frag kids) env f ts e0 e1 → At C (.node (.comp uses kids)) env (.comp fs) ts e0 e1
  | prop {uses : List String} {kids : List Nd} {env e0 e1 : Scope} {f : In} {fs : List In} {ts : List Tag}
      {j : Nat} {x : String} : uses[j]? = some x → ¬(x = "children" ∧ hasSnippet "children" kids = false) →
      fs[j]? = some f → At C (.snippet x kids) (knownBinds C (tagsOf kids) ++ env) f ts e0 e1 →
      At C (.node (.comp uses kids)) env (.comp fs) ts e0 e1
  | boundary {kids : List Nd} {env e0 e1 : Scope} {f : In} {ts : List Tag} :
      (C.server && hasSnippet "pending" kids) = false → At C (.frag kids) env f ts e0 e1 →
      At C (.node (.boundary kids)) env (.boundary false f) ts e0 e1
  | copy {kids : List Nd} {env env' : Scope} {l : List In} {b : Bool} {x : String} : Shown C kids b x →
      At C (.node (.boundary kids)) env (.boundary b (.frag env' l)) (tagsOf kids) env env'
  | shown {kids : List Nd} {env env' e0 e1 : Scope} {l : List In} {b : Bool} {x : String} {f : In} {ts : List Tag} :
      Shown C kids b x → l.head? = some f → At C (.snippet x kids) env' f ts e0 e1 →
      At C (.node (.boundary kids)) env (.boundary b (.frag env' l)) ts e0 e1
  | snippet {x : String} {body ns : List Nd} {env e0 e1 : Scope} {f : In} {ts : List Tag} :
      At C (.frag body) env f ts e0 e1 → At C (.snippet x (.snippet x body :: ns)) env f ts e0 e1
  | skip {x : String} {nd : Nd} {ns : List Nd} {env e0 e1 : Scope} {f : In} {ts : List Tag} :
      (∀ body, nd ≠ .snippet x body) → At C (.snippet x ns) env f ts e0 e1 →
      At C (.snippet x (nd :: ns)) env f ts e0 e1

/-- `OkN`, `OkL` or `OkSnippet`. -/
def OkPart (C : Cfg) (G : Scope → Prop) : Part → Scope → In → Prop
  | .node nd => OkN C G nd
  | .frag ns => fun env i => FragOk C G (tagsOf ns) env (OkL C G ns) i
  | .snippet x ns => OkSnippet C G x ns

theorem okL_get {G : Scope → Prop} {env : Scope} : ∀ {ns : List Nd} {is : List In}, OkL C G ns env is →
    ∀ {j : Nat} {nd : Nd} {i : In}, ns[j]? = some nd → is[j]? = some i → OkN C G nd env i
  | [], _, _, j, _, _, h, _ => by simp at h
  | nd :: ns, is, h, j, nd', i, h1, h2 => by
    simp only [OkL] at h
    cases j with
    | zero => cases h1; exact h.1 i (by rw [List.head?_eq_getElem?]; exact h2)
    | succ j => exact okL_get h.2 (j := j) h1 (by simpa using h2)

theorem at_ok {G : Scope → Prop} {part : Part} {env : Scope} {i : In} {ts : List Tag} {e0 e1 : Scope}
    (h : At C part env i ts e0 e1) : OkPart C G part env i → G e1 ∧ ∃ c, e1 = openEnv C c ts e0 := by
  induction h with
  | here => exact fun h => ⟨h.1, h.2.1⟩
  | node h1 h2 _ ih => exact fun h => ih (okL_get h.2.2 h1 h2)
  | el _ ih => intro h; simp only [OkPart, OkN] at h; exact ih (h _ rfl)
  | cons _ ih => intro h; simp only [OkPart, OkN] at h; exact ih (h.1 _ rfl)
  | alt _ ih => intro h; simp only [OkPart, OkN] at h; exact ih (h.2 _ rfl)
  | item h1 _ ih => intro h; simp only [OkPart, OkN] at h; exact ih (h _ _ h1).2.2
  | content h1 h2 h3 _ ih =>
    intro h; simp only [OkPart, OkN] at h
    have := h _ _ _ h1 h3
    rw [ite_eq_left ⟨rfl, h2⟩] at this
    exact ih this
  | prop h1 h2 h3 _ ih =>
    intro h; simp only [OkPart, OkN] at h
    have := h _ _ _ h1 h3
    rw [ite_eq_right h2] at this
    exact ih this
  | boundary h1 _ ih => intro h; simp only [OkPart, OkN] at h; exact ih (h.1 _ rfl h1)
  | copy h1 =>
    intro h; simp only [OkPart, OkN] at h
    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _, h1⟩
    · exact ⟨(h.2.1 _ rfl).1, (h.2.1 _ rfl).2.1⟩
    · exact ⟨(h.2.2 _ rfl h1).1, (h.2.2 _ rfl h1).2.1⟩
  | shown h1 h2 _ ih =>
    intro h; simp only [OkPart, OkN] at h
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1⟩
    · exact ih ((h.2.1 _ rfl).2.2 _ h2)
    · exact ih ((h.2.2 _ rfl h1).2.2 _ h2)
  | snippet _ ih =>
    intro h; simp only [OkPart, OkSnippet, ite_true] at h; exact ih h
  | @skip x nd ns _ _ _ _ _ h1 _ ih =>
    intro h
    refine ih ?_
    simp only [OkPart] at h ⊢
    cases nd with
    | snippet y body =>
      simp only [OkSnippet] at h
      rwa [ite_eq_right (fun hy => h1 body (by rw [hy]))] at h
    | _ => simp only [OkSnippet] at h; exact h

/-- Every fragment of a reachable instance has the scope of EvaluateConstTags. -/
theorem Reach.at {ns : List Nd} {root : Scope} {σ : List Val} (hr : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {ts : List Tag} {e0 e1 : Scope} (ha : At C (.frag ns) root i ts e0 e1) :
    Inv C s ∧ Good s e1 ∧ ∃ c, e1 = openEnv C c ts e0 := ⟨(h.ok hr).1, at_ok ha (h.ok hr).2⟩

/-! ## Values -/

/-- The value of an expression depends only on the names that it references. -/
theorem evalP_reads {ρ ρ' : PEnv} {e : TE} (h : ∀ y ∈ refs e, ρ y = ρ' y) : evalP ρ e = evalP ρ' e := by
  have h1 := tagVal_congr (ρ := ρ) (ρ' := ρ') (d := ⟨none, .id "x", e⟩) (fun y hy => h y (by
    have := reads_only (only_prog _) y hy
    simpa [Tag.refs, patRefs] using this)) "x"
  rwa [tagVal_id, tagVal_id] at h1

theorem evalS_name {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env) (x : String) :
    (evalS C env (.var x) s).1 = look C.late s.vals env x := by
  have h := (evalS_spec (e := .var x) hi hg).value
  have h1 : evalP (look C.late s.vals env) (.var x) = look C.late s.vals env x := by
    simp only [evalP, exprP, SvelteRender.Pkg09ControlFlow06.evalE, SvelteRender.Pkg09ControlFlow06.askQ, out, answers]
    cases look C.late s.vals env x <;> rfl
  rw [h1] at h
  rw [← h]
  cases (evalS C env (.var x) s).1 <;> rfl

theorem open_value {env0 : Scope} {σ : Nat → Val} {c : Nat} {tags pre post : List Tag} {d : Tag}
    (hc : C.legacy = true → ¬ Cyclic tags) (hn : (namesOf tags).Nodup) (ho : C.order tags = pre ++ d :: post)
    (hr : ∀ y, ReadsName (look C.late σ (openEnv C c tags env0)) d.prog y → y ∉ namesOf (d :: post))
    {x : String} (hx : x ∈ d.names) : look C.late σ (openEnv C c tags env0) x =
      tagVal (look C.late σ (openEnv C c tags env0)) d x := by
  have hn' : (namesOf (pre ++ d :: post)).Nodup := ho ▸ (order_names hc).nodup_iff.mpr hn
  rw [look_openEnv, scopeP, ho] at hr ⊢
  exact foldl_value _ hn' hr hx

/-- **[const.value], [const.reactive], [const.before-use], [snippet.props.boundary-const-reference]** In every
    instance that a component reaches, after any assignments (`s'`) and at any place: reading the name `x` of the
    const tag `d` in the scope of its fragment, which is the scope of all nodes of the fragment, those before the tag
    included, yields the value that destructuring the value of the initializer with the pattern gives to `x`
    (`tagVal_spec`), for the present values of what the initializer reads in this scope. The fragment can also be the
    snippet `failed` or `pending` of a boundary (`At.copy`). Not covered is a read of a const tag that is evaluated
    later (`hr`), which `forward_reference`, `forward_lazy` and `legacy_order` are about; two const tags of a fragment
    never declare the same name (`hn`), and in legacy mode there is no cycle (`hc`): these are compile errors. -/
theorem const_value {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {tags : List Tag} {env0 env : Scope} (ha : At C (.frag ns) root i tags env0 env)
    (ws : List (Nat × Val)) (hc : C.legacy = true → ¬ Cyclic tags) (hn : (namesOf tags).Nodup)
    {pre post : List Tag} {d : Tag} (ho : C.order tags = pre ++ d :: post)
    (hr : ∀ y, ReadsName (look C.late (writes C ws s).vals env) d.prog y → y ∉ namesOf (d :: post))
    {x : String} (hx : x ∈ d.names) :
    (evalS C env (.var x) (writes C ws s)).1 = tagVal (look C.late (writes C ws s).vals env) d x := by
  obtain ⟨h1, h2, c, rfl⟩ := h.at hroot ha
  obtain ⟨h3, h4, _⟩ := writes_inv ws h1
  rw [evalS_name h3 (h2.of_cells h4)]
  exact open_value hc hn ho hr hx

/-- The other names of the fragment have the values of the scope around it. -/
theorem const_outer {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {tags : List Tag} {env0 env : Scope} (ha : At C (.frag ns) root i tags env0 env)
    (hc : C.legacy = true → ¬ Cyclic tags) {x : String} (hx : x ∉ namesOf tags) (σ' : Nat → Val) :
    look C.late σ' env x = look C.late σ' env0 x := by
  obtain ⟨_, _, c, rfl⟩ := h.at hroot ha
  rw [look_openEnv]
  exact scopeP_other C (fun h => hx ((order_names hc).mem_iff.mp h)) _

/-- **[const.reactive]** After any assignments, an update gives the instance (without its scopes) in which each part has
    the value for the present values of the const tags: `puF` evaluates the initializers anew, whatever the
    deriveds have kept. If it throws, `puF` throws the same. -/
theorem const_update {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) (ws : List (Nat × Val)) :
    (upF C ns root (some i) (writes C ws s)).1.map erase =
      puF C ns (look C.late (writes C ws s).vals root) (some (erase i)) := by
  obtain ⟨h1, h2⟩ := h.ok hroot
  obtain ⟨h3, h4, _⟩ := writes_inv ws h1
  exact (upF_spec h3 hroot.good fun _ h => by
    cases h; exact h2.mono (fun e he => he.of_cells h4) (OkL.mono (fun e he => he.of_cells h4) ns)).value

/-- **[const.reactive]** The update shows what a component shows that is created with the present values `σ'` of the state
    variables: the HTML is the same (unless a boundary shows its snippet `failed`, which it then keeps). -/
theorem const_update_new {ns : List Nd} {root : Scope} {σ σ' : List Val} (hroot : Root root) {i j : In} {s t : Store}
    (h : Reach C ns root σ i s) (ws : List (Nat × Val)) (hσ : (start σ').vals = (writes C ws s).vals)
    (hj : upF C ns root none (start σ') = (.ok j, t)) (hi : healthy (erase i)) (hj' : healthy (erase j)) :
    ∃ i', (upF C ns root (some i) (writes C ws s)).1 = .ok i' ∧ view i' = view j := by
  have h1 := const_update hroot h ws
  have h2 := (upF_spec (ns := ns) (old := none) (start_inv (C := C) σ') hroot.good (fun _ h => by cases h)).value
  rw [hj, hσ] at h2
  have h3 := withScopeP_same (C := C) (puL_old ns) _ (some (erase i)) (erase j) (fun _ h => by cases h; exact hi) hj'
    h2.symm
  rw [show puF C ns (look C.late (writes C ws s).vals root) (some (erase i)) = .ok (erase j) from h3] at h1
  cases h4 : (upF C ns root (some i) (writes C ws s)).1 with
  | error e => rw [h4] at h1; cases h1
  | ok i' =>
    rw [h4] at h1
    refine ⟨i', rfl, ?_⟩
    have := Except.ok.inj h1
    rw [← viewP_erase, ← viewP_erase, this]

/-- A node that is no const tag. -/
def isConst : Nd → Bool
  | .const _ => true
  | _ => false

theorem puL_strip : ∀ (ns : List Nd) (ρ : PEnv), (puL C ns ρ []).map viewPL =
    (puL C (ns.filter fun nd => !isConst nd) ρ []).map viewPL
  | [], _ => rfl
  | nd :: ns, ρ => by
    have ih := puL_strip ns ρ
    cases h : isConst nd with
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← ih]
      cases nd <;> simp only [isConst] at h <;> try cases h
      simp only [puL, puN, bindE, List.tail_nil]
      cases puL C ns ρ [] with
      | error e => rfl
      | ok xs => simp [Except.map, viewPL, viewP]
    | false =>
      simp only [List.filter_cons, h, Bool.not_false, ite_true, puL, List.tail_nil]
      cases puN C nd ρ ([] : List Pi).head? with
      | error e => rfl
      | ok x =>
        simp only [bindE]
        cases h1 : puL C ns ρ [] <;> cases h2 : puL C (ns.filter fun nd => !isConst nd) ρ [] <;>
          rw [h1, h2] at ih <;> simp only [Except.map, viewPL] at ih ⊢ <;> first
          | exact ih
          | (rw [Except.ok.inj ih])
          | cases ih

/-- **[const.before-use]** Where the const tags stand among the other nodes of a fragment does not matter: two
    fragments with the same const tags, in the same order, and the same other nodes, in the same order, show the same
    HTML, or throw the same exception. So a node can read a const tag that follows it. -/
theorem const_position {ns ns' : List Nd} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env)
    (ht : tagsOf ns = tagsOf ns')
    (hr : (ns.filter fun nd => !isConst nd) = ns'.filter fun nd => !isConst nd) :
    (upF C ns env none s).1.map view = (upF C ns' env none s).1.map view := by
  have h : ∀ ms : List Nd, (upF C ms env none s).1.map view =
      bindE (openP C C.eager (tagsOf ms) (look C.late s.vals env)) fun ρ' =>
        (puL C (ms.filter fun nd => !isConst nd) ρ' []).map viewPL := fun ms => by
    have h1 := (upF_spec (ns := ms) (old := none) hi hg (fun _ h => by cases h)).value
    have h2 : (upF C ms env none s).1.map view = ((upF C ms env none s).1.map erase).map viewP := by
      cases (upF C ms env none s).1 with
      | error e => rfl
      | ok i => simp only [Except.map, viewP_erase]
    rw [h2, h1]
    simp only [puF, withScopeP, Option.map]
    cases openP C C.eager (tagsOf ms) (look C.late s.vals env) with
    | error e => rfl
    | ok ρ' =>
      simp only [bindE]
      rw [← puL_strip ms ρ']
      cases puL C ms ρ' [] with
      | error e => rfl
      | ok xs => simp only [Except.map, viewP]
  rw [h ns, h ns', ht, hr]

/-! ## Runs of the initializers -/

/-- **[const.lazy]** In every store that a component reaches, the initializer of each const tag has run at most once more
    than the names that it references have changed (`verS`: for a state variable the number of assignments of another
    value, `write_sig`; for a name of a const tag the number of runs that gave another value, `next_spec`). -/
theorem const_runs {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {c : Nat} {d : Tag} {env : Scope} {m : Option Memo}
    (hc : s.cells[c]? = some (.live d env m)) : s.runs c ≤ 1 + changes d (verS C s env) := by
  have h1 := (h.ok hroot).1.memo c d env m hc
  cases m with
  | none => simp only [MemoOk] at h1; omega
  | some m =>
    obtain ⟨_, _, _, sn, h2, _, h3⟩ := h1
    exact Nat.le_trans h3 (Nat.add_le_add_left (sum_le _ _ h2 _) 1)

theorem lookup_append_map {f : String → Bnd} {env : Scope} : ∀ (xs : List String) (x : String),
    (xs.map (fun x => (x, f x)) ++ env).lookup x = if x ∈ xs then some (f x) else env.lookup x
  | [], x => by simp
  | y :: xs, x => by
    simp only [List.map_cons, List.cons_append, List.lookup_cons, lookup_append_map xs x, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · simp [h, show (x == y) = false by simpa using h]

theorem lookup_scopeAfter : ∀ (post : List Tag) (c : Nat) (env : Scope) (x : String), x ∉ namesOf post →
    (scopeAfter c post env).lookup x = env.lookup x
  | [], _, _, _, _ => rfl
  | d :: post, c, env, x, h => by
    simp only [namesOf, List.flatMap_cons, List.mem_append, not_or] at h
    rw [scopeAfter, lookup_scopeAfter post _ _ x h.2, binds, lookup_append_map (f := fun x => .tag c d x env),
      ite_eq_right h.1]

theorem lookup_tag {d : Tag} {post : List Tag} {x : String} (hx : x ∈ d.names) (hp : x ∉ namesOf post) :
    ∀ (pre : List Tag) (c : Nat) (env : Scope), ∃ e,
      (scopeAfter c (pre ++ d :: post) env).lookup x = some (.tag (c + pre.length) d x e)
  | [], c, env => ⟨env, by
      rw [List.nil_append, scopeAfter, lookup_scopeAfter post _ _ x hp, binds,
        lookup_append_map (f := fun x => .tag c d x env), ite_eq_left hx]; rfl⟩
  | p :: pre, c, env => by
    obtain ⟨e, h⟩ := lookup_tag hx hp pre (c + 1) (binds c p env ++ env)
    exact ⟨e, by
      rw [List.cons_append, scopeAfter, h, List.length_cons, show c + 1 + pre.length = c + (pre.length + 1) by omega]⟩

theorem validS_lookup {s : Store} {x : String} {n : Nat} {b : Bnd} : ∀ {env : Scope}, ValidS s env x n →
    env.lookup x = some b → Valid s b n
  | [], _, h => by cases h
  | (y, b') :: env, h, hb => by
    simp only [ValidS] at h
    rw [List.lookup_cons] at hb
    by_cases hy : y = x
    · subst hy; rw [ite_eq_left rfl] at h; simp at hb; exact hb ▸ h
    · rw [ite_eq_right hy] at h
      rw [show (x == y) = false by simpa using Ne.symm hy] at hb
      exact validS_lookup h hb

theorem evalS_var (env : Scope) (x : String) (s : Store) :
    evalS C env (.var x) s = (getS C env x s).andThen fun nv s => (nv.2, s) := by
  simp only [evalS, exprP, SvelteRender.Pkg09ControlFlow06.evalE, SvelteRender.Pkg09ControlFlow06.askQ, runP]
  generalize getS C env x s = r
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => rfl
  | ok nv =>
    obtain ⟨n, v⟩ := nv
    cases v <;> rfl

/-- **[const.lazy]** When a binding of the const tag has been read, the initializer has run, whether it gave a value or
    threw (`r`), and a second read gives the same without a run: it changes neither the log nor anything else. -/
theorem first_read {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {tags : List Tag} {env0 env : Scope} (ha : At C (.frag ns) root i tags env0 env)
    (hc : C.legacy = true → ¬ Cyclic tags) (hn : (namesOf tags).Nodup) {d : Tag} (hd : d ∈ tags) {x : String}
    (hx : x ∈ d.names) : ∃ (r : Except Val Val) (s' : Store), evalS C env (.var x) s = (r, s') ∧
      (∃ c e m, s'.cells[c]? = some (.live d e (some m)) ∧ 1 ≤ s'.runs c) ∧ evalS C env (.var x) s' = (r, s') := by
  obtain ⟨h1, h2, c, rfl⟩ := h.at hroot ha
  have h3 := getS_spec (C := C) (openEnv C c tags env0) s.cells.length s h1 h2.1 x
  obtain ⟨nv, h0⟩ := getS_total (C := C) (openEnv C c tags env0) s.cells.length s h1 h2.1 h2.2 x
  rw [evalS_var]
  generalize getS C (openEnv C c tags env0) x s = r at h3 h0
  obtain ⟨r, s1⟩ := r
  simp only at h0
  subst h0
  obtain ⟨n, w⟩ := nv
  obtain ⟨h4, h5⟩ := h3.ok n w rfl
  simp only at h4 h5
  refine ⟨w, s1, rfl, ?_, by
    rw [evalS_var, valid_getS h3.inv _ _ x n w (h3.quiet.toRel.wfS h2.1) h5 h4]; rfl⟩
  obtain ⟨pre, post, h8⟩ := List.append_of_mem ((mem_order hc).mem_iff.mpr hd)
  have hn' : (namesOf (pre ++ d :: post)).Nodup := h8 ▸ (order_names hc).nodup_iff.mpr hn
  have hp : x ∉ namesOf post := by
    simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hn' ⊢
    exact fun h => (List.nodup_append.mp (List.nodup_append.mp hn').2.1).2.2 x hx x h rfl
  obtain ⟨e, h9⟩ := lookup_tag hx hp pre c (lates c (C.order tags) ++ env0)
  rw [openEnv, h8] at h5
  rw [h8] at h9
  have h7 := validS_lookup h5 h9
  simp only [Valid] at h7
  obtain ⟨m, h10, _⟩ := h7
  exact ⟨_, e, m, h10, (h3.inv.memo _ _ _ _ h10).2.2.1⟩

/-- **[const.lazy]** In one update (after any assignments `ws`, also if it throws) each initializer runs at most once
    (`Nodup`), and one that has run before runs again only if something that its last run read is not up to date with
    that run (`ValidS`): a state variable has another version (`write_sig`), or a const tag has another version or
    depends, itself, on something that has changed. -/
theorem update_runs {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) (ws : List (Nat × Val)) : ∃ l : List (Nat × Option String),
      (upF C ns root (some i) (writes C ws s)).2.log = s.log ++ l ∧ (l.map (·.1)).Nodup ∧
      ∀ e ∈ l, ∀ d env m, s.cells[e.1]? = some (.live d env (some m)) →
        ∃ dep ∈ m.deps, ¬ ValidS (writes C ws s) env dep.1 dep.2.1 := by
  obtain ⟨h1, h2⟩ := h.ok hroot
  obtain ⟨h3, h4, h5⟩ := writes_inv ws h1
  have h6 := upF_spec (ns := ns) (old := some i) h3 hroot.good fun _ h => by
    cases h; exact h2.mono (fun e he => he.of_cells h4) (OkL.mono (fun e he => he.of_cells h4) ns)
  obtain ⟨l, h7, h8, _, h9⟩ := h6.next.rel.log
  refine ⟨l, by rw [h7, h5], h8, fun e he d env m hm => Classical.byContradiction fun hv => ?_⟩
  rw [← h4] at hm
  refine h9 e he (e.1 + 1) d "" env m.ver ?_ ?_
  · simp only [WfB]; exact ⟨Nat.lt_succ_self _, ⟨_, hm⟩, h3.wf _ _ _ _ hm⟩
  · simp only [Valid]
    exact ⟨m, hm, rfl, fun dep hd => Classical.byContradiction fun h => hv ⟨dep, hd, h⟩⟩

/-- **[const.lazy]** An assignment of the value that a state variable has, and in runes mode no other, is no change: the
    store stays the same, so no initializer runs because of it. -/
theorem no_change (n : Nat) (v : Val) (s : Store) (h : C.eqv (s.vals n) v = true) : write C n v s = s :=
  ite_eq_left h

/-- **[const.lazy], [const.forward-reference-runes.lazy]** On the client outside development mode the creation of the
    const tags of a fragment never throws and runs nothing: an initializer first runs when a binding is read. -/
theorem creation_lazy (tags : List Tag) {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env) :
    (∃ env', (declare C false tags env s).1 = .ok env') ∧ (declare C false tags env s).2.log = s.log := by
  obtain ⟨_, _, _, h1, _, l, h2, h3⟩ := declare_spec (eager := false) (tags := tags) hi hg
  simp only [Bool.false_eq_true, ite_false] at h3
  refine ⟨?_, by rw [h2, h3, List.append_nil]⟩
  cases h4 : (declare C false tags env s).1 with
  | ok env' => exact ⟨env', rfl⟩
  | error e => rw [h4] at h1; simp [openP, Except.map] at h1

/-! ## Reads of later const tags -/

theorem runAll_append : ∀ (pre : List Tag) (ρ : PEnv) (post : List Tag), runAll ρ pre = .ok () →
    runAll ρ (pre ++ post) = runAll (pre.foldl bindTag ρ) post
  | [], _, _, _ => rfl
  | d :: pre, ρ, post, h => by
    simp only [runAll, List.cons_append] at h ⊢
    cases h1 : out (answers ρ) d.prog with
    | error e => rw [h1] at h; cases h
    | ok V => rw [h1] at h; exact runAll_append pre _ post h

/-- The scope in which the const tag after `pre` runs when the const tags `tags` of a fragment are created: the names
    of the const tags that have not run are not initialized. -/
def creationScope (tags pre : List Tag) (ρ : PEnv) : PEnv :=
  pre.foldl bindTag (latesP (fun _ => .error referenceError) tags ρ)

/-- **[const.forward-reference-runes]** In runes mode, on the server and on the client in development mode: if the
    initializer (or the pattern) of the const tag `d` reads a name `y` of a const tag that follows it, the creation of
    the fragment, wherever it is, throws a ReferenceError; `hpre`: the const tags before `d` do not throw. The enclosing
    scope may declare `y`, too. -/
theorem forward_reference {ns : List Nd} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env)
    (hrunes : C.legacy = false) (he : C.server = true ∨ C.dev = true) {pre post : List Tag} {d : Tag}
    (ht : tagsOf ns = pre ++ d :: post) (hn : (namesOf (tagsOf ns)).Nodup)
    (hpre : runAll (creationScope (tagsOf ns) [] (look C.late s.vals env)) pre = .ok ())
    {y : String} (hy : y ∈ namesOf post)
    (hr : ReadsName (creationScope (tagsOf ns) pre (look C.late s.vals env)) d.prog y) :
    (upF C ns env none s).1 = .error referenceError := by
  have h1 := (upF_spec (ns := ns) (old := none) hi hg (fun _ h => by cases h)).value
  have h2 : C.eager = true := by unfold Cfg.eager; rcases he with h | h <;> simp [h]
  have h3 : creationScope (tagsOf ns) pre (look C.late s.vals env) y = .error referenceError := by
    unfold creationScope
    rw [foldl_other pre _ fun hp => ?_, latesP_name ?_]
    · rw [ht]; simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hy ⊢
      exact List.mem_append_right _ (List.mem_append_right _ hy)
    · rw [ht] at hn
      simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hn hp hy
      exact (List.nodup_append.mp hn).2.2 y hp y (List.mem_append_right _ hy) rfl
  have h4 : eagerP (tagsOf ns) (look C.late s.vals env) = .error referenceError := by
    unfold eagerP
    simp only [creationScope, List.foldl_nil] at hpre
    have h5 := runAll_append pre _ (d :: post) hpre
    rw [← ht] at h5
    rw [h5, runAll]
    rw [show out (answers (pre.foldl bindTag (latesP (fun _ => .error referenceError) (tagsOf ns)
      (look C.late s.vals env)))) d.prog = .error referenceError from reads_error hr h3]
  have h5 : puF C ns (look C.late s.vals env) none = .error referenceError := by
    simp only [puF, withScopeP, openP, h2, ite_true, Cfg.order, hrunes, Bool.false_eq_true, ite_false, h4, Except.map,
      bindE]
  rw [show (none : Option In).map erase = none from rfl, h5] at h1
  cases h6 : (upF C ns env none s).1 with
  | error e => rw [h6] at h1; exact congrArg Except.error (Except.error.inj h1)
  | ok i => rw [h6] at h1; cases h1

/-- **[const.forward-reference-runes.lazy]** On the client outside development mode, the creation of a fragment, wherever
    it is, gives what its nodes give, and throws only what they throw, in the scope `scopeP`: there, while the const
    tag `d` runs, each name of a const tag that follows it has some value (`unspec`, about which nothing is assumed),
    and no exception. So a read of it is no ReferenceError. -/
theorem forward_lazy {ns : List Nd} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env)
    (hrunes : C.legacy = false) (hc : C.server = false) (hd : C.dev = false) {pre post : List Tag} {d : Tag}
    (ht : tagsOf ns = pre ++ d :: post) (hn : (namesOf (tagsOf ns)).Nodup) :
    (upF C ns env none s).1.map erase =
      bindE (puL C ns (scopeP C (tagsOf ns) (look C.late s.vals env)) []) (fun ks => .ok (.frag ks)) ∧
    ∃ ρ : PEnv, (∀ y ∈ namesOf post, ρ y = .ok (C.unspec y)) ∧
      ∀ x ∈ d.names, scopeP C (tagsOf ns) (look C.late s.vals env) x = tagVal ρ d x := by
  have h1 := (upF_spec (ns := ns) (old := none) hi hg (fun _ h => by cases h)).value
  have h2 : C.eager = false := by simp [Cfg.eager, hc, hd]
  refine ⟨?_, pre.foldl bindTag (latesP (fun x => .ok (C.unspec x)) (tagsOf ns) (look C.late s.vals env)),
    fun y hy => ?_, fun x hx => ?_⟩
  · rw [h1]
    simp only [puF, withScopeP, openP, h2, Bool.false_eq_true, ite_false, Cfg.order, hrunes, Option.map, bindE]
  · rw [foldl_other pre _ fun hp => ?_, latesP_name ?_]
    · rw [ht]; simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hy ⊢
      exact List.mem_append_right _ (List.mem_append_right _ hy)
    · rw [ht] at hn
      simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hn hp hy
      exact (List.nodup_append.mp hn).2.2 y hp y (List.mem_append_right _ hy) rfl
  · rw [ht] at hn
    have hp : x ∉ namesOf post := by
      simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hn ⊢
      exact fun h => (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2 x hx x h rfl
    unfold scopeP
    generalize latesP (fun x => .ok (C.unspec x)) (tagsOf ns) (look C.late s.vals env) = ρ0
    rw [ht, List.foldl_append, List.foldl_cons, foldl_other post _ hp]
    simp only [bindTag, ite_eq_left hx]

/-! ## Legacy mode -/

/-- In the order of LegacyTagOrder, no initializer references its own const tag or a later one. -/
theorem legacy_refs {tags pre post : List Tag} {d : Tag} (hl : C.legacy = true) (hc : ¬ Cyclic tags)
    (hn : (namesOf tags).Nodup) (ho : C.order tags = pre ++ d :: post) :
    ∀ y ∈ refs d.init, y ∉ namesOf (d :: post) := by
  intro y hy hm
  have hn' : (namesOf (pre ++ d :: post)).Nodup := ho ▸ (order_names fun _ => hc).nodup_iff.mpr hn
  obtain ⟨l, h1⟩ := legacyOrder_cycle hc
  obtain ⟨_, _, h2⟩ := legacyOrder_sound h1
  simp only [Cfg.order, hl, ite_true, h1] at ho
  obtain ⟨l1, l2, h3, h4, h5⟩ := List.filterMap_eq_append_iff.mp ho
  obtain ⟨l3, i, l4, h6, h7, h8, h9⟩ := List.filterMap_eq_cons_iff.mp h5
  obtain ⟨u, hu, hyu⟩ := List.mem_flatMap.mp hm
  have hut : u ∈ tags := by
    have h10 : u ∈ l.filterMap (tags[·]?) := by rw [ho]; exact List.mem_append_right _ hu
    obtain ⟨j, _, h11⟩ := List.mem_filterMap.mp h10
    exact List.mem_of_getElem? h11
  cases h10 : tags.findIdx? (·.names.contains y) with
  | none =>
    rw [List.findIdx?_eq_none_iff] at h10
    simpa [hyu] using h10 u hut
  | some j =>
    have h11 : j ∈ tagDeps tags i := by
      simp only [tagDeps, h8]
      exact List.mem_filterMap.mpr ⟨y, hy, h10⟩
    have h12 := h2 (l1 ++ l3) i l4 (by rw [h3, h6]; simp) j h11
    obtain ⟨hj, h13, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h10
    have h14 : tags[j] ∈ pre := by
      rcases List.mem_append.mp h12 with h12 | h12
      · rw [← h4]; exact List.mem_filterMap.mpr ⟨j, h12, List.getElem?_eq_getElem hj⟩
      · have := h7 j h12; rw [List.getElem?_eq_getElem hj] at this; cases this
    have h15 : y ∈ namesOf pre := List.mem_flatMap.mpr ⟨_, h14, by simpa using h13⟩
    simp only [namesOf, List.flatMap_append] at hn' h15 hm
    exact (List.nodup_append.mp hn').2.2 y h15 y hm rfl

/-- **[const.legacy-order]** In the order of LegacyTagOrder every const tag of the fragment that an initializer references
    has been evaluated before it, wherever it stands. -/
theorem legacy_refs_before {tags pre post : List Tag} {d : Tag} (hl : C.legacy = true) (hc : ¬ Cyclic tags)
    (hn : (namesOf tags).Nodup) (ho : C.order tags = pre ++ d :: post) :
    ∀ y ∈ refs d.init, y ∈ namesOf tags → y ∈ namesOf pre := by
  intro y hy hm
  have h1 : y ∈ namesOf (pre ++ d :: post) := ho ▸ (order_names (C := C) fun _ => hc).mem_iff.mpr hm
  simp only [namesOf, List.flatMap_append] at h1 ⊢
  exact (List.mem_append.mp h1).resolve_right (legacy_refs hl hc hn ho y hy)

/-- **[const.legacy-order]** In legacy mode, in every fragment of every reachable instance, after any assignments, the
    initializer of every const tag, wherever it stands, has the value that it has in the scope with all const tags of
    the fragment, those that follow it included; `ρ` is the scope in which the tag is evaluated, and `tagVal_spec` says
    how the names get their values from the initializer. Nothing is assumed about the patterns. -/
theorem legacy_initializer {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {tags : List Tag} {env0 env : Scope} (ha : At C (.frag ns) root i tags env0 env)
    (ws : List (Nat × Val)) (hl : C.legacy = true) (hc : ¬ Cyclic tags) (hn : (namesOf tags).Nodup)
    {d : Tag} (hd : d ∈ tags) : ∃ ρ : PEnv,
      (∀ x ∈ d.names, (evalS C env (.var x) (writes C ws s)).1 = tagVal ρ d x) ∧
      evalP ρ d.init = evalP (look C.late (writes C ws s).vals env) d.init := by
  obtain ⟨pre, post, ho⟩ := List.append_of_mem ((mem_order (C := C) fun _ => hc).mem_iff.mpr hd)
  have hn' : (namesOf (pre ++ d :: post)).Nodup := ho ▸ (order_names (C := C) fun _ => hc).nodup_iff.mpr hn
  obtain ⟨h1, h2, c, rfl⟩ := h.at hroot ha
  obtain ⟨h3, h4, _⟩ := writes_inv ws h1
  generalize hρ0 : latesP (fun x => .ok (C.unspec x)) (C.order tags) (look C.late (writes C ws s).vals env0) = ρ0
  have h5 : look C.late (writes C ws s).vals (openEnv C c tags env0) =
      post.foldl bindTag (bindTag (pre.foldl bindTag ρ0) d) := by
    rw [look_openEnv, scopeP, hρ0, ho, List.foldl_append, List.foldl_cons]
  refine ⟨pre.foldl bindTag ρ0, fun x hx => ?_, evalP_reads fun y hy => ?_⟩
  · rw [evalS_name h3 (h2.of_cells h4), h5, foldl_other post _ fun hp => ?_]
    · simp only [bindTag, ite_eq_left hx]
    · simp only [namesOf, List.flatMap_append, List.flatMap_cons] at hn' hp
      exact (List.nodup_append.mp (List.nodup_append.mp hn').2.1).2.2 x hx x hp rfl
  · have h6 := legacy_refs hl hc hn ho y hy
    simp only [namesOf, List.flatMap_cons, List.mem_append, not_or] at h6
    rw [h5, foldl_other post _ h6.2]
    simp only [bindTag, ite_eq_right h6.1]

/-- The default values and the computed keys of the patterns read no const tag of the fragment that is evaluated later;
    LegacyTagOrder looks only at the initializers (sec-legacytagorder). -/
def PatternsOk (C : Cfg) (tags : List Tag) : Prop := ∀ pre d post, C.order tags = pre ++ d :: post →
  ∀ y ∈ patRefs d.pat, y ∉ namesOf (d :: post)

theorem legacy_noForward {tags pre post : List Tag} {d : Tag} (hl : C.legacy = true) (hc : ¬ Cyclic tags)
    (hn : (namesOf tags).Nodup) (hp : PatternsOk C tags) (ho : C.order tags = pre ++ d :: post) :
    ∀ y ∈ d.refs, y ∉ namesOf (d :: post) := fun y hy => by
  rcases List.mem_append.mp hy with hy | hy
  · exact legacy_refs hl hc hn ho y hy
  · exact hp pre d post ho y hy

/-- **[const.legacy-order]** In legacy mode, in every fragment (an if block, an item, a component, a boundary, at any
    depth) of every reachable instance, every const tag, wherever it stands, has the value of its initializer in the
    scope of the fragment, whose names are all const tags of the fragment, those that follow it included. -/
theorem legacy_order {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {tags : List Tag} {env0 env : Scope} (ha : At C (.frag ns) root i tags env0 env)
    (ws : List (Nat × Val)) (hl : C.legacy = true) (hc : ¬ Cyclic tags) (hn : (namesOf tags).Nodup)
    (hp : PatternsOk C tags) {d : Tag} (hd : d ∈ tags) {x : String} (hx : x ∈ d.names) :
    (evalS C env (.var x) (writes C ws s)).1 = tagVal (look C.late (writes C ws s).vals env) d x := by
  obtain ⟨pre, post, ho⟩ := List.append_of_mem ((mem_order (C := C) fun _ => hc).mem_iff.mpr hd)
  exact const_value hroot h ha ws (fun _ => hc) hn ho
    (fun y hy => legacy_noForward hl hc hn hp ho y (reads_only (only_prog d) y hy)) hx

/-- If the initializers have values in the scope of the fragment, and none reads a later const tag, the runs at the
    creation complete. -/
theorem runAll_ok {ds : List Tag} {ρ r : PEnv} (hn : (namesOf ds).Nodup)
    (hr : ∀ pre d post, ds = pre ++ d :: post → ∀ y ∈ d.refs, y ∉ namesOf (d :: post))
    (hv : ∀ d ∈ ds, ∃ V, out (answers (ds.foldl bindTag (latesP r ds ρ))) d.prog = .ok V) :
    ∀ (post pre : List Tag), ds = pre ++ post →
      (∀ y, y ∉ namesOf post → pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ) y =
        ds.foldl bindTag (latesP r ds ρ) y) →
      runAll (pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ)) post = .ok ()
  | [], _, _, _ => rfl
  | d :: post, pre, hds, ha => by
    obtain ⟨V, h1⟩ := hv d (by rw [hds]; simp)
    have h2 : ∀ y ∈ d.refs, pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ) y =
        ds.foldl bindTag (latesP r ds ρ) y := fun y hy => ha y (hr pre d post hds y hy)
    have h3 : out (answers (pre.foldl bindTag (latesP (fun _ => .error referenceError) ds ρ))) d.prog = .ok V := by
      rw [← h1]; exact out_reads fun y hy => h2 y (reads_only (only_prog d) y hy)
    simp only [runAll, h3]
    have h4 := runAll_ok hn hr hv post (pre ++ [d]) (by rw [hds, List.append_assoc]; rfl) (fun y hy => ?_)
    · rwa [List.foldl_append] at h4
    · rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, bindTag]
      split
      · rename_i hyd
        have h5 := foldl_value (pre := pre) (post := post) (d := d) (latesP r ds ρ) (hds ▸ hn)
          (fun z hz => hr pre d post hds z (reads_only (only_prog d) z hz)) hyd
        rw [← hds] at h5
        rw [h5, tagVal, tagVal, h3, h1]
      · rename_i hyd
        exact ha y (by simp only [namesOf, List.flatMap_cons, List.mem_append, not_or]; exact ⟨hyd, hy⟩)

/-- **[const.legacy-order]** In legacy mode the creation of the const tags does not throw because of a reference to a const
    tag that follows: it completes, also on the server and in development mode, if each initializer has a value in the
    scope with all const tags of the fragment. -/
theorem legacy_creation {eager : Bool} {tags : List Tag} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env)
    (hl : C.legacy = true) (hc : ¬ Cyclic tags) (hn : (namesOf tags).Nodup) (hp : PatternsOk C tags)
    (hv : ∀ d ∈ tags, ∃ V, out (answers (scopeP C (C.order tags) (look C.late s.vals env))) d.prog = .ok V) :
    ∃ env', (declare C eager tags env s).1 = .ok env' := by
  have h1 := (declare_spec (eager := eager) (tags := tags) hi hg).2.2.2.1
  have hn' : (namesOf (C.order tags)).Nodup := (order_names fun _ => hc).nodup_iff.mpr hn
  have h2 : eagerP (C.order tags) (look C.late s.vals env) = .ok () :=
    runAll_ok (r := fun x => .ok (C.unspec x)) hn'
      (fun pre d post ho => legacy_noForward hl hc hn hp ho)
      (fun d hd => hv d ((mem_order fun _ => hc).mem_iff.mp hd)) _ [] rfl
      (fun y hy => by
        rw [foldl_other _ _ hy, List.foldl_nil, latesP_other hy, latesP_other hy])
  cases h3 : (declare C eager tags env s).1 with
  | ok env' => exact ⟨env', rfl⟩
  | error e =>
    rw [h3] at h1
    unfold openP at h1
    rw [h2] at h1
    cases eager <;> simp [Except.map] at h1

/-! ## The server -/

/-- **[const.server], [const.value]** If the creation of the const tags of a fragment completes on the server (or in
    development mode), each name has the value that destructuring the value of the initializer gives, in the scope of
    the fragment; no initializer has read a const tag that is evaluated later. -/
theorem eager_values {tags : List Tag} {env env' : Scope} {s s' : Store} (hi : Inv C s) (hg : Good s env)
    (hc : C.legacy = true → ¬ Cyclic tags) (hn : (namesOf tags).Nodup)
    (h : declare C true tags env s = (.ok env', s')) {d : Tag} (hd : d ∈ tags) {x : String} (hx : x ∈ d.names) :
    (evalS C env' (.var x) s').1 = tagVal (look C.late s'.vals env') d x := by
  obtain ⟨h1, h2, _, h3, h4, _⟩ := declare_spec (eager := true) (tags := tags) hi hg
  rw [h] at h1 h2 h3 h4
  obtain ⟨h5, c, h6⟩ := h4 env' rfl
  rw [evalS_name h1 h5, h2.vals]
  have hn' : (namesOf (C.order tags)).Nodup := (order_names hc).nodup_iff.mpr hn
  rw [h6, look_openEnv]
  simp only [openP, ite_true] at h3
  cases h7 : eagerP (C.order tags) (look C.late s.vals env) with
  | error e => rw [h7] at h3; cases h3
  | ok u =>
    refine runAll_value hn' (C.order tags) [] rfl (fun y w hy => ?_) h7 d ((mem_order hc).mem_iff.mpr hd) x hx
    simp only [List.foldl_nil] at hy
    by_cases hm : y ∈ namesOf (C.order tags)
    · rw [latesP_name hm] at hy; cases hy
    · rw [latesP_other hm] at hy
      rw [foldl_other _ _ hm, latesP_other hm]; exact hy

theorem runs_append (s s' : Store) (l : List (Nat × Option String)) (h : s'.log = s.log ++ l) (c : Nat) :
    s.runs c ≤ s'.runs c := by simp only [Store.runs, h, List.filter_append, List.length_append]; omega

/-- **[const.server]** On the server, when a fragment is rendered, wherever it is, the initializers of its const tags run
    first, in the order of EvaluateConstTags (`runsOf`: the cells and the labels of `C.order`; the entries of the log
    that are not of new cells are of context names of each blocks), then the nodes; and when all is rendered, each
    initializer has run exactly once. `Once` holds at the start (`start_once`), and is kept while the server renders. -/
theorem server_runs {ns : List Nd} {env : Scope} {s s' : Store} {i : In} (hi : Inv C s) (hg : Good s env)
    (ho : Once s) (hs : C.server = true) (h : upF C ns env none s = (.ok i, s')) :
    (∃ l1 l2, s'.log = s.log ++ l1 ++ l2 ∧
      l1.filter (fun e => s.cells.length ≤ e.1) = C.runsOf s.cells.length (tagsOf ns)) ∧
    (∀ e ∈ C.runsOf s.cells.length (tagsOf ns), s'.runs e.1 = 1) ∧ Once s' := by
  have h1 := upF_spec (ns := ns) (old := none) hi hg (fun _ h => by cases h)
  rw [h] at h1
  have he : C.eager = true := by simp [Cfg.eager, hs]
  have ho' : Once s' := h1.next.rel.once ho
  have hlog : ∃ l1 l2, s'.log = s.log ++ l1 ++ l2 ∧
      l1.filter (fun e => s.cells.length ≤ e.1) = C.runsOf s.cells.length (tagsOf ns) := by
    obtain ⟨h2, h3, _, _, h4, l1, h5, h6⟩ := declare_spec (eager := C.eager) (tags := tagsOf ns) hi hg
    rw [he] at h6
    simp only [ite_true] at h6
    unfold upF withScope at h
    revert h h2 h3 h4 h5 h6
    rw [he]
    generalize declare C true (tagsOf ns) env s = r
    obtain ⟨r, s1⟩ := r
    intro h h2 h3 h4 h5 h6
    cases r with
    | error e => cases h
    | ok env' =>
      simp only [Res.andThen] at h
      have h7 := upL_spec ns env' [] s1 h2 (h4 env' rfl).1 (okL_nil _ ns env')
      obtain ⟨l2, h8, _⟩ := h7.next.rel.log
      refine ⟨l1, l2, ?_, h6 rfl⟩
      have h9 : s' = (upL C ns env' [] s1).2 := by
        revert h
        generalize upL C ns env' [] s1 = r2
        obtain ⟨r2, s2⟩ := r2
        intro h
        cases r2 with
        | error e => cases h
        | ok ks => cases h; rfl
      rw [h9, h8, h5]
  refine ⟨hlog, fun e hm => ?_, ho'⟩
  obtain ⟨l1, l2, h2, h3⟩ := hlog
  have h4 : e ∈ s'.log := by
    rw [h2]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [← h3] at hm
    exact (List.mem_filter.mp hm).1
  have h5 : 1 ≤ s'.runs e.1 := by
    unfold Store.runs
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨h4, by simp⟩)
  have h6 : Live s' e.1 := Classical.byContradiction fun hl => by
    have := h1.next.inv.zero _ hl
    simp only at this; omega
  obtain ⟨d, env', m, h7⟩ := h6
  cases m with
  | none => have := h1.next.inv.memo _ _ _ _ h7; simp only [MemoOk] at this; omega
  | some m => exact (ho' _ _ _ _ h7).1

/-! ## Snippets -/

theorem known_lookup {tags : List Tag} {y : String}
    (h : ∀ d ∈ tags, y ∈ d.names → C.known d y = none) : (knownBinds C tags).lookup y = none := by
  rw [List.lookup_eq_none_iff]
  intro e he
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp he
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp he
  cases h1 : C.known d x with
  | none => rw [h1] at he; cases he
  | some v =>
    rw [h1] at he
    cases he
    simp only [bne_iff_ne]
    intro hxy
    subst hxy
    rw [h d hd hx] at h1; cases h1

theorem look_none {L : Nat → String → Except Val Val} {σ : Nat → Val} {y : String} : ∀ {env : Scope},
    env.lookup y = none → look L σ env y = .error referenceError
  | [], _ => by simp only [look]
  | (z, b) :: env, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h
    · rename_i h1
      simp only [look]
      rw [ite_eq_right (fun hz => by subst hz; simp at h1)]
      exact look_none h

/-- **[snippet.props.const-reference]** In a snippet prop of a component element with the content `kids`, in the scope
    `env`: evaluating an expression that reads `y`, where no binding `y` is in scope around the element and no const tag
    of the content has a value for `y` that is known at compile time, throws a ReferenceError, although a const tag of
    the content declares `y`. -/
theorem snippet_reference {kids : List Nd} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env) {y : String}
    (hk : ∀ d ∈ tagsOf kids, y ∈ d.names → C.known d y = none) (ho : env.lookup y = none) {e : TE}
    (hr : ReadsName (look C.late s.vals (knownBinds C (tagsOf kids) ++ env)) (exprP e) y) :
    (evalS C (knownBinds C (tagsOf kids) ++ env) e s).1 = .error referenceError := by
  have h1 := (evalS_spec (e := e) hi (good_values hg _ (knownBinds_value C (tagsOf kids)))).value
  have h2 : look C.late s.vals (knownBinds C (tagsOf kids) ++ env) y = .error referenceError := by
    rw [look_snippet, snippetP, known_lookup hk]
    exact look_none ho
  rw [evalP, reads_error hr h2] at h1
  cases h3 : (evalS C (knownBinds C (tagsOf kids) ++ env) e s).1 with
  | error e => rw [h3] at h1; exact congrArg Except.error (Except.error.inj h1)
  | ok v => rw [h3] at h1; cases h1

/-- The body of the snippet block `x` of a fragment. -/
def bodyOf (x : String) : List Nd → Option (List Nd)
  | [] => none
  | .snippet y body :: ns => if y = x then some body else bodyOf x ns
  | _ :: ns => bodyOf x ns

theorem puSnippet_body {x : String} {ρ : PEnv} {old : Option Pi} : ∀ {ns body : List Nd}, bodyOf x ns = some body →
    puSnippet C x ns ρ old = puF C body ρ old
  | [], _, h => by cases h
  | .snippet y b :: ns, body, h => by
    simp only [bodyOf] at h
    simp only [puSnippet]
    split at h
    · rw [ite_eq_left ‹_›]; cases h; rfl
    · rw [ite_eq_right ‹_›]; exact puSnippet_body h
  | .text _ :: ns, _, h | .const _ :: ns, _, h | .el _ _ :: ns, _, h | .ifb _ _ _ :: ns, _, h
  | .each _ _ _ _ :: ns, _, h | .comp _ _ :: ns, _, h | .boundary _ :: ns, _, h => by
    simp only [bodyOf] at h; simp only [puSnippet]; exact puSnippet_body h

/-- **[snippet.props.const-reference]** So the creation of the component throws a ReferenceError when the component renders
    the snippet prop `x`, whose first node is an expression tag that reads `y`. -/
theorem snippet_throws {kids rest : List Nd} {uses : List String} {env : Scope} {s : Store} (hi : Inv C s)
    (hg : Good s env) {x y : String} {e : TE} (hb : bodyOf x kids = some (.text e :: rest)) (ht : tagsOf rest = [])
    (hx : x ≠ "children") (hk : ∀ d ∈ tagsOf kids, y ∈ d.names → C.known d y = none) (ho : env.lookup y = none)
    (hr : ReadsName (look C.late s.vals (knownBinds C (tagsOf kids) ++ env)) (exprP e) y) :
    (upN C (.comp (x :: uses) kids) env none s).1 = .error referenceError := by
  have h1 := (upN_spec (.comp (x :: uses) kids) env none s hi hg (fun _ h => by cases h)).value
  have h2 : snippetP C (tagsOf kids) (look C.late s.vals env) y = .error referenceError := by
    rw [snippetP, known_lookup hk]; exact look_none ho
  rw [look_snippet] at hr
  have hord : C.order [] = [] := by cases C with | mk _ _ l _ _ => cases l <;> rfl
  have h3 : puSnippet C x kids (snippetP C (tagsOf kids) (look C.late s.vals env)) none = .error referenceError := by
    rw [puSnippet_body hb]
    have h4 : openP C C.eager (tagsOf (.text e :: rest)) (snippetP C (tagsOf kids) (look C.late s.vals env)) =
        .ok (snippetP C (tagsOf kids) (look C.late s.vals env)) := by
      have h5 : ∀ (r ρ : PEnv), latesP r [] ρ = ρ := fun r ρ => by funext x; simp [latesP]
      simp only [tagsOf, ht, openP, hord, scopeP, eagerP, List.foldl_nil, h5, runAll, Except.map, ite_self]
    simp only [puF, withScopeP, h4, bindE, puL, puN, evalP, reads_error hr h2]
  simp only [puN, loopP, oldCompP, List.head?_nil, hx, false_and, ite_false, Option.map, h3, bindE] at h1
  cases h4 : (upN C (.comp (x :: uses) kids) env none s).1 with
  | error e => rw [h4] at h1; exact congrArg Except.error (Except.error.inj h1)
  | ok i => rw [h4] at h1; cases h1

/-- **[snippet.props.const-reference]** A snippet prop of a component element with the content `kids` that is nested in a
    fragment with the const tags `tags`, for example in the content of an outer component, reads the const tags of
    that fragment (those that `kids` does not declare, too). -/
theorem nested_reference {ns : List Nd} {root : Scope} {σ : List Val} (hroot : Root root) {i : In} {s : Store}
    (h : Reach C ns root σ i s) {tags : List Tag} {env0 env : Scope} (ha : At C (.frag ns) root i tags env0 env)
    (hc : C.legacy = true → ¬ Cyclic tags) (hn : (namesOf tags).Nodup)
    {pre post : List Tag} {d : Tag} (ho : C.order tags = pre ++ d :: post)
    (hr : ∀ y, ReadsName (look C.late s.vals env) d.prog y → y ∉ namesOf (d :: post))
    {x : String} (hx : x ∈ d.names) (kids : List Nd) (hk : x ∉ namesOf (tagsOf kids)) :
    (evalS C (knownBinds C (tagsOf kids) ++ env) (.var x) s).1 = tagVal (look C.late s.vals env) d x := by
  obtain ⟨h1, h2, c, rfl⟩ := h.at hroot ha
  rw [evalS_name h1 (good_values h2 _ (knownBinds_value C _)), look_snippet, snippetP,
    known_lookup fun d hd hxd => absurd (List.mem_flatMap.mpr ⟨d, hd, hxd⟩) hk]
  exact open_value hc hn ho hr hx

/-- **[snippet.props.boundary-const-reference]** When the content of a boundary throws, at its creation or in an update,
    on the client, or on the server when `render` has `transformError` (`hc`) and there is no snippet `pending`, the boundary shows the snippet `failed`, created in the scope with the const tags of the content, for
    the present values of the state variables (`scopeP`; `const_value` with `At.copy` says that the names have the
    values of their initializers, now and after every later update). -/
theorem boundary_failed {kids body : List Nd} {env : Scope} {old : Option In} {s : Store} (hi : Inv C s)
    (hg : Good s env) (hw : ∀ i, old = some i → OkN C (Good s) (.boundary kids) env i) (hc : C.catches = true)
    (hpend : (C.server && hasSnippet "pending" kids) = false)
    (hold : oldBoundary true old = none) (hb : bodyOf "failed" kids = some body) (hs : hasSnippet "failed" kids = true)
    {e : Val} (he : withScopeP C C.eager (tagsOf kids) (look C.late s.vals env) (puL C kids)
      ((oldBoundary false old).map erase) = .error e) :
    (upN C (.boundary kids) env old s).1.map erase =
      bindE (puF C body (scopeP C (C.order (tagsOf kids)) (look C.late s.vals env)) none) fun f =>
        .ok (.boundary true (.frag [f])) := by
  rw [(upN_spec (.boundary kids) env old s hi hg hw).value]
  simp only [puN, hc, hpend, Bool.false_eq_true, ite_false, ← oldBoundary_erase, hold, he, hs,
    Bool.true_and, ite_true, Option.map_none]
  simp only [withScopeP, openP, Bool.false_eq_true, ite_false, bindE, List.head?_nil, puSnippet_body hb]
  cases puF C body (scopeP C (C.order (tagsOf kids)) (look C.late s.vals env)) none <;> rfl

/-- **[snippet.props.boundary-const-reference]** On the server a boundary with a snippet `pending` shows it, in the scope
    with the const tags of the content. -/
theorem boundary_pending {kids body : List Nd} {env : Scope} {s : Store} (hi : Inv C s) (hg : Good s env)
    (hc : C.server = true) (hb : bodyOf "pending" kids = some body) (hs : hasSnippet "pending" kids = true) :
    (upN C (.boundary kids) env none s).1.map erase =
      bindE (puF C body (scopeP C (C.order (tagsOf kids)) (look C.late s.vals env)) none) fun f =>
        .ok (.boundary false (.frag [f])) := by
  rw [(upN_spec (.boundary kids) env none s hi hg (fun _ h => by cases h)).value]
  simp only [puN, hc, hs, Bool.and_self, ite_true, withScopeP, openP, Bool.false_eq_true, ite_false, bindE,
    List.head?_nil, puSnippet_body hb]
  cases puF C body (scopeP C (C.order (tagsOf kids)) (look C.late s.vals env)) none <;> rfl

end

end SvelteRender.Pkg10TemplateTags11
