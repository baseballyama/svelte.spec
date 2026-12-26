/-
  Annex D.6 (SvelteRender), work package 12-events-06: **event.component.no-listener** and the client
  half of **event.component.prop**, for all programs, all sequences of events and all depths.

  * `unused_prop`: when a component does not use a prop, nothing that a run shows (the calls of
    functions, the elements with their handlers, the texts) depends on what is passed as this prop.
  * `never_called`: so a function that is passed only as this prop is never called.
  * `unreached_never_called`: the same for a function that components hand on to other components.
  * `log_in_program`: a run records only labels of the program.
  * `prop_value`, `component_is_body`: the value of an attribute, a text included, is the value of the
    prop with its name; the attributes of a component element render no element and add no handler.
-/
import SvelteRender.Pkg12Events06

namespace SvelteRender.Pkg12Events06

/-- Two environments that differ at most in the prop `p`. -/
def Agree (p : String) (env env' : Env) : Prop :=
  env.filter (fun q => q.1 != p) = env'.filter (fun q => q.1 != p)

theorem lookup_filter {p q : String} (h : q ≠ p) (env : Env) :
    (env.filter (fun r => r.1 != p)).lookup q = env.lookup q := by
  induction env with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨n, v⟩ := r
    by_cases hn : n = p
    · subst hn
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, ih,
        List.lookup_cons]
      rw [show (q == n) = false from beq_eq_false_iff_ne.mpr h]
    · have : (n != p) = true := bne_iff_ne.mpr hn
      simp only [List.filter_cons, this, ite_true, List.lookup_cons, ih]

section
variable {ds : List String} {p : String} {env env' : Env} (h : Agree p env env')
include h

theorem read_agree {q : String} (hq : q ≠ p) : readProp ds env q = readProp ds env' q := by
  unfold readProp
  rw [← lookup_filter hq env, h, lookup_filter hq env']

theorem acts_agree {acts : List Act} (hu : acts.any (Act.uses p) = false) :
    runActs ds env acts = runActs ds env' acts := by
  unfold runActs
  induction acts with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hu
    rw [List.flatMap_cons, List.flatMap_cons, ih hu.2]
    cases a with
    | call q | pass q =>
      have : q ≠ p := beq_eq_false_iff_ne.mp hu.1
      simp only [read_agree h this]
    | _ => rfl

theorem src_agree {s : Src} (hu : s.uses p = false) : evalSrc ds env s = evalSrc ds env' s := by
  cases s with
  | text => rfl
  | fn acts => simp only [evalSrc, acts_agree h hu]
  | prop q => exact read_agree h (beq_eq_false_iff_ne.mp hu)

theorem rest_agree (hd : (!ds.contains p) = false) : restProps ds env = restProps ds env' := by
  have key : ∀ env : Env, restProps ds env =
      (env.filter (fun q => q.1 != p)).filter (fun q => !ds.contains q.1) := by
    intro env
    unfold restProps
    rw [List.filter_filter]
    congr 1
    funext q
    by_cases hq : q.1 = p
    · rw [hq, hd]; rfl
    · rw [show (q.1 != p) = true from bne_iff_ne.mpr hq, Bool.and_true]
  rw [key, h, ← key]

theorem handlers_agree {attrs : List Attr}
    (hu : attrs.any (Attr.uses p (!ds.contains p)) = false) :
    handlers ds env attrs = handlers ds env' attrs := by
  have : attrValues ds env attrs = attrValues ds env' attrs := by
    unfold attrValues
    induction attrs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hu
      rw [List.flatMap_cons, List.flatMap_cons, ih hu.2]
      cases a with
      | attr n s => simp only [src_agree h hu.1]
      | rest => simp only [rest_agree h hu.1]
  unfold handlers
  rw [this]

end

/-- Two renderers of components that agree where it matters: with the same props for every component,
    and with props that differ in `p` for `K`. -/
def SameComp (K p : String) (rc rc' : String → Env → List Out) : Prop :=
  ∀ name env env', (env = env' ∨ name = K ∧ Agree p env env') → rc name env = rc' name env'

theorem agree_setProp (f : Src → Src) (p : String) (ds : List String) (env : Env)
    (props : List (String × Src)) :
    Agree p (props.map (fun q => (q.1, evalSrc ds env q.2)))
      ((setProp f p props).map (fun q => (q.1, evalSrc ds env q.2))) := by
  unfold Agree setProp
  induction props with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hq : q.1 = p
    · simp only [hq, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ih
    · simp only [hq, ite_false, show (q.1 != p) = true from bne_iff_ne.mpr hq, ite_true]
      rw [ih]

section
variable {f : Src → Src} {K p : String} {rc rc' : String → Env → List Out} {fl : Nat → Bool} {ds : List String}

mutual

theorem outNode_pass (hr : SameComp K p rc rc') {env env' : Env} : ∀ (n : Tpl),
    (env = env' ∨ n.uses p (!ds.contains p) = false ∧ Agree p env env') →
    outNode rc fl ds env n = outNode rc' fl ds env' (n.pass f K p)
  | .el i attrs kids, h => by
    simp only [outNode, Tpl.pass]
    rw [outNodes_pass hr kids (h.imp id (fun h => ⟨by
      have := h.1; simp only [Tpl.uses, Bool.or_eq_false_iff] at this; exact this.2, h.2⟩))]
    rcases h with rfl | ⟨h, ha⟩
    · rfl
    · simp only [Tpl.uses, Bool.or_eq_false_iff] at h
      rw [handlers_agree ha h.1]
  | .comp name props, h => by
    simp only [outNode, Tpl.pass]
    have hp : props.map (fun q => (q.1, evalSrc ds env q.2)) =
        props.map (fun q => (q.1, evalSrc ds env' q.2)) := by
      rcases h with rfl | ⟨h, ha⟩
      · rfl
      · refine List.map_congr_left (fun q hq => ?_)
        simp only [Tpl.uses, List.any_eq_false] at h
        rw [src_agree ha (by simpa using h q hq)]
    rw [hp]
    refine hr _ _ _ ?_
    split
    · rename_i hK; exact .inr ⟨hK, agree_setProp f p ds env' props⟩
    · exact .inl rfl
  | .show q, h => by
    simp only [outNode, Tpl.pass]
    rcases h with rfl | ⟨h, ha⟩
    · rfl
    · rw [read_agree ha (beq_eq_false_iff_ne.mp h)]
  | .ifb g yes no, h => by
    simp only [outNode, Tpl.pass]
    rw [outNodes_pass hr yes (h.imp id (fun h => ⟨by
        have := h.1; simp only [Tpl.uses, Bool.or_eq_false_iff] at this; exact this.1, h.2⟩)),
      outNodes_pass hr no (h.imp id (fun h => ⟨by
        have := h.1; simp only [Tpl.uses, Bool.or_eq_false_iff] at this; exact this.2, h.2⟩))]

theorem outNodes_pass (hr : SameComp K p rc rc') {env env' : Env} : ∀ (ns : List Tpl),
    (env = env' ∨ usesList p (!ds.contains p) ns = false ∧ Agree p env env') →
    outNodes rc fl ds env ns = outNodes rc' fl ds env' (passList f K p ns)
  | [], _ => rfl
  | n :: ns, h => by
    simp only [outNodes, passList]
    rw [outNode_pass hr n (h.imp id (fun h => ⟨by
        have := h.1; simp only [usesList, Bool.or_eq_false_iff] at this; exact this.1, h.2⟩)),
      outNodes_pass hr ns (h.imp id (fun h => ⟨by
        have := h.1; simp only [usesList, Bool.or_eq_false_iff] at this; exact this.2, h.2⟩))]

end

end

theorem lookup_pass (f : Src → Src) (K p name : String) (P : Program) :
    (passProg f K p P).lookup name =
      (P.lookup name).map (fun d => { d with body := passList f K p d.body }) := by
  unfold passProg
  induction P with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨n, d⟩ := q
    simp only [List.map_cons, List.lookup_cons, ih]
    split <;> rfl

/-- **"unless the component itself makes the event call it"**, as a condition on the program: no
    component with the name `K` uses the prop `p` (`Def.uses`). -/
def Unused (P : Program) (K p : String) : Prop := ∀ d, P.lookup K = some d → d.uses p = false

theorem renderComp_pass {P : Program} {K p : String} (hu : Unused P K p) (f : Src → Src)
    (fl : Nat → Bool) (n : Nat) :
    SameComp K p (renderComp P fl n) (renderComp (passProg f K p P) fl n) := by
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro name env env' h
    simp only [renderComp, lookup_pass]
    cases hl : P.lookup name with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      have := outNodes_pass (f := f) (fl := fl) (ds := d.declared) ih d.body (h.imp id (fun h => by
        obtain ⟨rfl, ha⟩ := h
        exact ⟨hu d hl, ha⟩))
      exact this

/-- **event.component.no-listener, the general form**: let the component `K` not use the prop `p`.
    Then nothing that a run shows depends on what the elements of `K` pass as `p`: with any other
    values (`f`), in every component of the program, the same events on the same elements call the
    same functions in the same order, and the same elements with the same handlers and the same texts
    are rendered after each event. This holds for the elements that `K` renders as for all others,
    for every type of event, for every depth of component instances, and for every start value of the
    flags. -/
theorem unused_prop {P : Program} {K p : String} (hu : Unused P K p) (f : Src → Src) (depth : Nat)
    (root : String) (fl : Nat → Bool) (events : List (String × String)) :
    run (passProg f K p P) depth root fl events = run P depth root fl events := by
  have hr : ∀ fl, renderComp (passProg f K p P) fl depth root [] = renderComp P fl depth root [] :=
    fun fl => (renderComp_pass hu f fl depth root [] [] (.inl rfl)).symm
  induction events generalizing fl with
  | nil => rfl
  | cons e l ih => obtain ⟨id, type⟩ := e; simp only [run, hr, ih]

/-! ## Only labels of the program are recorded -/

section
variable (L : List String)

/-- A call of the value records labels of `L` only. -/
def ValueIn (v : Value) : Prop := ∀ l, Ev.log l ∈ callValue v → l ∈ L

/-- Every value of the environment does. -/
def EnvIn (env : Env) : Prop := ∀ q ∈ env, ValueIn L q.2

variable {L} {ds : List String} {env : Env} (he : EnvIn L env)
include he

theorem read_in (p : String) : ValueIn L (readProp ds env p) := by
  unfold readProp
  split
  · cases h : env.lookup p with
    | none => intro l h; cases h
    | some v =>
      have : (p, v) ∈ env := by
        clear he
        induction env with
        | nil => cases h
        | cons q l ih =>
          obtain ⟨n, w⟩ := q
          rw [List.lookup_cons] at h
          split at h
          · rename_i hn; cases h; rw [beq_iff_eq] at hn; subst hn; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)
      exact he _ this
  · intro l h; cases h

theorem src_in {s : Src} (hs : ∀ l ∈ s.labels, l ∈ L) : ValueIn L (evalSrc ds env s) := by
  cases s with
  | text => intro l h; cases h
  | prop p => exact read_in he p
  | fn acts =>
    intro l h
    simp only [evalSrc, callValue, runActs, List.mem_flatMap] at h
    obtain ⟨a, ha, h⟩ := h
    cases a with
    | log m =>
      simp only [List.mem_singleton, Ev.log.injEq] at h
      subst h
      exact hs _ (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
    | toggle g => simp at h
    | call p | pass p => exact read_in he p l h

theorem handlers_in {attrs : List Attr}
    (hs : ∀ l ∈ attrs.flatMap (fun | .attr _ s => s.labels | .rest => []), l ∈ L) :
    EnvIn L (handlers ds env attrs) := by
  have h1 : EnvIn L (attrValues ds env attrs) := by
    intro q hq
    obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
    cases a with
    | attr n s =>
      simp only [List.mem_singleton] at hq
      subst hq
      exact src_in he (fun l hl => hs l (List.mem_flatMap.mpr ⟨_, ha, hl⟩))
    | rest => exact he _ (List.mem_filter.mp hq).1
  have h2 : ∀ e : Env, ∀ q ∈ lastWins e, q ∈ e := by
    intro e
    induction e with
    | nil => intro q h; exact h
    | cons r l ih =>
      intro q h
      unfold lastWins at h
      split at h
      · exact List.mem_cons_of_mem _ (ih q h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih q h)
  intro q hq
  exact h1 _ (h2 _ _ (List.mem_filter.mp hq).1)

end

mutual

/-- Every handler of a rendered node records labels of `L` only. -/
def OutIn (L : List String) : Out → Prop
  | .el _ hs kids => EnvIn L hs ∧ OutsIn L kids
  | .text _ => True

/-- The same for a list of nodes. -/
def OutsIn (L : List String) : List Out → Prop
  | [] => True
  | n :: ns => OutIn L n ∧ OutsIn L ns

end

theorem outsIn_append {L : List String} : ∀ {a b : List Out}, OutsIn L a → OutsIn L b →
    OutsIn L (a ++ b)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, outsIn_append h.2 h'⟩

section
variable {L : List String} {rc : String → Env → List Out} {fl : Nat → Bool} {ds : List String} {env : Env}

mutual

theorem outNode_in (hr : ∀ name env, EnvIn L env → OutsIn L (rc name env)) (he : EnvIn L env) :
    ∀ (n : Tpl), (∀ l ∈ n.labels, l ∈ L) → OutsIn L (outNode rc fl ds env n)
  | .el i attrs kids, h => by
    simp only [Tpl.labels, List.mem_append] at h
    exact ⟨⟨handlers_in he (fun l hl => h l (.inl hl)),
      outNodes_in hr he kids (fun l hl => h l (.inr hl))⟩, trivial⟩
  | .comp name props, h => by
    refine hr _ _ (fun q hq => ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact src_in he (fun l hl => h l (List.mem_flatMap.mpr ⟨r, hr, hl⟩))
  | .show q, _ => ⟨trivial, trivial⟩
  | .ifb g yes no, h => by
    simp only [Tpl.labels, List.mem_append] at h
    simp only [outNode]
    split
    · exact outNodes_in hr he yes (fun l hl => h l (.inl hl))
    · exact outNodes_in hr he no (fun l hl => h l (.inr hl))

theorem outNodes_in (hr : ∀ name env, EnvIn L env → OutsIn L (rc name env)) (he : EnvIn L env) :
    ∀ (ns : List Tpl), (∀ l ∈ labelsList ns, l ∈ L) → OutsIn L (outNodes rc fl ds env ns)
  | [], _ => trivial
  | n :: ns, h => by
    simp only [labelsList, List.mem_append] at h
    exact outsIn_append (outNode_in hr he n (fun l hl => h l (.inl hl)))
      (outNodes_in hr he ns (fun l hl => h l (.inr hl)))

end

mutual

theorem pathNode_in {id : String} : ∀ (o : Out), OutIn L o → ∀ path, pathNode id o = some path →
    ∀ hs ∈ path, EnvIn L hs
  | .el i hs kids, h, path, hp => by
    simp only [pathNode] at hp
    split at hp
    · cases hp; intro hs' h'; rw [List.mem_singleton] at h'; subst h'; exact h.1
    · rw [Option.map_eq_some_iff] at hp
      obtain ⟨path', hp, rfl⟩ := hp
      intro hs' h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact h.1
      · exact pathNodes_in kids h.2 _ hp _ h'
  | .text _, _, _, hp => by cases hp

theorem pathNodes_in {id : String} : ∀ (os : List Out), OutsIn L os → ∀ path,
    pathNodes id os = some path → ∀ hs ∈ path, EnvIn L hs
  | [], _, _, hp => by cases hp
  | o :: os, h, path, hp => by
    simp only [pathNodes] at hp
    cases h1 : pathNode id o with
    | some q => rw [h1] at hp; cases hp; exact pathNode_in o h.1 _ h1
    | none => rw [h1] at hp; exact pathNodes_in os h.2 _ hp

end

theorem dispatch_in {os : List Out} (h : OutsIn L os) (id type : String) :
    ∀ l ∈ labelsOf (dispatch os id type), l ∈ L := by
  have hp : ∀ (hs : Env), EnvIn L hs → ∀ c l, Ev.log l ∈ phaseEvs type c hs → l ∈ L := by
    intro hs he c l hl
    obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    split at hl
    · exact he q hq l hl
    · cases hl
  intro l hl
  obtain ⟨e, he, hl⟩ := List.mem_filterMap.mp hl
  cases e with
  | toggle g => cases hl
  | log m =>
    cases hl
    unfold dispatch at he
    split at he
    · cases he
    · rename_i path hpath
      have hin := pathNodes_in os h path hpath
      rcases List.mem_append.mp he with he | he
      · obtain ⟨hs, h1, h2⟩ := List.mem_flatMap.mp he
        exact hp hs (hin hs h1) _ _ h2
      · obtain ⟨hs, h1, h2⟩ := List.mem_flatMap.mp he
        exact hp hs (hin hs (List.mem_reverse.mp h1)) _ _ h2

end

theorem renderComp_in (P : Program) (fl : Nat → Bool) (n : Nat) : ∀ name env,
    EnvIn (progLabels P) env → OutsIn (progLabels P) (renderComp P fl n name env) := by
  induction n with
  | zero => intro _ _ _; trivial
  | succ n ih =>
    intro name env he
    simp only [renderComp]
    split
    · rename_i d hd
      refine outNodes_in ih he d.body (fun l hl => List.mem_flatMap.mpr ⟨(name, d), ?_, hl⟩)
      clear ih he hl
      induction P with
      | nil => cases hd
      | cons q r ih =>
        obtain ⟨m, e⟩ := q
        rw [List.lookup_cons] at hd
        split at hd
        · rename_i hn; cases hd; rw [beq_iff_eq] at hn; subst hn; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hd)
    · trivial

/-- **A run records only labels that stand in the program**: a function is called only if it is
    written somewhere. -/
theorem log_in_program (P : Program) (depth : Nat) (root : String) (fl : Nat → Bool)
    (events : List (String × String)) : ∀ r ∈ run P depth root fl events, ∀ l ∈ r.1,
      l ∈ progLabels P := by
  induction events generalizing fl with
  | nil => intro r h; cases h
  | cons e rest ih =>
    obtain ⟨id, type⟩ := e
    intro r h
    simp only [run, List.mem_cons] at h
    rcases h with rfl | h
    · exact dispatch_in (renderComp_in P fl depth root [] (fun _ h => by cases h)) id type
    · exact ih _ r h

/-- **event.component.no-listener**: let `l` be the label of functions that are passed only as the
    prop `p` of the component `K` (without these values, `l` is not in the program), and let `K` not
    use this prop. Then no event of any run calls one of these functions: not on the elements that
    `K` renders, and on no other element. -/
theorem never_called {P : Program} {K p : String} (hu : Unused P K p) {l : String}
    (hl : l ∉ progLabels (passProg (fun _ => .text "") K p P)) (depth : Nat) (root : String)
    (fl : Nat → Bool) (events : List (String × String)) :
    ∀ r ∈ run P depth root fl events, l ∉ r.1 := by
  intro r hr h
  rw [← unused_prop hu (fun _ => .text "")] at hr
  exact hl (log_in_program _ _ _ _ _ r hr l h)

/-- "Passing it to other code that calls it", for chains of components: the functions with the label
    `l` are reached by no use. Either `l` is not in the program, or some component `K` does not use
    a prop `p`, and `l` is reached by no use after replacing what is passed as this `p`, which may be
    a prop that another component only hands on to `K`. -/
inductive Unreached (l : String) : Program → Prop
  | absent {P : Program} : l ∉ progLabels P → Unreached l P
  | step {P : Program} {K p : String} (f : Src → Src) : Unused P K p →
      Unreached l (passProg f K p P) → Unreached l P

/-- **event.component.no-listener**, for functions that components hand on to other components: if
    at the end of no chain a component uses the prop, no event calls them. `never_called` is the case
    of one component. -/
theorem unreached_never_called {P : Program} {l : String} (h : Unreached l P) (depth : Nat)
    (root : String) (fl : Nat → Bool) (events : List (String × String)) :
    ∀ r ∈ run P depth root fl events, l ∉ r.1 := by
  induction h with
  | absent h => exact fun r hr hl => h (log_in_program _ _ _ _ _ r hr l hl)
  | step f hu _ ih => rwa [unused_prop hu f] at ih

/-! ## event.component.prop -/

/-- **event.component.prop, "no listener is added to any element"**: what an element of a component
    renders is the template of the component, with the values of its attributes as props, whatever
    their names are; the attributes give it no handlers and no element. -/
theorem component_is_body (P : Program) (fl : Nat → Bool) (n : Nat) (ds : List String) (env : Env)
    (name : String) (props : List (String × Src)) (k : Def) (hk : P.lookup name = some k) :
    outNode (renderComp P fl (n + 1)) fl ds env (.comp name props) =
      outNodes (renderComp P fl n) fl k.declared (props.map fun q => (q.1, evalSrc ds env q.2)) k.body := by
  simp only [outNode, renderComp, hk]

/-- **event.component.prop, "`onclick=\"text\"` passes the String `\"text\"`"**, and every other value:
    the component that destructures a prop reads the value of the attribute with its name, for every
    name. -/
theorem prop_value (ds : List String) (k : Def) (env : Env) (props : List (String × Src)) (name : String) (s : Src)
    (hd : name ∈ k.declared) (h : props.lookup name = some s) :
    readProp k.declared (props.map fun q => (q.1, evalSrc ds env q.2)) name = evalSrc ds env s := by
  have : (props.map fun q => (q.1, evalSrc ds env q.2)).lookup name = some (evalSrc ds env s) := by
    induction props with
    | nil => cases h
    | cons q l ih =>
      obtain ⟨n, t⟩ := q
      simp only [List.map_cons, List.lookup_cons] at h ⊢
      split at h
      · cases h; rfl
      · exact ih h
  unfold readProp
  rw [this, List.contains_iff_mem.mpr hd]; rfl

end SvelteRender.Pkg12Events06
