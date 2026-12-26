/-
  Annex D.6 (SvelteRender), package 16-special-elements-08, part 6: the enclosing constructs that the
  theorems of SvelteRender/Pkg16SpecialElements08Theorems.lean speak about are those of the source.

  `occ` reads the constructs around an element from the instance that the machine made. `At` says the same
  on the abstract syntax alone, as step 2 of SvelteElementNamespace walks over the ancestors: the walk ends
  at a component element and at a snippet block (step 2.a) and at the root (step 3), with the `namespace`
  option of the component that the template belongs to. `source_at`: every `svelte:element` that a state of
  a run shows is a `svelte:element` of the program that stands below exactly the regular elements and
  `svelte:element`s that `occ` lists, with that option and that `xmlns` attribute. So a machine that lost
  an enclosing element, or walked out of a snippet or a component, would not satisfy it.
-/
import SvelteRender.Pkg16SpecialElements08Theorems

namespace SvelteRender.Pkg16SpecialElements08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-! ## Places in the source -/

/-- An ancestor that step 2 of SvelteElementNamespace does not pass over (sec-svelteelementnamespace steps
    2.b and 2.c): a regular element with its name, or a `svelte:element` with its `xmlns` attribute. -/
inductive Encl where
  | regular (name : String)
  | dynamic (x : Xm)
deriving Repr, DecidableEq

/-- The fragments that a node contains in its own template, each with the ancestor that the node is for
    them (sec-svelteelementnamespace step 2). The content of a component element and of a snippet block is
    not in the same template (step 2.a; `At.content`, `At.snippet`). -/
def contents : Node → List (List Encl × List Node)
  | .element e => match e.form with
    | .regular => [([.regular e.name], e.children)]
    | .special .element => [([.dynamic (xmOf (xmlnsAttr e.attributes))], e.children)]
    | .special .boundary | .special .head => [([], e.children)]
    | _ => []
  | .ifBlock b => ([], b.alternate.getD []) :: b.branches.map fun x => ([], x.body)
  | .eachBlock b => [([], b.body), ([], b.fallback.getD [])]
  | .awaitBlock b => [([], b.pending.getD []), ([], (b.thenClause.map (·.body)).getD []),
      ([], (b.catchClause.map (·.body)).getD [])]
  | .keyBlock b => [([], b.body)]
  | _ => []

/-- `At E d opt A nd`: the node `nd` is in the source of the program `E` with the main component `d`, below
    the ancestors `A` (innermost first) up to the component element, the snippet block or the root at which
    step 2 of SvelteElementNamespace ends; `opt` is the `namespace` option of its component. -/
inductive At (E : Env) (d : Comp) : Ns → List Encl → Node → Prop where
  | root {c : Comp} {nd : Node} : c = d ∨ c ∈ E.comps → nd ∈ c.fragment →
      At E d (Rows.resolveRun E.co c.fragment).ns [] nd
  | inside {opt : Ns} {A p : List Encl} {nd k : Node} {ks : List Node} :
      At E d opt A nd → (p, ks) ∈ contents nd → k ∈ ks → At E d opt (p ++ A) k
  | snippet {opt : Ns} {A : List Encl} {b : SnippetBlock} {k : Node} :
      At E d opt A (.snippetBlock b) → k ∈ b.body → At E d opt [] k
  | content {opt : Ns} {A : List Encl} {e : Element} {k : Node} :
      At E d opt A (.element e) → e.form = .component → k ∈ e.children → At E d opt [] k

/-- The ancestors of a list of constructs that step 2 does not pass over
    (sec-svelteelementnamespace). -/
def encl : List Frame → List Encl
  | [] => []
  | .regular name _ :: A => .regular name :: encl A
  | .dynamic x :: A => .dynamic x :: encl A
  | .block :: A => encl A

/-- A shown element has its place in the source. -/
def Sourced (E : Env) (d : Comp) (o : Occ V) : Prop :=
  ∃ e : Element, e.form = .special .element ∧ o.x = xmOf (xmlnsAttr e.attributes) ∧
    At E d o.opt (encl o.anc) (.element e)

/-! ## Scopes -/

/-- The nodes `ks` are in the source, below `A`. -/
def AllAt (E : Env) (d : Comp) (opt : Ns) (A : List Encl) (ks : List Node) : Prop :=
  ∀ k ∈ ks, At E d opt A k

/-- Every snippet of a binding is one of the source, declared in a component with the option of its static
    context. -/
inductive BndOk (E : Env) (d : Comp) : Bnd V → Prop where
  | val (v : V) : BndOk E d (.val v)
  | snip {s : Snip} {group : List Snip} {f : FCtx} {fns : Ns} {clo : List (String × Bnd V)} :
      AllAt E d f.optNs [] s.body → (∀ s' ∈ group, AllAt E d f.optNs [] s'.body) →
      (∀ p ∈ clo, BndOk E d p.2) → BndOk E d (.snip s group f fns clo)

/-- `BndOk` for all bindings of a scope. -/
def ScOk (E : Env) (d : Comp) (sc : Sc V) : Prop := ∀ p ∈ sc, BndOk E d p.2

section
variable {E : Env} {d : Comp}

theorem ScOk.vals (bs : List (String × V)) : ScOk E d (valsOf bs) := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact .val _

theorem ScOk.append {a b : Sc V} (ha : ScOk E d a) (hb : ScOk E d b) : ScOk E d (a ++ b) :=
  fun p hp => (List.mem_append.mp hp).elim (ha p) (hb p)

theorem ScOk.hoist {group : List Snip} {f : FCtx} {fns : Ns} {clo : Sc V}
    (hg : ∀ s ∈ group, AllAt E d f.optNs [] s.body) (hc : ScOk E d clo) :
    ScOk E d (hoist group f fns clo) := by
  intro p hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  exact .snip (hg s hs) hg hc

theorem ScOk.lookup : ∀ {sc : Sc V} {n : String} {b : Bnd V}, ScOk E d sc → sc.lookup n = some b →
    BndOk E d b
  | [], _, _, _, h => by cases h
  | (m, b') :: r, n, b, hs, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact hs _ List.mem_cons_self
    · exact ScOk.lookup (fun p hp => hs p (List.mem_cons_of_mem _ hp)) h

theorem snipsOf_at {opt : Ns} {A : List Encl} {nodes : List Node} (h : AllAt E d opt A nodes) :
    ∀ s ∈ snipsOf nodes, AllAt E d opt [] s.body := by
  intro s hs k hk
  obtain ⟨nd, hn, he⟩ := List.mem_filterMap.mp hs
  split at he
  · cases he; exact .snippet (h _ hn) hk
  · cases he

theorem constSc_ok {C : RCtx V} : ∀ {nodes : List Node} {sc s : Sc V}, ScOk E d sc →
    constSc C sc nodes = .ok s → ScOk E d s
  | [], _, _, hs, h => by
    unfold constSc at h
    cases h; exact hs
  | nd :: r, sc, s, hs, h => by
    unfold constSc at h
    split at h
    · rename_i heq; cases heq
    · rename_i heq
      cases heq
      obtain ⟨_, -, h⟩ := rbind_ok h
      obtain ⟨_, -, h⟩ := rbind_ok h
      exact constSc_ok ((ScOk.vals _).append hs) h
    · rename_i heq
      cases heq
      exact constSc_ok hs h

theorem fragSc_ok {C : RCtx V} {sc s : Sc V} {f : FCtx} {fns : Ns} {A : List Encl} {nodes : List Node}
    (hs : ScOk E d sc) (hn : AllAt E d f.optNs A nodes) (h : fragSc C sc f fns nodes = .ok s) :
    ScOk E d s := by
  unfold fragSc at h
  obtain ⟨s', h1, h⟩ := rbind_ok h
  cases h
  exact (ScOk.hoist (snipsOf_at hn) (constSc_ok hs h1)).append (constSc_ok hs h1)

theorem mapR_all {α β : Type} {F : α → R V β} {Q : β → Prop} (H : ∀ a b, F a = .ok b → Q b) :
    ∀ {l : List α} {r : List β}, mapR F l = .ok r → ∀ b ∈ r, Q b
  | [], _, h => by cases h; intro _ h; cases h
  | a :: l, r, h => by
    simp only [mapR] at h
    obtain ⟨b, hb, h⟩ := rbind_ok h
    obtain ⟨bs, hbs, h⟩ := rbind_ok h
    cases h
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact H _ _ hb
    · exact mapR_all H hbs b' hb'

/-! ## Plans -/

/-- What a plan says about the source of its content, below the constructs `A`. -/
def PlanAt (E : Env) (d : Comp) (f : FCtx) (A : List Frame) : Plan V → Prop
  | .none => True
  | .el name _ f' _ kids => f'.optNs = f.optNs ∧ AllAt E d f.optNs (.regular name :: encl A) kids
  | .dyn x _ _ _ f' kids => f'.optNs = f.optNs ∧ AllAt E d f.optNs (.dynamic x :: encl A) kids ∧
      ∃ e : Element, e.form = .special .element ∧ x = xmOf (xmlnsAttr e.attributes) ∧
        At E d f.optNs (encl A) (.element e)
  | .block _ s f' _ kids => f'.optNs = f.optNs ∧ ScOk E d s ∧ AllAt E d f.optNs (encl A) kids
  | .each items body => (∀ it ∈ items, ScOk E d it.1) ∧ AllAt E d f.optNs (encl A) body
  | .tmpl s f' kids => ScOk E d s ∧ AllAt E d f'.optNs [] kids

theorem at_inside {opt : Ns} {A p : List Encl} {nd : Node} {ks : List Node} (h : At E d opt A nd)
    (hc : (p, ks) ∈ contents nd) : AllAt E d opt (p ++ A) ks := fun _ hk => .inside h hc hk

theorem at_nil {opt : Ns} {A : List Encl} : AllAt E d opt A [] := fun _ h => by cases h

theorem pickBranch_mem {C : RCtx V} {sc : Sc V} {alt : List Node} : ∀ {bs : List IfBranch} {i : Nat}
    {r : Nat × List Node}, pickBranch C sc alt i bs = .ok r → r.2 = alt ∨ ∃ b ∈ bs, r.2 = b.body
  | [], _, _, h => by unfold pickBranch at h; cases h; exact .inl rfl
  | b :: bs, i, r, h => by
    unfold pickBranch at h
    obtain ⟨_, -, h⟩ := rbind_ok h
    split at h
    · cases h; exact .inr ⟨b, List.mem_cons_self, rfl⟩
    · rcases pickBranch_mem h with h | ⟨b', hb, h⟩
      · exact .inl h
      · exact .inr ⟨b', List.mem_cons_of_mem _ hb, h⟩

theorem planDyn_at {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} {e : Element} {p : Plan V}
    (he : e.form = .special .element) (ha : At E d f.optNs (encl A) (.element e))
    (h : planDyn C sc f e = .ok p) : PlanAt E d f A p := by
  unfold planDyn at h
  split at h
  · cases h
  obtain ⟨v, -, h⟩ := rbind_ok h
  split at h
  · split at h
    · cases h
    · obtain ⟨xv, -, h⟩ := rbind_ok h
      cases h
      exact ⟨rfl, at_inside (p := [.dynamic _]) ha (by simp [contents, he]), e, he, rfl, ha⟩
  · cases h; trivial

theorem propSc_ok {C : RCtx V} {c : Comp} {vals : List (String × V)} {snips s : Sc V}
    (hs : ScOk E d snips) (h : propSc C c vals snips = .ok s) : ScOk E d s := by
  unfold propSc at h
  refine mapR_all (Q := fun p => BndOk E d p.2) ?_ h
  rintro ⟨n, dflt⟩
  have fb : ∀ {b : String × Bnd V}, (match dflt with
      | some e => do
        let v ← C.eval [] e
        pure (n, Bnd.val v)
      | none => pure (n, Bnd.val C.undefined) : R V (String × Bnd V)) = .ok b → BndOk E d b.2 := by
    intro b hb
    split at hb
    · obtain ⟨_, -, hb⟩ := rbind_ok hb
      cases hb; exact .val _
    · cases hb; exact .val _
  intro b hb
  dsimp only at hb
  split at hb
  · split at hb
    · exact fb hb
    · cases hb; exact .val _
  · split at hb
    · rename_i hl
      cases hb; exact hs.lookup hl
    · exact fb hb

theorem planComp_at {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} {fns : Ns} {e : Element}
    {p : Plan V} (hs : ScOk E d sc) (he : e.form = .component) (ha : At E d f.optNs (encl A) (.element e))
    (h : planComp E C sc f fns e = .ok p) : PlanAt E d f A p := by
  have hk : AllAt E d f.optNs [] e.children := fun _ hk => .content ha he hk
  have hg := snipsOf_at hk
  unfold planComp at h
  split at h
  · rename_i c _ _ hf
    obtain ⟨vals, -, h⟩ := rbind_ok h
    obtain ⟨s, h1, h⟩ := rbind_ok h
    cases h
    refine ⟨propSc_ok ?_ h1, fun k hk => .root (.inr (List.mem_of_find?_eq_some hf)) hk⟩
    split
    · refine ScOk.append (fun p hp => ScOk.hoist hg hs p (List.mem_filter.mp hp).1) ?_
      intro p hp
      cases List.mem_singleton.mp hp
      exact .snip (fun k hk' => hk k (List.mem_filter.mp hk').1) hg hs
    · exact .hoist hg hs
  all_goals cases h

theorem planRender_at {C : RCtx V} {rc : Js → Option (String × List Js × Bool)} {sc : Sc V} {f : FCtx}
    {A : List Frame} {js : Js} {p : Plan V} (hs : ScOk E d sc) (h : planRender C rc sc js = .ok p) :
    PlanAt E d f A p := by
  unfold planRender at h
  split at h
  · cases h
  split at h
  · rename_i s0 group0 f0 fns0 clo0 hl
    cases hs.lookup hl with
    | snip hb hg hc =>
      have hc' : ScOk E d (hoist group0 f0 fns0 clo0 ++ clo0) := (ScOk.hoist hg hc).append hc
      obtain ⟨_, -, h⟩ := rbind_ok h
      dsimp only at h
      split at h <;>
        (obtain ⟨_, -, h⟩ := rbind_ok h
         cases h
         exact ⟨(ScOk.vals _).append hc', hb⟩)
  · split at h
    · cases h; trivial
    · cases h
  · cases h

theorem planEach_at {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} {b : EachBlock} {p : Plan V}
    (hs : ScOk E d sc) (ha : At E d f.optNs (encl A) (.eachBlock b)) (h : planEach C sc f b = .ok p) :
    PlanAt E d f A p := by
  unfold planEach at h
  obtain ⟨_, -, h⟩ := rbind_ok h
  obtain ⟨_, -, h⟩ := rbind_ok h
  obtain ⟨items, hi, h⟩ := rbind_ok h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨rfl, hs, at_inside (p := []) ha (by simp [contents])⟩
    · cases h
      refine ⟨mapR_all (Q := fun it => ScOk E d it.1) ?_ hi, at_inside (p := []) ha (by simp [contents])⟩
      rintro ⟨x, i⟩ it hit
      have hidx : ScOk E d (match b.index with
          | some n => [(n.name, Bnd.val (C.index i))]
          | none => [] : Sc V) := by
        split
        · intro p hp
          cases List.mem_singleton.mp hp
          exact .val _
        · intro _ h; cases h
      dsimp only at hit
      split at hit <;>
        (obtain ⟨bs, -, hit⟩ := rbind_ok hit
         split at hit <;>
          (obtain ⟨k, -, hit⟩ := rbind_ok hit
           cases hit
           exact ((ScOk.vals bs).append hidx).append hs))

theorem planAwait_at {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} {b : AwaitBlock} {p : Plan V}
    (hs : ScOk E d sc) (ha : At E d f.optNs (encl A) (.awaitBlock b)) (h : planAwait C sc f b = .ok p) :
    PlanAt E d f A p := by
  have h1 : AllAt E d f.optNs (encl A) (b.pending.getD []) :=
    at_inside (p := []) ha (by simp [contents])
  have h2 : AllAt E d f.optNs (encl A) ((b.thenClause.map (·.body)).getD []) :=
    at_inside (p := []) ha (by simp [contents])
  have h3 : AllAt E d f.optNs (encl A) ((b.catchClause.map (·.body)).getD []) :=
    at_inside (p := []) ha (by simp [contents])
  unfold planAwait at h
  obtain ⟨_, -, h⟩ := rbind_ok h
  obtain ⟨_, -, h⟩ := rbind_ok h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, hs, h1⟩
  · split at h <;>
      (obtain ⟨_, -, h⟩ := rbind_ok h
       cases h; exact ⟨rfl, (ScOk.vals _).append hs, h2⟩)
  · split at h
    · split at h <;>
        (obtain ⟨_, -, h⟩ := rbind_ok h
         cases h; exact ⟨rfl, (ScOk.vals _).append hs, h3⟩)
    · cases h

theorem planElement_at {C : RCtx V} {sc : Sc V} {f : FCtx} {A : List Frame} {fns : Ns} {e : Element}
    {p : Plan V} (hs : ScOk E d sc) (ha : At E d f.optNs (encl A) (.element e))
    (h : planElement E C sc f fns e = .ok p) : PlanAt E d f A p := by
  unfold planElement at h
  split at h
  · rename_i he
    cases h
    exact ⟨rfl, at_inside (p := [.regular _]) ha (by simp [contents, he])⟩
  · rename_i he; exact planDyn_at he ha h
  · rename_i he; exact planComp_at hs he ha h
  · rename_i he
    split at h
    · cases h
    · cases h
      refine ⟨rfl, hs, fun k hk => ?_⟩
      exact at_inside (p := []) ha (by simp [contents, he]) k (List.mem_filter.mp hk).1
  · rename_i he
    cases h
    refine ⟨rfl, hs, fun k hk => ?_⟩
    exact at_inside (p := []) ha (by simp [contents, he]) k (List.mem_filter.mp hk).1
  all_goals first
    | (cases h; trivial)
    | cases h

/-- Every node of the source instantiates nodes of the source, at their own place. -/
theorem planOf_at {C : RCtx V} {rc : Js → Option (String × List Js × Bool)} {sc : Sc V} {f : FCtx}
    {A : List Frame} {fns : Ns} {nd : Node} {p : Plan V} (hs : ScOk E d sc)
    (ha : At E d f.optNs (encl A) nd) (h : planOf E C rc sc f fns nd = .ok p) : PlanAt E d f A p := by
  unfold planOf at h
  split at h
  · exact planElement_at hs ha h
  · rename_i b
    obtain ⟨r, hr, h⟩ := rbind_ok h
    cases h
    refine ⟨rfl, hs, ?_⟩
    rcases pickBranch_mem hr with hr | ⟨b', hb, hr⟩
    · rw [hr]; exact at_inside (p := []) ha (by simp [contents])
    · rw [hr]
      exact at_inside (p := []) ha (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b', hb, rfl⟩))
  · exact planEach_at hs ha h
  · exact planAwait_at hs ha h
  · obtain ⟨_, -, h⟩ := rbind_ok h
    cases h
    exact ⟨rfl, hs, at_inside (p := []) ha (by simp [contents])⟩
  · exact planRender_at hs h
  · cases h
  · cases h; trivial

/-! ## Instances -/

/-- Every shown element of `os` has its place in the source. -/
def AllSrc (E : Env) (d : Comp) (os : List (Occ V)) : Prop := ∀ o ∈ os, Sourced E d o

theorem AllSrc.nil : AllSrc (V := V) E d [] := fun _ h => by cases h

theorem AllSrc.append {a b : List (Occ V)} (ha : AllSrc E d a) (hb : AllSrc E d b) :
    AllSrc E d (a ++ b) := fun o ho => (List.mem_append.mp ho).elim (ha o) (hb o)

theorem AllSrc.one {o : Occ V} (h : Sourced E d o) : AllSrc E d [o] :=
  fun _ ho => by cases List.mem_singleton.mp ho; exact h

end

section
variable (E : Env) (C : RCtx V) (rc : Js → Option (String × List Js × Bool)) (d : Comp)

theorem mount_src : ∀ n : Nat,
    (∀ sc f A pk nodes c is c', ScOk E d sc → AllAt E d f.optNs (encl A) nodes →
      mF E C rc n sc f pk nodes c = .ok (is, c') → AllSrc E d (occL f.optNs A is)) ∧
    (∀ sc f A fns nodes c is c', ScOk E d sc → AllAt E d f.optNs (encl A) nodes →
      mL E C rc n sc f fns nodes c = .ok (is, c') → AllSrc E d (occL f.optNs A is)) ∧
    (∀ f A body items c is c', (∀ it ∈ items, ScOk E d it.1) → AllAt E d f.optNs (encl A) body →
      mI E C rc n f body items c = .ok (is, c') → AllSrc E d (occL f.optNs A is)) ∧
    (∀ sc f A p c i c', ScOk E d sc → PlanAt E d f A p →
      mP E C rc n sc f p c = .ok (i, c') → AllSrc E d (occ f.optNs A i)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      first
      | (unfold mF at h; cases h)
      | (unfold mL at h; cases h)
      | (unfold mI at h; cases h)
      | (unfold mP at h; cases h)
  | succ n ih =>
    obtain ⟨ihF, ihL, ihI, ihP⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sc f A pk nodes c is c' hs hn h
      unfold mF at h
      replace h := bind_ok h; obtain ⟨s, c1, h1, h⟩ := h
      obtain ⟨h1', rfl⟩ := ev_ok h1
      exact ihL _ (f.below _) A _ _ _ _ _ (fragSc_ok hs hn h1') hn h
    · intro sc f A fns nodes c is c' hs hn h
      cases nodes with
      | nil =>
        unfold mL at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons nd r =>
        unfold mL at h
        replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
        obtain ⟨hp, rfl⟩ := ev_ok h1
        replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
        replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact (ihP _ _ _ _ _ _ _ hs (planOf_at hs (hn _ List.mem_cons_self) hp) h2).append
          (ihL _ _ _ _ _ _ _ _ hs (fun k hk => hn k (List.mem_cons_of_mem _ hk)) h3)
    · intro f A body items c is c' hs hn h
      cases items with
      | nil =>
        unfold mI at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons it r =>
        obtain ⟨s, k⟩ := it
        unfold mI at h
        replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
        replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact (ihF _ f (.block :: A) _ _ _ _ _ (hs _ List.mem_cons_self) hn h2).append
          (ihI _ _ _ _ _ _ _ (fun i hi => hs i (List.mem_cons_of_mem _ hi)) hn h3)
    · intro sc f A p c i c' hs hp h
      unfold mP at h
      split at h
      · obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      · rename_i name ens f' cls kids
        replace h := bind_ok h; obtain ⟨id, c1, h1, h⟩ := h
        replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        have hk := ihF _ f' (.regular name ens :: A) _ _ _ _ _ hs (by rw [hp.1]; exact hp.2) h2
        rw [hp.1] at hk
        exact hk
      · rename_i x sns t xv f' kids
        replace h := bind_ok h; obtain ⟨ns, c0, h0, h⟩ := h
        replace h := bind_ok h; obtain ⟨id, c1, h1, h⟩ := h
        replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        have hk := ihF _ f' (.dynamic x :: A) _ _ _ _ _ hs (by rw [hp.1]; exact hp.2.1) h2
        rw [hp.1] at hk
        refine AllSrc.append (AllSrc.one ?_) hk
        exact hp.2.2
      · rename_i sel s f' pk kids
        replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        have hk := ihF _ f' (.block :: A) _ _ _ _ _ hp.2.1 (by rw [hp.1]; exact hp.2.2) h2
        rw [hp.1] at hk
        exact hk
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ihI _ (.block :: A) _ _ _ _ _ hp.1 hp.2 h2
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ihF _ _ [] _ _ _ _ _ hp.1 hp.2 h2

theorem update_src : ∀ n : Nat,
    (∀ sc f A pk nodes olds c is c', ScOk E d sc → AllAt E d f.optNs (encl A) nodes →
      uF E C rc n sc f pk nodes olds c = .ok (is, c') → AllSrc E d (occL f.optNs A is)) ∧
    (∀ sc f A fns nodes olds c is c', ScOk E d sc → AllAt E d f.optNs (encl A) nodes →
      uL E C rc n sc f fns nodes olds c = .ok (is, c') → AllSrc E d (occL f.optNs A is)) ∧
    (∀ f A body items olds c is c', (∀ it ∈ items, ScOk E d it.1) → AllAt E d f.optNs (encl A) body →
      uI E C rc n f body items olds c = .ok (is, c') → AllSrc E d (occL f.optNs A is)) ∧
    (∀ sc f A p old c i c', ScOk E d sc → PlanAt E d f A p →
      uP E C rc n sc f p old c = .ok (i, c') → AllSrc E d (occ f.optNs A i)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      first
      | (unfold uF at h; cases h)
      | (unfold uL at h; cases h)
      | (unfold uI at h; cases h)
      | (unfold uP at h; cases h)
  | succ n ih =>
    obtain ⟨ihF, ihL, ihI, ihP⟩ := ih
    obtain ⟨mtF, mtL, mtI, mtP⟩ := mount_src E C rc d n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sc f A pk nodes olds c is c' hs hn h
      unfold uF at h
      replace h := bind_ok h; obtain ⟨s, c1, h1, h⟩ := h
      obtain ⟨h1', rfl⟩ := ev_ok h1
      exact ihL _ (f.below _) A _ _ _ _ _ _ (fragSc_ok hs hn h1') hn h
    · intro sc f A fns nodes olds c is c' hs hn h
      cases nodes with
      | nil =>
        unfold uL at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons nd r =>
        cases olds with
        | nil =>
          unfold uL at h
          exact mtL _ _ _ _ _ _ _ _ hs hn h
        | cons x xs =>
          unfold uL at h
          replace h := bind_ok h; obtain ⟨p, c1, h1, h⟩ := h
          obtain ⟨hp, rfl⟩ := ev_ok h1
          replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
          replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact (ihP _ _ _ _ _ _ _ _ hs (planOf_at hs (hn _ List.mem_cons_self) hp) h2).append
            (ihL _ _ _ _ _ _ _ _ _ hs (fun k hk => hn k (List.mem_cons_of_mem _ hk)) h3)
    · intro f A body items olds c is c' hs hn h
      cases items with
      | nil =>
        unfold uI at h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact .nil
      | cons it r =>
        obtain ⟨s, k⟩ := it
        have hs1 := hs _ List.mem_cons_self
        have hs2 : ∀ it ∈ r, ScOk E d it.1 := fun i hi => hs i (List.mem_cons_of_mem _ hi)
        unfold uI at h
        cases ht : takeKey C k olds with
        | some t =>
          obtain ⟨k', ks, rest⟩ := t
          simp only [ht] at h
          replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
          replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact (ihF _ f (.block :: A) _ _ _ _ _ _ hs1 hn h2).append (ihI _ _ _ _ _ _ _ _ hs2 hn h3)
        | none =>
          simp only [ht] at h
          replace h := bind_ok h; obtain ⟨a, c2, h2, h⟩ := h
          replace h := bind_ok h; obtain ⟨b, c3, h3, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact (mtF _ f (.block :: A) _ _ _ _ _ hs1 hn h2).append (ihI _ _ _ _ _ _ _ _ hs2 hn h3)
    · intro sc f A p old c i c' hs hp h
      unfold uP at h
      split at h
      · rename_i name ens f' cls kids _ name0 ns0 _
        split at h
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := heq
          replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          have hk := ihF _ f' (.regular name0 ns0 :: A) _ _ _ _ _ _ hs (by rw [hp.1]; exact hp.2) h2
          rw [hp.1] at hk
          exact hk
        · exact mtP _ _ _ _ _ _ _ hs hp h
      · rename_i x sns t xv f' kids _ _ _ _ _ _
        split at h
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := heq
          replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          have hk := ihF _ f' (.dynamic _ :: A) _ _ _ _ _ _ hs (by rw [hp.1]; exact hp.2.1) h2
          rw [hp.1] at hk
          refine AllSrc.append (AllSrc.one ?_) hk
          exact hp.2.2
        · exact mtP _ _ _ _ _ _ _ hs hp h
      · rename_i sel s f' pk kids _ _
        split at h
        · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          have hk := ihF _ f' (.block :: A) _ _ _ _ _ _ hp.2.1 (by rw [hp.1]; exact hp.2.2) h2
          rw [hp.1] at hk
          exact hk
        · exact mtP _ _ _ _ _ _ _ hs hp h
      · replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
        obtain ⟨rfl, rfl⟩ := pure_ok h
        exact ihI _ (.block :: A) _ _ _ _ _ _ hp.1 hp.2 h2
      · split at h
        · rename_i heq
          subst heq
          replace h := bind_ok h; obtain ⟨ks, c2, h2, h⟩ := h
          obtain ⟨rfl, rfl⟩ := pure_ok h
          exact ihF _ _ [] _ _ _ _ _ _ hp.1 hp.2 h2
        · exact mtP _ _ _ _ _ _ _ hs hp h
      · exact mtP _ _ _ _ _ _ _ hs hp h

end

/-! ## The theorems on the source -/

section
variable {E : Env} {C : RCtx V} {rc : Js → Option (String × List Js × Bool)} {d : Comp}
  {s : St V} {t : List (St V)}

/-- **The enclosing constructs are those of the source** (sec-svelteelementnamespace step 2): in every state
    of every run, every shown element is one of a `svelte:element` of the program whose ancestors, up to
    the component element, the snippet block or the root at which the walk of step 2 ends, are the
    regular elements and `svelte:element`s of `o.anc`, in this order; `o.opt` is the `namespace` option of
    its component and `o.x` is its `xmlns` attribute. -/
theorem source_at (hr : Run E C rc d (s :: t)) : ∀ o ∈ s.occs E d, ∃ e : Element,
    e.form = .special .element ∧ o.x = xmOf (xmlnsAttr e.attributes) ∧
      At E d o.opt (encl o.anc) (.element e) := by
  have h0 : AllAt E d (Rows.rootCtxCo E.co d.fragment).optNs (encl []) d.fragment :=
    fun k hk => .root (.inl rfl) hk
  cases hr with
  | mount hs =>
    unfold start at hs
    split at hs
    · rename_i hm
      cases hs
      exact (mount_src E C rc d bound).1 _ _ [] _ _ _ _ _ (ScOk.vals _) h0 hm
    · cases hs
  | flush _ hs =>
    unfold step at hs
    split at hs
    · rename_i hm
      cases hs
      exact (update_src E C rc d bound).1 _ _ [] _ _ _ _ _ _ (ScOk.vals _) h0 hm
    · cases hs

/-- `Near` on the source: the first ancestor that is a regular element or a `svelte:element` with a text
    `xmlns` attribute is a regular element named `name` (sec-svelteelementnamespace step 2). -/
inductive NearSrc : List Encl → String → Prop where
  | here (name : String) (A : List Encl) : NearSrc (.regular name :: A) name
  | dynamic {A : List Encl} {name : String} {x : Xm} : (∀ v, x ≠ .text v) → NearSrc A name →
      NearSrc (.dynamic x :: A) name

/-- The enclosing regular element that `Near` finds is the one that the source has there, and it is found
    whenever the source has one. -/
theorem near_src {name : String} (A : List Frame) : NearSrc (encl A) name ↔ ∃ ns, Near A name ns := by
  induction A with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
  | cons b A ih =>
    cases b with
    | regular m ns =>
      constructor
      · intro h; cases h; exact ⟨ns, .here _ _ _⟩
      · rintro ⟨_, h⟩; cases h; exact .here _ _
    | block =>
      constructor
      · intro h
        obtain ⟨ns, h⟩ := ih.mp h
        exact ⟨ns, .block h⟩
      · rintro ⟨_, h⟩
        cases h with
        | block h => exact ih.mpr ⟨_, h⟩
    | dynamic x =>
      constructor
      · intro h
        cases h with
        | dynamic hx h =>
          obtain ⟨ns, h⟩ := ih.mp h
          exact ⟨ns, .dynamic hx h⟩
      · rintro ⟨_, h⟩
        cases h with
        | dynamic hx h => exact .dynamic hx (ih.mpr ⟨_, h⟩)

/-- **svelte-element.ns.foreign-object** with the place in the source: an element of a `svelte:element`
    without an `xmlns` attribute whose enclosing regular element in the source is a `foreignObject` is in
    the HTML namespace, unless its tag is `svg`. -/
theorem foreign_object_src (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d)
    (hn : NearSrc (encl o.anc) "foreignObject") (hx : o.x = .none) (ht : o.tag ≠ "svg") :
    o.ns = htmlUri :=
  let ⟨_, h⟩ := (near_src _).mp hn
  foreign_object hr ho h hx ht

/-! ## In another `svelte:element` -/

/-- Step 2.c of SvelteElementNamespace for a `svelte:element` as the ancestor: directly in a
    `svelte:element`, or with only blocks between them, the static namespace without an `xmlns`
    attribute is the static namespace of that `svelte:element`. -/
theorem static_in_dynamic (opt : Ns) (x : Xm) (A : List Frame) : ∀ B : List Frame, (∀ b ∈ B, b = .block) →
    staticNs opt .none (B ++ .dynamic x :: A) = staticNs opt x A
  | [], _ => by cases x <;> rfl
  | b :: B, h => by
    cases h b List.mem_cons_self
    exact static_in_dynamic opt x A B fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- **svelte-element.ns.svg-parent**, in a `svelte:element` whose static namespace is SVG: that element is
    an SVG element whatever its tag is (`static_ns`), and so is the element in it. -/
theorem svg_parent_dynamic (hr : Run E C rc d (s :: t)) {o : Occ V} (ho : o ∈ s.occs E d) {x : Xm}
    {A B : List Frame} (ha : o.anc = B ++ .dynamic x :: A) (hB : ∀ b ∈ B, b = .block)
    (hs : staticNs o.opt x A = .svg) (hx : o.x = .none) : o.ns = svgUri := by
  rw [static_ns hr ho (by simp [hx]), hx, ha, static_in_dynamic _ _ _ _ hB, hs]
  rfl

end

end SvelteRender.Pkg16SpecialElements08
