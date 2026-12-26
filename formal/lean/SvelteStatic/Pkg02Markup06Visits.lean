/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the fragments that the rules of `checkAll`
  visit (`fragVisits`) are exactly the fragments of the template with the constructs around them
  (`FragAt`, sec-content-restrictions, sec-fragments-syntax). The right side is defined on the
  structure of the template and does not mention the walk of the model.
-/
import SvelteStatic.Pkg02Markup06
import SvelteStatic.RowsConstRef

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.Rows SvelteStatic.XCtx SvelteStatic.A11y

/-- The fragment `l'` with the constructs `anc'` around it is nested in the fragment `l` with the
    constructs `anc` around it, at any depth (sec-fragments-syntax). -/
inductive Under : List Anc → List Node → List Anc → List Node → Prop
  | step {anc l n f} : n ∈ l → f ∈ childFragments n → Under anc l (ancOf n :: anc) f
  | deeper {anc l n f anc' l'} : n ∈ l → f ∈ childFragments n → Under (ancOf n :: anc) f anc' l' →
      Under anc l anc' l'

theorem Under.mono {anc : List Anc} {l m : List Node} {anc' : List Anc} {l' : List Node}
    (h : Under anc l anc' l') (hs : ∀ x ∈ l, x ∈ m) : Under anc m anc' l' := by
  cases h with
  | step h1 h2 => exact .step (hs _ h1) h2
  | deeper h1 h2 h3 => exact .deeper (hs _ h1) h2 h3

theorem fragAt_under {c : Component} {anc : List Anc} {l : List Node} {anc' : List Anc}
    {l' : List Node} (h : FragAt c anc l) (hu : Under anc l anc' l') : FragAt c anc' l' := by
  induction hu with
  | step h1 h2 => exact .inside h h1 h2
  | deeper h1 h2 _ ih => exact ih (.inside h h1 h2)

/-- The visit `v` is the fragment `l` itself or nested in it (sec-fragments-syntax). -/
def Among (anc : List Anc) (l : List Node) (v : FragVisit) : Prop :=
  (v.nodes = l ∧ v.ancestors = anc) ∨ Under anc l v.ancestors v.nodes

theorem Among.under {anc : List Anc} {n : Node} {f : List Node} {v : FragVisit}
    (h : Among (ancOf n :: anc) f v) (hf : f ∈ childFragments n) :
    Under anc [n] v.ancestors v.nodes := by
  rcases h with ⟨h1, h2⟩ | h
  · rw [h1, h2]; exact .step List.mem_cons_self hf
  · exact .deeper List.mem_cons_self hf h

/-- Every fragment that the visit lists is nested in the visited fragment (sec-fragments-syntax). -/
theorem under_of_visit (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : ∀ v ∈ visitNodes st env anc ign pend ns, Under anc ns v.ancestors v.nodes := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => ∀ v ∈ visitNode st env anc ign n, Under anc [n] v.ancestors v.nodes)
    (motive_2 := fun env anc ign b => ∀ v ∈ visitSnippet st env anc ign b,
      Under anc [.snippetBlock b] v.ancestors v.nodes)
    (motive_3 := fun env anc ign pend ns => ∀ v ∈ visitNodes st env anc ign pend ns,
      Under anc ns v.ancestors v.nodes)
    (motive_4 := fun env anc ign b => ∀ v ∈ visitKey st env anc ign b,
      Under anc [.keyBlock b] v.ancestors v.nodes)
    (motive_5 := fun env anc ign b => ∀ v ∈ visitAwait st env anc ign b,
      Under anc [.awaitBlock b] v.ancestors v.nodes)
    (motive_6 := fun env anc ign form kind cl =>
      ∀ v ∈ visitClause st env anc ign form kind cl, ∃ cl', cl = some cl' ∧ Among anc cl'.body v)
    (motive_7 := fun env anc ign p => ∀ v ∈ visitPending st env anc ign p,
      ∃ body, p = some body ∧ Among anc body v)
    (motive_8 := fun env anc ign b => ∀ v ∈ visitEach st env anc ign b,
      Under anc [.eachBlock b] v.ancestors v.nodes)
    (motive_9 := fun env anc ign keyed size p => ∀ v ∈ visitEachElse st env anc ign keyed size p,
      ∃ body, p = some body ∧ Among anc body v)
    (motive_10 := fun env anc ign b => ∀ v ∈ visitIf st env anc ign b,
      Under anc [.ifBlock b] v.ancestors v.nodes)
    (motive_11 := fun env anc ign p => ∀ v ∈ visitElse st env anc ign p,
      ∃ body, p = some body ∧ Among anc body v)
    (motive_12 := fun env anc ign bs => ∀ v ∈ visitBranches st env anc ign bs,
      ∃ br ∈ bs, Among anc br.body v)
    (motive_13 := fun env anc ign br => ∀ v ∈ visitBranch st env anc ign br,
      Among anc br.body v)
    (motive_14 := fun env anc ign e => ∀ v ∈ visitElement st env anc ign e,
      Under anc [.element e] v.ancestors v.nodes)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    env anc ign pend ns
  -- visitNode, one case per constructor that has fragments
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intro t env anc ign h1 h2 h3 h4 h5 h6 v hv
    cases t <;> simp_all [visitNode]
  -- visitElement
  · intro env anc ign form name nsp attrs children ending sp
    intros; rename_i ih v hv
    simp only [visitElement, List.mem_cons] at hv
    refine Among.under (n := .element ⟨form, name, nsp, attrs, children, ending, sp⟩) (f := children)
      ?_ List.mem_cons_self
    rcases hv with rfl | hv
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (ih v hv)
  -- visitBranch
  · intro env anc ign test body sp
    intros; rename_i ih v hv
    simp only [visitBranch, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (ih v hv)
  -- visitIf
  · intro env anc ign branches alternate sp ih1 ih2 v hv
    simp only [visitIf, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨br, hbr, hf⟩ := ih1 v hv
      exact Among.under (n := .ifBlock ⟨branches, alternate, sp⟩) hf
        (List.mem_append_left _ (List.mem_map_of_mem hbr))
    · obtain ⟨body, hb, hf⟩ := ih2 v hv
      exact Among.under (n := .ifBlock ⟨branches, alternate, sp⟩) hf
        (List.mem_append_right _ (by simp [hb]))
  -- visitEach
  · intro env anc ign expr ctx idx key body fallback sp
    intros; rename_i ih1 ih2 v hv
    simp only [visitEach, List.mem_append, List.mem_cons] at hv
    rcases hv with hv | hv
    · refine Among.under (n := .eachBlock ⟨expr, ctx, idx, key, body, fallback, sp⟩) (f := body) ?_
        (List.mem_append_left _ List.mem_cons_self)
      rcases hv with rfl | hv
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (ih1 v hv)
    · obtain ⟨fb, hb, hf⟩ := ih2 v hv
      exact Among.under (n := .eachBlock ⟨expr, ctx, idx, key, body, fallback, sp⟩) hf
        (List.mem_append_right _ (by simp [hb]))
  -- visitAwait
  · intro env anc ign expr pending th ca sp
    intros; rename_i ih1 ih2 ih3 v hv
    simp only [visitAwait, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨p, hp, hf⟩ := ih1 v hv
      exact Among.under (n := .awaitBlock ⟨expr, pending, th, ca, sp⟩) hf
        (List.mem_append_left _ (List.mem_append_left _ (by simp [hp])))
    · obtain ⟨cl, hc, hf⟩ := ih2 v hv
      exact Among.under (n := .awaitBlock ⟨expr, pending, th, ca, sp⟩) hf
        (List.mem_append_left _ (List.mem_append_right _ (by simp [hc])))
    · obtain ⟨cl, hc, hf⟩ := ih3 v hv
      exact Among.under (n := .awaitBlock ⟨expr, pending, th, ca, sp⟩) hf
        (List.mem_append_right _ (by simp [hc]))
  -- visitKey
  · intro env anc ign expr body sp
    intros; rename_i ih v hv
    simp only [visitKey, List.mem_cons] at hv
    refine Among.under (n := .keyBlock ⟨expr, body, sp⟩) (f := body) ?_ List.mem_cons_self
    rcases hv with rfl | hv
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (ih v hv)
  -- visitSnippet
  · intro env anc ign name tps params body sp
    intros; rename_i ih v hv
    simp only [visitSnippet, List.mem_cons] at hv
    refine Among.under (n := .snippetBlock ⟨name, tps, params, body, sp⟩) (f := body) ?_
      List.mem_cons_self
    rcases hv with rfl | hv
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (ih v hv)
  -- visitNodes
  · intro env anc ign pend v hv; simp [visitNodes] at hv
  · intro env anc ign pend ns cm ih v hv
    simp only [visitNodes] at hv
    exact (ih v hv).mono (fun x hx => List.mem_cons_of_mem _ hx)
  · intro env anc ign pend ns t ih v hv
    simp only [visitNodes] at hv
    exact (ih v hv).mono (fun x hx => List.mem_cons_of_mem _ hx)
  · intro env anc ign pend n ns h1 h2 ih1 ih2 v hv
    have hv' : v ∈ visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns := by
      cases n with
      | comment cm => exact (h1 cm rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => simpa [visitNodes] using hv
    simp only [List.mem_append] at hv'
    rcases hv' with hv | hv
    · exact (ih1 v hv).mono (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
    · exact (ih2 v hv).mono (fun x hx => List.mem_cons_of_mem _ hx)
  -- visitBranches
  · intro env anc ign v hv; simp [visitBranches] at hv
  · intro env anc ign br brs ih1 ih2 v hv
    simp only [visitBranches, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ⟨br, List.mem_cons_self, ih1 v hv⟩
    · obtain ⟨b, hb, hf⟩ := ih2 v hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hf⟩
  -- visitPending
  · intro env anc ign v hv; simp [visitPending] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitPending, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨body, rfl, .inr (ih v hv)⟩
  -- visitEachElse
  · intro env anc ign keyed size v hv; simp [visitEachElse] at hv
  · intro env anc ign keyed size body
    intros; rename_i ih v hv
    simp only [visitEachElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨body, rfl, .inr (ih v hv)⟩
  -- visitElse
  · intro env anc ign v hv; simp [visitElse] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨body, rfl, .inr (ih v hv)⟩
  -- visitClause
  · intro env anc ign form kind v hv; simp [visitClause] at hv
  · intro env anc ign form kind pat body inOpen sp
    intros; rename_i ih v hv
    simp only [visitClause, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, .inr (ih v hv)⟩

/-- The visit of a node lists each of its fragments, with the visits nested in it
    (sec-fragments-syntax). -/
theorem visit_child (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) {n : Node}
    {f : List Node} (hf : f ∈ childFragments n) :
    ∃ env', (∃ v ∈ visitNode st env anc ign n, v.nodes = f ∧ v.ancestors = ancOf n :: anc) ∧
      ∀ v ∈ visitNodes st env' (ancOf n :: anc) ign [] f, v ∈ visitNode st env anc ign n := by
  have branch : ∀ {anc' : List Anc} {br : IfBranch}, ∃ env',
      (∃ v ∈ visitBranch st env anc' ign br, v.nodes = br.body ∧ v.ancestors = anc') ∧
        ∀ v ∈ visitNodes st env' anc' ign [] br.body, v ∈ visitBranch st env anc' ign br := by
    intro anc' br
    obtain ⟨test, body, sp⟩ := br
    simp only [visitBranch]
    exact ⟨_, ⟨_, List.mem_cons_self, rfl, rfl⟩, fun v hv => List.mem_cons_of_mem _ hv⟩
  have clause : ∀ {anc' : List Anc} {form kind} {cl : AwaitClause}, ∃ env',
      (∃ v ∈ visitClause st env anc' ign form kind (some cl), v.nodes = cl.body ∧ v.ancestors = anc') ∧
        ∀ v ∈ visitNodes st env' anc' ign [] cl.body, v ∈ visitClause st env anc' ign form kind (some cl) := by
    intro anc' form kind cl
    obtain ⟨pat, body, inOpen, sp⟩ := cl
    simp only [visitClause]
    exact ⟨_, ⟨_, List.mem_cons_self, rfl, rfl⟩, fun v hv => List.mem_cons_of_mem _ hv⟩
  cases n with
  | element e =>
    cases List.mem_singleton.mp hf
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [visitNode, visitElement]
    exact ⟨_, ⟨_, List.mem_cons_self, rfl, rfl⟩, fun v hv => List.mem_cons_of_mem _ hv⟩
  | ifBlock b =>
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [visitNode, visitIf]
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hf
      obtain ⟨env', ⟨v, hv, h⟩, h'⟩ := branch (anc' := Anc.block .if_ :: anc) (br := br)
      have sub := visitBranches_sub st env (Anc.block .if_ :: anc) ign br branches hbr
      exact ⟨env', ⟨v, List.mem_append_left _ (sub v hv), h⟩,
        fun v hv => List.mem_append_left _ (sub v (h' v hv))⟩
    · cases alternate with
      | none => cases hf
      | some alt =>
        cases List.mem_singleton.mp hf
        simp only [visitElse]
        exact ⟨_, ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩,
          fun v hv => List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩
  | eachBlock b =>
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [visitNode, visitEach]
    rcases List.mem_append.mp hf with hf | hf
    · cases List.mem_singleton.mp hf
      exact ⟨_, ⟨_, List.mem_append_left _ List.mem_cons_self, rfl, rfl⟩,
        fun v hv => List.mem_append_left _ (List.mem_cons_of_mem _ hv)⟩
    · cases fallback with
      | none => cases hf
      | some fb =>
        cases List.mem_singleton.mp hf
        simp only [visitEachElse]
        exact ⟨_, ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩,
          fun v hv => List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩
  | awaitBlock b =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only [visitNode, visitAwait]
    rcases List.mem_append.mp hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · cases pending with
        | none => cases hf
        | some p =>
          cases List.mem_singleton.mp hf
          simp only [visitPending]
          exact ⟨_, ⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), rfl, rfl⟩,
            fun v hv => List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hv))⟩
      · cases th with
        | none => cases hf
        | some cl =>
          cases List.mem_singleton.mp hf
          obtain ⟨env', ⟨v, hv, h⟩, h'⟩ :=
            clause (anc' := Anc.block .await :: anc) (form := .thenValue) (kind := .awaitThen) (cl := cl)
          exact ⟨env', ⟨v, List.mem_append_left _ (List.mem_append_right _ hv), h⟩,
            fun v hv => List.mem_append_left _ (List.mem_append_right _ (h' v hv))⟩
    · cases ca with
      | none => cases hf
      | some cl =>
        cases List.mem_singleton.mp hf
        obtain ⟨env', ⟨v, hv, h⟩, h'⟩ :=
          clause (anc' := Anc.block .await :: anc) (form := .catchError) (kind := .awaitCatch) (cl := cl)
        exact ⟨env', ⟨v, List.mem_append_right _ hv, h⟩, fun v hv => List.mem_append_right _ (h' v hv)⟩
  | keyBlock b =>
    cases List.mem_singleton.mp hf
    obtain ⟨expr, body, sp⟩ := b
    simp only [visitNode, visitKey]
    exact ⟨_, ⟨_, List.mem_cons_self, rfl, rfl⟩, fun v hv => List.mem_cons_of_mem _ hv⟩
  | snippetBlock b =>
    cases List.mem_singleton.mp hf
    obtain ⟨name, tps, params, body, sp⟩ := b
    simp only [visitNode, visitSnippet]
    exact ⟨_, ⟨_, List.mem_cons_self, rfl, rfl⟩, fun v hv => List.mem_cons_of_mem _ hv⟩
  | _ => cases hf

/-- A node with fragments is visited (sec-fragments-syntax). -/
theorem visited_of_child {n : Node} {f : List Node} (hf : f ∈ childFragments n) : nodeVisited n = true := by
  cases n <;> first | rfl | exact absurd hf (by simp [childFragments])

/-- **The visited fragments** (sec-content-restrictions): the rules of `checkAll` see exactly the
    fragments of the template, each with the constructs around it, innermost first. -/
theorem visits_iff (st : JsStatic) (c : Component) (anc : List Anc) (l : List Node) :
    (∃ v ∈ fragVisits st c, v.nodes = l ∧ v.ancestors = anc) ↔ FragAt c anc l := by
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    simp only [fragVisits, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact .root
    · exact fragAt_under .root (under_of_visit st _ _ _ _ _ v hv)
  · intro h
    -- a visited fragment and everything that its visit lists
    suffices h : ∃ env ign, (∃ v ∈ fragVisits st c, v.nodes = l ∧ v.ancestors = anc) ∧
        ∀ v ∈ visitNodes st env anc ign [] l, v ∈ fragVisits st c from h.elim fun _ h => h.elim fun _ h => h.1
    induction h with
    | root => exact ⟨rootEnv st c, [], ⟨_, List.mem_cons_self, rfl, rfl⟩, fun v hv => List.mem_cons_of_mem _ hv⟩
    | @inside anc l n f _ hn hf ih =>
      obtain ⟨env, ign, -, h⟩ := ih
      obtain ⟨ign', h1⟩ := visitNodes_sub st env anc n (visited_of_child hf) l hn ign []
      obtain ⟨env', ⟨v, hv, h2⟩, h3⟩ := visit_child st env anc ign' hf
      exact ⟨env', ign', ⟨v, h _ (h1 _ hv), h2⟩, fun v hv => h _ (h1 _ (h3 v hv))⟩

end SvelteStatic.Pkg02Markup06
