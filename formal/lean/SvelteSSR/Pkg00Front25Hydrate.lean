/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the server output of a component with element properties, and its hydration
  (conformance.profile.hydration).

  `renderY` and `renderHeadY` are the two strings of `render`: those of the machine with the server view (`srvL`), where a property is an
  attribute or content, and the last title after the other content of the head (svelte-head.title.server).

  `hydrateY` takes the nodes that the target and `document.head` contain. The properties of the elements are not in these nodes: hydration
  gets them from the template, as the client does, so it checks that the nodes are the server view of what the template gives, and
  then hydrates the machine with the nodes that have the properties. `hydrate_html_y`: with the output of `render` in the document the
  hydrated component has the same state and shows the same as the mounted one, for all operations, inputs of the user included.
-/
import SvelteSSR.Pkg00Front25

namespace SvelteSSR.Pkg00Front25

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The server output -/

/-- The nodes of the head with `x` as in `liveL`: the contents of the `<svelte:head>` elements, then the last title. -/
def headY (x : Bool) (M : Markers) (p : App) : List (DNode Unit) :=
  let ps := piecesL x (Pkg00Front22.outNodes M p)
  srvL none ps.flatten ++ match (titlesL ps.flatten).getLast? with
    | some t => [.element .html "title".toList [] [] (if t = "" then [] else [.text t.toList])]
    | none => []

/-- The nodes of the body. -/
def bodyY (x : Bool) (M : Markers) (p : App) : List (DNode Unit) := srvL none (liveL x (Pkg00Front22.outNodes M p))

/-- `render(component, { props }).body` (sec-render). -/
def renderY (M : Markers) (p : App) : Str := serList (bodyY false M p)

/-- `render(component, { props }).head` (svelte-head.server). -/
def renderHeadY (M : Markers) (p : App) : Str := serList (headY false M p)

mutual
/-- The parser leaves the rows of a table in it: `parseHtml` does not have the rule that puts a `tbody` around them (`inTable`). -/
def rowsN : DNode Unit → Bool
  | .element _ _ as _ cs => decide (onlyIn as cs = cs) && rowsL cs
  | _ => true

/-- `rowsN` of each node. -/
def rowsL : List (DNode Unit) → Bool
  | [] => true
  | n :: ns => rowsN n && rowsL ns
end

/-- What the HTML parser has to make of the two strings. The command checks it. -/
def ReadBackY (M : Markers) (p : App) : Prop :=
  parseHtml (renderY M p) = bodyY true M p ∧ parseHtml (renderHeadY M p) = headY true M p ∧ rowsL (liveL true (Pkg00Front22.outNodes M p)) = true

instance (M : Markers) (p : App) : Decidable (ReadBackY M p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## Hydration -/

/-- `hydrate` with the nodes `ns` in the target and `hs` in `document.head`; `none` if they are not those that the server renders. -/
def hydrateY (M : Markers) (p : App) (ns hs : List (DNode Unit)) : Option (StY × List Ev) :=
  if ns = bodyY true M p ∧ hs = headY true M p then (Pkg00Front22.hydrateApp M p (Pkg00Front22.bodyNodes M p) (Pkg00Front22.headPieces M p)).map startY else none

/-- A component that is hydrated: `hydrate`, then the operations. -/
def runHydrateY (M : Markers) (p : App) (body head : Str) (ops : List OpY) : Option ((StY × List Step') × Bool) :=
  (hydrateY M p (parseHtml body) (parseHtml head)).map fun m =>
    let r := opsY ops m.1
    ((r.1.1, m.1.see m.2 :: r.1.2), r.2)

/-- The state without the comments that hydration adopted and the nodes around the component. -/
def StY.core (s : StY) : StY := { s with st := ⟨s.st.S, s.st.tree, [], [], []⟩ }

theorem core_see (s : StY) (evs : List Ev) : s.core.see evs = s.see evs := rfl

theorem core_op (o : OpY) (s : StY) : (opY o s.core).1.2 = (opY o s).1.2 ∧ (opY o s.core).2 = (opY o s).2 ∧
    (opY o s.core).1.1.core = (opY o s).1.1.core := by
  obtain ⟨⟨S, tree, cms, before, after⟩, ovs, title, focus, ups⟩ := s
  cases o with
  | event e => exact ⟨rfl, rfl, rfl⟩
  | user i p v t =>
    have hg : (StY.give (StY.core ⟨⟨S, tree, cms, before, after⟩, ovs, title, focus, ups⟩) i p v) =
        (StY.give ⟨⟨S, tree, cms, before, after⟩, ovs, title, focus, ups⟩ i p v).core := by
      simp only [StY.give, StY.core, StY.keyAt, StY.rows, StY.raw]
      split <;> rfl
    simp only [opY, hg]
    exact ⟨rfl, trivial, rfl⟩
  | write x v => cases tree <;> exact ⟨rfl, rfl, rfl⟩
  | flush k => cases tree <;> exact ⟨rfl, rfl, rfl⟩
  | unmount => cases tree <;> exact ⟨rfl, rfl, rfl⟩

theorem core_ops : ∀ (os : List OpY) {s t : StY}, s.core = t.core → (opsY os s).1.2 = (opsY os t).1.2 ∧ (opsY os s).2 = (opsY os t).2 ∧
    (opsY os s).1.1.core = (opsY os t).1.1.core
  | [], _, _, h => ⟨rfl, rfl, h⟩
  | o :: os, s, t, h => by
    obtain ⟨a1, a2, a3⟩ := core_op o s
    obtain ⟨b1, b2, b3⟩ := core_op o t
    rw [h] at a1 a2 a3
    have e1 := a1.symm.trans b1
    have e2 := a2.symm.trans b2
    have e3 := a3.symm.trans b3
    simp only [opsY, e2]
    split
    · obtain ⟨g1, g2, g3⟩ := core_ops os e3
      refine ⟨?_, g2, g3⟩
      simp only [g1, e1]
      rw [← core_see (opY o s).1.1, e3, core_see]
    · exact ⟨rfl, rfl, e3⟩

theorem reached_ops {p : App} : ∀ (os : List OpY) {s : StY}, ReachedY p s → ReachedY p (opsY os s).1.1
  | [], _, h => h
  | o :: os, s, h => by
    simp only [opsY]
    split
    · exact reached_ops os (.op o h)
    · exact .op o h

/-- **`hydrate` on a target that contains the HTML of `render`** (conformance.profile.hydration): if the HTML parser reads the two strings
    back, `hydrate` succeeds with the state that `mount` makes, and for all operations, also inputs of the user in the elements, each
    step has the same side effects in the same order, the same document, the same properties of the elements, the same title and the
    same focus. -/
theorem hydrate_html_y (M : Markers) (p : AppY) (h : ReadBackY M p.lower.lower) (ops : List OpY) :
    ∃ r, runHydrateY M p.lower.lower (renderY M p.lower.lower) (renderHeadY M p.lower.lower) ops = some r ∧
      r.1.2 = (runY p.lower.lower ops).1.2 ∧ r.2 = (runY p.lower.lower ops).2 ∧ r.1.1.core = (runY p.lower.lower ops).1.1.core := by
  obtain ⟨r, h1, h2, h3, -, -⟩ := Pkg00Front22.hydrate_runs M p.lower.lower [] [] (fun _ h => by cases h) []
  simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, Option.map_eq_some_iff] at h1
  obtain ⟨x, hx, rfl⟩ := h1
  have he : x.2 = (Pkg00Front22.mountApp p.lower.lower).2 := by
    obtain ⟨r', g1, -, -, -, g5⟩ := Pkg00Front22.hydrate_runs M p.lower.lower [] [] (fun _ h => by cases h) []
    simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, hx, Option.map_some, Option.some.injEq] at g1
    subst g1
    simp only [Pkg00Front22.runOps, Pkg00Front22.runClient, plain, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at g5
    exact g5.1.1
  have hc : (startY x).1.core = (startY (Pkg00Front22.mountApp p.lower.lower)).1.core := by
    have h2 : x.1.S = (Pkg00Front22.mountApp p.lower.lower).1.S := h2
    have h3 : x.1.tree = (Pkg00Front22.mountApp p.lower.lower).1.tree := h3
    simp only [startY, StY.core, refocus, StY.rows, h2, h3, he]
  obtain ⟨g1, g2, g3⟩ := core_ops ops hc
  refine ⟨(((opsY ops (startY x).1).1.1, (startY x).1.see (startY x).2 :: (opsY ops (startY x).1).1.2), (opsY ops (startY x).1).2), ?_, ?_, g2, g3⟩
  · unfold runHydrateY hydrateY
    rw [h.1, h.2.1, hx]
    simp only [and_self, ite_true, Option.map_some]
  · have : (startY x).2 = (startY (Pkg00Front22.mountApp p.lower.lower)).2 := by simp only [startY, he]
    simp only [runY, g1]
    rw [← core_see (startY x).1, hc, core_see, this]

/-- **Any component after hydration** (conformance.profile.hydration): after `hydrate` on the HTML of `render` and any operations, a flush
    that ends leaves the tree settled, and the document and the properties of the elements are those of the source for the current
    values, with what the user gave to them. -/
theorem hydrate_settled_y (M : Markers) (p : AppY) (h : ReadBackY M p.lower.lower) (ops : List OpY) :
    ∃ r, runHydrateY M p.lower.lower (renderY M p.lower.lower) (renderHeadY M p.lower.lower) ops = some r ∧
      ∀ n, r.1.1.st.tree = some n → ∀ k, (opY (.flush k) r.1.1).2 = true →
        let s' := (opY (.flush k) r.1.1).1.1
        (∃ n', s'.st.tree = some n' ∧ Settled p.lower.lower.tm s'.st.S n') ∧
          s'.body = cliL (stampL s'.ovsAt 0 (liveL true (p.lower.sem (seeA s'.st.S)).dom)) ∧
          s'.props = propsL (stampL s'.ovsAt 0 (liveL true (p.lower.sem (seeA s'.st.S)).dom)) := by
  obtain ⟨r, h1, -, -, h4⟩ := hydrate_html_y M p h ops
  refine ⟨r, h1, fun n hn k he => ?_⟩
  have hr : ReachedY p.lower.lower (runY p.lower.lower ops).1.1 := reached_ops ops .start
  obtain ⟨-, a2, a3⟩ := core_op (.flush k) r.1.1
  obtain ⟨-, b2, b3⟩ := core_op (.flush k) (runY p.lower.lower ops).1.1
  rw [h4] at a2 a3
  have ht : (runY p.lower.lower ops).1.1.st.tree = some n := by
    have := congrArg (fun s : StY => s.st.tree) h4
    exact this.symm.trans hn
  have key := client_all_y p hr ht k (b2.symm.trans (a2.trans he))
  have hc := a3.symm.trans b3
  generalize (opY (.flush k) r.1.1).1.1 = s at hc ⊢
  generalize (opY (.flush k) (runY p.lower.lower ops).1.1).1.1 = t at hc key
  obtain ⟨⟨S, tree, c, b, a⟩, ov, ti, fo, up⟩ := s
  obtain ⟨⟨S', tree', c', b', a'⟩, ov', ti', fo', up'⟩ := t
  simp only [StY.core, StY.mk.injEq, Pkg00Front22.St.mk.injEq, and_true] at hc
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hc
  exact key

end SvelteSSR.Pkg00Front25
