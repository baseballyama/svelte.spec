/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the style sheets that compiled custom
  element components inject (ce.compile.css-injected; AppendStyles, sec-css-output-injected-client).

  A page is a set of anchors given by their ancestors: ordinary nodes and the shadow roots that they
  are inside of. Instances of custom element components are created by hosts, with or without a shadow
  root, or by `mount` as ordinary components, anywhere: in the document, in the shadow root of
  another element, or in a detached tree. A creation leaves the style sheet of the component for the
  first flush (ce.compile.css-before-effects), which adds it to the root node of the anchor unless a
  `style` element with its hash is there.

  Theorems, for every program: `css_added` and `css_only` (which style sheets a root node has),
  `css_once`, `css_option_irrelevant`, and `rootOf_shadow` and `rootOf_document` (what the root node of
  an anchor is).
-/
import SvelteElements.Full.Select

namespace SvelteElements.Pkg19CustomElements06.Css

open SvelteElements.Full

/-- A component with `<svelte:options customElement>`: the hash of its style sheet, if it has one, and
    whether its `css` compile option is `"injected"` (options.css.injected; false: `"external"`). -/
structure Sheet where
  hash : Option String
  injected : Bool
deriving Repr

/-- The style sheet that the compiled component adds itself when it is instantiated
    (sec-css-output-injected-client): the compiler decides with `injectsStyles`, for a component that is
    a custom element and has no custom renderer. -/
def Sheet.compiled (c : Sheet) : Option String :=
  if injectsStyles false true c.injected then c.hash else none

/-- An ancestor of an anchor: an ordinary node, or the shadow root of the element `k`. -/
inductive Anc where
  | node
  | shadow (k : Nat)
deriving DecidableEq, Repr

/-- The place where a style sheet goes: the `head` of the document or a shadow root. -/
inductive Root where
  | head
  | shadow (k : Nat)
deriving DecidableEq, Repr

/-- The target for the anchor with the ancestors `p`, from the innermost (sec-css-output-injected-client
    step 3): the innermost shadow root that contains it, else the `head` of the document, also for a
    detached tree. -/
def rootOf : List Anc → Root
  | [] => .head
  | .node :: p => rootOf p
  | .shadow k :: _ => .shadow k

/-- An instance of the component number `c`: created by the host `k` (sec-host-connected), which is
    under `at` and has a shadow root or not, or by `mount` with a target whose ancestors are `at`. -/
inductive Made where
  | hosted (c k : Nat) (shadow : Bool) (at_ : List Anc)
  | mounted (c : Nat) (at_ : List Anc)
deriving Repr

/-- The number of the component of an instance. -/
def Made.comp : Made → Nat
  | .hosted c _ _ _ | .mounted c _ => c

/-- The ancestors of the anchor of an instance (sec-host-connected step 10, ce.lifecycle.target): the
    shadow root of its host, or the host itself; the target of `mount`. -/
def Made.anchor : Made → List Anc
  | .hosted _ k true p => .shadow k :: p
  | .hosted _ _ false p => .node :: p
  | .mounted _ p => .node :: p

/-- A page: the hashes of the style elements of each root node in document order, and the instances
    created since the last flush. -/
structure Page where
  styles : Root → List String
  pending : List Made

/-- A page without styles. -/
def Page.new : Page := ⟨fun _ => [], []⟩

/-- AppendStyles for the instance `m` (sec-css-output-injected-client). -/
def append (cs : List Sheet) (st : Root → List String) (m : Made) : Root → List String :=
  match cs[m.comp]?.bind Sheet.compiled with
  | none => st
  | some h =>
    let r := rootOf m.anchor
    if (st r).contains h then st else fun r' => if r' = r then st r ++ [h] else st r'

/-- An operation: an instance is created, or the page is flushed (sec-flush). -/
inductive COp where
  | create (m : Made)
  | flush
deriving Repr

/-- Run an operation. -/
def step (cs : List Sheet) (p : Page) : COp → Page
  | .create m => { p with pending := p.pending ++ [m] }
  | .flush => ⟨p.pending.foldl (append cs) p.styles, []⟩

/-- Run a program on a new page. -/
def run (cs : List Sheet) (ops : List COp) : Page := ops.foldl (step cs) Page.new

/-! ## The root node of an anchor -/

/-- The root node is the shadow root `k` exactly when it is the innermost one around the anchor. -/
theorem rootOf_shadow (k : Nat) : ∀ p : List Anc,
    rootOf p = .shadow k ↔ ∃ a b, p = a ++ .shadow k :: b ∧ ∀ x ∈ a, x = .node
  | [] => by simp [rootOf]
  | .node :: p => by
    simp only [rootOf, rootOf_shadow k p]
    constructor
    · rintro ⟨a, b, rfl, h⟩
      exact ⟨.node :: a, b, rfl, by simpa using h⟩
    · rintro ⟨a, b, h1, h⟩
      cases a with
      | nil => cases h1
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h1
        exact ⟨a, b, h1.2, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
  | .shadow j :: p => by
    simp only [rootOf, Root.shadow.injEq]
    constructor
    · rintro rfl; exact ⟨[], p, rfl, by simp⟩
    · rintro ⟨a, b, h1, h⟩
      cases a with
      | nil => simp only [List.nil_append, List.cons.injEq, Anc.shadow.injEq] at h1; exact h1.1
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h1
        have := h x (List.mem_cons_self ..)
        rw [← h1.1] at this; cases this

/-- The style sheet goes to the `head` exactly when no shadow root contains the anchor. -/
theorem rootOf_document : ∀ p : List Anc, rootOf p = .head ↔ ∀ x ∈ p, x = .node
  | [] => by simp [rootOf]
  | .node :: p => by simp [rootOf, rootOf_document p]
  | .shadow j :: p => by simp [rootOf]

/-! ## The style sheets of a page -/

/-- The instances that a program creates before its last flush. -/
def flushed (ops : List COp) : List Made :=
  (ops.foldl (fun (acc : List Made × List Made) op => match op with
    | .create m => (acc.1, acc.2 ++ [m])
    | .flush => (acc.1 ++ acc.2, [])) ([], [])).1

/-- What a list of style elements of the root nodes is after the instances `ms` ran AppendStyles. -/
structure Ok (cs : List Sheet) (ms : List Made) (st : Root → List String) : Prop where
  mem : ∀ r h, h ∈ st r ↔ ∃ m ∈ ms, rootOf m.anchor = r ∧ cs[m.comp]?.bind (·.hash) = some h
  nodup : ∀ r, (st r).Nodup

theorem compiled_eq (c : Sheet) : c.compiled = c.hash := by
  simp [Sheet.compiled, injectsStyles]

theorem compiled_fun : Sheet.compiled = (·.hash) := funext compiled_eq

theorem ok_append {cs : List Sheet} {ms : List Made} {st : Root → List String} (h : Ok cs ms st) (m : Made) :
    Ok cs (ms ++ [m]) (append cs st m) := by
  unfold append
  rw [compiled_fun]
  cases hc : cs[m.comp]?.bind (·.hash) with
  | none =>
    refine ⟨fun r g => ?_, h.nodup⟩
    rw [h.mem]
    constructor
    · rintro ⟨m', a, b⟩; exact ⟨m', List.mem_append_left _ a, b⟩
    · rintro ⟨m', a, b, c⟩
      rcases List.mem_append.mp a with a | a
      · exact ⟨m', a, b, c⟩
      · simp only [List.mem_singleton] at a; subst a; rw [hc] at c; cases c
  | some g0 =>
    dsimp only
    split
    · rename_i hin
      have hin : g0 ∈ st (rootOf m.anchor) := by simpa using hin
      refine ⟨fun r g => ?_, h.nodup⟩
      rw [h.mem]
      constructor
      · rintro ⟨m', a, b⟩; exact ⟨m', List.mem_append_left _ a, b⟩
      · rintro ⟨m', a, b, c⟩
        rcases List.mem_append.mp a with a | a
        · exact ⟨m', a, b, c⟩
        · simp only [List.mem_singleton] at a; subst a
          rw [hc] at c; cases c
          rw [b] at hin
          exact (h.mem _ _).mp hin
    · rename_i hin
      have hin : g0 ∉ st (rootOf m.anchor) := by simpa using hin
      refine ⟨fun r g => ?_, fun r => ?_⟩
      · split
        · rename_i hr; subst hr
          rw [List.mem_append, h.mem]
          constructor
          · rintro (⟨m', a, b⟩ | a)
            · exact ⟨m', List.mem_append_left _ a, b⟩
            · simp only [List.mem_singleton] at a; subst a
              exact ⟨m, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, hc⟩
          · rintro ⟨m', a, b, c⟩
            rcases List.mem_append.mp a with a | a
            · exact .inl ⟨m', a, b, c⟩
            · simp only [List.mem_singleton] at a; subst a
              rw [hc] at c; cases c; exact .inr (List.mem_singleton.mpr rfl)
        · rename_i hr
          rw [h.mem]
          constructor
          · rintro ⟨m', a, b⟩; exact ⟨m', List.mem_append_left _ a, b⟩
          · rintro ⟨m', a, b, c⟩
            rcases List.mem_append.mp a with a | a
            · exact ⟨m', a, b, c⟩
            · simp only [List.mem_singleton] at a; subst a; exact absurd b.symm hr
      · split
        · rename_i hr; subst hr
          rw [List.nodup_append]
          refine ⟨h.nodup _, by simp, ?_⟩
          intro a ha b hb e
          simp only [List.mem_singleton] at hb
          subst hb; subst e; exact hin ha
        · exact h.nodup r

theorem ok_fold {cs : List Sheet} : ∀ (ms' ms : List Made) {st : Root → List String}, Ok cs ms st →
    Ok cs (ms ++ ms') (ms'.foldl (append cs) st)
  | [], ms, st, h => by simpa using h
  | m :: ms', ms, st, h => by
    have := ok_fold ms' (ms ++ [m]) (ok_append h m)
    simpa using this

theorem ok_run (cs : List Sheet) (ops : List COp) : Ok cs (flushed ops) (run cs ops).styles := by
  have key : ∀ (ops : List COp) (a b : List Made) (p : Page), Ok cs a p.styles → p.pending = b →
      Ok cs (ops.foldl (fun (acc : List Made × List Made) op => match op with
        | .create m => (acc.1, acc.2 ++ [m])
        | .flush => (acc.1 ++ acc.2, [])) (a, b)).1 (ops.foldl (step cs) p).styles := by
    intro ops
    induction ops with
    | nil => intro a b p h _; exact h
    | cons op ops ih =>
      intro a b p h hb
      cases op with
      | create m => exact ih a (b ++ [m]) _ h (by show p.pending ++ [m] = _; rw [hb])
      | flush => subst hb; exact ih _ [] _ (ok_fold p.pending a h) rfl
  exact key ops [] [] Page.new ⟨by simp [Page.new], fun _ => List.nodup_nil⟩ rfl

/-- ce.compile.css-injected: after the flush that follows the creation of an instance of a custom
    element component with a style sheet, the innermost shadow root that contains the anchor of the
    instance has the style sheet, or the `head` of the document when none does, whatever the `css`
    option of the component is (`c.injected` is arbitrary) and however the instance was made. -/
theorem css_added (cs : List Sheet) (ops : List COp) (m : Made) (hm : m ∈ flushed ops) (c : Sheet)
    (hc : cs[m.comp]? = some c) (h : String) (hh : c.hash = some h) :
    h ∈ (run cs ops).styles (rootOf m.anchor) :=
  ((ok_run cs ops).mem _ _).mpr ⟨m, hm, rfl, by rw [hc]; exact hh⟩

/-- ce.compile.css-injected: a root node gets no other style sheet: each one is that of a component
    with an instance whose anchor has this root node. -/
theorem css_only (cs : List Sheet) (ops : List COp) (r : Root) (h : String)
    (hh : h ∈ (run cs ops).styles r) :
    ∃ m ∈ flushed ops, rootOf m.anchor = r ∧ ∃ c, cs[m.comp]? = some c ∧ c.hash = some h := by
  obtain ⟨m, a, b, c⟩ := ((ok_run cs ops).mem _ _).mp hh
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp c
  exact ⟨m, a, b, x, h1, h2⟩

/-- ce.compile.css-injected: a style sheet is added at most once per root node. -/
theorem css_once (cs : List Sheet) (ops : List COp) (r : Root) : ((run cs ops).styles r).Nodup :=
  (ok_run cs ops).nodup r

/-- ce.compile.css-injected: the page does not depend on the `css` options of the components. -/
theorem css_option_irrelevant (cs : List Sheet) (f : Nat → Bool) (ops : List COp) :
    run (cs.mapIdx fun i c => { c with injected := f i }) ops = run cs ops := by
  have ha : append (cs.mapIdx fun i c => { c with injected := f i }) = append cs := by
    funext st m
    unfold append
    rw [compiled_fun, List.getElem?_mapIdx]
    cases cs[m.comp]? <;> rfl
  have hs : step (cs.mapIdx fun i c => { c with injected := f i }) = step cs := by
    funext p op
    cases op with
    | create m => rfl
    | flush => simp only [step, ha]
  unfold run
  rw [hs]

end SvelteElements.Pkg19CustomElements06.Css
