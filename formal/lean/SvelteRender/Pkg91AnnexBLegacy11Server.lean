/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: the server output of slot elements
  (sec-slot-element-server), and the two modes of components (legacy.slot.runes-mode).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11Where

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Env)

section
variable {V : Type} {O : Ops V} {P : List (Comp V)}

/-! ## The server (legacy.slot.server) -/

/-- The client result `r` of an instantiation and the server result `s` agree: the same document and the same
    state cells, or the same exception. -/
def Same {α : Type} (html : α → List Ht) : R V (α × St V) → R V (List Ht × List V) → Prop
  | .ok (x, st), .ok (h, σ) => h = html x ∧ σ = st.cells
  | .error e, .error e' => e = e'
  | _, _ => False

theorem viewL_append : ∀ a b : List (In V), viewL (a ++ b) = viewL a ++ viewL b
  | [], _ => rfl
  | x :: a, b => by simp [viewL, viewL_append a b]

theorem server_same (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (st : St V),
      Same viewL (mL O P n sc ns st) (sL O P n sc ns st.cells)) ∧
    (∀ (sc : Sc V) (nd : Nd V) (st : St V), Same view (mN O P n sc nd st) (sN O P n sc nd st.cells)) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (st : St V),
      Same viewL (mPs O P n ps st) (sPs O P n ps st.cells)) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [mL, mN, mPs, sL, sN, sPs, Same]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns st => ?_, fun sc nd st => ?_, fun ps st => ?_⟩
    · cases ns with
      | nil => simp only [mL, sL, Same, viewL, and_self]
      | cons nd ns =>
        have h1 := i2 sc nd st
        simp only [mL, sL]
        rcases a : mN O P n sc nd st with e | ⟨x, st1⟩ <;> rcases b : sN O P n sc nd st.cells with e' | ⟨h, σ⟩ <;>
          rw [a, b] at h1 <;> simp only [Same] at h1
        · subst h1; exact rfl
        · obtain ⟨rfl, rfl⟩ := h1
          have h2 := i1 sc ns st1
          simp only [bind, Except.bind]
          rcases c : mL O P n sc ns st1 with e | ⟨xs, st2⟩ <;> rcases d : sL O P n sc ns st1.cells with e' | ⟨h, σ⟩ <;>
            rw [c, d] at h2 <;> simp only [Same] at h2
          · subst h2; exact rfl
          · obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, rfl⟩
    · simp only [mN, sN]
      rcases initState O (scriptOf O P sc nd).1 (scriptOf O P sc nd).2 st.cells with e | σ
      · exact rfl
      · simp only [bind, Except.bind]
        rcases resolve O P σ (List.range' st.cells.length (scriptOf O P sc nd).2.length) sc nd with e | ⟨hd, parts⟩
        · exact rfl
        · have h2 := i3 parts ⟨σ, st.next + 1⟩
          simp only at h2 ⊢
          rcases c : mPs O P n parts ⟨σ, st.next + 1⟩ with e | ⟨xs, st2⟩ <;> rcases d : sPs O P n parts σ with e' | ⟨h, σ'⟩ <;>
            rw [c, d] at h2 <;> simp only [Same] at h2
          · subst h2; exact rfl
          · obtain ⟨rfl, rfl⟩ := h2; exact ⟨by simp only [view], rfl⟩
    · cases ps with
      | nil => simp only [mPs, sPs, Same, viewL, and_self]
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        have h1 := i1 sc ns st
        simp only [mPs, sPs]
        rcases a : mL O P n sc ns st with e | ⟨x, st1⟩ <;> rcases b : sL O P n sc ns st.cells with e' | ⟨h, σ⟩ <;>
          rw [a, b] at h1 <;> simp only [Same] at h1
        · subst h1; exact rfl
        · obtain ⟨rfl, rfl⟩ := h1
          have h2 := i3 ps st1
          simp only [bind, Except.bind]
          rcases c : mPs O P n ps st1 with e | ⟨xs, st2⟩ <;> rcases d : sPs O P n ps st1.cells with e' | ⟨h, σ⟩ <;>
            rw [c, d] at h2 <;> simp only [Same] at h2
          · subst h2; exact rfl
          · obtain ⟨rfl, rfl⟩ := h2; exact ⟨by simp only [viewL, view], rfl⟩

/-- **legacy.slot.server.** The server output of a program is the document that the client creates when it
    mounts the program: every slot element is rendered as its content, with its `let:` bindings, or as its
    fallback content, as on the client. -/
theorem server (props : List (Attr V)) (n : Nat) {xs : List (In V)} {st : St V}
    (h : mL O P n Sc.top (root props) ⟨[], 0⟩ = .ok (xs, st)) :
    sL O P n Sc.top (root props) [] = .ok (viewL xs, st.cells) := by
  have := (server_same (O := O) (P := P) n).1 Sc.top (root props) ⟨[], 0⟩
  rw [h] at this
  rcases b : sL O P n Sc.top (root props) [] with e | ⟨y, σ⟩
  · rw [show (⟨[], 0⟩ : St V).cells = [] from rfl, b] at this; exact this.elim
  · rw [show (⟨[], 0⟩ : St V).cells = [] from rfl, b] at this
    obtain ⟨rfl, rfl⟩ := this; rfl

/-- **legacy.slot.server, at a slot element.** The server output of a slot element in a component that has
    received `kids` is that of its content when there is any for its name, in the scope of the parent with the
    slot props of the slot element, and otherwise that of its fallback content. -/
theorem server_slot {n : Nat} {sc : Sc V} {sattrs : List (Attr V)} {slets l : List Let} {kids fb : List (Nd V)}
    {env : Env V} {up : Up V} (hu : sc.up = .some l kids env up) (σ : List V) :
    sN O P (n + 2) sc (.slot sattrs slets fb) σ = sPs O P (n + 1)
      [if present (slotName sattrs) kids then
        (contentSc O (if slotName sattrs = "default" then l else []) env up sattrs (sc.enter O slets).env,
          content (slotName sattrs) kids)
      else (sc.enter O slets, fb)] σ := by
  rw [sN]
  simp only [scriptOf, initState, resolve, hu, Up.fill, bind, Except.bind]
  cases present (slotName sattrs) kids <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rename_i h <;> rw [h] <;> rfl

/-! ## Modes (legacy.slot.runes-mode) -/

/-- Two programs that differ at most in the modes of their components. -/
def SameButMode (P P' : List (Comp V)) : Prop :=
  P.map (fun C => { C with runes := false }) = P'.map (fun C => { C with runes := false })

theorem SameButMode.get {P P' : List (Comp V)} (h : SameButMode P P') (c : Nat) :
    (P[c]? = none ∧ P'[c]? = none) ∨ ∃ C C', P[c]? = some C ∧ P'[c]? = some C' ∧ C.props = C'.props ∧
      C.state = C'.state ∧ C.tmpl = C'.tmpl := by
  have := congrArg (·[c]?) h
  simp only [List.getElem?_map] at this
  rcases a : P[c]? with _ | C <;> rcases b : P'[c]? with _ | C' <;> rw [a, b] at this <;> simp at this
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨C, C', rfl, rfl, this⟩

theorem mode_resolve {P P' : List (Comp V)} (h : SameButMode P P') (σ : List V) (own : List Nat) (sc : Sc V)
    (nd : Nd V) : resolve O P σ own sc nd = resolve O P' σ own sc nd ∧
      scriptOf O P sc nd = scriptOf O P' sc nd := by
  cases nd with
  | comp c attrs lets kids =>
    simp only [resolve, scriptOf]
    rcases h.get c with ⟨a, b⟩ | ⟨C, C', a, b, e1, e2, e3⟩
    · simp only [a, b, and_self]
    · simp only [a, b, e1, e2, e3, childSc, and_self]
  | _ => exact ⟨rfl, rfl⟩

theorem mode_same {P P' : List (Comp V)} (h : SameButMode P P') (n : Nat) :
    ((∀ sc ns st, mL O P n sc ns st = mL O P' n sc ns st) ∧ (∀ sc nd st, mN O P n sc nd st = mN O P' n sc nd st) ∧
      ∀ ps st, mPs O P n ps st = mPs O P' n ps st) ∧
    ((∀ sc ns xs st, uL O P n sc ns xs st = uL O P' n sc ns xs st) ∧
      (∀ sc nd x st, uN O P n sc nd x st = uN O P' n sc nd x st) ∧
      ∀ ps xs st, uPs O P n ps xs st = uPs O P' n ps xs st) ∧
    ((∀ sc ns σ, sL O P n sc ns σ = sL O P' n sc ns σ) ∧ (∀ sc nd σ, sN O P n sc nd σ = sN O P' n sc nd σ) ∧
      ∀ ps σ, sPs O P n ps σ = sPs O P' n ps σ) := by
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> intros <;>
      simp only [mL, mN, mPs, uL, uN, uPs, sL, sN, sPs]
  | succ n ih =>
    obtain ⟨⟨m1, m2, m3⟩, ⟨u1, u2, u3⟩, s1, s2, s3⟩ := ih
    refine ⟨⟨fun sc ns st => ?_, fun sc nd st => ?_, fun ps st => ?_⟩,
      ⟨fun sc ns xs st => ?_, fun sc nd x st => ?_, fun ps xs st => ?_⟩,
      ⟨fun sc ns st => ?_, fun sc nd st => ?_, fun ps st => ?_⟩⟩
    · cases ns <;> simp only [mL, m1, m2]
    · simp only [mN, m3, (mode_resolve h _ _ sc nd).1, (mode_resolve (O := O) h [] [] sc nd).2]
    · rcases ps with _ | ⟨⟨sc, ns⟩, ps⟩ <;> simp only [mPs, m1, m3]
    · cases ns <;> cases xs <;> simp only [uL, u1, u2]
    · cases x <;> simp only [uN, u3, m3, (mode_resolve h _ _ sc nd).1]
    · rcases ps with _ | ⟨⟨sc, ns⟩, ps⟩ <;> rcases xs with _ | ⟨x, xs⟩ <;>
        first
        | simp only [uPs, m3]; done
        | cases x <;> simp only [uPs, u1, u3]
    · cases ns <;> simp only [sL, s1, s2]
    · simp only [sN, s3, (mode_resolve h _ _ sc nd).1, (mode_resolve (O := O) h [] [] sc nd).2]
    · rcases ps with _ | ⟨⟨sc, ns⟩, ps⟩ <;> simp only [sPs, s1, s3]

/-- **legacy.slot.runes-mode.** A run of a program does not depend on the modes of its components: with the
    parent, the child or both in runes mode, the reachable states, so the slot content and the fallback
    content that slot elements render, are the same, and so is the server output. -/
theorem runes_mode {P P' : List (Comp V)} (h : SameButMode P P') (props : List (Attr V)) :
    (∀ (xs : List (In V)) (st : St V), Reach O P props xs st ↔ Reach O P' props xs st) ∧
      ∀ (n : Nat) (σ : List V), sL O P n Sc.top (root props) σ = sL O P' n Sc.top (root props) σ := by
  have key : ∀ {P P' : List (Comp V)}, SameButMode P P' → ∀ (xs : List (In V)) (st : St V),
      Reach O P props xs st → Reach O P' props xs st := by
    intro P P' h xs st hr
    induction hr with
    | mount e => exact .mount (((mode_same h _).1.1 _ _ _).symm.trans e)
    | flush ws _ e ih => exact .flush ws ih (((mode_same h _).2.1.1 _ _ _ _).symm.trans e)
  exact ⟨fun xs st => ⟨key h xs st, key h.symm xs st⟩, fun n σ => (mode_same h n).2.2.1 _ _ _⟩

end

end SvelteRender.Pkg91AnnexBLegacy11
