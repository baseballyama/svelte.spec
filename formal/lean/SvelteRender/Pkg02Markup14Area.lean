/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the value of a `textarea` on the client (sec-textarea-value).

  * `Chunk`, `AreaT`: a `textarea` of the template with its content or its `value` attribute, and its `defaultValue` attribute;
    `lower`: what the content gives, a static text or the chunks of a value.
  * `mountArea`, `updateArea`: the creation and an update of the element (`El` of work package 11-bindings-05, with the default
    value and the value of HTML); `APg`, `AStep`, `arun`: a page and its steps.
  * `area_static`: html.textarea.static-content. `area_value`, `area_changed`, `area_nullish`: html.textarea.value-attribute.
    `area_dynamic`, `area_dynamic_value`: html.textarea.dynamic-content. `area_default`: the `defaultValue` property.

  The command `form-controls` runs these definitions; the server uses `lower` too (SvelteSSR/Pkg02Markup14.lean).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg11Bindings05Page

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store Host El Content DNode textContents exprText attrText upd)

/-- A chunk of the content or of an attribute value: decoded text, or an expression tag. -/
inductive Chunk (α : Type) where
  | text (s : String)
  | expr (f : α)

/-- Whether a chunk is an expression tag. -/
def Chunk.isExpr {α : Type} : Chunk α → Bool
  | .expr _ => true
  | _ => false

/-- The text of a chunk that is text. -/
def Chunk.str {α : Type} : Chunk α → String
  | .text s => s
  | .expr _ => ""

/-- Removes one line feed at the start (markup.whitespace.pre-newline). -/
def dropLF (s : String) : String := match s.toList with
  | '\n' :: cs => String.ofList cs
  | _ => s

/-- Removes the leading line feed of a first chunk that is text (html.textarea.dynamic-content). -/
def dropFirst {α : Type} : List (Chunk α) → List (Chunk α)
  | .text s :: cs => .text (dropLF s) :: cs
  | cs => cs

/-- What gives the value of a `textarea` (markup.textarea.value-conflict: never both): its content or its `value` attribute. -/
inductive Src (α : Type) where
  | content (cs : List (Chunk α))
  | value (cs : List (Chunk α))

/-- What the source gives: the static text of the element, or the chunks of its value. -/
inductive Low (α : Type) where
  | static (s : String)
  | value (cs : List (Chunk α))

/-- Content without an expression tag is the content of the element; content with one is a value with the same chunks, without the
    leading line feed (html.textarea.static-content, html.textarea.dynamic-content). -/
def lower {α : Type} : Src α → Low α
  | .content cs => if cs.any Chunk.isExpr then .value (dropFirst cs) else .static (dropLF (String.join (cs.map Chunk.str)))
  | .value cs => .value cs

/-- A `textarea` of the template. -/
structure AreaT (V : Type) where
  src : Src (Store V → V)
  dflt : Option (Store V → V)

variable {V : Type}

/-- The text of a chunk in the state `σ`: an expression tag gives the empty String for undefined and null. -/
def Chunk.at (J : JsOps V) (σ : Store V) : Chunk (Store V → V) → String
  | .text s => s
  | .expr f => exprText J (f σ)

/-- The value that the chunks give in the state `σ` (sec-attribute-values): that of a single expression tag itself, otherwise the
    concatenation. -/
def chunksVal (J : JsOps V) (σ : Store V) : List (Chunk (Store V → V)) → V
  | [.expr f] => f σ
  | cs => J.str (String.join (cs.map (Chunk.at J σ)))

/-- The String that the `value` or the `defaultValue` property is set to: empty for undefined and null. -/
def propText (J : JsOps V) (v : V) : String := (attrText J v).getD ""

/-- The state of the element: the DOM element, and the values that were applied last. -/
structure ASt (V : Type) where
  el : El V
  last : Option V
  lastD : Option V

/-- The children that the setter of `defaultValue` leaves (HTML). -/
def areaKids (s : String) : List DNode := if s = "" then [] else [.text s]

/-- The created element with its text and its default value: the text wins, as the default value is applied to an element without
    one. -/
def bornArea (J : JsOps V) (T : AreaT V) (σ : Store V) : El V :=
  El.fresh "textarea" [] (.dom (match lower T.src, T.dflt with
    | .static s, none => areaKids s
    | .static s, some d => if s = "" then areaKids (propText J (d σ)) else areaKids s
    | .value _, some d => areaKids (propText J (d σ))
    | .value _, none => [])) none

/-- The creation of a `textarea`. A value that is undefined or null at the creation is not applied, so the element shows its default
    value (sec-applyattribute, step 6.b). -/
def mountArea (J : JsOps V) (H : Host V) (T : AreaT V) (σ : Store V) : ASt V :=
  match lower T.src with
  | .static _ => ⟨bornArea J T σ, none, T.dflt.map (· σ)⟩
  | .value cs => ⟨if J.nullish (chunksVal J σ cs) then bornArea J T σ
        else (bornArea J T σ).setVal H (propText J (chunksVal J σ cs)), some (chunksVal J σ cs), T.dflt.map (· σ)⟩

section
variable [DecidableEq V]

/-- The element after an update of the default value, which is set if it is not the same as before (attr.runtime.update). -/
def dfltArea (J : JsOps V) (T : AreaT V) (σ : Store V) (s : ASt V) : El V :=
  if T.dflt.map (· σ) = s.lastD then s.el
  else { s.el with content := .dom (areaKids (((T.dflt.map (· σ)).map (propText J)).getD "")) }

/-- An update: the default value, then the value, which is set if it is not the same as before. -/
def updateArea (J : JsOps V) (H : Host V) (T : AreaT V) (σ : Store V) (s : ASt V) : ASt V :=
  match lower T.src with
  | .static _ => ⟨dfltArea J T σ s, none, T.dflt.map (· σ)⟩
  | .value cs => ⟨if s.last = some (chunksVal J σ cs) then dfltArea J T σ s
        else (dfltArea J T σ s).setVal H (propText J (chunksVal J σ cs)),
      some (chunksVal J σ cs), T.dflt.map (· σ)⟩

/-- A page with a `textarea`. -/
structure APg (V : Type) where
  vars : Store V
  st : ASt V

/-- A step: an assignment, an edit of the user, a reset of the form (HTML: the value follows the default value again), or a flush. -/
inductive AStep (V : Type) where
  | assign (b : Nat) (v : V)
  | edit (s : String)
  | reset
  | flush

/-- One step. -/
def astep (J : JsOps V) (H : Host V) (T : AreaT V) (p : APg V) : AStep V → APg V
  | .assign b v => { p with vars := upd p.vars b v }
  | .edit s => { p with st := { p.st with el := { p.st.el with value := some (H.san p.st.el.type s) } } }
  | .reset => { p with st := { p.st with el := { p.st.el with value := none } } }
  | .flush => { p with st := updateArea J H T p.vars p.st }

/-- The page after the mount in the state `σ` and the steps `l`. -/
def aafter (J : JsOps V) (H : Host V) (T : AreaT V) (σ : Store V) (l : List (AStep V)) : APg V :=
  l.foldl (astep J H T) ⟨σ, mountArea J H T σ⟩

/-- A step of the program: the user neither edits the element nor resets its form. -/
def AStep.quiet : AStep V → Bool
  | .edit _ => false
  | .reset => false
  | _ => true

/-! ## Theorems -/

theorem area_append (J : JsOps V) (H : Host V) (T : AreaT V) (σ : Store V) (l : List (AStep V)) (s : AStep V) :
    aafter J H T σ (l ++ [s]) = astep J H T (aafter J H T σ l) s := by unfold aafter; rw [List.foldl_append]; rfl

theorem area_inv {J : JsOps V} {H : Host V} {T : AreaT V} (P : APg V → Prop) {σ : Store V} (h0 : P ⟨σ, mountArea J H T σ⟩)
    (l : List (AStep V)) (hs : ∀ p s, s ∈ l → P p → P (astep J H T p s)) : P (aafter J H T σ l) := by
  have : ∀ (l : List (AStep V)), (∀ p s, s ∈ l → P p → P (astep J H T p s)) → ∀ p, P p → P (l.foldl (astep J H T) p) := by
    intro l; induction l with
    | nil => exact fun _ p h => h
    | cons x l ih => exact fun hs p h => ih (fun p s h => hs p s (List.mem_cons_of_mem _ h)) _ (hs p x List.mem_cons_self h)
  exact this l hs _ h0

omit [DecidableEq V] in
/-- The value of a `textarea` whose `value` property is a state of its own. -/
theorem area_val (H : Host V) {e : El V} (h : e.type = "textarea") : e.val H = e.value.getD (H.san "textarea" e.dflt) := by
  unfold El.val El.ownValue; rw [h]; simp [Pkg11Bindings05.reflectingTypes]

omit [DecidableEq V] in
theorem area_setVal (H : Host V) {e : El V} (s : String) (h : e.type = "textarea") :
    (e.setVal H s).type = "textarea" ∧ (e.setVal H s).attrs = e.attrs ∧ (e.setVal H s).content = e.content ∧
      (e.setVal H s).value = some (H.san "textarea" s) := by
  unfold El.setVal El.ownValue; rw [h]; simp [Pkg11Bindings05.reflectingTypes]

theorem dfltArea_frame (J : JsOps V) (T : AreaT V) (σ : Store V) (s : ASt V) : (dfltArea J T σ s).type = s.el.type ∧
    (dfltArea J T σ s).attrs = s.el.attrs ∧ (dfltArea J T σ s).value = s.el.value := by
  unfold dfltArea; split <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq V] in
theorem areaKids_text (s : String) : textContents (areaKids s) = s := by
  unfold areaKids; split
  · rename_i h; rw [h]; rfl
  · simp [textContents, DNode.textContent]

/-- **html.textarea.static-content**: a `textarea` whose content is text without an expression tag has in every run that text,
    without a line feed at its start (markup.whitespace.pre-newline), as its content and default value, and, unless the user
    edits it, as its value (which HTML gives with normalized line breaks, `san`). -/
theorem area_static (J : JsOps V) (H : Host V) (T : AreaT V) (cs : List (Chunk (Store V → V))) (hs : T.src = .content cs)
    (hc : cs.any Chunk.isExpr = false) (hd : T.dflt = none) (σ : Store V) (l : List (AStep V)) :
    let e := (aafter J H T σ l).st.el
    let s := dropLF (String.join (cs.map Chunk.str))
    e.content = .dom (areaKids s) ∧ e.dflt = s ∧ e.attrs = [] ∧
      ((∀ x ∈ l, ∀ t, x ≠ .edit t) → e.val H = H.san "textarea" s) := by
  intro e s
  have hl : lower T.src = .static s := by rw [hs]; unfold lower; dsimp only; rw [hc]; rfl
  have h1 : (aafter J H T σ l).st.el.type = "textarea" ∧ (aafter J H T σ l).st.el.content = .dom (areaKids s) ∧
      (aafter J H T σ l).st.el.attrs = [] ∧ (aafter J H T σ l).st.lastD = none := by
    refine area_inv (fun p => p.st.el.type = "textarea" ∧ p.st.el.content = .dom (areaKids s) ∧ p.st.el.attrs = [] ∧ p.st.lastD = none)
      ?_ l (fun p x _ ⟨a, b, c, d⟩ => ?_)
    · unfold mountArea bornArea; dsimp only; rw [hl, hd]; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases x with
      | assign _ _ => exact ⟨a, b, c, d⟩
      | edit _ => exact ⟨a, b, c, d⟩
      | reset => exact ⟨a, b, c, d⟩
      | flush => unfold astep updateArea dfltArea; dsimp only; rw [hl, hd, d]; exact ⟨a, b, c, rfl⟩
  have hdf : e.dflt = s := by
    unfold El.dflt; rw [show e.type = "textarea" from h1.1, show e.content = _ from h1.2.1]
    exact areaKids_text s
  refine ⟨h1.2.1, hdf, h1.2.2.1, fun hq => ?_⟩
  have h2 : (aafter J H T σ l).st.el.value = none := by
    refine area_inv (fun p => p.st.el.value = none) ?_ l (fun p x hx a => ?_)
    · unfold mountArea; dsimp only; rw [hl]; rfl
    · cases x with
      | assign _ _ => exact a
      | edit t => exact absurd rfl (hq _ hx t)
      | reset => rfl
      | flush => unfold astep updateArea; dsimp only; rw [hl]; exact (dfltArea_frame J T p.vars p.st).2.2.trans a
  rw [area_val H h1.1, show e.value = none from h2, hdf]; rfl

/-- What an update keeps of a `textarea`. -/
theorem area_type (J : JsOps V) (H : Host V) (T : AreaT V) (σ : Store V) (l : List (AStep V)) :
    (aafter J H T σ l).st.el.type = "textarea" ∧ (aafter J H T σ l).st.el.attrs = [] := by
  refine area_inv (fun p => p.st.el.type = "textarea" ∧ p.st.el.attrs = []) ?_ l (fun p x _ h => ?_)
  · unfold mountArea; dsimp only; split
    · exact ⟨rfl, rfl⟩
    · dsimp only; split
      · exact ⟨rfl, rfl⟩
      · obtain ⟨a, b, _⟩ := area_setVal H (e := bornArea J T σ) (propText J (chunksVal J σ _)) rfl
        exact ⟨a, b⟩
  · cases x with
    | assign _ _ => exact h
    | edit _ => exact h
    | reset => exact h
    | flush =>
      obtain ⟨g1, g2, _⟩ := dfltArea_frame J T p.vars p.st
      unfold astep updateArea; dsimp only
      split
      · exact ⟨g1.trans h.1, g2.trans h.2⟩
      · dsimp only; split
        · exact ⟨g1.trans h.1, g2.trans h.2⟩
        · obtain ⟨a, b, _⟩ := area_setVal H (e := dfltArea J T p.vars p.st) (propText J (chunksVal J p.vars _)) (g1.trans h.1)
          exact ⟨a, b.trans (g2.trans h.2)⟩

/-- **html.textarea.value-attribute**, a change: in every run, also after the user has edited the element, a flush in which the
    value has changed sets the `value` property to its String: the empty String for undefined and null. -/
theorem area_changed (J : JsOps V) (H : Host V) (T : AreaT V) {cs : List (Chunk (Store V → V))} (hl : lower T.src = .value cs)
    (σ : Store V) (l : List (AStep V)) :
    let p := aafter J H T σ l
    p.st.last ≠ some (chunksVal J p.vars cs) →
      (aafter J H T σ (l ++ [.flush])).st.el.val H = H.san "textarea" (propText J (chunksVal J p.vars cs)) := by
  intro p hc
  rw [area_append]
  have ht := area_type J H T σ (l ++ [.flush])
  rw [area_append] at ht
  rw [area_val H ht.1]
  have h := (area_type J H T σ l).1
  unfold astep updateArea; dsimp only; rw [hl]; dsimp only
  rw [ite_eq_right hc, (area_setVal H _ ((dfltArea_frame J T p.vars p.st).1.trans h)).2.2.2]; rfl

/-- What the element shows of a value `v` that was applied last: the value property has been set to its String, or `v` is undefined or
    null and the element without a default value shows the empty String. -/
def Shows (J : JsOps V) (H : Host V) (T : AreaT V) (v : V) (e : El V) : Prop :=
  e.value = some (H.san "textarea" (propText J v)) ∨ (e.value = none ∧ J.nullish v = true ∧ T.dflt = none ∧ e.content = .dom [])

omit [DecidableEq V] in
theorem Shows.val {J : JsOps V} {H : Host V} {T : AreaT V} {v : V} {e : El V} (h : Shows J H T v e) (ht : e.type = "textarea") :
    e.val H = H.san "textarea" (propText J v) := by
  rw [area_val H ht]
  rcases h with h | ⟨h1, h2, _, h3⟩
  · rw [h]; rfl
  · rw [h1, show propText J v = "" by unfold propText Pkg11Bindings05.attrText; rw [h2]; rfl]
    show H.san "textarea" e.dflt = _
    unfold El.dflt; rw [ht, h3]; rfl

/-- **html.textarea.value-attribute**: in every run in which the user does not edit the element, once the changes are flushed, the
    `value` property is the String of the value `cs` in the current state. The attribute does not become a DOM attribute. For an element
    with a `defaultValue` this assumes that the first value is not undefined or null (`area_nullish`). -/
theorem area_value (J : JsOps V) (H : Host V) (T : AreaT V) {cs : List (Chunk (Store V → V))} (hl : lower T.src = .value cs)
    (σ : Store V) (h0 : T.dflt = none ∨ J.nullish (chunksVal J σ cs) = false) (l : List (AStep V)) (hq : l.all AStep.quiet = true) :
    let p := aafter J H T σ (l ++ [.flush])
    p.st.el.val H = H.san "textarea" (propText J (chunksVal J p.vars cs)) ∧ p.st.el.attrs = [] := by
  intro p
  refine ⟨?_, (area_type J H T σ _).2⟩
  have hinv : ∀ l : List (AStep V), l.all AStep.quiet = true →
      ∃ v, (aafter J H T σ l).st.last = some v ∧ Shows J H T v (aafter J H T σ l).st.el := by
    intro l hq
    refine area_inv (fun p => p.st.el.type = "textarea" ∧ (T.dflt = none → p.st.lastD = none) ∧ ∃ v, p.st.last = some v ∧ Shows J H T v p.st.el)
      ?_ l (fun p x hx ⟨a, d, v, b, c⟩ => ?_) |>.2.2
    · refine ⟨(area_type J H T σ []).1, ?_, chunksVal J σ cs, ?_, ?_⟩
      · intro hd; unfold mountArea; dsimp only; rw [hl, hd]; rfl
      · unfold mountArea; dsimp only; rw [hl]
      · unfold mountArea; dsimp only; rw [hl]; dsimp only; split
        · rename_i hn
          rcases h0 with hd | h0
          · refine .inr ⟨rfl, hn, hd, ?_⟩; unfold bornArea; rw [hl, hd]; rfl
          · rw [h0] at hn; cases hn
        · exact .inl (area_setVal H _ rfl).2.2.2
    · have hx' := List.all_eq_true.mp hq x hx
      cases x with
      | assign _ _ => exact ⟨a, d, v, b, c⟩
      | edit _ => cases hx'
      | reset => cases hx'
      | flush =>
        obtain ⟨g1, _, g2⟩ := dfltArea_frame J T p.vars p.st
        unfold astep updateArea; dsimp only; rw [hl]; dsimp only
        split
        · rename_i h
          refine ⟨g1.trans a, fun hd => by rw [hd]; rfl, _, rfl, ?_⟩
          rw [h] at b; cases b
          rcases c with c | ⟨c1, c2, c3, c4⟩
          · exact .inl (g2.trans c)
          · refine .inr ⟨g2.trans c1, c2, c3, ?_⟩
            unfold dfltArea; rw [c3, d c3]; exact c4
        · obtain ⟨k1, _, _, k2⟩ := area_setVal H (e := dfltArea J T p.vars p.st) (propText J (chunksVal J p.vars cs)) (g1.trans a)
          exact ⟨k1, fun hd => by rw [hd]; rfl, _, rfl, .inl k2⟩
  obtain ⟨v, h1, h2⟩ := hinv (l ++ [.flush]) (by rw [List.all_append, hq]; rfl)
  have hp : p = astep J H T (aafter J H T σ l) .flush := area_append J H T σ l .flush
  have : v = chunksVal J p.vars cs := by
    have h : p.st.last = some (chunksVal J p.vars cs) := by rw [hp]; unfold astep updateArea; dsimp only; rw [hl]
    rw [show p.st.last = some v from h1] at h; cases h; rfl
  rw [← this]; exact h2.val (area_type J H T σ _).1

/-- **html.textarea.value-attribute** next to a `defaultValue` attribute: while the value is the undefined or null that it was at the
    creation, it is not applied, and the element shows its current default value (sec-applyattribute, step 6.b). -/
theorem area_nullish (J : JsOps V) (H : Host V) (T : AreaT V) {cs : List (Chunk (Store V → V))} (hl : lower T.src = .value cs)
    {d : Store V → V} (hd : T.dflt = some d) (σ : Store V) (hn : J.nullish (chunksVal J σ cs) = true)
    (hc : ∀ τ, chunksVal J τ cs = chunksVal J σ cs) (l : List (AStep V)) (hq : l.all AStep.quiet = true) :
    let p := aafter J H T σ (l ++ [.flush])
    p.st.el.val H = H.san "textarea" (propText J (d p.vars)) := by
  intro p
  have hinv : ∀ l : List (AStep V), l.all AStep.quiet = true → ∃ v, (aafter J H T σ l).st.lastD = some v ∧
      (aafter J H T σ l).st.el.content = .dom (areaKids (propText J v)) ∧ (aafter J H T σ l).st.el.value = none := by
    intro l hq
    refine area_inv (fun p => p.st.last = some (chunksVal J σ cs) ∧ ∃ v, p.st.lastD = some v ∧
      p.st.el.content = .dom (areaKids (propText J v)) ∧ p.st.el.value = none) ?_ l (fun p x hx ⟨a, v, b, c, e⟩ => ?_) |>.2
    · unfold mountArea bornArea; dsimp only; rw [hl, hd]; dsimp only; rw [ite_eq_left hn]; exact ⟨rfl, d σ, rfl, rfl, rfl⟩
    · have hx' := List.all_eq_true.mp hq x hx
      cases x with
      | assign _ _ => exact ⟨a, v, b, c, e⟩
      | edit _ => cases hx'
      | reset => cases hx'
      | flush =>
        obtain ⟨_, _, g2⟩ := dfltArea_frame J T p.vars p.st
        unfold astep updateArea; dsimp only; rw [hl]; dsimp only
        rw [hc p.vars, ite_eq_left a]
        refine ⟨rfl, d p.vars, by rw [hd]; rfl, ?_, g2.trans e⟩
        unfold dfltArea; rw [hd]; split
        · rename_i h; rw [b] at h; cases h; exact c
        · rfl
  obtain ⟨v, h1, h2, h3⟩ := hinv (l ++ [.flush]) (by rw [List.all_append, hq]; rfl)
  have ht := (area_type J H T σ (l ++ [.flush])).1
  have hp : p = astep J H T (aafter J H T σ l) .flush := area_append J H T σ l .flush
  have : v = d p.vars := by
    have h : p.st.lastD = some (d p.vars) := by rw [hp]; unfold astep updateArea; dsimp only; rw [hl, hd]; rfl
    rw [show p.st.lastD = some v from h1] at h; cases h; rfl
  rw [area_val H ht, show p.st.el.value = none from h3, ← this]
  show H.san "textarea" p.st.el.dflt = _
  unfold El.dflt; rw [show p.st.el.type = "textarea" from ht, show p.st.el.content = _ from h2]
  exact congrArg _ (areaKids_text _)

/-- **html.textarea.dynamic-content**: a `textarea` whose content has an expression tag behaves in every run as one with a `value`
    attribute with the same chunks, the first one without its leading line feed. -/
theorem area_dynamic (J : JsOps V) (H : Host V) (cs : List (Chunk (Store V → V))) (hc : cs.any Chunk.isExpr = true)
    (d : Option (Store V → V)) (σ : Store V) (l : List (AStep V)) :
    aafter J H ⟨.content cs, d⟩ σ l = aafter J H ⟨.value (dropFirst cs), d⟩ σ l := by
  have h : lower (.content cs) = lower (.value (dropFirst cs)) := by unfold lower; dsimp only; rw [ite_eq_left hc]
  have h1 : astep J H ⟨.content cs, d⟩ = astep J H ⟨.value (dropFirst cs), d⟩ := by
    funext p s; cases s <;> unfold astep <;> try rfl
    unfold updateArea; dsimp only; rw [h]; rfl
  unfold aafter; rw [h1]; unfold mountArea bornArea; dsimp only; rw [h]

/-- The text that the content of a `textarea` with an expression tag gives in the state `σ`: the concatenation of its chunks, without
    a line feed at the start of a first chunk that is text. -/
def contentText (J : JsOps V) (σ : Store V) : List (Chunk (Store V → V)) → String
  | .text s :: cs => dropLF s ++ String.join (cs.map (Chunk.at J σ))
  | cs => String.join (cs.map (Chunk.at J σ))

omit [DecidableEq V] in
theorem join_cons (a : String) (l : List String) : String.join (a :: l) = a ++ String.join l := by
  apply String.toList_injective; simp

/-- **html.textarea.dynamic-content**, the value: in every run in which the user does not edit the element, once the changes are
    flushed, the `value` property is the concatenation of the chunks in the current state. -/
theorem area_dynamic_value (J : JsOps V) (H : Host V) (T : AreaT V) (cs : List (Chunk (Store V → V))) (hs : T.src = .content cs)
    (hc : cs.any Chunk.isExpr = true) (h2 : 2 ≤ cs.length) (hstr : ∀ s, propText J (J.str s) = s)
    (hn : ∀ s, J.nullish (J.str s) = false) (σ : Store V) (l : List (AStep V)) (hq : l.all AStep.quiet = true) :
    let p := aafter J H T σ (l ++ [.flush])
    p.st.el.val H = H.san "textarea" (contentText J p.vars cs) := by
  intro p
  have hl : lower T.src = .value (dropFirst cs) := by rw [hs]; unfold lower; dsimp only; rw [ite_eq_left hc]
  have h0 : J.nullish (chunksVal J σ (dropFirst cs)) = false := by
    match cs, h2 with
    | .text s :: c :: cs, _ => exact hn _
    | .expr f :: c :: cs, _ => exact hn _
  rw [(area_value J H T hl σ (.inr h0) l hq).1]
  congr 1
  match cs, h2 with
  | .text s :: c :: cs, _ =>
    show propText J (J.str (String.join ((Chunk.text (dropLF s) :: c :: cs).map _))) = _
    rw [hstr, List.map_cons, join_cons]; rfl
  | .expr f :: c :: cs, _ =>
    show propText J (J.str (String.join ((Chunk.expr f :: c :: cs).map _))) = _
    rw [hstr]; rfl

/-- The `defaultValue` attribute of a `textarea` without content and `value` sets the `defaultValue` property, and the value follows
    it while the user has not edited the element (html.textarea.server-default-value: what the client does). -/
theorem area_default (J : JsOps V) (H : Host V) (d : Store V → V) (σ : Store V) (l : List (AStep V)) :
    let p := aafter J H ⟨.content [], some d⟩ σ (l ++ [.flush])
    p.st.el.dflt = propText J (d p.vars) ∧ ((∀ x ∈ l, ∀ t, x ≠ .edit t) → p.st.el.val H = H.san "textarea" (propText J (d p.vars))) := by
  intro p
  have hl : lower (Src.content ([] : List (Chunk (Store V → V)))) = .static "" := by
    show (if false = true then _ else Low.static (dropLF (String.join []))) = _; rfl
  have hinv : ∃ v, (aafter J H ⟨.content [], some d⟩ σ l).st.lastD = some v ∧
      (aafter J H ⟨.content [], some d⟩ σ l).st.el.content = .dom (areaKids (propText J v)) := by
    refine area_inv (fun p => ∃ v, p.st.lastD = some v ∧ p.st.el.content = .dom (areaKids (propText J v))) ?_ l (fun p x _ ⟨v, a, b⟩ => ?_)
    · unfold mountArea bornArea; dsimp only; rw [hl]; exact ⟨d σ, rfl, rfl⟩
    · cases x with
      | assign _ _ => exact ⟨v, a, b⟩
      | edit _ => exact ⟨v, a, b⟩
      | reset => exact ⟨v, a, b⟩
      | flush =>
        unfold astep updateArea dfltArea; dsimp only; rw [hl]; dsimp only
        refine ⟨d p.vars, rfl, ?_⟩
        split
        · rename_i h; rw [a] at h; cases h; exact b
        · rfl
  have ht := (area_type J H ⟨.content [], some d⟩ σ (l ++ [.flush])).1
  have hp : p = astep J H ⟨.content [], some d⟩ (aafter J H ⟨.content [], some d⟩ σ l) .flush := area_append J H _ σ l .flush
  have hco : p.st.el.content = .dom (areaKids (propText J (d p.vars))) := by
    obtain ⟨v, a, b⟩ := hinv
    rw [hp]; unfold astep updateArea dfltArea; dsimp only; rw [hl]; dsimp only
    split
    · rename_i h; rw [a] at h; cases h; exact b
    · rfl
  have hdf : p.st.el.dflt = propText J (d p.vars) := by
    unfold El.dflt; rw [show p.st.el.type = "textarea" from ht, hco]; exact areaKids_text _
  refine ⟨hdf, fun hq => ?_⟩
  have hv : p.st.el.value = none := by
    refine area_inv (fun p => p.st.el.value = none) ?_ (l ++ [.flush]) (fun p x hx a => ?_)
    · unfold mountArea; dsimp only; rw [hl]; rfl
    · cases x with
      | assign _ _ => exact a
      | edit t =>
        rcases List.mem_append.mp hx with h | h
        · exact absurd rfl (hq _ h t)
        · simp at h
      | reset => rfl
      | flush => unfold astep updateArea; dsimp only; rw [hl]; exact (dfltArea_frame J _ p.vars p.st).2.2.trans a
  rw [area_val H ht, hv, hdf]; rfl

end

end SvelteRender.Pkg02Markup14
