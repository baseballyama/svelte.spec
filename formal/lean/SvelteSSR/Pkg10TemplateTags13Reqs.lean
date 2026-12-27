/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: the requirements of the HTML tag as theorems about the runs of a
  template: a mount or a hydration, then any number of updates, and changes of the children of a sole tag's parent
  by other code (sec-html-tag-runtime, sec-html-tag-server, sec-html-tag-hydration).
-/
import SvelteSSR.Pkg10TemplateTags13View

namespace SvelteSSR.Pkg10TemplateTags13

open SvelteCore
open SvelteRender (Ns normTag creationNs)

set_option autoImplicit false

section
variable {V : Type} (J : JS V) (P : Parser)

/-! ## Runs -/

/-- What happens to a mounted component: the values of its expressions change and the effects run, or other code
    replaces the children of the element `i`, whose only child is an HTML tag. -/
inductive Op (V : Type) where
  | set (ρ : Env V)
  | edit (i : Nat) (ds : List D)

/-- One operation. -/
def step (ts : List T) (x : List (I V) × W) : Op V → R V (List (I V) × W)
  | .set ρ => uL J P ρ ts x.1 x.2
  | .edit i ds => pure (editL i ds x.1, x.2)

/-- The operations, in order. -/
def steps (ts : List T) (x : List (I V) × W) : List (Op V) → R V (List (I V) × W)
  | [] => pure x
  | o :: os => do
    let y ← step J P ts x o
    steps ts y os

/-- The document before the mount. -/
def W0 : W := ⟨0, []⟩

/-- Mount the template with the values `ρ`, then do the operations. -/
def run (ts : List T) (ρ : Env V) (os : List (Op V)) : R V (List (I V) × W) := do
  let x ← mL J P ρ ts W0
  steps J P ts x os

/-- The expressions of the template have values and Strings with `ρ` (no exception, no Symbol). -/
def Evals (ρ : Env V) (ts : List T) : Prop := ∃ F, viewL J P ρ ts = .ok F

theorem steps_shape (L : Laws J P) (ts : List T) : ∀ (os : List (Op V)) (x : List (I V) × W),
    ShapeL x.2.next ts x.1 → (∀ ρ, Op.set ρ ∈ os → Evals J P ρ ts) →
    ∃ y, steps J P ts x os = .ok y ∧ ShapeL y.2.next ts y.1
  | [], x, h, _ => ⟨x, rfl, h⟩
  | .set ρ :: os, x, h, ho => by
    obtain ⟨F0, hF⟩ := ho ρ List.mem_cons_self
    obtain ⟨ys, w', e, -, hs, -⟩ := updateL_ok J P L ρ ts x.1 x.2 h hF
    obtain ⟨y, e2, h2⟩ := steps_shape L ts os (ys, w') hs fun ρ h => ho ρ (List.mem_cons_of_mem _ h)
    exact ⟨y, by simp only [steps, step, e, bind, Except.bind]; exact e2, h2⟩
  | .edit i ds :: os, x, h, ho => by
    obtain ⟨y, e2, h2⟩ := steps_shape L ts os (editL i ds x.1, x.2) (editL_shape i ds _ ts x.1 h)
      fun ρ h => ho ρ (List.mem_cons_of_mem _ h)
    exact ⟨y, by simp only [steps, step, pure, Except.pure, bind, Except.bind]; exact e2, h2⟩

/-- **Every update, at any time** (html-tag.update, html-tag.only-child): after a mount and any operations, also changes
    of the children of the parent of a sole tag by other code, an update with new values does what `RelL` says to
    every HTML tag at any depth: it changes nothing for a strictly equal value, and otherwise puts new nodes, those
    of the new String, in the place of the previous ones, or in the place of all children for a sole tag. -/
theorem update_any (L : Laws J P) (ts : List T) (ρ0 : Env V) (os : List (Op V)) (ρ : Env V)
    (h0 : Evals J P ρ0 ts) (ho : ∀ ρ, Op.set ρ ∈ os → Evals J P ρ ts) (h : Evals J P ρ ts) :
    ∃ xs w ys w', run J P ts ρ0 os = .ok (xs, w) ∧ uL J P ρ ts xs w = .ok (ys, w') ∧ ShapeL w.next ts xs ∧
      RelL J P ρ w.next ts xs ys := by
  obtain ⟨F0, h0⟩ := h0
  obtain ⟨F1, h⟩ := h
  obtain ⟨x0, w0, e0, -, hs0, -⟩ := mountL_ok J P L ρ0 ts W0 h0
  obtain ⟨⟨xs, w⟩, e1, hs1⟩ := steps_shape J P L ts os (x0, w0) hs0 ho
  obtain ⟨ys, w', e2, -, -, hr⟩ := updateL_ok J P L ρ ts xs w hs1 h
  exact ⟨xs, w, ys, w', by simp only [run, e0, bind, Except.bind]; exact e1, e2, hs1, hr⟩

theorem steps_view (L : Laws J P) (S : Stable J) (ts : List T) : ∀ (ρs : List (Env V)) (x : List (I V) × W) (ρ0 : Env V)
    {F0 : List F}, ShapeL x.2.next ts x.1 → FaithL J P ts x.1 → viewL J P ρ0 ts = .ok F0 → stripL (domL x.1) = F0 →
    (∀ ρ ∈ ρs, Evals J P ρ ts) →
    ∃ y F1, steps J P ts x (ρs.map .set) = .ok y ∧ ShapeL y.2.next ts y.1 ∧ FaithL J P ts y.1 ∧
      viewL J P ((ρ0 :: ρs).getLast (by simp)) ts = .ok F1 ∧ stripL (domL y.1) = F1
  | [], x, ρ0, F0, h1, h2, h3, h4, _ => ⟨x, F0, rfl, h1, h2, h3, h4⟩
  | ρ :: ρs, x, ρ0, F0, h1, h2, h3, h4, ho => by
    obtain ⟨F1, hF⟩ := ho ρ List.mem_cons_self
    obtain ⟨ys, w', e, -, hs, hr⟩ := updateL_ok J P L ρ ts x.1 x.2 h1 hF
    have hv := relL_view J P L S ρ _ _ ts x.1 ys h1 h2 hr hF
    obtain ⟨y, F2, e2, g1, g2, g3, g4⟩ := steps_view L S ts ρs (ys, w') ρ hs hv.1 hF hv.2
      fun ρ h => ho ρ (List.mem_cons_of_mem _ h)
    refine ⟨y, F2, by simp only [List.map_cons, steps, step, e, bind, Except.bind]; exact e2, g1, g2, ?_, g4⟩
    rw [List.getLast_cons (by simp)]; exact g3

/-- **The DOM after a mount and any updates is the view of the last values** (html-tag.insert, html-tag.update). -/
theorem dom_view (L : Laws J P) (S : Stable J) (ts : List T) (ρ0 : Env V) (ρs : List (Env V))
    (h : ∀ ρ ∈ ρ0 :: ρs, Evals J P ρ ts) :
    ∃ xs w F1, run J P ts ρ0 (ρs.map .set) = .ok (xs, w) ∧
      viewL J P ((ρ0 :: ρs).getLast (by simp)) ts = .ok F1 ∧ stripL (domL xs) = F1 := by
  obtain ⟨F0, h0⟩ := h ρ0 List.mem_cons_self
  obtain ⟨x0, w0, e0, -, hs0, hf0, ht0, -⟩ := mountL_ok J P L ρ0 ts W0 h0
  obtain ⟨⟨xs, w⟩, F1, e1, -, -, g3, g4⟩ := steps_view J P L S ts ρs (x0, w0) ρ0 hs0 hf0 h0 ht0
    fun ρ hρ => h ρ (List.mem_cons_of_mem _ hρ)
  exact ⟨xs, w, F1, by simp only [run, e0, bind, Except.bind]; exact e1, g3, g4⟩

/-! ## A tag anywhere in a template -/

/-- The nodes `G` stand next to each other, in this order, among the children of the target or of a node below it. -/
inductive Below (G : List F) : List F → Prop
  | here (pre post : List F) : Below G (pre ++ G ++ post)
  | inside {Fs ks : List F} {ns : Ns} {n : String} {as : List (String × String)} :
      Below G ks → F.elem ns n as ks ∈ Fs → Below G Fs

theorem Below.append {G Fs : List F} (h : Below G Fs) (pre post : List F) : Below G (pre ++ Fs ++ post) := by
  induction h with
  | here a b =>
    have := Below.here (G := G) (pre ++ a) (b ++ post)
    simpa using this
  | inside h hm _ =>
    exact .inside h (List.mem_append_left _ (List.mem_append_right _ hm))

/-- The fragment part `sub` is instantiated somewhere in `ts` for the values `ρ`: at the top level, in an element, in
    a `svelte:element` with a tag, or in the shown branch of a block. -/
inductive Active (ρ : Env V) (sub : List T) : List T → Prop
  | here (pre post : List T) : Active ρ sub (pre ++ sub ++ post)
  | elem {ts ks : List T} {ns : Ns} {n : String} {as : List (String × String)} :
      Active ρ sub ks → T.elem ns n as ks ∈ ts → Active ρ sub ts
  | dyn {ts ks : List T} {ns : Ns} {e : Js} {as : List (String × String)} {v : V} {t : String} :
      Active ρ sub ks → T.dyn ns e as ks ∈ ts → ρ e = .ok v → J.truthy v = true → J.str? v = some t → Active ρ sub ts
  | thenB {ts a b : List T} {e : Js} {v : V} :
      Active ρ sub a → T.ifb e a b ∈ ts → ρ e = .ok v → J.truthy v = true → Active ρ sub ts
  | elseB {ts a b : List T} {e : Js} {v : V} :
      Active ρ sub b → T.ifb e a b ∈ ts → ρ e = .ok v → J.truthy v = false → Active ρ sub ts

theorem viewL_append {ρ : Env V} (a b : List T) {F0 : List F} (h : viewL J P ρ (a ++ b) = .ok F0) :
    ∃ A B, viewL J P ρ a = .ok A ∧ viewL J P ρ b = .ok B ∧ F0 = A ++ B := by
  induction a generalizing F0 with
  | nil => exact ⟨[], F0, rfl, h, rfl⟩
  | cons t a ih =>
    obtain ⟨X, h1, h⟩ := bind_ok.mp h
    obtain ⟨Y, h2, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨A, B, g1, g2, rfl⟩ := ih h2
    exact ⟨X ++ A, B, by simp only [viewL, h1, g1, bind, Except.bind, pure, Except.pure], g2, by simp⟩

theorem viewL_mem {ρ : Env V} {ts : List T} {t : T} (hm : t ∈ ts) {F0 : List F} (h : viewL J P ρ ts = .ok F0) :
    ∃ A X B, viewN J P ρ t = .ok X ∧ F0 = A ++ X ++ B := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  obtain ⟨A, B, -, h2, rfl⟩ := viewL_append J P a _ h
  obtain ⟨X, h3, h2⟩ := bind_ok.mp h2
  obtain ⟨Y, -, h2⟩ := bind_ok.mp h2
  cases h2
  exact ⟨A, X, Y, h3, by simp⟩

/-- An instantiated part of a template shows its view, contiguously, among the children of one parent. -/
theorem active_below {ρ : Env V} {sub ts : List T} (h : Active J ρ sub ts) : ∀ {F0 : List F},
    viewL J P ρ ts = .ok F0 → ∃ G, viewL J P ρ sub = .ok G ∧ Below G F0 := by
  induction h with
  | here pre post =>
    intro F0 hv
    obtain ⟨A, B, h1, -, rfl⟩ := viewL_append J P _ _ hv
    obtain ⟨C, D, -, h2, rfl⟩ := viewL_append J P _ _ h1
    exact ⟨D, h2, .here C B⟩
  | elem _ hm ih =>
    intro F0 hv
    obtain ⟨A, X, B, h1, rfl⟩ := viewL_mem J P hm hv
    obtain ⟨r, h2, h1⟩ := bind_ok.mp h1
    cases h1
    obtain ⟨G, h3, h4⟩ := ih h2
    exact ⟨G, h3, .inside h4 (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))⟩
  | dyn _ hm he ht hs ih =>
    intro F0 hv
    obtain ⟨A, X, B, h1, rfl⟩ := viewL_mem J P hm hv
    simp only [viewN, he, ht, hs, ↓reduceIte, bind, Except.bind] at h1
    obtain ⟨r, h2, h1⟩ := bind_ok.mp h1
    cases h1
    obtain ⟨G, h3, h4⟩ := ih h2
    exact ⟨G, h3, .inside h4 (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))⟩
  | thenB _ hm he ht ih =>
    intro F0 hv
    obtain ⟨A, X, B, h1, rfl⟩ := viewL_mem J P hm hv
    simp only [viewN, he, ht, ↓reduceIte, bind, Except.bind] at h1
    obtain ⟨G, h3, h4⟩ := ih h1
    exact ⟨G, h3, h4.append A B⟩
  | elseB _ hm he ht ih =>
    intro F0 hv
    obtain ⟨A, X, B, h1, rfl⟩ := viewL_mem J P hm hv
    simp only [viewN, he, ht, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1
    obtain ⟨G, h3, h4⟩ := ih h1
    exact ⟨G, h3, h4.append A B⟩

/-! ## The requirements on the client -/

/-- The String of a value that is not nullish is ToString of the value (html-tag.tostring); that of `undefined` and
    `null` is empty (html-tag.nullish). -/
theorem htmlText_cases {ρ : Env V} {h : Html} {s : String} (hs : htmlText J ρ h = .ok s) :
    ∃ v, ρ h.expr = .ok v ∧ (J.nullish v = true → s = "") ∧ (J.nullish v = false → J.toStr v = .ok s) := by
  obtain ⟨v, h1, h2⟩ := htmlText_ok J hs
  refine ⟨v, h1, fun hn => ?_, fun hn => ?_⟩
  · rw [ite_eq_left hn] at h2; exact (Except.ok.inj h2).symm
  · rw [ite_eq_right (by simp [hn])] at h2; exact h2

/-- **html-tag.insert, html-tag.siblings, html-tag.nullish, html-tag.tostring, html-tag.update**: after a mount and any
    updates, for an HTML tag anywhere in the template, between any siblings `pre` and `post`, the DOM has, as
    neighbours among the children of one parent, the nodes of `pre`, then the nodes obtained by parsing the String of
    the last value, then the nodes of `post`. There is no element around them. The String is ToString of the
    value, and for `undefined` and `null` there is no node. -/
theorem inserted_nodes (L : Laws J P) (S : Stable J) (ts : List T) (ρ0 : Env V) (ρs : List (Env V))
    (h : ∀ ρ ∈ ρ0 :: ρs, Evals J P ρ ts) (tag : Html) (c : Ctx) (pre post : List T)
    (ha : Active J ((ρ0 :: ρs).getLast (by simp)) (pre ++ .html tag c :: post) ts) :
    ∃ xs w A s B v, run J P ts ρ0 (ρs.map .set) = .ok (xs, w) ∧
      Below (A ++ P c s ++ B) (stripL (domL xs)) ∧
      viewL J P ((ρ0 :: ρs).getLast (by simp)) pre = .ok A ∧ viewL J P ((ρ0 :: ρs).getLast (by simp)) post = .ok B ∧
      ((ρ0 :: ρs).getLast (by simp)) tag.expr = .ok v ∧ (J.nullish v = false → J.toStr v = .ok s) ∧
      (J.nullish v = true → P c s = []) := by
  obtain ⟨xs, w, F1, e, hv, hd⟩ := dom_view J P L S ts ρ0 ρs h
  obtain ⟨G, h1, h2⟩ := active_below J P ha hv
  obtain ⟨A, B', h3, h4, rfl⟩ := viewL_append J P _ _ h1
  obtain ⟨X, h5, h4⟩ := bind_ok.mp h4
  obtain ⟨B, h6, h4⟩ := bind_ok.mp h4
  cases h4
  obtain ⟨s, h7, h5⟩ := bind_ok.mp h5
  cases h5
  obtain ⟨v, h8, h9, h10⟩ := htmlText_cases J h7
  refine ⟨xs, w, A, s, B, v, e, ?_, h3, h6, h8, h10, fun hn => by rw [h9 hn]; exact L.parse c⟩
  rw [hd]; simpa using h2

/-- **html-tag.only-child, html-tag.nullish, html-tag.tostring**: after a mount and any updates, an element whose only
    child is an HTML tag has as its children exactly the nodes obtained by parsing the String of the last value with
    the element as the context. -/
theorem sole_nodes (L : Laws J P) (S : Stable J) (ts : List T) (ρ0 : Env V) (ρs : List (Env V))
    (h : ∀ ρ ∈ ρ0 :: ρs, Evals J P ρ ts) (tag : Html) (ns : Ns) (n : String) (as : List (String × String))
    (ha : Active J ((ρ0 :: ρs).getLast (by simp)) [.sole ns n as tag] ts) :
    ∃ xs w s v, run J P ts ρ0 (ρs.map .set) = .ok (xs, w) ∧
      Below [.elem ns n as (P ⟨ns, n⟩ s)] (stripL (domL xs)) ∧
      ((ρ0 :: ρs).getLast (by simp)) tag.expr = .ok v ∧ (J.nullish v = false → J.toStr v = .ok s) ∧
      (J.nullish v = true → P ⟨ns, n⟩ s = []) := by
  obtain ⟨xs, w, F1, e, hv, hd⟩ := dom_view J P L S ts ρ0 ρs h
  obtain ⟨G, h1, h2⟩ := active_below J P ha hv
  obtain ⟨X, h5, h4⟩ := bind_ok.mp h1
  cases h4
  obtain ⟨s, h7, h5⟩ := bind_ok.mp h5
  cases h5
  obtain ⟨v, h8, h9, h10⟩ := htmlText_cases J h7
  exact ⟨xs, w, s, v, e, by rw [hd]; exact h2, h8, h10, fun hn => by rw [h9 hn]; exact L.parse _⟩

/-! ## Scripts -/

mutual
/-- The template has no `script` element of its own (and no `svelte:element`, whose tag name is a value). -/
def T.noScript : T → Bool
  | .elem _ n _ ks => n != "script" && noScriptL ks
  | .sole _ n _ _ => n != "script"
  | .dyn .. => false
  | .ifb _ a b => noScriptL a && noScriptL b
  | _ => true
def noScriptL : List T → Bool
  | [] => true
  | t :: ts => t.noScript && noScriptL ts
end

mutual
theorem scripts_nil (n : Nat) : ∀ (t : T) (x : I V), Shape n t x → t.noScript = true → x.scripts = [] := by
  intro t x hx ht
  match t, x with
  | .text _, .text _ _ => rfl
  | .html _ _, .html _ _ _ => rfl
  | .elem _ nm _ ks, .elem _ _ _ _ xs =>
    simp only [T.noScript, Bool.and_eq_true] at ht
    obtain ⟨-, rfl, -, h4⟩ := hx
    simp only [I.scripts, scriptsL_nil n ks xs h4 ht.2, List.append_nil]
    rw [ite_eq_right (by simpa using ht.1)]
  | .sole _ nm _ _, .sole _ _ _ _ _ _ =>
    simp only [T.noScript] at ht
    obtain ⟨-, rfl, -⟩ := hx
    simp only [I.scripts]
    rw [ite_eq_right (by simpa using ht)]
  | .dyn .., _ => cases ht
  | .ifb _ a b, .ifb o xs =>
    simp only [T.noScript, Bool.and_eq_true] at ht
    cases o
    · exact scriptsL_nil n b xs hx ht.2
    · exact scriptsL_nil n a xs hx ht.1
theorem scriptsL_nil (n : Nat) : ∀ (ts : List T) (xs : List (I V)), ShapeL n ts xs → noScriptL ts = true →
    scriptsL xs = [] := by
  intro ts xs hx ht
  match ts, xs with
  | [], [] => rfl
  | t :: ts, x :: xs =>
    simp only [noScriptL, Bool.and_eq_true] at ht
    simp [scriptsL, scripts_nil n t x hx.1 ht.1, scriptsL_nil n ts xs hx.2 ht.2]
end

theorem RanIn.nil {w w' : W} (h : RanIn w w' []) : w'.ran = w.ran := by
  obtain ⟨e, h1, h2⟩ := h
  have : e = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using h2 i hi
  rw [h1, this, List.append_nil]

/-- **html-tag.scripts**: a component without `script` elements in its template runs no script at all, whatever markup
    its HTML tags insert when it is mounted and updated, and whatever other code does in between. For
    a template with `script` elements, `mountL_ran` and `updateL_ran` say that only these run, and `runTag_ran` that no
    run of the effect of an HTML tag runs one. -/
theorem no_script_runs (L : Laws J P) (ts : List T) (hn : noScriptL ts = true) (ρ0 : Env V) (os : List (Op V))
    (h0 : Evals J P ρ0 ts) (ho : ∀ ρ, Op.set ρ ∈ os → Evals J P ρ ts) :
    ∃ xs w, run J P ts ρ0 os = .ok (xs, w) ∧ w.ran = [] := by
  obtain ⟨F0, h0⟩ := h0
  obtain ⟨x0, w0, e0, -, hs0, -⟩ := mountL_ok J P L ρ0 ts W0 h0
  have hr0 : w0.ran = [] := by
    have := mountL_ran J P ρ0 ts W0 e0
    rw [scriptsL_nil _ ts x0 hs0 hn] at this
    simpa [W0] using this.nil
  have key : ∀ (os : List (Op V)) (x : List (I V) × W), ShapeL x.2.next ts x.1 → x.2.ran = [] →
      (∀ ρ, Op.set ρ ∈ os → Evals J P ρ ts) → ∃ y, steps J P ts x os = .ok y ∧ y.2.ran = [] := by
    intro os
    induction os with
    | nil => intro x _ hr _; exact ⟨x, rfl, hr⟩
    | cons o os ih =>
      intro x hs hr ho
      have ho' := fun ρ h => ho ρ (List.mem_cons_of_mem _ h)
      cases o with
      | set ρ =>
        obtain ⟨F1, hF⟩ := ho ρ List.mem_cons_self
        obtain ⟨ys, w', e, -, hs', -⟩ := updateL_ok J P L ρ ts x.1 x.2 hs hF
        have := updateL_ran J P ρ ts x.1 x.2 e
        rw [scriptsL_nil _ ts ys hs' hn] at this
        obtain ⟨y, e2, h2⟩ := ih (ys, w') hs' (by rw [this.nil, hr]) ho'
        exact ⟨y, by simp only [steps, step, e, bind, Except.bind]; exact e2, h2⟩
      | edit i ds =>
        obtain ⟨y, e2, h2⟩ := ih (editL i ds x.1, x.2) (editL_shape i ds _ ts x.1 hs) hr ho'
        exact ⟨y, by simp only [steps, step, pure, Except.pure, bind, Except.bind]; exact e2, h2⟩
  obtain ⟨⟨xs, w⟩, e1, h1⟩ := key os (x0, w0) hs0 hr0 ho
  exact ⟨xs, w, by simp only [run, e0, bind, Except.bind]; exact e1, h1⟩

/-! ## The server -/

theorem out_append (a b : List N) : out (a ++ b) = out a ++ out b := by
  induction a with
  | nil => simp [out]
  | cons n a ih => simp [out, ih, String.append_assoc]

theorem srvL_append {dev : Bool} {H : String → String} {ρ : Env V} (a b : List T) {ns : List N}
    (h : srvL J dev H ρ (a ++ b) = .ok ns) :
    ∃ A B, srvL J dev H ρ a = .ok A ∧ srvL J dev H ρ b = .ok B ∧ ns = A ++ B := by
  induction a generalizing ns with
  | nil => exact ⟨[], ns, rfl, h, rfl⟩
  | cons t a ih =>
    obtain ⟨X, h1, h⟩ := bind_ok.mp h
    obtain ⟨Y, h2, h⟩ := bind_ok.mp h
    cases h
    obtain ⟨A, B, g1, g2, rfl⟩ := ih h2
    exact ⟨X :: A, B, by simp only [srvL, h1, g1, bind, Except.bind, pure, Except.pure], g2, by simp⟩

theorem srvL_mem {dev : Bool} {H : String → String} {ρ : Env V} {ts : List T} {t : T} (hm : t ∈ ts) {ns : List N}
    (h : srvL J dev H ρ ts = .ok ns) : ∃ x pre post, srvN J dev H ρ t = .ok x ∧ out ns = pre ++ x.out ++ post := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  obtain ⟨A, B, -, h2, rfl⟩ := srvL_append J a _ h
  obtain ⟨x, h3, h2⟩ := bind_ok.mp h2
  obtain ⟨Y, -, h2⟩ := bind_ok.mp h2
  cases h2
  exact ⟨x, out A, out Y, h3, by simp [out_append, out, String.append_assoc]⟩

theorem elem_out (ns : Ns) (n : String) (as : List (String × String)) {ks : List N} (h : ks ≠ []) :
    (N.elem ns n as ks).out = openTag n as ++ out ks ++ ("</" ++ n ++ ">") := by
  have : ks.isEmpty = false := by cases ks <;> simp_all
  simp [N.out, this, String.append_assoc]

theorem toStr_cases (L : Laws J P) {v : V} {s : String} (hs : J.toStr (norm J v) = .ok s) :
    (J.nullish v = false → J.toStr v = .ok s) ∧ (J.nullish v = true → s = "") := by
  unfold norm at hs
  constructor
  · intro hn; rw [ite_eq_right (by simp [hn])] at hs; exact hs
  · intro hn; rw [ite_eq_left hn, L.empty] at hs; exact (Except.ok.inj hs).symm

theorem active_ne {ρ : Env V} {sub ts : List T} (h : Active J ρ sub ts) (hs : sub ≠ []) : ts ≠ [] := by
  cases h with
  | here a b => simp [hs]
  | elem _ hm | dyn _ hm | thenB _ hm | elseB _ hm => exact List.ne_nil_of_mem hm

theorem srvL_ne {dev : Bool} {H : String → String} {ρ : Env V} {ts : List T} (hn : ts ≠ []) {ns : List N}
    (h : srvL J dev H ρ ts = .ok ns) : ns ≠ [] := by
  cases ts with
  | nil => exact absurd rfl hn
  | cons t ts =>
    obtain ⟨X, h1, h⟩ := bind_ok.mp h
    obtain ⟨Y, h2, h⟩ := bind_ok.mp h
    cases h; simp

/-- An instantiated part of a template stands in the server output, contiguously. -/
theorem active_out {dev : Bool} {H : String → String} {ρ : Env V} {sub ts : List T} (hne : sub ≠ [])
    (h : Active J ρ sub ts) : ∀ {ns : List N}, srvL J dev H ρ ts = .ok ns →
    ∃ G pre post, srvL J dev H ρ sub = .ok G ∧ out ns = pre ++ out G ++ post := by
  induction h with
  | here a b =>
    intro ns hv
    obtain ⟨A, B, h1, -, rfl⟩ := srvL_append J _ _ hv
    obtain ⟨C, D, -, h2, rfl⟩ := srvL_append J _ _ h1
    exact ⟨D, out C, out B, h2, by simp only [out_append]⟩
  | elem hk hm ih =>
    intro ns hv
    obtain ⟨x, pre, post, h1, h2⟩ := srvL_mem J hm hv
    obtain ⟨r, h3, h1⟩ := bind_ok.mp h1
    cases h1
    obtain ⟨G, p, q, h4, h5⟩ := ih h3
    rw [elem_out _ _ _ (srvL_ne J (active_ne J hk hne) h3), h5] at h2
    exact ⟨G, _, _, h4, by rw [h2]; simp only [← String.append_assoc]; simp only [String.append_assoc]; rw [← String.append_assoc, ← String.append_assoc]⟩
  | dyn hk hm he ht hs ih =>
    intro ns hv
    obtain ⟨x, pre, post, h1, h2⟩ := srvL_mem J hm hv
    simp only [srvN, he, ht, hs, ↓reduceIte, bind, Except.bind] at h1
    obtain ⟨r, h3, h1⟩ := bind_ok.mp h1
    cases h1
    obtain ⟨G, p, q, h4, h5⟩ := ih h3
    rw [elem_out _ _ _ (srvL_ne J (active_ne J hk hne) h3), h5] at h2
    exact ⟨G, _, _, h4, by rw [h2]; simp only [← String.append_assoc]; simp only [String.append_assoc]; rw [← String.append_assoc, ← String.append_assoc]⟩
  | thenB _ hm he ht ih =>
    intro ns hv
    obtain ⟨x, pre, post, h1, h2⟩ := srvL_mem J hm hv
    simp only [srvN, he, ht, ↓reduceIte, bind, Except.bind] at h1
    obtain ⟨r, h3, h1⟩ := bind_ok.mp h1
    cases h1
    obtain ⟨G, p, q, h4, h5⟩ := ih h3
    simp only [N.out, h5] at h2
    exact ⟨G, _, _, h4, by rw [h2]; simp only [String.append_assoc]; rw [← String.append_assoc, ← String.append_assoc]⟩
  | elseB _ hm he ht ih =>
    intro ns hv
    obtain ⟨x, pre, post, h1, h2⟩ := srvL_mem J hm hv
    simp only [srvN, he, ht, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1
    obtain ⟨r, h3, h1⟩ := bind_ok.mp h1
    cases h1
    obtain ⟨G, p, q, h4, h5⟩ := ih h3
    simp only [N.out, h5] at h2
    exact ⟨G, _, _, h4, by rw [h2]; simp only [String.append_assoc]; rw [← String.append_assoc, ← String.append_assoc]⟩

/-- **html-tag.server**: in the server output of any template, an HTML tag that is not sole has, between its two markers,
    exactly ToString of its value: no character is escaped, added or left out, whatever markup the value has. For
    `undefined` and `null` there is nothing between the markers. -/
theorem server_tag (L : Laws J P) (dev : Bool) (H : String → String) (ρ : Env V) (ts : List T) {ns : List N}
    (hr : srvL J dev H ρ ts = .ok ns) (tag : Html) (c : Ctx) (ha : Active J ρ [.html tag c] ts) :
    ∃ v s pre post, ρ tag.expr = .ok v ∧
      out ns = pre ++ ("<!--" ++ markOf dev H s ++ "-->") ++ s ++ "<!---->" ++ post ∧
      (J.nullish v = false → J.toStr v = .ok s) ∧ (J.nullish v = true → s = "") := by
  obtain ⟨G, pre, post, h1, h2⟩ := active_out J (by simp) ha hr
  obtain ⟨x, h3, h1⟩ := bind_ok.mp h1
  cases h1
  obtain ⟨v, h4, h3⟩ := bind_ok.mp h3
  obtain ⟨s, h5, h3⟩ := bind_ok.mp h3
  cases h3
  refine ⟨v, s, pre, post, h4, ?_, toStr_cases J P L h5⟩
  rw [h2]; simp [out, N.out, String.append_assoc]

/-- **html-tag.server, for a sole tag**: the content of the element is ToString of the value between the markers. -/
theorem server_sole (L : Laws J P) (dev : Bool) (H : String → String) (ρ : Env V) (ts : List T) {ns : List N}
    (hr : srvL J dev H ρ ts = .ok ns) (tag : Html) (dns : Ns) (n : String) (as : List (String × String))
    (ha : Active J ρ [.sole dns n as tag] ts) :
    ∃ v s pre post, ρ tag.expr = .ok v ∧
      out ns = pre ++ openTag n as ++ ("<!--" ++ markOf dev H s ++ "-->") ++ s ++ "<!---->" ++
        ("</" ++ n ++ ">") ++ post ∧
      (J.nullish v = false → J.toStr v = .ok s) ∧ (J.nullish v = true → s = "") := by
  obtain ⟨G, pre, post, h1, h2⟩ := active_out J (by simp) ha hr
  obtain ⟨x, h3, h1⟩ := bind_ok.mp h1
  cases h1
  obtain ⟨v, h4, h3⟩ := bind_ok.mp h3
  obtain ⟨s, h5, h3⟩ := bind_ok.mp h3
  cases h3
  refine ⟨v, s, pre, post, h4, ?_, toStr_cases J P L h5⟩
  rw [h2]; simp only [out, N.out, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte, String.append_empty,
    String.append_assoc]

/-! ## The hydration warning -/

/-- The tag name of a `svelte:element` for a value: `none` for a falsy value. -/
def tagName (ns : Ns) (v : V) : Option (Ns × String) :=
  (if J.truthy v then J.str? v else none).map fun t => (creationNs ns t, normTag (creationNs ns t) t)

mutual
/-- The HTML tags that hydration hydrates, in document order, with their Strings on the server (`σ`) and on the client
    (`ρ`): those that both sides instantiate, in blocks with the same branch and `svelte:element` with the same
    tag. The others are created on the client. -/
def pairsN (σ ρ : Env V) : T → List (Html × String × String)
  | .text _ => []
  | .html h _ | .sole _ _ _ h => match htmlText J σ h, htmlText J ρ h with
    | .ok s, .ok c => [(h, s, c)]
    | _, _ => []
  | .elem _ _ _ ks => pairsL σ ρ ks
  | .dyn ns e _ ks => match σ e, ρ e with
    | .ok v, .ok v' => if (tagName J ns v).isSome ∧ tagName J ns v = tagName J ns v' then pairsL σ ρ ks else []
    | _, _ => []
  | .ifb e a b => match σ e, ρ e with
    | .ok v, .ok v' => if J.truthy v' = J.truthy v then (if J.truthy v then pairsL σ ρ a else pairsL σ ρ b) else []
    | _, _ => []
def pairsL (σ ρ : Env V) : List T → List (Html × String × String)
  | [] => []
  | t :: ts => pairsN σ ρ t ++ pairsL σ ρ ts
end

/-- Whether hydration must warn about an HTML tag (html-tag.hydrate.warning): both sides are in development mode, no
    comment covers the tag, the String on the client is not empty, and the Strings differ. -/
def mustWarn (sdev cdev : Bool) (p : Html × String × String) : Bool :=
  sdev && cdev && !p.1.ignored && p.2.2 != "" && p.2.1 != p.2.2

theorem claim_ok (L : Laws J P) (sdev cdev : Bool) (H : String → String) (hH : ∀ a b, H a = H b → a = b)
    (hne : ∀ a, H a ≠ "") (h : Html) (c : Ctx) {v0 : V} {s s0 : String}
    (hs : (if J.nullish v0 then pure "" else J.toStr v0) = .ok s) (w : W) :
    claimTag J P cdev H h c v0 (markOf sdev H s0) s0 w =
      .ok (⟨norm J v0, (fresh P c s0 w).map D.id⟩, fresh P c s0 w, after P c s0 w,
        if mustWarn sdev cdev (h, s0, s) then [changedCode] else []) := by
  have ht := toStr_norm J P L hs
  unfold claimTag
  dsimp only
  split
  · rename_i he
    have : s = "" := by have := L.eqEmpty _ he; rw [ht] at this; exact Except.ok.inj this
    subst this
    simp [mustWarn, setInner, fresh, after]
  · simp only [ht, bind, Except.bind, pure, Except.pure]
    have e : (cdev && !h.ignored && s != "" && markOf sdev H s0 != "" && markOf sdev H s0 != H s) =
        mustWarn sdev cdev (h, s0, s) := by
      cases sdev
      · simp [markOf, mustWarn]
      · have h1 : (H s0 != "") = true := by simpa using hne s0
        have h2 : (H s0 != H s) = (s0 != s) := by
          by_cases hc : s0 = s
          · simp [hc]
          · have : H s0 ≠ H s := fun h => hc (hH _ _ h)
            rw [bne_iff_ne.mpr hc, bne_iff_ne.mpr this]
        simp only [markOf, ↓reduceIte, mustWarn, h1, h2]
        cases cdev <;> cases h.ignored <;> simp
    rw [e]
    rfl

theorem warn_filter (sdev cdev : Bool) (p : Html × String × String) :
    (if mustWarn sdev cdev p then [changedCode] else []) =
      ([p].filter (mustWarn sdev cdev)).map fun _ => changedCode := by
  by_cases h : mustWarn sdev cdev p = true <;> simp [h]

theorem name_some {ns : Ns} {v : V} {t : String} (h : (if J.truthy v then J.str? v else none) = some t) :
    tagName J ns v = some (creationNs ns t, normTag (creationNs ns t) t) := by
  unfold tagName; rw [h]; rfl

theorem name_none {ns : Ns} {v : V} (h : (if J.truthy v then J.str? v else none) = none) :
    tagName J ns v = none := by unfold tagName; rw [h]; rfl

mutual
/-- **html-tag.hydrate.warning**: hydration of any template over its server output, with any values on the two sides,
    succeeds and emits exactly one warning `hydration_html_changed` for each hydrated HTML tag for which `mustWarn`
    holds, and no other. `H` is the digest in the marker; the specification asks for the comparison of the values, so
    `H` must not confuse two values. The hydrated instance is an instance of the template, so `updateL_ok` says what
    later updates do. -/
theorem hydrate_ok (L : Laws J P) (sdev cdev : Bool) (H : String → String) (hH : ∀ a b, H a = H b → a = b)
    (hne : ∀ a, H a ≠ "") (σ ρ : Env V) : ∀ (t : T) (w : W) {x : N} {F0 : List F}, srvN J sdev H σ t = .ok x →
    viewN J P ρ t = .ok F0 → ∃ y w', hydN J P cdev H ρ t x w =
      .ok (y, w', ((pairsN J σ ρ t).filter (mustWarn sdev cdev)).map fun _ => changedCode) ∧
      w.next ≤ w'.next ∧ Shape w'.next t y
  | .text ps, w, x, F0, hx, hv => by
    obtain ⟨s, h1, hv⟩ := bind_ok.mp hv
    obtain ⟨s', -, hx⟩ := bind_ok.mp hx
    cases hx
    exact ⟨.text w.next s, { w with next := w.next + 1 }, by simp only [hydN, h1, bind, Except.bind, pure, Except.pure, pairsN]; rfl, by simp, trivial⟩
  | .html h c, w, x, F0, hx, hv => by
    obtain ⟨s, h1, -⟩ := bind_ok.mp hv
    obtain ⟨v0, h2, h3⟩ := htmlText_ok J h1
    obtain ⟨v1, h4, hx⟩ := bind_ok.mp hx
    obtain ⟨s0, h5, hx⟩ := bind_ok.mp hx
    cases hx
    have hs0 : htmlText J σ h = .ok s0 := by
      simp only [htmlText, h4, bind, Except.bind]
      unfold norm at h5
      split at h5
      · rename_i hn; rw [L.empty] at h5; rw [ite_eq_left hn]; exact h5
      · rename_i hn; rw [ite_eq_right hn]; exact h5
    have hf := fresh_ids P c s0 { w with next := w.next + 1 }
    simp only at hf
    refine ⟨.html w.next ⟨norm J v0, (fresh P c s0 { w with next := w.next + 1 }).map D.id⟩
      (fresh P c s0 { w with next := w.next + 1 } ++ [.anchor w.next]), after P c s0 { w with next := w.next + 1 }, by
      simp only [hydN, h2, claim_ok J P L sdev cdev H hH hne h c h3, bind, Except.bind, pure, Except.pure, pairsN,
        hs0, h1, warn_filter], by omega, by omega, ?_, ?_, _, rfl, ?_⟩
    · intro hm; have := hf.2 _ (idsL_id hm); omega
    · intro i hi; exact (hf.2 _ (idsL_id hi)).2
    · intro d hd; exact List.mem_map_of_mem hd
  | .elem ns nm as ks, w, x, F0, hx, hv => by
    obtain ⟨r, h1, -⟩ := bind_ok.mp hv
    obtain ⟨xs, h2, hx⟩ := bind_ok.mp hx
    cases hx
    obtain ⟨ys, w', e, hw, hs⟩ := hydrateL_ok L sdev cdev H hH hne σ ρ ks { w with next := w.next + 1 } h2 h1
    simp only at hw
    exact ⟨.elem w.next ns nm as ys, w', by simp only [hydN, e, bind, Except.bind, pure, Except.pure, pairsN],
      by omega, rfl, rfl, rfl, hs⟩
  | .sole ns nm as h, w, x, F0, hx, hv => by
    obtain ⟨s, h1, -⟩ := bind_ok.mp hv
    obtain ⟨v0, h2, h3⟩ := htmlText_ok J h1
    obtain ⟨v1, h4, hx⟩ := bind_ok.mp hx
    obtain ⟨s0, h5, hx⟩ := bind_ok.mp hx
    cases hx
    have hs0 : htmlText J σ h = .ok s0 := by
      simp only [htmlText, h4, bind, Except.bind]
      unfold norm at h5
      split at h5
      · rename_i hn; rw [L.empty] at h5; rw [ite_eq_left hn]; exact h5
      · rename_i hn; rw [ite_eq_right hn]; exact h5
    have hf := fresh_ids P ⟨ns, nm⟩ s0 { w with next := w.next + 1 }
    simp only at hf
    exact ⟨.sole w.next ns nm as ⟨norm J v0, (fresh P ⟨ns, nm⟩ s0 { w with next := w.next + 1 }).map D.id⟩
      (fresh P ⟨ns, nm⟩ s0 { w with next := w.next + 1 }), after P ⟨ns, nm⟩ s0 { w with next := w.next + 1 }, by
      simp only [hydN, h2, claim_ok J P L sdev cdev H hH hne h ⟨ns, nm⟩ h3, bind, Except.bind, pure, Except.pure,
        pairsN, hs0, h1, warn_filter], by omega, rfl, rfl, rfl⟩
  | .dyn ns e as ks, w, x, F0, hx, hv => by
    obtain ⟨y, w', e1, hw, hs, -⟩ := made_ok J P L ρ _ w hv
    obtain ⟨v, h1, hv⟩ := bind_ok.mp hv
    obtain ⟨v1, h2, hx⟩ := bind_ok.mp hx
    revert hv hx
    generalize ho : (if J.truthy v then J.str? v else none) = o
    generalize ho1 : (if J.truthy v1 then J.str? v1 else none) = o1
    intro hv hx
    cases o with
    | none =>
      refine ⟨y, w', ?_, hw, hs⟩
      have hp : pairsN J σ ρ (.dyn ns e as ks) = [] := by
        simp only [pairsN, h1, h2, name_none J ho]
        split
        · rename_i h; rw [h.2] at h; simp at h
        · rfl
      simp only [hydN, h1, ho, e1, hp, bind, Except.bind, pure, Except.pure]; rfl
    | some t =>
      obtain ⟨r, h3, -⟩ := bind_ok.mp hv
      cases o1 with
      | none =>
        cases hx
        refine ⟨y, w', ?_, hw, hs⟩
        have hp : pairsN J σ ρ (.dyn ns e as ks) = [] := by
          simp only [pairsN, h1, h2, name_none J ho1]; simp
        simp only [hydN, h1, ho, e1, hp, bind, Except.bind, pure, Except.pure]; rfl
      | some t1 =>
        obtain ⟨xs, h4, hx⟩ := bind_ok.mp hx
        cases hx
        by_cases hc : normTag (creationNs ns t1) t1 = normTag (creationNs ns t) t ∧ creationNs ns t1 = creationNs ns t
        · obtain ⟨ys, w2, e2, hw2, hs2⟩ := hydrateL_ok L sdev cdev H hH hne σ ρ ks { w with next := w.next + 1 } h4 h3
          simp only at hw2
          have hp : pairsN J σ ρ (.dyn ns e as ks) = pairsL J σ ρ ks := by
            simp only [pairsN, h1, h2, name_some J ho, name_some J ho1]
            rw [ite_eq_left ⟨rfl, by rw [hc.1, hc.2]⟩]
          refine ⟨.elem w.next (creationNs ns t1) (normTag (creationNs ns t1) t1) as ys, w2, ?_, by omega, rfl, hs2⟩
          simp only [hydN, h1, ho, hp, bind, Except.bind]
          rw [ite_eq_left hc]; simp only [e2, pure, Except.pure]
        · refine ⟨y, w', ?_, hw, hs⟩
          have hp : pairsN J σ ρ (.dyn ns e as ks) = [] := by
            simp only [pairsN, h1, h2, name_some J ho, name_some J ho1]
            rw [ite_eq_right]
            rintro ⟨-, h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact hc ⟨h.2, h.1⟩
          simp only [hydN, h1, ho, hp, bind, Except.bind]
          rw [ite_eq_right hc]; simp only [e1, pure, Except.pure]; rfl
  | .ifb e a b, w, x, F0, hx, hv => by
    obtain ⟨y, w', e1, hw, hs, -⟩ := made_ok J P L ρ _ w hv
    obtain ⟨v, h1, hv⟩ := bind_ok.mp hv
    obtain ⟨v1, h2, hx⟩ := bind_ok.mp hx
    by_cases hc : J.truthy v = J.truthy v1
    · cases ht : J.truthy v1 with
      | true =>
        rw [ht] at hc hx
        rw [ite_eq_left hc] at hv
        obtain ⟨xs, h3, hx⟩ := bind_ok.mp hx
        cases hx
        obtain ⟨ys, w2, e2, hw2, hs2⟩ := hydrateL_ok L sdev cdev H hH hne σ ρ a w h3 hv
        exact ⟨.ifb true ys, w2, by simp [hydN, h1, h2, hc, ht, e2, bind, Except.bind, pure, Except.pure, pairsN],
          hw2, hs2⟩
      | false =>
        rw [ht] at hc hx
        rw [ite_eq_right (by simp [hc])] at hv
        obtain ⟨xs, h3, hx⟩ := bind_ok.mp hx
        cases hx
        obtain ⟨ys, w2, e2, hw2, hs2⟩ := hydrateL_ok L sdev cdev H hH hne σ ρ b w h3 hv
        exact ⟨.ifb false ys, w2, by simp [hydN, h1, h2, hc, ht, e2, bind, Except.bind, pure, Except.pure, pairsN],
          hw2, hs2⟩
    · have hx' : ∃ xs, x = .blk (J.truthy v1) xs := by
        split at hx
        · rename_i ht; obtain ⟨xs, -, hx⟩ := bind_ok.mp hx; cases hx; exact ⟨xs, by rw [ht]⟩
        · rename_i ht; obtain ⟨xs, -, hx⟩ := bind_ok.mp hx; cases hx
          exact ⟨xs, by rw [Bool.eq_false_iff.mpr ht]⟩
      obtain ⟨xs, rfl⟩ := hx'
      refine ⟨y, w', ?_, hw, hs⟩
      simp only [hydN, h1, h2, pairsN, bind, Except.bind]
      rw [ite_eq_right hc, ite_eq_right hc]; simp only [e1, pure, Except.pure]; rfl
theorem hydrateL_ok (L : Laws J P) (sdev cdev : Bool) (H : String → String) (hH : ∀ a b, H a = H b → a = b)
    (hne : ∀ a, H a ≠ "") (σ ρ : Env V) : ∀ (ts : List T) (w : W) {xs : List N} {F0 : List F},
    srvL J sdev H σ ts = .ok xs → viewL J P ρ ts = .ok F0 → ∃ ys w', hydL J P cdev H ρ ts xs w =
      .ok (ys, w', ((pairsL J σ ρ ts).filter (mustWarn sdev cdev)).map fun _ => changedCode) ∧
      w.next ≤ w'.next ∧ ShapeL w'.next ts ys
  | [], w, xs, F0, hx, hv => by
    cases hx
    exact ⟨[], w, rfl, Nat.le_refl _, trivial⟩
  | t :: ts, w, xs, F0, hx, hv => by
    obtain ⟨A, h1, hv⟩ := bind_ok.mp hv
    obtain ⟨B, h2, -⟩ := bind_ok.mp hv
    obtain ⟨X, h3, hx⟩ := bind_ok.mp hx
    obtain ⟨Y, h4, hx⟩ := bind_ok.mp hx
    cases hx
    obtain ⟨y, w1, e1, hw1, hs1⟩ := hydrate_ok L sdev cdev H hH hne σ ρ t w h3 h1
    obtain ⟨ys, w2, e2, hw2, hs2⟩ := hydrateL_ok L sdev cdev H hH hne σ ρ ts w1 h4 h2
    exact ⟨y :: ys, w2, by simp only [hydL, e1, e2, bind, Except.bind, pure, Except.pure, pairsL, List.filter_append,
      List.map_append], by omega, Shape.mono hw2 t y hs1, hs2⟩
end

/-- The part `sub` is hydrated: both sides instantiate it, in the same branches and tags. -/
inductive Both (σ ρ : Env V) (sub : List T) : List T → Prop
  | here (pre post : List T) : Both σ ρ sub (pre ++ sub ++ post)
  | elem {ts ks : List T} {ns : Ns} {n : String} {as : List (String × String)} :
      Both σ ρ sub ks → T.elem ns n as ks ∈ ts → Both σ ρ sub ts
  | dyn {ts ks : List T} {ns : Ns} {e : Js} {as : List (String × String)} {v v' : V} :
      Both σ ρ sub ks → T.dyn ns e as ks ∈ ts → σ e = .ok v → ρ e = .ok v' → (tagName J ns v).isSome →
      tagName J ns v = tagName J ns v' → Both σ ρ sub ts
  | ifb {ts a b : List T} {e : Js} {v v' : V} :
      T.ifb e a b ∈ ts → σ e = .ok v → ρ e = .ok v' → J.truthy v' = J.truthy v →
      Both σ ρ sub (if J.truthy v then a else b) → Both σ ρ sub ts

theorem pairsL_mem {σ ρ : Env V} {t : T} {ts : List T} (h : t ∈ ts) {p : Html × String × String}
    (hp : p ∈ pairsN J σ ρ t) : p ∈ pairsL J σ ρ ts := by
  induction ts with
  | nil => cases h
  | cons x ts ih =>
    simp only [pairsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hp
    · exact .inr (ih h)

/-- The pairs of a hydrated part are pairs of the template. -/
theorem both_pairs {σ ρ : Env V} {sub ts : List T} (h : Both J σ ρ sub ts) {p : Html × String × String}
    (hp : p ∈ pairsL J σ ρ sub) : p ∈ pairsL J σ ρ ts := by
  induction h with
  | here pre post =>
    have : ∀ a b : List T, pairsL J σ ρ (a ++ b) = pairsL J σ ρ a ++ pairsL J σ ρ b := by
      intro a b
      induction a with
      | nil => rfl
      | cons t a ih => simp [pairsL, ih]
    simp [this, hp]
  | elem _ hm ih => exact pairsL_mem J hm (by simpa [pairsN] using ih)
  | dyn _ hm h1 h2 h3 h4 ih =>
    refine pairsL_mem J hm ?_
    simp only [pairsN, h1, h2]
    rw [ite_eq_left ⟨h3, h4⟩]; exact ih
  | ifb hm h1 h2 h3 _ ih =>
    refine pairsL_mem J hm ?_
    simp only [pairsN, h1, h2]
    rw [ite_eq_left h3]
    split at ih <;> rename_i ht
    · rw [ite_eq_left ht]; exact ih
    · rw [ite_eq_right ht]; exact ih

/-- **html-tag.hydrate.warning, for one tag**: in development mode, hydration emits `hydration_html_changed` when, for
    any hydrated HTML tag of the template that no comment covers, the String on the client is not empty and differs
    from the String on the server. -/
theorem warning_emitted (L : Laws J P) (H : String → String) (hH : ∀ a b, H a = H b → a = b) (hne : ∀ a, H a ≠ "")
    (σ ρ : Env V) (ts : List T) (w : W) {xs : List N} (hx : srvL J true H σ ts = .ok xs) (hv : Evals J P ρ ts)
    (h : Html) {t : T} (ht : (∃ c, t = .html h c) ∨ ∃ ns n as, t = .sole ns n as h) (hb : Both J σ ρ [t] ts)
    {s c : String} (hs : htmlText J σ h = .ok s) (hc : htmlText J ρ h = .ok c) (h1 : c ≠ "") (h2 : s ≠ c)
    (hi : h.ignored = false) :
    ∃ ys w' ws, hydL J P true H ρ ts xs w = .ok (ys, w', ws) ∧ changedCode ∈ ws := by
  obtain ⟨F0, hv⟩ := hv
  obtain ⟨ys, w', e, -, -⟩ := hydrateL_ok J P L true true H hH hne σ ρ ts w hx hv
  have hp : (h, s, c) ∈ pairsL J σ ρ [t] := by
    rcases ht with ⟨c0, rfl⟩ | ⟨ns, n, as, rfl⟩ <;> simp [pairsL, pairsN, hs, hc]
  refine ⟨ys, w', _, e, List.mem_map.mpr ⟨(h, s, c), List.mem_filter.mpr ⟨both_pairs J hb hp, ?_⟩, rfl⟩⟩
  simp [mustWarn, hi, h1, h2]

/-- **html-tag.hydrate.warning, the comment**: if a comment covers every hydrated HTML tag whose Strings differ, there is
    no warning. -/
theorem warning_ignored (L : Laws J P) (H : String → String) (hH : ∀ a b, H a = H b → a = b) (hne : ∀ a, H a ≠ "")
    (sdev cdev : Bool) (σ ρ : Env V) (ts : List T) (w : W) {xs : List N} (hx : srvL J sdev H σ ts = .ok xs)
    (hv : Evals J P ρ ts) (hi : ∀ p ∈ pairsL J σ ρ ts, p.2.1 ≠ p.2.2 → p.1.ignored = true) :
    ∃ ys w', hydL J P cdev H ρ ts xs w = .ok (ys, w', []) := by
  obtain ⟨F0, hv⟩ := hv
  obtain ⟨ys, w', e, -, -⟩ := hydrateL_ok J P L sdev cdev H hH hne σ ρ ts w hx hv
  refine ⟨ys, w', ?_⟩
  have : (pairsL J σ ρ ts).filter (mustWarn sdev cdev) = [] := by
    refine List.filter_eq_nil_iff.mpr fun p hp hw => ?_
    simp only [mustWarn, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hw
    have := hi p hp hw.2
    rw [hw.1.1.2] at this; cases this
  rw [e, this]; rfl

end

end SvelteSSR.Pkg10TemplateTags13
