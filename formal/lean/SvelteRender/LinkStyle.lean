/-
  Annex D.6 (SvelteRender), `render` and StyleDeclarations (sec-annex-d-render-link,
  sec-styledeclarations): the style state of the elements of the DOM that `render` gives is the one
  of `styleDecls` (`SvelteRender/IntegStyle.lean`, which parses the base with the CSS tokenizer
  oracle `tok`) whenever the element has style directives and the oracle reads the declarations of
  its `style` attribute as the simple parser of `render` (`parseDecls`) does.

  `render` computes the style state with `styleState`, which reads the base with `parseDecls` (a
  split at `;` and `:`, sec-annex-d-render-attrs); `styleDecls` reads it with the tokens of the CSS
  syntax oracle (sec-styledeclarations step 3). `styleState_styleDecls` proves that the two agree on
  every base on which the parsers agree, so the theorems of `IntegStyle` (`styleDecls_reserved`,
  the precedence of the directives) hold of the DOM of `render` (`attrsOf_styleDecls`). The
  precedence itself is also proved of `styleState` directly, without the oracle
  (`styleState_reserved`, `styleState_set`, `attrsOf_reserved`), for the `style:` directives of the
  element in source order (`foldlM_styleDirs`). Without directives `styleState` keeps the declarations of the attribute as they
  are (the attribute is set, not rewritten, style.no-attribute), which `styleDecls` does not model.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.IntegStyle
import SvelteRender.Semantics

namespace SvelteRender.Link

open SvelteCore SvelteRender.Integ

variable {V : Type}

/-- The base of `styleDecls` for the base of `styleState`: absent, or not a String, gives none
    (sec-styledeclarations step 3). -/
def baseOf : Option (Option String) → Option String
  | some (some s) => some s
  | _ => none

/-- The declarations that `styleDecls` reads from the base `s` with the oracle `tok`: none for the
    empty String (ToBoolean, sec-styledeclarations step 3), else those of its tokens. -/
def readBase (tok : String → List CTok) (s : String) : List (String × String × Bool) :=
  if s = "" then [] else declsOf (tok s)

/-- The oracle `tok` reads the base `s` as `parseDecls` does (sec-styledeclarations step 3). For
    the empty String this is `parseDecls "" = []`, which holds but which the kernel does not
    compute (`String.splitOn`), so it is part of the hypothesis. -/
def Agrees (tok : String → List CTok) (s : String) : Prop := readBase tok s = parseDecls s

/-- **StyleDeclarations in `render`** (sec-styledeclarations, style.set, style.absent,
    style.important, style.precedence): for an element with style directives whose base the oracle
    reads as `parseDecls` does, the style state that `render` computes is that of `styleDecls`, and
    an empty list means no `style` attribute. -/
theorem styleState_styleDecls (tok : String → List CTok) (base : Option (Option String))
    (dirs : List (String × Option String × Bool)) (hdirs : dirs ≠ [])
    (hag : ∀ s, base = some (some s) → Agrees tok s) :
    styleState base dirs =
      if (styleDecls tok (baseOf base) dirs).isEmpty then none
      else some (styleDecls tok (baseOf base) dirs) := by
  match dirs, hdirs with
  | d :: ds, _ =>
    match base, hag with
    | some (some s), hag =>
      have h := hag s rfl
      simp only [Agrees, readBase] at h
      simp only [styleState, styleDecls, baseOf]
      rw [← h]
      by_cases hs : s = ""
      · subst hs; simp only [↓reduceIte, List.filter_nil]
      · simp only [hs, ↓reduceIte]
    | some none, _ => rfl
    | none, _ => rfl

section render
variable (C : RCtx V)

/-- The names of the `style:` directives of the attributes of an element, in source order
    (sec-style-directive-runtime). -/
def dirNames : List RAttr → List String
  | [] => []
  | .styleDir n _ _ :: as => n :: dirNames as
  | _ :: as => dirNames as

/-- One item of a start tag adds its `style:` directive, if it is one, after those before it
    (sec-attribute-runtime-client, sec-style-directive-runtime). -/
theorem attrStep_styleDirs (spread : Bool) (sc : Scope V) (acc acc' : AttrAcc V) (a : RAttr)
    (h : attrStep C spread sc acc a = .ok acc') :
    acc'.styleDirs.map (·.1) = acc.styleDirs.map (·.1) ++ dirNames [a] := by
  cases a <;> simp only [attrStep, bind, Except.bind, pure, Except.pure] at h <;>
    (repeat' split at h) <;>
    first
      | (cases h; done)
      | (injection h with h; subst h; simp [dirNames])

theorem dirNames_cons (a : RAttr) (as : List RAttr) : dirNames (a :: as) = dirNames [a] ++ dirNames as := by
  cases a <;> simp [dirNames]

/-- The directives that `render` collects for an element are its `style:` directives, in source
    order (sec-attribute-runtime-client, sec-style-directive-runtime). -/
theorem foldlM_styleDirs (spread : Bool) (sc : Scope V) :
    ∀ (as : List RAttr) (acc acc' : AttrAcc V), as.foldlM (attrStep C spread sc) acc = .ok acc' →
      acc'.styleDirs.map (·.1) = acc.styleDirs.map (·.1) ++ dirNames as
  | [], acc, acc', h => by
    simp [List.foldlM, pure, Except.pure] at h; subst h; simp [dirNames]
  | a :: as, acc, acc', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      rw [foldlM_styleDirs spread sc as b acc' h, attrStep_styleDirs C spread sc acc b a hb,
        dirNames_cons a as, List.append_assoc]

/-- The declarations of the `style` attribute that `styleState` keeps when there are directives
    (sec-styledeclarations steps 1-3). -/
def fromBaseS (base : Option (Option String)) (dirs : List (String × Option String × Bool)) :
    List (String × String × Bool) :=
  match base with
  | some (some s) => (parseDecls s).filter (fun d => !(dirs.map (fun d => cssName d.1)).contains d.1)
  | _ => []

/-- The declarations of the directives with the priority `imp` whose value is not absent
    (sec-styledeclarations steps 4-5). -/
def dirS (dirs : List (String × Option String × Bool)) (imp : Bool) : List (String × String × Bool) :=
  dirs.filterMap fun (n, v, i) => if i == imp then v.map (fun v => (cssName n, v, imp)) else none

theorem styleState_cons (base : Option (Option String)) (d : String × Option String × Bool)
    (dd : List (String × Option String × Bool)) :
    styleState base (d :: dd) =
      if (fromBaseS base (d :: dd) ++ dirS (d :: dd) false ++ dirS (d :: dd) true).isEmpty then none
      else some (fromBaseS base (d :: dd) ++ dirS (d :: dd) false ++ dirS (d :: dd) true) := by
  cases base with
  | none => rfl
  | some b => cases b <;> rfl

theorem ite_some {α : Type} {L ds : List α} (h : (if L.isEmpty then none else some L) = some ds) :
    ds = L := by
  cases L <;> simp at h ⊢; exact h.symm

theorem ite_mem {α : Type} {L : List α} {x : α} (h : x ∈ L) :
    ∃ ds, (if L.isEmpty then none else some L) = some ds ∧ x ∈ ds := by
  cases L with
  | nil => cases h
  | cons a l => exact ⟨_, by simp, h⟩

theorem mem_dirS {dirs : List (String × Option String × Bool)} {imp : Bool} {x : String × String × Bool}
    (h : x ∈ dirS dirs imp) : ∃ n v i, (n, some v, i) ∈ dirs ∧ x = (cssName n, v, i) := by
  simp only [dirS, List.mem_filterMap] at h
  obtain ⟨⟨n, v, i⟩, hm, he⟩ := h
  cases v with
  | none => simp at he
  | some v =>
    simp only at he
    split at he
    · simp only [Option.map_some, Option.some.injEq] at he
      rename_i hi
      exact ⟨n, v, i, hm, by rw [← he]; simp [beq_iff_eq.mp hi]⟩
    · simp at he

/-- **The directives win in `render`** (style.precedence, style.set, style.absent,
    sec-styledeclarations): for an element with style directives, a declaration of the style state
    whose property a directive names comes from a directive whose value is not absent. This is a
    property of `styleState`, the computation of `render`, without the CSS tokenizer oracle. -/
theorem styleState_reserved (base : Option (Option String)) (dirs : List (String × Option String × Bool))
    (hdirs : dirs ≠ []) (ds : List (String × String × Bool)) (x : String × String × Bool)
    (h : styleState base dirs = some ds) (hx : x ∈ ds) (hn : x.1 ∈ dirs.map (fun d => cssName d.1)) :
    ∃ n v i, (n, some v, i) ∈ dirs ∧ x = (cssName n, v, i) := by
  match dirs, hdirs with
  | d :: dd, _ =>
    rw [styleState_cons] at h
    have := ite_some h
    subst this
    simp only [List.mem_append] at hx
    rcases hx with (hb | hb) | hb
    · exfalso
      unfold fromBaseS at hb
      split at hb
      · simp only [List.mem_filter] at hb
        have := hb.2
        simp only [Bool.not_eq_true'] at this
        simp_all
      · simp at hb
    · exact mem_dirS hb
    · exact mem_dirS hb

/-- **Every directive with a value is in the style state of `render`** (style.set,
    style.important, sec-styledeclarations steps 4 and 5). -/
theorem styleState_set (base : Option (Option String)) (dirs : List (String × Option String × Bool))
    (hdirs : dirs ≠ []) (n v : String) (i : Bool) (hm : (n, some v, i) ∈ dirs) :
    ∃ ds, styleState base dirs = some ds ∧ (cssName n, v, i) ∈ ds := by
  match dirs, hdirs with
  | d :: dd, _ =>
    have hin : (cssName n, v, i) ∈ dirS (d :: dd) i :=
      List.mem_filterMap.mpr ⟨(n, some v, i), hm, by simp⟩
    rw [styleState_cons]
    apply ite_mem
    simp only [List.mem_append]
    cases i
    · exact Or.inl (Or.inr hin)
    · exact Or.inr hin

/-- **The style state of an element of `render`** (sec-instantiateregularelement,
    sec-style-directive-runtime, sec-styledeclarations): the element data that `render` computes for
    the attributes of an element (`attrsOf`) has the style state of the accumulator that the
    attributes give (`attrStep`), whose directives are the `style:` directives of the element in
    source order; when it has some and the oracle reads the base of the `style` attribute as
    `parseDecls` does, that state is the one of `styleDecls`. -/
theorem attrsOf_styleDecls (tok : String → List CTok) (spread : Bool) (sc : Scope V)
    (as : List RAttr) (d : EData V) (h : attrsOf C spread sc as = .ok d) :
    ∃ acc : AttrAcc V, as.foldlM (attrStep C spread sc) {} = .ok acc ∧
      acc.styleDirs.map (·.1) = dirNames as ∧
      d.style = styleState acc.styleBase acc.styleDirs ∧
      (dirNames as ≠ [] → (∀ s, acc.styleBase = some (some s) → Agrees tok s) →
        d.style = if (styleDecls tok (baseOf acc.styleBase) acc.styleDirs).isEmpty then none
          else some (styleDecls tok (baseOf acc.styleBase) acc.styleDirs)) := by
  unfold attrsOf at h
  cases hf : as.foldlM (attrStep C spread sc) {} with
  | error e => simp [hf, bind, Except.bind] at h
  | ok acc =>
    simp only [hf, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hn : acc.styleDirs.map (·.1) = dirNames as := by
      simpa using foldlM_styleDirs C spread sc as {} acc hf
    refine ⟨acc, rfl, hn, rfl, fun hd ha => styleState_styleDecls tok _ _ ?_ ha⟩
    intro he; rw [he] at hn; exact hd (by simpa using hn.symm)

/-- **The directives win in the DOM of `render`** (style.precedence, style.set, style.absent): for
    the attributes `as` of an element with `style:` directives, in the element data that `render`
    computes, every declaration of a property that a directive of `as` names comes from a directive
    of `as` whose value is not absent, and every directive whose value is not absent gives its
    declaration. No oracle is involved: this is the precedence of `styleState`. -/
theorem attrsOf_reserved (spread : Bool) (sc : Scope V) (as : List RAttr) (d : EData V)
    (h : attrsOf C spread sc as = .ok d) (hd : dirNames as ≠ []) :
    ∃ acc : AttrAcc V, as.foldlM (attrStep C spread sc) {} = .ok acc ∧
      acc.styleDirs.map (·.1) = dirNames as ∧
      (∀ ds x, d.style = some ds → x ∈ ds → x.1 ∈ (dirNames as).map cssName →
        ∃ n v i, n ∈ dirNames as ∧ (n, some v, i) ∈ acc.styleDirs ∧ x = (cssName n, v, i)) ∧
      (∀ n v i, (n, some v, i) ∈ acc.styleDirs → ∃ ds, d.style = some ds ∧ (cssName n, v, i) ∈ ds) := by
  obtain ⟨acc, hf, hn, hs, _⟩ := attrsOf_styleDecls C (fun _ => []) spread sc as d h
  have hne : acc.styleDirs ≠ [] := by
    intro he; rw [he] at hn; exact hd (by simpa using hn.symm)
  have hmap : acc.styleDirs.map (fun d => cssName d.1) = (dirNames as).map cssName := by
    rw [← hn, List.map_map]; rfl
  refine ⟨acc, hf, hn, fun ds x hds hx hxn => ?_, fun n v i hm => ?_⟩
  · rw [hs] at hds
    obtain ⟨n, v, i, hm, he⟩ := styleState_reserved _ _ hne ds x hds hx (by rw [hmap]; exact hxn)
    refine ⟨n, v, i, ?_, hm, he⟩
    rw [← hn]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · rw [hs]; exact styleState_set _ _ hne n v i hm

end render

end SvelteRender.Link
