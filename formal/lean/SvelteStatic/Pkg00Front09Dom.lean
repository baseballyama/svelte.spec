/-
  Annex D.5 (SvelteStatic), work package 00-front-09: the warnings of hydration, of `slide`, of the
  lifecycle of roots and boundaries, of raw snippets and of `svelte:element`, in both modes.

  The models are those of SvelteSSR (hydration, the HTML parser) and SvelteRender (`slide`, `unmount`, the
  reset function of a boundary). Two checks are new: the check of the HTML of a raw snippet
  (sec-createrawsnippet) and the check of the content of a `svelte:element` with the tag of a void element.
-/
import SvelteStatic.Pkg00Front09State
import SvelteSSR.Pkg18SsrHydration05Reqs
import SvelteSSR.Pkg18SsrHydration04Hydrate
import SvelteSSR.Parse
import SvelteSSR.FullHydratable
import SvelteSyntax.Text
import SvelteRender.Pkg21StdlibMotion04Warning
import SvelteRender.ComponentsApi
import SvelteRender.ComponentsMisc

namespace SvelteStatic.Pkg00Front09

/-! ## Attributes and `{@html}` tags in hydration -/

section hydration
open SvelteSSR SvelteSSR.Pkg18SsrHydration05

/-- The code of a warning of hydration. -/
def hydCode : Pkg18SsrHydration05.Warn → String
  | .attributeChanged => "hydration_attribute_changed"
  | .htmlChanged => "hydration_html_changed"

/-- Whether two values of an attribute of attr.runtime.hydration-src denote the same resources: both resolved as URLs
    against the base URL of the document, the candidates of `srcset` one by one (URL Standard, HTML). It is a
    parameter: the name of the attribute, the server value and the client value. -/
abbrev Same := Str → Str → Str → Bool

/-- The server value of an attribute. -/
def srvText (st : ElSt) (a : Str × Val) : Str := (attrLookup a.1 st.attrs).getD []

/-- The condition of attr.runtime.hydration-src-warning for one attribute: the server value is kept, and it differs from
    the client value as a URL. -/
def UrlDiffers (same : Same) (tag : Str) (st : ElSt) (a : Str × Val) : Bool :=
  keepsServerValue tag a.1 && !same a.1 (srvText st a) a.2.text

/-- Not two spellings of one URL: the model of hydration compares the texts. For two spellings the clause requires no
    warning, and the model gives one. -/
def plainUrl (same : Same) (tag : Str) (st : ElSt) (a : Str × Val) : Bool :=
  !keepsServerValue tag a.1 || same a.1 (srvText st a) a.2.text == decide (srvText st a = a.2.text)

/-- An attribute whose server value is kept (attr.runtime.hydration-src) and whose text differs from the client value. -/
def srcDiffers (tag : Str) (st : ElSt) (a : Str × Val) : Bool :=
  keepsServerValue tag a.1 && decide ((attrLookup a.1 st.attrs).getD [] ≠ a.2.text)

theorem lookup_applyOne {tag : Str} {sp dev : Bool} (x : ElSt × List Pkg18SsrHydration05.Warn) (a : Str × Val) {k : Str}
    (hk : keepsServerValue tag k = true) : attrLookup k (applyOne true dev tag sp x a).1.attrs = attrLookup k x.1.attrs := by
  by_cases h : a.1 = k
  · subst h; rw [applyOne_keep dev tag sp x a hk]
  · have := applyOne_other true dev tag sp x a k h
    unfold shown at this
    simpa [keeps_ne hk] using this

theorem foldl_count (dev : Bool) (tag : Str) (sp : Bool) (st : ElSt) : ∀ (l : List (Str × Val)) (x : ElSt × List Pkg18SsrHydration05.Warn),
    (∀ k, keepsServerValue tag k = true → attrLookup k x.1.attrs = attrLookup k st.attrs) →
    (l.foldl (applyOne true dev tag sp) x).2 =
      x.2 ++ if dev then List.replicate (l.filter (srcDiffers tag st)).length .attributeChanged else []
  | [], x, _ => by simp
  | a :: l, x, h => by
    simp only [List.foldl_cons]
    rw [foldl_count dev tag sp st l _ (fun k hk => by rw [lookup_applyOne x a hk]; exact h k hk), applyOne_warn]
    by_cases hk : keepsServerValue tag a.1 = true
    · rw [h _ hk]
      cases dev
      · simp
      · by_cases he : (attrLookup a.1 st.attrs).getD [] = a.2.text <;>
          simp [srcDiffers, hk, he, List.replicate_succ]
    · cases dev <;> simp [srcDiffers, hk]

/-- The warnings of one claimed element: one for each attribute of attr.runtime.hydration-src with another value. -/
theorem applyAll_count (dev : Bool) (ρ : Env) (tag : Str) (as : List Attr) (st : ElSt) :
    (applyAll true dev ρ tag as st).2 =
      if dev then List.replicate ((entries true ρ as).filter (srcDiffers tag st)).length .attributeChanged else [] := by
  have := foldl_count dev tag (hasSpread as) st (entries true ρ as) (st, []) (fun _ _ => rfl)
  unfold applyAll
  simp only [List.nil_append] at this
  split <;> exact this

mutual
/-- The differences between a node of the server and the node of the client that claims it, which hydration keeps
    and which the clauses require it to report (attr.runtime.hydration-src-warning, html-tag.hydrate.warning), with
    the code of the warning: for each attribute of attr.runtime.hydration-src and each `{@html}` tag, in the content
    that both sides render. -/
def diffs (same : Same) (ρ : Env) : IT → IT → List String
  | .el _ tag st as _ ks, .el _ _ _ _ _ ks' =>
    List.replicate ((entries true ρ as).filter (UrlDiffers same tag st)).length "hydration_attribute_changed" ++ diffsL same ρ ks ks'
  | .html _ v, .html _ v' => when (decide (v ≠ v' ∧ v' ≠ [])) "hydration_html_changed"
  | .ifb b ks, .ifb b' ks' => if b = b' then diffsL same ρ ks ks' else []
  | .comp _ _ _ ks, .comp _ _ _ ks' => diffsL same ρ ks ks'
  | _, _ => []

/-- `diffs` of the nodes of two lists, in order. -/
def diffsL (same : Same) (ρ : Env) : List IT → List IT → List String
  | s :: ss, c :: cs => diffs same ρ s c ++ diffsL same ρ ss cs
  | _, _ => []
end

mutual
/-- The cases that the model of hydration covers: no `{@html}` tag is empty on the client and not on the server (what
    hydration does then is implementation-defined, sec-html-tag-hydration), and no attribute has two spellings of one URL. -/
def ordinary (same : Same) (ρ : Env) : IT → IT → Bool
  | .el _ tag st as _ ks, .el _ _ _ _ _ ks' => (entries true ρ as).all (plainUrl same tag st) && ordinaryL same ρ ks ks'
  | .html _ v, .html _ v' => !v'.isEmpty || v.isEmpty
  | .ifb b ks, .ifb b' ks' => b != b' || ordinaryL same ρ ks ks'
  | .comp _ _ _ ks, .comp _ _ _ ks' => ordinaryL same ρ ks ks'
  | _, _ => true

/-- `ordinary` of the nodes of two lists, in order. -/
def ordinaryL (same : Same) (ρ : Env) : List IT → List IT → Bool
  | s :: ss, c :: cs => ordinary same ρ s c && ordinaryL same ρ ss cs
  | _, _ => true
end

theorem differs_iff {same : Same} {tag : Str} {st : ElSt} {a : Str × Val} (h : plainUrl same tag st a = true) :
    srcDiffers tag st a = UrlDiffers same tag st a := by
  unfold plainUrl at h
  unfold srcDiffers UrlDiffers
  cases hk : keepsServerValue tag a.1 with
  | false => simp
  | true =>
    rw [hk] at h
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h
    rw [h]
    by_cases e : srvText st a = a.2.text <;> simp_all [srvText]

theorem html_emits {v v' : Str} (h : (!v'.isEmpty || v.isEmpty) = true) : (v ≠ v') ↔ (v ≠ v' ∧ v' ≠ []) := by
  constructor
  · intro hn
    refine ⟨hn, fun e => hn ?_⟩
    subst e
    simpa using h
  · exact And.left

theorem hydL_diffs {same : Same} {ρ : Env} {dev : Bool} {ss cs : List IT} {w : List Pkg18SsrHydration05.Warn}
    (h : HydL ρ dev dev ss cs w) (ho : ordinaryL same ρ ss cs = true) : w.map hydCode = if dev then diffsL same ρ ss cs else [] := by
  induction h with
  | nil => simp [diffsL]
  | text i j d ps _ _ ih => rw [ih (by simpa [ordinaryL, ordinary] using ho)]; simp [diffsL, diffs]
  | el i tag st as use _ _ ihk ih =>
    simp only [ordinaryL, ordinary, Bool.and_eq_true] at ho
    have hf : (entries true ρ as).filter (srcDiffers tag st) = (entries true ρ as).filter (UrlDiffers same tag st) :=
      List.filter_congr fun a ha => differs_iff (List.all_eq_true.mp ho.1.1 a ha)
    rw [List.map_append, List.map_append, ihk ho.1.2, ih ho.2, applyAll_count, hf]
    cases dev <;> simp [diffsL, diffs, hydCode]
  | html c v v' _ ih =>
    simp only [ordinaryL, ordinary, Bool.and_eq_true] at ho
    rw [List.map_append, ih ho.2]
    have he := html_emits ho.1
    by_cases h : v ≠ v'
    · have h2 := he.mp h
      cases dev <;> simp [diffsL, diffs, when, h, h2.2, hydCode]
    · have h2 := fun x => h (he.mpr x)
      cases dev <;> simp_all [diffsL, diffs, when]
  | same b _ _ ihk ih =>
    simp only [ordinaryL, ordinary, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at ho
    rw [List.map_append, ihk ho.1, ih ho.2]; cases dev <;> simp [diffsL, diffs]
  | diff b b' ne _ ih =>
    simp only [ordinaryL, Bool.and_eq_true] at ho
    rw [ih ho.2]; simp [diffsL, diffs, ne]
  | comp name uid effs _ _ ihk ih =>
    simp only [ordinaryL, ordinary, Bool.and_eq_true] at ho
    rw [List.map_append, ihk ho.1, ih ho.2]; cases dev <;> simp [diffsL, diffs]

/-- **The warnings of a hydration that succeeds**: `hydrate` over the output of the same component, with any values
    `σ` on the server and `ρ` on the client, emits in development mode one warning for each difference of `diffs`,
    and none in production mode. -/
theorem hydrate_new (same : Same) (σ ρ : Env) (dev : Bool) (pre : Str) (r : Root) (s0 s : S) (D : List DN)
    (hw : wfL r.body = true) (hD : Holds dev (render σ pre r s0).2 D) :
    ∃ x, hydrate ρ dev r D s = some x ∧ (ordinary same ρ (render σ pre r s0).2 x.root = true →
      (x.s.warns.drop s.warns.length).map hydCode = if dev then diffs same ρ (render σ pre r s0).2 x.root else []) := by
  obtain ⟨x, w, h, h2, h3⟩ := hydrate_srv σ ρ dev dev pre r s0 s D hw hD
  refine ⟨x, h, fun ho => ?_⟩
  rw [h2, List.drop_left, hydL_diffs (same := same) h3 (by simpa [ordinaryL] using ho)]
  cases dev <;> simp [diffsL]

/-! ### One attribute and one tag, over any nodes of the document

  The two operations are steps of every hydration, also of one that fails later. -/

/-- The warnings of applying the attribute `a` to a claimed element whose state is `st`. -/
def attrNew (dev : Bool) (tag : Str) (sp : Bool) (st : ElSt) (a : Str × Val) : List String :=
  (applyOne true dev tag sp (st, []) a).2.map hydCode

/-- **hydration_attribute_changed**: one warning exactly in development mode, when the server value is kept and differs from
    the client value as a URL. -/
theorem attr_new (same : Same) (dev : Bool) (tag : Str) (sp : Bool) (st : ElSt) (a : Str × Val) (hp : plainUrl same tag st a = true) :
    attrNew dev tag sp st a = when (dev && UrlDiffers same tag st a) "hydration_attribute_changed" := by
  unfold attrNew
  rw [applyOne_warn, ← differs_iff hp]
  by_cases hk : keepsServerValue tag a.1 = true
  · by_cases he : (attrLookup a.1 st.attrs).getD [] = a.2.text <;> cases dev <;> simp [srcDiffers, hk, he, when, hydCode]
  · cases dev <;> simp [srcDiffers, hk, when]

/-- The warnings of an `{@html}` tag at the cursor `ns`. -/
def htmlNew (ρ : Env) (dev : Bool) (u : Option Str) (e : Ex) (ns : List DN) (s : S) : List String :=
  ((inst ρ dev u (.html e) (some ns) s).1.warns.drop s.warns.length).map hydCode

/-- **hydration_html_changed**: when the tag claims the content that the server rendered for the value `v`, recorded in
    development mode, one warning exactly in development mode, when the client value differs and is not empty. -/
theorem html_new (ρ : Env) (dev : Bool) (u : Option Str) (e : Ex) {ns rest : List DN} {c v : Str} (s : S)
    (hc : claimHtml ns = some (c, if dev then some v else none, rest))
    (hi : (!(((e.res u).eval ρ).text).isEmpty || v.isEmpty) = true) :
    htmlNew ρ dev u e ns s =
      when (dev && decide (v ≠ ((e.res u).eval ρ).text ∧ ((e.res u).eval ρ).text ≠ [])) "hydration_html_changed" := by
  unfold htmlNew inst
  simp only [hc]
  have he := html_emits hi
  cases dev with
  | false => simp [when]
  | true =>
    by_cases h : v ≠ ((e.res u).eval ρ).text
    · have h2 := he.mp h
      simp [when, h, h2.2, hydCode]
    · have h2 := fun x => h (he.mpr x)
      simp_all [when]

end hydration

/-! ## `hydration_mismatch` -/

section mismatch
open SvelteSSR SvelteSSR.Pkg18SsrHydration04

/-- The hydration of the target fails because of a hydration mismatch (sec-hydration-mismatch). -/
def Mismatches (dev : Bool) (intro : Option Bool) (p : Nat) (a : List Tm) (st : Pkg18SsrHydration04.St) : Prop :=
  ∃ S, findStart (children st p) = some S ∧ (hydrateRoot (modeOf dev intro) p a S st).2 = .error .mismatch

/-- `hydrate` emits `hydration_mismatch` once when the hydration fails because of a mismatch, in both modes, and
    otherwise not; its other warnings are `hydration_html_changed`, in development mode. -/
theorem mismatch_new (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List Tm) (st : Pkg18SsrHydration04.St) (hg : Good st) (hp : p < st.len) :
    ∃ w, Html dev w ∧
      (Mismatches dev intro p a st →
        (Pkg18SsrHydration04.hydrate dev intro rec p a b st).1.warns.drop st.warns.length = w ++ ["hydration_mismatch"]) ∧
      (¬ Mismatches dev intro p a st →
        (Pkg18SsrHydration04.hydrate dev intro rec p a b st).1.warns.drop st.warns.length = w) := by
  by_cases h : Mismatches dev intro p a st
  · obtain ⟨S, hS, hr⟩ := h
    obtain ⟨_, w, _, h1, _, h2⟩ := mismatch_warning dev intro rec p a b st hg hp S hS hr
    refine ⟨w, h1, fun _ => ?_, fun hn => absurd ⟨S, hS, hr⟩ hn⟩
    rw [h2, List.append_assoc, List.drop_left]
  · obtain ⟨w, h1, h2⟩ := no_mismatch_warning dev intro rec p a b st hg hp fun S hS hr => h ⟨S, hS, hr⟩
    exact ⟨w, h1, fun hn => absurd hn h, fun _ => by rw [h2, List.drop_left]⟩

end mismatch

/-! ## `transition_slide_display` -/

section slide
open SvelteRender.Pkg21StdlibMotion03 SvelteRender.Pkg21StdlibMotion04

/-- What a step of a program adds to the warnings. -/
def slideNew (J : Js) (dev : Bool) (r : Rt) (e : Ev) : List String := (step J dev r e).emitted.drop r.emitted.length

/-- A call of `slide` for a node whose `display` the clause names, while no call since the last microtask
    checkpoint has given the warning (lib.transition.slide.warning, lib.transition.slide.warning-once). -/
def SlideCase (r : Rt) (e : Ev) : Prop := r.flag = false ∧ ∃ W n a, e = .call W "slide" n a ∧ a ≠ .null ∧ Warns W n

theorem slide_new (J : Js) (dev : Bool) (r : Rt) (e : Ev) :
    (dev = true ∧ SlideCase r e → slideNew J dev r e = ["transition_slide_display"]) ∧
      (¬ (dev = true ∧ SlideCase r e) → slideNew J dev r e = []) := by
  unfold slideNew SlideCase
  rw [← emits_iff J dev r e]
  constructor
  · intro h; unfold Emits at h; rw [h, List.drop_left]
  · intro h
    have := (emits_or_silent J dev r e).resolve_left h
    unfold Silent at this
    rw [this, List.drop_length]

end slide

/-! ## `lifecycle_double_unmount` -/

section unmount
open SvelteRender.Comp

/-- A call of `mount` or `hydrate` that returns the exports `x`, or a call of `unmount` with `x`. -/
inductive RootOp where
  | mount (x : Nat)
  | unmount (x : Nat)
deriving Repr, DecidableEq

/-- The mounted roots after a call (sec-mount, sec-unmount). -/
def rootStep (m : List Nat) : RootOp → List Nat
  | .mount x => x :: m
  | .unmount x => (unmountReg m x).1

/-- The mounted roots after a list of calls. -/
def roots (l : List RootOp) : List Nat := l.foldl rootStep []

/-- The warnings of `unmount(x)` after the calls `l`: the check is made in development mode. -/
def unmountNew (dev : Bool) (l : List RootOp) (x : Nat) : List String :=
  when (dev && (unmountReg (roots l) x).2.warned) "lifecycle_double_unmount"

/-- `x` is the exports of a currently mounted root: it was mounted, and not unmounted since. -/
def Mounted (x : Nat) (l : List RootOp) : Prop := ∃ l1 l2, l = l1 ++ .mount x :: l2 ∧ .unmount x ∉ l2

theorem mounted_iff (x : Nat) : ∀ l : List RootOp, x ∈ roots l ↔ Mounted x l := by
  intro l
  suffices h : ∀ (l : List RootOp) (m : List Nat),
      x ∈ l.foldl rootStep m ↔ Mounted x l ∨ (x ∈ m ∧ .unmount x ∉ l) by
    rw [roots, h l []]; simp
  intro l
  induction l with
  | nil => intro m; simp [Mounted]
  | cons o l ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hc : Mounted x (o :: l) ↔ Mounted x l ∨ (o = .mount x ∧ .unmount x ∉ l) := by
      constructor
      · rintro ⟨l1, l2, e, h⟩
        cases l1 with
        | nil => simp only [List.nil_append, List.cons.injEq] at e; exact .inr ⟨e.1, e.2 ▸ h⟩
        | cons a l1 => simp only [List.cons_append, List.cons.injEq] at e; exact .inl ⟨l1, l2, e.2, h⟩
      · rintro (⟨l1, l2, e, h⟩ | ⟨e, h⟩)
        · exact ⟨o :: l1, l2, by rw [e]; rfl, h⟩
        · exact ⟨[], l, by rw [e]; rfl, h⟩
    rw [hc]
    cases o with
    | mount y =>
      by_cases hy : x = y
      · subst hy; simp only [rootStep, List.mem_cons, true_or, true_and, reduceCtorEq, false_or]
        exact ⟨.inl, fun h => h.elim id fun h => .inr h.2⟩
      · simp [rootStep, hy, Ne.symm hy]
    | unmount y =>
      have hm : x ∈ (unmountReg m y).1 ↔ x ∈ m ∧ x ≠ y := by
        unfold unmountReg
        split
        · simp
        · rename_i hn
          exact ⟨fun h => ⟨h, fun e => hn (e ▸ h)⟩, fun h => h.1⟩
      simp only [rootStep, hm, List.mem_cons, RootOp.unmount.injEq, not_or, reduceCtorEq, false_and, or_false]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
        · exact .inl h
        · exact .inr ⟨h1, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inl h
        · exact .inr ⟨⟨h1, h2⟩, h3⟩

/-- **lifecycle_double_unmount**: after any calls, `unmount(x)` warns exactly in development mode when `x` is not
    the exports of a currently mounted root. -/
theorem unmount_new (dev : Bool) (l : List RootOp) (x : Nat) :
    (dev = true ∧ ¬ Mounted x l → unmountNew dev l x = ["lifecycle_double_unmount"]) ∧
      (¬ (dev = true ∧ ¬ Mounted x l) → unmountNew dev l x = []) := by
  rw [← mounted_iff]
  unfold unmountNew unmountReg
  cases dev <;> by_cases h : x ∈ roots l <;> simp [h, when]

end unmount

/-! ## `svelte_boundary_reset_noop` -/

section reset
open SvelteRender.Comp

/-- The code of an observable step of a boundary, for the step that is a warning. -/
def resetCode {V : Type} : BEv V → Option String
  | .warnNoop => some "svelte_boundary_reset_noop"
  | _ => none

/-- The boundary after calls of its reset functions, after the `onerror` calls that received them. -/
def afterResets (b : BRec) (l : List Nat) : BRec := l.foldl (fun b n => (bReset (V := Unit) b n).1) b

/-- The warnings of a call of the reset function `n` after the calls `l`. -/
def resetNew (b : BRec) (l : List Nat) (n : Nat) : List String :=
  (bReset (V := Unit) (afterResets b l) n).2.filterMap resetCode

theorem afterResets_eq : ∀ (l : List Nat) (b : BRec), (afterResets b l).destroyed = b.destroyed ∧
    (b.destroyed = false → ∀ n, n ∈ (afterResets b l).called ↔ n ∈ b.called ∨ n ∈ l)
  | [], b => by simp [afterResets]
  | m :: l, b => by
    obtain ⟨h1, h2⟩ := afterResets_eq l (bReset (V := Unit) b m).1
    have hd : (bReset (V := Unit) b m).1.destroyed = b.destroyed := by unfold bReset; split <;> (try split) <;> rfl
    refine ⟨h1.trans hd, fun h n => ?_⟩
    have := h2 (hd.trans h) n
    unfold afterResets at this ⊢
    rw [List.foldl_cons, this]
    unfold bReset
    simp only [h, Bool.false_eq_true, ite_false]
    split
    · rename_i hm
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hm
        · exact .inr h
    · simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h

/-- **svelte_boundary_reset_noop**, in both modes (the function has no mode): a call of a reset function warns
    exactly when the same function has been called before, while the boundary exists. -/
theorem reset_new (b : BRec) (hb : b.called = []) (l : List Nat) (n : Nat) :
    resetNew b l n = when (!b.destroyed && l.contains n) "svelte_boundary_reset_noop" := by
  obtain ⟨h1, h2⟩ := afterResets_eq l b
  unfold resetNew bReset
  rw [h1]
  cases hd : b.destroyed with
  | true => simp [when]
  | false =>
    have := h2 hd n
    rw [hb] at this
    by_cases hn : n ∈ l <;> simp [this, hn, when, resetCode]

end reset

/-! ## `invalid_raw_snippet_render` -/

section raw
open SvelteSSR

/-- `String.prototype.trim`: ECMAScript white space and line terminators are removed at both ends. -/
def trim (s : Str) : Str :=
  ((s.dropWhile fun c => SvelteSyntax.isWs c.toNat).reverse.dropWhile fun c => SvelteSyntax.isWs c.toNat).reverse

/-- Whether a node is an element. -/
def isElement {L : Type} : DNode L → Bool
  | .element .. => true
  | _ => false

/-- Step 4 of sec-createrawsnippet, when the snippet is not hydrated: the node that is inserted, and the warnings. -/
def rawInsert (dev : Bool) (html : Str) : Option (DNode Unit) × List String :=
  match parseHtml (trim html) with
  | [] => (none, when dev "invalid_raw_snippet_render")
  | n :: rest => (some n, when (dev && (!rest.isEmpty || !isElement n)) "invalid_raw_snippet_render")

/-- The trimmed HTML consists of exactly one element (snippet.raw.single-element). -/
def SingleElement (html : Str) : Prop :=
  ∃ ns name attrs ls kids, parseHtml (L := Unit) (trim html) = [.element ns name attrs ls kids]

theorem raw_new (dev : Bool) (html : Str) :
    (dev = true ∧ ¬ SingleElement html → (rawInsert dev html).2 = ["invalid_raw_snippet_render"]) ∧
      (¬ (dev = true ∧ ¬ SingleElement html) → (rawInsert dev html).2 = []) := by
  unfold rawInsert SingleElement
  cases dev with
  | false => split <;> simp [when]
  | true =>
    cases h : parseHtml (L := Unit) (trim html) with
    | nil => simp [when]
    | cons n rest =>
      cases rest with
      | cons a l => simp [when]
      | nil => cases n <;> simp [when, isElement]

end raw

/-! ## `hydratable` on the client -/

section hydratable
open SvelteSSR.Hydratable

/-- The warnings of `hydratable(key, fn)` on the client (sec-hydratable-client), which come before the call of `fn`: so
    they do not depend on what `fn` does. -/
def hydratableWarns {S : Type} (dev hydrating : Bool) (transferred : List (String × S)) (key : String) : List String :=
  if hydrating then
    match transferred.lookup key with
    | some _ => []
    | none => when (!dev) "hydratable_missing_but_expected"
  else []

/-- They are the warnings of `hydratableCli`, whose outcome records them when the call returns. -/
theorem hydratableCli_warns {V S X : Type} (Z : Ser V S) (dev hydrating : Bool) (transferred : List (String × S)) (key : String)
    (fn : Except X V) {v : V} {called : Bool} {ws : List String}
    (h : hydratableCli Z dev hydrating transferred key fn = .ok v called ws) : ws = hydratableWarns dev hydrating transferred key := by
  unfold hydratableCli at h
  unfold hydratableWarns
  generalize transferred.lookup key = o at h ⊢
  cases dev <;> cases hydrating <;> cases o <;> cases fn <;> simp at h
  all_goals (obtain ⟨_, _, rfl⟩ := h; rfl)

end hydratable

/-! ## `dynamic_void_element_content` -/

section voidEl
open SvelteSSR

/-- Step c of the instantiation of a `svelte:element` (sec-svelte-element), on the client and on the server: `tag` is
    the initial value of the tag expression as a String, and `content` the nodes in the element. -/
def voidCheck {T : Type} (dev : Bool) (tag : Str) (content : List T) : List String :=
  match content with
  | [] => []
  | _ :: _ => if dev && !tag.isEmpty && isVoid tag then ["dynamic_void_element_content"] else []

theorem void_new {T : Type} (dev : Bool) (tag : Str) (content : List T) :
    voidCheck dev tag content = when (dev && (decide (tag ∈ voidNames) && !content.isEmpty)) "dynamic_void_element_content" := by
  have ht : ∀ t ∈ voidNames, t.isEmpty = false := by decide
  have hv : isVoid tag = decide (tag ∈ voidNames) := by unfold isVoid; rw [Bool.eq_iff_iff]; simp
  unfold voidCheck
  rw [hv]
  by_cases h : tag ∈ voidNames
  · cases content <;> cases dev <;> simp [when, h, ht tag h]
  · cases content <;> cases dev <;> simp [when, h]

end voidEl

end SvelteStatic.Pkg00Front09
