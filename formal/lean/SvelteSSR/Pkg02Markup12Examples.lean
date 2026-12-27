/-
  Annex D.7 (SvelteSSR), package 02-markup-12: programs that satisfy the hypotheses of the theorems of
  `SvelteSSR.Pkg02Markup12`, checked by the kernel.
-/
import SvelteSSR.Pkg02Markup12
import SvelteSSR.Exe
import SvelteRender.Pkg02Markup12Examples

namespace SvelteSSR.Pkg02Markup12.Examples

open SvelteCore SvelteRender SvelteSSR SvelteRender.Pkg02Markup12.Examples
open SvelteRender.Pkg02Markup08.Examples (C tx ex el)

def S : SCtx String :=
  { toRCtx := C, isThenable := fun _ => false, boolOf? := fun _ => none, transformError := none, noop := "noop" }

theorem lawful : S.Lawful where
  text_string _ _ h := by cases h; rfl
  string_ofString _ := rfl
  nullish_ofString _ := rfl

/-- A component with white space at the edges, between elements, next to an expression tag and in a `pre` element. -/
def tmpl : List Node :=
  [tx "\n ", b, tx "\n", b, tx " a  c ", ex "x", tx " \n", .element (e "pre" [ex "x", tx " ", b, tx "\n"]), tx " "]

def sc : Scope String := [("x", .val "\nv")]

/-- The hypotheses of `hydrates`, as one Boolean. -/
def hyps : Bool :=
  match (prog {} tmpl).comps with
  | [(_, d)] => tadmList d.body && progAdmB (prog {} tmpl) &&
      (match mount (prog {} tmpl) S.srv 0 9 [] sc d.body with
        | .ok is => Inst.healthyL is && Inst.tsepL Cmd.modelMarkers is &&
          wfList .html (rootOut Cmd.modelMarkers .root (dStripL (srvOfL Cmd.modelMarkers is : List (DNode (Lis String)))))
        | .error _ => false)
  | _ => false

theorem hyps_ok : hyps = true := by decide +kernel

/-- **The hypotheses of `hydrates` hold together.** -/
example : ∃ d is, SvelteRender.Pkg02Markup12.progCo {} (fun _ => none) (one tmpl) = .ok (prog {} tmpl) ∧
    ("Main", d) ∈ (prog {} tmpl).comps ∧ S.Lawful ∧ progAdm (prog {} tmpl) ∧ Cmd.modelMarkers.OK ∧
    mount (prog {} tmpl) S.srv 0 9 [] sc d.body = .ok is ∧ tadmList d.body = true ∧ Inst.healthyL is = true ∧
    Inst.tsepL Cmd.modelMarkers is = true ∧
    wfList .html (rootOut Cmd.modelMarkers .root (dStripL (srvOfL Cmd.modelMarkers is : List (DNode (Lis String))))) = true := by
  have hp := prog_ok (co := {}) (tmpl := tmpl) (by decide +kernel)
  obtain ⟨n, d, hc⟩ : ∃ n d, (prog {} tmpl).comps = [(n, d)] := by
    have h := hyps_ok
    unfold hyps at h
    split at h
    · next n d e => exact ⟨n, d, e⟩
    · cases h
  have hn : n = "Main" := by
    have : (prog {} tmpl).comps.map (·.1) = ["Main"] := by decide +kernel
    rw [hc] at this; simpa using this
  subst hn
  have h := hyps_ok
  unfold hyps at h
  rw [hc] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · next is e =>
    simp only [Bool.and_eq_true] at h3
    exact ⟨d, is, hp, by rw [hc]; exact List.mem_cons_self .., lawful, progAdmB_sound _ h2, Cmd.modelMarkers_ok, e, h1,
      h3.1.1, h3.1.2, h3.2⟩
  · cases h3

/-- The server output of a component, without the hydration markers. -/
def server (tmpl : List Node) : Option Str :=
  match (prog {} tmpl).comp "Main" with
  | none => none
  | some d => match ssrTree (L := Unit) (prog {} tmpl) S Cmd.modelMarkers 9 sc d.body with
    | .ok (body, _) => some (serList (stripList body))
    | .error _ => none

/-- **The server output of the examples**: the client's texts, and the line feed of a value twice (`pre_value_server`). -/
example : server tmpl = some "<b>k</b> <b>k</b> a  c \nv <pre>\n\nv <b>k</b>\n</pre>".toList := by decide +kernel

end SvelteSSR.Pkg02Markup12.Examples
