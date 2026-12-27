/-
  Annex D.7 (SvelteSSR), work package 00-front-15: examples that satisfy the hypotheses of the theorems on
  conformance.profile.ssr (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg00Front15Parse
import SvelteSSR.Pkg00Front15Total
import SvelteSSR.Pkg11Bindings04Command

namespace SvelteSSR.Pkg00Front15.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR

set_option autoImplicit false

/-- Conversions that always end with a value. -/
def exConv : Pkg11Bindings04.BCtx TV := { Pkg11Bindings04.Cmd.host [] with
  text := fun v => match v with
    | .str s => .ok s
    | _ => .ok ""
  classOf := fun _ _ => .ok none
  props := fun _ => .ok []
  includesOther := fun _ _ => .ok false }

/-- A host whose store counts the evaluations: the expression `boom` throws, any other one has its text as value. -/
def exHost : Host TV Nat where
  S := exConv
  ev _ e := fun s => if e.text == "boom" then (.error (.js (.str "boom")), s + 1) else (.ok (.str e.text), s + 1)
  call _ _ := pure .undef
  pat _ _ _ := pure []
  params _ _ _ := pure []
  list _ := pure []
  decl _ _ := pure []
  snip sid _ _ := .host sid
  snip? v := match v with
    | .host 0 => some (0, 0, [])
    | _ => none
  raw? _ := none
  comp? _ := none
  slotOf _ _ := none
  obj := .obj
  code := .str
  notFn v := v
  ignore _ := pure ()
  log _ := pure ()
  transform := some pure
  script _ _ _ := pure []
  finals _ _ := pure []
  assign _ _ _ := pure ()
  plain h := h

def js (s : String) : Js := { (default : Js) with text := s }

/-- `<svelte:boundary>{boom}{#snippet failed()}failed{/snippet}</svelte:boundary>`, and `{boom}`. -/
def exProg : Prog where
  comps := [⟨[.boundary .none (.snip 0) [.text [.expr (js "boom")]]], none⟩, ⟨[.text [.expr (js "boom")]], none⟩]
  snips := [⟨none, [.text [.text "failed"]], []⟩]

def exStart : Start0 TV Nat Unit := { init := 0, callbacks := fun _ => [none], table := fun _ => (), started := fun s => s > 5 }

def exHydr : Api.Hydr Unit := { serialize := fun _ => .ok none, hash := id }

/-- The document specifies an output for the first component: that of the `failed` snippet. -/
theorem ex_output : ∃ w, Renders exProg exHost 0 0 [] (.ok { nodes := [.text "failed".toList] }) w ∧ w.st = 1 := by
  refine ⟨_, Spec.inst (d := ⟨[.boundary .none (.snip 0) [.text [.expr (js "boom")]]], none⟩) rfl rfl
    (.tmpl (.frag rfl (.cons (.failed (fv := some (.host 0)) (pv := none) rfl rfl
      (.frag rfl (.cons_throw (.text_throw rfl))) (g := .host 0) (tr := pure) rfl rfl
      (.call (sid := 0) (own := 0) (clo := []) (d := ⟨none, [.text [.text "failed"]], []⟩) rfl rfl rfl
        (.frag rfl (.cons (.text (t := "failed") rfl) .nil)))) .nil)) (by simp [World.fresh, World.put, World.enter])) rfl, ?_⟩
  rfl

/-- The second component throws. -/
theorem ex_throw : ∃ w, Renders exProg exHost 0 1 [] (.throw (.str "boom")) w ∧ w.st = 1 :=
  ⟨_, Spec.inst_throw (d := ⟨[.text [.expr (js "boom")]], none⟩) rfl rfl
    (.tmpl_throw (.frag rfl (.cons_throw (.text_throw rfl)))), rfl⟩

theorem exMarkers : SvelteSSR.Cmd.modelMarkers.Spec := SvelteSSR.Cmd.modelMarkers_ok.spec

/-- `render_total` applies: from some bound on, `render` gives the specified output, read and awaited. -/
example (mo : Api.Mode) : ∃ N, ∀ fuel, N ≤ fuel → ∃ obj res w,
    render exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) exStart exHydr fuel 0 [] {} = .ok obj ∧ at_ obj mo = .ok res ∧
      Is exProg { nodes := [.text "failed".toList] } (w : World Nat) none res := by
  obtain ⟨w, h, hw⟩ := ex_output
  obtain ⟨N, hN⟩ := render_total exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) exStart exHydr exMarkers 0 [] {} mo
    (sc := none) (by simp) rfl h (by simp [exStart]) (fun _ => by rw [hw]; rfl) (by cases mo <;> rfl)
  exact ⟨N, fun fuel hf => by
    obtain ⟨obj, res, h1, h2, h3⟩ := hN fuel hf
    exact ⟨obj, res, w, h1, h2, h3⟩⟩

/-- `render_throws` applies to the second component. -/
example (mo : Api.Mode) : ∃ N, ∀ fuel, N ≤ fuel → ∃ obj,
    render exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) exStart exHydr fuel 1 [] {} = .ok obj ∧
      at_ obj mo = .error (.user (.js (.str "boom"))) := by
  obtain ⟨w, h, hw⟩ := ex_throw
  exact render_throws exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) exStart exHydr exMarkers 1 [] {} mo (by simp) rfl
    (fun _ => by rw [hw]; rfl) h

/-- `render_await_invalid` applies when the store says that asynchronous work was started. -/
example : ∃ N, ∀ fuel, N ≤ fuel → ∃ obj, render exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost)
    { exStart with started := fun s => s == 1 } exHydr fuel 0 [] {} = .ok obj ∧
      obj.sync = .error (.svelte "await_invalid") := by
  obtain ⟨w, h, hw⟩ := ex_output
  exact render_await_invalid exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) { exStart with started := fun s => s == 1 }
    exHydr exMarkers 0 [] {} (by simp) rfl h (by rw [hw]; rfl)

/-- The host satisfies the hypothesis of `render_outcome`. -/
theorem exTotal : exHost.Total exProg where
  convs := ⟨fun v => by cases v <;> exact fine_ok _, fun _ _ => fine_ok _, fun _ => fine_ok _, fun _ _ => fine_ok _⟩
  ev sc e s := by
    show Fine (if e.text == "boom" then _ else _ : Except (Err TV) TV × Nat).1
    split
    · intro t h; cases h
    · exact fine_ok _
  call _ _ := ran_pure _
  pat _ _ _ := ran_pure _
  params _ _ _ := ran_pure _
  list _ := ran_pure _
  decl _ _ := ran_pure _
  snip v sid own sc h := by
    simp only [exHost] at h
    split at h
    · cases h; decide
    · cases h
  raw _ _ _ h := nomatch h
  comp _ _ h := nomatch h
  ignore _ := ran_pure _
  log _ := ran_pure _
  transform f v h := by cases h; exact ran_pure _
  script _ _ _ := ran_pure _
  finals _ _ := ran_pure _
  assign _ _ _ := ran_pure _

/-- `render_outcome` applies. -/
example (mo : Api.Mode) : (∃ r w, Renders exProg exHost 0 0 [] r (w : World Nat)) ∨
    ∀ fuel, (content exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) exStart fuel 0 [] mo).1 =
      some (.model "too many nested steps") :=
  render_outcome exProg SvelteSSR.Cmd.modelMarkers (fun _ => exHost) exStart exMarkers mo exTotal (by decide) []

/-- The hypotheses of `Is.parse_body` and `Is.parse_head` hold of nodes with adjacent texts, elements and a title. -/
example : readL .html [.text "a".toList, .text "b".toList, .element .html "div".toList [] [] [.text "c".toList]] = true ∧
    (titleN (some "a".toList)).all readT = true := ⟨by decide, by decide⟩

/-- A marker between two texts does not count, and the texts are joined when it is removed. -/
example : Marks [.text "a".toList, .text "b".toList] [.text "a".toList, .comment "]".toList, .text "b".toList] ∧
    clean [.text "a".toList, .comment "]".toList, .text "b".toList] = [.text "ab".toList] :=
  ⟨.same _ (.extra _ (by decide) (.same _ .nil)), rfl⟩

/-- A comment in the content of a `textarea` is text for the parser, so it is not an addition that `Marks` allows. -/
example : ¬ Marks [.element .html "textarea".toList [] [] []] [.element .html "textarea".toList [] [] [.comment "[".toList]] := by
  intro h
  cases h with
  | elem _ _ _ _ hn => exact absurd hn (by decide)

/-- A comment that ends before the end of its data is not such an addition. -/
example : ¬ Marks [] [.comment "--><b>".toList] := by
  intro h
  cases h with
  | extra _ hd => exact absurd hd (by decide)

end SvelteSSR.Pkg00Front15.Examples
