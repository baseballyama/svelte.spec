/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": the hypotheses of the theorems are satisfiable, and
  the case distinctions have both sides.

  The `example`s are checked by the kernel, with `S`, the host of the subcommand whose expressions all have
  the value `{ fooBar: "v", title: "t" }`. The `#guard`s are evaluated at build time with the host of the
  subcommand.
-/
import SvelteSSR.Pkg19CustomElements08Command

namespace SvelteSSR.Pkg19CustomElements08.Ex

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Pkg19CustomElements08
open SvelteElements.CE.Full (DataAct)
open SvelteSSR.Pkg11Bindings04.Cmd (js)
open SvelteLegacy (renderSlot)

/-! ## Spread attributes on the server -/

/-- The host of the subcommand, whose expressions have the value `{ fooBar: "v", title: "t" }`; ToString of a
    String is written so that the kernel can evaluate it. -/
def S : XCtx TV :=
  { Cmd.host with
    eval := fun _ _ => pure (.obj [("fooBar", .str "v"), ("title", .str "t")])
    text := fun v => match v with
      | .str s => pure s
      | v => Cmd.host.text v
    data := { Cmd.host.data with
              toStr := fun v => match v with
                | .str s => s
                | v => Cmd.host.data.toStr v } }

/-- `is="x-a" {...o} id`: a custom element whatever the name. -/
def items : List Item := [.plain (.attr "is" (.text "x-a")), .spread (js "o"), .plain (.attr "id" .bool)]

/-- The hypotheses of `server_spread` and its cases that do not concern the kind of the element. -/
theorem hyps (ns : Ns) (sc : Scope TV) : S.eval sc (js "o") = .ok (.obj [("fooBar", .str "v"), ("title", .str "t")]) ∧
    S.props (.obj [("fooBar", .str "v"), ("title", .str "t")]) = .ok ([] ++ ("fooBar", .str "v") :: [("title", .str "t")]) ∧
    ("fooBar" ≠ "class" ∧ "fooBar" ≠ "style") ∧ kept S ("fooBar", .str "v") = true ∧
    (∀ q ∈ [("title", TV.str "t")], q.1 ≠ "fooBar") ∧
    (∀ i ∈ [Item.plain (.attr "id" .bool)], ¬ Gives S ns sc "fooBar" i) := by
  refine ⟨rfl, rfl, by decide, by decide +kernel, by decide, ?_⟩
  intro i hi
  rw [List.mem_singleton] at hi
  subst hi
  have h : srvName ns "id" ≠ "fooBar" := by cases ns <;> decide +kernel
  exact h

/-- `spread_custom_element`: its hypotheses hold for `<b is="x-a" {...o} id>`, which has `fooBar="v"`. -/
example : isCE .html "b" items = true ∧ ∃ t, srvTag S .html "b" items [] = .ok t ∧
    outValue S .html "fooBar" (.str "v") = .ok (some "v") ∧ ("fooBar", "v") ∈ t.d.attrs := by
  have hce : isCE .html "b" items = true := by simp [isCE, isHtml, hasIs, items]
  have ht : ∃ t, srvTag S .html "b" items [] = .ok t := by
    unfold srvTag srvAttrs
    rw [hce]
    exact ⟨_, by with_unfolding_all rfl⟩
  obtain ⟨t, ht⟩ := ht
  have hv : outValue S .html "fooBar" (.str "v") = .ok (some "v") := by with_unfolding_all rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hyps .html []
  exact ⟨hce, t, ht, hv, spread_custom_element S "b" [] (pre := [.plain (.attr "is" (.text "x-a"))])
    (post := [.plain (.attr "id" .bool)]) hce ht h1 h2 h3 h4 h5 h6 hv⟩

/-- `spread_html`: its hypotheses hold for `<b {...o} id>`, which has `foobar="v"`. -/
example : isCE .html "b" [.spread (js "o"), .plain (.attr "id" .bool)] = false ∧
    ∃ t, srvTag S .html "b" [.spread (js "o"), .plain (.attr "id" .bool)] [] = .ok t ∧
    ("foobar", "v") ∈ t.d.attrs := by
  have hce : isCE .html "b" [.spread (js "o"), .plain (.attr "id" .bool)] = false := by
    simp [isCE, isHtml, hasIs]
  have hl : "fooBar".toLower = "foobar" := by decide +kernel
  have ht : ∃ t, srvTag S .html "b" [.spread (js "o"), .plain (.attr "id" .bool)] [] = .ok t := by
    unfold srvTag srvAttrs
    rw [hce]
    exact ⟨_, by with_unfolding_all rfl⟩
  obtain ⟨t, ht⟩ := ht
  have hv : outValue S .html "fooBar".toLower (.str "v") = .ok (some "v") := by
    rw [hl]; with_unfolding_all rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hyps .html []
  exact ⟨hce, t, ht, hl ▸ spread_html S "b" [] (pre := []) (post := [.plain (.attr "id" .bool)])
    hce ht h1 h2 h3 h4 h5 h6 hv⟩

/-- `spread_foreign`: the same start tag on an SVG element has `fooBar="v"`. -/
example : isHtml .svg = false ∧ ∃ t, srvTag S .svg "g" [.spread (js "o"), .plain (.attr "id" .bool)] [] = .ok t ∧
    ("fooBar", "v") ∈ t.d.attrs := by
  have ht : ∃ t, srvTag S .svg "g" [.spread (js "o"), .plain (.attr "id" .bool)] [] = .ok t :=
    ⟨_, by with_unfolding_all rfl⟩
  obtain ⟨t, ht⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hyps .svg []
  exact ⟨rfl, t, ht, spread_foreign S .svg "g" [] (pre := []) (post := [.plain (.attr "id" .bool)]) rfl ht
    h1 h2 h3 h4 h5 h6 (by with_unfolding_all rfl)⟩

/-! ## Slots -/

/-- Slot content `w` for the default slot, a snippet block `s`. -/
def groups : List Group := [(none, [], [.text [.text "w"]])]
def snips : List Snip := [("s", some "p", [])]

/-- The hypotheses of `slot_content`, `slot_snippet` and `slot_fallback` (both cases). -/
example : renderSlot (slotKids groups snips) "default" true = .content := by decide +kernel
example : renderSlot (slotKids groups snips) "s" true = .snippet := by decide +kernel
example : renderSlot (slotKids groups snips) "other" true = .fallback := by decide +kernel
example : renderSlot (slotKids groups snips) "other" false = .empty := by decide +kernel

/-- `<C>w</C>`, where `C` has a slot element with fallback content in it, and styles. -/
def app : App :=
  [("Root", { css := some "r", body := [.comp "C" [] groups []] }),
   ("C", { css := some "c", body := [.slot "default" [] [.text [.text "f"]]] })]

/-- A page of `app` without its nodes: the outcome of a successful `mount`, of a component compiled as a
    custom element component and without a host (`start_ordinary`, `no_native_slot`), and with one
    (`hosted_slot`). -/
def native (o : Opts) (name : String) (host : Option Host) : Option Bool :=
  match start S .client (app.mod false o) 4 name [] host with
  | .ok os => some (Out.hasNativeL os)
  | .error _ => none

example : native (fun _ => true) "C" none = some false := by decide +kernel
example : native (fun _ => true) "C" (some ⟨true⟩) = some true := by decide +kernel
example : native (fun _ => true) "C" (some ⟨false⟩) = some false := by decide +kernel
example : native (fun _ => true) "Root" (some ⟨true⟩) = some false := by decide +kernel

/-- The condition of `render_same` for injected styles: only `Root`, without a style sheet, is a custom
    element component. -/
example : ∀ n c, ([("Root", { body := [] }), ("C", { css := some "c", body := [] })] : App).lookup n = some c →
    (n == "Root") = true → c.css = none := by
  intro n c h hn
  rw [beq_iff_eq] at hn
  subst hn
  cases h
  rfl

/-- `render` of `app`: the style sheets in the head (`render_ordinary`). -/
def styles (o : Opts) : Option (List String) :=
  match renderApp S SvelteSSR.Cmd.modelMarkers app true o 4 "Root" [] with
  | .ok r => some r.styles
  | .error _ => none

#guard styles (fun _ => false) = some ["r", "c"]
#guard styles (· == "C") = some ["r"]
#guard styles (fun _ => true) = some []

/-! ## Hydration -/

/-- A program with a custom element `x-a` whose attributes are the prop `a`. -/
def ce : App := [("Root", { props := [("a", none)], body := [.el .html "x-a"
  [.plain (.attr "foo" (.expr (js "a"))), .plain (.attr "bar" (.expr (js "a")))] []] })]
/-- `x-a` is defined and has a setter `foo`. -/
def G : Reg := ⟨(· == "x-a"), fun _ => ["foo"]⟩

/-- The page after hydration with the prop `a = v` of the output of the server for `a = "s"`. -/
def page (v : TV) : Option (Page TV) :=
  match renderApp Cmd.host SvelteSSR.Cmd.modelMarkers ce false (fun _ => false) 4 "Root" [("a", .str "s")] with
  | .ok r => (hydrateApp Cmd.host G SvelteSSR.Cmd.modelMarkers ce false (fun _ => false) 4 [] "Root" [("a", v)]
      (parseHtml r.body)).toOption
  | .error _ => none

/-- Adoption, and the HTML after hydration. -/
def shown (v : TV) : Option (Bool × String) := (page v).map fun p =>
  (p.adopted, String.ofList (serList (stripList p.nodes)))
/-- The calls of the page: the names, and whether the value is assigned to a property. -/
def calls (v : TV) : Option (List (List (String × Bool))) := (page v).map fun p =>
  p.trace.map fun q => q.acts.map fun a => (a.1, match a.2 with | .prop _ => true | _ => false)

-- `hydrate_data`: hydration succeeds and adopts the nodes; the setter is called also when the server
-- rendered the same value. `hydrated_attrs`: `bar` has the value of the client; `foo` keeps that of the
-- server, since its value goes to the property.
#guard shown (.str "s") = some (true, "<x-a foo=\"s\" bar=\"s\"></x-a>")
#guard shown (.str "c") = some (true, "<x-a foo=\"s\" bar=\"c\"></x-a>")
#guard shown .undef = some (true, "<x-a foo=\"s\"></x-a>")
#guard calls (.str "s") = some [[("foo", true), ("bar", false)]]
#guard calls .undef = some [[("foo", true), ("bar", false)]]

/-- `ce_calls`: its hypotheses hold for a start tag with an `is` attribute. -/
example : ∃ t, isCE .html "b" [.plain (.attr "is" (.text "x-a"))] = true ∧
    [Item.plain (.attr "is" (.text "x-a"))].any Item.isSpread = false ∧
    cliTag S .html "b" [.plain (.attr "is" (.text "x-a"))] [] = .ok t := by
  have hce : isCE .html "b" [.plain (.attr "is" (.text "x-a"))] = true := by simp [isCE, isHtml, hasIs]
  have h : ∃ t, cliTag S .html "b" [.plain (.attr "is" (.text "x-a"))] [] = .ok t := by
    unfold cliTag
    rw [hce]
    exact ⟨_, by with_unfolding_all rfl⟩
  exact h.imp fun _ h => ⟨hce, rfl, h⟩

/-- `hydrated_attrs`: an element claimed by a custom element without children, whose call sets `bar`. -/
example : (∃ r, claim S G SvelteSSR.Cmd.modelMarkers [] (.el .html "x-a" ⟨dataOf [] {}, some ⟨"x-a", false, [("bar", .str "c")]⟩⟩ [])
      [.element .html "x-a".toList [("bar".toList, "s".toList)] [] []] = .ok r) ∧
    lastAttrAct "bar" (perform S G [] ⟨"x-a", false, [("bar", .str "c")]⟩).1.acts = some (some "c") :=
  ⟨⟨_, by with_unfolding_all rfl⟩, by with_unfolding_all rfl⟩

/-- `hydrated_attr_value`: the server rendered `bar="s"`, `x-a` has no setter `bar`, and the value of the client
    is undefined: its hypotheses hold and the attribute is removed. -/
example : ∃ r, claim S G SvelteSSR.Cmd.modelMarkers [] (.el .html "x-a" ⟨dataOf [] {}, some ⟨"x-a", false, [("bar", .undef)]⟩⟩ [])
      [.element .html "x-a".toList [("bar".toList, "s".toList)] [] []] = .ok r ∧
    ∃ as ks, r.nodes = [.element .html "x-a".toList as [] ks] ∧ SvelteElements.getAttr "bar" (strAttrs as) = none := by
  obtain ⟨r, hr⟩ : ∃ r, claim S G SvelteSSR.Cmd.modelMarkers [] (.el .html "x-a" ⟨dataOf [] {}, some ⟨"x-a", false, [("bar", .undef)]⟩⟩ [])
      [.element .html "x-a".toList [("bar".toList, "s".toList)] [] []] = .ok r := ⟨_, by with_unfolding_all rfl⟩
  obtain ⟨as, ks, h1, h2⟩ := hydrated_attr_value S G _ _ _ _ _ _ _ _ _ _ _ _ _ r hr rfl (by decide)
    (n := "bar") (v := .undef) (by simp) (by decide +kernel)
  exact ⟨r, hr, as, ks, h1, h2⟩

end SvelteSSR.Pkg19CustomElements08.Ex
