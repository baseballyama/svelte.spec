/-
  Annex D.6 (SvelteRender), work package 02-markup-09: elements that satisfy the hypotheses of the theorems
  about attributes, checked by the kernel, with the interfaces `htmlIdl` and the values `tiny`.

  `Works T items text i S` says that the attribute `i` is the only one that is applied to the parts `S`, and
  that the element has a state after its creation with one scope, an update with another scope, and a change
  of a part outside `S`. The hypotheses of `static_source` about the source text are those of
  `Pkg02Markup02.text_attribute`.
-/
import SvelteRender.Pkg02Markup09Form
import SvelteRender.Pkg02Markup09Html
import SvelteRender.ReactiveExamples

namespace SvelteRender.Pkg02Markup09.Examples

open SvelteCore Tiny

/-- The values `tiny`; an expression is a name of the scope. -/
def C : ACtx TV :=
  { tiny with eval := fun sc e => match sc.lookup e.text with
      | some (.val v) => pure v
      | _ => throw (.model "unknown name") }

theorem laws : Laws C :=
  ⟨tiny_laws.1, tiny_laws.2, tiny_laws.3, tiny_laws.4, tiny_laws.5, tiny_laws.6, tiny_laws.7, tiny_laws.8⟩

def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }
def ex (t : String) : AVal := .expr (js t)

/-- The scope of the creation and that of the update. -/
def s1 : Scope TV := [("v", .val (.str "a")), ("n", .val (.num 0)), ("t", .val (.bool true)), ("f", .val (.host 1)),
  ("z", .val (.str ""))]
def s2 : Scope TV := [("v", .val (.str "b")), ("n", .val (.num 2)), ("t", .val (.bool false)), ("f", .val (.host 2)),
  ("z", .val .null)]

/-- The element after its creation and an update. -/
def two (T : Tag) (items : List Item) (text : String) : R TV (Live TV) := do
  let L ← create C htmlIdl T items text s1
  update C htmlIdl T items s2 L

def ran (T : Tag) (items : List Item) (text : String) : Bool := match two T items text with
  | .ok _ => true
  | .error _ => false

/-- The hypotheses of the theorems about the attribute `i`. -/
def Works (T : Tag) (items : List Item) (text : String) (i : Item) (S : List Slot) : Prop :=
  Alone htmlIdl T items i S ∧ ∃ L, Reach C htmlIdl T items text S s2 L

/-- The property that the edit of the examples sets. -/
def probe : Slot := .prop "scrollTop"

theorem works {T : Tag} {items : List Item} {text : String} (pre : List Item) (i : Item) (post : List Item)
    {S : List Slot} (h : items = pre ++ i :: post) (hd : (route T i).dynamic = true)
    (ha : ∀ j ∈ pre ++ post, (route T j).dynamic = true → ∀ s ∈ S, s ∉ slots htmlIdl T (route T j))
    (hr : ran T items text = true) (hp : probe ∉ S) : Works T items text i S := by
  refine ⟨⟨hd, pre, post, h, ha⟩, ?_⟩
  unfold ran at hr
  split at hr
  · rename_i L hL
    obtain ⟨L1, h1, h2⟩ := E.bind_ok hL
    exact ⟨_, .edit (.prop "scrollTop" (.num 1)) (.update (.create h1) h2) hp⟩
  · cases hr

/-- A result with a property. -/
def holds {α : Type} (r : R TV α) (p : α → Bool) : Bool := match r with
  | .ok a => p a
  | .error _ => false

theorem of_holds {α : Type} {r : R TV α} {p : α → Bool} (h : holds r p = true) : ∃ a, r = .ok a ∧ p a = true := by
  unfold holds at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

/-- Lists whose elements are the same values. -/
def sameList : List TV → List TV → Bool
  | [], [] => true
  | a :: as, b :: bs => C.sameValue a b && sameList as bs
  | _, _ => false

theorem sameList_get : ∀ (as bs : List TV), sameList as bs = true → ∀ (j : Nat) (v : TV), bs[j]? = some v →
    ∃ o, as[j]? = some o ∧ C.sameValue o v = true
  | [], [], _, j, v, h => by simp at h
  | a :: as, b :: bs, h, 0, v, hv => by
    simp only [sameList, Bool.and_eq_true] at h
    cases hv; exact ⟨a, rfl, h.1⟩
  | a :: as, b :: bs, h, j + 1, v, hv => by
    simp only [sameList, Bool.and_eq_true] at h
    exact sameList_get as bs h.2 j v (by simpa using hv)

def tag (name : String) (items : List Item) (ns : Ns := .html) (content : Bool := false) : Tag :=
  Tag.of ns name content items

/-! ## Attributes that are set as content attributes -/

def div : List Item := [("title", .text "t"), ("DATA-x", ex "f"), ("hidden", ex "t")]

/-- `stringified`, `plain_current`, `attr_from`: `<div title="t" DATA-x={f} hidden={t}>`. -/
example : route (tag "div" div) ("DATA-x", ex "f") = .plain "data-x" ∧
    hasSetter htmlIdl (tag "div" div) "data-x" = false ∧
    Works (tag "div" div) div "" ("DATA-x", ex "f") [.attr (false, "data-x")] :=
  ⟨by decide +kernel, by decide +kernel,
    works [div[0]] _ [div[2]] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `static_attr`: the `title` of the same element. -/
example : route (tag "div" div) ("title", .text "t") = .template ∧
    Untouched htmlIdl (tag "div" div) div (.attr (false, "title")) := by
  unfold Untouched; decide +kernel

/-- `property_set`: `hidden` has a property setter, and its value is not a String. -/
example : route (tag "div" div) ("hidden", ex "t") = .plain "hidden" ∧
    hasSetter htmlIdl (tag "div" div) "hidden" = true ∧ C.nullish (.bool true) = false ∧
    C.string? (.bool true) = none ∧
    Works (tag "div" div) div "" ("hidden", ex "t")
      (.attr (false, "hidden") :: propSlots htmlIdl (tag "div" div) "hidden") :=
  ⟨by decide +kernel, by decide +kernel, rfl, rfl,
    works [div[0], div[1]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def use : List Item := [("xlink:title", .text "t"), ("xlink:href", ex "v"), ("viewBox", ex "v")]

/-- `xlink_set`, `xlink_static`: `<use xlink:title="t" xlink:href={v} viewBox={v}>` in SVG. -/
example : isStatic (ex "v") = false ∧ isEvent "xlink:href" (ex "v") = false ∧ (tag "use" use .svg).custom = false ∧
    (domName (tag "use" use .svg).ns "xlink:href").startsWith "xlink:" = true ∧
    htmlIdl.foreign "xlink:title" = true ∧ (tag "use" use .svg).ns ≠ .html ∧
    route (tag "use" use .svg) ("viewBox", ex "v") = .plain "viewBox" ∧
    Works (tag "use" use .svg) use "" ("xlink:href", ex "v") [.attr (true, "xlink:href")] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    by decide +kernel,
    works [use[0]] _ [use[2]] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def btn : List Item := [("READONLY", ex "t"), ("disabled", ex "n"), ("ONCLICK", ex "f")]

/-- `boolean_current`, `boolean_apply`, `alias_case`, `event_uppercase`, `case_insensitive`:
    `<input READONLY={t} disabled={n} ONCLICK={f}>`. -/
example : "READONLY".toLower ∈ booleanNames ∧ "READONLY".toLower ≠ "autofocus" ∧ "READONLY".toLower ≠ "selected" ∧
    "READONLY".toLower ∈ tableNames ∧
    Works (tag "input" btn) btn "" ("READONLY", ex "t") (propSlots htmlIdl (tag "input" btn) "readOnly") ∧
    Works (tag "input" btn) btn "" ("disabled", ex "n") (propSlots htmlIdl (tag "input" btn) "disabled") ∧
    "ONCLICK".startsWith "on" = false ∧ "ONCLICK".toLower.startsWith "on" = true ∧
    Works (tag "input" btn) btn "" ("ONCLICK", ex "f") (slots htmlIdl (tag "input" btn) (.plain "onclick")) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    works [] _ [btn[1], btn[2]] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    works [btn[0]] _ [btn[2]] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    works [btn[0], btn[1]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `boolean_empty`: `<input required={z}>` where `z` is the empty String, and `<input required="">`. -/
example : "required" ∈ booleanNames ∧ "required".toLower = "required" ∧
    htmlIdl.kind .html "input" ((aliases.lookup "required").getD "required") = .bool "required" ∧
    C.eval s1 (js "z") = .ok (C.ofString "") ∧
    (∃ L, create C htmlIdl (tag "input" []) [("required", ex "z")] "" s1 = .ok L ∧
      (look L.dom.attrs (false, "required") == none) = true) ∧
    ∃ L, create C htmlIdl (tag "input" []) [("required", .text "")] "" s1 = .ok L ∧
      (look L.dom.attrs (false, "required") == some "") = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, of_holds (by decide +kernel),
    of_holds (by decide +kernel)⟩

/-- `update_unchanged` and `update_changed_only`: an update in the same scope, and one in another scope. -/
example : (∃ L L', create C htmlIdl (tag "div" div) div "" s1 = .ok L ∧
      update C htmlIdl (tag "div" div) div s1 L = .ok L' ∧
      ∀ (j : Nat) (v : TV), L'.vals[j]? = some v → ∃ o, L.vals[j]? = some o ∧ C.sameValue o v = true) ∧
    ∃ L L', create C htmlIdl (tag "div" div) div "" s1 = .ok L ∧
      update C htmlIdl (tag "div" div) div s2 L = .ok L' ∧ ¬ Same (.attr (false, "data-x")) L.dom L'.dom := by
  constructor
  · obtain ⟨L, h1, h⟩ := of_holds (r := create C htmlIdl (tag "div" div) div "" s1)
      (p := fun L => holds (update C htmlIdl (tag "div" div) div s1 L) fun L' => sameList L.vals L'.vals)
      (by decide +kernel)
    obtain ⟨L', h2, h⟩ := of_holds h
    exact ⟨L, L', h1, h2, sameList_get _ _ h⟩
  · obtain ⟨L, h1, h⟩ := of_holds (r := create C htmlIdl (tag "div" div) div "" s1)
      (p := fun L => holds (update C htmlIdl (tag "div" div) div s2 L) fun L' =>
        look L'.dom.attrs (false, "data-x") != look L.dom.attrs (false, "data-x")) (by decide +kernel)
    obtain ⟨L', h2, h⟩ := of_holds h
    exact ⟨L, L', h1, h2, bne_iff_ne.mp h⟩

/-! ## Form controls -/

def inp : List Item := [("type", .text "text"), ("value", ex "z")]

/-- `value_property`, `value_checked_slots`, `default_kept`: `<input type="text" value={z}>`. -/
example : route (tag "input" inp) ("value", ex "z") = .value ∧ htmlIdl.kind .html "input" "value" = .value ∧
    (tag "input" inp).own htmlIdl = true ∧ htmlIdl.kind .html "input" "checked" = .checked ∧
    Untouched htmlIdl (tag "input" inp) inp (.attr (false, "value")) ∧
    Works (tag "input" inp) inp "" ("value", ex "z") [.value] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by unfold Untouched; decide +kernel,
    works [inp[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `value_initial`: the value is `null` when the element is created. `value_update`: it is the empty String when
    the element is created and `null` after the update. -/
example : Alone htmlIdl (tag "input" inp) inp ("value", ex "z") (propSlots htmlIdl (tag "input" inp) "value") ∧
    (∃ L, create C htmlIdl (tag "input" inp) inp "" s2 = .ok L ∧
      attrValue C.toRCtx s2 (ex "z") = .ok .null ∧ C.nullish .null = true) ∧
    ∃ L L', Reach C htmlIdl (tag "input" inp) inp "" [.value] s1 L ∧
      update C htmlIdl (tag "input" inp) inp s2 L = .ok L' ∧ attrValue C.toRCtx s1 (ex "z") = .ok (.str "") := by
  refine ⟨⟨by decide +kernel, [inp[0]], [], rfl, by decide +kernel⟩, ?_, ?_⟩
  · obtain ⟨L, h, -⟩ := of_holds (r := create C htmlIdl (tag "input" inp) inp "" s2) (p := fun _ => true)
      (by decide +kernel)
    exact ⟨L, h, rfl, rfl⟩
  · obtain ⟨L, h1, h⟩ := of_holds (r := create C htmlIdl (tag "input" inp) inp "" s1)
      (p := fun L => holds (update C htmlIdl (tag "input" inp) inp s2 L) fun _ => true) (by decide +kernel)
    obtain ⟨L', h2, -⟩ := of_holds h
    exact ⟨L, L', .create h1, h2, rfl⟩

def hid : List Item := [("type", .text "hidden"), ("value", ex "z")]

/-- `value_reflecting`: `<input type="hidden" value={z}>`. -/
example : route (tag "input" hid) ("value", ex "z") = .value ∧ (tag "input" hid).own htmlIdl = false ∧
    Works (tag "input" hid) hid "" ("value", ex "z") [.attr (false, "value")] :=
  ⟨by decide +kernel, by decide +kernel,
    works [hid[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def stat : List Item := [("value", .text "s"), ("checked", .bool), ("title", ex "v")]

/-- `static_value`, `default_checked_kept`: `<input value="s" checked title={v}>`. -/
example : Untouched htmlIdl (tag "input" stat) stat (.attr (false, "value")) ∧
    Untouched htmlIdl (tag "input" stat) stat .value ∧
    Untouched htmlIdl (tag "input" stat) stat (.attr (false, "checked")) ∧
    ∃ L, Reach C htmlIdl (tag "input" stat) stat "" [.attr (false, "value"), .value] s2 L :=
  ⟨by unfold Untouched; decide +kernel, by unfold Untouched; decide +kernel, by unfold Untouched; decide +kernel,
    (works (S := [.attr (false, "value"), .value]) [stat[0], stat[1]] ("title", ex "v") [] rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2⟩

def prog : List Item := [("max", .text "5"), ("value", ex "n")]

/-- `value_progress`: `<progress max="5" value={n}>`; `n` is 0 at the creation. -/
example : route (tag "progress" prog) ("value", ex "n") = .value ∧
    htmlIdl.kind .html "progress" "value" = .num "value" ∧
    Works (tag "progress" prog) prog "" ("value", ex "n") [.attr (false, "value")] :=
  ⟨by decide +kernel, by decide +kernel,
    works [prog[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `spread_progress`: the value 0 of `<progress {...o}>` when there was no previous value. -/
def so : Unify.Spread.SO TV where
  sameValue := strictEq
  nullish := tiny.nullish
  isUndef v := strictEq v .undef
  isFn v := match v with | .host _ => true | _ => false
  isStr v := match v with | .str _ => true | _ => false
  truthy := toBoolean
  null := .null
  undef := .undef
  empty := .str ""
  false_ := .bool false
  classValue v := v

example : so.nullish (.num 0) = false ∧ so.sameValue (.num 0) ((BindEventsExt.Markup.oget [] "value").getD so.undef) = false ∧
    ∃ d, setProp C htmlIdl (tag "progress" []) "value" (.num 0) {} = .ok d ∧
      look d.attrs (false, "value") = some "0" :=
  ⟨rfl, rfl, _, rfl, by decide +kernel⟩

/-- `xlink_spread`: `<use {...o}>` with a new value of `xlink:href`. -/
def useK : Unify.Spread.EK :=
  { input := false, option := false, custom := false, hasSetter := fun _ => false, norm := id }

example : Unify.Spread.Plain useK "xlink:href" ∧ "xlink:href".startsWith "xlink:" = true ∧
    so.isFn (.str "a") = false ∧
    so.sameValue (.str "a") ((BindEventsExt.Markup.oget [] "xlink:href").getD so.undef) = false ∧
    ∃ d, spreadAttr C (.setAttr "xlink:href" (.str "a")) {} = .ok d :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel, by decide, rfl, rfl, by decide⟩, by decide +kernel, rfl, rfl,
    _, rfl⟩

def chk : List Item := [("type", .text "checkbox"), ("checked", ex "t")]

/-- `checked_property`: `<input type="checkbox" checked={t}>`. -/
example : route (tag "input" chk) ("checked", ex "t") = .checked ∧
    Works (tag "input" chk) chk "" ("checked", ex "t") [.checked] :=
  ⟨by decide +kernel,
    works [chk[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `selected_shows`: `<option selected={t}>`. -/
example : route (tag "option" [("selected", ex "t")]) ("selected", ex "t") = .selected ∧
    Works (tag "option" [("selected", ex "t")]) [("selected", ex "t")] "" ("selected", ex "t")
      [.attr (false, "selected")] :=
  ⟨by decide +kernel,
    works [] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def dv : List Item := [("value", .text "s"), ("defaultValue", ex "v")]
def area : List Item := [("defaultValue", ex "v")]

/-- `default_value`, `template_value`: `<input value="s" defaultValue={v}>` and
    `<textarea defaultValue={v}>text</textarea>`. -/
example : route (tag "input" dv) ("defaultValue", ex "v") = .keepValue ∧
    htmlIdl.kind .html "input" "defaultValue" = .defaultValue ∧
    Works (tag "input" dv) dv "" ("defaultValue", ex "v")
      (.value :: propSlots htmlIdl (tag "input" dv) "defaultValue") ∧
    route (tag "textarea" area .html true) ("defaultValue", ex "v") = .keepValue ∧
    (tag "textarea" area .html true).own htmlIdl = true ∧
    Works (tag "textarea" area .html true) area "text" ("defaultValue", ex "v")
      (.value :: propSlots htmlIdl (tag "textarea" area .html true) "defaultValue") :=
  ⟨by decide +kernel, by decide +kernel,
    works [dv[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel,
    works [] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def dc : List Item := [("checked", .bool), ("defaultChecked", ex "t")]

/-- `default_checked`: `<input checked defaultChecked={t}>`. -/
example : route (tag "input" dc) ("defaultChecked", ex "t") = .keepChecked ∧
    htmlIdl.kind .html "input" "defaultChecked" = .defaultChecked ∧ ("checked", AVal.bool) ∈ dc ∧
    Works (tag "input" dc) dc "" ("defaultChecked", ex "t") [.checked, .attr (false, "checked")] :=
  ⟨by decide +kernel, by decide +kernel, List.mem_cons_self ..,
    works [dc[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def plain : List Item := [("defaultValue", ex "v"), ("defaultChecked", ex "t")]

/-- `default_value_plain`, `default_checked_plain`: `<input defaultValue={v} defaultChecked={t}>`. -/
example : route (tag "input" plain) ("defaultValue", ex "v") = .prop "defaultValue" ∧
    route (tag "input" plain) ("defaultChecked", ex "t") = .prop "defaultChecked" ∧
    Untouched htmlIdl (tag "input" plain) plain .value ∧ Untouched htmlIdl (tag "input" plain) plain .checked ∧
    Works (tag "input" plain) plain "" ("defaultValue", ex "v")
      (.value :: propSlots htmlIdl (tag "input" plain) "defaultValue") ∧
    Works (tag "input" plain) plain "" ("defaultChecked", ex "t") [.checked, .attr (false, "checked")] :=
  ⟨by decide +kernel, by decide +kernel, by unfold Untouched; decide +kernel, by unfold Untouched; decide +kernel,
    works [] _ [plain[1]] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    works [plain[0]] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `default_edited`: the user has edited both controls. -/
example : ∃ d', apply C htmlIdl (tag "input" plain) (.prop "defaultValue") (.str "x") { value := some "u" } = .ok d' :=
  ⟨_, rfl⟩

/-! ## `muted`, `autofocus`, events -/

/-- `muted_property`: `<video muted>` and `<video muted={t}>`. -/
example : htmlIdl.kind .html "video" "muted" = .own ∧
    route (tag "video" [("muted", .bool)]) ("muted", .bool) = .muted ∧
    Works (tag "video" [("muted", .bool)]) [("muted", .bool)] "" ("muted", .bool) [.prop "muted"] ∧
    route (tag "video" [("muted", ex "t")]) ("muted", ex "t") = .muted ∧
    Works (tag "video" [("muted", ex "t")]) [("muted", ex "t")] "" ("muted", ex "t") [.prop "muted"] :=
  ⟨by decide +kernel, by decide +kernel,
    works [] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel,
    works [] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `autofocus_queued`, `autofocus_property`, `autofocus_focus`: `<input autofocus={t}>` asks for the focus. -/
example : route (tag "input" [("autofocus", ex "t")]) ("autofocus", ex "t") = .autofocus ∧
    Works (tag "input" [("autofocus", ex "t")]) [("autofocus", ex "t")] "" ("autofocus", ex "t")
      (propSlots htmlIdl (tag "input" [("autofocus", ex "t")]) "autofocus") ∧
    ∃ L, create C htmlIdl (tag "input" [("autofocus", ex "t")]) [("autofocus", ex "t")] "" s1 = .ok L ∧
      (settle (fun _ => true) none [{}, L.dom, L.dom] == some 1 &&
        settle (fun _ => true) (some 0) [{}, L.dom] == some 0) = true :=
  ⟨by decide +kernel,
    works [] _ [] rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    of_holds (by decide +kernel)⟩

/-- `event_not_attribute`: of `<div onclick={f} on={f} onfoo="t" data-a={v}>` two attributes are event attributes;
    the static one is a content attribute. -/
example : ([("onclick", ex "f"), ("on", ex "f"), ("onfoo", .text "t"), ("data-a", ex "v")].map fun i =>
    (Item.event i, route (tag "div" []) i)) =
    [(true, .event), (true, .event), (false, .template), (false, .plain "data-a")] := by decide +kernel

/-! ## The effect of a value -/

open SvelteRender.ReactiveExamples (G readA acyclic std)
open SvelteReactivity (Reachable flush St trueVal)

/-- **The hypotheses of `value_effect` hold** for the attribute value `{a}` in the graph of
    `ReactiveExamples.lean`, whose effect 0 is the effect of that value, for every flush that ends. -/
example {st st' : St Nat} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') (hs : served st' 0 = true) :
    (valueRd ReactiveExamples.C (fun _ => readA) (ex "a")).eval (SvelteReactivity.oracle (st'.effDeps 0)) =
      attrValue (withEval ReactiveExamples.C fun _ _ => readA.eval (trueVal G st'.src)) [] (ex "a") :=
  value_effect acyclic std _ _ [] _ hr n hf (by decide) rfl hs

end SvelteRender.Pkg02Markup09.Examples
