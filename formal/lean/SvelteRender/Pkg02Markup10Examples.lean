/-
  Annex D.6 (SvelteRender), work package 02-markup-10: elements that satisfy the hypotheses of the theorems about
  spread attributes, checked by the kernel, with the interfaces `htmlIdl` and the values `tiny`.

  `Works T a b k S` says that the element has a state after its creation with the merged items `a` and an application
  of the items `b`, in which `k` is the only name that can change the parts `S`.
-/
import SvelteRender.Pkg02Markup10Page
import SvelteRender.Pkg02Markup10Html
import SvelteRender.ReactiveExamples

namespace SvelteRender.Pkg02Markup10.Examples

open SvelteCore SvelteRender.Pkg02Markup09 Tiny
open SvelteRender.BindEventsExt.Markup (Obj oget lastOf)

def tag (name : String) : Tag := Tag.of .html name false []

/-- The element after its creation with `a` and an application of `b`. -/
def two (T : Tag) (a b : Obj TV) : R TV (Obj TV × Dom TV) := do
  let (p, d) ← spreadApply tiny htmlIdl T [] a {}
  spreadApply tiny htmlIdl T p b d

def ran (T : Tag) (a b : Obj TV) : Bool := match two T a b with
  | .ok _ => true
  | .error _ => false

/-- Whether a computation has a value with the property `p`. -/
def holds {α : Type} (p : α → Bool) (r : R TV α) : Bool := match r with
  | .ok a => p a
  | .error _ => false

theorem of_holds {α : Type} {p : α → Bool} {r : R TV α} (h : holds p r = true) : ∃ a, r = .ok a ∧ p a = true := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

def isNull (v : Option TV) : Bool := match v with
  | some .null => true
  | _ => false

theorem of_isNull {v : Option TV} (h : isNull v = true) : v = some .null := by
  unfold isNull at h
  split at h
  · rfl
  · cases h

instance (I : Idl) (T : Tag) (k : String) (S : List Slot) (n : Obj TV) : Decidable (Others I T k S n) := by
  unfold Others; exact inferInstance

def Works (T : Tag) (a b : Obj TV) (k : String) (S : List Slot) : Prop :=
  Alone htmlIdl T k S [b, a] ∧ ∃ next d, Reach tiny htmlIdl T "" S [b, a] next d

theorem works {T : Tag} {a b : Obj TV} {k : String} {S : List Slot} (ha : Alone htmlIdl T k S [b, a])
    (hr : ran T a b = true) : Works T a b k S := by
  refine ⟨ha, ?_⟩
  unfold ran at hr
  split at hr
  · rename_i r h
    obtain ⟨⟨p, d⟩, h1, h2⟩ := E.bind_ok h
    exact ⟨r.1, r.2, .apply (.apply .init h1) h2⟩
  · cases hr

/-- `spread_shows`, `spread_string`: a String for a name with a property, next to other names. -/
example : lastOf [("title", TV.str "a"), ("lang", .str "x"), ("title", .str "b")] "title" = some (.str "b") ∧
    silent (tag "p") "title" = false ∧ isDefault (tag "p") "title" = false ∧
    Works (tag "p") [("title", .num 1)] [("title", .str "a"), ("lang", .str "x"), ("title", .str "b")] "title"
      (kslots htmlIdl (tag "p") "title") :=
  ⟨rfl, by decide +kernel, by decide +kernel,
    works (by unfold Alone Others; decide +kernel) (by decide +kernel)⟩

/-- `spread_removed`: a property that disappears, and one that becomes undefined. -/
example : Removable (tag "p") "title" ∧ silent (tag "p") "title" = false ∧ lastOf ([] : Obj TV) "title" = none ∧
    Works (tag "p") [("title", .str "a")] [] "title" [.attr (akey (tag "p") "title")] ∧
    Works (tag "p") [("title", .str "a")] [("title", .undef)] "title" [.attr (akey (tag "p") "title")] :=
  ⟨by unfold Removable; decide +kernel, by decide +kernel, rfl,
    works (by unfold Alone Others; decide +kernel) (by decide +kernel),
    works (by unfold Alone Others; decide +kernel) (by decide +kernel)⟩

/-- `attr_from_items`: an element with a content attribute that a String set, not the function before it. -/
example : ∃ next d, Reach tiny htmlIdl (tag "p") "" [.attr (false, "title")]
    [[("title", .str "a")], [("title", .host 1), ("$$x", .str "b")]] next d ∧
      look d.attrs (false, "title") ≠ none := by
  obtain ⟨r, h, hr⟩ := of_holds (p := fun r => decide (look r.2.attrs (false, "title") ≠ none))
    (r := two (tag "p") [("title", .host 1), ("$$x", .str "b")] [("title", .str "a")]) (by decide +kernel)
  obtain ⟨⟨p, d⟩, h1, h2⟩ := E.bind_ok h
  exact ⟨r.1, r.2, .apply (.apply .init h1) h2, of_decide_eq_true hr⟩

/-- `spread_value`, `value_no_attribute`: the value of an `input` next to a `title`. -/
example : htmlIdl.kind .html "input" "value" = .value ∧ (tag "input").own htmlIdl = true ∧
    ctl (tag "input") = true ∧
    Works (tag "input") [("value", .str "a")] [("title", .str "t"), ("value", .num 0)] "value"
      (propSlots htmlIdl (tag "input") "value") ∧
    Works (tag "input") [("value", .str "a")] [("title", .str "t"), ("value", .num 0)] "value"
      [.attr (false, "value")] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    works (by unfold Alone Others; decide +kernel) (by decide +kernel),
    works (by unfold Alone Others; decide +kernel) (by decide +kernel)⟩

/-- `input_clear_value`: the value disappears after it was `"a"`; `defaultValue` does not change `.value`, and `title`
    does not change the default. -/
example : (∃ next d', spreadApply tiny htmlIdl (tag "input") [("title", .str "t"), ("value", .str "a")]
      [("title", .str "u")] { value := some "a" } = .ok (next, d') ∧ oget next "value" = some .null ∧
      Others htmlIdl (tag "input") "value" [.value] next ∧
      Others htmlIdl (tag "input") "value" [defaultSlot (tag "input")] next) ∧
    tiny.sameValue (prevOf tiny [("title", .str "t"), ("value", .str "a")] "value") .null = false ∧
    Others htmlIdl (tag "input") "value" [.value] [("defaultValue", TV.str "d")] := by
  refine ⟨?_, by decide +kernel, by unfold Others; decide +kernel⟩
  obtain ⟨r, h, hr⟩ := of_holds (p := fun (r : Obj TV × Dom TV) => isNull (oget r.1 "value") &&
      decide (Others htmlIdl (tag "input") "value" [.value] r.1) &&
      decide (Others htmlIdl (tag "input") "value" [defaultSlot (tag "input")] r.1))
    (r := spreadApply tiny htmlIdl (tag "input") [("title", .str "t"), ("value", .str "a")]
      [("title", .str "u")] { value := some "a" }) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨r.1, r.2, h, of_isNull hr.1.1, hr.1.2, hr.2⟩

/-- `input_unchanged`: a `value` that stays undefined and a `checked` that stays null, next to a `title` that changes; the
    user has entered `x` and checked the box in between, and the element has a content attribute `value`. -/
example : ∃ next d', spreadApply tiny htmlIdl (tag "input") [("value", .undef), ("checked", .null), ("title", .str "t")]
      [("value", .undef), ("checked", .null), ("title", .str "u")]
      { attrs := [((false, "value"), "d")], value := some "x", checked := some true } = .ok (next, d') ∧
    oget next "value" = some .undef ∧ oget next "checked" = some .null ∧
    Others htmlIdl (tag "input") "value" [.value, defaultSlot (tag "input")] next ∧
    Others htmlIdl (tag "input") "checked" [.checked, .attr (false, "checked")] next ∧
    d'.value = some "x" ∧ d'.checked = some true := by
  obtain ⟨r, h, hr⟩ := of_holds (p := fun (r : Obj TV × Dom TV) =>
      (match oget r.1 "value" with | some .undef => true | _ => false) && isNull (oget r.1 "checked") &&
      decide (Others htmlIdl (tag "input") "value" [.value, defaultSlot (tag "input")] r.1) &&
      decide (Others htmlIdl (tag "input") "checked" [.checked, .attr (false, "checked")] r.1) &&
      decide (r.2.value = some "x") && decide (r.2.checked = some true))
    (r := spreadApply tiny htmlIdl (tag "input") [("value", .undef), ("checked", .null), ("title", .str "t")]
      [("value", .undef), ("checked", .null), ("title", .str "u")]
      { attrs := [((false, "value"), "d")], value := some "x", checked := some true }) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
  refine ⟨r.1, r.2, h, ?_, of_isNull h2, h3, h4, h5, h6⟩
  split at h1
  · assumption
  · cases h1

/-- `input_clear_checked`: `checked` becomes null after it was true. -/
example : (∃ next d', spreadApply tiny htmlIdl (tag "input") [("checked", .bool true)] [("checked", .null)]
      { checked := some true } = .ok (next, d') ∧ oget next "checked" = some .null ∧
      Others htmlIdl (tag "input") "checked" [.checked] next ∧
      Others htmlIdl (tag "input") "checked" [.attr (false, "checked")] next) ∧
    tiny.sameValue (prevOf tiny [("checked", .bool true)] "checked") .null = false := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨r, h, hr⟩ := of_holds (p := fun (r : Obj TV × Dom TV) => isNull (oget r.1 "checked") &&
      decide (Others htmlIdl (tag "input") "checked" [.checked] r.1) &&
      decide (Others htmlIdl (tag "input") "checked" [.attr (false, "checked")] r.1))
    (r := spreadApply tiny htmlIdl (tag "input") [("checked", .bool true)] [("checked", .null)]
      { checked := some true }) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨r.1, r.2, h, of_isNull hr.1.1, hr.1.2, hr.2⟩

/-- `spread_boolean`: `disabled` and `readonly` of an `input`. -/
example : ByProperty htmlIdl (tag "input") "readonly" ∧
    htmlIdl.kind .html "input" (runName .html "readonly") = .bool "readonly" ∧
    akey (tag "input") "readonly" = (false, "readonly") ∧
    Works (tag "input") [("readonly", .bool true)] [("disabled", .num 1), ("readonly", .num 0)] "readonly"
      (propSlots htmlIdl (tag "input") (runName .html "readonly")) ∧
    Works (tag "input") [("readonly", .bool true)] [("disabled", .num 1), ("readonly", .num 0)] "readonly"
      [.attr (false, "readonly")] :=
  ⟨by unfold ByProperty; decide +kernel, by decide +kernel, by decide +kernel,
    works (by unfold Alone Others; decide +kernel) (by decide +kernel),
    works (by unfold Alone Others; decide +kernel) (by decide +kernel)⟩

/-- `spread_selected`: `selected` of an `option` and `autofocus` of an `input`. -/
example : Works (tag "option") [("selected", .str "")] [("selected", .bool false)] "selected"
      (kslots htmlIdl (tag "option") "selected") ∧
    Works (tag "input") [("autofocus", .str "")] [("autofocus", .str "")] "autofocus"
      (kslots htmlIdl (tag "input") "autofocus") :=
  ⟨works (by unfold Alone Others; decide +kernel) (by decide +kernel),
    works (by unfold Alone Others; decide +kernel) (by decide +kernel)⟩

/-- `spread_boolean_string`: `DISABLED` with the empty String. -/
example : domName .html "DISABLED" ∈ booleanNames ∧ htmlIdl.kind .html "input" "autofocus" = .bool "autofocus" ∧
    Works (tag "input") [("DISABLED", .bool false)] [("DISABLED", .str "")] "DISABLED"
      [.attr (akey (tag "input") "DISABLED")] :=
  ⟨by decide +kernel, by decide +kernel, works (by unfold Alone Others; decide +kernel) (by decide +kernel)⟩

/-- `source_last`, `static_text`: `<p {...o} disabled="">`, where `o` has a property `disabled` too. -/
example : itemsValue tiny (fun _ => .ok [("disabled", .bool false)]) [] ([.spread (ReactiveExamples.js "o")] ++
      .attr "disabled" (.text "") :: []) = .ok [("disabled", .bool false), ("disabled", .str "")] := rfl

/-- `spread_class`: an array after a String. -/
example : Works (tag "p") [("class", .str "a")] [("class", .arr [.str "b", .obj [("c", .num 1)]])] "class"
      [.attr (false, "class")] :=
  works (by unfold Alone Others; decide +kernel) (by decide +kernel)
#guard holds (· == some "b c") (tiny.classOf true (.arr [.str "b", .obj [("c", .num 1)]]))
#guard holds (· == some "0") (tiny.classOf false (.num 0))

/-! ## The effect of a start tag -/

open SvelteReactivity (Sig Graph Reachable flush St trueVal)

/-- Values with decidable equality. -/
inductive MV where
  | nul
  | num (n : Nat)
  | str (s : String)
deriving DecidableEq, Inhabited

def mvStr : MV → String
  | .nul => "null"
  | .num n => toString n
  | .str s => s

def M : SCtx MV where
  eval := fun _ _ => .error (.model "replaced")
  text := fun v => .ok (if v = .nul then "" else mvStr v)
  truthy := fun v => v ≠ .nul && v ≠ .num 0 && v ≠ .str ""
  nullish := (· = .nul)
  string? := fun v => match v with
    | .str s => some s
    | _ => none
  list := fun _ => .ok []
  bind := fun _ _ _ => .ok []
  bindParams := fun _ _ _ => .ok []
  sameValueZero := (· = ·)
  strictEq := (· = ·)
  isUndefined := (· = .nul)
  classOf := fun _ v => .ok (if v = .nul then none else some (mvStr v))
  awaitState := fun v => .ok (.value v)
  index := .num
  ofString := .str
  true_ := .num 1
  undefined := .nul
  duplicateKey := .nul
  reset := .nul
  toStr := fun v => .ok (mvStr v)
  toDouble := fun v => .ok (mvStr v)
  sameValue := (· = ·)
  null := .nul
  isFn := fun _ => false
  props := fun _ => .ok []

theorem mlaws : SLaws M where
  same_eq a b h := by simpa [M] using h
  text_nullish v h := by have : v = .nul := by simpa [M] using h
                         subst this; rfl
  text_str v h := by have : v ≠ .nul := by simpa [M] using h
                     simp [M, this]
  str_string v s h := by
    cases v with
    | str t => cases h; rfl
    | _ => cases h
  string_ofString s := rfl
  nullish_ofString s := rfl
  truthy_true := rfl
  truthy_ofString s := by simp [M, bne, BEq.beq, decide_not]
  nullish_null := rfl
  nullish_undefined := rfl
  isUndefined_undefined := rfl
  truthy_nullish v h := by cases v <;> first | rfl | cases h
  string_nullish v h := by cases v <;> first | rfl | cases h
  fn_nullish v h := rfl
  fn_string v h := by cases h
  class_nullish b v h := by have : v = .nul := by simpa [M] using h
                            subst this; rfl

/-- The spread object `{ title: a }`, whose property is source 0. -/
def readO (_ : Js) : Rd MV (R MV (Obj MV)) := .read (.src 0) fun v => .pure (.ok [("title", v)])

def start : List SItem := [.attr "title" (.text "s"), .spread (ReactiveExamples.js "o")]

/-- One `render` effect: that of the start tag `<p title="s" {...o}>`. -/
def G : Graph MV where
  fn := fun _ => .pure .nul
  eff := fun x => if x = 0 then (itemsRd M (fun _ => .pure (.ok .nul)) readO start).toEff else .done
  nEff := 1
  kind := fun _ => .render

theorem acyclic : G.Acyclic := fun _ => trivial
theorem std : G.Std := ⟨rfl, fun _ _ _ h _ _ => by simpa [Graph.derEquals, G] using h⟩

/-- **The hypotheses of `spread_effect` hold** for every flush that ends of this graph; the title is then the value of
    the source, which comes after the static one. -/
example {st st' : St MV} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') (hs : served st' 0 = true) :
    itemsValue { M with eval := fun _ _ => (Rd.pure (.ok .nul) : Rd MV (R MV MV)).eval (trueVal G st'.src) }
      (fun e => (readO e).eval (trueVal G st'.src)) [] start =
        .ok [("title", .str "s"), ("title", SvelteReactivity.oracle (st'.effDeps 0) (.src 0))] :=
  (spread_effect (T := tag "p") (I := htmlIdl) (text := "") (h := []) (next := []) (d := {}) mlaws acyclic std _ _ [] _
    hr n hf (by decide) rfl hs rfl).1

/-- Every such flush with a round limit of at least one ends. -/
example {st : St MV} (hr : Reachable G st) (n : Nat) : ∃ st', flush G (n + 1) st = .ok st' :=
  let ⟨st', h, _⟩ := SvelteReactivity.flush_terminates_no_writes acyclic std (fun _ => rfl)
    (fun x => by
      simp only [G]
      split
      · exact Rd.noWrite_toEff _
      · trivial) (fun _ _ _ h => by cases h) hr n
  ⟨st', h⟩

/-! ## A page with this effect -/

def nx (st : St MV) : St MV := match flush G 3 st with
  | .ok s => s
  | _ => st

theorem nx_ok {st : St MV} (h : (match flush G 3 st with | .ok _ => true | _ => false) = true) :
    flush G 3 st = .ok (nx st) := by
  unfold nx
  split at h
  · rename_i s hs; rw [hs]
  · cases h

/-- The source is `1`, then a write makes it `"x"`, then another source is written. -/
def s0 : St MV := SvelteReactivity.init G fun _ => .num 1
def w1 : St MV := SvelteReactivity.set G (nx s0) 0 (.str "x")
def w2 : St MV := SvelteReactivity.set G (nx w1) 7 (.num 5)

abbrev prog : Rd MV (R MV (Obj MV)) := itemsRd M (fun _ => .pure (.ok .nul)) readO start

/-- The element after a run that evaluated the items `[("title", "s"), ("title", v)]`. -/
def got (prev : Obj MV) (v : MV) (d : Dom MV) : R MV (Obj MV × Dom MV) :=
  spreadApply M htmlIdl (tag "p") prev [("title", .str "s"), ("title", v)] d

def okM {α : Type} (p : α → Bool) (r : R MV α) : Bool := match r with
  | .ok a => p a
  | .error _ => false

theorem of_okM {α : Type} {p : α → Bool} {r : R MV α} (h : okM p r = true) : ∃ a, r = .ok a ∧ p a = true := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

theorem eval_eq {st : St MV} {l : Obj MV} (h : okM (fun o => decide (o = l))
    (prog.eval (SvelteReactivity.oracle (st.effDeps 0))) = true) :
    prog.eval (SvelteReactivity.oracle (st.effDeps 0)) = .ok l := by
  obtain ⟨a, h1, h2⟩ := of_okM h
  rw [h1, of_decide_eq_true h2]

/-- **The hypotheses of `page_current` hold** on a page that is created, updated by a write that changes the title, and
    flushed again after a write that the effect does not depend on, which does not run it (`Page.ran` twice, then
    `Page.idle`). The title is then `"x"`. -/
theorem page_example : ∃ h p d, Page G 0 prog M htmlIdl (tag "p") "" (kslots htmlIdl (tag "p") "title") (nx w2) h p d ∧
    flush G 3 w2 = .ok (nx w2) ∧ served (nx w2) 0 = true ∧ look d.attrs (false, "title") = some "x" := by
  obtain ⟨⟨r, q⟩, h1, h2⟩ := of_okM (p := fun r => decide (look r.2.attrs (false, "title") = some "x"))
    (r := do let (p, d) ← got [] (.num 1) {}; got p (.str "x") d) (by decide +kernel)
  obtain ⟨⟨p, d⟩, ha, hb⟩ := E.bind_ok h1
  have f0 : flush G 3 s0 = .ok (nx s0) := nx_ok (by decide +kernel)
  have f1 : flush G 3 w1 = .ok (nx w1) := nx_ok (by decide +kernel)
  have f2 : flush G 3 w2 = .ok (nx w2) := nx_ok (by decide +kernel)
  have p0 : Page G 0 prog M htmlIdl (tag "p") "" (kslots htmlIdl (tag "p") "title") s0 [] [] {} :=
    .created (.init _) (by decide +kernel) (by decide +kernel)
  have p1 := Page.ran (b := false) (L := [.run 0 false]) p0 f0 (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (.apply .refl ha) (eval_eq (by decide +kernel))
  have p2 := Page.ran (b := false) (L := [.run 0 false]) (p1.set acyclic std 0 (.str "x")) f1 (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (.apply .refl hb) (eval_eq (by decide +kernel))
  have p3 := Page.idle (L := []) (p2.set acyclic std 7 (.num 5)) f2 (by decide +kernel)
    (by simp [SvelteReactivity.Pkg05DerivedEffects06.Touched])
  exact ⟨_, _, _, p3, f2, by decide +kernel, of_decide_eq_true h2⟩

/-- `input_create_value`, `input_create_checked`: a new control with a default and an undefined or null value. -/
example : (∃ next d', spreadApply tiny htmlIdl (tag "input") [] [("value", .null), ("checked", .undef)] {} =
      .ok (next, d') ∧ oget next "value" = some .null ∧ Others htmlIdl (tag "input") "value" [.value] next ∧
      Others htmlIdl (tag "input") "value" [defaultSlot (tag "input")] next ∧
      Others htmlIdl (tag "input") "checked" [.checked] next ∧
      Others htmlIdl (tag "input") "checked" [.attr (false, "checked")] next) := by
  obtain ⟨r, h, hr⟩ := of_holds (p := fun (r : Obj TV × Dom TV) => isNull (oget r.1 "value") &&
      decide (Others htmlIdl (tag "input") "value" [.value] r.1) &&
      decide (Others htmlIdl (tag "input") "value" [defaultSlot (tag "input")] r.1) &&
      decide (Others htmlIdl (tag "input") "checked" [.checked] r.1) &&
      decide (Others htmlIdl (tag "input") "checked" [.attr (false, "checked")] r.1))
    (r := spreadApply tiny htmlIdl (tag "input") [] [("value", .null), ("checked", .undef)] {}) (by decide +kernel)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨r.1, r.2, h, of_isNull hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2⟩

end SvelteRender.Pkg02Markup10.Examples
