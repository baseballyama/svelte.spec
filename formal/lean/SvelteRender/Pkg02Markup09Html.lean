/-
  Annex D.6 (SvelteRender), work package 02-markup-09: the parameters of `Pkg02Markup09.lean` in the
  executable.

  `htmlIdl` is the interface description of the HTML elements that the command `render-attributes` accepts:
  the properties whose names an attribute can have (HTML, "Reflecting content attributes in IDL attributes" and
  the definitions of each element). A property that is not listed counts as missing, so that a value which is
  not a String is set with setAttribute; the names with a property setter that are not listed are outside the
  model. `tiny` are the values of the tiny language (`SvelteRender/Tiny.lean`); `.host n` is the function
  `() => n`. `tiny_laws` and `htmlIdl_sanitize` discharge the hypotheses `Laws` and `Idl.SanIdem`.
-/
import SvelteRender.Pkg02Markup09
import SvelteRender.Tiny

namespace SvelteRender.Pkg02Markup09

open SvelteCore

/-! ## Interfaces -/

/-- The event handler properties of the command. -/
def handlerNames : List String :=
  ["onclick", "oninput", "onchange", "onfocus", "onblur", "onkeydown", "onkeyup", "onload", "onerror",
   "onmouseenter", "onpointerdown", "ontouchstart", "onwheel"]

/-- The properties of `HTMLElement`, `Element` and the mixins that every HTML element has. -/
def commonProps : List (String × PKind) :=
  [("hidden", .bool "hidden"), ("title", .str "title"), ("lang", .str "lang"), ("dir", .str "dir"),
   ("id", .str "id"), ("slot", .str "slot"), ("autofocus", .bool "autofocus"),
   ("translate", .flag "translate" "yes" "no"), ("draggable", .flag "draggable" "true" "false"),
   ("spellcheck", .flag "spellcheck" "true" "false"), ("inert", .bool "inert")]

/-- The boolean properties of the elements, with the attributes that they reflect. -/
def boolProps : List (List String × List (String × String)) :=
  [(["input"], [("disabled", "disabled"), ("readOnly", "readonly"), ("required", "required"),
     ("multiple", "multiple"), ("formNoValidate", "formnovalidate")]),
   (["textarea"], [("disabled", "disabled"), ("readOnly", "readonly"), ("required", "required")]),
   (["select"], [("disabled", "disabled"), ("required", "required"), ("multiple", "multiple")]),
   (["button"], [("disabled", "disabled"), ("formNoValidate", "formnovalidate")]),
   (["option", "optgroup", "fieldset"], [("disabled", "disabled")]),
   (["form"], [("noValidate", "novalidate")]),
   (["details", "dialog"], [("open", "open")]),
   (["ol"], [("reversed", "reversed")]),
   (["img"], [("isMap", "ismap")]),
   (["audio", "video"], [("autoplay", "autoplay"), ("controls", "controls"), ("loop", "loop")]),
   (["video"], [("playsInline", "playsinline"), ("disablePictureInPicture", "disablepictureinpicture")])]

/-- The other properties of the elements. -/
def otherProps : List (List String × List (String × PKind)) :=
  [(["input", "textarea"], [("value", .value), ("defaultValue", .defaultValue), ("placeholder", .str "placeholder"),
     ("name", .str "name")]),
   (["input"], [("checked", .checked), ("defaultChecked", .defaultChecked), ("indeterminate", .own)]),
   (["option", "button", "data", "param"], [("value", .str "value")]),
   (["progress", "meter", "li"], [("value", .num "value")]),
   (["audio", "video"], [("muted", .own), ("volume", .own), ("srcObject", .own)]),
   (["a"], [("href", .str "href"), ("target", .str "target"), ("rel", .str "rel")]),
   (["img"], [("alt", .str "alt")])]

/-- The kinds of the properties (HTML; SVG 2; MathML Core). -/
def htmlKind (ns : Ns) (tag p : String) : PKind :=
  if handlerNames.contains p then .own
  else if ns != .html then (if p == "autofocus" then .bool "autofocus" else .none)
  else match commonProps.lookup p with
    | some k => k
    | .none => match boolProps.findSome? fun (ts, ps) => if ts.contains tag then ps.lookup p else .none with
      | some a => .bool a
      | .none => (otherProps.findSome? fun (ts, ps) => if ts.contains tag then ps.lookup p else .none).getD .none

/-! ## Value sanitization -/

/-- ASCII whitespace. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\x0c' || c == '\r'

/-- Strip newlines. -/
def noLines (cs : List Char) : List Char := cs.filter fun c => c != '\n' && c != '\r'

/-- Strip leading and trailing ASCII whitespace. -/
def trimWs (cs : List Char) : List Char := ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

/-- Digits, at least one. -/
def digits (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

/-- Digits, with an optional `-` before them. -/
def signed (cs : List Char) : Bool := match cs with
  | '-' :: r => digits r
  | r => digits r

/-- A valid floating-point number without an exponent. -/
def validNumber (cs : List Char) : Bool :=
  let (a, b) := cs.span (· != '.')
  match b with
  | [] => signed a
  | _ :: f => (a.isEmpty || a == ['-'] || signed a) && digits f

/-- The value sanitization algorithm for the types of the command (HTML, "States of the type attribute"). The
    types `range`, `color` and those of dates are outside the command. -/
def htmlSanitize (type s : String) : String :=
  if ["text", "search", "tel", "password"].contains type then String.ofList (noLines s.toList)
  else if ["url", "email"].contains type then String.ofList (trimWs (noLines s.toList))
  else if type == "number" then (if validNumber s.toList then s else "")
  else s

/-- The interfaces of the command. -/
def htmlIdl : Idl where
  kind := htmlKind
  foreign n := ["xlink:actuate", "xlink:arcrole", "xlink:href", "xlink:role", "xlink:show", "xlink:title",
    "xlink:type"].contains n
  ownValue t := !["hidden", "submit", "image", "reset", "button", "checkbox", "radio", "file"].contains t
  sanitize := htmlSanitize

theorem noLines_idem (cs : List Char) : noLines (noLines cs) = noLines cs := by simp [noLines]

theorem dropWhile_head {p : Char → Bool} : ∀ (l : List Char) (c : Char) (r : List Char),
    l.dropWhile p = c :: r → p c = false
  | [], _, _, h => by cases h
  | x :: l, c, r, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_head l c r h
    · rename_i hx; cases h; simpa using hx

theorem dropWhile_fix {p : Char → Bool} {l : List Char} (h : ∀ c r, l = c :: r → p c = false) :
    l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons c r => rw [List.dropWhile_cons, h c r rfl]; rfl

theorem dropWhile_twice (p : Char → Bool) (l : List Char) : (l.dropWhile p).dropWhile p = l.dropWhile p :=
  dropWhile_fix fun c r h => dropWhile_head l c r h

theorem trimWs_idem (cs : List Char) : trimWs (trimWs cs) = trimWs cs := by
  unfold trimWs
  have h : ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse.dropWhile isWs =
      ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse := by
    refine dropWhile_fix fun c r hc => ?_
    obtain ⟨pre, hp⟩ := List.dropWhile_suffix (l := (cs.dropWhile isWs).reverse) isWs
    have h1 : cs.dropWhile isWs = c :: (r ++ pre.reverse) := by
      have := congrArg List.reverse hp
      rw [List.reverse_append, List.reverse_reverse, hc] at this
      rw [← this]; rfl
    exact dropWhile_head cs _ _ h1
  rw [h, List.reverse_reverse, dropWhile_twice]

theorem trimWs_sub (cs : List Char) : ∀ c ∈ trimWs cs, c ∈ cs := by
  intro c h
  unfold trimWs at h
  exact (List.dropWhile_sublist _).mem (List.mem_reverse.mp ((List.dropWhile_sublist _).mem (List.mem_reverse.mp h)))

theorem noLines_trim (cs : List Char) : noLines (trimWs (noLines cs)) = trimWs (noLines cs) := by
  refine List.filter_eq_self.mpr fun c h => ?_
  have := trimWs_sub _ c h
  exact (List.mem_filter.mp this).2

/-- The sanitization of the command is idempotent. -/
theorem htmlIdl_sanitize : htmlIdl.SanIdem := by
  intro t s
  show htmlSanitize t (htmlSanitize t s) = htmlSanitize t s
  unfold htmlSanitize
  split
  · simp [noLines_idem]
  · split
    · simp [noLines_trim, trimWs_idem]
    · split
      · by_cases h : validNumber s.toList = true
        · simp [h]
        · have h0 : validNumber "".toList = false := by decide
          simp [h]
      · rfl

/-! ## Values -/

/-- ToString of a value of the command. -/
def tinyStr : Tiny.TV → String
  | .host n => s!"() => {n}"
  | v => Tiny.toStr v

/-- The number that a numeric property writes: integers, and Strings with a decimal integer. An assignment of
    another value throws a `TypeError` in the DOM or gives a number outside the tiny language. -/
def tinyDouble (v : Tiny.TV) : R Tiny.TV String := match v with
  | .num n => pure (toString n)
  | .bool b => pure (if b then "1" else "0")
  | .null => pure "0"
  | .str s => match s.toInt? with
    | some n => pure (toString n)
    | .none => if s == "" then pure "0" else throw (.model s!"the number of '{s}'")
  | _ => throw (.model "the number of a value that is not a primitive")

/-- The values of the command. -/
def tiny : ACtx Tiny.TV :=
  { Tiny.ctx with
    text := fun v => if isNullish Tiny.oracle v then pure "" else pure (tinyStr v)
    toStr := fun v => pure (tinyStr v)
    toDouble := tinyDouble
    string? := fun v => match v with
      | .str s => some s
      | _ => .none
    sameValue := Tiny.strictEq }

/-- The values of the command satisfy the facts of ECMA-262 that the theorems use. -/
theorem tiny_laws : Laws tiny where
  same_eq a b h := by
    cases a <;> cases b <;> simp_all [tiny, Tiny.strictEq]
  text_nullish v h := by
    have h : isNullish Tiny.oracle v = true := h
    simp only [tiny, h, ↓reduceIte]; rfl
  text_str v h := by
    have h : isNullish Tiny.oracle v = false := h
    simp only [tiny, h, Bool.false_eq_true, ↓reduceIte]
  str_string v s h := by
    cases v with
    | str t =>
      cases h
      show Except.ok (tinyStr (.str s)) = .ok s
      simp [tinyStr, Tiny.toStr]
    | _ => cases h
  string_ofString s := rfl
  nullish_ofString s := rfl
  truthy_true := rfl
  truthy_ofString s := by
    show Tiny.toBoolean (.str s) = _
    simp [Tiny.toBoolean]

end SvelteRender.Pkg02Markup09
