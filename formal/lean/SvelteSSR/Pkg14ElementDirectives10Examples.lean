/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: the hypotheses of the theorems of the package can be
  satisfied, and what the theorems exclude can happen in the model.
-/
import SvelteSSR.Pkg14ElementDirectives10Server
import SvelteSSR.Pkg14ElementDirectives10HydrateThm
import SvelteSSR.Pkg14ElementDirectives10Command

namespace SvelteSSR.Pkg14ElementDirectives10.Examples

open SvelteRender (Ns EData)
open SvelteRender.Pkg14ElementDirectives03 (ValidName NoWs)
open SvelteRender.Integ SvelteRender.Pkg14ElementDirectives04
open Cmd (Ex JV Log orc)

/-! ## A program for the server -/

/-- A String. -/
def str (s : String) : Ex := .val (.str s)
/-- `true` with a note in the log. -/
def yes (l : String) : Ex := .note l (.val (.bool true))

/-- `<p class="a b" class:b={false} class:c={true} style="color: red; top: 1px" style:color={"a;b"...}
    use:fail {@attach fail} {...{[Symbol()]: fn, id: 'x'}}>`, with `spread` or without the spread attribute. -/
def items (spread : Bool) : List (It Ex) :=
  [.classAttr false (str "a b"), .classDir "b" (.val (.bool false)), .classDir "c" (yes "c"),
    .styleAttr (str "color: red; top: 1px"), .styleDir "color" (str "blue") false,
    .styleDir "left" (.val .null) false, .use (.fail "use") (some (.fail "arg")), .attach (.fail "attach")] ++
  if spread then [.spread (.obj [(.sym 0, .val (.fn "f")), (.str "id", str "x")])] else []

/-- A component with one element, and another component that renders it with an attachment. -/
def prog (spread : Bool) : Prog Ex :=
  [("Main", ⟨[], [.comp "A" [.attach (.fail "attach"), .prop "x" (str "1")] []]⟩),
    ("A", ⟨[("n", .get (.var "$$props") "x")], [.el .html "p" (some "h") (items spread) [.text (.var "n")]]⟩)]

/-- What `renderHtml` gives. -/
def out (spread : Bool) : String × Log :=
  let r := renderHtml orc orc.own (prog spread) 5 "Main" (.obj []) []
  (match r.1 with
    | .ok s => String.ofList s
    | .error _ => "error", r.2)

-- Nothing of the actions and attachments is evaluated, and the program renders without an exception.
#guard out false = ("<!--[--><p class=\"a h c\" style=\" top: 1px;color:blue;\">1</p><!--]-->", ["c"])
#guard out true = ("<!--[--><p id=\"x\" class=\"a h c\" style=\" top: 1px;color:blue;\">1</p><!--]-->", ["c"])

theorem starts_prog : startsP (prog false) = [⟨.html, false, some "h", items false⟩] := rfl

theorem valid {n : String} (h : (n.toList.isEmpty || n.toList.any SvelteRender.isAsciiWs) = false) : ValidName n := by
  rw [Bool.or_eq_false_iff] at h
  refine ⟨fun e => ?_, fun c hc => Bool.eq_false_iff.mpr fun h' => ?_⟩
  · rw [e] at h; cases h.1
  · exact Bool.eq_false_iff.mp h.2 (List.any_eq_true.mpr ⟨c, hc, h'⟩)

/-- The hypothesis of `server_class`. -/
example : ∀ st ∈ startsP (prog false), ClassesOK st := by
  intro st h
  rw [starts_prog, List.mem_singleton] at h; subst h
  refine ⟨by decide, fun d hd => ?_, fun h hh => ?_⟩
  · have : d.1 ∈ ["b", "c"] := List.mem_map_of_mem (f := (·.1)) hd
    rcases List.mem_cons.mp this with h | h
    · rw [h]; exact valid (by decide)
    · rw [List.mem_singleton.mp h]; exact valid (by decide)
  · cases hh; exact valid (by decide)

theorem name_ok {n : String} (h : (match n.toList with
    | c :: cs => (SvelteRender.Integ.CssTok.nameChar c && !c.isDigit) && cs.all SvelteRender.Integ.CssTok.nameChar
    | [] => false) = true) : NameOK n := by
  split at h
  · rename_i c cs e
    rw [Bool.and_eq_true] at h
    exact ⟨c, cs, e, h.1, List.all_eq_true.mp h.2⟩
  · cases h

/-- The hypothesis of `server_style`. -/
example : ∀ st ∈ startsP (prog false), StylesOK st := by
  intro st h
  rw [starts_prog, List.mem_singleton] at h; subst h
  intro d hd
  have : d.1 ∈ ["color", "left"] := List.mem_map_of_mem (f := (·.1)) hd
  rcases List.mem_cons.mp this with h | h
  · rw [h]; exact name_ok (by decide)
  · rw [List.mem_singleton.mp h]; exact name_ok (by decide)

/-- The class and the style that the output has for the items `is` of a `p` element. -/
def classStyle (is : List (It Ex)) : Option (Option String × Option String) :=
  match (evalTag orc orc.own .html false [] is).run [] with
  | (.ok t, _) => some (attrOf classKey (attrsOut none t), attrOf styleKey (attrsOut none t))
  | _ => none

/-- An object with a class and a style. -/
def objCS (c s : JV) : Ex := .obj [(.sym 0, .val (.fn "f")), (.str "class", .val c), (.str "style", .val s)]

-- The base is the last property of the merged object, from an attribute or from a spread attribute.
#guard classStyle [.classAttr false (str "a"), .spread (objCS (.str "c b") (.str "top: 1px")),
  .classDir "c" (.val (.bool false)), .styleDir "color" (str "red") false] = some (some "b", some "top: 1px;color:red;")
#guard classStyle [.spread (objCS (.str "b") (.str "top: 1px")), .classAttr false (.val .null), .styleAttr (.val .null),
  .classDir "c" (yes "c"), .styleDir "color" (str "red") false] = some (some "c", some "color:red;")
#guard lastOf "a" [("a", 1), ("b", 2), ("a", 3)] = some 3

/-- Whether a String is a base that `server_style` is about. -/
def baseOK (s : String) : Bool := clean s.toList && closes [] (tk s.toList)
/-- Whether a String is a value that `server_style` is about. -/
def valueOK (v : String) : Bool :=
  clean v.toList && decide (runSt [] (tk v.toList) = some []) && !(valuePrio (tk v.toList)).2

theorem baseOK_iff {s : String} : BaseOK (some s) ↔ baseOK s = true := by
  unfold BaseOK baseOK
  rw [Bool.and_eq_true]
  exact ⟨fun h => h s rfl, fun h t e => by cases e; exact h⟩
theorem valueOK_iff {v : String} : ValueOK v ↔ valueOK v = true := by
  unfold ValueOK valueOK
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

#guard baseOK "color: red; /* a; b: c */ background: url(x;y) \"/*\"; --x: {a: b; c}; TOP: 1px !important"
#guard !baseOK "color: red; /* a"
#guard !baseOK "color: (red"
#guard valueOK "url(a;b) /* ; */ \"x;y\""
#guard !valueOK "red; top: 1px"
#guard !valueOK "red !important"

example : BaseOK none := fun _ h => by cases h
example : BaseOK (some "") := fun s h => by cases h; exact ⟨by decide, by decide⟩
example : ValueOK "" := ⟨by decide, by decide, by decide⟩

/-! ## A page for hydration -/

open SvelteRender.Pkg14ElementDirectives09

/-- No attributes. -/
def data (_ : Bool) : EData Unit := ⟨[], none, none, []⟩

/-- `<div use:a><b {@attach s ? f : g}></b></div>{#if s}<i use:c></i>{/if}`. -/
def page : T Unit Bool :=
  .seq (.el false .html "div" data [⟨false, fun _ => some "a"⟩]
      (.el false .html "b" data [⟨true, fun s => some (if s then "f" else "g")⟩] .nil))
    (.block (fun s => if s then [(.branch 0, s)] else []) (fun _ => .el false .html "i" data [⟨false, fun _ => some "c"⟩] .nil))

/-- The document that the server renders. -/
def doc (s : Bool) : List Hyd.HN × Nat := Hyd.docOf (serList (Hyd.serve page s))

/-- The calls and teardowns of a log: the function and the identity of the element. -/
def shown (l : List (Entry Unit)) : List (String × Nat) := l.filterMap fun e => match e.ev with
  | .call u => some (u.label, u.id)
  | .tear u => some ("~" ++ u.label, u.id)
  | _ => none

-- The document has the elements 0 (`div`), 1 (`b`) and 2 (`i`).
#guard (doc true).2 = 3
#guard wfList (L := Unit) .html (Hyd.serve page true)
#guard ((Hyd.hydrateRun page true (doc true).1 (doc true).2 []).map (shown ·.st.log)) = some [("f", 1), ("a", 0), ("c", 2)]
-- After a change the attachment is applied again to the element of the document, and a new element has a new identity.
#guard ((Hyd.hydrateRun page true (doc true).1 (doc true).2 [false, true]).map (shown ·.st.log)) =
  some [("f", 1), ("a", 0), ("c", 2), ("~f", 1), ("~c", 2), ("g", 1), ("~g", 1), ("f", 1), ("c", 3)]
-- A document for another scope does not fit: hydration can fail in the model.
#guard (Hyd.hydratePage page true (doc false).1 (doc false).2).isNone

example : Hyd.Same page true true := Hyd.same_refl _ _
example : ¬Hyd.Same page true false := fun h => h.2

end SvelteSSR.Pkg14ElementDirectives10.Examples
