/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: the hypotheses of the theorems of
  `Pkg14ElementDirectives08Reqs.lean` and `...Comp.lean` can be satisfied, with the oracle of the subcommand
  `component-attachments` and both forms of the property of an attach tag.
-/
import SvelteRender.Pkg14ElementDirectives08Command
import SvelteRender.Pkg14ElementDirectives08More

namespace SvelteRender.Pkg14ElementDirectives08.Examples

open SvelteCore SvelteRender.Tiny
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Phase callClean)

/-- A function that returns `r`. -/
def fn (l : String) (r : TV := .undef) : TV := .obj [("fn", .str l), ("ret", r)]

/-- An attachment that returns a function. -/
def att (l : String) : TV := fn l (fn ("undo " ++ l))

/-- An attachment that returns a function that throws. -/
def bad (l : String) : TV := fn l (.obj [("fn", .str "undo"), ("throws", .str "boom")])

/-- `<Outer x={x} {@attach f} {@attach f} />`; the component Outer has `<Inner {...rest} />` and an element that
    does not spread its props; the component Inner has an element with `{...$$props}`. -/
def T : Tmpl Js where
  comps := [⟨none, [.part (.attr "x" (js "x")), .attach (js "f"), .attach (js "f")]⟩, ⟨some 0, [.part (.view (.rest ["x"]))]⟩]
  hosts := [⟨1, [.view .dollarProps]⟩, ⟨0, [.attr "x" (js "x")]⟩]

/-- `<Comp />` with an element `{...o}`. -/
def TO : Tmpl Js := ⟨[⟨none, []⟩], [⟨0, [.obj (js "o")]⟩]⟩

/-- The variables. -/
def scope (f : TV) (o : TV := .undef) : Scope TV := [("f", .val f), ("x", .val (.num 1)), ("o", .val o)]

/-- A page with `T`. -/
def page (lazy : Bool) (f : TV) (as : List (Act TV)) (b : Bool := false) (T : Tmpl Js := T) (o : TV := .undef) :
    Page TV Nat × List (Option (Err TV)) :=
  run (world lazy) b .runes T (scope f o) 0 firstKey as

/-- Which operations ended without an exception, and whether the elements are in the document. -/
def quiet (r : Page TV Nat × List (Option (Err TV))) : List Bool × Bool := (r.2.map (·.isNone), r.1.phase == .shown)

/-- The numbers of the calls of attachments and of returned functions, for an attachment. -/
def counts (p : Page TV Nat) (x : Nat × Nat) : Nat × Nat :=
  ((p.logAt x).countP (fun e => match e with | .call .. => true | _ => false),
    (p.logAt x).countP (fun e => match e with | .clean .. => true | _ => false))

/-- `component_spread`, `component_prop`, `key_mount`: a mount without an exception; the first element receives
    both attach tags (through a rest object and `$$props`), the second one none (`component_unused`). -/
example : quiet (page false (att "a") []) = ([true], true) ∧ quiet (page true (att "a") []) = ([true], true) ∧
    ((number T).1.hosts.map (receives (number T).1 1)) = [true, false] ∧
    ((number T).1.hosts.map (receives (number T).1 2)) = [true, false] ∧
    counts (page false (att "a") []).1 (0, 11) = (1, 0) ∧ counts (page false (att "a") []).1 (1, 11) = (0, 0) ∧
    ((number T).1.sites.filter (·.att)).map (·.n) = [1, 2] := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

theorem all_none {r : List (Option (Err TV))} (h : r.all (·.isNone) = true) : ∀ e ∈ r, e = none := by
  intro e he
  simpa using List.all_eq_true.mp h e he

/-- `Steady` pages exist, for both forms, also after an assignment and after another component has taken the
    place of the first one. -/
example (lazy : Bool) : Steady (world lazy) firstKey (page lazy (att "a") [.write [("x", .num 2)], .swap T]).1 :=
  steady_run compLaws _ _ _ _ _ _ _ (by cases lazy <;> exact all_none (by rfl)) (by cases lazy <;> rfl)

/-- `component_update`: `f` is read by the expression of the tag, and has another value; the attachment is
    called again after its cleanup. -/
example (lazy : Bool) : quiet (page lazy (att "a") [.write [("f", att "b")]]) = ([true, true], true) ∧
    counts (page lazy (att "a") [.write [("f", att "b")]]).1 (0, 11) = (2, 1) ∧
    counts (page lazy (att "a") [.write [("f", .null)]]).1 (0, 11) = (1, 1) := by
  cases lazy <;> refine ⟨by rfl, by rfl, by rfl⟩

example : (number T).1.sites.map (stale (world false) ["f"]) = [false, true, true, false] ∧
    compOracle.isStrictlyEqual (att "b") (att "a") = false ∧
    ((page false (att "a") []).1.vals 1 matches .js _) = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- `component_stable`: only `x` changes, which neither the expression of the tag nor the attachment reads. -/
example (lazy : Bool) : quiet (page lazy (att "a") [.write [("x", .num 2)], .write [("x", .num 3)]]) = ([true, true, true], true) ∧
    ((number T).1.sites.map (stale (world lazy) ["x"])) = [true, false, false, true] ∧
    ((page lazy (att "a") []).1.kidAt (0, 11)).map (·.own) = some [] ∧
    counts (page lazy (att "a") [.write [("x", .num 2)], .write [("x", .num 3)]]).1 (0, 11) = (1, 0) := by
  cases lazy <;> refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- `component_destroy` and `component_swap`. -/
example (lazy : Bool) : quiet (page lazy (att "a") [.remove]) = ([true, true], false) ∧
    counts (page lazy (att "a") [.remove]).1 (0, 11) = (1, 1) ∧
    quiet (page lazy (att "a") [.swap T]) = ([true, true], true) ∧
    counts (page lazy (att "a") [.swap T]).1 (0, 11) = (1, 1) ∧ counts (page lazy (att "a") [.swap T]).1 (2, 15) = (1, 0) := by
  cases lazy <;> refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- An object with the value `v` under an attachment key. -/
def obj (v : TV) (r : Int := 1) : TV := .obj [("@att0", v), ("data-r", .num r)]

/-- The value under the key in the previous merged object. -/
def under (p : Page TV Nat) : Option Bool :=
  ((p.hosts[0]?.bind (·.obj)).bind (fun o => getP o (.att 0))).map (truthy (world false))

/-- `key_update_same`, `key_update_other`, `key_update_falsy`: the same value next to another property that
    changes; another value; a falsy value and no property; and the first value again after that. -/
example : under (page false .undef [] (T := TO) (o := obj (att "a"))).1 = some true ∧
    counts (page false .undef [.write [("o", obj (att "a") 2)]] (T := TO) (o := obj (att "a"))).1 (0, 0) = (1, 0) ∧
    counts (page false .undef [.write [("o", obj (att "b"))]] (T := TO) (o := obj (att "a"))).1 (0, 0) = (2, 1) ∧
    counts (page false .undef [.write [("o", obj .null)]] (T := TO) (o := obj (att "a"))).1 (0, 0) = (1, 1) ∧
    counts (page false .undef [.write [("o", .obj [])]] (T := TO) (o := obj (att "a"))).1 (0, 0) = (1, 1) ∧
    counts (page false .undef [.write [("o", .obj [])], .write [("o", obj (att "a"))]] (T := TO) (o := obj (att "a"))).1
      (0, 0) = (2, 1) := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

/-- `key_update_throws`, `component_stable_throws`: the function that the attachment returned throws. In an
    error boundary the element is destroyed and the new value is not called. -/
example : ((page false .undef [] true TO (obj (bad "a"))).1.kidAt (0, 0)).map (·.clean.isSome) = some true ∧
    (page false .undef [.write [("o", obj (att "b"))]] true TO (obj (bad "a"))).1.phase = .gone ∧
    counts (page false .undef [.write [("o", obj (att "b"))]] true TO (obj (bad "a"))).1 (0, 0) = (1, 1) ∧
    quiet (page false .undef [.write [("o", obj (att "b"))]] false TO (obj (bad "a"))) = ([true, false], true) ∧
    counts (page false .undef [.write [("o", obj (att "b"))]] false TO (obj (bad "a"))).1 (0, 0) = (1, 1) := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩

example : ((callClean compOracle (hostH []) (some (.obj [("fn", .str "undo"), ("throws", .str "boom")])) 0).2.2.isSome) = true := by rfl

/-- `Object.keys` of the props of the component with the attach tags lists the attribute only
    (`component_prop`), although the object has two more keys. -/
example : objectKeys (propsAt (propsOf (world false) (page false (att "a") []).1.vals 10 (number T).1.comps) (some 0)) = ["x"] ∧
    (propsAt (propsOf (world false) (page false (att "a") []).1.vals 10 (number T).1.comps) (some 0)).length = 3 := by
  refine ⟨by rfl, by rfl⟩

/-- `key_spread`: an own property of the value of a spread attribute under an attachment key, which comes last. -/
example : ownT (obj (att "a")) = [] ++ (.att 0, att "a") :: [(.str "data-r", .num 1)] ∧
    (number TO).1.hosts.map (·.parts.length) = [1] := by
  refine ⟨by rfl, by rfl⟩

/-- `key_update_throws_flush`: a returned function that throws whatever the variables and the heap are. -/
example : ∀ sc h, (callClean compOracle (hostH sc) (some (.obj [("fn", .str "undo"), ("throws", .str "boom")])) h).2.2 ≠ none := by
  intro sc h he
  cases he

/-- `component_never`: a component that has an element with other spreads only, and passes nothing on. -/
def TU : Tmpl Js := ⟨[⟨none, [.attach (js "f")]⟩], [⟨0, [.obj (js "o")]⟩]⟩

example : ∀ e ∈ (page false (att "a") [.write [("f", att "b")]] (T := TU)).1.log, e.id.2 ≠ firstKey + 0 := by
  refine component_never _ _ _ _ _ _ _ (world_old false) ?_
  intro g hg ⟨w, hw⟩
  have hg : g ∈ (number TU).1.hosts := hg
  cases List.mem_singleton.mp hg
  cases List.mem_singleton.mp hw

end SvelteRender.Pkg14ElementDirectives08.Examples
