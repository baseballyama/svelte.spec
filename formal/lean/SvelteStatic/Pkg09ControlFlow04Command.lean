/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: the subcommand `check-blocks` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: one object, or an array of objects, with the fields of the input of `check-unified`.
  Output:

  * `mode`, and `diagnostics`, the list `checkBlocks`;
  * `blocks`: for every `{#if}`, `{#each}`, `{#await}` and `{#key}` block of the template its span,
    `openings`, the number of white-space characters between `{` and `#` or `:` for each of its tags
    that the opening-whitespace requirements name (`Opened`; null if the source text at the span has
    another form), and `alone` (`Alone`);
  * `contexts`: for every context pattern whether no reference and no class name is at its span
    (`NoNameAt`);
  * `distinct`: whether the declarations of the template are at distinct positions
    (`DistinctDeclarations`);
  * `noClassName`: whether no unresolved name of a class expression starts with `$`, so that
    `NoClassNameAt` holds at every position.

  These are the hypotheses of the theorems of the package, for the input.
-/
import SvelteStatic.Pkg09ControlFlow04Rest
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg09ControlFlow04

open SvelteCore SvelteStatic.Unified SvelteStatic.Es SvelteStatic.A11y

/-- The nodes of the template, at any depth (sec-fragments). -/
def allNodes (u : UInput) (c : Component) : List Node :=
  (fragVisits (uSt u.groups u.syntax u.static) c).flatMap (·.nodes)

theorem mem_allNodes (u : UInput) (c : Component) (n : Node) : n ∈ allNodes u c ↔ InTree u c n := by
  unfold allNodes; rw [List.mem_flatMap]; exact occurs_iff

/-- `NoClassNameAt` as evaluated by `check-blocks`. -/
def noClassAt (u : UInput) (c : Component) (sp : Span) : Bool :=
  (classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c).all
    (fun r => decide (r.ref.span ≠ sp))

theorem noClassAt_sound {u : UInput} {c : Component} {sp : Span} (h : noClassAt u c sp = true) :
    NoClassNameAt u c sp := fun r hr => by
  simpa using List.all_eq_true.mp h r hr

/-- `NoClassNameAt` at every span: no name of a class expression starts with `$` and does not resolve. -/
def noClassNames (u : UInput) (c : Component) : Bool :=
  (classRefOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c).isEmpty

theorem noClassNames_sound {u : UInput} {c : Component} (h : noClassNames u c = true) (sp : Span) :
    NoClassNameAt u c sp := fun r hr => by
  unfold noClassNames at h
  rw [List.isEmpty_iff.mp h] at hr
  cases hr

/-- `NoNameAt` as evaluated by `check-blocks`. -/
def noNameAt (u : UInput) (c : Component) (sp : Span) : Bool :=
  (refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c).all
    (fun r => decide (r.ref.span ≠ sp)) && noClassAt u c sp

theorem noNameAt_sound {u : UInput} {c : Component} {sp : Span} (h : noNameAt u c sp = true) :
    NoNameAt u c sp := by
  unfold noNameAt at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun r hr => by simpa using List.all_eq_true.mp h.1 r hr, noClassAt_sound h.2⟩

/-- `Alone` as evaluated by `check-blocks`, for a node of the template. -/
def aloneAt (u : UInput) (c : Component) (sp : Span) : Bool :=
  ((allNodes u c).filter (fun m => decide (nodeSpan m = sp))).length == 1 && noClassAt u c sp

theorem aloneAt_sound {u : UInput} {c : Component} {n : Node} (hn : InTree u c n)
    (h : aloneAt u c (nodeSpan n) = true) : Alone u c n := by
  unfold aloneAt at h
  rw [Bool.and_eq_true, beq_iff_eq, List.length_eq_one_iff] at h
  obtain ⟨⟨x, hx⟩, hc⟩ := h
  have hone : ∀ m, InTree u c m → nodeSpan m = nodeSpan n → m = x := by
    intro m hm hs
    have : m ∈ (allNodes u c).filter (fun m => decide (nodeSpan m = nodeSpan n)) :=
      List.mem_filter.mpr ⟨(mem_allNodes u c m).mpr hm, by simpa using hs⟩
    rw [hx] at this
    exact List.mem_singleton.mp this
  exact ⟨hn, fun m hm hs => (hone m hm hs).trans (hone n hn rfl).symm, noClassAt_sound hc⟩

/-- The white space of `Opened`, if the source text at the span has this form. -/
def openedWith (src : String) (sp : Span) (sigil : Char) : Option (List Char) :=
  match src.toList.drop sp.start with
  | '{' :: l =>
    if (l.dropWhile isJsWhitespace).head? = some sigil then some (l.takeWhile isJsWhitespace) else none
  | _ => none

theorem openedWith_sound {src : String} {sp : Span} {sigil : Char} {ws : List Char}
    (h : openedWith src sp sigil = some ws) : Opened src sp sigil ws := by
  unfold openedWith at h
  split at h
  · rename_i l hl
    split at h
    · rename_i hs
      cases h
      obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hs
      refine ⟨src.toList.take sp.start, rest, ?_, ?_, fun ch hc => ?_⟩
      · rw [← hr, List.takeWhile_append_dropWhile, ← hl, List.take_append_drop]
      · rw [List.length_take]
        have : (src.toList.drop sp.start).length ≠ 0 := by rw [hl]; simp
        rw [List.length_drop] at this
        omega
      · have := List.all_takeWhile (p := isJsWhitespace) (l := l)
        exact List.all_eq_true.mp this ch hc
    · cases h
  · cases h

/-- The span of a block and the spans of its tags in which white space after `{` counts, each with
    the characters that may follow the white space (if.opening-whitespace, each.opening-whitespace,
    key.opening-whitespace, await.opening-whitespace). -/
def tagsOf : Node → Option (Span × List (Span × List Char))
  | .ifBlock b => some (b.span, b.branches.map (fun br => (br.span, ['#', ':'])))
  | .eachBlock b => some (b.span, [(b.span, ['#'])])
  | .keyBlock b => some (b.span, [(b.span, ['#'])])
  | .awaitBlock b => some (b.span, (b.span, ['#']) ::
      (b.thenClause.toList ++ b.catchClause.toList).filterMap (fun cl =>
        if cl.pattern.isSome && !cl.inOpeningTag then some (cl.span, [':']) else none))
  | _ => none

/-- The output of `check-blocks` for one input. -/
def runBlocksOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let renderer : RendererOption ← fieldD j "renderer" .unset
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let u : UInput :=
    ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩
  let c := i.component
  let nodes := allNodes u c
  let contexts := nodes.filterMap (fun | .eachBlock b => b.context.map (·.span) | _ => none)
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.ctx c).mode),
     ("diagnostics", Lean.Json.arr ((checkBlocks u c).map UDiag.toJson).toArray),
     ("blocks", Lean.Json.arr ((nodes.filterMap tagsOf).map (fun (sp, tags) => Lean.Json.mkObj
       [("span", Lean.toJson sp),
        ("openings", Lean.Json.arr (tags.map (fun (t, chars) =>
          match chars.findSome? (openedWith c.source t) with
          | some ws => Lean.toJson ws.length
          | none => Lean.Json.null)).toArray),
        ("alone", Lean.toJson (aloneAt u c sp))])).toArray),
     ("contexts", Lean.Json.arr (contexts.map (fun sp => Lean.toJson (noNameAt u c sp))).toArray),
     ("distinct", Lean.toJson (decide
       (Pkg03Scoping01.DistinctDeclarations (uSt u.groups u.syntax u.static) c))),
     ("noClassName", Lean.toJson (noClassNames u c))]

/-- The subcommand `check-blocks` (sec-annex-d-core-executable). -/
def checkBlocksCommand : Command where
  name := "check-blocks"
  summary := "check-unified with each.bind-rest decided on the syntax trees of the context " ++
    "patterns, and the hypotheses about the blocks of the template: the white space after `{`, " ++
    "the spans and the positions of the declarations (input: the fields of check-unified, or an " ++
    "array of them)"
  run := runEach runBlocksOne

end SvelteStatic.Pkg09ControlFlow04
