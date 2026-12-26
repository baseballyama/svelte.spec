/-
  Annex D.7 (SvelteSSR), work package 12-events-07: the hypotheses of the theorems are satisfiable, with the
  host that `svelte-model events-server` uses, and both sides of their case distinctions occur.
-/
import SvelteSSR.Pkg12Events07Command
import SvelteSSR.Pkg11Bindings04Examples

namespace SvelteSSR.Pkg12Events07.Ex

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Pkg11Bindings04 SvelteSSR.Pkg12Events07
open SvelteSSR.Pkg11Bindings04.Cmd (js host host_lawful)
open SvelteSSR.Pkg11Bindings04.Ex (H H_eq vars)

/-! ## The host -/

/-- The host of the command satisfies the facts of ECMA-262 that `server_element` assumes. -/
theorem host_lawful' (fns : List (List TV)) : (host fns).toSCtx.Lawful where
  text_string v s h := by
    cases v with
    | str t =>
      have h1 : SvelteSSR.Cmd.tinyS.string? (.str t) = some t := SvelteSSR.Cmd.tinyS_lawful.string_ofString t
      have h2 : some t = some s := h1.symm.trans h
      cases h2
      exact SvelteSSR.Cmd.tinyS_lawful.text_string _ _ h1
    | _ => exact nomatch (show (none : Option String) = some s from h)
  string_ofString s := SvelteSSR.Cmd.tinyS_lawful.string_ofString s
  nullish_ofString s := SvelteSSR.Cmd.tinyS_lawful.nullish_ofString s

example : H.Lawful ∧ H.toSCtx.Lawful := H_eq ▸ ⟨host_lawful _, host_lawful' _⟩

/-! ## Server output -/

/-- `name={e}`. -/
def ev (n e : String) : EItem := .attr n (.expr (js e))

/-- The spread attribute of an object without properties. -/
def sp : EItem := .spread (js "o")

/-- An `img` with `onload={f()}` in an `#if` block, a `video` with the same attribute, and an `img` made by a
    `svelte:element`. The function `f` does not exist, so the evaluation of a handler would throw. -/
def page : List ENode :=
  [.ifb (js "v") [.element .html "img" [ev "onload" "f()", sp] []] [],
   .element .html "video" [ev "onload" "f()", sp] [],
   .dynamic .html (js "tag") [ev "onload" "f()", sp] []]

/-- `esrv` with the host and the variables of the examples. -/
def go (Rc : Recorder) (ns : List ENode) : Except (Err TV) (Str × Str) × Calls TV :=
  esrv Rc ⟨[], []⟩ H SvelteSSR.Cmd.modelMarkers 8 vars ns []

/-- Does the rendering succeed? -/
def good (ns : List ENode) : Bool :=
  match (go Cmd.markRec ns).1 with
  | .ok _ => true
  | .error _ => false

/-- `server_element` and `server_names`: a program that renders, whose bindings are valid and in which no
    element is conflicting. -/
theorem witness_element : (∃ b h l, go Cmd.markRec page = (.ok (b, h), l)) ∧ ValidBinds [ev "onload" "f()", sp] ∧
    MayReceive "img" ([ev "onload" "f()", sp].map EItem.mark) ∧ ¬ HasConflict [ev "onload" "f()", sp] := by
  refine ⟨?_, ?_, ⟨by decide, .inr (.inr (.inl (by decide)))⟩, ?_⟩
  · have hg : good page = true := by decide +kernel
    unfold good at hg
    match h : go Cmd.markRec page with
    | (.ok (b, hd), l) => exact ⟨b, hd, l, rfl⟩
    | (.error e, l) => rw [h] at hg; exact nomatch hg
  · intro n b h; simp [ev, sp] at h
  · rintro ⟨n, v, h, h1, _⟩
    simp only [ev, sp, List.mem_cons, List.not_mem_nil, or_false, EItem.attr.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd h1 (by decide)

/-- The body of the output without comments. -/
def body (Rc : Recorder) (ns : List ENode) : Option String :=
  match (go Rc ns).1 with
  | .ok (b, _) => some (String.join (((String.ofList b).splitOn "<!--").map fun s => ((s.splitOn "-->").getLast?).getD ""))
  | .error _ => none

-- only the regular `img` records
#guard body noRec page == some "<img><video></video><section></section>"
#guard body Cmd.markRec page == some "<img onload=\"r\" onerror=\"r\"><video></video><section></section>"
-- without a spread attribute only the types of the event attributes are recorded; `onloadcapture` is not one
#guard body Cmd.markRec [.element .html "img" [ev "onload" "f()"] []] == some "<img onload=\"r\">"
#guard body Cmd.markRec [.element .html "img" [ev "onloadcapture" "f()", .attach (js "f")] []] == some "<img>"
#guard body Cmd.markRec [.element .html "script" [.use "f" none] []] == some "<script onload=\"r\" onerror=\"r\"></script>"
-- another case of `on` is no event attribute: it is evaluated and serialized
#guard body noRec [.element .html "b" [ev "ONCLICK" "v", ev "onclick" "f()"] []] == some "<b onclick=\"a&lt;b\"></b>"
#guard body noRec [.element .html "b" [ev "ONCLICK" "f()"] []] == none

/-! ## Spread attributes -/

#guard ["onclick", "OnClick", "ONKEYDOWN", "oNx", "on-", "onload"].all handlerName
#guard ["on", "On", "oN", "ON", "o", "", "aon", "title", "data-onclick", "no"].all (!handlerName ·)

/-- `spread_server`: two different values of a handler property, a String and undefined, and no property. -/
example : SameProps (V := TV)
      (fun _ => .ok [("onclick", .str "x"), ("title", .str "t"), ("ONFOO", .num 1)])
      (fun _ => .ok [("title", .str "t"), ("OnClick", .undef)]) ∧
    ¬ SameProps (V := TV) (fun _ => .ok [("on", .str "x")]) (fun _ => .ok []) := by
  have h : handlerName "onclick" = true ∧ handlerName "title" = false ∧ handlerName "ONFOO" = true ∧
      handlerName "OnClick" = true ∧ handlerName "on" = false := by decide +kernel
  refine ⟨fun _ => by simp [Except.map, h], fun hp => ?_⟩
  have := hp .undef
  simp [Except.map, h] at this

/-! ## Hydration -/

/-- A start tag with every kind of item. -/
def items : List HItem :=
  [.attr (.stat "ALT".toList "a".toList), .attr (.dyn "src".toList (.var "u".toList)), .event "onload", .use, .attach,
   .attr (.spread "o".toList)]

/-- Its values. -/
def vals : SvelteSSR.Pkg18SsrHydration05.Env :=
  ⟨fun _ => .str "u1".toList, fun _ => [("onload".toList, .str "x".toList), ("OnError".toList, .str "y".toList),
    ("title".toList, .str "t".toList), ("hidden".toList, .undef)]⟩

/-- `attributes_removed`: its hypotheses, and what it says for the start tag. The server output has the
    recording attributes. -/
theorem witness_hydrate : "img" ∈ SvelteRender.BindEventsInt.loadErrorTags ∧ ¬ Conflicting items ∧
    attrLookup "onload".toList (serverEl (fun _ => some "r".toList) vals "img" items).attrs = some "r".toList ∧
    (hydEl true vals "img" items (serverEl (fun _ => some "r".toList) vals "img" items)).1.attrs =
      [("alt".toList, "a".toList), ("src".toList, "u1".toList), ("title".toList, "t".toList)] := by
  refine ⟨by decide, ?_, by decide +kernel, by decide +kernel⟩
  have h : ordinary items = [.stat "alt".toList "a".toList, .dyn "src".toList (.var "u".toList), .spread "o".toList] := by
    decide +kernel
  rintro ⟨a, ha, hx⟩
  rw [h] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rcases hx with ⟨s, hx | hx⟩ | ⟨s, hx | hx⟩ <;>
    first
    | (injection hx with hx _; exact absurd hx (by decide +kernel))
    | exact absurd hx (by simp)

/-- `attributes_removed` for names that differ only in case: `src={x} SRC={y} title={x} TITLE="s"`. The names of
    the element are two, with the values of `y` and of `x`, after hydration as on the client. -/
theorem witness_case : let is : List HItem := [.attr (.dyn "src".toList (.var "x".toList)),
      .attr (.dyn "SRC".toList (.var "y".toList)), .attr (.dyn "title".toList (.var "x".toList)),
      .attr (.stat "TITLE".toList "s".toList), .event "onload"]
    let ρ : SvelteSSR.Pkg18SsrHydration05.Env := ⟨fun n => .str n, fun _ => []⟩
    (hydEl true ρ "img" is (serverEl (fun _ => some "r".toList) ρ "img" is)).1.attrs =
        [("title".toList, "x".toList), ("src".toList, "y".toList)] ∧
      (clientEl true ρ "img" is).attrs = [("title".toList, "x".toList), ("src".toList, "y".toList)] := by
  decide +kernel

/-- `attributes_differ`: the server had other values; `title` is repaired, `src` is not applied again. -/
theorem witness_differ : let is : List HItem := [.attr (.dyn "src".toList (.var "x".toList)),
      .attr (.dyn "title".toList (.var "x".toList)), .use]
    let σ : SvelteSSR.Pkg18SsrHydration05.Env := ⟨fun _ => .str "s".toList, fun _ => []⟩
    let ρ : SvelteSSR.Pkg18SsrHydration05.Env := ⟨fun _ => .str "c".toList, fun _ => []⟩
    (hydEl false ρ "img" is (serverEl (fun _ => some "r".toList) σ "img" is)).1.attrs =
      [("src".toList, "s".toList), ("title".toList, "c".toList)] := by
  decide +kernel

/-! ## Runs -/

open SvelteRender.BindEvents SvelteRender.BindEventsInt

/-- An `img` with one listener for `load`. -/
def R : RElem Nat := ⟨⟨[.managed "load" false 7], [], false, false⟩, replayed "img" [.event "onload"]⟩

/-- `disconnected_run`: a run in which the element is removed before the microtask, and gets an event later. -/
example : NeverConnected true [.fire 1 "load", .hydrate, .disconnect, .micro, .connect, .fire 2 "load"] ∧
    (rRun R (fun _ => false) [.fire 1 "load", .hydrate, .disconnect, .micro, .connect, .fire 2 "load"]).calls = [(2, 7)] :=
  ⟨⟨rfl, trivial⟩, by decide +kernel⟩

/-- `replay_iff`: removed and inserted again before the microtask, the event is dispatched again. -/
example : NoHydrate [.fire 1 "load"] ∧ NoMicro [.disconnect, .connect] ∧
    connAfter ([.fire 1 "load"] ++ .hydrate :: [.disconnect, .connect]) = true ∧
    (rRun R (fun _ => false) ([.fire 1 "load"] ++ .hydrate :: [.disconnect, .connect] ++ .micro :: [])).replays = [(1, "load")] :=
  ⟨trivial, by simp [NoMicro], rfl, by decide +kernel⟩

end SvelteSSR.Pkg12Events07.Ex
