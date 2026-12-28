/-
  Annex D.5 (SvelteStatic), work package 00-front-17: one operation for each runtime error that Clauses 18
  to 22 and Annexes B and C require, and `covered`: the operations have every requirement of `clauses`. See
  `Pkg00Front17FoundA.lean`. (conformance.runtime.error, conformance.runtime.error-code)
-/
import SvelteStatic.Pkg00Front17FoundB
import SvelteSSR.Pkg18SsrHydration01Examples
import SvelteSSR.Pkg18SsrHydration03Examples
import SvelteSSR.Pkg18SsrHydration04Examples
import SvelteSSR.Pkg18SsrHydration06Examples
import SvelteSSR.Pkg91AnnexBLegacy15Examples
import SvelteStdlib.Pkg20StdlibReactivity04Examples
import SvelteStdlib.Pkg20StdlibReactivity06Examples
import SvelteStdlib.Pkg21StdlibMotion12Examples
import SvelteElements.Pkg22CustomRenderers06Examples
import SvelteElements.Pkg22CustomRenderers01Examples
import SvelteLegacy.Pkg91AnnexBLegacy10Examples
import SvelteRender.Pkg91AnnexBLegacy12Examples
import SvelteAsync.Pkg92AnnexCDiagnostics06Examples

namespace SvelteStatic.Pkg00Front17

open SvelteCore SvelteRender SvelteAsync SvelteSSR SvelteStdlib SvelteElements SvelteLegacy

namespace FoundC

/-- The first result of `f` in a list, with the element. -/
theorem find_mem {α β : Type} {f : α → Option β} : ∀ {l : List α}, (l.findSome? f).isSome = true →
    ∃ a b, a ∈ l ∧ f a = some b ∧ l.findSome? f = some b
  | [], h => by cases h
  | a :: l, h => by
    cases e : f a with
    | some b => exact ⟨a, b, by simp, e, by simp [e]⟩
    | none =>
      have h' : (l.findSome? f).isSome = true := by simpa [e] using h
      obtain ⟨x, b, h1, h2, h3⟩ := find_mem h'
      exact ⟨x, b, by simp [h1], h2, by simpa [e] using h3⟩

/-! ### The API -/

section
open SvelteSSR.Pkg18SsrHydration06 SvelteSSR.Pkg18SsrHydration06.Ex

/-- `new App(...)`. -/
def misuseNew : Found := ⟨_, _, _, _, .lib (.misuseNew ⟨"", 0⟩ opts (root [] []) {} rfl rfl)⟩

def quietRoot : Root String := { root [] [] with body := [.el "p" [.text (.st "n")]] }

/-- The error of `$set` of the first component of a mounted application. -/
def setCall : Option String :=
  match mountApp ⟨"", 9⟩ opts quietRoot {} with
  | .ok x => ((comps x.root).findSome? fun e => if e.2.1.dev && !e.2.1.api4 then some (ofCall (e.2.2.1.call "$set")) else none).bind id
  | .error _ => none

theorem legacyMethods_ : Raises "api.misuse.legacy-methods" "component_api_changed" .thrown setCall := by
  have h : (match mountApp ⟨"", 9⟩ opts quietRoot {} with
    | .ok x => ((comps x.root).findSome? fun e => if e.2.1.dev && !e.2.1.api4 then some (ofCall (e.2.2.1.call "$set")) else none).isSome
    | .error _ => false) = true := by decide +kernel
  unfold setCall
  cases e : mountApp ⟨"", 9⟩ opts quietRoot {} with
  | error _ => rw [e] at h; cases h
  | ok x =>
    rw [e] at h
    obtain ⟨⟨i, fl, obj, this⟩, b, h1, h2, h3⟩ := find_mem h
    simp only at h2 ⊢
    rw [h3]
    split at h2
    · rename_i hf
      cases h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
      exact .lib (.legacyMethods ⟨"", 9⟩ opts quietRoot {} x x showE
        (by simp [Root.clean, quietRoot, root, cleanL, clean, legacyNames]) (.inl e) .refl h1 hf.1 hf.2 "$set" (by simp [legacyNames]))
    · cases h2

/-- `$set` of the object that `mount` returned. -/
def legacyMethods : Found := ⟨_, _, _, _, legacyMethods_⟩
end

section
open SvelteSSR.Pkg18SsrHydration01 SvelteSSR.Pkg18SsrHydration01.Ex SvelteRender.Tiny

def prefixOpts : Opts TV := { idPrefix := some (.str "a---b") }

/-- What a read of `body` gives. -/
def readBody : Option String :=
  match render (tinyHost true) plain prefixOpts 6 with
  | .ok s => (steps (tinyHost true) [.read .body] s).1.head?.bind fun p => ofRead p.2
  | .error _ => none

theorem idPrefix_ : Raises "api.render.id-prefix-invalid" "invalid_id_prefix" .thrown readBody := by
  have h : (match render (tinyHost true) plain prefixOpts 6 with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold readBody
  cases e : render (tinyHost true) plain prefixOpts 6 with
  | error _ => rw [e] at h; cases h
  | ok s =>
    exact .lib (.idPrefix (tinyHost true) plain prefixOpts 6 (v := .str "a---b") (p := "a---b") (x := "a") (y := "-b") rfl (tinyS_string _)
      (by decide) e [.read .body] (op := .read .body) (r := _) (List.mem_cons_self))

/-- `render(App, { idPrefix: 'a---b' }).body`. -/
def idPrefix : Found := ⟨_, _, _, _, idPrefix_⟩
/-- `render(App, { csp: { nonce, hash } })`. -/
def csp : Found := ⟨_, _, _, _, .lib (.csp (tinyHost true) plain (Ex.csp (some (.str "n")) (some (.num 1))) 6
  (c := ⟨some (.str "n"), some (.num 1)⟩) (h := .num 1) (n := .str "n") rfl rfl rfl rfl rfl)⟩

/-- `(await render(App)).html`. -/
def readHtml : Option String :=
  match render (tinyHost true) plain {} 6 with
  | .ok s => match (awaitObj (tinyHost true) s).1 with
    | .ok x => ofExcept ofExc x.html
    | .error _ => none
  | .error _ => none

theorem html_ : Raises "api.render.html-deprecated" "html_deprecated" .thrown readHtml := by
  have h : (match render (tinyHost true) plain {} 6 with
    | .ok s => (match (awaitObj (tinyHost true) s).1 with | .ok _ => true | .error _ => false)
    | .error _ => false) = true := by decide +kernel
  unfold readHtml
  cases e : render (tinyHost true) plain {} 6 with
  | error _ => rw [e] at h; cases h
  | ok s =>
    rw [e] at h
    simp only at h ⊢
    cases e2 : (awaitObj (tinyHost true) s).1 with
    | error _ => rw [e2] at h; cases h
    | ok x => exact .lib (.html (tinyHost true) rfl plain {} 6 s ⟨s, [], e, rfl⟩ x e2)

def html : Found := ⟨_, _, _, _, html_⟩
end

section
open SvelteSSR.Pkg18SsrHydration04 SvelteSSR.Pkg18SsrHydration04.Ex

/-- `hydrate(App, { target, recover: false })` in an empty target. -/
def hydrateNoOutput : Found := ⟨_, _, _, _, .lib (.hydrateNoOutput true none (p := 0) (app []) (app []) page_good (by decide)
  (by simp [page, St.target]))⟩

theorem hydrateMismatch_ : Raises "api.hydrate.mismatch-no-recover" "hydration_failed" .thrown
    (ofExcept ofHyd (hydrate false none (some false) 0 (app []) (app []) (Ex.target [.el "del" []])).2) := by
  obtain ⟨S, h1, h2⟩ := trailing false none (Ex.target_good _) (outputDel [] rfl (by decide)) (by simp) (by simp) (by decide)
  exact .lib (.hydrateMismatch false none (app []) (app []) (Ex.target_good _) (by decide) h1 h2)

/-- The server output has an element more. -/
def hydrateMismatch : Found := ⟨_, _, _, _, hydrateMismatch_⟩

theorem hydrateUser_ : Raises "api.hydrate.user-exception-no-recover" "hydration_failed" .thrown
    (ofExcept ofHyd (hydrate false none (some false) 0 (app [.throws (.user "x")]) (app []) (Ex.target [.el "del" []])).2) := by
  have o := outputDel [.throws (.user "x")] rfl (by decide)
  exact .lib (.hydrateUser false none (app [.throws (.user "x")]) (app []) (v := "x") (Ex.target_good _) (by decide) (o.find (Ex.target_good _))
    (by rw [(hydrateRoot_srv _ o (by simp)).1, show (evL (app [.throws (.user "x")])).2 = some (.user "x") by decide]))

theorem hydrateSvelte_ : Raises "api.hydrate.svelte-error" "effect_orphan" .thrown
    (ofExcept ofHyd (hydrate false none none 0 (app [.throws (.svelte "effect_orphan")]) (app []) (Ex.target [.el "del" []])).2) := by
  have o := outputDel [.throws (.svelte "effect_orphan")] rfl (by decide)
  exact .lib (.hydrateSvelte false none none (app [.throws (.svelte "effect_orphan")]) (app []) (Ex.target_good _) (by decide) "effect_orphan"
    (o.find (Ex.target_good _))
    (by rw [(hydrateRoot_srv _ o (by simp)).1, show (evL (app [.throws (.svelte "effect_orphan")])).2 = some (.svelte "effect_orphan") by decide]))

/-- The component throws a runtime error; `recover` is not given. -/
def hydrateSvelte : Found := ⟨_, _, _, _, hydrateSvelte_⟩

/-- The component throws. -/
def hydrateUser : Found := ⟨_, _, _, _, hydrateUser_⟩
end

/-! ### `hydratable` -/

section
open SvelteSSR.Pkg18SsrHydration03 SvelteSSR.Pkg18SsrHydration03.Examples

/-- `hydratable` outside of a render. -/
def outside : Option String :=
  ((go 60 pContext).log.findSome? fun e => if e.path.any (fun | .render _ => true | _ => false) then none else some (ofExcept ofExc e.out)).bind id

theorem hydratableContext_ : Raises "api.hydratable.server.context" "server_context_required" .thrown outside := by
  obtain ⟨e, b, h1, h2, h3⟩ := find_mem (l := (go 60 pContext).log)
    (f := fun e => if e.path.any (fun | .render _ => true | _ => false) then none else some (ofExcept ofExc e.out)) (by decide +kernel)
  unfold outside; rw [h3]
  split at h2
  · cases h2
  · rename_i hn
    cases h2
    refine .lib (.hydratableContext tiny true pContext 0 _ (go_reach 60 pContext) e h1 fun r hr => hn ?_)
    exact List.any_eq_true.2 ⟨_, hr, rfl⟩

def hydratableContext : Found := ⟨_, _, _, _, hydratableContext_⟩

/-- The result of the first render of a program. -/
def firstResult (s : T) : Option String := (s.renders[0]?.bind (·.result)).bind fun y => ofExcept ofExc y.out

theorem clobbering_ : Raises "api.hydratable.server.clobbering" "hydratable_clobbering" .thrown (firstResult (go 60 (pClobber 120 122))) := by
  have h : ((go 60 (pClobber 120 122)).renders[0]?.bind (·.result)).map (fun y => (y.err.isNone, y.calls)) = some (true, 2) := by decide
  unfold firstResult
  cases e : (go 60 (pClobber 120 122)).renders[0]? with
  | none => rw [e] at h; cases h
  | some x =>
    cases e2 : x.result with
    | none => rw [e] at h; simp [e2] at h
    | some y =>
      rw [e] at h
      simp only [Option.bind_some, e2, Option.map_some, Option.some.injEq, Prod.mk.injEq, Option.isNone_iff_eq_none] at h ⊢
      have hc : callsOf 0 ((go 60 (pClobber 120 122)).log.take 2) = [⟨"k", .ok 120⟩, ⟨"k", .ok 122⟩] := rfl
      refine .lib (.clobbering tiny (pClobber 120 122) 0 _ (go_reach 60 _) 0 x e y e2 h.1 ?_ ⟨1, ⟨"k", .ok 122⟩, 122, 2, 0, ?_, rfl, rfl, ?_, by decide⟩)
      · rw [h.2]
        intro c hc' v hv p hp
        rw [hc] at hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl <;> cases hv <;> simp [tiny] at hp <;> simp [hp]
      · rw [h.2, hc]; rfl
      · rw [h.2, hc]; rfl

/-- Two values with one key. -/
def clobbering : Found := ⟨_, _, _, _, clobbering_⟩
end

/-- A serialization in which the value 1 contains a promise that is rejected, and 2 one whose value is not
    serializable. -/
def serP : Hydratable.Ser Nat Nat where
  ser n := some n
  deser n := n
  enc _ := ['x']
  run _ := []
  promises n := if n = 1 then [⟨false, .rejected⟩] else if n = 2 then [⟨false, .unserializable⟩] else []

/-- A component whose only call of `hydratable` has the value `n`. -/
def oneCall (n : Nat) : Api.Component Nat (Hydratable.Table Nat Nat) :=
  ⟨fun _ => .ok ⟨[], [], "", [], [("k", ⟨n, n⟩)]⟩, fun _ => false, fun _ => []⟩

def rejected : Found := ⟨_, _, _, _, .lib (.hydratablePromise _ serP [] false id (oneCall 1) {} _ rfl rfl ("k", ⟨1, 1⟩) List.mem_cons_self
  ⟨false, .rejected⟩ (by simp [serP]) (.inl ⟨rfl, rfl⟩))⟩
def unserializable : Found := ⟨_, _, _, _, .lib (.hydratablePromise _ serP [] false id (oneCall 2) {} _ rfl rfl ("k", ⟨2, 2⟩) List.mem_cons_self
  ⟨false, .unserializable⟩ (by simp [serP]) (.inr ⟨rfl, rfl⟩))⟩

/-- A hydration that calls `hydratable('k', ...)`, when the server did not. -/
def hydratableMissing : Found := ⟨_, _, _, _, .lib (.hydratableMissing (E := Nat) Pkg18SsrHydration01.tinySer
  Pkg18SsrHydration01.tinySer_lawful [] "k" (by simp) (.ok .undef))⟩

/-! ### The library -/

section
open SvelteStdlib.Pkg20StdlibReactivity04

/-- `m.getOrInsertComputed(...)` in a derived. -/
def insertComputed : Found := ⟨_, _, _, _, .lib (.insertComputed (E := exEnv .fixed) (o := 0) (exInside .derived)
  (fun _ => exec (exEnv .fixed) (.ret (.num 7))) (.num 5) (i := ⟨none, .map ⟨[(.num 1, .num 10)], []⟩⟩) (m := ⟨[(.num 1, .num 10)], []⟩)
  rfl rfl (by decide +kernel) rfl)⟩

/-- `n = 1` in an async reaction, before its first `await`, where the running reaction does not own `n`. -/
def checkMutation : Found := ⟨_, _, _, _, .lib (.checkMutation (exInside .async).c { obj := 0, role := .ver } rfl (.inl rfl) rfl
  (.inr (.inr (.inl rfl))) (by decide))⟩

def mapInDerived : List (Stmt Unit) :=
  [.act (Code.withNew exMap fun _ => .ret .undef), .effect .derived true fun _ => Code.calls 0 [Pkg20StdlibReactivity04.setCall]]

/-- The result of a call of a mutating method in a derived, on an object that it did not create. -/
def badCall : Pkg20StdlibReactivity04.Ev Unit → Option (Option String)
  | .call pre o a res _ => match pre.frames, pre.insts[o]? with
    | f :: _, some i => if !pre.untracking && f.runes && f.kind = .derived && i.cre ≠ some f.id && mutates i.body a then
        some (ofExcept ofReactive res) else none
    | _, _ => none
  | _ => none

theorem reactiveClass_ : Raises "lib.reactivity.unsafe-mutation" "state_unsafe_mutation" .thrown
    (((exRun .fixed mapInDerived).s.tr.findSome? badCall).bind id) := by
  obtain ⟨e, b, h1, h2, h3⟩ := find_mem (l := (exRun .fixed mapInDerived).s.tr) (f := badCall) (by first | decide +kernel | rfl)
  rw [h3]
  cases e with
  | call pre o a res post =>
    simp only [badCall] at h2
    split at h2
    · rename_i f fs i hf hi
      split at h2
      · rename_i hc
        cases h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq] at hc
        obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
        exact .lib (.reactiveClass (E := exEnv .fixed) mapInDerived h1 hf c1 c2 (.inl c3) hi c4 c5)
      · cases h2
    · cases h2
  | _ => cases h2

/-- `m.set(1, 20)` in a derived. -/
def reactiveClass : Found := ⟨_, _, _, _, reactiveClass_⟩
end

section
open SvelteStdlib.Pkg20StdlibReactivity06

def updateInDerived : List Stmt := [.effect reader, .flush, .act (.derived 2 fun _ => .ret .undef)]

def badUpdate : Pkg20StdlibReactivity06.Ev → Option (Option String)
  | .updated pre _ r _ => match pre.frames with
    | f :: _ => match f.rx with
      | .der _ => if f.runes && !pre.untracking then some (ofExcept ofSubscriber r) else none
      | _ => none
    | _ => none
  | _ => none

theorem subscriberUpdate_ : Raises "lib.reactivity.subscriber.update-unsafe" "state_unsafe_mutation" .thrown
    (((run (demo .client) updateInDerived).tr.findSome? badUpdate).bind id) := by
  obtain ⟨e, b, h1, h2, h3⟩ := find_mem (l := (run (demo .client) updateInDerived).tr) (f := badUpdate) (by decide +kernel)
  rw [h3]
  cases e with
  | updated pre s r post =>
    simp only [badUpdate] at h2
    split at h2
    · rename_i f fs hf
      split at h2
      · rename_i d hd
        split at h2
        · rename_i hc
          cases h2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact .lib (.subscriberUpdate (demo .client) updateInDerived h1 hf hd hc.1 hc.2)
        · cases h2
      · cases h2
    · cases h2
  | _ => cases h2

/-- *update* in a derived. -/
def subscriberUpdate : Found := ⟨_, _, _, _, subscriberUpdate_⟩
end

section
open SvelteStdlib.Pkg21StdlibMotion12 SvelteStdlib.Pkg21StdlibMotion12.Examples
open SvelteReactivity.Pkg07Reactivity09 (Arrives beginD)

theorem springSet_ : Raises "lib.motion.unsafe-mutation" "state_unsafe_mutation" .thrown
    (ofExcept ofMut (SvelteReactivity.Pkg07Reactivity09.go cfg 11 (.exec (springSet H false S1 one inst)) (beginD 0 q0)).2) := by
  have a : Arrives cfg 11 (q0.ders 0).fn (beginD 0 q0) 11 ((springSet H false S1 one inst).bind .ret) (beginD 0 q0) :=
    (show (q0.ders 0).fn = _ from by krfl) ▸ .here
  exact .lib (.motion (m := 0) q0_inv (by krfl) a (.springSet S1 one inst (q0_S 0)) (q0_t 0) (q0_quiet 0) (q0_own 0 _))

/-- `spring.set(1)` in a derived. -/
def springSet : Found := ⟨_, _, _, _, springSet_⟩

theorem springAssign_ : Raises "lib.motion.unsafe-mutation.accessors" "state_unsafe_mutation" .thrown
    (ofExcept ofMut (SvelteReactivity.Pkg07Reactivity09.go cfg 11 (.exec (springAssign H false S1 .stiffness one)) (beginD 2 q0)).2) := by
  have a : Arrives cfg 11 (q0.ders 2).fn (beginD 2 q0) 11 ((springAssign H false S1 .stiffness one).bind .ret) (beginD 2 q0) :=
    (show (q0.ders 2).fn = _ from by krfl) ▸ .here
  exact .lib (.motion (m := 0) q0_inv (by krfl) a (.springAssign S1 .stiffness one (by decide) (q0_S 2)) (q0_t 2) (q0_quiet 2) (q0_own 2 _))

/-- `spring.stiffness = 1` in a derived. -/
def springAssign : Found := ⟨_, _, _, _, springAssign_⟩
end

/-! ### Custom renderers -/

section
open SvelteElements.Pkg22CustomRenderers06 SvelteElements.Pkg22CustomRenderers06.Examples

/-- A component of `rb` in the DOM. -/
def cross : Found := ⟨_, _, _, _, .lib (.cross (P := P) (n := 5) (hs := []) (w := w1) (a := 2) (.comp "B") (g := rb) ⟨"B", rb, []⟩ [.text "b"]
  (by decide) (by decide) (by decide))⟩
/-- `{@render f()}` in a custom renderer, where `f` is a function. -/
def snippetMismatch : Found := ⟨_, _, _, _, .lib (.snippetMismatch (P := P) (n := 5) (hs := []) (w := { w1 with cur := ra }) (a := 2)
  (env := ⟨"A", ra, []⟩) (i := 0) (e := true) (h := true) rfl .fn false (by simp [eval]) (by simp [eval]))⟩
/-- A raw snippet in a custom renderer. -/
def snippetRaw : Found := ⟨_, _, _, _, .lib (.snippetRaw (P := P) (n := 5) (hs := []) (w := { w1 with cur := ra }) (a := 2) (tag := none) rfl
  (by decide) "b" "t")⟩
/-- `createRenderer` in a program without the condition `browser`. -/
def rendererServer : Found := ⟨_, _, _, _, .lib (.rendererServer ["node"] () [] (by decide) (by decide))⟩
end

/-! ### The legacy API -/

section
open SvelteLegacy.Pkg91AnnexBLegacy10

def recNone : Rec := fun _ _ _ st => (.ok, st)

/-- `createEventDispatcher()` and `createBubbler()` outside of a component. -/
def dispatcher : Found := ⟨_, _, _, _, .lib (.dispatcher "legacy.dispatcher.outside" recNone Examples.P rfl 0 none 0 {} _ (.inl ⟨rfl, rfl⟩))⟩
def bubbler : Found := ⟨_, _, _, _, .lib (.dispatcher "legacy.api.create-bubbler" recNone Examples.P rfl 0 none 0 {} _ (.inr ⟨rfl, rfl⟩))⟩
end

section
open SvelteRender.Pkg91AnnexBLegacy12 SvelteRender.Pkg91AnnexBLegacy12.Examples

def codeL : Examples.Val → Option String
  | .s c => some c
  | _ => none

/-- `{@render children()}` in a component whose children use `let:`. -/
def letChildren : Found := ⟨_, _, _, _, .lib (.letChildren _ (.inl rfl) (O := O) (attrs := []) (lets := lets) (kids := kids) (C := mid slots) codeL rfl
  ⟨rfl, rfl, rfl⟩ rfl (by decide) (by decide) (Examples.P [] []) ⟨[], false⟩ Sc.top 3 false [] ⟨[], 0⟩)⟩
end

section
open SvelteSSR.Pkg91AnnexBLegacy15 SvelteSSR.Pkg91AnnexBLegacy15.Ex

/-- `App.render(props, { csp })`. -/
def legacyCsp : Found := ⟨_, _, _, _, .lib (.legacyCsp (H false) (.init { mods := [.str ""] }) (plain false) props
  { csp := some { nonce := some (.str "n"), hash := some (.bool true) } } _ _ rfl rfl rfl)⟩
end

section
open SvelteAsync.Pkg92AnnexCDiagnostics06 SvelteAsync.Pkg92AnnexCDiagnostics06.Examples

/-- `fork(...)` and `hydratable(...)` without async mode. -/
def forkRequired : Found := ⟨_, _, _, _, .lib (.forkRequired (cfg0 .client false) rfl world0 aFork (pre := []) (c := 0) (rendering := false) rfl
  (by simp))⟩
def hydratableRequired : Found := ⟨_, _, _, _, .lib (.hydratableRequired (cfg0 .server false) world0 aHyd (pre := []) (c := 0) (key := "k")
  (rendering := false) rfl (by simp))⟩
end

end FoundC

open FoundC in
/-- One operation for each requirement of Clauses 18 to 22 and Annexes B and C. -/
def foundC : List Found :=
  [misuseNew, legacyMethods, idPrefix, csp, html, hydrateNoOutput, hydrateMismatch, hydrateUser, hydrateSvelte, clobbering, hydratableContext,
    rejected, unserializable, hydratableMissing, checkMutation, insertComputed, subscriberUpdate, reactiveClass, springSet, springAssign, cross,
    snippetMismatch, snippetRaw, rendererServer, dispatcher, letChildren, legacyCsp, bubbler, forkRequired, hydratableRequired]

/-- The operations that the command of the package runs. -/
def found : List Found := foundA ++ foundB ++ foundC

/-- **Every requirement of `clauses` has an operation in `found`**, for which `Raises` is proved: the
    conditions of all 83 requirements can be fulfilled. (conformance.runtime.error, conformance.runtime.error-code) -/
theorem covered_clauses : ∀ p ∈ clauses, p ∈ found.map fun f => (f.req, f.code) := by decide +kernel

/-- The same for the steps of algorithms that no requirement states. -/
theorem covered_steps : ∀ p ∈ stepClauses, p ∈ found.map fun f => (f.req, f.code) := by decide +kernel

/-- `found` has no other operation, except one of api.hydrate.svelte-error, whose code is that of the error of the hydration. -/
theorem found_clauses : ∀ p ∈ found.map fun f => (f.req, f.code), p ∈ clauses ++ stepClauses ∨ p = ("api.hydrate.svelte-error", "effect_orphan") := by
  decide +kernel

/-- What the command prints for an operation is the code that the requirement names. -/
theorem found_got : ∀ f ∈ found, f.got = some f.code := fun f _ => by
  have h := error_code f.raises
  cases e : f.got with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; simp only [reportOf, Option.map_some, Option.toList_some, List.cons.injEq, and_true] at h; cases h; rfl

end SvelteStatic.Pkg00Front17
