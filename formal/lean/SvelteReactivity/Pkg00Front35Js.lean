/-
  Annex D.1, package 00-front-35: the effects of `Pkg00Front35Flush.lean` with the values of ECMAScript (conformance.runtime.client).

  A part of a component is a text, a block with an expression (`{#if e}`, `{#key e}`), or a user effect with statements. `js_shows` is `net_shows` for every program of the language of
  `Pkg00Front30Js.lean`: objects, arrays, state proxies, classes, closures, patterns, deriveds with statements and assignments to deriveds, with effects that write state.

  Clause references: markup.expression-tag.stringify, sec-if-block, sec-key-block, sec-effect, sec-checkmutation.
-/
import SvelteReactivity.Pkg00Front35Flush
import SvelteReactivity.Pkg00Front30Inst

namespace SvelteReactivity.Pkg00Front35

open SvelteReactivity.StateExt
open SvelteReactivity.Pkg00Front30 SvelteReactivity.Pkg00Front33Mean

set_option autoImplicit false

/-- What the last run of an effect gave: the text of an expression tag, the value of the expression of a block, or nothing. -/
inductive Out where
  | text (s : String)
  | val (v : XV)
  | none

/-- The program of a part: an expression tag, the expression of a block, or the function of an effect. -/
def partP (C : Cx) (k : Kind) (e : Ex) (ρ : Scope) : Prg (SV Prim) (Except (Option XV) Out) := match k with
  | .tpl => (tagP C e ρ).bind fun r => .ret (r.map .text)
  | .blk => (exprP C e ρ).bind fun r => .ret (r.map .val)
  | .user => (doP C (some .effect) e ρ).bind fun r => .ret (r.map fun _ => .none)

/-- The parts of a component, named by their numbers. -/
def partsOf (C : Cx) (ps : List (Kind × Ex × Scope)) : List (Fx (SV Prim) (Except (Option XV) Out) Nat) :=
  ps.zipIdx.map fun q => { name := q.2, kind := q.1.1, p := partP C q.1.1 q.1.2.1 q.1.2.2, st := some .dirty }

/-- An event handler. -/
def handP (C : Cx) (q : Ex × Scope) : Prg (SV Prim) (Except (Option XV) Out) := (doP C Option.none q.1 q.2).bind fun r => .ret (r.map fun _ => .none)

theorem calm_ret {S α γ : Type} {W : Worlds S} {c0 : S} {g : α → γ} : ∀ {p : Prg S α} {c : S}, Calm W c0 c p → Calm W c0 c (p.bind fun a => .ret (g a))
  | .ret _, _, h => h
  | .get _ _, _, h => ⟨h.1, h.2.1, fun v c' k => calm_ret (h.2.2 v c' k)⟩
  | .peek _ _, _, h => ⟨fun e => calm_ret (h.1 e), fun e => ⟨(h.2 e).1, fun v c' k => calm_ret ((h.2 e).2 v c' k)⟩⟩
  | .set _ _ _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, calm_ret h.2.2.2.2⟩

theorem acts_ret {S α γ : Type} {W : Worlds S} {g : α → γ} : ∀ {p : Prg S α} {c : S}, Acts W c p → Acts W c (p.bind fun a => .ret (g a))
  | .ret _, _, h => h
  | .get _ _, _, h => ⟨h.1, h.2.1, fun v c' k => acts_ret (h.2.2 v c' k)⟩
  | .peek _ _, _, h => ⟨fun e => acts_ret (h.1 e), fun e => ⟨(h.2 e).1, fun v c' k => acts_ret ((h.2 e).2 v c' k)⟩⟩
  | .set _ _ _, _, h => ⟨fun e => ⟨(h.1 e).1, (h.1 e).2.1, acts_ret (h.1 e).2.2⟩, fun e => ⟨(h.2 e).1, fun c' k => acts_ret ((h.2 e).2 c' k)⟩⟩

/-- **The parts of every component only do what their kind allows** (sec-checkmutation). -/
theorem parts_ok {C : Cx} (hH : HostOk C) (ps : List (Kind × Ex × Scope)) : ∀ f ∈ partsOf C ps, PrOk (jsVals C hH) f := by
  intro f hf
  obtain ⟨⟨⟨k, e, ρ⟩, i⟩, -, rfl⟩ := List.mem_map.mp hf
  refine ⟨fun hk c hc => ?_, fun hk c hc => ?_⟩
  · cases k with
    | tpl => exact calm_ret (tagP_calm hH e ρ hc)
    | blk => exact calm_ret ((jsVals C hH).eval_calm (e, ρ) hc)
    | user => exact absurd rfl hk
  · cases k with
    | user => exact acts_ret (doP_acts hH _ e ρ hc)
    | tpl => cases hk
    | blk => cases hk

/-- **A component with any values of ECMAScript shows its present state after every step** (conformance.runtime.client): for every script state `S`, all texts, blocks and effects `ps` and all event handlers `hs`. If the flushes end
    and no evaluation is stopped at a bound, each text and each block holds a result that its expression means for the present values of the signals; no effect waits. -/
theorem js_shows {C : Cx} (hH : HostOk C) {n k : Nat} (ps : List (Kind × Ex × Scope)) (hs : List (Ex × Scope)) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S)
    (he : (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).2 = true) (hst : (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).1.S.stuck = false) :
    let N := (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).1
    shape N.fx = shape (partsOf C ps) ∧ ∀ f ∈ N.fx, f.quiet = true ∧ (f.kind ≠ .user → ∃ v, f.val = some v ∧ Means (jsVals C hH) N.S f.p v) := by
  have h := net_shows (n := n) (k := k) hw (parts_ok hH ps) (ps := hs.map (handP C)) (fun p hp c hc => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; exact acts_ret (doP_acts hH _ q.1 q.2 hc)) he hst
  exact ⟨h.1, h.2.2⟩

/-- The store before the script of a component. -/
def start : Sto (SV Prim) := { val := fun s => if s = 0 then .mem mem0 else .unset, ver := fun _ => 0, dd := fun _ => Option.none, over := fun _ => false, now := 0, busy := [], stuck := false }

/-- The run of the instance script (sec-instantiatecomponent). -/
def script (C : Cx) (hH : HostOk C) (n : Nat) (e : Ex) : Sto (SV Prim) × Except (Option XV) XV × Deps × List Nat := run (jsVals C hH) n (doP C (some .effect) e []) start

/-- **`js_shows` for the state after any script**: its hypothesis about the store holds for the store that a script leaves, if the script finishes. -/
theorem script_wf {C : Cx} (hH : HostOk C) (n : Nat) (e : Ex) (hs : (script C hH n e).1.stuck = false) : Wf (jsVals C hH) (script C hH n e).1 :=
  (js_act hH (n := n) (some .effect) e [] (S := start) ⟨⟨mem0, rfl, by decide, fun i r h => by cases h⟩, fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩ hs).wf
    ⟨⟨mem0, rfl, by decide, fun i r h => by cases h⟩, fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩

/-- The same for the objects that the component has after its script (`Vals.from`), for effects and handlers that change none of them. -/
theorem js_from {C : Cx} (hH : HostOk C) {n k : Nat} (ps : List (Kind × Ex × Scope)) (hs : List (Ex × Scope)) {S : Sto (SV Prim)} (hw : Wf (jsVals C hH) S) (hd : ∀ s, S.dd s = none)
    (hu : ∀ q ∈ ps, q.1 = .user → ∀ c, ((jsVals C hH).from S.world).good c → Acts ((jsVals C hH).from S.world).toWorlds c (partP C .user q.2.1 q.2.2))
    (ha : ∀ q ∈ hs, ∀ c, ((jsVals C hH).from S.world).good c → Acts ((jsVals C hH).from S.world).toWorlds c (handP C q))
    (he : (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).2 = true) (hst : (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).1.S.stuck = false) :
    let N := (runNet (jsVals C hH) n k (partsOf C ps) (hs.map (handP C)) S).1
    shape N.fx = shape (partsOf C ps) ∧ ∀ f ∈ N.fx, f.quiet = true ∧ (f.kind ≠ .user → ∃ v, f.val = some v ∧ Means ((jsVals C hH).from S.world) N.S f.p v) := by
  refine from_shows (B := S.world) (wf_from hw hd) (parts_ok hH ps) (fun f hf hk => ?_) (fun p hp => ?_) he hst
  · obtain ⟨⟨⟨k', e, ρ⟩, i⟩, hq, rfl⟩ := List.mem_map.mp hf
    have hk : k' = .user := hk
    subst hk
    exact hu _ (List.fst_mem_of_mem_zipIdx hq) rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact ha q hq

end SvelteReactivity.Pkg00Front35
