/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-17: the modes differ, and the hypotheses of the theorems can be
  satisfied.

  The program is `<Child let:p let:k={q}>{p.n}{q}</Child>` with `<slot {p} {k} />` in `Child`. Its values are objects
  with an identity, so an assignment can give an object with the same identity and other properties: a mutation in
  place.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy17Reqs

namespace SvelteRender.Pkg91AnnexBLegacy17.Examples

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Env)
open Pkg91AnnexBLegacy12

/-- Values: `undefined`, texts, and objects with an identity; `proxy` marks a state proxy. -/
inductive Val where
  | u
  | s (s : String)
  | o (id : Nat) (proxy : Bool) (n : String)
deriving DecidableEq

def O : Ops Val where
  undef := .u
  unbound _ := .u
  notSnippet := .u
  truthy v := v != .u
  nullish v := v == .u
  text v := match v with | .s t => t | _ => ""
  list _ := []
  snip? _ := none
  ofSnip _ := .s "function"
  index _ := .u
  ofText := .s
  entries v := match v with | .o _ _ n => [("n", .s n)] | _ => []
  obj _ := .o 0 false ""
  isUndef v := v == .u
  iter _ := none
  arr _ := .u
  yes := .s "true"
  typeError := .s "TypeError"
  invalidDefault := .s "invalid_default_snippet"

/-- StrictEquals compares the identity of objects. -/
def E : Eqs Val where
  strict a b := match a, b with
    | .o i _ _, .o j _ _ => i == j
    | a, b => a == b
  isObj v := match v with | .o _ _ _ => true | _ => false
  nan _ := false
  inner a b := match a, b with
    | .o i true n, .o j true m => i == j && n != m
    | _, _ => false

theorem lawful : E.Lawful where
  prim a b h h' := by cases a <;> cases b <;> simp_all [E]
  nan _ _ h := by simp [E] at h

/-- The same values without identities: every object is another one. -/
def E' : Eqs Val := { E with strict := fun a b => !E.isObj a && a == b }

theorem strict' (a b : Val) (h : E'.strict a b = true) : a = b := by
  simp only [E', Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem lawful' : E'.Lawful := ⟨fun a b h _ => strict' a b h, fun _ _ h => by simp [E', E] at h⟩

def name (x : String) : Rd Val Val := .read x .ret

/-- `{p.n}`. -/
def member : Rd Val Val := .read "p" fun v => .ret (O.get v "n")

/-- `let:p let:k={q}`. -/
def lets : List (Let Val) := [("p", .id "p"), ("k", .id "q")]

def kids : List (Nd Val) := [.expr member, .expr (name "q")]

/-- The program, with the mode of the parent, and with the state variables `p`, an object with the identity 1, and
    `k` in `Child`, a component in legacy mode. -/
def prog (runes proxy : Bool) : List (Comp Val) :=
  [mark ⟨runes, [], [], [.comp 1 [] lets kids]⟩,
    mark ⟨false, [], [("p", .ret (.o 1 proxy "1")), ("k", .ret (.s "K"))],
      [.slot [.named "p" (.name "p"), .named "k" (.name "k")] [] []]⟩]

/-- The texts of the document. -/
def texts (xs : List (In Val)) : List String := (viewL xs).filterMap fun | .text s => some s | .el _ _ _ => none

/-- The document after the mount and after one step, which runs only dirty effects. -/
def run (runes proxy : Bool) (ws : List (Nat × Val)) : Option (List String × List String) :=
  (do
    let (xs, st) ← mL O (prog runes proxy) 30 Sc.top (root []) ⟨[], 0⟩
    let (ys, _) ← step O (prog runes proxy) E 30 (fun _ => false) Sc.top (root []) xs st ws
    pure (texts xs, texts ys) : R Val (List String × List String)).toOption

/-! ## What the modes have in common -/

/-- Another object, and another text: the content follows the slot props in both modes. -/
example : ∀ runes, run runes false [(0, .o 2 false "2"), (1, .s "L")] = some (["1", "K"], ["2", "L"]) := by
  decide +kernel

/-- The state proxy whose property was assigned: the content follows it in both modes. -/
example : ∀ runes, run runes true [(0, .o 1 true "2")] = some (["1", "K"], ["2", "K"]) := by decide +kernel

/-! ## Where they differ -/

/-- An object that is no state proxy is mutated in place, by a component in legacy mode (`p.n = 2`): the content
    follows it in legacy mode (SafeEquals); in runes mode the derived of `let:p` has not changed (StrictEquals), and
    the text stays, unless its effect runs for another reason. The theorems leave this case out (`Intact`). -/
example : run false false [(0, .o 1 false "2")] = some (["1", "K"], ["2", "K"]) ∧
    run true false [(0, .o 1 false "2")] = some (["1", "K"], ["1", "K"]) := by decide +kernel

/-! ## The hypotheses -/

/-- The scopes of the components have their modes. -/
example (runes : Bool) : runesMark ∉ hides (⟨runes, [], [], [.comp 1 [] lets kids]⟩ : Comp Val) ∧
    runesMark ∉ declared lets ∧ (declared lets).Nodup ∧ ("k", .id "q") ∈ lets ∧ present "default" kids = true :=
  ⟨by cases runes <;> decide, by decide, by decide, .tail _ (.head _), rfl⟩

/-- `let_mode` for the directive `let:k={q}` of the program, in both modes, and for any slot element. -/
example (runes : Bool) (σ0 σ1 : List Val) (W : List Nat) (own : Own) (sc' : Sc Val) :
    envCh O E σ0 σ1 W (vals (slotSc O (childSc O (mark ⟨runes, [], [], [.comp 1 [] lets kids]⟩) own Sc.top [] [] [])
      [] lets sc' [.named "k" (.name "k")] []).env) "q" =
      (exCh O E σ0 σ1 W (slotEnv O sc' []) (slotProp O [.named "k" (.name "k")] "k") && differs E runes
        (valOf O σ0 (slotEnv O sc' []) (slotProp O [.named "k" (.name "k")] "k"))
        (valOf O σ1 (slotEnv O sc' []) (slotProp O [.named "k" (.name "k")] "k"))) :=
  (let_mode (P := prog runes false) (xs := []) (C := ⟨runes, [], [], [.comp 1 [] lets kids]⟩)
    (by cases runes <;> decide) (by simp) .here (by decide) rfl (by decide) (.tail _ (.head _)) (by decide)
    sc' _ [] rfl).2

/-- `Runs` with a flush that changes the document, in both modes. -/
example (runes : Bool) : ∃ xs st, Runs O (prog runes false) E' [] xs st ∧ texts xs = ["2", "L"] := by
  have h : ((do
      let (xs, st) ← mL O (prog runes false) 30 Sc.top (root []) ⟨[], 0⟩
      let (ys, _) ← step O (prog runes false) E' 30 (fun _ => false) Sc.top (root []) xs st
        [(0, .o 1 false "2"), (1, .s "L")]
      pure (texts ys) : R Val (List String)).toOption = some ["2", "L"]) := by
    cases runes <;> decide +kernel
  rcases e : mL O (prog runes false) 30 Sc.top (root []) ⟨[], 0⟩ with _ | ⟨xs, st⟩
  · rw [e] at h; cases h
  rw [e] at h
  simp only [bind, Except.bind] at h
  rcases e' : step O (prog runes false) E' 30 (fun _ => false) Sc.top (root []) xs st
      [(0, .o 1 false "2"), (1, .s "L")] with _ | ⟨ys, st'⟩
  · rw [e'] at h; cases h
  rw [e'] at h
  exact ⟨ys, st', .flush _ _ (.mount e) (intact_of strict' _ _ _) e', by simpa [Except.toOption, pure,
    Except.pure] using h⟩

end SvelteRender.Pkg91AnnexBLegacy17.Examples
