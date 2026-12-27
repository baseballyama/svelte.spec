/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the hypotheses of the theorems can be satisfied
  together. The programs have a state variable `n` with the value 1.
-/
import SvelteRender.Pkg10TemplateTags11Decl

namespace SvelteRender.Pkg10TemplateTags11.Examples

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Pat Props out asks referenceError)

set_option autoImplicit false
-- `runP` has a match in a continuation, which the default unfolding of `rfl` and `decide` does not reduce
set_option smartUnfolding false

/-- A configuration. -/
def cfg (server dev legacy : Bool) : Cfg := ⟨server, dev, legacy, fun _ => .str "?", fun _ _ => none, false⟩
/-- `e + 1`. -/
def plus (x : String) : TE := .bin "+" (.var x) (.lit (.num 1))
/-- `{@const x = e}`. -/
def tag (x : String) (e : TE) : Tag := ⟨none, .id x, e⟩
/-- The scope of the script. -/
def root : Scope := [("n", .sig 0)]
theorem root_ok : Root root := fun e he => by
  cases List.mem_singleton.mp he; exact .inl ⟨0, rfl⟩
/-- The store at the start. -/
def s0 : Store := start [.int 1]

/-- What a computation gives. -/
def okOf {α : Type} : Except Val α → Option α | .ok a => some a | .error _ => none
/-- Whether a result is a ReferenceError. -/
def isRefError {α : Type} : Except Val α → Bool | .error (.err "ReferenceError") => true | _ => false
theorem ok_pair {α : Type} {r : Res α} (h : (okOf r.1).isSome = true) : ∃ a s, r = (.ok a, s) := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => exact ⟨a, s, rfl⟩
  | error e => cases h

/-! `{#if n}{a}{@const a = b + 1}{@const b = n + 1}{b}{/if}` in legacy mode, and with the tags in the other order in
    runes mode. -/

/-- The const tags of the legacy template. -/
def lt : List Tag := [tag "a" (plus "b"), tag "b" (plus "n")]
/-- The legacy template. -/
def legacyT : List Nd := [.ifb (.var "n") [.text (.var "a"), .const (tag "a" (plus "b")), .const (tag "b" (plus "n")),
  .text (.var "b")] []]
/-- The template in runes mode. -/
def runesT : List Nd := [.ifb (.var "n") [.text (.var "a"), .const (tag "b" (plus "n")), .const (tag "a" (plus "b")),
  .text (.var "b")] []]

/-- `legacy_order`: no cycle, an order, and patterns without references. -/
example : ¬ Cyclic lt ∧ (namesOf lt).Nodup ∧ PatternsOk (cfg true false true) lt := by
  refine ⟨legacyOrder_acyclic (l := [1, 0]) (by decide), by decide, fun pre d post h y hy => ?_⟩
  have h1 : d ∈ (cfg true false true).order lt := by rw [h]; simp
  have h2 : d ∈ lt := (mem_order fun _ => legacyOrder_acyclic (l := [1, 0]) (by decide)).mem_iff.mp h1
  simp only [lt, List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl <;> simp [tag, patRefs] at hy

/-- The values of the legacy template: `a` is 3 and `b` is 2, on the server, on the client, and in development mode. -/
example : ((upF (cfg true false true) legacyT root none s0).1.map view |> okOf) = some "32" ∧
    ((upF (cfg false false true) legacyT root none s0).1.map view |> okOf) = some "32" ∧
    ((upF (cfg false true true) legacyT root none s0).1.map view |> okOf) = some "32" := by decide

/-- The instance that a completed run gives. -/
def inst (r : Res In) : In := match r.1 with | .ok i => i | .error _ => .none
theorem inst_ok {r : Res In} (h : (okOf r.1).isSome = true) : r = (.ok (inst r), r.2) := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => rfl
  | error e => cases h

/-- A mount. -/
def r1 (legacy : Bool) (ns : List Nd) : Res In := upF (cfg false false legacy) ns root none s0
/-- The update after `n = 3`. -/
def r2 (legacy : Bool) (ns : List Nd) : Res In :=
  upF (cfg false false legacy) ns root (some (inst (r1 legacy ns))) (writes (cfg false false legacy) [(0, .int 3)] (r1 legacy ns).2)

/-- `Reach`: a mount, and an update after an assignment. -/
example : Reach (cfg false false true) legacyT root [.int 1] (inst (r2 true legacyT)) (r2 true legacyT).2 ∧
    view (inst (r2 true legacyT)) = "54" :=
  ⟨.update [(0, .int 3)] (.mount (inst_ok (by decide))) (inst_ok (by decide)), by decide⟩
example : Reach (cfg false false false) runesT root [.int 1] (inst (r2 false runesT)) (r2 false runesT).2 ∧
    view (inst (r2 false runesT)) = "54" :=
  ⟨.update [(0, .int 3)] (.mount (inst_ok (by decide))) (inst_ok (by decide)), by decide⟩

/-- `At`: the fragment of the if block. -/
example : ∃ i s env0 env, Reach (cfg false false true) legacyT root [.int 1] i s ∧
    At (cfg false false true) (.frag legacyT) root i lt env0 env :=
  ⟨_, _, _, _, .mount rfl, .node (j := 0) rfl rfl (.cons .here)⟩

set_option smartUnfolding true in
/-- `const_value` in runes mode: `a` reads no later const tag. -/
example : ∀ y, ReadsName (fun _ => .ok (.int 1)) (tag "a" (plus "b")).prog y → y ∉ namesOf [tag "a" (plus "b")] := by
  intro y hy
  have h := reads_only (only_prog _) y hy
  simp only [Tag.refs, tag, plus, refs, patRefs, List.append_nil, List.mem_singleton] at h
  subst h; decide

/-- `const_update_new`: neither instance shows a snippet `failed`. -/
example : (okOf (upF (cfg false false false) runesT root none s0).1).any (fun i => view i == "32") = true ∧
    ∀ i s, upF (cfg false false false) runesT root none s0 = (.ok i, s) → healthy (erase i) :=
  ⟨by decide, fun i s h => by
    have h1 : (upF (cfg false false false) runesT root none s0).1.map erase = .ok (.frag [.ifb true (.frag
      [.text "3", .none, .none, .text "2"])]) := rfl
    rw [h] at h1
    rw [Except.ok.inj h1]
    exact ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩

/-- `const_runs`, `first_read`: a read of `a` completes. -/
example : ∃ i s env, upF (cfg false false false) runesT root none s0 = (.ok (.frag root [.ifb true (.frag env i)]), s) ∧
    (okOf (evalS (cfg false false false) env (.var "a") s).1).isSome = true := ⟨_, _, _, rfl, by decide⟩

/-! `{@const a = b + 1}{@const b = n}` in runes mode: `forward_reference` and `forward_lazy`. -/

/-- The template. -/
def forwardT : List Nd := [.const (tag "a" (plus "b")), .const (tag "b" (.var "n"))]

example : (upF (cfg false true false) forwardT root none s0).1 = .error referenceError :=
  forward_reference (pre := []) (d := tag "a" (plus "b")) (post := [tag "b" (.var "n")]) (y := "b") (start_inv _) root_ok.good
    rfl (.inr rfl) rfl (by decide) rfl (by decide) (by exact List.Mem.head _)

/-- Outside development mode the client creates the fragment. -/
example : (okOf (upF (cfg false false false) forwardT root none s0).1).isSome = true := by decide

/-- `server_runs`: a server rendering that completes, which starts with `Once`. -/
example : (okOf (upF (cfg true false false) runesT root none s0).1).isSome = true ∧ Once s0 := ⟨by decide, start_once _⟩

/-- `legacy_creation`: the initializers have values in the scope with all const tags. -/
example : ∀ d ∈ lt, ∃ V, out (answers (scopeP (cfg true false true) ((cfg true false true).order lt)
    (look (cfg true false true).late s0.vals root))) d.prog = .ok V := by
  intro d hd
  simp only [lt, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact ⟨_, rfl⟩

/-! `<C>{@const x = n + 1}{#snippet a()}{x}{/snippet}</C>`, where `C` renders `a`: `snippet_reference`,
    `snippet_throws`. -/

example : (upN (cfg false false false) (.comp ["a"] [.const (tag "x" (plus "n")), .snippet "a" [.text (.var "x")]]) root
    none s0).1 = .error referenceError :=
  snippet_throws (y := "x") (start_inv _) root_ok.good rfl rfl (by decide) (fun _ _ _ => rfl) rfl
    (by exact List.Mem.head _)

/-! `<svelte:boundary>{@const x = n + 1}{y}{#snippet failed()}{x}{/snippet}</svelte:boundary>`, where `y` is not
    declared: `boundary_failed`; and the same with `pending` on the server: `boundary_pending`. -/

/-- The content. -/
def kids (x : String) : List Nd := [.const (tag "x" (plus "n")), .text (.var "y"), .snippet x [.text (.var "x")]]

example : ∃ e, withScopeP (cfg false false false) false (tagsOf (kids "failed")) (look (cfg false false false).late s0.vals root)
    (puL (cfg false false false) (kids "failed")) none = .error e := ⟨_, rfl⟩

example : okOf ((upN (cfg false false false) (.boundary (kids "failed")) root none s0).1.map view) = some "2" ∧
    okOf ((upN (cfg true false false) (.boundary (kids "pending")) root none s0).1.map view) = some "2" := by decide

/-- `At.copy` and `At.shown` hold for it. -/
example : ∃ i s env0 env, Reach (cfg false false false) [.boundary (kids "failed")] root [.int 1] i s ∧
    At (cfg false false false) (.frag [.boundary (kids "failed")]) root i [tag "x" (plus "n")] env0 env :=
  ⟨_, _, _, _, .mount rfl, .node (j := 0) rfl rfl (.copy (x := "failed") (.inl ⟨rfl, rfl⟩))⟩

/-! `<svelte:boundary>{let c = $state(n)}{const k = n + 1}{@const t = c + 1}{y}{#snippet failed()}{c}{k}{t}{/snippet}</svelte:boundary>`,
    where the state variable of `c` is number 1 and `y` is not declared: `decl_value`, `failed_declarations`; and the same
    with `pending`: `pending_declarations`. -/

/-- The const tag and the declaration tags. -/
def declItems : List Item := [.state (tag "c" (.var "n")) 1, .value (tag "k" (plus "n")), .tag (tag "t" (plus "c"))]
/-- The other nodes. -/
def declKids (x : String) : List Nd := [.text (.var "y"), .snippet x [.text (.var "c"), .text (.var "k"), .text (.var "t")]]
/-- The store, with the state variable of the declaration tag. -/
def s1 : Store := start [.int 1, .undef]

example : (itemNames declItems).Nodup ∧ InOrder declItems := by
  refine ⟨by decide, fun pre it post h y hy => ?_⟩
  match pre, h with
  | [], h => cases h; simp [Item.refs, Item.decl, Tag.refs, tag, refs, patRefs] at hy; subst hy; decide
  | [_], h => cases h; simp [Item.refs, Item.decl, Tag.refs, tag, plus, refs, patRefs] at hy; subst hy; decide
  | [_, _], h => cases h; simp [Item.refs, Item.decl, Tag.refs, tag, plus, refs, patRefs] at hy; subst hy; decide
  | _ :: _ :: _ :: pre, h => simp [declItems] at h

/-- The instance that a completed run gives. -/
def instB (r : Res BIn) : BIn := match r.1 with | .ok i => i | .error _ => .content [] []
theorem instB_ok {r : Res BIn} (h : (okOf r.1).isSome = true) : r = (.ok (instB r), r.2) := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => rfl
  | error e => cases h

/-- `decl_initial`: the numbers of the state variables. -/
example : (itemNums declItems).Nodup ∧ ∀ n ∈ itemNums declItems, n < s1.sigs.length := by decide

/-- The mount on the client, and the update after `n = 3; c = 7`. -/
def b1 : Res BIn := upB (cfg false false false) declItems (declKids "failed") root none s1
def b2 : Res BIn := upB (cfg false false false) declItems (declKids "failed") root (some (instB b1))
  (writes (cfg false false false) [(0, .int 3), (1, .int 7)] b1.2)

example : ReachB (cfg false false false) declItems (declKids "failed") root s1 (instB b2) b2.2 ∧
    viewB (instB b1) = "122" ∧ viewB (instB b2) = "728" :=
  ⟨.update [(0, .int 3), (1, .int 7)] (.mount (instB_ok (by decide))) (instB_ok (by decide)), by decide, by decide⟩

example : okOf ((upB (cfg true false false) declItems (declKids "pending") root none s1).1.map viewB) = some "122" ∧
    (okOf (openD (cfg true false false) false declItems root s1).1).isSome = true := by decide

/-! `{@const p = n.k}` and `{@const q = p}`, where `n` is a state variable with the value `undefined`: both initializers
    throw at the first read of `q`, and are not run again by the next reads. -/

/-- The const tags. -/
def throwT : List Nd := [.const (tag "p" (.mem (.var "n") "k" false)), .const (tag "q" (.var "p"))]

/-- The numbers of runs after no, one, two and three reads of `q`, and after an assignment and another read. -/
def throwRuns : Option (List Nat) := match upF (cfg false false false) throwT root none (start [.undef]) with
  | (.ok (.frag env _), s) =>
    let C := cfg false false false
    let r1 := evalS C env (.var "q") s
    let r2 := evalS C env (.var "q") r1.2
    let r3 := evalS C env (.var "p") r2.2
    let r4 := evalS C env (.var "q") (write C 0 .null r3.2)
    some [s.log.length, r1.2.log.length, r2.2.log.length, r3.2.log.length, r4.2.log.length]
  | _ => none

example : throwRuns = some [0, 2, 2, 2, 4] := by decide

end SvelteRender.Pkg10TemplateTags11.Examples
