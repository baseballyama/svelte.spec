/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: the hypotheses of the theorems can be satisfied
  together. The first program is

    {let on = $state(true)}{let f = $state(0)}{let o = $state(undefined)}
    {#snippet a(p)}<i {@attach probe(p)}></i>{/snippet}{#snippet b()}<b></b>{/snippet}
    {#if on}{@render (f ? b : a)('x')}{/if}{@render o?.()}

  with flushes after `f = 1; o = b`, then `o = undefined`, then `on = false`. In the second one the component
  `Main` renders `<C bind:this={r} />` and `{#if r}{@render r.ex()}{/if}`, and `C` exports a snippet.
-/
import SvelteRender.Pkg10TemplateTags08Command
import SvelteRender.Pkg10TemplateTags06Examples

namespace SvelteRender.Pkg10TemplateTags08.Examples

open SvelteCore SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06
open SvelteRender.Pkg10TemplateTags06.Cmd (ops ops_lawful)
open SvelteRender.Pkg10TemplateTags06.Examples (rv st0 st0_ok done res done_ok done_pair)

set_option autoImplicit false

/-- Development mode on the client. -/
def c : Cfg := ⟨.client, true⟩

/-- The callee of the first render tag. -/
def callee1 : TE := .cond (.var "f") (.var "b") (.var "a")

/-- The first program. -/
def prog : List (Nd TV) :=
  [.state "on" (.ret (.bool true)), .state "f" (.ret (.num 0)), .state "o" (.ret .undef),
    .snippet "a" [ident "p"] [.el "i" (some (rv "p")) [] []], .snippet "b" [] [.el "b" none [] []],
    .ifb (rv "on") [renderNd c false false callee1 [.lit (.str "x")]] [], renderNd c false true (.var "o") []]

/-- The instance and the store after the mount. -/
def r0 : In TV × St TV := res (.none, st0) (mF ops 20 [] prog st0)
/-- The assignments `f = 1; o = b`, and what the flush after them gives. -/
def w1 : List (Nat × TV) := [(1, .num 1), (2, .host 1)]
def r1 : In TV × St TV := res (.none, st0) (uF ops 20 prog r0.1 (r0.2.write w1))
/-- The assignment `o = undefined`, and what the flush after it gives. -/
def w2 : List (Nat × TV) := [(2, .undef)]
def r2 : In TV × St TV := res (.none, st0) (uF ops 20 prog r1.1 (r1.2.write w2))
/-- The assignment `on = false`, and what the flush after it gives. -/
def w3 : List (Nat × TV) := [(0, .bool false)]
def r3 : In TV × St TV := res (.none, st0) (uF ops 20 prog r2.1 (r2.2.write w3))

/-- The instance of a fragment at a place, taken apart. -/
def part (a : List Step) (x : In TV) : Option (Env TV × List Nat × List (In TV)) := match sub a x with
  | some (.fr e o k) => some (e, o, k)
  | _ => none
/-- The scope, the state cells and the nodes at a place. -/
def E (a : List Step) (x : In TV) : Env TV := ((part a x).getD ([], [], [])).1
def own (a : List Step) (x : In TV) : List Nat := ((part a x).getD ([], [], [])).2.1
def K (a : List Step) (x : In TV) : List (In TV) := ((part a x).getD ([], [], [])).2.2

theorem part_eq {a : List Step} {x : In TV} (h : (part a x).isSome = true) :
    sub a x = some (.fr (E a x) (own a x) (K a x)) := by
  unfold E own K
  unfold part at h ⊢
  split at h
  · rename_i h1; simp [h1]
  · cases h

theorem e0 : mF ops 20 [] prog st0 = .ok (r0.1, r0.2) := done_pair _ (by decide +kernel)
theorem e1 : uF ops 20 prog r0.1 (r0.2.write w1) = .ok (r1.1, r1.2) := done_pair _ (by decide +kernel)
theorem e2 : uF ops 20 prog r1.1 (r1.2.write w2) = .ok (r2.1, r2.2) := done_pair _ (by decide +kernel)
theorem e3 : uF ops 20 prog r2.1 (r2.2.write w3) = .ok (r3.1, r3.2) := done_pair _ (by decide +kernel)
theorem h0 : Reach ops [] prog st0 r0.1 r0.2 := .mount e0
theorem h1 : Reach ops [] prog st0 r1.1 r1.2 := .flush w1 h0 e1
theorem h2 : Reach ops [] prog st0 r2.1 r2.2 := .flush w2 h1 e2

/-- The place of the consequent of the if block. -/
def inIf : List Step := [.node 5, .part 1 0]

/-- What the runs show: the tags of the elements after each step. -/
example : [r0, r1, r2, r3].map (fun r => Pkg10TemplateTags06.Examples.tagsL (view r.1)) =
    [["i"], ["b", "b"], ["b"], []] := by decide +kernel

theorem flush1 : TagFlush ops prog r0.1 r1.1 r0.2 r1.2 w1 inIf 0 (calleeRd c false false 1 callee1) false
    [.ret (.str "x")] (E inIf r0.1) (K inIf r0.1) (K inIf r1.1) where
  start := ⟨[], st0, st0_ok.1, st0_ok.2, h0⟩
  flush := ⟨20, e1⟩
  tag := ⟨_, rfl, rfl⟩
  before := ⟨_, part_eq (by decide +kernel)⟩
  after := ⟨_, _, part_eq (by decide +kernel)⟩

/-- `callee_change`: the tag showed the snippet 0 and shows the snippet 1. -/
example : ∃ k k', (K inIf r0.1)[0]? = some (.blk 1 [k]) ∧ (K inIf r1.1)[0]? = some (.blk 2 [k']) ∧
    Gone (r0.2.write w1) r1.2 k (ids r1.1) ∧ ∀ i ∈ ids k', r0.2.next ≤ i := by
  obtain ⟨_, k, k', _, h1, h2, _, _, _, h3⟩ := callee_change flush1 (v0 := .host 0) (v := .host 1) (i0 := 0) (i := 1)
    (by decide +kernel) rfl (by decide +kernel) rfl
  exact ⟨k, k', h1, h2, h3 (by decide)⟩

theorem flush2 : TagFlush ops prog r1.1 r2.1 r1.2 r2.2 w2 inIf 0 (calleeRd c false false 1 callee1) false
    [.ret (.str "x")] (E inIf r1.1) (K inIf r1.1) (K inIf r2.1) where
  start := ⟨[], st0, st0_ok.1, st0_ok.2, h1⟩
  flush := ⟨20, e2⟩
  tag := ⟨_, rfl, rfl⟩
  before := ⟨_, part_eq (by decide +kernel)⟩
  after := ⟨_, _, part_eq (by decide +kernel)⟩

/-- `callee_change` with the same snippet. -/
example : ∃ k k', (K inIf r1.1)[0]? = some (.blk 2 [k]) ∧ (K inIf r2.1)[0]? = some (.blk 2 [k']) ∧ Same k k' := by
  obtain ⟨_, k, k', _, h1, h2, _, _, h3, _⟩ := callee_change flush2 (v0 := .host 1) (v := .host 1) (i0 := 1) (i := 1)
    (by decide +kernel) rfl (by decide +kernel) rfl
  exact ⟨k, k', h1, h2, h3 rfl⟩

/-- `optional_change`: the second tag gets a snippet, and then loses it. -/
example : (K [] r0.1)[6]? = some (.blk 0 []) ∧ (∃ k', (K [] r1.1)[6]? = some (.blk 2 [k'])) ∧
    (K [] r2.1)[6]? = some (.blk 0 []) := by
  have t1 : TagFlush ops prog r0.1 r1.1 r0.2 r1.2 w1 [] 6 (calleeRd c false true 0 (.var "o")) true []
      (E [] r0.1) (K [] r0.1) (K [] r1.1) :=
    ⟨⟨[], st0, st0_ok.1, st0_ok.2, h0⟩, ⟨20, e1⟩, ⟨_, rfl, rfl⟩, ⟨_, part_eq (by decide +kernel)⟩,
      ⟨_, _, part_eq (by decide +kernel)⟩⟩
  have t2 : TagFlush ops prog r1.1 r2.1 r1.2 r2.2 w2 [] 6 (calleeRd c false true 0 (.var "o")) true []
      (E [] r1.1) (K [] r1.1) (K [] r2.1) :=
    ⟨⟨[], st0, st0_ok.1, st0_ok.2, h1⟩, ⟨20, e2⟩, ⟨_, rfl, rfl⟩, ⟨_, part_eq (by decide +kernel)⟩,
      ⟨_, _, part_eq (by decide +kernel)⟩⟩
  obtain ⟨a1, _, k, _, a2, _⟩ := (optional_change t1 (v0 := .undef) (v := .host 1) (by decide +kernel)
    (by decide +kernel)).2 rfl 1 rfl
  obtain ⟨a3, _⟩ := (optional_change t2 (v0 := .host 1) (v := .undef) (by decide +kernel) (by decide +kernel)).1 rfl rfl
  exact ⟨a1, ⟨k, a2⟩, a3⟩

/-- `tag_removed`: the flush after `on = false` removes the if block with the render tag. -/
example : ∃ k evs, sub (tagPlace inIf 0 1) r2.1 = some k ∧ r3.2.log = r2.2.log ++ evs ∧ ∀ i ∈ ids k, i ∉ ids r3.1 := by
  have hk : (sub (tagPlace inIf 0 1) r2.1).isSome = true := by decide +kernel
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hx : (sub inIf r3.1).isNone = true := by decide +kernel
  obtain ⟨evs, h3, h4, _⟩ := tag_removed st0_ok.1 st0_ok.2 h2 e3 hk (Option.isNone_iff_eq_none.mp hx)
  exact ⟨k, evs, hk, h3, h4⟩

/-- `tag_removed` with an effect, when the if block is removed right after the mount. -/
example : (atts (K inIf r0.1 |>.headD .none)).map (·.2) = [.str "x"] := by decide +kernel

/-- `snippet_identity` for the snippet `a`, over two flushes. -/
example : ∃ i, ∀ σ, envLook ops σ (E [] r0.1) "a" = ([], .ok (.host i)) ∧
    ∃ L, sub [] r2.1 = some (.fr (E [] r0.1) (own [] r0.1) L) := by
  obtain ⟨i, h⟩ := snippet_identity (a := []) st0_ok.1 st0_ok.2 h0 rfl (part_eq (by decide +kernel)) (nm := "a")
    (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) (by decide)
  have hl : Lives ops prog [] r0.1 r0.2 r2.1 r2.2 := .flush w2 (.flush w1 .refl e1 rfl) e2 rfl
  exact ⟨i, fun σ => ⟨(h hl).2 (h := r0.2.toHp) .refl (by simp) σ, (h hl).1⟩⟩

/-- `nullish_throws`: a variable with the value `undefined`, and `nullish_never` for a tag of the program. -/
example : (∃ e, mN ops 1 (E [] r0.1) (renderNd c false false (.var "o") []) r0.2 = .error (.js e) ∧
      e = code "invalid_snippet") ∧ nullish (.host 0) = false := by
  obtain ⟨e, h3, _, h4⟩ := nullish_throws (c := c) (nr := false) (f := .var "o") (args := []) (E := E [] r0.1) rfl rfl
    0 r0.2 (v := .undef) (by decide +kernel) rfl
  exact ⟨⟨e, h3, h4 rfl⟩, nullish_never (a := inIf) (c := c) (nr := false) (f := callee1) (args := [.lit (.str "x")])
    st0_ok.1 st0_ok.2 h0 rfl (j := 0) rfl (part_eq (by decide +kernel)) (by decide +kernel)⟩

/-- `direct_call` and `stringify`: calls and conversions of the snippet `a`. -/
example : (eval ops r0.2.cells (E [] r0.1) (evalS c (.call (.var "a") [.lit (.num 1)]))).2 =
      .error (code "invalid_snippet_arguments") ∧
    (eval ops r0.2.cells (E [] r0.1) (evalS c (.bin "+" (.lit (.str "")) (.var "a")))).2 =
      .error (code "snippet_without_render_tag") ∧
    (eval ops r0.2.cells (E [] r0.1) (textRd c (.arr [.lit (.num 1), .var "a"]))).2 =
      .error (code "snippet_without_render_tag") :=
  ⟨direct_call ops _ _ (c := c) rfl (by simp [Operator]) (n := 0) (vs := [.num 1]) (by decide +kernel) rfl
      (direct_call_cases .client _ (.inr (.inr ⟨_, _, rfl, by decide⟩))),
    ((stringify ops _ _ (c := c) rfl (n := 0) (by decide +kernel)).2.2.2.1 "+" (by simp [Converts]) _ (.str "")
      (.str "") rfl rfl).1,
    (stringify_array ops _ _ (c := c) rfl (n := 0) (pre := [.num 1]) (post := [])
      (fun x h => by cases List.mem_singleton.mp h; exact ⟨toStr (.num 1), by simp [item, str]⟩) (by decide +kernel)).2⟩

/-- `optional_tag`, `optional_link`: the tag `{@render o?.f.g()}` is optional, and with an `o` that is `undefined`
    its callee is `undefined`; `{@render (o?.f)()}` and `{@render f(o?.x)}` are not optional. -/
example : outer 0 [.ident "o", .punct "?.", .ident "f", .punct ".", .ident "g", .punct "(", .punct ")"] = true ∧
    outer 0 [.punct "(", .ident "o", .punct "?.", .ident "f", .punct ")", .punct "(", .punct ")"] = false ∧
    outer 0 [.ident "f", .punct "(", .ident "o", .punct "?.", .ident "x", .punct ")"] = false ∧
    (eval ops r0.2.cells (E [] r0.1)
      (calleeRd c false true 1 (chains (.mem (.mem (.var "o") "f" true) "g" false)))).2 = .ok .undef :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    optional_link ops _ _ c (g := .var "o") (pre := []) (post := []) (w := .undef) (by decide +kernel) rfl
      (fun _ h => by cases h)⟩

/-! ## Instance exports -/

/-- `C`, which exports the snippet `foo` as `ex`. -/
def compC : Comp := ⟨"C", [], [.state "n" (.ret (.num 1)), .snippet "foo" [ident "p"] [.el "i" none [] [.text (rv "n")]]],
  [("ex", "foo")], [], fun _ _ => false⟩
/-- `Main`, with the translation of `<C bind:this={r} />` and `{#if r}{@render r.ex()}{/if}`. -/
def compMain : Comp := ⟨"Main", [], [.state "r" (.ret .undef),
  .ifb (.ret (.bool true)) [.const "bind:this" (rv "r"), .render (rv "component:C") false []] [],
  .ifb (rv "r") [renderNd c false false (.mem (.var "r") "ex" false) []] []], [], [], fun _ _ => false⟩

/-- The store before the mount. -/
def s0 : St TV := ⟨match initial c [compMain, compC] with | .ok h => h | .error _ => ⟨[], []⟩, 0, []⟩
/-- The base scope. -/
def env : Env TV := baseEnv [compMain, compC]
/-- The root. -/
def top : List (Nd TV) := root [compMain, compC]
/-- The mount. -/
def m0 : In TV × St TV := res (.none, s0) (mF ops 20 env top s0)
/-- The mount with `bind:this`. -/
@[irreducible] def mr : R TV (In TV × St TV × List Nat) := settle [[], [("ex", "foo")]] 20 top 5 [] m0.1 m0.2
def m1 : In TV × St TV × List Nat := res (.none, s0, []) mr

theorem s0_ok : Wf s0.toHp ∧ Below s0.toHp env := initial_ok (c := c) (comps := [compMain, compC]) rfl
theorem m0_eq : mF ops 20 env top s0 = .ok (m0.1, m0.2) := done_pair _ (by decide +kernel)
theorem done_triple {α β γ : Type} (d : α × β × γ) {r : R TV (α × β × γ)} (h : done r = true) :
    r = .ok ((res d r).1, (res d r).2.1, (res d r).2.2) := done_ok d h
theorem m1_eq : settle [[], [("ex", "foo")]] 20 top 5 [] m0.1 m0.2 = .ok (m1.1, m1.2.1, m1.2.2) := by
  have h : mr = .ok (m1.1, m1.2.1, m1.2.2) := done_triple _ (by decide +kernel)
  unfold mr at h
  exact h
attribute [irreducible] m0 m1 r0 r1 r2 r3
theorem m1_reach : Reach ops env top s0 m1.1 m1.2.1 := settle_reach 5 (.mount m0_eq) m1_eq

/-- The places of the instances of `Main` and of `C`, and of the consequent with the render tag. -/
def pMain : List Step := [.node 0, .part 2 0]
def pC : List Step := pMain ++ [.node 1, .part 1 0, .node 1, .part 3 0]
def pTag : List Step := pMain ++ [.node 2, .part 1 0]

/-- `export_value` and `export_rendered`: `Main` renders the snippet of `C`, with the state of `C`. -/
example : Pkg10TemplateTags06.Examples.tagsL (view m1.1) = ["i"] ∧
    ∃ i k, m1.2.1.snips[i]? = some ⟨[ident "p"], [.el "i" none [] [.text (rv "n")]], E pC m1.1⟩ ∧
      (K pTag m1.1)[0]? = some (.blk (i + 1) [k]) := by
  refine ⟨by decide +kernel, ?_⟩
  have hl := reach_later s0_ok.1 s0_ok.2 m1_reach
  have hC : tmpl m1.2.1.toHp pC top = some (compC.decls ++ []) := tmpl_later hl _ rfl
  have hT : tmpl m1.2.1.toHp pTag top = some [renderNd c false false (.mem (.var "r") "ex" false) []] :=
    tmpl_later hl _ rfl
  obtain ⟨i, k, h3, h4, _⟩ := export_rendered s0_ok.1 s0_ok.2 m1_reach (a := pC) hC (part_eq (by decide +kernel))
    (nm := "foo") (.tail _ (.head _)) (by decide) (by decide) (specs := [("ex", "foo")]) (by decide) (.head _)
    (a2 := pTag) hT (part_eq (by decide +kernel)) (j := 0) (c := c) (nr := false) (opt := false) (o := false)
    (args := []) (r := "r") rfl (σ := m1.2.1.cells) (by decide +kernel)
  exact ⟨i, k, h3, h4⟩

/-! ## The static side -/

/-- `<C let:x>text</C>`. -/
def letElement : Element := {
  form := .component, name := "C", nameSpan := ⟨1, 2⟩,
  attributes := [.directive ⟨.let_, "x", [], none, ⟨3, 8⟩, ⟨3, 8⟩⟩],
  children := [.expressionTag ⟨⟨.expression, ⟨10, 11⟩, "1"⟩, ⟨9, 12⟩⟩], ending := default, span := ⟨0, 16⟩ }

/-- `let_children_read`: a component with `let { a, children } = $props()`. -/
example (σ : List TV) (tag clo : Env TV) :
    envLook ops σ (paramScope ops tag [ident "a", ident "children"] (propArgs false false letElement [] ["a", "children"]) clo)
      "children" = ([], .ok invalidDefault) :=
  let_children_read false false letElement rfl rfl rfl [] (i := 1) rfl rfl (by simp [paramNames]) σ tag clo

/-- `instance_export_accepted`: the hypothesis holds in every component without a module script. -/
example (u : SvelteStatic.Unified.UInput) (comp : Component) (h : SvelteStatic.moduleScript comp = none)
    (s : ExportSpecifier) : ¬ SvelteStatic.Pkg01SourceText03.ReportedAt u comp .snippet_invalid_export s.span :=
  (Static.instance_export_accepted u comp s (fun m hm => by
    obtain ⟨_, _, h1, _⟩ := hm
    simp [h, SvelteStatic.itemsOf] at h1)).1

end SvelteRender.Pkg10TemplateTags08.Examples
