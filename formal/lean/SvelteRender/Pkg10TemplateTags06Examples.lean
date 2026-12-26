/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: the hypotheses of the theorems can be satisfied
  together. The programs, with the values of the subcommand `snippet-instances`, are

    {@render s('a')}{@render s('b')}{@render t()}
    {#snippet s(p)}{let n = $state(0)}<p {@attach probe(n)}>{p}</p>{/snippet}
    {#snippet t()}{@render s('c')}{/snippet}

  and `{#snippet down(k)}<i>{#if k}{@render down(k - 1)}{/if}</i>{/snippet}{@render down(2)}`.
-/
import SvelteRender.Pkg10TemplateTags06Core
import SvelteRender.Pkg10TemplateTags06Effects

namespace SvelteRender.Pkg10TemplateTags06.Examples

open SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06.Cmd

set_option autoImplicit false

/-- The name `s` as an expression. -/
def rv (s : String) : Rd TV TV := .read s .ret

/-- The body of `s`. -/
def body : List (Nd TV) :=
  [.state "n" (.ret (.num 0)), .el "p" (some (rv "n")) [] [.text (rv "p")]]

/-- The first program. -/
def prog : List (Nd TV) :=
  [.render (rv "s") false [.ret (.str "a")], .render (rv "s") false [.ret (.str "b")], .render (rv "t") false [],
    .snippet "s" [ident "p"] body, .snippet "t" [] [.render (rv "s") false [.ret (.str "c")]]]

/-- The body of `down`. -/
def downBody : List (Nd TV) := [.el "i" none [] [.ifb (rv "k")
  [.render (rv "down") false [.read "k" (fun k => .ret (binop "-" k (.num 1)))]] []]]

/-- The second program. -/
def down : List (Nd TV) :=
  [.snippet "down" [ident "k"] downBody, .render (rv "down") false [.ret (.num 2)]]

/-- The empty store. -/
def st0 : St TV := ⟨⟨[], []⟩, 0, []⟩

theorem st0_ok : Wf st0.toHp ∧ Below st0.toHp [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Whether a computation completes. -/
def done {α : Type} : R TV α → Bool | .ok _ => true | .error _ => false
/-- The result of a computation. -/
def res {α : Type} (d : α) : R TV α → α | .ok a => a | .error _ => d
theorem done_ok {α : Type} (d : α) : ∀ {r : R TV α}, done r = true → r = .ok (res d r)
  | .ok _, _ => rfl
  | .error _, h => by cases h
theorem done_pair {α β : Type} (d : α × β) {r : R TV (α × β)} (h : done r = true) :
    r = .ok ((res d r).1, (res d r).2) := done_ok d h

/-- The scope, the state cells and the instances of a fragment. -/
def parts : In TV → Env TV × List Nat × List (In TV)
  | .fr e o k => (e, o, k)
  | _ => ([], [], [])
/-- Whether an instance is one of a fragment. -/
def isFr : In TV → Bool | .fr _ _ _ => true | _ => false
theorem parts_eq : ∀ {x : In TV}, isFr x = true → x = .fr (parts x).1 (parts x).2.1 (parts x).2.2
  | .fr _ _ _, _ => rfl

/-- The instance of the first program, and the store. -/
def r1 : In TV × St TV := res (.none, st0) (mF ops 20 [] prog st0)
/-- The scope of its root fragment. -/
def E1 : Env TV := (parts r1.1).1
/-- The instances of the nodes of its root fragment. -/
def K1 : List (In TV) := (parts r1.1).2.2
/-- The instance of the node number `i`. -/
def at1 (i : Nat) : In TV := (K1[i]?).getD .none

theorem r1_eq : mF ops 20 [] prog st0 = .ok (r1.1, r1.2) := done_pair _ (by decide +kernel)
theorem r1_fr : r1.1 = .fr E1 (parts r1.1).2.1 K1 := parts_eq (by decide +kernel)
attribute [irreducible] r1 E1 K1
theorem reached : Reach ops [] prog st0 r1.1 r1.2 := .mount r1_eq
theorem frag1 : Frag r1.2.toHp prog r1.1 E1 prog K1 := by rw [r1_fr]; exact .here
theorem at1_eq {i : Nat} (h : (K1[i]?).isSome = true) : K1[i]? = some (at1 i) := by
  unfold at1; cases h' : K1[i]? with
  | none => rw [h'] at h; cases h
  | some y => rfl

attribute [irreducible] at1

mutual
/-- The tags of a DOM, in document order. -/
def tags : Ht → List String
  | .text _ => []
  | .el tag k => tag :: tagsL k
/-- `tags` for a list. -/
def tagsL : List Ht → List String
  | [] => []
  | x :: xs => tags x ++ tagsL xs
end

/-- An event: whether it is a run, the effect, and the value. -/
def event : Ev TV → Bool × Nat × TV
  | .run i v => (true, i, v)
  | .stop i v => (false, i, v)

/-- What the instance shows, which state cells and effects there are, and the server output. -/
example : tagsL (view r1.1) = ["p", "p", "p"] ∧ owned r1.1 = [0, 1, 2] ∧
    r1.2.log.map event = [(true, 1, .num 0), (true, 4, .num 0), (true, 7, .num 0)] ∧
    sF ops 20 [] prog st0.toHp = .ok (view r1.1, r1.2.toHp) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, (server_client st0_ok.1 st0_ok.2 r1_eq).1⟩

/-- The scope of the root fragment. -/
theorem opened1 : ∃ own, Opened [] prog E1 own r1.2.toHp := by
  have h := (reach_shows st0_ok.1 st0_ok.2 reached).1
  rw [r1_fr] at h
  cases h with | mk h1 _ => exact ⟨_, h1⟩

/-- `tag_renders` and `renders_declared`: the hypotheses hold for the second render tag, which is before the
    block of `s`. -/
example : ∃ i before k after, K1 = before ++ .blk (i + 1) [k] :: after ∧
    viewL K1 = viewL before ++ (view k ++ viewL after) ∧
    ShF ops r1.2.toHp (paramScope ops E1 [ident "p"] [.ret (.str "b")] E1) body k := by
  obtain ⟨own, h⟩ := opened1
  exact renders_declared ops_lawful st0_ok.1 st0_ok.2 reached h (by decide)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) .refl (by decide) (pre := [_]) frag1

/-- `renders_itself` for two snippets of one fragment: the body of `t` renders `s`. -/
example : ∃ E K, Frag r1.2.toHp prog r1.1 E [.render (rv "s") false [.ret (.str "c")]] K ∧
    ∃ i before k after, K = before ++ .blk (i + 1) [k] :: after ∧
      viewL K = viewL before ++ (view k ++ viewL after) ∧
      ShF ops r1.2.toHp (paramScope ops E [ident "p"] [.ret (.str "c")] E1) body k := by
  obtain ⟨own, h⟩ := opened1
  obtain ⟨s, as, k, bs, h1, h2, h3, _, _, h5⟩ := tag_renders st0_ok.1 st0_ok.2 reached (v := .host 1) (i := 1)
    (pre := [_, _]) frag1 (by decide +kernel) rfl
  obtain ⟨j, h6, h7⟩ := snippet_read ops h (by decide) (x := "t") (ps := [])
    (b := [.render (rv "s") false [.ret (.str "c")]])
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
  have hj : j = 1 := by
    have h8 : (envLook ops r1.2.cells E1 "t").2 = .ok (.host 1) := by decide +kernel
    rw [h6] at h8
    cases h8; rfl
  subst hj
  rw [h1] at h7
  cases h7
  cases h5 with
  | @mk _ E' _ own' ks h8 h9 =>
    have hl : as.length = 2 := h3.length.symm
    have h10 : Frag r1.2.toHp prog r1.1 E' [.render (rv "s") false [.ret (.str "c")]] ks := by
      have h11 : K1[2]? = some (.blk (1 + 1) [.fr E' own' ks]) := by
        rw [h2, List.getElem?_append_right (by omega)]; simp [hl]
      rw [r1_fr]
      exact .render (j := 2) (i := 1) rfl h11 h1 .here
    exact ⟨E', ks, h10, renders_itself ops_lawful st0_ok.1 st0_ok.2 reached h (by decide)
      (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
      (args0 := []) h8 (by decide) (by decide) (by decide) (pre := []) rfl h10⟩

/-- The flush after the assignment 7 to the state of the first instance of `s`. -/
def u1 : List (In TV) × St TV := res ([], st0) (uL ops 20 E1 prog K1 (r1.2.write [(0, .num 7)]))
theorem u1_eq : uL ops 20 E1 prog K1 (r1.2.write [(0, .num 7)]) = .ok (u1.1, u1.2) :=
  done_pair _ (by decide +kernel)
attribute [irreducible] u1

/-- `state_separate`: the second instance does not see the state, and the only effect that runs is the one
    of the first instance. -/
example : u1.1[1]? = some (at1 1) ∧ (∀ c ∈ owned (at1 1), u1.2.cells[c]? = r1.2.cells[c]?) ∧
    owned (at1 0) = [0] ∧ owned (at1 1) = [1] ∧
    u1.2.log.drop 3 = [.stop 1 (.num 0), .run 1 (.num 7)] ∧ 1 ∈ ids (at1 0) := by
  obtain ⟨h1, _, h2⟩ := state_separate st0_ok.1 st0_ok.2 reached frag1 (i := 0) (j := 1) (by decide)
    (at1_eq (by decide +kernel)) (at1_eq (by decide +kernel)) (ws := [(0, .num 7)])
    (fun w h => by cases List.mem_singleton.mp h; decide +kernel)
    (fun w h i hi s hs => by
      cases List.mem_singleton.mp h
      have h3 : ∀ i ∈ shown (at1 1), 0 ∉ ((r1.2.snips[i]?).map (fun s => envCells s.env)).getD [] := by
        decide +kernel
      have h4 := h3 i hi
      rw [hs] at h4
      exact h4) u1_eq
  refine ⟨h1, h2, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  have h3 : (u1.2.log.drop 3).map event = [(false, 1, .num 0), (true, 1, .num 7)] := by decide +kernel
  have inj : ∀ a b : Ev TV, event a = event b → a = b := by
    intro a b h; cases a <;> cases b <;> cases h <;> rfl
  exact (List.map_inj_right inj).mp (h3.trans rfl)

/-- `flush_in_place` for the first render tag. -/
example : ∃ env own ks ks', ∃ s : Sn TV, K1[0]? = some (.blk 1 [.fr env own ks]) ∧
    u1.1[0]? = some (.blk 1 [.fr env own ks']) ∧ fixedL ks' = fixedL ks ∧
    ShF ops u1.2.toHp (paramScope ops E1 s.params [.ret (.str "a")] s.env) s.body (.fr env own ks') := by
  obtain ⟨h1, h2, h3⟩ := reach_shows st0_ok.1 st0_ok.2 reached
  obtain ⟨h4, h5⟩ := frag_shows h2 frag1 h1 h3
  obtain ⟨s, as, k, bs, _, h7, h8, _, _, h9⟩ := tag_renders st0_ok.1 st0_ok.2 reached (v := .host 0) (i := 0)
    (pre := []) frag1 (by decide +kernel) rfl
  cases as with
  | cons a as => have := h8.length; simp at this
  | nil =>
    cases h9 with
    | @mk _ E _ own ks h10 h11 =>
      have h12 : K1[0]? = some (.blk (0 + 1) [.fr E own ks]) := by rw [h7]; rfl
      obtain ⟨s', ks', _, a2, a3, a4⟩ := flush_in_place h4 (write_later r1.2 [(0, .num 7)])
        (write_wf h2 _) (fun c hc => by rw [write_length]; exact h5 c hc) u1_eq (j := 0) rfl h12
        (v := .host 0) (by decide +kernel) rfl
      exact ⟨E, own, ks, ks', s', h12, a2, a3, a4⟩

/-- The flush of the component after the same assignment. -/
def f1 : In TV × St TV := res (.none, st0) (uF ops 21 prog r1.1 (r1.2.write [(0, .num 7)]))
theorem f1_eq : uF ops 21 prog r1.1 (r1.2.write [(0, .num 7)]) = .ok (f1.1, f1.2) :=
  done_pair _ (by decide +kernel)
attribute [irreducible] f1

/-- `component_separate`: the second instance is as it was. -/
example : ∃ K', Frag f1.2.toHp prog f1.1 E1 prog K' ∧ K'[1]? = some (at1 1) ∧
    ∀ c ∈ owned (at1 1), f1.2.cells[c]? = r1.2.cells[c]? := by
  obtain ⟨K', h1, h2, _, h3⟩ := component_separate st0_ok.1 st0_ok.2 reached frag1 (i := 0) (j := 1) (by decide)
    (at1_eq (by decide +kernel)) (at1_eq (by decide +kernel)) (ws := [(0, .num 7)])
    (fun w h => by cases List.mem_singleton.mp h; decide +kernel)
    (fun w h i hi s hs => by
      cases List.mem_singleton.mp h
      have h3 : ∀ i ∈ shown (at1 1), 0 ∉ ((r1.2.snips[i]?).map (fun s => envCells s.env)).getD [] := by
        decide +kernel
      have h4 := h3 i hi
      rw [hs] at h4
      exact h4) f1_eq
  exact ⟨K', h1, h2, h3⟩

/-- `component_in_place` for the second render tag, and `effect_current` for the element in its body. -/
example : ∃ env own ks ks' K', K1[1]? = some (.blk 1 [.fr env own ks]) ∧
    Frag f1.2.toHp prog f1.1 E1 prog K' ∧ K'[1]? = some (.blk 1 [.fr env own ks']) ∧
    fixedL ks' = fixedL ks ∧
    ∃ id i t v k a b, ks[1]? = some (.el id "p" (some (i, t, v)) env [] k) ∧
      (eval ops r1.2.cells env (rv "n")).2 = .ok v ∧ r1.2.log = a ++ .run i v :: b ∧
      ∀ ev ∈ b, ev.id ≠ i := by
  obtain ⟨s, as, k, bs, h0, h7, h8, _, _, h9⟩ := tag_renders st0_ok.1 st0_ok.2 reached (v := .host 0) (i := 0)
    (pre := [_]) frag1 (by decide +kernel) rfl
  have hl : as.length = 1 := h8.length.symm
  cases h9 with
  | @mk _ E _ own ks h10 h11 =>
    have h12 : K1[1]? = some (.blk (0 + 1) [.fr E own ks]) := by
      rw [h7, List.getElem?_append_right (by omega)]; simp [hl]
    have hs : Stay ops f1.2.toHp prog r1.1 E1 prog K1 := by rw [r1_fr]; exact .here
    obtain ⟨s', K', ks', _, a2, a3, a4, _, _⟩ := component_in_place st0_ok.1 st0_ok.2 reached f1_eq hs (j := 1)
      rfl h12 (v := .host 0) (by decide +kernel) rfl
    have hb : s.body = body := by
      have h13 : (r1.2.snips[0]?).map (·.body.length) = some 2 := by decide +kernel
      obtain ⟨o, h⟩ := opened1
      obtain ⟨j, h6, h14⟩ := snippet_read ops h (by decide) (x := "s") (ps := [ident "p"]) (b := body)
        (.tail _ (.tail _ (.tail _ (.head _)))) (by decide)
      have hj : j = 0 := by
        have h15 : (envLook ops r1.2.cells E1 "s").2 = .ok (.host 0) := by decide +kernel
        rw [h6] at h15; cases h15; rfl
      subst hj
      rw [h0] at h14; cases h14; rfl
    have hf : Frag r1.2.toHp prog r1.1 E body ks := by
      rw [r1_fr]; exact .render (j := 1) (i := 0) rfl h12 h0 (hb ▸ .here)
    exact ⟨E, own, ks, ks', K', h12, a2, a3, a4,
      effect_current st0_ok.1 st0_ok.2 reached hf (j := 1) (tag := "p") (e := rv "n") rfl⟩

/-- `init_reads_snippet`: `{@const f = s}{let g = $state(s)}{#snippet s()}{/snippet}`. -/
example : ∃ r, openF ops [] [.const "f" (rv "s"), .state "g" (rv "s"), .snippet "s" [] []] st0.toHp = .ok r ∧
    (envLook ops r.2.2.cells r.1 "f").2 = .ok (.host 0) ∧ r.2.2.cells = [.host 0] :=
  ⟨_, done_ok ([], [], st0.toHp) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- A snippet that renders itself, with a render that ends. -/
example : ∃ r, mF ops 40 [] down st0 = .ok r ∧ tagsL (view r.1) = ["i", "i", "i"] :=
  ⟨_, done_ok (.none, st0) (by decide +kernel), by decide +kernel⟩

end SvelteRender.Pkg10TemplateTags06.Examples
