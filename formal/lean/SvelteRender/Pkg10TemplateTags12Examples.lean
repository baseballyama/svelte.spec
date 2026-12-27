/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the hypotheses of the theorems of
  `Pkg10TemplateTags12Reqs.lean` can be satisfied together. The programs, with the values of the subcommand
  `declaration-tags`, are

    <p>{let p = 1, s = $state(n)}{const { d } = $derived({ d: s + p })}{p}{s}{d}
      <button onclick={() => { p = p + 1; }}>p</button><button onclick={() => { s = s + 1; }}>s</button></p>

  in a component with `let n = $state(1)`; `{let s = $state(n)}{s}` with the second button; the tags `{let x = 1}{@const a = x}{const z = 2}{@const b = a}` in legacy mode;
  and tags that read a later binding.
-/
import SvelteRender.Pkg10TemplateTags12Reqs
import SvelteRender.Pkg10TemplateTags12Scopes

namespace SvelteRender.Pkg10TemplateTags12.Examples

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Pat strictEq)

set_option autoImplicit false

/-- `e + 1` and the like. -/
def plus (a b : TE) : TE := .bin "+" a b
def one : TE := .lit (.num 1)

def dp : Dcl := ⟨.plain, some "p", .id "p", one⟩
def ds : Dcl := ⟨.state, some "s", .id "s", .var "n"⟩
def dd : Dcl := ⟨.derived, some "d", .obj (.cons (.lit (.name "d")) (.id "d") .nil), .obj [("d", plus (.var "s") (.var "p"))]⟩

/-- The content of the element. -/
def kids : List Nd := [.tag (.decl [dp, ds]), .tag (.decl [dd]), .text (.var "p"), .text (.var "s"), .text (.var "d"),
  .btn "p" [("p", plus (.var "p") one)], .btn "s" [("s", plus (.var "s") one)]]
def prog : List Nd := [.el "p" kids]

/-- `let n = $state(1);` -/
def σ : Vals := [("n", .int 1)]
/-- The client in runes mode. -/
def C : Cfg := ⟨false, false, 9⟩

/-- Whether an evaluation has completed. -/
def done {α : Type} : Res α → Bool | (.ok _, _) => true | _ => false
/-- The value of an evaluation. -/
def res {α : Type} (a : α) : Res α → α | (.ok b, _) => b | _ => a
theorem done_eq {α : Type} {a : α} : ∀ {r : Res α}, done r = true → r = (.ok (res a r), r.2)
  | (.ok _, _), _ => rfl
  | (.error _, _), h => by cases h

/-- The instance and the store after the clicks `l`. -/
def inst (l : List Nat) : In := res .none (session C σ prog l)
def store (l : List Nat) : Store := (session C σ prog l).2

theorem reach (l : List Nat) (h : done (session C σ prog l) = true) : Reach C prog σ (inst l) (store l) :=
  ⟨l, by unfold inst store; exact done_eq h⟩

/-- The content of the element, and its scope. -/
def content : In → Option (Scope × List In) | .frag _ [.el (.frag env ks)] => some (env, ks) | _ => none

theorem sub {x : In} {env : Scope} {ks : List In} (h : content x = some (env, ks)) : Sub prog x kids env ks := by
  unfold content at h
  split at h
  · cases h; exact .el (i := 0) rfl rfl .here
  · cases h

/-- The instance after two clicks of `p`. -/
def after : List Nat := [0, 0]
theorem after_reach : Reach C prog σ (inst after) (store after) := reach _ (by decide +kernel)

/-- The scope of the content: the cells 1, 2 and 3. -/
def env : Scope := [("p", 1), ("s", 2), ("d", 3), ("n", 0)]

theorem after_sub : ∃ ks, content (inst after) = some (env, ks) := ⟨_, rfl⟩

/-- `evaluate_once`, `before_use`: such an instance exists; its declarators run once, in the source order, and the
    texts are current. -/
example : ∃ x s ks, Reach C prog σ x s ∧ Sub prog x kids env ks ∧ runs 1 s.log = 1 ∧ runs 2 s.log = 1 ∧
    ∃ ds t, ks[4]? = some (.text ds t) ∧ Gives s env (textP (.var "d")) t := by
  obtain ⟨ks, hk⟩ := after_sub
  refine ⟨_, _, ks, after_reach, sub hk, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · obtain ⟨_, _, _, h, _⟩ := before_use after_reach (sub hk)
    exact h 4 _ rfl

/-- `state_shown` and `derived_shown`: the texts of `s` and `d`; the derived has read the variable `p`, to which a handler
    has assigned. -/
example : (∃ ks ds v, content (inst after) = some (env, ks) ∧ ks[3]? = some (.text ds (textOf v)) ∧
      ∃ sl, (store after).cells[2]? = some (.var true sl) ∧ sl.vals.lookup "s" = some v) ∧
    ∃ ks ds v, content (inst after) = some (env, ks) ∧ ks[4]? = some (.text ds (textOf v)) ∧ Now (store after) 3 "d" v := by
  obtain ⟨ks, hk⟩ := after_sub
  refine ⟨?_, ?_⟩
  · obtain ⟨ds, v, h1, h2⟩ := state_shown after_reach (sub hk) (p := 3) (y := "s") rfl (c := 2) rfl
      (sl := ((store after).slots 2)) rfl
    exact ⟨ks, ds, v, hk, h1, _, rfl, h2⟩
  · obtain ⟨ds, v, h1, h2⟩ := derived_shown after_reach (sub hk) (p := 4) (y := "d") rfl (c := 3) rfl rfl ⟨_, _, rfl⟩
    exact ⟨ks, ds, v, hk, h1, h2⟩

/-- `let_plain`: the click of `p` assigns only to a variable without a rune, and changes its value. -/
example : (click C prog (scriptScope σ) 0 (inst after) (store after)).1 = .ok (inst after) ∧
    ((click C prog (scriptScope σ) 0 (inst after) (store after)).2.slots 1).vals = [("p", .int 4)] := by
  refine ⟨?_, rfl⟩
  rw [let_plain after_reach (k := 0) (b := (env, [("p", plus (.var "p") one)])) rfl (fun a ha => ?_)]
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨1, _, rfl, rfl⟩

/-- `let_plain_value` for this assignment. -/
example : ∃ s' n, assign C env ("p", plus (.var "p") one) (store after) = (.ok (), s') ∧
    look (get C.depth []) env "p" s' = (.ok ⟨"p", 1, ⟨false, n, .int 4⟩⟩, s') :=
  let_plain_value (by decide) (c := 1) (sl := (store after).slots 1) (w := .int 3) rfl rfl rfl rfl

/-- `plain_keeps_value`: the click of `p` does not assign to `s`. -/
example : ∀ x' s', click C prog (scriptScope σ) 0 (inst after) (store after) = (.ok x', s') → runs 2 s'.log = 1 :=
  fun _ _ hk => (plain_keeps_value after_reach hk (c := 2) rfl (fun b hb a ha => by
    cases (show some _ = some b from hb)
    simp only [List.mem_singleton] at ha
    subst ha
    decide)).2

/-- `{let s = $state(n)}{s}<button onclick={() => { s = s + 1; }}>s</button>`. -/
def prog2 : List Nd := [.tag (.decl [ds]), .text (.var "s"), .btn "s" [("s", plus (.var "s") one)]]
def x2 : In := res .none (session C σ prog2 [])
def s2 : Store := (session C σ prog2 []).2
theorem reach2 : Reach C prog2 σ x2 s2 := ⟨[], done_eq (a := .none) (by decide +kernel)⟩

/-- The assignment `s = s + 1` for the value 1. -/
theorem assigned2 : assigns C [("s", 1), ("n", 0)] [("s", plus (.var "s") one)] s2 =
    (.ok (), s2.put 1 (.var true ⟨[("s", .int 2)], fun y => if y = "s" then 1 else 0⟩) []) := by
  have hs : strictEq (.int 1) (.int 2) = false := by simp [strictEq, Pkg09ControlFlow06.Val.beq]
  have hw : write 1 "s" (.int 2) s2 = (.ok (), s2.put 1 (.var true ⟨[("s", .int 2)], fun y => if y = "s" then 1 else 0⟩) []) := by
    show (if true && strictEq (.int 1) (.int 2) then _ else _) = _
    rw [hs]; rfl
  show (write 1 "s" (.int 2) s2).andThen _ = _
  rw [hw]; rfl

/-- The click completes. -/
theorem clicked2 : ∃ x' s', click C prog2 (scriptScope σ) 0 x2 s2 = (.ok x', s') := by
  show ∃ x' s', upF C prog2 (scriptScope σ) (some x2)
    (assigns C [("s", 1), ("n", 0)] [("s", plus (.var "s") one)] s2).2 = (.ok x', s')
  rw [assigned2]
  exact ⟨_, _, done_eq (a := .none) (by decide +kernel)⟩

/-- `state_assigned`: after the click every text that reads `s` shows 2. -/
example : ∃ x' s', click C prog2 (scriptScope σ) 0 x2 s2 = (.ok x', s') ∧
    ∃ sl', s'.cells[1]? = some (.var true sl') ∧ sl'.vals.lookup "s" = some (.int 2) := by
  obtain ⟨x', s', hk⟩ := clicked2
  exact ⟨x', s', hk, (state_assigned reach2 (k := 0) (env0 := [("s", 1), ("n", 0)]) (y := "s") (e := plus (.var "s") one) rfl
    (c := 1) (sl := s2.slots 1) (v := .int 2) (w := .int 1) rfl rfl rfl rfl hk).1⟩

/-- The hypothesis of `derived_shown_unique`: before the click of `p`, no variable without a rune has been assigned to. -/
example : ∀ c x, ¬ Assigned (store []) c x := by
  rintro c x ⟨sl, h1, h2⟩
  match c, h1 with
  | 1, h1 => cases (show some _ = some _ from h1); exact h2 rfl
  | 2, h1 => cases (show some _ = some _ from h1)
  | 0, h1 => cases (show some _ = some _ from h1)
  | 3, h1 => cases (show some _ = some _ from h1)
  | n + 4, h1 => cases (show none = some _ from h1)

/-! ## The order in legacy mode -/

/-- `{let x = 1}{@const a = b}{const z = 2}{@const b = x}`: the const tag `b` moves before `a`. -/
def tags : List Tg := [.decl [⟨.plain, some "x", .id "x", one⟩], .const (some "a") (.id "a") (.var "b"),
  .decl [⟨.plain, some "z", .id "z", one⟩], .const (some "b") (.id "b") (.var "x")]

theorem tags_acyclic : Acyclic tags := by
  refine ⟨fun i => if i = 1 then 1 else 0, fun i j h => ?_, fun i => by simp only [tags, List.length_cons]; split <;> omega⟩
  match i, h with
  | 1, h => cases List.mem_singleton.1 (show j ∈ [3] from h); decide
  | 0, h => cases (show j ∈ [] from h)
  | 2, h => cases (show j ∈ [] from h)
  | 3, h => cases (show j ∈ [] from h)
  | n + 4, h => cases (show j ∈ [] from h)

example : ((Cfg.dcls ⟨true, true, 9⟩ tags).map (·.label)) = [some "x", some "b", some "a", some "z"] := by decide +kernel

/-- `legacy_keeps_tags`, for `x` and `b`: no tag before the first one references `b`. -/
example : ∃ pre mid post, Cfg.dcls ⟨true, true, 9⟩ tags = pre ++ [⟨.plain, some "x", .id "x", one⟩] ++ mid ++
    Tg.dcls (.const (some "b") (.id "b") (.var "x")) ++ post :=
  legacy_keeps_tags tags_acyclic (i := 0) (j := 3) rfl rfl (by decide) (fun _ k hk => absurd hk (Nat.not_lt_zero k))

/-- The hypothesis of `legacy_keeps_tags` is needed: `{@const a = b}{let x = 1}{@const b = x}` evaluates `b` before `x`; where
    const tags run at once this is a ReferenceError. -/
def tags' : List Tg := [.const (some "a") (.id "a") (.var "b"), .decl [⟨.plain, some "x", .id "x", one⟩],
  .const (some "b") (.id "b") (.var "x")]
example : ((Cfg.dcls ⟨true, true, 9⟩ tags').map (·.label)) = [some "b", some "a", some "x"] := by decide +kernel
example : (match (declare ⟨true, true, 9⟩ tags' [] (start [])).1 with | .error (.err n) => n | _ => "") = "ReferenceError" := by
  decide +kernel

/-! ## Creation and the temporal dead zone -/

/-- `const_order`, `evaluated_at_creation`, `state_own`, `destructuring`, `no_tdz`: the creation completes. -/
example : done (declare C (tagsOf kids) (scriptScope σ) (start σ)) = true := by decide +kernel
example : C.eager ds = true := rfl

/-- `reads_preceding`: `s` after `p`. -/
example : done (declareL C env 1 [dp, ds] ((start σ).reserve 3)) = true := by decide +kernel

/-- `{const a = n + D}{const D = $derived(b)}{const b = 1}` and the derived `D` of `{const D = $derived(b)}{const a = D}{const b = 1}`. -/
def ea : Dcl := ⟨.plain, some "a", .id "a", plus (.var "n") (.var "b")⟩
def eb : Dcl := ⟨.plain, some "b", .id "b", one⟩

/-- `tdz` and `tdz_later`: `{const c = 1}{const a = n + b}{const b = 1}`. -/
example : ∃ s2, declare C ([.decl [⟨.plain, none, .id "c", one⟩]] ++ .decl [ea] :: [.decl [eb]]) (scriptScope σ) (start σ) =
    (.error Pkg09ControlFlow06.referenceError, s2) :=
  ⟨_, tdz_later (by decide) rfl (ds := []) (d := ea) (es := []) rfl rfl (s1 := _) rfl
    (.step (d := ⟨"n", 0, ⟨true, 0, .int 1⟩⟩) rfl .here) ⟨eb, by simp [Tg.dcls], by decide⟩
    (fun d' h => by
      simp only [List.flatMap_cons, List.flatMap_nil, Tg.dcls, List.append_nil, List.mem_singleton] at h
      subst h; decide)⟩

/-- `tdz_derived`: `D` with the initializer `b`, which is not initialized. -/
example : ∃ s', look (get 9 []) [("D", 0), ("b", 1)] "D"
    ⟨[.comp ⟨.derived, none, .id "D", .var "b"⟩ [("D", 0), ("b", 1)] .empty none, .uninit], []⟩ =
      (.error Pkg09ControlFlow06.referenceError, s') :=
  ⟨_, tdz_derived (n := 7) (y := "b") (c' := 1) rfl rfl .here rfl rfl (by decide)⟩

/-- `tdz_through`: `{const D = $derived(b)}{const a = D}{const b = 1}`: `a` comes to the derived `D`, whose evaluation comes
    to `b`. -/
example : ∃ s3, declare C [.decl [⟨.derived, none, .id "D", .var "b"⟩], .decl [⟨.plain, some "a", .id "a", .var "D"⟩],
    .decl [eb]] (scriptScope σ) (start σ) = (.error Pkg09ControlFlow06.referenceError, s3) :=
  ⟨_, tdz_through (pre := [⟨.derived, none, .id "D", .var "b"⟩]) (post := [eb]) (y := "D") rfl rfl rfl .here
    (.derived (n := 8) (c := 1) (y := "b") rfl (by decide) rfl .here (.here (n := 7) (c := 3) rfl (by decide) rfl))⟩

/-! ## Nested fragments and new instances -/

/-- `<i>{s}</i>{#if s - 1}{let t = $state(s)}{t}{/if}{let s = $state(n)}<button onclick={() => { s = s + 1; }}>s</button>`. -/
def prog3 : List Nd := [.el "i" [.text (.var "s")],
  .ifb (.bin "-" (.var "s") one)
    [.tag (.decl [⟨.state, some "t", .id "t", .var "s"⟩]), .text (.var "t")] [],
  .tag (.decl [ds]), .btn "s" [("s", plus (.var "s") one)]]
def x3 : In := res .none (session C σ prog3 [])
def s3 : Store := (session C σ prog3 []).2
theorem reach3 : Reach C prog3 σ x3 s3 := ⟨[], done_eq (a := In.none) (by decide +kernel)⟩

/-- `nested_use`: the text in the element before the tag reads the binding of the tag, the cell 1. -/
example : ∃ env ks env' ks', Sub prog3 x3 prog3 env ks ∧ SubV C "s" prog3 (.frag env ks) [.text (.var "s")] env' ks' ∧
    env'.lookup "s" = some 1 ∧ ∃ ds, ks'[0]? = some (.text ds "1") :=
  ⟨[("s", 1), ("n", 0)], _, _, _, .here, .el (i := 0) rfl rfl (by decide) .here, rfl, _, rfl⟩

theorem assigned3 : assigns C [("s", 1), ("n", 0)] [("s", plus (.var "s") one)] s3 =
    (.ok (), s3.put 1 (.var true ⟨[("s", .int 2)], fun y => if y = "s" then 1 else 0⟩) []) := by
  have hs : strictEq (.int 1) (.int 2) = false := by simp [strictEq, Pkg09ControlFlow06.Val.beq]
  have hw : write 1 "s" (.int 2) s3 = (.ok (), s3.put 1 (.var true ⟨[("s", .int 2)], fun y => if y = "s" then 1 else 0⟩) []) := by
    show (if true && strictEq (.int 1) (.int 2) then _ else _) = _
    rw [hs]; rfl
  show (write 1 "s" (.int 2) s3).andThen _ = _
  rw [hw]; rfl

/-- `instance_kept_or_new`: the click keeps the element and creates the branch of the if block, whose state variable `t` has
    the new cell 2. -/
example : ∃ x' s' env ks, click C prog3 (scriptScope σ) 0 x3 s3 = (.ok x', s') ∧
    SubP prog3 x' [.ifb 1 true] [.tag (.decl [⟨.state, some "t", .id "t", .var "s"⟩]), .text (.var "t")] env ks ∧
    env.lookup "t" = some 2 ∧ s3.cells[2]? = none ∧ ∃ ds, ks[1]? = some (.text ds "2") := by
  have : ∃ x' s', click C prog3 (scriptScope σ) 0 x3 s3 = (.ok x', s') ∧ (x', s') =
      (res .none (upF C prog3 (scriptScope σ) (some x3)
        (s3.put 1 (.var true ⟨[("s", .int 2)], fun y => if y = "s" then 1 else 0⟩) [])),
       (upF C prog3 (scriptScope σ) (some x3)
        (s3.put 1 (.var true ⟨[("s", .int 2)], fun y => if y = "s" then 1 else 0⟩) [])).2) := by
    refine ⟨_, _, ?_, rfl⟩
    show upF C prog3 (scriptScope σ) (some x3)
      (assigns C [("s", 1), ("n", 0)] [("s", plus (.var "s") one)] s3).2 = _
    rw [assigned3]
    exact done_eq (a := .none) (by decide +kernel)
  obtain ⟨x', s', hk, e⟩ := this
  cases e
  exact ⟨_, _, [("t", 2), ("s", 1), ("n", 0)], _, hk, .ifb (i := 1) rfl rfl .here, rfl, rfl, _, rfl⟩

end SvelteRender.Pkg10TemplateTags12.Examples
