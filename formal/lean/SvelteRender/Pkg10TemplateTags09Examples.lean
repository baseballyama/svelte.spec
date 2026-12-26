/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: the hypotheses of the theorems can be satisfied
  together. The programs, with the values of the subcommand `snippet-params`, are

    {let n = $state(1)}{@render f(...)}{#snippet f(ps)}<i></i>{a}!{/snippet}

  for these lists of parameters `ps`: `a = n * 2, { b = a, c: [d = b] = [] } = a`; `a = y, y = 1`; `{ a = z }`; and
  `[a, { c }] = [n]`. The last program of `default_follows_inner` has the body `{#if n}<b {@attach f(a)}>{a}</b>{/if}`.
-/
import SvelteRender.Pkg10TemplateTags09Throws

namespace SvelteRender.Pkg10TemplateTags09.Examples

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Late Pat Elems Props Key bindP bindEs out asks evalE lookE typeError referenceError)
open SvelteRender.Pkg10TemplateTags06 (Rd Nd In Sn Hp Ht St Bnd eval envLook openF mN mL mF uF sN sL Stay Reach Wf Below fixedL)

set_option autoImplicit false

/-- `a = n * 2`, `{ b = a, c: [d = b] = [] } = a`. -/
def ps1 : List Pat := [.dflt (.id "a") (.bin "*" (.var "n") (.lit (.num 2))),
  .dflt (.obj (.cons (.lit (.name "b")) (.dflt (.id "b") (.var "a")) (.cons (.lit (.name "c"))
    (.dflt (.arr (.cons (.dflt (.id "d") (.var "b")) .nil)) (.arr [])) .nil))) (.var "a")]

/-- `a = y, y = 1`. -/
def ps2 : List Pat := [.dflt (.id "a") (.var "y"), .dflt (.id "y") (.lit (.num 1))]

/-- `{ a = z }`. -/
def ps3 : List Pat := [.obj (.cons (.lit (.name "a")) (.dflt (.id "a") (.var "z")) .nil)]

/-- The body `<i></i>{a}!`. -/
def body : List (Nd Val) := [.el "i" none [] [], .text (.read "a" .ret), .text (.ret (.str "!"))]

/-- The program with the parameters `ps` and the arguments `args`. -/
def prog (l : Late) (ps : List Pat) (args : List (Rd Val Val)) : List (Nd Val) :=
  [.render (.read "f" .ret) false args, .snippet "f" (paramsOf l ps) body]

/-- The scope of the script: `n` is a state variable. -/
def env0 : Scope := [("n", .cell 0)]
/-- The scope of the root fragment. -/
def E0 : Scope := ("f", .snip 0) :: env0
/-- The store when the render tag is reached. -/
def st0 (l : Late) (ps : List Pat) : St Val := ⟨⟨[.int 1], [⟨paramsOf l ps, body, E0⟩]⟩, 0, []⟩
/-- The unspecified values. -/
def L : String → Val := fun _ => .str "?"

/-- Whether a computation completes. -/
def done {α : Type} : SvelteRender.R Val α → Bool | .ok _ => true | .error _ => false
/-- The result of a computation. -/
def res {α : Type} (d : α) : SvelteRender.R Val α → α | .ok a => a | .error _ => d
theorem done_pair {α β : Type} (d : α × β) : ∀ {r : SvelteRender.R Val (α × β)}, done r = true →
    r = .ok ((res d r).1, (res d r).2)
  | .ok _, _ => rfl
  | .error _, h => by cases h

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (by rw [h]) else .isFalse (fun e => h (by cases e; rfl))
  | .error a, .error b => if h : a = b then .isTrue (by rw [h]) else .isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => .isFalse nofun
  | .error _, .ok _ => .isFalse nofun

theorem names1 : (boundNames ps1).Nodup ∧ "" ∉ boundNames ps1 ∧ boundNames ps1 = ["a", "b", "d"] := by decide
theorem names2 : (boundNames ps2).Nodup := by decide
theorem names3 : (boundNames ps3).Nodup := by decide

/-- `formals_bound`, for the render tag `{@render f()}`: ECMAScript binds `a`, `b` and `d`, and the body reads them so. -/
example : ∀ x ∈ ["a", "b", "d"], (envLook ops [.int 1] (scopeOf .strict ps1 E0 [] E0) x).2 = .ok (.int 2) := by
  have h := (formals_bound [.int 1] .strict names1.1 names1.2.1 E0 E0 [] (vs := []) (fun i _ => by
    rw [arg_missing _ _ (Nat.zero_le i)]; rfl) (F := [("a", .int 2), ("b", .int 2), ("d", .int 2)]) (by decide +kernel)).2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact h _ _ (by simp)

/-- `{ b: 5, c: [null] }`. -/
def arg : Val := .obj [(.name "b", .int 5), (.name "c", .arr [.null])]

/-- `param_destructured` for the second parameter, with the argument `{ b: 5, c: [null] }`. -/
example : (envLook ops [.int 1] (scopeOf .strict ps1 E0 [.ret .undef, .ret arg] E0) "d").2 = .ok .null :=
  (param_destructured [.int 1] .strict names1.1 (i := 1) rfl E0 E0 [.ret .undef, .ret arg] (v := arg) rfl
    (F := [("b", .int 5), ("d", .null)]) (by decide +kernel)).2 "d" .null (by simp)

/-- `default_applies` and `default_not_evaluated`: the argument is null, and the default value is one that throws. -/
example : envLook ops [.int 1] (scopeOf .strict (ps1.set 0 (.dflt (.id "a") (.var "z"))) E0 [.ret .null] E0) "a" =
    envLook ops [.int 1] (scopeOf .strict ps1 E0 [.ret .null] E0) "a" ∧
    (envLook ops [.int 1] (scopeOf .strict ps1 E0 [.ret .null] E0) "a").2 = .ok .null := by
  refine ⟨default_not_evaluated [.int 1] .strict names1.1 (i := 0) rfl E0 E0 [.ret .null] (v := .null) (by decide) rfl
    (.var "z") (by decide), ?_⟩
  rw [(default_applies [.int 1] .strict names1.1 (i := 0) rfl E0 E0 [.ret .null]).2.2 .null (by decide) rfl]; rfl

/-- The scope of the body: it declares nothing. -/
theorem opened (l : Late) (ps : List Pat) (args : List (Rd Val Val)) :
    openF ops (scopeOf l ps E0 args E0) body (st0 l ps).toHp = .ok (scopeOf l ps E0 args E0, [], (st0 l ps).toHp) := by
  simp [openF, body, Pkg10TemplateTags06.snipsOf, Pkg10TemplateTags06.declare, Pkg10TemplateTags06.groupBinds, st0,
    bind, pure, Except.bind, Except.pure]

theorem tag (l : Late) (ps : List Pat) :
    Tag l E0 (.read "f" .ret) false (st0 l ps).toHp 0 ps E0 [.el "i" none [] []] [.text (.ret (.str "!"))] "a" :=
  ⟨rfl, by decide, by decide⟩

/-- `tdz_tag` on both sides: `{#snippet f(a = y, y = 1)}` with `{@render f()}`. -/
example : mN ops 6 E0 (.render (.read "f" .ret) false []) (st0 .strict ps2) = .error (.js referenceError) ∧
    sN ops 6 E0 (.render (.read "f" .ret) false []) (st0 .strict ps2).toHp = .error (.js referenceError) :=
  ⟨(tdz_tag (side := .client) (dev := true) (.inr rfl) L L names2 (k := 0) (q := .id "a") rfl (.head _)).1
      (tag _ _) (opened _ _ _) rfl (by decide) rfl ⟨"y", by decide +kernel⟩,
    (tdz_tag (side := .server) (dev := false) (.inl rfl) L L names2 (k := 0) (q := .id "a") rfl (.head _)).2
      (tag _ _) (opened _ _ _) rfl (by decide) rfl ⟨"y", by decide +kernel⟩⟩

/-- `nullish_tag` on both sides, for a missing argument and for null: `{#snippet f({ a = z })}`. -/
example : mN ops 6 E0 (.render (.read "f" .ret) false []) (st0 .strict ps3) = .error (.js typeError) ∧
    sN ops 6 E0 (.render (.read "f" .ret) false [.ret .null]) (st0 .strict ps3).toHp = .error (.js typeError) :=
  ⟨(nullish_tag names3 (k := 0) rfl rfl (by decide) (v := .undef) rfl).1 (tag _ _) (opened _ _ _) rfl (by decide) rfl,
    (nullish_tag names3 (k := 0) rfl rfl (by decide) (v := .null) rfl).2 (tag _ _) (opened _ _ _) rfl (by decide) rfl⟩

/-- `lazy_tag`: `{#snippet f(a = y, y = 1)}` with `{@render f()}` on the client outside development mode. -/
example : ∃ x st, mN ops 7 E0 (.render (.read "f" .ret) false []) (st0 (lateOf .client false L) ps2) = .ok (x, st) :=
  ⟨_, _, lazy_tag (n := 2) L names2 (k := 0) rfl (by decide) (by decide) (tag _ _) (opened _ _ _) rfl rfl rfl⟩

/-- The program whose state changes. -/
def ns : List (Nd Val) := prog .strict ps1 []
/-- The store before the mount. -/
def start : St Val := ⟨⟨[.int 1], []⟩, 0, []⟩
/-- The mounted instance and the store. -/
def r : In Val × St Val := res (.none, start) (mF ops 20 env0 ns start)
theorem r_eq : mF ops 20 env0 ns start = .ok (r.1, r.2) := done_pair _ (by decide +kernel)
/-- The instance and the store after the assignment of 5 to `n`. -/
def u : In Val × St Val := res (.none, start) (uF ops 20 ns r.1 (r.2.write [(0, .int 5)]))
theorem u_eq : uF ops 20 ns r.1 (r.2.write [(0, .int 5)]) = .ok (u.1, u.2) := done_pair _ (by decide +kernel)

theorem r_shape : ∃ b own ks c, r.1 = .fr E0 [] [.blk 1 [.fr b own ks], c] :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩
theorem u_snips : u.2.snips[0]? = some ⟨paramsOf .strict ps1, body, E0⟩ := by with_unfolding_all rfl

/-- `default_follows`: after the assignment of 5 to `n`, the text node of `{a}` shows 10, the value of `n * 2`. -/
example : ∃ K' ks' id, Pkg10TemplateTags06.Frag u.2.toHp ns u.1 E0 ns K' ∧
    (∃ b own, K'[0]? = some (.blk 1 [.fr b own ks'])) ∧ ks'[1]? = some (.text id "10") := by
  have hw : Wf start.toHp := fun _ h => by cases h
  have hb : Below start.toHp env0 := fun c h => by
    simp only [Pkg10TemplateTags06.envCells, Pkg10TemplateTags06.bndCells, env0, start] at h ⊢; simp_all
  obtain ⟨b, own, ks, c, h1⟩ := r_shape
  have hs : Stay ops u.2.toHp ns r.1 E0 ns [.blk 1 [.fr b own ks], c] := by rw [h1]; exact .here
  obtain ⟨K', ks', a1, a2, _, a4⟩ := default_follows hw hb (.mount r_eq) u_eq hs (j := 0) rfl (i := 0) rfl rfl
    (l := .strict) (ps := ps1) (body := body) (clo := E0) u_snips names1.1 (k := 0) (a := "a") rfl rfl (by decide) (by decide)
  obtain ⟨v, id, a5, a6⟩ := a4 1 rfl
  have a7 : (dfltRes .strict u.2.cells ps1 (scopeOf .strict ps1 E0 [] E0) 0 (.bin "*" (.var "n") (.lit (.num 2)))).2 =
    .ok (.int 10) := by decide +kernel
  rw [a7] at a5; cases a5
  exact ⟨K', ks', id, a1, ⟨_, _, a2⟩, a6⟩

/-- `[a, { c }] = [n]`. -/
def ps4 : List Pat := [.dflt (.arr (.cons (.id "a") (.cons (.obj (.cons (.lit (.name "c")) (.id "c") .nil)) .nil)))
  (.arr [.var "n"])]
theorem names4 : (boundNames ps4).Nodup := by decide

/-- `param_throws`: the array has one element, so BindingInitialization throws a TypeError, and so does reading a name of
    the pattern. -/
example : ∃ (j : Nat) (x : String), (ps4.flatMap Pat.names)[j]? = some x ∧
    (envLook ops [.int 1] (scopeOf .strict ps4 E0 [] E0) x).2 = .error typeError := by
  obtain ⟨j, x, h1, h2, _⟩ := param_throws [.int 1] .strict names4 (i := 0) rfl (by simp [full, fullE, fullP, Pat.names, Elems.names, Props.names])
    E0 E0 [] (v := .undef) rfl (e := typeError) (by decide +kernel)
  exact ⟨j, x, by simpa [ps4] using h1, h2⟩

/-- `default_tag`: `{#snippet f(a = n * 2, ...)}` with `{@render f()}` shows 2. -/
example : ∃ id own xs ys st, mN ops 7 E0 (.render (.read "f" .ret) false []) (st0 .strict ps1) =
    .ok (.blk 1 [.fr (scopeOf .strict ps1 E0 [] E0) own (xs ++ .text id "2" :: ys)], st) :=
  ⟨_, _, _, _, _, default_tag (n := 2) names1.1 (k := 0) rfl (tag _ _) (opened _ _ _) rfl (u := .undef) (v := .int 2) rfl
    (by rw [ite_eq_left rfl]; decide +kernel) rfl⟩

/-- `[b] = [n]`. -/
def ps5 : List Pat := [.dflt (.arr (.cons (.id "b") .nil)) (.arr [.var "n"])]
/-- `{#if n}<b {@attach f(b)}>{b}</b>{/if}`. -/
def body5 : List (Nd Val) := [.ifb (.read "n" .ret) [.el "b" (some (.read "b" .ret)) [] [.text (.read "b" .ret)]] []]
/-- The program whose state changes. -/
def ns5 : List (Nd Val) := [.render (.read "f" .ret) false [], .snippet "f" (paramsOf .strict ps5) body5]
/-- The mounted instance and the store. -/
def r5 : In Val × St Val := res (.none, start) (mF ops 20 env0 ns5 start)
theorem r5_eq : mF ops 20 env0 ns5 start = .ok (r5.1, r5.2) := done_pair _ (by decide +kernel)
/-- The instance and the store after the assignment of 5 to `n`. -/
def u5 : In Val × St Val := res (.none, start) (uF ops 20 ns5 r5.1 (r5.2.write [(0, .int 5)]))
theorem u5_eq : uF ops 20 ns5 r5.1 (r5.2.write [(0, .int 5)]) = .ok (u5.1, u5.2) := done_pair _ (by decide +kernel)
theorem r5_shape : ∃ b own ks c, r5.1 = .fr E0 [] [.blk 1 [.fr b own ks], c] :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩
theorem u5_snips : u5.2.snips[0]? = some ⟨paramsOf .strict ps5, body5, E0⟩ := by with_unfolding_all rfl
theorem u5_shape : ∃ b own E1 o1 E2 o2 id id' a k c, u5.1 = .fr E0 [] [.blk 1 [.fr b own [.blk 1 [.fr E1 o1
    [.el id "b" a E1 [] (.fr E2 o2 [.text id' k])]]]], c] :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, by with_unfolding_all rfl⟩

/-- The expression tag `{b}` is a place in the body of the snippet (`Inner`). -/
example : ∃ b own ks c E' K' l, u5.1 = .fr E0 [] [.blk 1 [.fr b own ks], c] ∧
    Inner body5 (.fr b own ks) E' [.text (.read "b" .ret)] K' l ∧ "b" ∉ l := by
  obtain ⟨b, own, E1, o1, E2, o2, id, id', a, k, c, h⟩ := u5_shape
  exact ⟨b, own, _, c, E2, _, _, h, .ifb (j := 0) rfl rfl (.el (j := 0) rfl rfl .here), by decide⟩

/-- `default_follows_inner`: after the assignment of 5 to `n`, `{b}` in the element in the if block shows 5, the value of
    `b` in the present value of `[n]`, and the attachment of the element ran with 5. -/
example : ∃ K' b own ks', Pkg10TemplateTags06.Frag u5.2.toHp ns5 u5.1 E0 ns5 K' ∧ K'[0]? = some (.blk 1 [.fr b own ks']) ∧
    ∀ {E1 : Scope} {N1 : List (Nd Val)} {K1 : List (In Val)} {l1 : List String}, Inner body5 (.fr b own ks') E1 N1 K1 l1 →
      "b" ∉ l1 → ShowsAt N1 K1 "b" (.ok (.int 5)) := by
  have hw : Wf start.toHp := fun _ h => by cases h
  have hb : Below start.toHp env0 := fun c h => by
    simp only [Pkg10TemplateTags06.envCells, Pkg10TemplateTags06.bndCells, env0, start] at h ⊢; simp_all
  obtain ⟨b, own, ks, c, h1⟩ := r5_shape
  have hs : Stay ops u5.2.toHp ns5 r5.1 E0 ns5 [.blk 1 [.fr b own ks], c] := by rw [h1]; exact .here
  obtain ⟨K', ks', a1, a2, _, a4⟩ := default_follows_inner hw hb (.mount r5_eq) u5_eq hs (j := 0) rfl (i := 0) rfl rfl
    (l := .strict) (ps := ps5) (body := body5) (clo := E0) u5_snips (by decide) (k := 0) rfl rfl
  refine ⟨K', b, own, ks', a1, a2, fun h2 h3 => ?_⟩
  have h4 := a4 h2 (m := 0) (y := "b") rfl h3
  rw [part_eq (x := "b") (π := [.elem 0]) rfl] at h4
  have h5 : (rn .strict (rhoOf u5.2.cells (scopeOf .strict ps5 E0 [] E0) (dfltRes .strict u5.2.cells ps5
      (scopeOf .strict ps5 E0 [] E0) 0 (.arr [.var "n"]))) (Pkg09ControlFlow06.askQ .elem >>=
        walk (lookP ((Pat.arr (.cons (.id "b") .nil)).paths [] 0) (allOf ps5 0) 0) [.elem 0])).2 = .ok (.int 5) := by
    decide +kernel
  rwa [h5] at h4

end SvelteRender.Pkg10TemplateTags09.Examples
