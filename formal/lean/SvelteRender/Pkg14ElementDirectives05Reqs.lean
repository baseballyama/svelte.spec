/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: the requirements on ApplyAction.

  The theorems are about `run`, the function of the subcommand `apply-action`: the page of a host
  element with any number of `use:` directives, after its mount and any sequence of operations, with or
  without an error boundary, for every oracle. `Reached ... i d p` says that the flush of the mount gets
  to the directive `d` at position `i`, with the page `p`; `proj i` are the events of that directive.

  * use.name.member, use.name.optional, use.name.computed: `Pkg14ElementDirectives05Names.lean`, and at
    run level `use_member_called`, `use_optional_nullish`, `use_computed_called`;
  * use.call: `use_call`, `use_call_throws`, `use_call_sources`;
  * use.nullish: `use_nullish`;
  * use.not-callable: `use_not_callable`;
  * use.return.ignored: `use_return_ignored`;
  * use.update.comparison: `use_update_comparison`, `use_update_first`, `use_update_object`,
    `use_update_only`;
  * use.update.absent: `use_update_absent_value`, `use_update_absent_property`;
  * use.destroy: `use_destroy`, `use_destroy_iff`, `use_destroy_outros`, `use_destroy_throws`;
  * use.modifiers: `use_modifiers`, `use_modifiers_rules`;
  * use.multiple: `life`, and `use_multiple` in `Pkg14ElementDirectives05Multiple.lean`.
-/
import SvelteRender.Pkg14ElementDirectives05Life
import SvelteStatic.Pkg14ElementDirectives02

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore

variable {V H : Type} (O : JsOracle V H)

/-- What ECMA-262 says about the operations of the oracle, as far as ApplyAction depends on it:
    undefined is falsy (7.1.2) and has the type undefined, values that are strictly equal have the
    same type (7.2.14), and an object is strictly equal to itself. -/
structure Laws : Prop where
  undefined_falsy : O.toBoolean O.undefined = false
  undefined_type : O.typeOf O.undefined = .undefined
  strict_type : ∀ a b, O.isStrictlyEqual a b = true → O.typeOf a = O.typeOf b
  object_refl : ∀ a, O.typeOf a = .object → O.isStrictlyEqual a a = true

/-! ## Events after the user effect -/

/-- An event of a re-evaluation or of a teardown. -/
def IsLater : Ev V → Prop
  | .reval _ | .invoke _ _ _ | .fn _ _ _ => True
  | _ => False

/-- An event of a teardown. -/
def IsTear : Ev V → Prop
  | .invoke k _ _ => k = "destroy"
  | .fn _ _ _ => True
  | _ => False

variable {O}

theorem later_of_reEvs {a b : Applied V} {l : List (Ev V)} (h : ReEvs O a l b) : ∀ e ∈ l, IsLater e := by
  cases h with
  | threw => intro e he; cases he
  | same _ => intro e he; rw [List.mem_singleton.mp he]; trivial
  | update _ tl ht =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · trivial
    · rcases List.mem_cons.mp he with rfl | he
      · trivial
      · rcases ht with rfl | ⟨f, rfl⟩
        · cases he
        · rw [List.mem_singleton.mp he]; trivial

theorem later_of_re {s0 s : Option (Applied V)} {l : List (Ev V)} (h : Re O s0 l s) : ∀ e ∈ l, IsLater e := by
  induction h with
  | nil => intro e he; cases he
  | snoc _ _ he ih =>
    intro e hm
    rcases List.mem_append.mp hm with h | h
    · exact ih e h
    · exact later_of_reEvs he e h

/-- The events of a teardown (step 1.d of sec-applyaction). -/
def TornBy (pl : V) (t : List (Ev V)) : Prop :=
  t = [.invoke "destroy" pl []] ∨ ∃ f, t = [.invoke "destroy" pl [], .fn f pl []]

theorem tear_evs (a : Applied V) (sc : Scope V) (h : H) :
    if a.destroys = true then TornBy a.payload (tearO O (some a) sc h) else tearO O (some a) sc h = [] := by
  split
  · rename_i ha
    rw [show tearO O (some a) sc h = _ from (tearUse_some O (hostH sc) ha h).1]
    rcases invokeL_evs O (hostH sc) a.payload "destroy" [] h with h | ⟨f, _, _, _, h⟩
    · exact .inl h
    · exact .inr ⟨f, h⟩
  · rename_i ha
    show (tearUse O (hostH sc) a h).evs = []
    rw [tearUse_none O (hostH sc) (by simpa using ha)]

theorem tear_isTear (s : Option (Applied V)) (sc : Scope V) (h : H) : ∀ e ∈ tearO O s sc h, IsTear e := by
  cases s with
  | none => intro e he; cases he
  | some a =>
    have := tear_evs (O := O) a sc h
    split at this
    · intro e he
      rcases this with ht | ⟨f, ht⟩
      · rw [ht] at he; rw [List.mem_singleton.mp he]; rfl
      · rw [ht] at he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · rw [List.mem_singleton.mp he]; trivial
    · rw [this]; intro e he; cases he

theorem later_of_tear {e : Ev V} (h : IsTear e) : IsLater e := by
  cases e <;> first | trivial | cases h

/-- The events of a directive in a page: those of its user effect, then events of re-evaluations, then
    the removal of the element and events of the teardown. -/
theorem Inv.shape {i : Nat} {s0 : Option (Applied V)} {e0 : List (Ev V)} {q : Prop} {p : Page V H}
    (h : Inv O i s0 e0 q p) : ∃ l s, ∃ t : List (Ev V), Re O s0 l s ∧ (∀ e ∈ t, IsTear e) ∧
      proj i p.log = e0.map some ++ (l.map some ++ (if p.phase = .gone then none :: t.map some else [])) := by
  obtain ⟨_, l, s, h2, h3, h4⟩ := h
  by_cases hg : p.phase = .gone
  · obtain ⟨t, h5, h6, _⟩ := h4 hg
    refine ⟨l, s, t, h2, ?_, by rw [h5, ite_eq_left hg]; simp⟩
    rcases h6 with rfl | ⟨sc, h, rfl⟩
    · intro e he; cases he
    · exact tear_isTear _ _ _
  · exact ⟨l, s, [], h2, (by intro e he; cases he), by rw [(h3 hg).2, ite_eq_right hg]; simp⟩

variable (O)

variable {b : Bool} {el : V} {items : List AttrItem} {sc : Scope V} {h : H} {i : Nat} {d : Directive}
  {p : Page V H}

/-! ## use.call -/

/-- **use.call**: when the action reference has a callable value `f` with the this value `t`, the events
    of the directive in the whole life of the page start with the evaluation of the parameter
    expression, if there is one, and the call of `f` with the arguments « el » or « el, v » (`Args`),
    where `v` is the value of the parameter expression; and the action is never called again and the
    parameter expression is not evaluated for a call again. -/
theorem use_call (hr : Reached O b el items sc h i d p) {h1 h2 : H} {args : List V} {e1 : List (Ev V)}
    {t f : V} (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (t, f), h2))
    (hn : isNullish O f = false) (hc : O.isCallable h2 f = true) (ops : List (Op V)) :
    ∃ rest, proj i (run O b el items sc h ops).1.log = e1.map some ++ some (.act f t args) :: rest ∧
      (∀ g t' as, some (.act g t' as) ∉ rest) ∧ ∀ v, some (.param v) ∉ rest := by
  obtain ⟨l, s, t', h3, h4, h5⟩ := (life O hr ops).shape
  obtain ⟨tl, h6, h7, _⟩ := applyUse_callable O (hostH p.sc) ha hf hn hc
  rw [h6] at h5
  refine ⟨_, by rw [h5, List.map_append, List.map_cons, List.append_assoc, List.cons_append], ?_⟩
  have key : ∀ e : Ev V, some e ∈ tl.map some ++ (l.map some ++ (if (run O b el items sc h ops).1.phase = .gone
      then none :: t'.map some else [])) → IsFirst e ∨ IsLater e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨x, hx, hx'⟩ := List.mem_map.mp he; cases hx'; exact .inl (h7 _ hx)
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, hx'⟩ := List.mem_map.mp he; cases hx'; exact .inr (later_of_re h3 _ hx)
      · split at he
        · rcases List.mem_cons.mp he with he | he
          · cases he
          · obtain ⟨x, hx, hx'⟩ := List.mem_map.mp he; cases hx'; exact .inr (later_of_tear (h4 _ hx))
        · cases he
  refine ⟨fun g t' as he => ?_, fun v he => ?_⟩
  · rcases key _ he with h | h <;> cases h
  · rcases key _ he with h | h <;> cases h

/-- What the teardowns add to the log. -/
theorem tearAll_log (live : Bool) : ∀ (L : List (Nat × Applied V)) (p : Page V H),
    ∃ t, (tearAll O live L p).1.log = p.log ++ t ∧ (∀ x ∈ t, ∃ j e, x = .use j e ∧ IsTear e) ∧
      (live = true → ∀ w, (tearAll O live L p).2 ≠ some (.js w))
  | [], p => ⟨[], by simp [tearAll], (by simp), fun _ w h => by cases h⟩
  | (j, a) :: L, p => by
    have hev : ∀ x ∈ (tearUse O (hostH p.sc) a p.heap).evs.map (PEv.use j), ∃ j e, x = .use j e ∧ IsTear e := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact ⟨j, e, rfl, tear_isTear (O := O) (some a) p.sc p.heap e he⟩
    have cont : ∀ p' : Page V H, p'.log = (p.add j (tearUse O (hostH p.sc) a p.heap)).log →
        ∃ t, (tearAll O live L p').1.log = p.log ++ t ∧ (∀ x ∈ t, ∃ j e, x = .use j e ∧ IsTear e) ∧
          (live = true → ∀ w, (tearAll O live L p').2 ≠ some (.js w)) := by
      intro p' hp
      obtain ⟨t, h1, h2, h3⟩ := tearAll_log live L p'
      refine ⟨_ ++ t, by rw [h1, hp]; exact List.append_assoc _ _ _, fun x hx => ?_, h3⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hev x hx
      · exact h2 x hx
    unfold tearAll
    dsimp only
    split
    · exact cont _ rfl
    · split
      · exact cont _ rfl
      · rename_i hl; exact ⟨_, rfl, hev, fun h => absurd h hl⟩
    · rename_i e hne _; exact ⟨_, rfl, hev, fun _ w h => (by cases h; exact hne w rfl)⟩

/-- An exception of an effect of the page (sec-handleerror): without a boundary the operation throws it
    and nothing else happens; with one, the element is removed, the teardowns run, the boundary
    handles the exception last, and the operation throws no exception of user code. -/
theorem fail_spec (v : V) (hp : p.phase = .shown) :
    fail O false p (.js v) = (p, some (.js v)) ∧
    ∃ t hs, (fail O true p (.js v)).1.log = p.log ++ .removed :: t ∧
      (∀ x ∈ t, ∃ j e, x = .use j e ∧ IsTear e) ∧
      (fail O true p (.js v)).1.handled = hs ++ [v] ∧ ∀ w, (fail O true p (.js v)).2 ≠ some (.js w) := by
  refine ⟨rfl, ?_⟩
  have hr : remove O true p = tearAll O true p.acts { p with phase := .gone, log := p.log ++ [.removed] } :=
    ite_eq_right (by rw [hp]; intro h; cases h)
  obtain ⟨t, h1, h2, h3⟩ := tearAll_log O true p.acts { p with phase := .gone, log := p.log ++ [.removed] }
  refine ⟨t, (remove O true p).1.handled, ?_, h2, rfl, ?_⟩
  · show (remove O true p).1.log = _
    rw [hr, h1, List.append_assoc]; rfl
  · intro w; show (remove O true p).2 ≠ _; rw [hr]; exact h3 rfl w

/-- **use.call, exceptions**: when the user effect of the directive throws `v`, the flush of the mount
    does nothing after it with the later directives. Without an error boundary the flush throws `v`
    and leaves the page as the effect left it; with one, the element is removed, the teardowns of the
    actions that were applied run, and the boundary handles `v`. -/
theorem use_call_throws (hr : Reached O b el items sc h i d p) {v : V}
    (hx : (applyUse O (hostH p.sc) d el p.heap).res = .error (.js v)) :
    let r := run O b el items sc h []
    let p' := p.add i (applyUse O (hostH p.sc) d el p.heap)
    if b then
      ∃ t hs, r.1.log = p'.log ++ .removed :: t ∧ (∀ x ∈ t, ∃ j e, x = .use j e ∧ IsTear e) ∧
        r.1.handled = hs ++ [v] ∧ r.1.phase = .gone ∧ ∀ w, some (.js w) ∉ r.2
    else r = (p', [some (.js v)]) := by
  obtain ⟨_, _, hp, post, hk, hm⟩ := reached_mount O hr
  have h1 : run O b el items sc h [] =
      ((fail O b (p.add i (applyUse O (hostH p.sc) d el p.heap)) (.js v)).1,
        [(fail O b (p.add i (applyUse O (hostH p.sc) d el p.heap)) (.js v)).2]) := by
    unfold run
    dsimp only
    rw [hm]
    unfold mountAll
    dsimp only
    rw [hx]
    rfl
  dsimp only
  rw [h1]
  obtain ⟨h2, t, hs, h3, h4, h5, h6⟩ := fail_spec O (p := p.add i (applyUse O (hostH p.sc) d el p.heap)) v hp
  cases b with
  | false => simp only [Bool.false_eq_true, ite_false, h2]
  | true =>
    simp only [ite_true]
    refine ⟨t, hs, h3, h4, h5, remove_phase true (List.nodup_append.mp hk).1, fun w hw => ?_⟩
    exact h6 w (List.mem_singleton.mp hw).symm

/-- **use.call, "an exception thrown while evaluating the parameter expression or the action reference,
    or thrown by the action"**: each of the three is what the user effect throws; the first two
    without any call. -/
theorem use_call_sources (d : Directive) (el : V) (sc : Scope V) (h0 : H) (x : Err V) :
    (∀ e h1, paramOf d = some e → (O.evaluate (hostH sc) e : HM V H V) h0 = (.error x, h1) →
      applyUse O (hostH sc) d el h0 = ⟨.error x, h1, []⟩) ∧
    (∀ args e1 h1 h2, Args O (hostH sc) el (paramOf d) h0 args e1 h1 →
      (refOf O (hostH sc) d.name : HM V H (V × V)) h1 = (.error x, h2) →
      applyUse O (hostH sc) d el h0 = ⟨.error x, h2, e1⟩) ∧
    (∀ args e1 h1 h2 t f, Args O (hostH sc) el (paramOf d) h0 args e1 h1 →
      (refOf O (hostH sc) d.name : HM V H (V × V)) h1 = (.ok (t, f), h2) → isNullish O f = false →
      O.isCallable h2 f = true → ((O.call (hostH sc) f t args : HM V H V) h2).1 = .error x →
      (applyUse O (hostH sc) d el h0).res = .error x) := by
  refine ⟨fun e h1 hp he => applyUse_param_throws O _ hp he,
    fun args e1 h1 h2 ha hr => applyUse_ref_throws O _ ha hr, fun args e1 h1 h2 t f ha hr hn hc hx => ?_⟩
  obtain ⟨_, _, _, h3, _⟩ := applyUse_callable O (hostH sc) ha hr hn hc
  exact h3 x hx

/-! ## The action reference at run level -/

/-- **use.name.member**, the call: for a name that ends with `.k`, the function that is called is the
    property `k` of the value `o` of the rest of the name, and `o` is the this value. -/
theorem use_member_called (hr : Reached O b el items sc h i d p) {n k : String} (hd : d.name = n ++ "." ++ k)
    (hn : EndsOK n false) (hk : IsPart k) (hc : Complete n) {h1 h2 h3 : H} {args : List V}
    {e1 : List (Ev V)} {t o f : V} (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (ho : (evalRef O (hostH p.sc) (refExpr n) : HM V H _) h1 = (.ok (some (t, o)), h2))
    (hg : (O.get (hostH p.sc) o k : HM V H V) h2 = (.ok f, h3))
    (hnf : isNullish O f = false) (hcf : O.isCallable h3 f = true) (ops : List (Op V)) :
    ∃ rest, proj i (run O b el items sc h ops).1.log = e1.map some ++ some (.act f o args) :: rest := by
  have hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (o, f), h3) := by
    rw [hd, refOf_dot O (hostH p.sc) hn hk hc]
    show ((evalRef O (hostH p.sc) (refExpr n) : HM V H _) >>= _) h1 = _
    simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, ho, ExceptT.bindCont, hg]
    rfl
  obtain ⟨rest, h, _⟩ := use_call O hr ha hf hnf hcf ops
  exact ⟨rest, h⟩

/-- **use.name.computed**, the call: `use_member_called` with a part that is not an IdentifierName; the
    reference is the computed access with that String. -/
theorem use_computed_called (hr : Reached O b el items sc h i d p) {n k : String} (hd : d.name = n ++ "." ++ k)
    (hn : EndsOK n false) (hk : IsPart k) (hc : Complete n) (hi : isAsciiName k = false)
    {h1 h2 h3 : H} {args : List V} {e1 : List (Ev V)} {t o f : V}
    (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (ho : (evalRef O (hostH p.sc) (refExpr n) : HM V H _) h1 = (.ok (some (t, o)), h2))
    (hg : (O.get (hostH p.sc) o k : HM V H V) h2 = (.ok f, h3))
    (hnf : isNullish O f = false) (hcf : O.isCallable h3 f = true) (ops : List (Op V)) :
    refExpr d.name = .idx (refExpr n) k false ∧
    ∃ rest, proj i (run O b el items sc h ops).1.log = e1.map some ++ some (.act f o args) :: rest :=
  ⟨by rw [hd]; exact (name_computed O (hostH p.sc : JsHost (HM V H) V H) (opt := false) hn hk hc).1 hi,
    use_member_called O hr hd hn hk hc ha ho hg hnf hcf ops⟩

/-! ## No action, and ignored return values -/

variable {O}

/-- An applied action without a `render` effect and without a teardown makes no further event. -/
theorem quiet_life {s0 : Option (Applied V)} {e0 : List (Ev V)} {q : Prop} {p : Page V H}
    (hs : ∀ a, s0 = some a → a.watch = false ∧ a.destroys = false) (h : Inv O i s0 e0 q p) :
    proj i p.log = e0.map some ++ (if p.phase = .gone then [none] else []) := by
  obtain ⟨_, l, s, h2, h3, h4⟩ := h
  have hl : l = [] ∧ s = s0 := by
    cases h2 with
    | nil => exact ⟨rfl, rfl⟩
    | snoc h hw he =>
      exfalso
      -- the state before the first re-evaluation is the one that the user effect returned
      have : ∀ l s, Re O s0 l s → s = s0 := by
        intro l s hre
        induction hre with
        | nil => rfl
        | snoc _ hw _ ih => rw [(hs _ ih.symm).1] at hw; cases hw
      rw [(hs _ (this _ _ h).symm).1] at hw; cases hw
  rw [hl.1] at h3 h4
  by_cases hg : p.phase = .gone
  · obtain ⟨t, h5, h6, _⟩ := h4 hg
    have ht : t = [] := by
      rcases h6 with h | ⟨sc, h, h6⟩
      · exact h
      · rw [h6, hl.2]
        cases hs0 : s0 with
        | none => rfl
        | some a =>
          have := tear_evs (O := O) a sc h
          rw [(hs a hs0).2] at this
          simpa using this
    rw [h5, ht, ite_eq_left hg]; simp
  · rw [(h3 hg).2, ite_eq_right hg]; simp

variable (O)

/-- **use.nullish**: when the action reference is undefined or null, the user effect ends without an
    exception, and in the whole life of the page the only event of the directive is the one evaluation
    of its parameter expression (`e1`: no event without a value): no call, no `update`, no `destroy`. -/
theorem use_nullish (hl : Laws O) (hr : Reached O b el items sc h i d p) {h1 h2 : H} {args : List V}
    {e1 : List (Ev V)} {t f : V} (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (t, f), h2))
    (hn : isNullish O f = true) (ops : List (Op V)) :
    (∃ a, (applyUse O (hostH p.sc) d el p.heap).res = .ok a) ∧
    proj i (run O b el items sc h ops).1.log =
      e1.map some ++ (if (run O b el items sc h ops).1.phase = .gone then [none] else []) := by
  have h3 := applyUse_nullish O (hostH p.sc) hl.undefined_falsy ha hf hn
  have h4 := life O hr ops
  rw [h3] at h4 ⊢
  exact ⟨⟨_, rfl⟩, quiet_life (fun a h => by cases h; exact ⟨rfl, rfl⟩) h4⟩

/-- **use.name.optional**, the effect of the directive: when the object before the last `?.` is undefined
    or null, or the chain ended before it, no exception is thrown and no action is applied. -/
theorem use_optional_nullish (hl : Laws O) (hr : Reached O b el items sc h i d p) {n k : String}
    (hd : d.name = n ++ "?." ++ k) (hk : IsPart k) (hc : Complete n) {h1 h2 : H} {args : List V}
    {e1 : List (Ev V)} {r : Option (V × V)}
    (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (ho : (evalRef O (hostH p.sc) (refExpr n) : HM V H _) h1 = (.ok r, h2))
    (hv : ∀ q, r = some q → isNullish O q.2 = true) (ops : List (Op V)) :
    (∃ a, (applyUse O (hostH p.sc) d el p.heap).res = .ok a) ∧
    proj i (run O b el items sc h ops).1.log =
      e1.map some ++ (if (run O b el items sc h ops).1.phase = .gone then [none] else []) := by
  have hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (O.undefined, O.undefined), h2) := by
    rw [hd, refOf_opt O (hostH p.sc) hk hc]
    simp only [bind, ExceptT.bind, ExceptT.mk, StateT.bind, ho, ExceptT.bindCont]
    cases r with
    | none => rfl
    | some q => simp only [hv q rfl, ite_true]; rfl
  exact use_nullish O hl hr ha hf (by unfold isNullish; rw [hl.undefined_type]; rfl) ops

/-- **use.not-callable**: when the action reference is neither callable nor undefined or null, the user
    effect throws a TypeError without calling anything; the flush of the mount throws it, or the error
    boundary handles it after the element has been removed. -/
theorem use_not_callable (hr : Reached O b el items sc h i d p) {h1 h2 : H} {args : List V}
    {e1 : List (Ev V)} {t f : V} (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (t, f), h2))
    (hn : isNullish O f = false) (hc : O.isCallable h2 f = false) :
    let r := run O b el items sc h []
    (if b then ∃ hs, r.1.handled = hs ++ [O.intrinsic "TypeError"] ∧ ∀ w, some (.js w) ∉ r.2
      else r.2 = [some (.js (O.intrinsic "TypeError"))]) ∧
    proj i r.1.log = e1.map some ++ (if b then [none] else []) := by
  have h3 := applyUse_not_callable O (hostH p.sc) ha hf hn hc
  have h4 := use_call_throws O hr (v := O.intrinsic "TypeError") (by rw [h3])
  have h5 := quiet_life (fun a h => by rw [h3] at h; cases h) (life O hr [])
  dsimp only at h4 ⊢
  rw [h5, h3]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h4 ⊢
    rw [h4]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right]
    show p.phase ≠ _
    rw [hr.shown]; intro h; cases h
  | true =>
    simp only [ite_true] at h4 ⊢
    obtain ⟨_, hs, _, _, h6, h7, h8⟩ := h4
    exact ⟨⟨hs, h6, h8⟩, by rw [ite_eq_left h7]⟩

/-- What the user effect returns after a call that returned `r`. -/
theorem applied_of_call {hst : JsHost (HM V H) V H} {h0 h1 h2 h3 : H} {args : List V} {e1 : List (Ev V)}
    {t f r : V} (ha : Args O hst el (paramOf d) h0 args e1 h1)
    (hf : (refOf O hst d.name : HM V H (V × V)) h1 = (.ok (t, f), h2)) (hn : isNullish O f = false)
    (hc : O.isCallable h2 f = true) (hk : (O.call hst f t args : HM V H V) h2 = (.ok r, h3)) {a : Applied V}
    (hres : (applyUse O hst d el h0).res = .ok a) : (settle O hst r (paramOf d) h3).res = .ok a := by
  obtain ⟨_, _, _, _, h4⟩ := applyUse_callable O hst ha hf hn hc
  rw [← hres, h4 r (by rw [hk]), hk]

/-- **use.return.ignored**: when the action returns a falsy value `r`, or a value whose `update` and
    `destroy` properties are falsy (`update` is only read when the directive has a value), the call is
    the last event of the directive in the whole life of the page, whatever the changes are. -/
theorem use_return_ignored (hr : Reached O b el items sc h i d p) {h1 h2 h3 : H} {args : List V}
    {e1 : List (Ev V)} {t f r : V} (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (t, f), h2))
    (hn : isNullish O f = false) (hc : O.isCallable h2 f = true)
    (hk : (O.call (hostH p.sc) f t args : HM V H V) h2 = (.ok r, h3))
    (hv : O.toBoolean r = false ∨ (O.toBoolean r = true ∧ ∃ u h4 w h5,
      (O.get (hostH p.sc) r "update" : HM V H V) h3 = (.ok u, h4) ∧ O.toBoolean u = false ∧
      (O.get (hostH p.sc) r "destroy" : HM V H V) (if (paramOf d).isSome then h4 else h3) = (.ok w, h5) ∧
      O.toBoolean w = false)) (ops : List (Op V)) :
    proj i (run O b el items sc h ops).1.log = e1.map some ++ some (.act f t args) ::
      (if (run O b el items sc h ops).1.phase = .gone then [none] else []) := by
  have hset : settle O (hostH p.sc) r (paramOf d) h3 =
      ⟨.ok ⟨r, false, none, false⟩, (settle O (hostH p.sc) r (paramOf d) h3).heap, []⟩ := by
    -- the two properties, read at the heaps at which they are read
    have two : ∀ (h' : H), (∃ h6, flag O (hostH p.sc) r "destroy" h' = ⟨.ok false, h6, []⟩) →
        watchUse O (hostH p.sc) r (paramOf d) h3 = ⟨.ok false, h', []⟩ →
        settle O (hostH p.sc) r (paramOf d) h3 =
          ⟨.ok ⟨r, false, none, false⟩, (settle O (hostH p.sc) r (paramOf d) h3).heap, []⟩ := by
      rintro h' ⟨h6, h7⟩ h8
      have : settle O (hostH p.sc) r (paramOf d) h3 = ⟨.ok ⟨r, false, none, false⟩, h6, []⟩ := by
        unfold settle; rw [bind_ok h8, bind_ok h7]; rfl
      rw [this]
    have watch : ∀ h', flag O (hostH p.sc) r "update" h3 = ⟨.ok false, h', []⟩ →
        watchUse O (hostH p.sc) r (paramOf d) h3 =
          ⟨.ok false, if (paramOf d).isSome then h' else h3, []⟩ := by
      intro h' h6
      cases hp : paramOf d with
      | none => rfl
      | some e =>
        show (flag O (hostH p.sc) r "update" >>= _) h3 = _
        rw [bind_ok h6]; rfl
    rcases hv with hv | ⟨ht, u, h4, w, h5, h6, h7, h8, h9⟩
    · refine two h3 ⟨h3, flag_falsy O _ hv _ _⟩ ?_
      rw [watch h3 (flag_falsy O _ hv _ _)]; simp
    · refine two _ ⟨h5, by rw [flag_get O _ ht h8, h9]⟩ (watch h4 (by rw [flag_get O _ ht h6, h7]))
  have hap : applyUse O (hostH p.sc) d el p.heap =
      ⟨.ok ⟨r, false, none, false⟩, (applyUse O (hostH p.sc) d el p.heap).heap, e1 ++ [.act f t args]⟩ := by
    have hcall := callUse_callable O (hostH p.sc) (args := args) hf hn hc
    rw [hk] at hcall
    rw [applyUse_eq O _ ha]
    dsimp only
    rw [bind_ok hcall, hset]
    rfl
  have h4 := life O hr ops
  rw [hap] at h4
  rw [quiet_life (fun a h => by cases h; exact ⟨rfl, rfl⟩) h4]
  simp

/-! ## The comparison of values -/

/-- The value of an Invoke of `update`. -/
def updateArg : Option (Ev V) → Option V
  | some (.invoke k _ [v]) => if k = "update" then some v else none
  | _ => none

/-- The value passed in the last `update` call in a list of events, if there is one. -/
def lastUpdate (l : List (Option (Ev V))) : Option V := (l.filterMap updateArg).getLast?

/-- use.update.comparison for a list of events: after every re-evaluation, `update` is invoked, as the
    next event, exactly when the value is not SafeEquals to the one of the last `update` call before. -/
def Compared (pl : V) (L : List (Option (Ev V))) : Prop :=
  ∀ x v y, L = x ++ some (.reval v) :: y →
    ((∃ y', y = some (.invoke "update" pl [v]) :: y') ↔
      (lastUpdate x).any (fun q => safeEq O q v) = false)

/-- `update` is invoked on the payload, with one argument, the value of the re-evaluation just before. -/
def Justified (pl : V) (L : List (Option (Ev V))) : Prop :=
  ∀ x o as y, L = x ++ some (.invoke "update" o as) :: y →
    o = pl ∧ ∃ x' v, x = x' ++ [some (.reval v)] ∧ as = [v]

variable {O}

theorem compared_append {pl : V} {L M : List (Option (Ev V))} (hL : Compared O pl L)
    (hM : ∀ x v y, M = x ++ some (.reval v) :: y → x = [] ∧
      ((∃ y', y = some (.invoke "update" pl [v]) :: y') ↔ (lastUpdate L).any (fun q => safeEq O q v) = false))
    (hh : ∀ o as y, M ≠ some (.invoke "update" o as) :: y) : Compared O pl (L ++ M) := by
  intro x v y he
  rcases List.append_eq_append_iff.mp he with ⟨a, rfl, h2⟩ | ⟨c, rfl, h2⟩
  · obtain ⟨rfl, h3⟩ := hM a v y h2
    rw [List.append_nil]; exact h3
  · cases c with
    | nil =>
      have := (hM [] v y h2.symm).2
      rw [List.append_nil] at this; exact this
    | cons e c =>
      injection h2 with h3 h4
      subst h3 h4
      rw [← hL x v c rfl]
      constructor
      · rintro ⟨y', h⟩
        cases c with
        | nil => exact absurd h (hh _ _ _)
        | cons e c => injection h with h _; exact ⟨c, by rw [h]⟩
      · rintro ⟨y', rfl⟩; exact ⟨y' ++ M, rfl⟩

theorem justified_append {pl : V} {L M : List (Option (Ev V))} (hL : Justified pl L)
    (hM : Justified pl M) : Justified pl (L ++ M) := by
  intro x o as y he
  rcases List.append_eq_append_iff.mp he with ⟨a, rfl, h2⟩ | ⟨c, rfl, h2⟩
  · obtain ⟨h1, x', v, rfl, h3⟩ := hM a o as y h2
    exact ⟨h1, L ++ x', v, by rw [List.append_assoc], h3⟩
  · cases c with
    | nil =>
      obtain ⟨_, x', v, h, _⟩ := hM [] o as y h2.symm
      cases x' <;> cases h
    | cons e c =>
      injection h2 with h3 h4
      subst h3
      exact hL x o as c rfl

theorem lastUpdate_append (L M : List (Option (Ev V))) (hM : M.filterMap updateArg = []) :
    lastUpdate (L ++ M) = lastUpdate L := by
  unfold lastUpdate; rw [List.filterMap_append, hM, List.append_nil]

/-- The re-evaluations of an applied action are compared and justified, and `previous` is the value of the
    last `update` call. -/
theorem re_compared {a : Applied V} (hp : a.prev = none) {E : List (Option (Ev V))}
    (hE : Compared O a.payload E) (hE' : Justified a.payload E) (hE0 : lastUpdate E = none)
    {l : List (Ev V)} {s : Option (Applied V)} (h : Re O (some a) l s) :
    ∃ c, s = some c ∧ c.payload = a.payload ∧ c.prev = lastUpdate (E ++ l.map some) ∧
      Compared O a.payload (E ++ l.map some) ∧ Justified a.payload (E ++ l.map some) := by
  induction h with
  | nil => exact ⟨a, rfl, rfl, by simp [hp, hE0], by simpa using hE, by simpa using hE'⟩
  | @snoc _ _ c' _ _ _ he ih =>
    obtain ⟨c, hc, h1, h2, h3, h4⟩ := ih
    injection hc with hc
    subst hc
    rw [List.map_append, ← List.append_assoc]
    cases he with
    | threw => exact ⟨_, rfl, h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    | same hs =>
      rename_i v
      refine ⟨_, rfl, h1, ?_, compared_append h3 ?_ (fun o as y h => by cases h), justified_append h4 ?_⟩
      · rw [lastUpdate_append _ _ rfl]; exact h2
      · intro x w y hx
        cases x with
        | nil =>
          injection hx with hx hy
          cases hx
          refine ⟨rfl, ⟨fun ⟨y', h⟩ => (by rw [h] at hy; cases hy), fun h => ?_⟩⟩
          rw [← h2, hs] at h; cases h
        | cons e x => injection hx with _ hx; cases x <;> cases hx
      · intro x o as y hx
        cases x with
        | nil => injection hx with hx; cases hx
        | cons e x => injection hx with _ hx; cases x <;> cases hx
    | update hs tl ht =>
      rename_i v _
      have htl : ∀ e ∈ tl, ∃ f, e = .fn f c'.payload [v] := by
        rcases ht with rfl | ⟨f, rfl⟩
        · intro e he; cases he
        · intro e he; exact ⟨f, List.mem_singleton.mp he⟩
      -- the events after the Invoke are neither re-evaluations nor updates
      have hno : ∀ (x : List (Option (Ev V))) e y, tl.map some = x ++ some e :: y → ∃ f, e = .fn f c'.payload [v] := by
        intro x e y hx
        have : some e ∈ tl.map some := by rw [hx]; simp
        obtain ⟨e', he', h⟩ := List.mem_map.mp this
        cases h; exact htl _ he'
      refine ⟨_, rfl, h1, ?_, compared_append h3 ?_ (fun o as y h => by cases h), justified_append h4 ?_⟩
      · show some v = _
        have : (tl.map some).filterMap (updateArg : Option (Ev V) → Option V) = [] := by
          rcases ht with rfl | ⟨f, rfl⟩ <;> rfl
        unfold lastUpdate
        rw [List.filterMap_append]
        show _ = (_ ++ v :: (tl.map some).filterMap updateArg).getLast?
        rw [this]; simp
      · intro x w y hx
        cases x with
        | nil =>
          injection hx with hx hy
          cases hx
          refine ⟨rfl, ⟨fun _ => by rw [← h2]; exact hs, fun _ => ⟨tl.map some, by rw [← hy, ← h1]; rfl⟩⟩⟩
        | cons e x =>
          injection hx with _ hx
          cases x with
          | nil => injection hx with hx; cases hx
          | cons e x => injection hx with _ hx; obtain ⟨f, h⟩ := hno x _ y hx; cases h
      · intro x o as y hx
        cases x with
        | nil => injection hx with hx; cases hx
        | cons e x =>
          injection hx with he hx
          cases x with
          | nil =>
            injection hx with hx _
            cases hx
            exact ⟨h1, [], v, by rw [← he]; rfl, rfl⟩
          | cons e x => injection hx with _ hx; obtain ⟨f, h⟩ := hno x _ y hx; cases h

variable (O)

/-- The events of the directive in the whole life of the page are compared and justified. -/
theorem life_compared (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (ops : List (Op V)) :
    Compared O a.payload (proj i (run O b el items sc h ops).1.log) ∧
      Justified a.payload (proj i (run O b el items sc h ops).1.log) := by
  have hprev : a.prev = none := by
    unfold applyUse at ha
    cases h1 : argsOf O (hostH p.sc) el (paramOf d) p.heap with
    | mk r1 h2 e1 =>
      cases r1 with
      | error x => rw [bind_error h1] at ha; cases ha
      | ok args =>
        rw [bind_ok h1] at ha
        cases h3 : callUse O (hostH p.sc) d.name args h2 with
        | mk r2 h4 e2 =>
          cases r2 with
          | error x => rw [bind_error h3] at ha; cases ha
          | ok pl => rw [bind_ok h3] at ha; exact (settle_ok O _ ha).2.1
  obtain ⟨l, s, t, h1, h2, h3⟩ := (life O hr ops).shape
  have hres : result (applyUse O (hostH p.sc) d el p.heap) = some a := by unfold result; rw [ha]
  rw [hres] at h1
  -- the events of the user effect
  have hap : ∀ x e y, (applyUse O (hostH p.sc) d el p.heap).evs.map some = x ++ some e :: y → IsApply e := by
    intro x e y hx
    have : some e ∈ (applyUse O (hostH p.sc) d el p.heap).evs.map some := by rw [hx]; simp
    obtain ⟨e', he, h⟩ := List.mem_map.mp this
    cases h; exact applyUse_events O _ d el p.heap _ he
  have h0 : lastUpdate ((applyUse O (hostH p.sc) d el p.heap).evs.map some) = none := by
    unfold lastUpdate
    rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := applyUse_events O (hostH p.sc) d el p.heap e he
    cases e <;> first | rfl | cases this
  obtain ⟨c, _, _, _, h4, h5⟩ := re_compared hprev
    (fun x v y hx => by have := hap x _ y hx; cases this)
    (fun x o as y hx => by have := hap x _ y hx; cases this) h0 h1
  have hend : ∀ x e y, (if (run O b el items sc h ops).1.phase = .gone then none :: t.map some else []) =
      x ++ some e :: y → IsTear e := by
    intro x e y hx
    split at hx
    · have : some e ∈ none :: t.map some := by rw [hx]; simp
      rcases List.mem_cons.mp this with h | h
      · cases h
      · obtain ⟨e', he, h⟩ := List.mem_map.mp h; cases h; exact h2 _ he
    · cases x <;> cases hx
  rw [h3, ← List.append_assoc]
  refine ⟨compared_append h4 (fun x v y hx => by have := hend x _ y hx; cases this) ?_,
    justified_append h5 (fun x o as y hx => ?_)⟩
  · intro o as y hx
    split at hx <;> cases hx
  · have := hend x _ y hx; exact absurd (show "update" = "destroy" from this) (by decide)

/-- **use.update.comparison**: in the whole life of the page, after any re-evaluation of the parameter
    expression to `v` (which does not happen unless `update` was truthy when the action returned:
    `use_update_absent_property`), `update` is invoked on the returned object with `v`, as the next
    event, exactly when `v` is not equal under SafeEquals to the value of the last `update` call
    before it. -/
theorem use_update_comparison (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (ops : List (Op V))
    {x y : List (Option (Ev V))} {v : V}
    (he : proj i (run O b el items sc h ops).1.log = x ++ some (.reval v) :: y) :
    (∃ y', y = some (.invoke "update" a.payload [v]) :: y') ↔
      (lastUpdate x).any (fun q => safeEq O q v) = false :=
  (life_compared O hr ha ops).1 x v y he

/-- **use.update.comparison, "before the first `update` call, every re-evaluation calls `update`"**: also
    when the value is the one that the action was called with. -/
theorem use_update_first (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (ops : List (Op V))
    {x y : List (Option (Ev V))} {v : V}
    (he : proj i (run O b el items sc h ops).1.log = x ++ some (.reval v) :: y)
    (hx : ∀ o w, some (.invoke "update" o [w]) ∉ x) :
    ∃ y', y = some (.invoke "update" a.payload [v]) :: y' := by
  rw [use_update_comparison O hr ha ops he]
  have : lastUpdate x = none := by
    unfold lastUpdate
    rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro e hm
    unfold updateArg
    split
    · rename_i k o w
      split
      · rename_i hk; subst hk; exact absurd hm (hx o w)
      · rfl
    · rfl
  rw [this]; rfl

/-- An object or a function is never SafeEquals to a value (sec-safeequals). -/
theorem safeEq_object (hl : Laws O) {q v : V} (hv : O.typeOf v = .object) : safeEq O q v = false := by
  unfold safeEq
  split
  · rw [hl.object_refl v hv]; rfl
  · cases hs : O.isStrictlyEqual q v with
    | false => rfl
    | true => rw [hl.strict_type q v hs, hv]; rfl

/-- **use.update.comparison, "an object or function value always calls `update`"**. -/
theorem use_update_object (hl : Laws O) (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (ops : List (Op V))
    {x y : List (Option (Ev V))} {v : V}
    (he : proj i (run O b el items sc h ops).1.log = x ++ some (.reval v) :: y)
    (hv : O.typeOf v = .object) : ∃ y', y = some (.invoke "update" a.payload [v]) :: y' := by
  rw [use_update_comparison O hr ha ops he]
  cases lastUpdate x with
  | none => rfl
  | some q => exact safeEq_object O hl hv

/-- **`update` is called only for a re-evaluation**, with its value as the only argument, as a method of
    the returned object (use.update.comparison). -/
theorem use_update_only (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (ops : List (Op V))
    {x y : List (Option (Ev V))} {o : V} {as : List V}
    (he : proj i (run O b el items sc h ops).1.log = x ++ some (.invoke "update" o as) :: y) :
    o = a.payload ∧ ∃ x' v, x = x' ++ [some (.reval v)] ∧ as = [v] :=
  (life_compared O hr ha ops).2 x o as y he

/-! ## use.update.absent -/

/-- Without a `render` effect there is no re-evaluation and no `update`. -/
theorem unwatched {s0 : Option (Applied V)} (hr : Reached O b el items sc h i d p)
    (hs : result (applyUse O (hostH p.sc) d el p.heap) = s0) (hw : ∀ a, s0 = some a → a.watch = false)
    (ops : List (Op V)) : ∀ x ∈ proj i (run O b el items sc h ops).1.log,
      (∀ v, x ≠ some (.reval v)) ∧ ∀ o as, x ≠ some (.invoke "update" o as) := by
  obtain ⟨l, s, t, h1, h2, h3⟩ := (life O hr ops).shape
  rw [hs] at h1
  have hl : l = [] := by
    have : ∀ l s, Re O s0 l s → l = [] ∧ s = s0 := by
      intro l s hre
      induction hre with
      | nil => exact ⟨rfl, rfl⟩
      | snoc _ hw' _ ih => rw [hw _ ih.2.symm] at hw'; cases hw'
    exact (this l s h1).1
  rw [h3, hl]
  intro x hx
  have : (∃ e, x = some e ∧ IsApply e) ∨ x = none ∨ ∃ e, x = some e ∧ IsTear e := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact .inl ⟨e, rfl, applyUse_events O _ d el p.heap e he⟩
    · simp only [List.map_nil, List.nil_append] at hx
      split at hx
      · rcases List.mem_cons.mp hx with hx | hx
        · exact .inr (.inl hx)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact .inr (.inr ⟨e, rfl, h2 e he⟩)
      · cases hx
  rcases this with ⟨e, rfl, he⟩ | rfl | ⟨e, rfl, he⟩
  · refine ⟨fun v h => ?_, fun o as h => ?_⟩ <;> (cases h; cases he)
  · exact ⟨fun v h => (by cases h), fun o as h => (by cases h)⟩
  · refine ⟨fun v h => ?_, fun o as h => ?_⟩
    · cases h; cases he
    · cases h; exact absurd (show "update" = "destroy" from he) (by decide)

/-- The user effect that ran to its end: the call and what follows it. -/
theorem applyUse_settle {hst : JsHost (HM V H) V H} {h0 : H} {a : Applied V}
    (ha : (applyUse O hst d el h0).res = .ok a) : ∃ r h', (settle O hst r (paramOf d) h').res = .ok a := by
  unfold applyUse at ha
  cases h1 : argsOf O hst el (paramOf d) h0 with
  | mk r1 h2 e1 =>
    cases r1 with
    | error x => rw [bind_error h1] at ha; cases ha
    | ok args =>
      rw [bind_ok h1] at ha
      cases h3 : callUse O hst d.name args h2 with
      | mk r2 h4 e2 =>
        cases r2 with
        | error x => rw [bind_error h3] at ha; cases ha
        | ok pl => rw [bind_ok h3] at ha; exact ⟨pl, h4, ha⟩

/-- **use.update.absent, "if the directive has no value"**: whatever the action returns, throws or
    changes later, `update` is not invoked in the whole life of the page. -/
theorem use_update_absent_value (hr : Reached O b el items sc h i d p) (hd : d.value = none)
    (ops : List (Op V)) : ∀ o as, some (.invoke "update" o as) ∉ proj i (run O b el items sc h ops).1.log := by
  intro o as hm
  refine (unwatched O hr rfl (fun a ha => ?_) ops _ hm).2 o as rfl
  have ha' : (applyUse O (hostH p.sc) d el p.heap).res = .ok a := by
    unfold result at ha; split at ha
    · cases ha; assumption
    · cases ha
  obtain ⟨r, h', h1⟩ := applyUse_settle O ha'
  exact (settle_ok O _ h1).2.2.1 (by unfold paramOf; rw [hd]; rfl)

/-- **use.update.absent, "if the `update` property of the returned object is falsy when the action
    returns"**: `r` is the returned value and `u` its property at that time; the parameter expression is
    not evaluated again either, whatever the property is later. -/
theorem use_update_absent_property (hr : Reached O b el items sc h i d p) {h1 h2 h3 h4 : H}
    {args : List V} {e1 : List (Ev V)} {t f r u : V}
    (ha : Args O (hostH p.sc) el (paramOf d) p.heap args e1 h1)
    (hf : (refOf O (hostH p.sc) d.name : HM V H (V × V)) h1 = (.ok (t, f), h2))
    (hn : isNullish O f = false) (hc : O.isCallable h2 f = true)
    (hk : (O.call (hostH p.sc) f t args : HM V H V) h2 = (.ok r, h3))
    (hu : (O.get (hostH p.sc) r "update" : HM V H V) h3 = (.ok u, h4)) (hv : O.toBoolean u = false)
    (ops : List (Op V)) : ∀ x ∈ proj i (run O b el items sc h ops).1.log,
      (∀ v, x ≠ some (.reval v)) ∧ ∀ o as, x ≠ some (.invoke "update" o as) := by
  refine unwatched O hr rfl (fun a hs => ?_) ops
  have ha' : (applyUse O (hostH p.sc) d el p.heap).res = .ok a := by
    unfold result at hs; split at hs
    · cases hs; assumption
    · cases hs
  have h5 := settle_ok O _ (applied_of_call O ha hf hn hc hk ha')
  cases hp : paramOf d with
  | none => exact h5.2.2.1 hp
  | some e =>
    have h6 := h5.2.2.2.1 e hp
    cases hb : O.toBoolean r with
    | false => rw [flag_falsy O _ hb] at h6; exact (Except.ok.inj h6).symm
    | true => rw [flag_get O _ hb hu, hv] at h6; exact (Except.ok.inj h6).symm

/-! ## use.destroy -/

/-- **use.destroy, "whose `destroy` property is truthy"**: the teardown exists exactly when the returned
    value is truthy and its `destroy` property is, at the end of the user effect. -/
theorem use_destroy_iff {hst : JsHost (HM V H) V H} {h0 h1 h2 h3 : H} {args : List V} {e1 : List (Ev V)}
    {t f r : V} (ha : Args O hst el (paramOf d) h0 args e1 h1)
    (hf : (refOf O hst d.name : HM V H (V × V)) h1 = (.ok (t, f), h2)) (hn : isNullish O f = false)
    (hc : O.isCallable h2 f = true) (hk : (O.call hst f t args : HM V H V) h2 = (.ok r, h3)) {a : Applied V}
    (hres : (applyUse O hst d el h0).res = .ok a) :
    a.payload = r ∧ ((O.toBoolean r = false ∧ a.destroys = false) ∨ (O.toBoolean r = true ∧ ∃ h' w h'',
      (O.get hst r "destroy" : HM V H V) h' = (.ok w, h'') ∧ a.destroys = O.toBoolean w)) := by
  obtain ⟨h4, _, _, _, h', h5, _⟩ := settle_ok O _ (applied_of_call O ha hf hn hc hk hres)
  refine ⟨h4, ?_⟩
  cases hb : O.toBoolean r with
  | false => rw [flag_falsy O _ hb] at h5; exact .inl ⟨rfl, (Except.ok.inj h5).symm⟩
  | true =>
    right
    refine ⟨rfl, h', ?_⟩
    cases hg : (O.get hst r "destroy" : HM V H V) h' with
    | mk x h'' =>
      cases x with
      | ok w => rw [flag_get O _ hb hg] at h5; exact ⟨w, h'', rfl, (Except.ok.inj h5).symm⟩
      | error e =>
        exfalso
        have : flag O hst r "destroy" h' = ⟨.error e, h'', []⟩ := by
          unfold flag; simp only [hb, ite_true]; exact bind_js_error hg
        rw [this] at h5; cases h5

/-- **use.destroy**: for an action with a teardown, in the whole life of the page, `destroy` is not
    invoked while the element is in the document (`L` has no Invoke of `destroy` and no removal, and it
    is all if the element is not removed); when the element is removed, the removal comes first, and
    then Invoke(payload, "destroy", « ») happens once, with the call of the function if the property is
    callable. It is left out only if an operation threw an exception (that of an earlier teardown
    that no boundary handled, reactivity.error.teardown-no-boundary). -/
theorem use_destroy (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (hd : a.destroys = true) (ops : List (Op V)) :
    let r := run O b el items sc h ops
    ∃ L, (∀ x ∈ L, x ≠ none ∧ ∀ o as, x ≠ some (.invoke "destroy" o as)) ∧
      (r.1.phase ≠ .gone → proj i r.1.log = L) ∧
      (r.1.phase = .gone → ∃ t, proj i r.1.log = L ++ none :: t.map some ∧ (t = [] ∨ TornBy a.payload t) ∧
        ((∀ x ∈ r.2, x = none) → TornBy a.payload t)) := by
  have hres : result (applyUse O (hostH p.sc) d el p.heap) = some a := by unfold result; rw [ha]
  obtain ⟨_, l, s, h2, h3, h4⟩ := life O hr ops
  rw [hres] at h2
  have hs : ∀ l s, Re O (some a) l s → (∃ c, s = some c ∧ c.payload = a.payload ∧ c.destroys = true) ∧
      ∀ e ∈ l, ∀ o as, e ≠ .invoke "destroy" o as := by
    intro l s hre
    induction hre with
    | nil => exact ⟨⟨a, rfl, rfl, hd⟩, by intro e he; cases he⟩
    | snoc _ _ he ih =>
      obtain ⟨⟨c, hc, h5, h6⟩, h7⟩ := ih
      cases hc
      obtain ⟨g1, _, g3⟩ := reEvs_fields O he
      refine ⟨⟨_, rfl, g1.trans h5, g3.trans h6⟩, ?_⟩
      intro e hm o as
      rcases List.mem_append.mp hm with hm | hm
      · exact h7 e hm o as
      · cases he with
        | threw => cases hm
        | same _ => rw [List.mem_singleton.mp hm]; intro h; cases h
        | update _ tl ht =>
          rcases List.mem_cons.mp hm with rfl | hm
          · intro h; cases h
          · rcases List.mem_cons.mp hm with rfl | hm
            · intro h; injection h with h; exact absurd h (by decide)
            · rcases ht with rfl | ⟨f, rfl⟩
              · cases hm
              · rw [List.mem_singleton.mp hm]; intro h; cases h
  obtain ⟨⟨c, rfl, h5, h6⟩, h7⟩ := hs l s h2
  have torn : ∀ sc h, TornBy a.payload (tearO O (some c) sc h) := by
    intro sc h
    have := tear_evs (O := O) c sc h
    rw [ite_eq_left h6, h5] at this; exact this
  refine ⟨((applyUse O (hostH p.sc) d el p.heap).evs ++ l).map some, ?_, fun hg => (h3 hg).2, fun hg => ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    refine ⟨fun h => (by cases h), fun o as h => ?_⟩
    cases h
    rcases List.mem_append.mp he with he | he
    · have := applyUse_events O _ d el p.heap _ he; cases this
    · exact h7 _ he o as rfl
  · obtain ⟨t, g1, g2, g3⟩ := h4 hg
    refine ⟨t, g1, ?_, fun hq => ?_⟩
    · rcases g2 with h | ⟨sc, h, rfl⟩
      · exact .inl h
      · exact .inr (torn sc h)
    · obtain ⟨sc, h, rfl⟩ := g3 hq; exact torn sc h

/-- The operations one after the other. -/
theorem steps_append (b : Bool) (ds : List (Nat × Directive)) : ∀ (as bs : List (Op V)) (p : Page V H),
    steps O b ds p (as ++ bs) = ((steps O b ds (steps O b ds p as).1 bs).1,
      (steps O b ds p as).2 ++ (steps O b ds (steps O b ds p as).1 bs).2)
  | [], bs, p => rfl
  | a :: as, bs, p => by
    rw [List.cons_append, steps, steps, steps_append b ds as bs]
    rfl

/-- What the removal of a shown or leaving element adds to the log: the removal, then teardowns. -/
theorem remove_log (live : Bool) (hp : p.phase ≠ .gone) :
    ∃ t, (remove O live p).1.log = p.log ++ .removed :: t ∧ ∀ x ∈ t, ∃ j e, x = .use j e ∧ IsTear e := by
  obtain ⟨t, h1, h2, _⟩ := tearAll_log O live p.acts { p with phase := .gone, log := p.log ++ [.removed] }
  refine ⟨t, ?_, h2⟩
  rw [show remove O live p = _ from ite_eq_right hp, h1, List.append_assoc]; rfl

/-- **use.destroy, "after its outro transitions, if any, have finished"**: from any page whose element is
    shown, a removal with `n + 1` outros changes nothing while `k ≤ n` of them have finished: the
    element is still in the document and no event happens; the end of the last one removes the element
    and then runs the teardowns (`remove_log`), as a removal without outros does at once. -/
theorem use_destroy_outros (b : Bool) (ds : List (Nat × Directive)) (hp : p.phase = .shown) (n : Nat) :
    (∀ k, k ≤ n → steps O b ds p (.hide (n + 1) :: List.replicate k .outroEnd) =
      ({ p with phase := .leaving (n + 1 - k) }, List.replicate (k + 1) none)) ∧
    steps O b ds p (.hide (n + 1) :: List.replicate (n + 1) .outroEnd) =
      ((remove O b { p with phase := .leaving 1 }).1,
        List.replicate (n + 1) none ++ [(remove O b { p with phase := .leaving 1 }).2]) ∧
    steps O b ds p [.hide 0] = ((remove O b p).1, [(remove O b p).2]) := by
  have h1 : ∀ k, k ≤ n → steps O b ds p (.hide (n + 1) :: List.replicate k .outroEnd) =
      ({ p with phase := .leaving (n + 1 - k) }, List.replicate (k + 1) none) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [steps, step, hp]
    | succ k ih =>
      intro hk
      rw [List.replicate_succ', ← List.cons_append, steps_append, ih (by omega)]
      have : ¬ (n + 1 - k ≤ 1) := by omega
      simp only [steps, step, this, ite_false]
      rw [show n + 1 - k - 1 = n + 1 - (k + 1) by omega, ← List.replicate_succ']
  refine ⟨h1, ?_, by simp [steps, step, hp]⟩
  rw [List.replicate_succ', ← List.cons_append, steps_append, h1 n (Nat.le_refl _)]
  have : n + 1 - n = 1 := by omega
  simp [steps, step, this]

/-- **use.destroy, exceptions**: `destroy` of the action at the head of the remaining teardowns throws `v`.
    With a live error boundary (`live`) the boundary handles `v` and the remaining teardowns run
    (reactivity.error.teardown); without one the operation throws `v` and they do not
    (reactivity.error.teardown-no-boundary). -/
theorem use_destroy_throws {a : Applied V} {L : List (Nat × Applied V)} {v : V} (ha : a.destroys = true)
    (hx : (invokeL O (hostH p.sc) a.payload "destroy" [] p.heap).res = .error (.js v)) :
    let p' := p.add i (tearUse O (hostH p.sc) a p.heap)
    tearAll O true ((i, a) :: L) p = tearAll O true L { p' with handled := p.handled ++ [v] } ∧
      tearAll O false ((i, a) :: L) p = (p', some (.js v)) := by
  have h := ((tearUse_some O (hostH p.sc) ha p.heap).2 (.js v)).mpr hx
  constructor <;> (conv => lhs; unfold tearAll) <;> dsimp only <;> rw [h] <;> rfl

/-! ## use.modifiers -/

/-- Replaces the modifiers of the `use:` directives of a start tag. -/
def withModifiers (g : Directive → List String) : AttrItem → AttrItem
  | .directive d => .directive (if d.kind = .use then { d with modifiers := g d } else d)
  | i => i

/-- The same for one directive with its position. -/
def remod (g : Directive → List String) (q : Nat × Directive) : Nat × Directive :=
  (q.1, { q.2 with modifiers := g q.2 })

theorem useDirs_modifiers (g : Directive → List String) : ∀ (items : List AttrItem) (n : Nat),
    number n (useDirs (items.map (withModifiers g))) = (number n (useDirs items)).map (remod g)
  | [], _ => rfl
  | i :: is, n => by
    have ih := useDirs_modifiers g is
    unfold useDirs at ih ⊢
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases i with
    | directive d =>
      by_cases hk : d.kind = .use
      · rw [show withModifiers g (.directive d) = .directive { d with modifiers := g d } by
          simp only [withModifiers, hk, ite_true]]
        simp only [hk, ite_true, number, List.map_cons, ih]
        simp [remod, hk]
      · rw [show withModifiers g (.directive d) = .directive d by simp only [withModifiers, hk, ite_false]]
        simp only [hk, ite_false, ih]
    | «attribute» a => exact ih n
    | spread e s => exact ih n
    | attach e s => exact ih n

theorem mountAll_modifiers (g : Directive → List String) : ∀ (L : List (Nat × Directive)) (p : Page V H),
    mountAll O b el (L.map (remod g)) p = mountAll O b el L p
  | [], _ => rfl
  | (i, d) :: L, p => by
    rw [List.map_cons]
    conv => rhs; unfold mountAll
    conv => lhs; unfold mountAll
    simp only [mountAll_modifiers g L]
    rfl

theorem changeAll_modifiers (g : Directive → List String) (which : Nat → Bool) :
    ∀ (L : List (Nat × Directive)) (p : Page V H),
    changeAll O b which (L.map (remod g)) p = changeAll O b which L p
  | [], _ => rfl
  | (i, d) :: L, p => by
    rw [List.map_cons]
    conv => rhs; unfold changeAll
    conv => lhs; unfold changeAll
    simp only [changeAll_modifiers g which L]
    rfl

theorem steps_modifiers (g : Directive → List String) (L : List (Nat × Directive)) :
    ∀ (ops : List (Op V)) (p : Page V H), steps O b (L.map (remod g)) p ops = steps O b L p ops
  | [], _ => rfl
  | o :: os, p => by
    have h : step O b (L.map (remod g)) p o = step O b L p o := by
      cases o <;> simp only [step, changeAll_modifiers]
    rw [steps, steps, h, steps_modifiers g L os]

/-- **use.modifiers, "ignored"**: whatever modifiers `g` the `use:` directives of a start tag get, the page
    and the exceptions are the same in every run. With `g := fun _ => []` the start tag is the one
    without modifiers. -/
theorem use_modifiers (g : Directive → List String) (ops : List (Op V)) :
    run O b el (items.map (withModifiers g)) sc h ops = run O b el items sc h ops := by
  unfold run
  simp only [useDirs_modifiers, mountAll_modifiers, steps_modifiers]

section
open SvelteStatic SvelteStatic.Ctx SvelteStatic.Pkg14ElementDirectives02
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems)

/-- **use.modifiers, "accepted"**: in every component, mode, nesting and start tag, the diagnostics of the
    rules of the element are the same for every list of modifiers of a `use:` directive; so are the
    fragments and references that the other rules read, and the key for duplicate names. -/
theorem use_modifiers_rules {d : Directive} (hk : d.kind = .use) (ms : List String) :
    (∀ (x : Ctx) (f : FragVisit) (ign : List String) (el : Element) (l r : List AttrItem),
      Hosts f.ancestors el → ∀ D,
        (D ∈ x.elementDiags f ign (withItems el (l ++ .directive { d with modifiers := ms } :: r)) ↔
          D ∈ x.elementDiags f ign (withItems el (l ++ .directive d :: r)))) ∧
    (∀ env anc, attrFrags env anc (.directive { d with modifiers := ms }) = attrFrags env anc (.directive d)) ∧
    Ctx.attrKey (.directive { d with modifiers := ms }) = Ctx.attrKey (.directive d) ∧
    ∀ (f : FragVisit) (el : Element) (l r : List AttrItem),
      nameRefs { f with nodes := [.element (withItems el (l ++ .directive { d with modifiers := ms } :: r))] } =
        nameRefs { f with nodes := [.element (withItems el (l ++ .directive d :: r))] } := by
  have key : ∀ (syn : JsSyntax) (el : Element) (D : Diagnostic) (d d' : Directive), d.kind = .use →
      d'.name = d.name → d'.value = d.value → d'.span = d.span → d'.kind = d.kind →
      ItemError syn el (.directive d) D → ItemError syn el (.directive d') D := by
    intro syn el D d d' hk hn hv hs hk' h
    cases h with
    | name h => rw [← hs]; exact .name (hn.trans h)
    | value h h1 h2 => rw [← hs]; exact .value (hk' ▸ h) (hv.trans h1) h2
    | component h => rw [← hs]; exact .component h
    | modifier h => rw [hk] at h; cases h
  refine ⟨fun x f ign el l r hh D => ?_, fun env anc => rfl, rfl, fun f el l r => ?_⟩
  · rw [adds x f ign el l r (.directive (d := { d with modifiers := ms }) (.inl hk)) hh,
      adds x f ign el l r (.directive (d := d) (.inl hk)) hh]
    exact or_congr Iff.rfl
      ⟨key x.syn el D _ d hk rfl rfl rfl rfl, key x.syn el D d _ hk rfl rfl rfl rfl⟩
  · simp only [nameRefs, withItems, List.flatMap_append, List.flatMap_cons]

end

end SvelteRender.Pkg14ElementDirectives05
