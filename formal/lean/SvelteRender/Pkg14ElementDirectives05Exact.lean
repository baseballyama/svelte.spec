/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: what the theorems of
  `Pkg14ElementDirectives05Reqs.lean` leave open.

  * `use_applied`: the flush of the mount gets to every `use:` directive, unless the user effect of an
    earlier one threw (use.call, use.multiple), so the hypothesis `Reached` of the other theorems is met;
  * `use_update_called`: the Invoke of `update` calls the function, when the property is callable
    (use.update.comparison);
  * `use_destroy_read`: the time at which the `destroy` property is read (use.destroy);
  * `use_destroy_removal`, `use_destroy_mount`: `destroy` is invoked if the operation that removes the
    element throws no exception, whatever earlier operations threw; and it calls the function;
  * `step_boundary`: with an error boundary, no operation other than the unmount throws an exception of
    user code;
  * `use_destroy_own`: the teardown of an action runs when those of the earlier directives ended,
    whether it throws or not.
-/
import SvelteRender.Pkg14ElementDirectives05Reqs

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore

variable {V H : Type} (O : JsOracle V H)
variable {b : Bool} {el : V} {items : List AttrItem} {sc : Scope V} {h : H} {i : Nat} {d : Directive}
  {p : Page V H}

/-! ## Every directive is applied -/

/-- After a user effect that ran to its end, the flush gets to the next directive. -/
theorem reached_next (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) {d' : Directive}
    (hd : (useDirs items)[i + 1]? = some d') : ∃ p', Reached O b el items sc h (i + 1) d' p' := by
  obtain ⟨⟨pre, post, hs, rfl, hm⟩, hp⟩ := hr
  have hpost : ∃ post', post = d' :: post' := by
    rw [hs, List.getElem?_append_right (by omega)] at hd
    cases post with
    | nil => simp at hd
    | cons e post' =>
      refine ⟨post', ?_⟩
      have : pre.length + 1 - pre.length = 1 := by omega
      rw [this] at hd
      simp at hd
      rw [hd]
  obtain ⟨post', rfl⟩ := hpost
  refine ⟨{ p.add pre.length (applyUse O (hostH p.sc) d el p.heap) with acts := p.acts ++ [(pre.length, a)] },
    ⟨pre ++ [d], post', by rw [hs]; simp, by simp, ?_⟩, hp⟩
  rw [number_append, Nat.zero_add,
    mountAll_append O b el (number 0 pre) (number pre.length [d]) (start sc h) p
      (by show ([] ++ _ : List Nat).Nodup; exact number_nodup 0 pre) hm (by rw [hp]; intro h; cases h)]
  show mountAll O b el [(pre.length, d)] p = _
  unfold mountAll
  dsimp only
  rw [ha]
  rfl

/-- **use.call, "on mount, the action MUST be called", and use.multiple, "each"**: the flush of the mount
    gets to every `use:` directive of the start tag, unless the user effect of an earlier one threw an
    exception (which ends the flush or goes to the boundary: `use_call_throws`). -/
theorem use_applied : ∀ (i : Nat) (d : Directive), (useDirs items)[i]? = some d →
    (∃ p, Reached O b el items sc h i d p) ∨
    ∃ j d' p' e, j < i ∧ Reached O b el items sc h j d' p' ∧
      (applyUse O (hostH p'.sc) d' el p'.heap).res = .error e
  | 0, d, hd => by
    left
    cases hs : useDirs items with
    | nil => rw [hs] at hd; cases hd
    | cons e post =>
      rw [hs] at hd
      simp at hd
      subst hd
      exact ⟨start sc h, ⟨[], post, hs, rfl, rfl⟩, rfl⟩
  | i + 1, d, hd => by
    have hlt : i < (useDirs items).length := by
      have := (List.getElem?_eq_some_iff.mp hd).1; omega
    rcases use_applied i _ (List.getElem?_eq_getElem hlt) with ⟨p, hr⟩ | ⟨j, d', p', e, hj, hr, he⟩
    · cases ha : (applyUse O (hostH p.sc) (useDirs items)[i] el p.heap).res with
      | ok a => exact .inl (reached_next O hr ha hd)
      | error e => exact .inr ⟨i, _, p, e, by omega, hr, ha⟩
    · exact .inr ⟨j, d', p', e, by omega, hr, he⟩

/-! ## The function that Invoke calls -/

/-- What Invoke(pl, key, args) does (ECMA-262 7.3.20): `t` are its events. At the scope and the heap at
    which it runs, either the property is the callable value `f`, and `f` is called as a method of `pl` with
    the arguments; or reading it throws or gives a value that is not callable, and nothing is called. -/
def Invoked (pl : V) (key : String) (args : List V) (t : List (Ev V)) : Prop := ∃ (sc : Scope V) (h : H),
  (∃ f h1, (O.get (hostH sc) pl key : HM V H V) h = (.ok f, h1) ∧ O.isCallable h1 f = true ∧
    t = [.invoke key pl args, .fn f pl args]) ∨
  ((∀ f h1, (O.get (hostH sc) pl key : HM V H V) h = (.ok f, h1) → O.isCallable h1 f = false) ∧
    t = [.invoke key pl args])

theorem invokeL_invoked (pl : V) (key : String) (args : List V) (sc : Scope V) (h : H) :
    Invoked O pl key args (invokeL O (hostH sc) pl key args h).evs := by
  refine ⟨sc, h, ?_⟩
  cases hg : (O.get (hostH sc) pl key : HM V H V) h with
  | mk r h1 =>
    cases r with
    | error x =>
      refine .inr ⟨fun f h2 he => (by cases he), ?_⟩
      unfold invokeL
      rw [bind_emit]
      simp only [bind_js_error hg]
    | ok f =>
      cases hc : O.isCallable h1 f with
      | true => exact .inl ⟨f, h1, rfl, hc, by rw [invokeL_callable O (hostH sc) hg hc]⟩
      | false =>
        refine .inr ⟨fun f h2 he => (by cases he; exact hc), ?_⟩
        unfold invokeL
        rw [bind_emit, bind_js_ok hg]
        unfold callL
        simp only [hc, Bool.false_eq_true, ite_false]
        rfl

/-- When the property is always the callable value `f`, Invoke calls `f`. -/
theorem invoked_callable {pl f : V} {key : String} {args : List V} {t : List (Ev V)}
    (ht : Invoked O pl key args t) (hf : ∀ (sc : Scope V) (h : H), ∃ h1,
      (O.get (hostH sc) pl key : HM V H V) h = (.ok f, h1) ∧ O.isCallable h1 f = true) :
    t = [.invoke key pl args, .fn f pl args] := by
  obtain ⟨sc, h, ht⟩ := ht
  obtain ⟨h1, hg, hc⟩ := hf sc h
  rcases ht with ⟨g, h2, hg', _, rfl⟩ | ⟨hn, _⟩
  · rw [hg] at hg'; cases hg'; rfl
  · rw [hn f h1 hg] at hc; cases hc

/-- In a list of events, every Invoke of `update` is followed at once by what Invoke does. -/
def Called (pl : V) (L : List (Option (Ev V))) : Prop :=
  ∀ x o as y, L = x ++ some (.invoke "update" o as) :: y →
    ∃ t y', Invoked O pl "update" as (.invoke "update" o as :: t) ∧ y = t.map some ++ y'

variable {O}

theorem called_append {pl : V} {L M : List (Option (Ev V))} (hL : Called O pl L) (hM : Called O pl M) :
    Called O pl (L ++ M) := by
  intro x o as y he
  rcases List.append_eq_append_iff.mp he with ⟨a, rfl, h2⟩ | ⟨c, rfl, h2⟩
  · exact hM a o as y h2
  · cases c with
    | nil => exact hM [] o as y h2.symm
    | cons e c =>
      injection h2 with h3 h4
      subst h3
      obtain ⟨t, y', h5, h6⟩ := hL x o as c rfl
      exact ⟨t, y' ++ M, h5, by rw [h4, h6]; exact List.append_assoc _ _ _⟩

/-- A list without an Invoke of `update`. -/
theorem called_none {pl : V} {L : List (Option (Ev V))}
    (hL : ∀ o as, some (.invoke "update" o as) ∉ L) : Called O pl L := by
  intro x o as y he
  exact absurd (by rw [he]; simp) (hL o as)

theorem called_reEvs {a c : Applied V} {l : List (Ev V)} (h : ReEvs O a l c) :
    Called O a.payload (l.map some) := by
  cases h with
  | threw => exact called_none (by simp)
  | same _ => exact called_none (by simp)
  | @update v _ tl ht hi =>
    obtain ⟨sc, h, hi⟩ := hi
    have hinv := invokeL_invoked O a.payload "update" [v] sc h
    rw [← hi] at hinv
    intro x o as y hx
    cases x with
    | nil => injection hx with hx _; cases hx
    | cons e x =>
      injection hx with _ hx
      cases x with
      | nil =>
        injection hx with hx hy
        cases hx
        exact ⟨tl, [], hinv, by rw [← hy]; simp⟩
      | cons e x =>
        injection hx with _ hx
        have : some (Ev.invoke "update" o as) ∈ tl.map some := by rw [hx]; simp
        rcases ht with rfl | ⟨f, rfl⟩
        · cases this
        · cases List.mem_singleton.mp this

/-- What re-evaluations do not change. -/
theorem re_fields {a : Applied V} {l : List (Ev V)} {s : Option (Applied V)} (h : Re O (some a) l s) :
    ∃ c, s = some c ∧ c.payload = a.payload ∧ c.destroys = a.destroys := by
  induction h with
  | nil => exact ⟨a, rfl, rfl, rfl⟩
  | snoc _ _ he ih =>
    obtain ⟨c, hc, h1, h2⟩ := ih
    cases hc
    obtain ⟨g1, _, g3⟩ := reEvs_fields O he
    exact ⟨_, rfl, g1.trans h1, g3.trans h2⟩

theorem called_re {a : Applied V} {l : List (Ev V)} {s : Option (Applied V)} (h : Re O (some a) l s) : Called O a.payload (l.map some) := by
  induction h with
  | nil => exact called_none (by simp)
  | snoc hr _ he ih =>
    obtain ⟨c, h1, h2, _⟩ := re_fields hr
    cases h1
    rw [List.map_append]
    refine called_append ih ?_
    rw [← h2]
    exact called_reEvs he

theorem result_ok {o : Out V H (Applied V)} {a : Applied V} (ha : o.res = .ok a) : result o = some a := by
  unfold result; rw [ha]

variable (O)

/-- **use.update.comparison, "`update` MUST be called"**: a re-evaluation to a value that is not SafeEquals
    to the one of the last `update` call is followed at once by the Invoke of `update` on the returned
    object with that value, which calls the property if it is callable then (`Invoked`). -/
theorem use_update_called (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a)
    (ops : List (Op V)) {x y : List (Option (Ev V))} {v : V}
    (he : proj i (run O b el items sc h ops).1.log = x ++ some (.reval v) :: y)
    (hv : (lastUpdate x).any (fun q => safeEq O q v) = false) :
    ∃ t y', Invoked O a.payload "update" [v] t ∧ y = t.map some ++ y' := by
  obtain ⟨y1, rfl⟩ := (use_update_comparison O hr ha ops he).mpr hv
  have hL : Called O a.payload (proj i (run O b el items sc h ops).1.log) := by
    obtain ⟨l, s, t, h1, h2, h3⟩ := (life O hr ops).shape
    rw [result_ok ha] at h1
    rw [h3]
    refine called_append (called_none fun o as hm => ?_) (called_append (called_re h1) (called_none fun o as hm => ?_))
    · obtain ⟨e, he, hx⟩ := List.mem_map.mp hm
      cases hx
      have := applyUse_events O _ d el p.heap _ he
      cases this
    · split at hm
      · rcases List.mem_cons.mp hm with hm | hm
        · cases hm
        · obtain ⟨e, he, hx⟩ := List.mem_map.mp hm
          cases hx
          exact absurd (show "update" = "destroy" from h2 _ he) (by decide)
      · cases hm
  obtain ⟨t, y', h1, h2⟩ := hL (x ++ [some (.reval v)]) a.payload [v] y1 (by rw [he]; simp)
  exact ⟨_, y', h1, by rw [h2]; rfl⟩

/-! ## destroy -/

/-- **use.destroy, "whose `destroy` property is truthy"**, with the time of the read: the property of a
    truthy returned value is read once step 1.c of ApplyAction (`watchUse`) has ended, so after the read of
    `update` and the first run of the `render` effect; the teardown exists exactly when it is truthy. -/
theorem use_destroy_read {hst : JsHost (HM V H) V H} {h0 h1 h2 h3 : H} {args : List V} {e1 : List (Ev V)}
    {t f r : V} (ha : Args O hst el (paramOf d) h0 args e1 h1)
    (hf : (refOf O hst d.name : HM V H (V × V)) h1 = (.ok (t, f), h2)) (hn : isNullish O f = false)
    (hc : O.isCallable h2 f = true) (hk : (O.call hst f t args : HM V H V) h2 = (.ok r, h3)) {a : Applied V}
    (hres : (applyUse O hst d el h0).res = .ok a) (hb : O.toBoolean r = true) :
    ∃ w h', (O.get hst r "destroy" : HM V H V) (watchUse O hst r (paramOf d) h3).heap = (.ok w, h') ∧
      a.destroys = O.toBoolean w := by
  have hs := applied_of_call O ha hf hn hc hk hres
  unfold settle at hs
  cases hw : watchUse O hst r (paramOf d) h3 with
  | mk x h4 e4 =>
    cases x with
    | error e => rw [bind_error hw] at hs; cases hs
    | ok u =>
      rw [bind_ok hw] at hs
      dsimp only at hs ⊢
      cases hg : (O.get hst r "destroy" : HM V H V) h4 with
      | mk y h5 =>
        cases y with
        | ok w =>
          rw [bind_ok (flag_get O hst hb hg)] at hs
          cases hs
          exact ⟨w, h5, rfl, rfl⟩
        | error e =>
          exfalso
          have : flag O hst r "destroy" h4 = ⟨.error e, h5, []⟩ := by
            unfold flag; simp only [hb, ite_true]; exact bind_js_error hg
          rw [bind_error this] at hs; cases hs

/-- Once the element is gone, the operations do nothing and throw nothing. -/
theorem steps_gone (b : Bool) (ds : List (Nat × Directive)) : ∀ (ops : List (Op V)) (p : Page V H),
    p.phase = .gone → (steps O b ds p ops).1.log = p.log ∧ (steps O b ds p ops).1.phase = .gone ∧
      ∀ x ∈ (steps O b ds p ops).2, x = none
  | [], p, hp => ⟨rfl, hp, by intro x hx; cases hx⟩
  | o :: os, p, hp => by
    have h1 : (step O b ds p o).1.log = p.log ∧ (step O b ds p o).1.phase = .gone ∧ (step O b ds p o).2 = none := by
      cases o <;> simp [step, hp, remove_gone]
    obtain ⟨g1, g2, g3⟩ := steps_gone b ds os (step O b ds p o).1 h1.2.1
    refine ⟨g1.trans h1.1, g2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.2.2
    · exact g3 x hx

/-- What is known when the element is gone and the condition of the invariant holds. -/
theorem torn_of_inv {a : Applied V} {e0 : List (Ev V)} {q : Prop} (hi : Inv O i (some a) e0 q p)
    (hd : a.destroys = true) (hg : p.phase = .gone) (hq : q) :
    ∃ l t, proj i p.log = (e0 ++ l).map some ++ none :: t.map some ∧ (∀ e ∈ l, IsLater e) ∧
      Invoked O a.payload "destroy" [] t := by
  obtain ⟨_, l, s, h2, _, h4⟩ := hi
  obtain ⟨t, h5, _, h7⟩ := h4 hg
  obtain ⟨sc, h, rfl⟩ := h7 hq
  obtain ⟨c, rfl, h8, h9⟩ := re_fields h2
  have hc : c.destroys = true := h9.trans hd
  have ht : tearO O (some c) sc h = (invokeL O (hostH sc) a.payload "destroy" [] h).evs := by
    rw [← h8]; exact (tearUse_some O (hostH sc) hc h).1
  exact ⟨l, _, h5, later_of_re h2, by rw [ht]; exact invokeL_invoked O _ _ _ sc h⟩

/-- The operations `pre`, then `o`, then `post`. -/
theorem run_split (pre post : List (Op V)) (o : Op V) :
    (run O b el items sc h (pre ++ o :: post)).1 = (steps O b (number 0 (useDirs items))
      (step O b (number 0 (useDirs items)) (run O b el items sc h pre).1 o).1 post).1 := by
  unfold run
  dsimp only
  rw [steps_append]
  rfl

/-- **use.destroy, when the element is destroyed by the operation `o`** (the element is in the document
    before it and not after it): if `o` itself throws nothing, `destroy` is invoked on the returned object
    without arguments, once, after the removal of the element, and the function is called if the property is
    callable then (`Invoked`); whatever exceptions the operations before had (such as an `update` that threw without a
    boundary), and whatever operations follow. By `step_boundary`, `o` throws no exception of user code
    when there is a boundary, except for the unmount; otherwise the exception is the one of a teardown, and
    `use_destroy_own` says which teardowns ran. -/
theorem use_destroy_removal (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (hd : a.destroys = true)
    (pre post : List (Op V)) (o : Op V) (hp : (run O b el items sc h pre).1.phase ≠ .gone)
    (hg : (run O b el items sc h (pre ++ [o])).1.phase = .gone)
    (hx : (step O b (number 0 (useDirs items)) (run O b el items sc h pre).1 o).2 = none) :
    ∃ L t, proj i (run O b el items sc h (pre ++ o :: post)).1.log = L ++ none :: t.map some ∧
      (∀ x ∈ L, x ≠ none ∧ ∀ ob as, x ≠ some (.invoke "destroy" ob as)) ∧
      Invoked O a.payload "destroy" [] t := by
  have hinv := life O hr pre
  rw [result_ok ha] at hinv
  have hinv' : Inv O i (some a) (applyUse O (hostH p.sc) d el p.heap).evs True (run O b el items sc h pre).1 := by
    obtain ⟨h1, l, s, h2, h3, _⟩ := hinv
    exact ⟨h1, l, s, h2, h3, fun hc => absurd hc hp⟩
  have hstep := step_inv O b (number 0 (useDirs items)) o hinv'
  have hg' : (step O b (number 0 (useDirs items)) (run O b el items sc h pre).1 o).1.phase = .gone := by
    rw [run_split O pre [] o] at hg; exact hg
  obtain ⟨_, _, h5, _, h8⟩ := torn_of_inv O hstep hd hg' ⟨trivial, hx⟩
  have hlog := (steps_gone O b (number 0 (useDirs items)) post _ hg').1
  -- `destroy` is not invoked before the removal: `use_destroy` for the operations up to `o`
  obtain ⟨L, k1, _, k3⟩ := use_destroy O hr ha hd (pre ++ [o])
  obtain ⟨t', k4, _⟩ := k3 hg
  have hrun : (run O b el items sc h (pre ++ [o])).1.log =
      (step O b (number 0 (useDirs items)) (run O b el items sc h pre).1 o).1.log := by
    rw [run_split O pre [] o]; rfl
  rw [hrun] at k4
  -- both descriptions of the same log have the removal at the same place
  have uniq : ∀ (A B : List (Option (Ev V))) (s u : List (Ev V)), (∀ x ∈ A, x ≠ none) → (∀ x ∈ B, x ≠ none) →
      A ++ none :: s.map some = B ++ none :: u.map some → A = B ∧ s.map some = u.map some := by
    intro A
    induction A with
    | nil =>
      intro B s u _ hB he
      cases B with
      | nil => injection he with _ he; exact ⟨rfl, he⟩
      | cons x B => injection he with he _; exact absurd he.symm (hB x (by simp))
    | cons x A ih =>
      intro B s u hA hB he
      cases B with
      | nil => injection he with he _; exact absurd he (hA x (by simp))
      | cons y B =>
        injection he with h1 h2
        obtain ⟨h3, h4⟩ := ih B s u (fun z hz => hA z (by simp [hz])) (fun z hz => hB z (by simp [hz])) h2
        exact ⟨by rw [h1, h3], h4⟩
  obtain ⟨u1, _⟩ := uniq _ L _ t' (by intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; simp)
    (fun x hx => (k1 x hx).1) (h5.symm.trans k4)
  exact ⟨L, _, by rw [run_split, hlog, h5, u1], k1, h8⟩

/-- **use.destroy, when the element is destroyed by the flush of the mount**, because the user effect of a
    later directive threw in a boundary: `destroy` of the actions that were applied is invoked. -/
theorem use_destroy_mount (hr : Reached O b el items sc h i d p) {a : Applied V}
    (ha : (applyUse O (hostH p.sc) d el p.heap).res = .ok a) (hd : a.destroys = true)
    (hg : (run O b el items sc h []).1.phase = .gone) (hx : (run O b el items sc h []).2 = [none])
    (ops : List (Op V)) :
    ∃ l t, proj i (run O b el items sc h ops).1.log =
        ((applyUse O (hostH p.sc) d el p.heap).evs ++ l).map some ++ none :: t.map some ∧
      (∀ e ∈ l, IsLater e) ∧ Invoked O a.payload "destroy" [] t := by
  have hinv := life O hr []
  rw [result_ok ha] at hinv
  obtain ⟨l, t, h5, h6, h8⟩ := torn_of_inv O hinv hd hg (by rw [hx]; simp)
  refine ⟨l, t, ?_, h6, h8⟩
  rw [← h5]
  exact congrArg (proj i) (steps_gone O b (number 0 (useDirs items)) ops _ hg).1

/-! ## Exceptions with a boundary -/

/-- The removal of the element in a boundary throws no exception of user code. -/
theorem remove_boundary (p : Page V H) (w : V) : (remove O true p).2 ≠ some (.js w) := by
  unfold remove
  split
  · intro h; cases h
  · obtain ⟨_, _, _, h3⟩ := tearAll_log O true p.acts { p with phase := .gone, log := p.log ++ [.removed] }
    exact h3 rfl w

theorem fail_boundary (p : Page V H) (e : Err V) (w : V) : (fail O true p e).2 ≠ some (.js w) := by
  cases e with
  | model m => intro h; cases h
  | js v => exact remove_boundary O p w

theorem changeAll_boundary (which : Nat → Bool) (w : V) : ∀ (L : List (Nat × Directive)) (p : Page V H),
    (changeAll O true which L p).2 ≠ some (.js w)
  | [], _ => by intro h; cases h
  | (j, d) :: L, p => by
    unfold changeAll
    split
    · rename_i a ha
      split
      · obtain ⟨c, x, hr, _⟩ := reeval_evs O p.sc d a p.heap
        dsimp only
        rw [hr]
        cases x with
        | none => exact changeAll_boundary which w L _
        | some e => exact fail_boundary O _ e w
      · exact changeAll_boundary which w L p
    · exact changeAll_boundary which w L p

/-- **use.destroy and use.call, "handled as an error"**: with an error boundary, an operation other than the
    unmount throws no exception of user code, whatever the parameter expressions, `update` and `destroy`
    throw. -/
theorem step_boundary (ds : List (Nat × Directive)) (p : Page V H) {o : Op V} (ho : o ≠ .unmount) (w : V) :
    (step O true ds p o).2 ≠ some (.js w) := by
  cases o with
  | change sc which =>
    unfold step
    dsimp only
    split
    · exact changeAll_boundary O which w ds _
    · intro h; cases h
  | hide n =>
    unfold step
    dsimp only
    split
    · split
      · exact remove_boundary O p w
      · intro h; cases h
    · intro h; cases h
  | outroEnd =>
    unfold step
    dsimp only
    split
    · split
      · exact remove_boundary O p w
      · intro h; cases h
    · intro h; cases h
  | resume =>
    unfold step
    dsimp only
    split <;> (intro h; cases h)
  | unmount => exact absurd rfl ho

/-- The teardowns of `L`, then those of `M`: only an exception that no boundary handled keeps `M` from
    running. -/
theorem tearAll_append (live : Bool) : ∀ (L M : List (Nat × Applied V)) (p : Page V H),
    tearAll O live (L ++ M) p =
      match (tearAll O live L p).2 with
      | none => tearAll O live M (tearAll O live L p).1
      | some e => ((tearAll O live L p).1, some e)
  | [], _, _ => rfl
  | (j, a) :: L, M, p => by
    rw [List.cons_append]
    cases hr : (tearUse O (hostH p.sc) a p.heap).res with
    | ok u =>
      have e : ∀ K, tearAll O live ((j, a) :: K) p =
          tearAll O live K (p.add j (tearUse O (hostH p.sc) a p.heap)) := by
        intro K; conv => lhs; unfold tearAll
        dsimp only; rw [hr]
      rw [e, e]; exact tearAll_append live L M _
    | error x =>
      cases x with
      | model m =>
        have e : ∀ K, tearAll O live ((j, a) :: K) p =
            (p.add j (tearUse O (hostH p.sc) a p.heap), some (.model m)) := by
          intro K; conv => lhs; unfold tearAll
          dsimp only; rw [hr]
        rw [e, e]
      | js v =>
        cases live with
        | false =>
          have e : ∀ K, tearAll O false ((j, a) :: K) p =
              (p.add j (tearUse O (hostH p.sc) a p.heap), some (.js v)) := by
            intro K; conv => lhs; unfold tearAll
            dsimp only; rw [hr]; rfl
          rw [e, e]
        | true =>
          have e : ∀ K, tearAll O true ((j, a) :: K) p = tearAll O true K
              { p.add j (tearUse O (hostH p.sc) a p.heap) with handled := p.handled ++ [v] } := by
            intro K; conv => lhs; unfold tearAll
            dsimp only; rw [hr]; rfl
          rw [e, e]; exact tearAll_append true L M _

/-- **use.destroy, with exceptions of teardowns**: when the element is removed and the teardowns of the
    earlier directives (`L`) end at the page `p'`, `destroy` of the action is invoked next, on the scope and
    the heap of `p'`, also if it throws; with a boundary the exception is handled and the later teardowns
    (`M`) run, and without one the operation throws it. -/
theorem use_destroy_own (live : Bool) {L M : List (Nat × Applied V)} {a : Applied V} {q p' : Page V H}
    (hd : a.destroys = true) (hL : tearAll O live L q = (p', none)) :
    let o := invokeL O (hostH p'.sc) a.payload "destroy" [] p'.heap
    (∃ rest, (tearAll O live (L ++ (i, a) :: M) q).1.log = p'.log ++ o.evs.map (.use i) ++ rest) ∧
    ∀ v, o.res = .error (.js v) →
      if live then ∃ p'', p''.log = p'.log ++ o.evs.map (.use i) ∧ p''.handled = p'.handled ++ [v] ∧
        tearAll O live (L ++ (i, a) :: M) q = tearAll O live M p''
      else (tearAll O live (L ++ (i, a) :: M) q).2 = some (.js v) := by
  dsimp only
  have h1 : tearAll O live (L ++ (i, a) :: M) q = tearAll O live ((i, a) :: M) p' := by
    rw [tearAll_append, hL]
  obtain ⟨h2, h3⟩ := tearUse_some O (hostH p'.sc) hd p'.heap
  have hadd : (p'.add i (tearUse O (hostH p'.sc) a p'.heap)).log =
      p'.log ++ (invokeL O (hostH p'.sc) a.payload "destroy" [] p'.heap).evs.map (.use i) := by
    rw [← h2]; rfl
  refine ⟨?_, fun v hv => ?_⟩
  · rw [h1]
    unfold tearAll
    dsimp only
    split
    · obtain ⟨t, h4, _⟩ := tearAll_log O live M (p'.add i (tearUse O (hostH p'.sc) a p'.heap))
      exact ⟨t, by rw [h4, hadd]⟩
    · rename_i v _
      split
      · obtain ⟨t, h4, _⟩ := tearAll_log O live M { p'.add i (tearUse O (hostH p'.sc) a p'.heap) with
          handled := p'.handled ++ [v] }
        exact ⟨t, by rw [h4, ← hadd]⟩
      · exact ⟨[], by rw [hadd, List.append_nil]⟩
    · exact ⟨[], by rw [hadd, List.append_nil]⟩
  · obtain ⟨h4, h5⟩ := use_destroy_throws O (i := i) (L := M) hd hv
    rw [h1]
    cases live with
    | true =>
      exact ⟨{ p'.add i (tearUse O (hostH p'.sc) a p'.heap) with handled := p'.handled ++ [v] }, hadd, rfl, h4⟩
    | false => show (tearAll O false _ p').2 = _; rw [h5]

end SvelteRender.Pkg14ElementDirectives05
