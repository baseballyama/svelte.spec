/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: when and how the transition function is called
  (sec-transition-functions, sec-transition-config-reuse, sec-transition-deferred).

  The theorems are about the history of every reachable state (`Reach`: after `mount` and any flushes and animation
  frames, the states that the subcommand `transition-calls` computes), for every template, all configurations,
  transition functions, parameters expressions and deriveds. A history is newest first: in
  `S.hist = post ++ e :: h`, `h` is what happened before the event `e` and `post` what happened after it.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Reach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F} {S : St F}

/-! ## The values of the variables in a history -/

/-- In a reachable state, the value of a variable is that of its last write. -/
theorem var_valOf (hr : Reach C S) (v : Nat) : S.u.var v = valOf S.hist v := (reach_rest hr).inv.env v

/-- The value of a variable after a write is the value written, until the next write. -/
theorem valOf_write {mid h : List Ev} {v : Nat} {x : Val} (hm : ∀ y, .write v y ∉ mid) :
    valOf (mid ++ .write v x :: h) v = x := by
  induction mid with
  | nil => simp [valOf]
  | cons e mid ih =>
    have ih := ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
    cases e with
    | write w y =>
      simp only [List.cons_append, valOf]
      split
      · rename_i e; subst e; exact absurd (List.mem_cons_self ..) (hm y)
      · exact ih
    | _ => exact ih

/-- The value of a derived is that of its function for the current values of the variables
    (`denD` and `denP` are the meaning of an expression). -/
theorem denD_der (globs : List DExp) (env : Nat → Val) (d : Nat) :
    denD globs env (.der d) = ((globs.getD d (.lit [])).prog d .pure).eval
      (SvelteReactivity.trueVal (graphOf globs) ⟨env, fun _ => 0⟩) :=
  SvelteReactivity.trueDer_eq _ (graph_acyclic globs) _ d

/-! ## Requests and calls -/

/-- What follows a request of an applicable transition. -/
theorem request_next (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: h) :
    ∃ post' ev, post = post' ++ [ev] ∧ Next (.request m el d i :: h) ev ∨ app d i = false := by
  have R := reach_rest hr
  rcases List.eq_nil_or_concat post with rfl | ⟨post', ev, rfl⟩
  · cases ha : app d i with
    | false => exact ⟨[], .drain, .inr rfl⟩
    | true =>
      exfalso
      have h1 := R.ready .drain
      rw [e] at h1
      obtain ⟨h2, h3⟩ := h1 ha
      cases hc : cfgOf h m with
      | none => obtain ⟨c, h⟩ := h2 hc; cases h
      | some cid => obtain ⟨r, h⟩ := h3 cid hc; cases h
  · have hv := R.inv.valid
    rw [e, List.concat_eq_append, List.append_assoc] at hv
    exact ⟨post', ev, .inl ⟨List.concat_eq_append .., hv.next⟩⟩

/-- **Every request of a transition of a manager without a configuration calls the transition function**, at
    once, as `CallOk` says (sec-gettransitionconfiguration). -/
theorem request_calls (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: h) (ha : app d i = true) (hc : cfgOf h m = none) :
    ∃ post' c, post = post' ++ [.call m c] ∧ CallOk C h el d i c := by
  obtain ⟨post', ev, ⟨h1, h2⟩ | h1⟩ := request_next hr e
  · obtain ⟨c, rfl⟩ := (h2 ha).1 hc
    refine ⟨post', c, h1, ?_⟩
    have hv := reach_valid hr
    rw [e, h1, List.append_assoc] at hv
    obtain ⟨el', d', i', h', e', _, _, ok⟩ := (Valid.split (post := post') (e := .call m c) hv).1
    cases e'; exact ok
  · rw [ha] at h1; cases h1

/-- **A transition function is only called for a request** of a transition of the manager, when the manager has no
    configuration (sec-gettransitionconfiguration). -/
theorem call_requested (hr : Reach C S) {post h : List Ev} {m : Nat} {c : Call} (e : S.hist = post ++ .call m c :: h) :
    ∃ el d i h', h = .request m el d i :: h' ∧ app d i = true ∧ cfgOf h' m = none ∧ CallOk C h' el d i c := by
  have hv := reach_valid hr
  rw [e] at hv
  exact hv.split.1

/-! ## transition.name.lazy -/

/-- **transition.name.lazy**: when a configuration is requested, the function called is the value that the
    variable of the function reference has at the request. -/
theorem name_lazy (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: h) (ha : app d i = true) (hc : cfgOf h m = none) :
    ∃ post' c, post = post' ++ [.call m c] ∧ c.fn = (valOf h d.fnVar).headD 0 := by
  obtain ⟨post', c, h1, h2⟩ := request_calls hr e ha hc
  exact ⟨post', c, h1, h2.2.1⟩

/-- **transition.name.lazy**, reassignment: after a write of the variable (whether or not the element existed
    then), the next requests of a configuration call the function written. -/
theorem name_reassigned (hr : Reach C S) {post mid h : List Ev} {m el : Nat} {d : UDir} {i : Bool} {x : Val}
    (e : S.hist = post ++ .request m el d i :: (mid ++ .write d.fnVar x :: h)) (hm : ∀ y, .write d.fnVar y ∉ mid)
    (ha : app d i = true) (hc : cfgOf (mid ++ .write d.fnVar x :: h) m = none) :
    ∃ post' c, post = post' ++ [.call m c] ∧ c.fn = x.headD 0 := by
  obtain ⟨post', c, h1, h2⟩ := name_lazy hr e ha hc
  rw [valOf_write hm] at h2
  exact ⟨post', c, h1, h2⟩

/-! ## transition.params.lazy -/

/-- **transition.params.lazy**, all cases: when a configuration is requested, the parameters expression is evaluated for
    the values that the variables have at the request (`denPW`). The derived `l` of the element's component has the
    value `locVal`: its current value, but for an outro the last value that it had when a transition of the
    element read it, if one did (derived.inert.paused). -/
theorem params_value (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: h) (ha : app d i = true) (hc : cfgOf h m = none) :
    ∃ post' c, post = post' ++ [.call m c] ∧ c.raw = denPW C.globs (valOf h) (locVal C h el i) (C.par d) := by
  obtain ⟨post', c, h1, h2⟩ := request_calls hr e ha hc
  exact ⟨post', c, h1, h2.2.2.2.2.1⟩

/-- **transition.params.lazy**: when a configuration is requested, the value of the parameters expression is its
    meaning for the values that the variables have at the request, also for deriveds that nothing has read. For
    an outro, a derived that is owned by the content being removed, that an earlier transition of the element read and
    whose value has changed since is excepted: it keeps the value that it had (derived.inert.paused). -/
theorem params_lazy (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: h) (ha : app d i = true) (hc : cfgOf h m = none)
    (hd : i = true ∨ ∀ l ∈ (C.par d).locs, ∀ v, ReadBefore C h el l v → v = denD C.globs (valOf h) (C.locs.getD l (.lit []))) :
    ∃ post' c, post = post' ++ [.call m c] ∧ c.raw = denP C.globs C.locs (valOf h) (C.par d) := by
  obtain ⟨post', c, h1, h2⟩ := params_value hr e ha hc
  refine ⟨post', c, h1, h2.trans (denPW_congr _ fun l hl => ?_)⟩
  unfold locVal
  rcases hd with rfl | hd
  · rfl
  · cases hq : (if i then none else lastLoc C h el l) with
    | none => rfl
    | some v =>
      split at hq
      · cases hq
      · exact hd l hl v (lastLoc_read hq)

/-- **transition.params.lazy**, for an expression that reads no derived of the content: without exception. -/
theorem params_lazy_root (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: h) (ha : app d i = true) (hc : cfgOf h m = none)
    (hd : (C.par d).locs = []) :
    ∃ post' c, post = post' ++ [.call m c] ∧ c.raw = denP C.globs C.locs (valOf h) (C.par d) :=
  params_lazy hr e ha hc (.inr (fun l hl => by rw [hd] at hl; cases hl))

/-! ## transition.fn.arguments and transition.fn.params-default -/

/-- The direction of a directive (sec-gettransitionconfiguration step 2). -/
theorem dirOf_iff (d : UDir) (h : d.isIn = true ∨ d.isOut = true) :
    (dirOf d = .both ↔ d.isIn = true ∧ d.isOut = true) ∧ (dirOf d = .in_ ↔ d.isIn = true ∧ d.isOut = false) ∧
    (dirOf d = .out ↔ d.isIn = false ∧ d.isOut = true) := by
  unfold dirOf
  cases h1 : d.isIn <;> cases h2 : d.isOut <;> simp_all

/-- **transition.fn.arguments**: the arguments of every call are the element of the manager, the value of the
    parameters expression (unless it is `undefined` or `null`), and the direction of its directive: "both" for one
    with intro and outro (`transition:`), "in" for `in:` and "out" for `out:`. -/
theorem fn_arguments (hr : Reach C S) {m : Nat} {c : Call} (hc : .call m c ∈ S.hist) :
    ∃ y : UMgr, S.u.mgrs[m]? = some y ∧ c.el = y.el ∧ (nullish c.raw = false → c.arg = .val c.raw) ∧
      (c.dir = .both ↔ y.dir.isIn = true ∧ y.dir.isOut = true) ∧ (c.dir = .in_ ↔ y.dir.isIn = true ∧ y.dir.isOut = false) ∧
      (c.dir = .out ↔ y.dir.isIn = false ∧ y.dir.isOut = true) := by
  obtain ⟨post, h, e⟩ := List.append_of_mem hc
  obtain ⟨el, d, i, h', rfl, ha, _, ok⟩ := call_requested hr e
  obtain ⟨y, hy, h1, h2⟩ := (reach_rest hr).inv.reqs m el d i (by rw [e]; simp)
  have hd : d.isIn = true ∨ d.isOut = true := by
    cases i
    · exact .inr ha
    · exact .inl ha
  obtain ⟨d1, d2, d3⟩ := dirOf_iff d hd
  obtain ⟨k1, _, k3, _, _, k6, _⟩ := ok
  subst h2
  exact ⟨y, hy, k1.trans h1.symm, k6.1, by rw [k3]; exact d1, by rw [k3]; exact d2, by rw [k3]; exact d3⟩

/-- **transition.fn.params-default**: when the value of the parameters expression is `undefined` or `null`, the second
    argument is an object that has no properties at the call, and no other call gets the same object. A transition
    function may add properties to the object that it gets (`Ctx.writes`), so an object that is used twice would not
    be empty. -/
theorem params_default (hr : Reach C S) {post h : List Ev} {m : Nat} {c : Call} (e : S.hist = post ++ .call m c :: h)
    (hn : nullish c.raw = true) :
    ∃ id, c.arg = .obj id ∧ c.props = [] ∧ ∀ m' c', (.call m' c' ∈ post ∨ .call m' c' ∈ h) → c'.arg ≠ .obj id := by
  obtain ⟨el, d, i, h', rfl, _, _, ok⟩ := call_requested hr e
  obtain ⟨id, h1, h0, h2⟩ := ok.2.2.2.2.2.1.2 hn
  refine ⟨id, h1, h0, fun m' c' hm he => ?_⟩
  rcases hm with hm | hm
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
    obtain ⟨el', d', i', h'', e2, _, _, ok'⟩ := call_requested hr (post := p) (h := q ++ .call m c :: .request m el d i :: h')
      (by rw [e, List.append_assoc]; rfl)
    have hin : .call m c ∈ h'' := by
      cases q with
      | nil => cases e2
      | cons a q => simp only [List.cons_append, List.cons.injEq] at e2; rw [← e2.2]; simp
    cases hn' : nullish c'.raw with
    | false => rw [ok'.2.2.2.2.2.1.1 hn'] at he; cases he
    | true =>
      obtain ⟨id', g1, _, g2⟩ := ok'.2.2.2.2.2.1.2 hn'
      rw [g1] at he; cases he
      exact g2 m c hin h1
  · exact h2 m' c' (by simpa using hm) he

/-- **transition.fn.params-default**, a directive without a parameters expression: the value is `undefined`. -/
theorem params_absent (hr : Reach C S) {post h : List Ev} {m el : Nat} {d : UDir} {i : Bool} {c : Call}
    (e : S.hist = post ++ .call m c :: .request m el d i :: h) (hp : d.parVar = none) :
    c.raw = [] ∧ nullish c.raw = true := by
  obtain ⟨el', d', i', h', e', _, _, ok⟩ := call_requested hr e
  cases e'
  have hpar : C.par d = .lit [] := by unfold Ctx.par; rw [hp]
  have := ok.2.2.2.2.1
  rw [hpar] at this
  have h0 : c.raw = [] := this
  exact ⟨h0, by rw [h0]; rfl⟩

/-! ## transition.fn.timing -/

/-- **transition.fn.timing**: every call happens for a request made just before it, for an element that is in the
    document at that moment. For an intro, the current flush has inserted the content with the element before the
    call (or selected it again while it was being removed); for an outro, it is removing it. -/
theorem fn_timing (hr : Reach C S) {post h : List Ev} {m : Nat} {c : Call} (e : S.hist = post ++ .call m c :: h) :
    c.inDoc = true ∧ ∃ d i h', h = .request m c.el d i :: h' ∧ Marker h' c.el i := by
  obtain ⟨el, d, i, h', rfl, _, _, ok⟩ := call_requested hr e
  have hv := reach_valid hr
  rw [e, List.append_cons] at hv
  have h1 := hv.split.1
  rw [← ok.1] at h1 ⊢
  exact ⟨ok.2.2.2.1, d, i, h', rfl, h1.1⟩

/-- **transition.fn.timing**, no transition, no call: the function of a manager is not called before a transition of
    the manager is requested, in particular not when its element is created and removed without one. -/
theorem fn_not_called (hr : Reach C S) {post h : List Ev} (e : S.hist = post ++ h) {m : Nat}
    (hn : ∀ el d i, .request m el d i ∉ h) (c : Call) : .call m c ∉ h := by
  intro hc
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
  obtain ⟨el, d, i, h', rfl, _⟩ := call_requested hr (post := post ++ p) (h := q) (by rw [e, List.append_assoc])
  exact hn el d i (by simp)

/-- **transition.fn.timing**, in the same flush: when a flush ends, it has requested every intro that it scheduled
    and every outro of the content that it removes, unless a transition function has thrown. -/
theorem fn_same_flush (hr : Reach C S) {post h : List Ev} (e : S.hist = post ++ .flushEnd :: h) (hn : NoThrow h) :
    (∀ es ms, .insert es ms ∈ seg h → ∀ m ∈ ms, ∃ el d, .request m el d true ∈ seg h) ∧
    (∀ es ms, .pause es ms ∈ seg h → ∀ m ∈ ms, ∃ el d, .request m el d false ∈ seg h) := by
  have hv := reach_valid hr
  rw [e] at hv
  exact hv.split.1 hn

/-! ## transition.fn.reuse and transition.fn.fresh -/

theorem mem_split {S : St F} {post mid h : List Ev} {a b ev : Ev} (e : S.hist = post ++ a :: (mid ++ b :: h)) (hm : ev ∈ mid) :
    ∃ p q, mid = p ++ ev :: q ∧ S.hist = (post ++ a :: p) ++ ev :: (q ++ b :: h) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  exact ⟨p, q, rfl, by rw [e]; simp⟩

/-- A manager with an intro and an outro keeps its configuration until an intro of it ends, and its function is
    not called meanwhile. -/
theorem cfg_kept (hr : Reach C S) {m cid : Nat} {y : UMgr} (hy : S.u.mgrs[m]? = some y) (ho : y.dir.isOut = true) :
    ∀ (mid : List Ev) {post h : List Ev}, S.hist = post ++ (mid ++ h) → cfgOf h m = some cid → (∀ r, .introEnd m r ∉ mid) →
    cfgOf (mid ++ h) m = some cid ∧ ∀ c, .call m c ∉ mid
  | [], _, _, _, hc, _ => ⟨hc, fun _ h => by cases h⟩
  | ev :: mid, post, h, e, hc, hn => by
    obtain ⟨h1, h2⟩ := cfg_kept hr hy ho mid (post := post ++ [ev]) (h := h) (by rw [e]; simp) hc
      (fun r hr => hn r (List.mem_cons_of_mem _ hr))
    have hcall : ∀ c, ev ≠ .call m c := by
      rintro c rfl
      obtain ⟨el, d, i, h', e', _, hcf, _⟩ := call_requested hr (m := m) (c := c) (post := post) (h := mid ++ h) (by rw [e]; simp)
      have hreq := (reach_rest hr).inv.reqs m el d i (by rw [e, List.cons_append, e']; simp)
      obtain ⟨y', hy', _, hd⟩ := hreq
      rw [hy] at hy'; cases hy'
      rw [e'] at h1
      simp only [cfgOf] at h1
      rw [ite_eq_right (fun h => by rw [← hd, ho] at h; cases h.2.2), hcf] at h1
      cases h1
    refine ⟨?_, fun c hm => ?_⟩
    · cases ev with
      | call m' c =>
        simp only [List.cons_append, cfgOf]
        rw [ite_eq_right (fun e => hcall c (by rw [e]))]; exact h1
      | introEnd m' r =>
        simp only [List.cons_append, cfgOf]
        rw [ite_eq_right (fun e => hn r (by rw [e]; exact List.mem_cons_self ..))]; exact h1
      | request m' el d i =>
        simp only [List.cons_append, cfgOf]
        rw [ite_eq_right (fun e' => ?_)]
        · exact h1
        · obtain ⟨rfl, _, h3⟩ := e'
          obtain ⟨y', hy', _, hd⟩ := (reach_rest hr).inv.reqs m' el d i (by rw [e]; simp)
          rw [hy] at hy'; cases hy'
          rw [← hd, ho] at h3; cases h3
      | _ => exact h1
    · rcases List.mem_cons.mp hm with hm | hm
      · exact hcall c hm.symm
      · exact h2 c hm

theorem lastRun_other {mid h : List Ev} {m r : Nat} {i : Bool} (h0 : lastRun h m = some (r, i)) (hn : ∀ r' i' c, .run r' m i' c ∉ mid) :
    lastRun (mid ++ h) m = some (r, i) := by rw [lastRun_append (fun r i c => hn r i c)]; exact h0

/-- **transition.fn.reuse**: when a transition of a bidirectional directive is followed by one in the other
    direction before it has finished, both runs have the configuration of the same call, and neither the
    transition function nor the parameters expression, which only a call evaluates, is used again. An
    outro that has finished counts too: only the end of an intro empties [[Config]]. -/
theorem fn_reuse (hr : Reach C S) {post mid h : List Ev} {m r1 r2 cid1 cid2 : Nat} {i : Bool} {y : UMgr}
    (hy : S.u.mgrs[m]? = some y) (hb : y.dir.isIn = true ∧ y.dir.isOut = true)
    (e : S.hist = post ++ .run r2 m (!i) cid2 :: (mid ++ .run r1 m i cid1 :: h))
    (hn : ∀ r' i' c, .run r' m i' c ∉ mid) (hf : i = true → .introEnd m r1 ∉ mid) :
    cid2 = cid1 ∧ ∀ c, .call m c ∉ mid := by
  have hv := reach_valid hr
  have hend : ∀ r, .introEnd m r ∉ mid := by
    intro r hm
    obtain ⟨p, q, hmid, e'⟩ := mem_split e hm
    have hv' := hv
    rw [e'] at hv'
    have h1 : lastRun (q ++ .run r1 m i cid1 :: h) m = some (r, true) := hv'.split.1
    rw [lastRun_other (r := r1) (i := i) (by simp [lastRun]) (fun r' i' c hq => hn r' i' c (by rw [hmid]; simp [hq]))] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact hf h1.2 (by rw [h1.1]; exact hm)
  have h1 : cfgOf h m = some cid1 := by
    have hv' := hv
    rw [e, List.append_cons, ← List.append_assoc] at hv'
    exact hv'.split.1.1
  obtain ⟨h2, h3⟩ := cfg_kept hr hy hb.2 (mid ++ [.run r1 m i cid1]) (post := post ++ [.run r2 m (!i) cid2]) (h := h)
    (by rw [e]; simp) h1 (fun r hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hend r hm
      · simp at hm)
  refine ⟨?_, fun c hc => h3 c (List.mem_append_left _ hc)⟩
  rw [e] at hv
  have h4 := hv.split.1.1
  rw [List.append_assoc] at h2
  exact Option.some.inj (h4.symm.trans h2)

/-- **transition.fn.reuse**, any number of reversals: all runs of a bidirectional manager between two ends of
    intros have the configuration that was obtained when the first of them was requested. -/
theorem fn_reuse_all (hr : Reach C S) {post mid h : List Ev} {m r1 r2 cid1 cid2 : Nat} {i j : Bool} {y : UMgr}
    (hy : S.u.mgrs[m]? = some y) (hb : y.dir.isIn = true ∧ y.dir.isOut = true)
    (e : S.hist = post ++ .run r2 m j cid2 :: (mid ++ .run r1 m i cid1 :: h)) (hf : ∀ r, .introEnd m r ∉ mid) :
    cid2 = cid1 ∧ ∀ c, .call m c ∉ mid := by
  have hv := reach_valid hr
  have h1 : cfgOf h m = some cid1 := by
    have hv' := hv
    rw [e, List.append_cons, ← List.append_assoc] at hv'
    exact hv'.split.1.1
  obtain ⟨h2, h3⟩ := cfg_kept hr hy hb.2 (mid ++ [.run r1 m i cid1]) (post := post ++ [.run r2 m j cid2]) (h := h)
    (by rw [e]; simp) h1 (fun r hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hf r hm
      · simp at hm)
  refine ⟨?_, fun c hc => h3 c (List.mem_append_left _ hc)⟩
  rw [e] at hv
  have h4 := hv.split.1.1
  rw [List.append_assoc] at h2
  exact Option.some.inj (h4.symm.trans h2)

/-- FinishRun of an intro whose manager still waits for its end is what the history records as `introEnd`
    (sec-finishrun, sec-transitionin step 6.b). -/
theorem finishRun_introEnd (C : Ctx F) (S : St F) {r m : Nat} {x : URun F} (hx : S.u.runs[r]? = some x) (hm : x.mgr = some m) :
    (finishRun C S r).hist = if x.intro && x.active then .introEnd m r :: S.hist else S.hist := by
  unfold finishRun
  simp only [UState.run?, hx, endEv, hm]

/-- The same for StartRun, which finishes a run of duration 0 at once (sec-startrun step 5). -/
theorem startRun_introEnd (C : Ctx F) (S : St F) {r m : Nat} {x x' : URun F} (hx : S.u.runs[r]? = some x) (hm : x.mgr = some m)
    (hx' : (startRun C S r).u.runs[r]? = some x') :
    (startRun C S r).hist = if x'.phase.isFin && x.intro && x.active then .introEnd m r :: S.hist else S.hist := by
  unfold startRun at hx' ⊢
  simp only [UState.run?, hx] at hx' ⊢
  simp only [hx', Option.any_some, endEv, hm]
  cases x'.phase.isFin <;> simp

/-- **transition.fn.fresh**: after an intro of a manager has finished, the next request of a transition of the
    manager calls the transition function again, with the function reference and the parameters expression
    evaluated at that request. -/
theorem fn_fresh (hr : Reach C S) {post mid h : List Ev} {m r el : Nat} {d : UDir} {i : Bool}
    (e : S.hist = post ++ .request m el d i :: (mid ++ .introEnd m r :: h)) (hn : ∀ el' d' i', .request m el' d' i' ∉ mid)
    (ha : app d i = true) :
    ∃ post' c, post = post' ++ [.call m c] ∧ CallOk C (mid ++ .introEnd m r :: h) el d i c := by
  refine request_calls hr e ha ?_
  have hcall : ∀ c, .call m c ∉ mid := by
    intro c hm
    obtain ⟨p, q, hmid, e'⟩ := mem_split e hm
    obtain ⟨el', d', i', h', e2, _⟩ := call_requested hr e'
    cases q with
    | nil => cases e2
    | cons a q =>
      simp only [List.cons_append, List.cons.injEq] at e2
      exact hn el' d' i' (by rw [hmid, e2.1]; simp)
  clear e
  induction mid with
  | nil => simp [cfgOf]
  | cons ev mid ih =>
    have ih := ih (fun a b c h => hn a b c (List.mem_cons_of_mem _ h)) (fun c h => hcall c (List.mem_cons_of_mem _ h))
    cases ev with
    | call m' c =>
      simp only [List.cons_append, cfgOf]
      rw [ite_eq_right (fun e => hcall c (by rw [e]; exact List.mem_cons_self ..))]; exact ih
    | introEnd m' r => simp only [List.cons_append, cfgOf]; split <;> first | rfl | exact ih
    | request m' el d i => simp only [List.cons_append, cfgOf]; split <;> first | rfl | exact ih
    | _ => exact ih

/-! ## The configuration of a run -/

/-- The call that a run got its configuration from. -/
theorem run_call (hr : Reach C S) {r m cid : Nat} {i : Bool} (h : .run r m i cid ∈ S.hist) :
    ∃ c, .call m c ∈ S.hist ∧ c.cid = cid ∧ c.ret ≠ .throws := (reach_valid hr).run_call h

/-- A run plays the configuration that its transition function returned (sec-runtransition). -/
theorem run_plays (hr : Reach C S) {r m : Nat} {i : Bool} {c : Call} {k : Nat} {x : URun F} (h : .run r m i c.cid ∈ S.hist)
    (hc : .call m c ∈ S.hist) (hk : c.ret = .plain k) (hx : S.u.runs[r]? = some x) : x.cfg = k := by
  have I := (reach_rest hr).inv
  obtain ⟨m', cid', y, _, h2, _, _, _, h6⟩ := I.info r x hx
  obtain ⟨_, _, rfl⟩ := I.valid.run_unique h h2
  have hconf := I.confs m c hc
  rw [hk] at hconf
  rcases h6 (fun h => nomatch h) with ⟨c', g1, g2, _⟩ | ⟨a, b, g1, _⟩
  · rw [hconf] at g1; cases g1; exact g2
  · rw [hconf] at g1; cases g1

/-! ## transition.fn.deferred and transition.fn.deferred-each-run -/

/-- **transition.fn.deferred**: every call of a deferred configuration happens in a microtask of the flush that
    requested the transition: after the flush started to drain its queue (`drain`), when all its requests
    have been made, and before it ends. Its argument is the direction of the run, "in" for an intro and "out"
    for an outro, and the deferred configuration is the one that the transition function returned. -/
theorem fn_deferred (hr : Reach C S) {post h : List Ev} {r k : Nat} {i : Bool} (e : S.hist = post ++ .deferred r i k :: h) :
    .drain ∈ seg h ∧ (∀ ev ∈ sinceDrain h, (∀ m el d i, ev ≠ .request m el d i) ∧ (∀ r m i c, ev ≠ .run r m i c) ∧ ev ≠ .flushEnd) ∧
      ∃ m c a b, .run r m i c.cid ∈ seg h ∧ .call m c ∈ h ∧ c.ret = .deferred a b ∧ k = if i then a else b := by
  have hv := reach_valid hr
  rw [e] at hv
  obtain ⟨h1, h2, _, m, cid, a, b, h3, ⟨m', c, h4, h5, h6⟩, h7⟩ := hv.split.1
  refine ⟨h1, h2, m, ?_⟩
  obtain ⟨c', g1, g2, _⟩ := hv.split.2.2.run_call (seg_sub h3)
  have I := (reach_rest hr).inv
  have e1 := I.confs m c' (by rw [e]; simp [g1])
  have e2 := I.confs m' c (by rw [e]; simp [h4])
  rw [g2] at e1; rw [h5, e1] at e2
  have e3 : c'.ret = c.ret := Option.some.inj e2
  exact ⟨c', a, b, by rw [g2]; exact h3, g1, e3.trans h6, h7⟩

/-- The number of calls of the deferred configuration of a run counts the entries of the history. -/
theorem ndef_count (h : List Ev) (r : Nat) :
    ndef h r = h.countP (fun e => match e with | .deferred r' _ _ => r' == r | _ => false) := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e with
    | deferred r' i k =>
      simp only [ndef, List.countP_cons, beq_iff_eq]
      split <;> omega
    | _ => simp only [ndef, List.countP_cons, ih]; simp

theorem mem_of_ndef {h : List Ev} {r : Nat} (hn : ndef h r ≠ 0) : ∃ i k, .deferred r i k ∈ h := by
  induction h with
  | nil => exact absurd rfl hn
  | cons e h ih =>
    cases e with
    | deferred r' i k =>
      by_cases e : r' = r
      · subst e; exact ⟨i, k, List.mem_cons_self ..⟩
      · simp only [ndef, e, ↓reduceIte] at hn
        obtain ⟨i, k, h⟩ := ih hn; exact ⟨i, k, List.mem_cons_of_mem _ h⟩
    | _ => obtain ⟨i, k, h⟩ := ih hn; exact ⟨i, k, List.mem_cons_of_mem _ h⟩

/-- **transition.fn.deferred-each-run** and the last sentence of **transition.fn.deferred**: after every flush, the
    deferred configuration has been called exactly once for every run that has it, with the direction of that
    run, and the run plays the configuration that the call returned. The exception is a run that was aborted before
    the microtask (sec-runtransition step 2.b): then it was not called for that run. -/
theorem deferred_each_run (hr : Reach C S) {r m a b : Nat} {i : Bool} {c : Call} {x : URun F}
    (h : .run r m i c.cid ∈ S.hist) (hc : .call m c ∈ S.hist) (hk : c.ret = .deferred a b) (hx : S.u.runs[r]? = some x) :
    (ndef S.hist r = 1 ∧ .deferred r i (if i then a else b) ∈ S.hist ∧ x.cfg = if i then a else b) ∨
    (x.aborted = true ∧ ndef S.hist r = 0) := by
  have I := (reach_rest hr).inv
  obtain ⟨m', cid', y, _, h2, _, _, _, h6⟩ := I.info r x hx
  obtain ⟨_, hi, rfl⟩ := I.valid.run_unique h h2
  have hconf := I.confs m c hc
  rw [hk] at hconf
  rcases h6 (fun h => nomatch h) with ⟨c', g1, _⟩ | ⟨a', b', g1, g2 | ⟨g2, g3⟩ | g2⟩
  · rw [hconf] at g1; cases g1
  · cases g2.1
  · rw [hconf] at g1; cases g1
    rw [← hi] at g2
    refine .inl ⟨g3, ?_, g2⟩
    obtain ⟨i', k', hm⟩ := mem_of_ndef (h := S.hist) (r := r) (by rw [g3]; decide)
    obtain ⟨p, q, e⟩ := List.append_of_mem hm
    obtain ⟨_, _, m2, c2, a2, b2, f1, f2, f3, f4⟩ := fn_deferred hr e
    have f1' : .run r m2 i' c2.cid ∈ S.hist := by
      rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (seg_sub f1))
    have := I.confs m2 c2 (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ f2))
    obtain ⟨rfl, rfl, hcid⟩ := I.valid.run_unique h f1'
    rw [← hcid, hconf, f3] at this; cases this
    rw [← f4]; exact hm
  · exact .inr g2

/-- **transition.fn.deferred-each-run**, reversals: when a bidirectional transition with a deferred configuration is
    reversed, the transition function is not called again, and the deferred configuration is called for the new
    run with the new direction, unless that run was aborted before the microtask. -/
theorem deferred_reversed (hr : Reach C S) {post mid h : List Ev} {m r1 r2 cid a b : Nat} {i : Bool} {y : UMgr} {c : Call} {x : URun F}
    (hy : S.u.mgrs[m]? = some y) (hb : y.dir.isIn = true ∧ y.dir.isOut = true)
    (e : S.hist = post ++ .run r2 m (!i) cid :: (mid ++ .run r1 m i c.cid :: h))
    (hn : ∀ r' i' c, .run r' m i' c ∉ mid) (hf : i = true → .introEnd m r1 ∉ mid)
    (hc : .call m c ∈ S.hist) (hk : c.ret = .deferred a b) (hx : S.u.runs[r2]? = some x) :
    (∀ c', .call m c' ∉ mid) ∧
      ((ndef S.hist r2 = 1 ∧ .deferred r2 (!i) (if i then b else a) ∈ S.hist) ∨ x.aborted = true) := by
  obtain ⟨rfl, h2⟩ := fn_reuse hr hy hb e hn hf
  refine ⟨h2, ?_⟩
  rcases deferred_each_run hr (i := !i) (by rw [e]; simp) hc hk hx with ⟨h3, h4, _⟩ | h3
  · left; refine ⟨h3, ?_⟩; cases i <;> exact h4
  · exact .inr h3.1

/-! ## transition.config.defaults -/

/-- **transition.config.defaults**, the values: `undefined`, `null` and an object without any of the properties
    describe a transition without delay, duration, CSS and `tick` function, with the identity as easing. -/
theorem ofRaw_default {c : Option (Raw F)} (h : c = none ∨ c = some {}) :
    (Config.ofRaw c).delay = 0 ∧ (Config.ofRaw c).duration = 0 ∧ (Config.ofRaw c).css = false ∧ (Config.ofRaw c).tick = false ∧
    ∀ t, (Config.ofRaw c).easing t = t := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- A property that is there is used. -/
theorem ofRaw_given (c : Raw F) : (∀ d, c.delay = some d → (Config.ofRaw (some c)).delay = d) ∧
    (∀ d, c.duration = some d → (Config.ofRaw (some c)).duration = d) ∧ (∀ f, c.easing = some f → (Config.ofRaw (some c)).easing = f) ∧
    (Config.ofRaw (some c)).css = c.css ∧ (Config.ofRaw (some c)).tick = c.tick := by
  refine ⟨fun d h => ?_, fun d h => ?_, fun f h => ?_, rfl, rfl⟩ <;> simp [Config.ofRaw, h]

theorem abortOpt_run {u : UState F} {r : Nat} {x : URun F} (hx : u.runs[r]? = some x) (o : Option Nat) :
    ∃ x' : URun F, (MotionU.abortOpt u o).runs[r]? = some x' ∧ x'.phase = x.phase ∧ (x.styled = false → x'.styled = false) := by
  cases o with
  | none => exact ⟨x, hx, rfl, id⟩
  | some q =>
    by_cases e : q = r
    · subst e
      exact ⟨_, setRun_self u q _ hx, rfl, fun _ => rfl⟩
    · refine ⟨x, ?_, rfl, id⟩
      simp only [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify, e, ↓reduceIte, hx]; simp

/-- FinishRun of a run whose configuration has no `tick` function. -/
theorem finish_silent {C : UCtx F} {u : UState F} {r m : Nat} {x : URun F} (hx : u.runs[r]? = some x)
    (hc : (C.cfg x.cfg).tick = false) (hm : x.mgr = some m) (ha : x.active = true) (hs : x.styled = false) :
    (MotionU.finishRun C u r).now = u.now ∧
    (∃ x', (MotionU.finishRun C u r).runs[r]? = some x' ∧ x'.phase.isFin = true ∧ x'.styled = false) ∧
    (MotionU.finishRun C u r).log = u.log ++ [(x.el, u.now, .event (if x.intro then "introend" else "outroend"))] := by
  have h1 := setRun_self u r (fun x => { x with phase := .fin }) hx
  unfold MotionU.finishRun
  simp only [UState.run?, hx, hc, Bool.false_eq_true, ↓reduceIte, ha, Bool.not_true, hm]
  cases hi : x.intro with
  | true =>
    simp only [↓reduceIte]
    have h2 : ((u.setRun r (fun x => { x with phase := .fin })).addLog x.el (.event "introend")).runs[r]? = some { x with phase := .fin } := h1
    split
    · rename_i y _
      obtain ⟨x', a, b, c⟩ := abortOpt_run h2 y.introRun
      have hlog : (MotionU.abortOpt ((u.setRun r (fun x => { x with phase := .fin })).addLog x.el (.event "introend")) y.introRun).log =
          u.log ++ [(x.el, u.now, .event "introend")] := by cases y.introRun <;> rfl
      have hnow : (MotionU.abortOpt ((u.setRun r (fun x => { x with phase := .fin })).addLog x.el (.event "introend")) y.introRun).now =
          u.now := by cases y.introRun <;> rfl
      exact ⟨hnow, ⟨x', a, by rw [b]; rfl, c hs⟩, hlog⟩
    · exact ⟨rfl, ⟨{ x with phase := .fin }, h2, rfl, hs⟩, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : ∀ (v : UState F) p, (MotionU.decr v p).now = v.now ∧ (MotionU.decr v p).runs = v.runs ∧ (MotionU.decr v p).log = v.log := by
      intro v p; unfold MotionU.decr
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩
    split
    · rename_i p _
      obtain ⟨a, b, c⟩ := hd ((u.setRun r (fun x => { x with phase := .fin })).addLog x.el (.event "outroend")) p
      exact ⟨a, ⟨{ x with phase := .fin }, by rw [b]; exact h1, rfl, hs⟩, c⟩
    · exact ⟨rfl, ⟨{ x with phase := .fin }, h1, rfl, hs⟩, rfl⟩

/-- StartRun of a run whose configuration has no property. -/
theorem start_default {C : UCtx F} {u : UState F} {r m : Nat} {x : URun F} (hx : u.runs[r]? = some x)
    (hc : C.cfg x.cfg = Config.none) (hm : x.mgr = some m) (ha : x.active = true) (hcp : x.cp ≠ some r) :
    (MotionU.startRun C u r).now = u.now ∧
    (∃ x', (MotionU.startRun C u r).runs[r]? = some x' ∧ x'.phase.isFin = true ∧ x'.styled = false) ∧
    (MotionU.startRun C u r).log = u.log ++ [(x.el, u.now, .event (if x.intro then "introstart" else "outrostart")),
      (x.el, u.now, .event (if x.intro then "introend" else "outroend"))] := by
  have hdur : ∀ (target t1 s : F), (Motion.startTiming (Config.none : Config F) target t1 s).dur = 0 := by
    intro target t1 s; rw [Motion.startTiming_dur]; exact Semiring.zero_mul _
  unfold MotionU.startRun
  simp only [UState.run?, hx, hm, Option.isSome_some, ↓reduceIte, hc]
  generalize hu1 : ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
    (.event (if x.intro then "introstart" else "outrostart")) = u1
  have g1 : u1.now = u.now := by rw [← hu1]; rfl
  have g2 : u1.runs = u.runs := by rw [← hu1]; rfl
  have g3 : u1.log = u.log ++ [(x.el, u.now, .event (if x.intro then "introstart" else "outrostart"))] := by rw [← hu1]; rfl
  rw [ite_eq_left (hdur _ _ _)]
  have h2 : (MotionU.abortOpt u1 x.cp).runs[r]? = some x ∧ (MotionU.abortOpt u1 x.cp).now = u.now ∧ (MotionU.abortOpt u1 x.cp).log = u1.log := by
    cases hcp' : x.cp with
    | none => exact ⟨by rw [← hx, ← g2]; rfl, g1, rfl⟩
    | some q =>
      have hq : ¬ q = r := fun e => hcp (by rw [hcp', e])
      refine ⟨?_, g1, rfl⟩
      simp only [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify, hq, ↓reduceIte, g2, hx]; simp
  generalize MotionU.abortOpt u1 x.cp = u2 at h2
  obtain ⟨a1, a2, a3⟩ := h2
  have h3 := setRun_self u2 r (fun y => { y with styled := (Config.none : Config F).css && !y.intro }) a1
  obtain ⟨b1, b2, b3⟩ := finish_silent (C := C) (m := m) h3 (by show (C.cfg x.cfg).tick = false; rw [hc]; rfl) hm ha rfl
  refine ⟨b1.trans a2, b2, b3.trans ?_⟩
  show u2.log ++ [(x.el, u2.now, _)] = _
  rw [a3, g3, a2, List.append_assoc]; rfl

/-- **transition.config.defaults**, the run: when the configuration obtained is one of those, RunTransition
    starts and finishes the new run at once: at the same clock time, with the start and the end event of the
    transition as the only entries of the log (no `tick`), and without styles. -/
theorem default_finishes (C : Ctx F) (S : St F) {el m cid k : Nat} {i : Bool} {cp pend : Option Nat} {raw : Option (Raw F)}
    (hk : S.confs[cid]? = some (.plain k)) (hraw : C.raws[k]? = some raw) (hd : raw = none ∨ raw = some {})
    (hcp : ∀ c, cp = some c → c < S.u.runs.length) :
    let S' := runTransition C S el m i cid cp pend
    S'.u.now = S.u.now ∧ (∃ x, S'.u.runs[S.u.runs.length]? = some x ∧ x.phase.isFin = true ∧ x.styled = false) ∧
      S'.u.log = S.u.log ++ [(el, S.u.now, .event (if i then "introstart" else "outrostart")),
        (el, S.u.now, .event (if i then "introend" else "outroend"))] := by
  have hcfg : C.u.cfg k = Config.none := by
    have h1 : Config.ofRaw raw = Config.none := by rcases hd with rfl | rfl <;> rfl
    unfold UCtx.cfg Ctx.u
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hraw, Option.map_some, Option.getD_some, h1]
  have hnew : ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).u.runs[S.u.runs.length]? = _ := pushRun_new hcp
  have hnow : (pushRun S el m i cp pend).u.now = S.u.now := by unfold pushRun; cases cp <;> rfl
  have hlog : (pushRun S el m i cp pend).u.log = S.u.log := by unfold pushRun; cases cp <;> rfl
  unfold runTransition
  dsimp only
  have hgd : ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).confs.getD cid .throws = .plain k := by
    show S.confs.getD cid .throws = _
    rw [List.getD_eq_getElem?_getD, hk]; rfl
  rw [hgd]
  dsimp only
  unfold begin
  simp only [UState.run?, hnew, hcfg]
  rw [ite_eq_left (show (Config.none : Config F).immediate = true by simp [Config.immediate, Config.none])]
  have hx := setRun_self (pushRun S el m i cp pend).u S.u.runs.length
    (fun x => { x with cfg := k, phase := .wait ((pushRun S el m i cp pend).u.now + (Config.none : Config F).delay) }) hnew
  obtain ⟨h1, h2, h3⟩ := start_default (C := C.u) (m := m) hx hcfg rfl rfl (fun e => absurd (hcp _ e) (Nat.lt_irrefl _))
  unfold startRun
  simp only [UState.run?]
  rw [show ((pushRun S el m i cp pend).ev (.run S.u.runs.length m i cid)).u = (pushRun S el m i cp pend).u from rfl, hx]
  exact ⟨h1.trans hnow, h2, h3.trans (by
    show (pushRun S el m i cp pend).u.log ++ [(el, (pushRun S el m i cp pend).u.now, _), (el, (pushRun S el m i cp pend).u.now, _)] = _
    rw [hlog, hnow])⟩

/-- **transition.config.defaults**, a deferred configuration: when it returns one of those values, its microtask starts
    and finishes the run at once, in the same way. -/
theorem default_finishes_deferred (C : Ctx F) (S : St F) {t : Task} {x : URun F} {m : Nat} {raw : Option (Raw F)}
    (hx : S.u.runs[t.r]? = some x) (hm : x.mgr = some m) (ha : x.active = true) (hab : x.aborted = false)
    (hcp : x.cp ≠ some t.r) (hraw : C.raws[if x.intro then t.cIn else t.cOut]? = some raw) (hd : raw = none ∨ raw = some {}) :
    let S' := doTask C S t
    S'.u.now = S.u.now ∧ (∃ x', S'.u.runs[t.r]? = some x' ∧ x'.phase.isFin = true ∧ x'.styled = false) ∧
      S'.u.log = S.u.log ++ [(x.el, S.u.now, .event (if x.intro then "introstart" else "outrostart")),
        (x.el, S.u.now, .event (if x.intro then "introend" else "outroend"))] := by
  generalize hk : (if x.intro then t.cIn else t.cOut) = k at hraw
  have hcfg : C.u.cfg k = Config.none := by
    have h1 : Config.ofRaw raw = Config.none := by rcases hd with rfl | rfl <;> rfl
    unfold UCtx.cfg Ctx.u
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hraw, Option.map_some, Option.getD_some, h1]
  unfold doTask
  simp only [UState.run?, hx, hab, Bool.false_eq_true, ↓reduceIte, hk]
  unfold begin
  simp only [UState.run?, St.ev, hx, hcfg]
  rw [ite_eq_left (show (Config.none : Config F).immediate = true by simp [Config.immediate, Config.none])]
  have hx' := setRun_self S.u t.r (fun x => { x with cfg := k, phase := .wait (S.u.now + (Config.none : Config F).delay) }) hx
  have h := start_default (C := C.u) (m := m) hx' hcfg hm ha hcp
  unfold startRun
  simp only [UState.run?]
  rw [hx']
  exact h

end SvelteRender.Pkg13Transitions03
