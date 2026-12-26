/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: the requirements on ApplyAttachment.

  The theorems are about `run`: the page of a host element with any number of attach tags, after its
  mount and any sequence of operations, with or without an error boundary, for every oracle.

  * attach.call: `attach_call`, `attach_call_all`, `attach_call_throws`, `host_dom`;
  * attach.cleanup: `attach_cleanup`, `attach_cleanup_destroy`, `attach_cleanup_throws`,
    `attach_cleanup_throws_destroy`, `attach_cleanup_throws_boundary`, `attach_cleanup_remove`,
    `attach_result`;
  * attach.return.ignored: `attach_return_ignored`, `attach_result`;
  * attach.falsy: `attach_falsy`, `attach_falsy_no_error`, `attach_falsy_mount`, `attach_falsy_change`;
  * attach.not-callable: `attach_not_callable`, `attach_not_callable_mount`, `attach_not_callable_change`;
  * attach.same: `attach_same`;
  * attach.to-falsy: `attach_to_falsy`, `attach_change_exact`;
  * attach.multiple: `Pkg14ElementDirectives07Multiple.lean`, `attach_independent`;
  * attach.legacy: `Pkg14ElementDirectives07Legacy.lean`, `attach_legacy_change`.

  `Pkg14ElementDirectives07Change.lean` has the theorems on what one operation adds exactly.
-/
import SvelteRender.Pkg14ElementDirectives07Steps

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

variable {V H : Type} (O : JsOracle V H)

/-- What ECMA-262 says about the operations of the oracle, as far as ApplyAttachment depends on it:
    undefined is falsy (7.1.2), and IsStrictlyEqual (7.2.14) is symmetric and transitive and relates only
    values that are both truthy or both falsy. (It is not reflexive: NaN.) -/
structure Laws : Prop where
  undefined_falsy : O.toBoolean O.undefined = false
  strict_truthy : ∀ a b, O.isStrictlyEqual a b = true → O.toBoolean a = O.toBoolean b
  strict_symm : ∀ a b, O.isStrictlyEqual a b = true → O.isStrictlyEqual b a = true
  strict_trans : ∀ a b c, O.isStrictlyEqual a b = true → O.isStrictlyEqual b c = true → O.isStrictlyEqual a c = true

variable {O} {b : Bool} {T : Tmpl V} {el : V} {exprs : List Js} {sc : Scope V} {h : H} {i : Nat}

/-! ## Calls and cleanups in the events of an attach tag -/

/-- A list of evaluations of the attachment expression. -/
def Evals (l : List (Ev V)) : Prop := ∀ e ∈ l, ∃ v, e = .eval v

/-- `Runs O el s l s'`: the events `l` are possible for an attach tag whose returned function `s` has not
    been called, and `s'` is the one that has not been called after them:
    * a returned function is called with null as this value and without arguments;
    * the attachment is called with undefined as this value and « el », and only when no returned function
      is waiting to be called;
    * the function that the call returns, if it is callable, is waiting then. -/
inductive Runs (O : JsOracle V H) (el : V) : Option V → List (Ev V) → Option V → Prop
  | nil (s : Option V) : Runs O el s [] s
  | eval {s s' : Option V} {l : List (Ev V)} (v : V) (h : Runs O el s l s') : Runs O el s (.eval v :: l) s'
  | clean {s' : Option V} {l : List (Ev V)} (g : V) (h : Runs O el none l s') :
      Runs O el (some g) (.clean g O.null [] :: l) s'
  | call {s' : Option V} {l : List (Ev V)} (f : V) (h : Runs O el none l s') :
      Runs O el none (.call f O.undefined [el] :: l) s'
  | ret {s' : Option V} {l : List (Ev V)} (r : V) (k : Bool) (h : Runs O el (if k then some r else none) l s') :
      Runs O el none (.ret r k :: l) s'

theorem Runs.append {s m s' : Option V} {l l' : List (Ev V)} (h : Runs O el s l m) (h' : Runs O el m l' s') :
    Runs O el s (l ++ l') s' := by
  induction h with
  | nil => exact h'
  | eval v _ ih => exact .eval v (ih h')
  | clean g _ ih => exact .clean g (ih h')
  | call f _ ih => exact .call f (ih h')
  | ret r k _ ih => exact .ret r k (ih h')

theorem Runs.split {l l' : List (Ev V)} : ∀ {s s' : Option V}, Runs O el s (l ++ l') s' →
    ∃ m, Runs O el s l m ∧ Runs O el m l' s' := by
  induction l with
  | nil => exact fun h => ⟨_, .nil _, h⟩
  | cons e l ih =>
    intro s s' h
    cases h with
    | eval v h => obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .eval v h1, h2⟩
    | clean g h => obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .clean g h1, h2⟩
    | call f h => obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .call f h1, h2⟩
    | ret r k h => obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .ret r k h1, h2⟩

theorem Runs.det {s m : Option V} {l : List (Ev V)} (h : Runs O el s l m) : ∀ {m'}, Runs O el s l m' → m = m' := by
  induction h with
  | nil => intro m' h; cases h; rfl
  | eval v _ ih => intro m' h; cases h with | eval _ h => exact ih h
  | clean g _ ih => intro m' h; cases h with | clean _ h => exact ih h
  | call f _ ih => intro m' h; cases h with | call _ h => exact ih h
  | ret r k _ ih => intro m' h; cases h with | ret _ _ h => exact ih h

theorem runs_clean (g : Option V) : Runs O el g (cleanEvs O g) none := by
  cases g with
  | none => exact .nil _
  | some g => exact .clean g (.nil _)

/-- The next event after a returned function, other than an evaluation, is its call. -/
theorem Runs.open_next {y : List (Ev V)} : ∀ {g : V} {s' : Option V}, Runs O el (some g) y s' →
    (Evals y ∧ s' = some g) ∨ ∃ e y', Evals e ∧ y = e ++ .clean g O.null [] :: y' := by
  induction y with
  | nil => intro g s' h; cases h; exact .inl ⟨(fun e he => by cases he), rfl⟩
  | cons x y ih =>
    intro g s' h
    cases h with
    | eval v h =>
      rcases ih h with ⟨h1, h2⟩ | ⟨e, y', h1, h2⟩
      · refine .inl ⟨fun e he => ?_, h2⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨v, rfl⟩
        · exact h1 e he
      · refine .inr ⟨.eval v :: e, y', fun e' he => ?_, by rw [h2]; rfl⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨v, rfl⟩
        · exact h1 e' he
    | clean g h => exact .inr ⟨[], y, (fun e he => by cases he), rfl⟩

/-- Without a waiting function the next event other than an evaluation is not the call of one. -/
theorem Runs.closed_next {e y : List (Ev V)} {g t : V} {as : List V} : ∀ {s' : Option V}, Evals e →
    ¬ Runs O el none (e ++ .clean g t as :: y) s' := by
  induction e with
  | nil => intro s' _ h; cases h
  | cons x e ih =>
    intro s' he h
    obtain ⟨v, rfl⟩ := he x List.mem_cons_self
    cases h with
    | eval _ h => exact ih (fun e hm => he e (List.mem_cons_of_mem _ hm)) h

/-- A waiting function is the one that the last call returned. -/
theorem Runs.open_last {x : List (Ev V)} : ∀ {s : Option V} {g : V}, Runs O el s x (some g) →
    (s = some g ∧ Evals x) ∨ ∃ x' e, x = x' ++ .ret g true :: e ∧ Evals e := by
  induction x with
  | nil => intro s g h; cases h; exact .inl ⟨rfl, fun e he => by cases he⟩
  | cons z x ih =>
    intro s g h
    have wrap : ∀ {m : Option V}, Runs O el m x (some g) →
        (m = some g ∧ Evals x) ∨ ∃ x' e, z :: x = x' ++ .ret g true :: e ∧ Evals e := by
      intro m h
      rcases ih h with h | ⟨x', e, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨z :: x', e, by rw [h1]; rfl, h2⟩
    cases h with
    | eval v h =>
      rcases wrap h with ⟨h1, h2⟩ | h
      · refine .inl ⟨h1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨v, rfl⟩
        · exact h2 e he
      · exact .inr h
    | clean g' h =>
      rcases wrap h with ⟨h1, _⟩ | h
      · cases h1
      · exact .inr h
    | call f h =>
      rcases wrap h with ⟨h1, _⟩ | h
      · cases h1
      · exact .inr h
    | ret r k h =>
      rcases wrap h with ⟨h1, h2⟩ | h
      · cases k with
        | false => cases h1
        | true => cases h1; exact .inr ⟨[], x, rfl, h2⟩
      · exact .inr h

/-- In the whole life of a page the events of an attach tag are such a sequence, and the function that is
    waiting is the teardown of its effect. -/
theorem runs_rules : Rules O (H := H) el (fun L a => Runs O el none L a.cleanup?) where
  init _ := .nil _
  eval := by
    intro L a t hL ht
    refine hL.append ?_
    cases ht with
    | threw => exact .nil _
    | same h v _ => exact .eval v (.nil _)
    | failed h v g e _ _ => exact .eval v (runs_clean _)
    | changed h v _ =>
      refine .eval v ?_
      show Runs O el _ _ ((if O.toBoolean v then some (⟨v, none, true⟩ : Child V) else none).bind (·.cleanup))
      have : (if O.toBoolean v then some (⟨v, none, true⟩ : Child V) else none).bind (·.cleanup) = none := by
        split <;> rfl
      rw [this]; exact runs_clean _
  run := by
    intro L a t hL ht
    refine hL.append ?_
    have key : ∀ c, a.child = some c → Runs O el a.cleanup? (cleanEvs O c.cleanup) none := by
      intro c hc; unfold Att.cleanup?; rw [hc]; exact runs_clean _
    cases ht with
    | idle => exact .nil _
    | failed _ c _ _ hc _ => exact key c hc
    | notCallable _ c hc => exact key c hc
    | threw _ c _ hc => exact (key c hc).append (.call _ (.nil _))
    | called _ c r k hc => exact (key c hc).append (.call _ (.ret r k (.nil _)))
  tear := fun hL => hL.append (runs_clean _)
  drop := by
    intro L a hL
    have : a.drop.cleanup? = a.cleanup? := by unfold Att.drop Att.cleanup?; cases a.child <;> rfl
    show Runs O el none L a.drop.cleanup?
    rw [this]; exact hL

/-! ## attach.call -/

variable (O) in
/-- The mount gets to the call of the attachment of the tag at position `i`: the creation of the element
    has ended with the page `q`, and the flush gets to the tag with the page `p`: the attachments before
    it have run without an exception. -/
def ReachedAtMount (b : Bool) (T : Tmpl V) (el : V) (exprs : List Js) (sc : Scope V) (h : H) (i : Nat)
    (q p : Page V H) : Prop :=
  create O b T exprs sc h = (q, none) ∧ q.phase = .built ∧
    Reached O b el (fun _ => false) { q with phase := .shown } i p

theorem mount_flush {q : Page V H} (hc : create O b T exprs sc h = (q, none)) (hq : q.phase = .built) :
    mountPage O b T el exprs sc h = flush O b el (fun _ => false) { q with phase := .shown } := by
  unfold mountPage; simp only [hc, hq]

/-- The first run of the `block` effect of an attach tag, when it ends normally. -/
theorem evalTag_first (hl : Laws O) (hst : JsHost (HM V H) V H) (e : Js) (h0 : H)
    (hn : (evalTag O hst ⟨e, O.undefined, none⟩ h0).err = none) :
    ∃ v h1, (O.evaluate hst e : HM V H V) h0 = (.ok v, h1) ∧
      (evalTag O hst ⟨e, O.undefined, none⟩ h0).evs = [.eval v] ∧
      (evalTag O hst ⟨e, O.undefined, none⟩ h0).att.child =
        (if O.toBoolean v then some ⟨v, none, true⟩ else none) := by
  unfold evalTag at hn ⊢
  cases he : (O.evaluate hst e : HM V H V) h0 with
  | mk r h1 =>
    cases r with
    | error x => simp only [he] at hn; cases hn
    | ok v =>
      refine ⟨v, h1, rfl, ?_⟩
      simp only [he] at hn ⊢
      cases hs : O.isStrictlyEqual v O.undefined with
      | true =>
        simp only [ite_true]
        have : O.toBoolean v = false := (hl.strict_truthy _ _ hs).trans hl.undefined_falsy
        rw [this]; exact ⟨trivial, rfl⟩
      | false => exact ⟨rfl, rfl⟩

/-- When the creation of the element has ended: the element is complete (`D` is what `render` gives for it),
    and each attachment expression has been evaluated once, to `v`; nothing has been called, and a truthy
    value waits for the flush. -/
theorem create_tag (hl : Laws O) {q : Page V H} (hc : create O b T exprs sc h = (q, none)) (hq : q.phase = .built)
    {e : Js} (he : exprs[i]? = some e) :
    ∃ v h0 h1 D a, (O.evaluate (hostH sc) e : HM V H V) h0 = (.ok v, h1) ∧
      render T.prog (ctxOf O ⟨h, T.settled⟩) T.fuel sc [T.node] = .ok D ∧ Inst.viewL q.inst = D ∧
      proj i q.log = [⟨i, .eval v, false, D⟩] ∧ q.atts[i]? = some a ∧
      a.child = (if O.toBoolean v then some ⟨v, none, true⟩ else none) := by
  unfold create at hc
  cases hm : mount T.prog (ctxOf O ⟨h, T.settled⟩) 0 T.fuel [] sc [T.node] with
  | error x =>
    simp only [hm] at hc
    have := fail_phase (O := O) (b := b) (p := start O exprs sc h) (e := x) (by rw [hc])
    rw [hc, hq] at this; cases this
  | ok is =>
    simp only [hm] at hc
    have hf : Fine (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }) := by
      rw [hc]; exact ⟨rfl, by rw [hq]; intro h; cases h⟩
    have ha : ({ start O exprs sc h with inst := is } : Page V H).atts[i]? = some ⟨e, O.undefined, none⟩ := by
      show (exprs.map _)[i]? = _
      rw [List.getElem?_map, he]; rfl
    have h1 := pass_fine _ _ (all_nodup _) hf (mem_all ha) ha
    rw [ite_eq_left rfl] at h1
    obtain ⟨h0, h2, h3, h4⟩ := h1
    have hs := pass_same _ _ hf
    have h3 : (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1.atts[i]? = _ := h3
    have h4 : proj i (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1.log = _ := h4
    have hs : Same _ (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1 := hs
    rw [hc] at h3 h4 hs
    obtain ⟨v, h5, h6, h7, h8⟩ := evalTag_first hl (hostH sc) e h0 h2
    refine ⟨v, h0, h5, Inst.viewL is, _, h6, ?_, by rw [show q.inst = is from hs.2.1], ?_, h3, h8⟩
    · rw [← mount_view T.prog (ctxOf O ⟨h, T.settled⟩) 0 T.fuel [] sc [T.node], hm]; rfl
    · rw [h4]
      change _ ++ Page.mark _ i (evalTag O (hostH sc) ⟨e, O.undefined, none⟩ h0).evs = _
      rw [h7]; rfl

/-- **The host element that `render` gives**: the element with the attributes, `class:` and `style:`
    directives of its start tag (`attrsOf` computes them for the element data `d`) and its content. -/
theorem host_dom {C : RCtx V} {D : List (Tree V)} (hD : render T.prog C T.fuel sc [T.node] = .ok D) :
    ∃ sc' d kids, attrsOf C false sc' T.attrs = .ok d ∧ D = [.elem T.ns T.tag d kids] := by
  have bind_ok : ∀ {α β : Type} {x : R V α} {f : α → R V β} {b : β}, (x >>= f) = .ok b →
      ∃ a, x = .ok a ∧ f a = .ok b := by
    intro α β x f b h
    cases x with
    | error e => cases h
    | ok a => exact ⟨a, rfl, h⟩
  cases hn : T.fuel with
  | zero => rw [hn] at hD; cases hD
  | succ n =>
    rw [hn] at hD
    unfold render at hD
    obtain ⟨sc', _, h2⟩ := bind_ok hD
    unfold rList at h2
    obtain ⟨x, h3, h4⟩ := bind_ok h2
    unfold rList at h4
    unfold Tmpl.node rNode at h3
    obtain ⟨d, h5, h6⟩ := bind_ok h3
    obtain ⟨_, _, h7⟩ := bind_ok h6
    obtain ⟨kids, _, h8⟩ := bind_ok h7
    cases h8
    cases h4
    exact ⟨sc', d, kids, h5, rfl⟩

/-- An attachment that is called: the events and the results of the run of its effect. -/
theorem runTag_fresh (hst : JsHost (HM V H) V H) {a : Att V} {f : V} (ha : a.child = some ⟨f, none, true⟩) (h0 : H)
    (hc : O.isCallable h0 f = true) :
    (∃ tl, (runTag O hst el a h0).evs = .call f O.undefined [el] :: tl ∧ ∀ g t as, (.call g t as : Ev V) ∉ tl) ∧
    (∀ x, ((O.call hst f O.undefined [el] : HM V H V) h0).1 = .error x → (runTag O hst el a h0).err = some x) ∧
    (∀ r, ((O.call hst f O.undefined [el] : HM V H V) h0).1 = .ok r → (runTag O hst el a h0).err = none) := by
  unfold runTag
  simp only [ha, callClean, hc, ite_true]
  cases hk : (O.call hst f O.undefined [el] : HM V H V) h0 with
  | mk r h2 =>
    cases r with
    | error x =>
      exact ⟨⟨[], rfl, (fun _ _ _ h => by cases h)⟩, (fun _ h => by cases h; rfl), (fun _ h => by cases h)⟩
    | ok r =>
      refine ⟨⟨[.ret r (O.isCallable h2 r)], rfl, fun _ _ _ h => ?_⟩, (fun _ h => by cases h), fun _ _ => rfl⟩
      rcases List.mem_cons.mp h with h | h <;> cases h

/-- **attach.call**: when the mount gets to the attach tag at position `i`, its expression has been
    evaluated to a value `v` in the scope of the element. If `v` is truthy and callable, the events of the
    tag in the mount are this evaluation, before the element is in the document, and one call of `v` with
    undefined as this value and « el » as the arguments, when the element is in the document (`live`) with
    all its attributes, directives and content (`D`: `host_dom`). It is not called again in the mount. -/
theorem attach_call (hl : Laws O) {q p : Page V H} (hr : ReachedAtMount O b T el exprs sc h i q p) {e : Js}
    (he : exprs[i]? = some e) :
    ∃ v h0 h1 D, (O.evaluate (hostH sc) e : HM V H V) h0 = (.ok v, h1) ∧
      render T.prog (ctxOf O ⟨h, T.settled⟩) T.fuel sc [T.node] = .ok D ∧
      (O.toBoolean v = true → O.isCallable p.heap v = true →
        ∃ t, proj i (run O b T el exprs sc h []).1.log =
            ⟨i, .eval v, false, D⟩ :: ⟨i, .call v O.undefined [el], true, D⟩ :: t ∧
          ∀ x ∈ t, ∀ f t' as, x.ev ≠ .call f t' as) := by
  obtain ⟨hc, hq, hr⟩ := hr
  obtain ⟨v, h0, h1, D, a, h2, h3, h4, h5, h6, h7⟩ := create_tag hl hc hq he
  refine ⟨v, h0, h1, D, h2, h3, fun hv hk => ?_⟩
  rw [ite_eq_left hv] at h7
  obtain ⟨_, g2, g3, rest, g4, g5⟩ := flush_reached hr (a := a) h6 h7 rfl
  obtain ⟨⟨tl, k1, k2⟩, _, _⟩ := runTag_fresh (el := el) (hostH p.sc) h7 p.heap hk
  have hadd : proj i (p.add i (runTag O (hostH p.sc) el a p.heap)).log =
      ⟨i, .eval v, false, D⟩ :: ⟨i, .call v O.undefined [el], true, D⟩ ::
        tl.map (fun e => ⟨i, e, true, D⟩) := by
    rw [add_proj_same, g2, h5, g3.mark, k1]
    simp [Page.mark, h4]
  have hend : ∃ t, proj i (run O b T el exprs sc h []).1.log =
      proj i (p.add i (runTag O (hostH p.sc) el a p.heap)).log ++ t ∧ Late O t := by
    show ∃ t, proj i (mountPage O b T el exprs sc h).1.log = _ ∧ _
    rw [mount_flush hc hq, g5]
    split
    · obtain ⟨t, k3, k4⟩ := pass_late (O := O) (b := b) (f := fun hst => runTag O hst el)
        (sel := fun i a => a.child.any (fun c => c.due || (fun _ => false) i)) rest
        (p.add i (runTag O (hostH p.sc) el a p.heap)) g4
      exact ⟨t, k3, k4.1⟩
    · obtain ⟨t, k3, k4⟩ := fail_late (O := O) (b := b) (i := i) (p.add i (runTag O (hostH p.sc) el a p.heap)) _
      exact ⟨t, k3, k4.1⟩
  obtain ⟨t, k3, k4⟩ := hend
  refine ⟨tl.map (fun e => ⟨i, e, true, D⟩) ++ t, by rw [k3, hadd]; rfl, ?_⟩
  intro x hx f t' as hf
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact k2 f t' as (hf ▸ hy)
  · obtain ⟨_, g, hg⟩ := k4 x hx
    rw [hg] at hf; cases hf

/-- **attach.call, every attach tag**: when no exception ends the mount (none is thrown, and no boundary
    has removed the element), it gets to every attach tag of the element. -/
theorem attach_call_all (hn : (run O b T el exprs sc h []).2 = [none])
    (hs : (run O b T el exprs sc h []).1.phase = .shown) (hi : i < exprs.length) :
    ∃ q p, ReachedAtMount O b T el exprs sc h i q p := by
  have hn : (mountPage O b T el exprs sc h).2 = none := by simpa [run, steps] using hn
  have hs : (mountPage O b T el exprs sc h).1.phase = .shown := hs
  have hq1 : (create O b T exprs sc h).2 = none ∧ (create O b T exprs sc h).1.phase = .built := by
    unfold mountPage at hs
    dsimp only at hs
    split at hs
    · exact ⟨by assumption, by assumption⟩
    · cases hs
  have hc : create O b T exprs sc h = ((create O b T exprs sc h).1, none) := by rw [← hq1.1]
  have hf : Fine (flush O b el (fun _ => false) { (create O b T exprs sc h).1 with phase := .shown }) := by
    rw [← mount_flush hc hq1.2]; exact ⟨hn, shown_ne hs⟩
  have hlen : i < (create O b T exprs sc h).1.atts.length := by
    -- a property that is always kept, to know that the tag exists after the creation
    have ht : Rules O (H := H) el (fun _ _ => True) :=
      ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩
    have h0 : At (fun _ _ => True) i (start O exprs sc h) :=
      ⟨⟨exprs[i], O.undefined, none⟩, by simp [start, hi], trivial⟩
    have : At (fun _ _ => True) i (create O b T exprs sc h).1 := by
      unfold create
      split
      · exact fail_at ht b h0 _
      · exact evalAll_at ht b _ h0
    obtain ⟨a, ha, _⟩ := this
    exact (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨rest, h7, _⟩ := range_split hlen
  have hsplit := pass_split (O := O) (f := fun hst => runTag O hst el) (b := b)
    (sel := fun i a => a.child.any (fun c => c.due || (fun _ => false) i)) (List.range i) (i :: rest)
    { (create O b T exprs sc h).1 with phase := .shown } (by intro h; cases h)
  rw [← h7] at hsplit
  rcases hsplit with ⟨h8, _⟩ | ⟨h8, h9⟩
  · exact ⟨_, _, hc, hq1.2, hlen, rfl, (pass_same _ _ h8).2.2, by rw [← h8.1]⟩
  · have hf : Fine (pass O _ _ b (List.range (create O b T exprs sc h).1.atts.length) _) := hf
    rw [h9] at hf; exact absurd hf h8

/-! ## Exceptions -/

/-- What becomes of an exception `v` of an effect of an attach tag (sec-handleerror): without a boundary the
    operation throws it, the element stays, and there is no further event; with one, the element is
    removed, the tags that have a cleanup call it, the boundary handles `v` last, and the operation throws
    no exception of user code. -/
theorem fail_spec (p : Page V H) (v : V) :
    (fail O false p (.js v)).2 = some (.js v) ∧ (fail O false p (.js v)).1.log = p.log ∧
      (fail O false p (.js v)).1.phase = p.phase ∧ (fail O false p (.js v)).1.handled = p.handled ∧
    (fail O true p (.js v)).1.phase = .gone ∧ (∃ hs, (fail O true p (.js v)).1.handled = hs ++ [v]) ∧
      ∀ w, (fail O true p (.js v)).2 ≠ some (.js w) := by
  refine ⟨rfl, rfl, rfl, rfl, remove_phase true p, ⟨_, rfl⟩, ?_⟩
  have key : ∀ (is : List Nat) (p : Page V H) w, (tearAll O true is p).2 ≠ some (.js w) := by
    intro is
    induction is with
    | nil => intro p w h; cases h
    | cons j is ih =>
      intro p w h
      unfold tearAll at h
      split at h
      · exact ih _ w h
      · dsimp only at h
        split at h
        · exact ih _ w h
        · simp only [ite_true] at h; exact ih _ w h
        · rename_i hne _; cases h; exact hne w rfl
  intro w h
  have h : (remove O true p).2 = some (.js w) := h
  unfold remove at h
  split at h
  · cases h
  · exact key _ _ w h

/-- **attach.call, an exception of the attachment**: the attachment runs in a `user` effect of the flush, so
    what it throws is the exception of that effect: the later attach tags are not applied, and `fail_spec`
    says who gets the exception. -/
theorem attach_call_throws {rr : Nat → Bool} {q p : Page V H} (hr : Reached O b el rr q i p) {a : Att V}
    (ha : q.atts[i]? = some a) {f : V} (hc : a.child = some ⟨f, none, true⟩) (hk : O.isCallable p.heap f = true)
    {x : Err V} (hx : ((O.call (hostH p.sc) f O.undefined [el] : HM V H V) p.heap).1 = .error x) :
    ∃ p', proj i p'.log = proj i p.log ++ p.mark i [.call f O.undefined [el]] ∧ p'.phase = .shown ∧
      flush O b el rr q = fail O b p' x := by
  obtain ⟨_, _, _, rest, _, g⟩ := flush_reached hr ha hc rfl
  refine ⟨p.add i (runTag O (hostH p.sc) el a p.heap), ?_, hr.2.2.1, ?_⟩
  · rw [add_proj_same]
    congr 2
    unfold runTag
    simp only [hc, callClean, hk, ite_true]
    cases hq : (O.call (hostH p.sc) f O.undefined [el] : HM V H V) p.heap with
    | mk r h2 => rw [hq] at hx; cases hx; rfl
  · rw [g, (runTag_fresh (hostH p.sc) hc p.heap hk).2.1 x hx]

/-! ## attach.not-callable -/

/-- The effect of a value that is not callable throws a TypeError and calls nothing. -/
theorem runTag_not_callable (hst : JsHost (HM V H) V H) {a : Att V} {f : V}
    (ha : a.child = some ⟨f, none, true⟩) (h0 : H) (hc : O.isCallable h0 f = false) :
    (runTag O hst el a h0).evs = [] ∧ (runTag O hst el a h0).err = some (.js (O.intrinsic "TypeError")) := by
  unfold runTag
  simp only [ha, callClean, hc, Bool.false_eq_true, ite_false, and_self]

/-- **attach.not-callable**, in the flush of the mount or of a change: when the flush gets to an attach tag
    whose new value `f` (which is truthy: only those get an effect) is not callable, the `user` effect that
    applies it throws a TypeError without calling anything, and the TypeError goes to the boundary or out
    of the flush (`fail_spec`). -/
theorem attach_not_callable {rr : Nat → Bool} {q p : Page V H} (hr : Reached O b el rr q i p) {a : Att V}
    (ha : q.atts[i]? = some a) {f : V} (hc : a.child = some ⟨f, none, true⟩) (hk : O.isCallable p.heap f = false) :
    ∃ p', proj i p'.log = proj i q.log ∧ p'.phase = .shown ∧
      flush O b el rr q = fail O b p' (.js (O.intrinsic "TypeError")) := by
  obtain ⟨_, g1, _, rest, _, g⟩ := flush_reached hr ha hc rfl
  obtain ⟨h1, h2⟩ := runTag_not_callable (el := el) (hostH p.sc) hc p.heap hk
  refine ⟨p.add i (runTag O (hostH p.sc) el a p.heap), ?_, hr.2.2.1, by rw [g, h2]⟩
  rw [add_proj_same, h1, g1]; simp [Page.mark]

/-- **attach.not-callable**, on mount: when the expression of the tag at position `i` evaluates to a truthy
    value `v` that is not callable, `mount` throws a TypeError if there is no boundary, and otherwise the
    boundary handles it and removes the element; nothing has been called for the tag. -/
theorem attach_not_callable_mount (hl : Laws O) {q p : Page V H} (hr : ReachedAtMount O b T el exprs sc h i q p)
    {e : Js} (he : exprs[i]? = some e) :
    ∃ v h0 h1 D, (O.evaluate (hostH sc) e : HM V H V) h0 = (.ok v, h1) ∧
      (O.toBoolean v = true → O.isCallable p.heap v = false →
        let r := run O b T el exprs sc h []
        proj i r.1.log = [⟨i, .eval v, false, D⟩] ∧
        (b = false → r.2 = [some (.js (O.intrinsic "TypeError"))]) ∧
        (b = true → r.1.phase = .gone ∧ (∃ hs, r.1.handled = hs ++ [O.intrinsic "TypeError"]) ∧
          ∀ w, some (.js w) ∉ r.2)) := by
  obtain ⟨hc, hq, hr⟩ := hr
  obtain ⟨v, h0, h1, D, a, h2, _, h4, h5, h6, h7⟩ := create_tag hl hc hq he
  refine ⟨v, h0, h1, D, h2, fun hv hk => ?_⟩
  rw [ite_eq_left hv] at h7
  have hrun : run O b T el exprs sc h [] =
      ((flush O b el (fun _ => false) { q with phase := .shown }).1,
        [(flush O b el (fun _ => false) { q with phase := .shown }).2]) := by
    unfold run; rw [mount_flush hc hq]; rfl
  obtain ⟨g0, g1, g2, rest, g3, g⟩ := flush_reached hr (a := a) h6 h7 rfl
  obtain ⟨k1, k2⟩ := runTag_not_callable (el := el) (hostH p.sc) h7 p.heap hk
  rw [k2] at g
  dsimp only at g
  have hlog : proj i (p.add i (runTag O (hostH p.sc) el a p.heap)).log = [⟨i, .eval v, false, D⟩] := by
    rw [add_proj_same, k1, g1]; simpa [Page.mark] using h5
  obtain ⟨f1, f2, _, _, f3, f4, f5⟩ :=
    fail_spec (O := O) (p.add i (runTag O (hostH p.sc) el a p.heap)) (O.intrinsic "TypeError")
  dsimp only
  rw [hrun, g]
  cases b with
  | false => exact ⟨by rw [f2]; exact hlog, fun _ => by rw [f1], fun h => by cases h⟩
  | true =>
    refine ⟨?_, (fun h => by cases h), fun _ => ⟨f3, f4, fun w hw => f5 w (List.mem_singleton.mp hw).symm⟩⟩
    -- the destruction by the boundary finds no cleanup of this tag
    have hatt : (p.add i (runTag O (hostH p.sc) el a p.heap)).atts[i]? =
        some { a with child := some ⟨v, none, false⟩ } := by
      rw [add_atts_same g0]
      unfold runTag
      simp only [h7, callClean, hk, Bool.false_eq_true, ite_false]
    have quiet : ∀ (is : List Nat) (p : Page V H), is.Nodup → (∀ a, p.atts[i]? = some a → a.cleanup? = none) →
        proj i (tearAll O true is p).1.log = proj i p.log := by
      intro is
      induction is with
      | nil => intro p _ _; rfl
      | cons j is ih =>
        intro p hn hp
        obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
        by_cases hji : j = i
        · subst hji
          have ev : ∀ a, p.atts[j]? = some a →
              proj j (p.add j (tearTag O (hostH p.sc) a p.heap)).log = proj j p.log := by
            intro a ha
            rw [add_proj_same]
            show _ ++ p.mark j (callClean O (hostH p.sc) a.cleanup? p.heap).2.1 = _
            rw [hp a ha]; simp [callClean, Page.mark]
          rcases tearAll_cons (O := O) true j is p with ⟨_, h⟩ | ⟨a, ha, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
          · exact (tearAll_other true is p hn1).2
          · exact (tearAll_other (O := O) true is
              { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs } hn1).2.trans (ev a ha)
          · exact ev a ha
        · rcases tearAll_cons (O := O) true j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
          · exact ih p hn2 hp
          · exact (ih { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs } hn2
              (fun a' ha' => hp a' ((add_atts_other hji _).symm.trans ha'))).trans (add_proj_other hji _)
          · exact add_proj_other hji _
    show proj i (remove O true (p.add i (runTag O (hostH p.sc) el a p.heap))).1.log = _
    unfold remove
    split
    · exact hlog
    · exact (quiet _ { p.add i (runTag O (hostH p.sc) el a p.heap) with phase := .gone } (all_nodup _)
        (fun a' ha' => by rw [show (p.add i (runTag O (hostH p.sc) el a p.heap)).atts[i]? = some a' from ha'] at hatt
                          cases hatt; rfl)).trans hlog

end SvelteRender.Pkg14ElementDirectives07
