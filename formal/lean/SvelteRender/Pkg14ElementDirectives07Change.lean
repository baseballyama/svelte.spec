/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: what one operation on a page adds to
  the events of an attach tag, exactly, for every oracle and in both modes.

  * `attach_change_exact`: a flush without an exception, with what happens for a new, the same and a falsy
    value (attach.to-falsy, attach.same, attach.legacy); `attach_legacy_change` is the same for an
    assignment in a component of either mode;
  * `attach_not_callable_change`: a change to a truthy value that is not callable (attach.not-callable);
  * `attach_independent`: a flush in which nothing changes that the tag reads (attach.multiple);
  * `attach_falsy_mount`, `attach_falsy_change`: falsy values cause no exception (attach.falsy);
  * `attach_cleanup_remove`: the cleanups of a removal that an exception ends (attach.cleanup).
-/
import SvelteRender.Pkg14ElementDirectives07Legacy

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

variable {V H : Type} {O : JsOracle V H} {b : Bool} {T : Tmpl V} {el : V} {exprs : List Js} {sc : Scope V}
  {h : H} {i : Nat}

/-! ## A change without an exception -/

/-- A run of the `block` effect that throws nothing. -/
theorem evalTag_ok (hst : JsHost (HM V H) V H) (a : Att V) (h0 : H) (hn : (evalTag O hst a h0).err = none) :
    ∃ v h1, (O.evaluate hst a.expr : HM V H V) h0 = (.ok v, h1) ∧
      (O.isStrictlyEqual v a.cur = true → (evalTag O hst a h0).evs = [.eval v] ∧ (evalTag O hst a h0).att = a) ∧
      (O.isStrictlyEqual v a.cur = false →
        (evalTag O hst a h0).evs = .eval v :: cleanEvs O a.cleanup? ∧
          (evalTag O hst a h0).att.child = if O.toBoolean v then some ⟨v, none, true⟩ else none) := by
  unfold evalTag at hn ⊢
  cases he : (O.evaluate hst a.expr : HM V H V) h0 with
  | mk r h1 =>
    cases r with
    | error x => simp only [he] at hn; cases hn
    | ok v =>
      refine ⟨v, h1, rfl, ?_⟩
      simp only [he] at hn ⊢
      cases hs : O.isStrictlyEqual v a.cur with
      | true => simp
      | false =>
        simp only [hs, Bool.false_eq_true, ite_false] at hn ⊢
        refine ⟨fun h => h.elim, fun _ => ?_⟩
        rw [← callClean_evs O hst a.cleanup? h1]
        split at hn
        · cases hn
        · exact ⟨rfl, rfl⟩

/-- A run of the `user` effect that throws nothing: the cleanup and one call. -/
theorem runTag_ok (hst : JsHost (HM V H) V H) (a : Att V) (h0 : H) {c : Child V} (hc : a.child = some c)
    (hn : (runTag O hst el a h0).err = none) :
    ∃ r k, (runTag O hst el a h0).evs = cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el], .ret r k] := by
  have hs := runTag_spec O hst el a h0
  revert hn
  generalize runTag O hst el a h0 = t at hs
  intro hn
  cases hs with
  | idle _ h => rw [hc] at h; cases h
  | failed => cases hn
  | notCallable => cases hn
  | threw => cases hn
  | called _ c' r k h => rw [hc] at h; cases h; exact ⟨r, k, rfl⟩

/-- A change that throws nothing and leaves the element in the document has updated the element, and its
    `block` effects and its `user` effects have ended without a failure. -/
theorem change_fine {p : Page V H} (hs : p.phase = .shown) {sc' : Scope V} {re rr : Nat → Bool}
    (hn : (step O b T el p (.change sc' re rr)).2 = none) (hg : (step O b T el p (.change sc' re rr)).1.phase = .shown) :
    ∃ is, update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc' [T.node] p.inst = .ok is ∧
      Fine (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }) ∧
      Fine (flush O b el rr (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }).1) ∧
      step O b T el p (.change sc' re rr) =
        flush O b el rr (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }).1 := by
  cases hu : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc' [T.node] p.inst with
  | error x =>
    have heq : step O b T el p (.change sc' re rr) = fail O b { p with sc := sc', gen := p.gen + 1 } x := by
      unfold step; simp only [hs, ite_true, hu]
    rw [heq] at hn hg
    exact absurd ⟨hn, shown_ne hg⟩ fail_not_fine
  | ok is =>
    by_cases hf : Fine (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is })
    · have hq := change_flush (el := el) (rr := rr) hs hu hf
      exact ⟨is, rfl, hf, by rw [← hq]; exact ⟨hn, shown_ne hg⟩, hq⟩
    · rw [change_failed hs hu hf] at hn hg
      exact absurd ⟨hn, shown_ne hg⟩ hf

/-- **One flush of a page, for one attach tag** (`a` is its state before), when no exception is thrown and
    the element stays in the document. The entries that the flush adds are the events `l1` of the `block`
    effect and then those of the `user` effect, `l2`, all on the updated element in the document:
    * the expression is evaluated once, in the new scope, if a signal that it read has changed (`re i`),
      and not at all otherwise;
    * a value strictly equal to the previous one does nothing more; another one is followed by the cleanup of
      the previous attachment, and if it is truthy it is called once, with undefined as this value and
      « el », after that; a falsy one is not called, and neither is anything else;
    * without a new value, the attachment is called again, after its cleanup, exactly if a signal that it
      read has changed (`rr i`). -/
theorem attach_change_exact {p : Page V H} (hs : p.phase = .shown) (hset : Settled p) {a : Att V}
    (ha : p.atts[i]? = some a) {sc' : Scope V} {re rr : Nat → Bool}
    (hn : (step O b T el p (.change sc' re rr)).2 = none)
    (hg : (step O b T el p (.change sc' re rr)).1.phase = .shown) :
    ∃ l1 l2, proj i (step O b T el p (.change sc' re rr)).1.log =
        proj i p.log ++ (step O b T el p (.change sc' re rr)).1.mark i (l1 ++ l2) ∧
      let again := (∀ c, a.child = some c → rr i = true →
          ∃ r k, l2 = cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el], .ret r k]) ∧
        ((a.child = none ∨ rr i = false) → l2 = [])
      (re i = false → l1 = [] ∧ again) ∧
      (re i = true → ∃ v h0 h1, (O.evaluate (hostH sc') a.expr : HM V H V) h0 = (.ok v, h1) ∧
        (O.isStrictlyEqual v a.cur = true → l1 = [.eval v] ∧ again) ∧
        (O.isStrictlyEqual v a.cur = false → l1 = .eval v :: cleanEvs O a.cleanup? ∧
          (O.toBoolean v = true → ∃ r k, l2 = [.call v O.undefined [el], .ret r k]) ∧
          (O.toBoolean v = false → l2 = []))) := by
  obtain ⟨is, _, hf1, hf2, hq⟩ := change_fine hs hn hg
  rw [hq] at hg ⊢
  generalize hp1 : ({ p with sc := sc', gen := p.gen + 1, inst := is } : Page V H) = p1 at *
  have ha1 : p1.atts[i]? = some a := by rw [← hp1]; exact ha
  have hl1 : p1.log = p.log := by rw [← hp1]
  have hsc : p1.sc = sc' := by rw [← hp1]
  have s1 := pass_same _ _ hf1
  have s2 := pass_same _ _ hf2
  have m1 : ∀ l, (flush O b el rr (evalAll O b re p1).1).1.mark i l = p1.mark i l :=
    fun l => (s2.mark i l).trans (s1.mark i l)
  have m2 : ∀ l, (evalAll O b re p1).1.mark i l = p1.mark i l := fun l => s1.mark i l
  -- the `user` effect of the tag, whose state is `a1` after the `block` effects
  have user : ∀ a1, (evalAll O b re p1).1.atts[i]? = some a1 →
      ∃ l2, proj i (flush O b el rr (evalAll O b re p1).1).1.log =
          proj i (evalAll O b re p1).1.log ++ p1.mark i l2 ∧
        (∀ c, a1.child = some c → (c.due || rr i) = true →
          ∃ r k, l2 = cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el], .ret r k]) ∧
        ((∀ c, a1.child = some c → (c.due || rr i) = false) → l2 = []) := by
    intro a1 h1
    have h2 := pass_fine _ _ (all_nodup _) hf2 (mem_all h1) h1
    split at h2
    · rename_i hsel
      obtain ⟨h0, herr, _, h3⟩ := h2
      refine ⟨_, h3.trans (by rw [m2]), fun c hc _ => runTag_ok _ a1 h0 hc herr, fun hno => ?_⟩
      cases hc : a1.child with
      | none => rw [hc] at hsel; cases hsel
      | some c =>
        rw [hc] at hsel
        have hsel : (c.due || rr i) = true := hsel
        rw [hno c hc] at hsel; cases hsel
    · rename_i hsel
      refine ⟨[], h2.2.trans (by simp [Page.mark]), fun c hc hd => ?_, fun _ => rfl⟩
      exact absurd (by rw [hc]; exact hd) hsel
  -- without a new value, only a change of what the attachment read runs the effect
  have still : ∀ l2 : List (Ev V), (∀ c, a.child = some c → (c.due || rr i) = true →
        ∃ r k, l2 = cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el], .ret r k]) →
      ((∀ c, a.child = some c → (c.due || rr i) = false) → l2 = []) →
      (∀ c, a.child = some c → rr i = true →
          ∃ r k, l2 = cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el], .ret r k]) ∧
        ((a.child = none ∨ rr i = false) → l2 = []) := by
    intro l2 h1 h2
    refine ⟨fun c hc hr => h1 c hc (by rw [hr, Bool.or_true]), fun h => h2 (fun c hc => ?_)⟩
    rcases h with h | h
    · rw [hc] at h; cases h
    · rw [hset i a c ha hc, h]; rfl
  have h1 := pass_fine _ _ (all_nodup p1) hf1 (mem_all ha1) ha1
  split at h1
  · rename_i hre
    have hre : re i = true := hre
    obtain ⟨h0, herr, h2, h3⟩ := h1
    obtain ⟨v, h1, he, hsame, hnew⟩ := evalTag_ok (hostH p1.sc) a h0 herr
    obtain ⟨l2, g1, g2, g3⟩ := user _ h2
    refine ⟨(evalTag O (hostH p1.sc) a h0).evs, l2, ?_, fun hno => ?_, fun _ => ⟨v, h0, h1, hsc ▸ he, ?_, ?_⟩⟩
    · rw [m1, g1, show proj i (evalAll O b re p1).1.log = _ from h3, hl1]
      simp [Page.mark]
    · rw [hre] at hno; cases hno
    · intro hv
      obtain ⟨k1, k2⟩ := hsame hv
      rw [k2] at g2 g3
      exact ⟨k1, still l2 g2 g3⟩
    · intro hv
      obtain ⟨k1, k2⟩ := hnew hv
      refine ⟨k1, fun ht => ?_, fun ht => ?_⟩
      · rw [ht] at k2
        exact g2 _ k2 rfl
      · rw [ht] at k2
        exact g3 (fun c hc => by rw [k2] at hc; cases hc)
  · rename_i hre
    obtain ⟨l2, g1, g2, g3⟩ := user a h1.1
    refine ⟨[], l2, ?_, fun _ => ⟨rfl, still l2 g2 g3⟩, fun h => absurd h hre⟩
    rw [m1, g1, show proj i (evalAll O b re p1).1.log = _ from h1.2, hl1]; rfl

/-! ## The expression of an attach tag never changes -/

/-- The attach tags have the expressions of the start tag, in its order. -/
def Exprs (exprs : List Js) (p : Page V H) : Prop := p.atts.map (·.expr) = exprs

theorem add_exprs {p : Page V H} (hp : Exprs exprs p) {j : Nat} {a : Att V} (ha : p.atts[j]? = some a) {o : TR V H}
    (ho : o.att.expr = a.expr) : Exprs exprs (p.add j o) := by
  show (p.atts.set j o.att).map (·.expr) = exprs
  rw [List.map_set, ho, ← hp]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set]
  split
  · rename_i hk; subst hk
    have hl := (List.getElem?_eq_some_iff.mp ha).1
    have he : p.atts[j] = a := (List.getElem?_eq_some_iff.mp ha).2
    simp [hl, he]
  · rfl

theorem tearAll_exprs (live : Bool) : ∀ (is : List Nat) (p : Page V H), Exprs exprs p →
    Exprs exprs (tearAll O live is p).1
  | [], _, h => h
  | j :: is, p, hp => by
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, ha, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_exprs live is p hp
    · exact tearAll_exprs live is { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs }
        (add_exprs hp ha rfl)
    · exact add_exprs hp ha rfl

theorem remove_exprs (live : Bool) {p : Page V H} (hp : Exprs exprs p) : Exprs exprs (remove O live p).1 := by
  unfold remove; split
  · exact hp
  · exact tearAll_exprs live _ { p with phase := .gone } hp

theorem fail_exprs {p : Page V H} (hp : Exprs exprs p) (e : Err V) : Exprs exprs (fail O b p e).1 := by
  rcases fail_cases (O := O) b p e with ⟨hs, h⟩ | h <;> rw [h]
  · exact remove_exprs (O := O) true hp
  · show (p.atts.map Att.drop).map (·.expr) = exprs
    rw [List.map_map, ← hp]; rfl

theorem runTag_expr (hst : JsHost (HM V H) V H) (a : Att V) (h0 : H) : (runTag O hst el a h0).att.expr = a.expr := by
  have hs := runTag_spec O hst el a h0
  generalize runTag O hst el a h0 = t at hs
  cases hs <;> rfl

theorem evalTag_expr (hst : JsHost (HM V H) V H) (a : Att V) (h0 : H) : (evalTag O hst a h0).att.expr = a.expr := by
  have hs := evalTag_spec O hst a h0
  generalize evalTag O hst a h0 = t at hs
  cases hs <;> rfl

theorem pass_exprs {f : JsHost (HM V H) V H → Att V → H → TR V H} (hf : ∀ hst a h, (f hst a h).att.expr = a.expr)
    {sel : Nat → Att V → Bool} : ∀ (is : List Nat) (p : Page V H), Exprs exprs p →
    Exprs exprs (pass O f sel b is p).1
  | [], _, h => h
  | j :: is, p, hp => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, ha, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h]
    · exact pass_exprs hf is p hp
    · exact pass_exprs hf is p hp
    · exact pass_exprs hf is _ (add_exprs hp ha (hf _ _ _))
    · exact fail_exprs (add_exprs hp ha (hf _ _ _)) _

theorem step_exprs {p : Page V H} (hp : Exprs exprs p) (o : Op V) : Exprs exprs (step O b T el p o).1 := by
  cases o with
  | remove => exact remove_exprs b hp
  | unmount => exact remove_exprs false hp
  | change sc re rr =>
    have h0 : ∀ is, Exprs exprs ({ p with sc := sc, gen := p.gen + 1, inst := is } : Page V H) := fun _ => hp
    unfold step
    dsimp only
    split
    · split
      · exact fail_exprs (p := { p with sc := sc, gen := p.gen + 1 }) hp _
      · split
        · exact pass_exprs (fun hst a h => runTag_expr hst a h) _ _ (pass_exprs (fun hst a h => evalTag_expr hst a h) _ _ (h0 _))
        · exact pass_exprs (fun hst a h => evalTag_expr hst a h) _ _ (h0 _)
    · exact hp

theorem run_exprs (ops : List (Op V)) : Exprs exprs (run O b T el exprs sc h ops).1 := by
  have h0 : ∀ is, Exprs exprs ({ start O exprs sc h with inst := is } : Page V H) := by
    intro is
    show (exprs.map _).map _ = exprs
    rw [List.map_map]; exact List.map_id _
  have h1 : Exprs exprs (create O b T exprs sc h).1 := by
    unfold create
    split
    · exact fail_exprs (h0 []) _
    · exact pass_exprs (fun hst a h => evalTag_expr hst a h) _ _ (h0 _)
  have h2 : Exprs exprs (mountPage O b T el exprs sc h).1 := by
    unfold mountPage
    dsimp only
    split
    · exact pass_exprs (fun hst a h => runTag_expr hst a h) _ { (create O b T exprs sc h).1 with phase := .shown } h1
    · exact h1
  have h3 : ∀ (ops : List (Op V)) (p : Page V H), Exprs exprs p → Exprs exprs (steps O b T el p ops).1 := by
    intro ops
    induction ops with
    | nil => exact fun _ hp => hp
    | cons o os ih => exact fun p hp => ih _ (step_exprs hp o)
  exact h3 ops _ h2

theorem run_expr {e : Js} (he : exprs[i]? = some e) (ops : List (Op V)) {a : Att V}
    (ha : (run O b T el exprs sc h ops).1.atts[i]? = some a) : a.expr = e := by
  have h1 : (run O b T el exprs sc h ops).1.atts.map (·.expr) = exprs := run_exprs ops
  have h2 : ((run O b T el exprs sc h ops).1.atts.map (·.expr))[i]? = some a.expr := by
    rw [List.getElem?_map, ha]; rfl
  rw [h1, he] at h2; cases h2; rfl

/-- **attach.legacy, a change**: in a component of either mode (`m`), let an assignment notify a variable
    that the expression of the tag at position `i` reads, throw nothing, and leave the element in the document. Then the
    expression is evaluated once, to a value `v`. When `v` is not strictly equal to the value of the last
    evaluation, the events of the tag are this evaluation, the cleanup of the previous attachment (the
    function that waits, `Runs`), and, exactly if `v` is truthy, one call of `v` with undefined as this
    value and « el »; when it is, and the assignment notifies no variable that the attachment read, the
    evaluation is the only event. All of them happen while the updated element is in the document. -/
theorem attach_legacy_change (hl : Laws O) (m : Mode) (D : Deps V) (acts : List (Act V)) (hi : i < exprs.length)
    (sets : List (String × V)) {e : Js} (hx : exprs[i]? = some e) {n : String} (hd : n ∈ D.expr e)
    (hc : n ∈ changed O m (runWrites O m D b T el exprs sc h acts).1.sc sets) :
    let r := runWrites O m D b T el exprs sc h acts
    let r' := runWrites O m D b T el exprs sc h (acts ++ [.write sets])
    r.1.phase = .shown → r'.1.phase = .shown → r'.2.getLast? = some none →
    ∃ v h0 h1 l2 g, (O.evaluate (hostH (assign r.1.sc sets)) e : HM V H V) h0 = (.ok v, h1) ∧
      Runs O el none (evsOf i r.1.log) g ∧
      (O.isStrictlyEqual v (lastEval O (evsOf i r.1.log)) = false →
        proj i r'.1.log = proj i r.1.log ++ r'.1.mark i (.eval v :: cleanEvs O g ++ l2) ∧
        (O.toBoolean v = true → ∃ x k, l2 = [.call v O.undefined [el], .ret x k]) ∧
        (O.toBoolean v = false → l2 = [])) ∧
      (O.isStrictlyEqual v (lastEval O (evsOf i r.1.log)) = true →
        (∀ a c, r.1.atts[i]? = some a → a.child = some c → ∀ n ∈ D.fn c.fn, n ∉ changed O m r.1.sc sets) →
        proj i r'.1.log = proj i r.1.log ++ r'.1.mark i [.eval v]) := by
  dsimp only
  intro hs hs' hn
  obtain ⟨a, ha, hk⟩ := run_at (known_rules (el := el) hl) b T hi sc h (opsOf O m D b T el (mountPage O b T el exprs sc h).1 acts)
  have hae : a.expr = e := run_expr hx _ ha
  have hset := run_settled T exprs sc h (opsOf O m D b T el (mountPage O b T el exprs sc h).1 acts) (b := b) (el := el)
    (O := O) (shown_ne hs)
  rw [runWrites_snoc] at hs' hn ⊢
  have hn : (step O b T el (runWrites O m D b T el exprs sc h acts).1
      (opOf O m D (runWrites O m D b T el exprs sc h acts).1 (.write sets))).2 = none := by
    simpa using hn
  have ha : (runWrites O m D b T el exprs sc h acts).1.atts[i]? = some a := ha
  have hk : Known O el (evsOf i (runWrites O m D b T el exprs sc h acts).1.log) a := hk
  have hset : Settled (runWrites O m D b T el exprs sc h acts).1 := hset
  generalize runWrites O m D b T el exprs sc h acts = r at *
  obtain ⟨l1, l2, g1, _, g2⟩ := attach_change_exact hs hset ha hn hs'
  have hre : (r.1.atts[i]?.any (fun a => (D.expr a.expr).any (changed O m r.1.sc sets).contains)) = true := by
    rw [ha]
    show (D.expr a.expr).any _ = true
    rw [hae]
    exact List.any_eq_true.mpr ⟨n, hd, List.contains_iff_mem.mpr hc⟩
  obtain ⟨v, h0, h1, k1, k2, k3⟩ := g2 hre
  refine ⟨v, h0, h1, l2, a.cleanup?, hae ▸ k1, hk.runs, fun hv => ?_, fun hv hdep => ?_⟩
  · rw [← hk.cur] at hv
    obtain ⟨j1, j2, j3⟩ := k3 hv
    exact ⟨by rw [← j1]; exact g1, j2, j3⟩
  · rw [← hk.cur] at hv
    obtain ⟨j1, _, j2⟩ := k2 hv
    have : l2 = [] := by
      cases hch : a.child with
      | none => exact j2 (.inl hch)
      | some c =>
        refine j2 (.inr ?_)
        show (r.1.atts[i]?.any (fun a => a.child.any (fun c => (D.fn c.fn).any (changed O m r.1.sc sets).contains))) = false
        rw [ha]
        show a.child.any _ = false
        rw [hch]
        show (D.fn c.fn).any _ = false
        rw [List.any_eq_false]
        exact fun n hn hc' => hdep a c ha hch n hn (List.contains_iff_mem.mp hc')
    rw [j1, this] at g1; exact g1

/-! ## attach.not-callable, in a change -/

/-- **attach.not-callable**, in a change: the element is updated (`hu`) and the `block` effects end without
    an exception (`hf`). When the expression of the tag evaluates to a truthy value `v` that is not
    callable and not the previous one, the cleanup of the previous attachment is called, and when the flush gets
    to the tag it throws a TypeError without calling anything: out of the flush without a boundary, and
    otherwise the boundary handles it and removes the element. -/
theorem attach_not_callable_change {p p1 : Page V H} (hs : p.phase = .shown) {a : Att V} (ha : p.atts[i]? = some a)
    {sc' : Scope V} {re rr : Nat → Bool} (hre : re i = true) {is : List (Inst V)}
    (hu : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc' [T.node] p.inst = .ok is)
    (hf : Fine (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }))
    (hr : Reached O b el rr (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }).1 i p1) :
    ∃ v h0 h1, (O.evaluate (hostH sc') a.expr : HM V H V) h0 = (.ok v, h1) ∧
      (O.isStrictlyEqual v a.cur = false → O.toBoolean v = true → O.isCallable p1.heap v = false →
        let r := step O b T el p (.change sc' re rr)
        ∃ p2, proj i p2.log = proj i p.log ++
            (.eval v :: cleanEvs O a.cleanup?).map (fun e => ⟨i, e, true, Inst.viewL is⟩) ∧
          r = fail O b p2 (.js (O.intrinsic "TypeError")) ∧
          (b = false → r.2 = some (.js (O.intrinsic "TypeError")) ∧ r.1.phase = .shown ∧ r.1.log = p2.log) ∧
          (b = true → r.1.phase = .gone ∧ (∃ hs, r.1.handled = hs ++ [O.intrinsic "TypeError"]) ∧
            ∀ w, r.2 ≠ some (.js w))) := by
  have hq := change_flush (el := el) (rr := rr) hs hu hf
  generalize hp0 : ({ p with sc := sc', gen := p.gen + 1, inst := is } : Page V H) = p0 at *
  have ha0 : p0.atts[i]? = some a := by rw [← hp0]; exact ha
  have h1 := pass_fine _ _ (all_nodup p0) hf (mem_all ha0) ha0
  rw [ite_eq_left hre] at h1
  obtain ⟨h0, herr, h2, h3⟩ := h1
  obtain ⟨v, h1, he, _, hnew⟩ := evalTag_ok (hostH p0.sc) a h0 herr
  refine ⟨v, h0, h1, by rw [← hp0] at he; exact he, fun hv ht hc => ?_⟩
  obtain ⟨k1, k2⟩ := hnew hv
  rw [ht] at k2
  obtain ⟨p2, g1, g2, g3⟩ := attach_not_callable hr h2 k2 hc
  dsimp only
  rw [hq]
  refine ⟨p2, ?_, g3, fun hb => ?_, fun hb => ?_⟩
  · rw [g1, show proj i (evalAll O b re p0).1.log = _ from h3, k1, ← hp0]
    simp [Page.mark, hs]
  · subst hb
    rw [g3]
    obtain ⟨f1, f2, f3, _⟩ := fail_spec (O := O) p2 (O.intrinsic "TypeError")
    exact ⟨f1, f3.trans g2, f2⟩
  · subst hb
    rw [g3]
    obtain ⟨_, _, _, _, f3, f4, f5⟩ := fail_spec (O := O) p2 (O.intrinsic "TypeError")
    exact ⟨f3, f4, f5⟩

/-! ## attach.multiple, for every oracle -/

/-- **attach.multiple, "independently"**, for every oracle and with exceptions of other tags: a flush in
    which nothing changes that the expression of the tag at position `i` or its attachment read, whatever
    it does to the other tags (also those with the same function), neither evaluates its expression, nor
    calls its attachment, nor cleans it up; unless an exception makes the error boundary destroy the
    element, which calls the cleanup. -/
theorem attach_independent {p : Page V H} (hs : p.phase = .shown) (hset : Settled p) {a : Att V}
    (ha : p.atts[i]? = some a) {sc' : Scope V} {re rr : Nat → Bool} (hre : re i = false) (hrr : rr i = false) :
    ∃ t, proj i (step O b T el p (.change sc' re rr)).1.log = proj i p.log ++ t ∧
      LateIn O (step O b T el p (.change sc' re rr)).1 t := by
  cases hu : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc' [T.node] p.inst with
  | error x =>
    have heq : step O b T el p (.change sc' re rr) = fail O b { p with sc := sc', gen := p.gen + 1 } x := by
      unfold step; simp only [hs, ite_true, hu]
    rw [heq]
    exact fail_late (i := i) (O := O) (b := b) { p with sc := sc', gen := p.gen + 1 } x
  | ok is =>
    by_cases hf : Fine (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is })
    · rw [change_flush hs hu hf]
      have h1 := pass_fine (i := i) _ _ (all_nodup _) hf (mem_all (p := { p with sc := sc', gen := p.gen + 1, inst := is }) ha) ha
      rw [ite_eq_right (by rw [hre]; exact Bool.false_ne_true)] at h1
      have h2 : proj i (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }).1.log = proj i p.log := h1.2
      have hsel : a.child.any (fun c => c.due || rr i) = false := by
        cases hc : a.child with
        | none => rfl
        | some c => show (c.due || rr i) = false; rw [hset i a c ha hc, hrr]; rfl
      rcases pass_tag (O := O) (b := b) (f := fun hst => runTag O hst el)
          (sel := fun i a => a.child.any (fun c => c.due || rr i))
          (evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is }).1.all _ (all_nodup _) h1.1 with
        ⟨t, h3, h4 | ⟨h4, _⟩⟩
      · exact ⟨t, by rw [← h2]; exact h4, h3⟩
      · rw [hsel] at h4; cases h4
    · rw [change_failed hs hu hf]
      rcases pass_tag (O := O) (b := b) (f := evalTag O) (sel := fun i _ => re i) (i := i)
          (p := { p with sc := sc', gen := p.gen + 1, inst := is }) _ (all_nodup _) ha with
        ⟨t, h3, h4 | ⟨h4, _⟩⟩
      · exact ⟨t, h4, h3⟩
      · rw [hre] at h4; cases h4

/-! ## attach.falsy: no error of a page -/

variable (O) in
/-- The expression evaluates to a falsy value in the scope, whatever the heap is. -/
def FalsyIn (sc : Scope V) (e : Js) : Prop :=
  ∀ h0 : H, ∃ v h1, (O.evaluate (hostH sc) e : HM V H V) h0 = (.ok v, h1) ∧ O.toBoolean v = false

/-- No attach tag has a child effect, and the expressions are those of `exprs`. -/
def Bare (exprs : List Js) (p : Page V H) : Prop :=
  ∀ (j : Nat) (a : Att V), p.atts[j]? = some a → a.child = none ∧ a.expr ∈ exprs

theorem evalAll_bare {re : Nat → Bool} : ∀ (is : List Nat) (p : Page V H), Bare exprs p →
    (∀ e ∈ exprs, FalsyIn O p.sc e) →
    ∃ q, pass O (evalTag O) (fun i _ => re i) b is p = (q, none) ∧ Bare exprs q ∧ q.phase = p.phase ∧
      q.handled = p.handled
  | [], p, hp, _ => ⟨p, rfl, hp, rfl, rfl⟩
  | j :: is, p, hp, hv => by
    rcases pass_cons (O := O) (f := evalTag O) (sel := fun i _ => re i) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, ha, h⟩
    · rw [h]; exact evalAll_bare is p hp hv
    · obtain ⟨hc, he⟩ := hp j a ha
      obtain ⟨v, h1, hv1, hv2⟩ := hv _ he p.heap
      have hev : (evalTag O (hostH p.sc) a p.heap).err = none ∧ (evalTag O (hostH p.sc) a p.heap).att.child = none ∧
          (evalTag O (hostH p.sc) a p.heap).att.expr = a.expr := by
        unfold evalTag
        simp only [hv1]
        split
        · exact ⟨rfl, hc, rfl⟩
        · simp only [Att.cleanup?, hc, Option.bind_none, callClean, hv2, Bool.false_eq_true, ite_false, and_self]
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, h, _⟩
      · rw [h]; exact evalAll_bare is p hp hv
      · rw [h]
        have hb : Bare exprs (p.add j (evalTag O (hostH p.sc) a p.heap)) := by
          intro k c hk
          by_cases hjk : j = k
          · subst hjk; rw [add_atts_same ha] at hk; cases hk; exact ⟨hev.2.1, by rw [hev.2.2]; exact he⟩
          · rw [add_atts_other hjk] at hk; exact hp k c hk
        exact evalAll_bare is _ hb hv
      · rw [hev.1] at h; cases h

theorem flush_bare {rr : Nat → Bool} : ∀ (is : List Nat) (p : Page V H), Bare exprs p →
    pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b is p = (p, none)
  | [], _, _ => rfl
  | j :: is, p, hp => by
    rcases pass_cons (O := O) (f := fun hst => runTag O hst el)
        (sel := fun i a => a.child.any (fun c => c.due || rr i)) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, ha, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · rw [h]; exact flush_bare is p hp
    · rw [h]; exact flush_bare is p hp
    · rw [(hp j a ha).1] at h; cases h
    · rw [(hp j a ha).1] at h; cases h

/-- **attach.falsy, "no error is thrown"**, on mount: when the element can be created (`hm`) and every
    attachment expression evaluates to a falsy value, the mount throws nothing, no boundary handles
    anything, and the element is in the document. -/
theorem attach_falsy_mount {is : List (Inst V)}
    (hm : mount T.prog (ctxOf O ⟨h, T.settled⟩) 0 T.fuel [] sc [T.node] = .ok is)
    (hv : ∀ e ∈ exprs, FalsyIn O sc e) :
    let r := run O b T el exprs sc h []
    r.2 = [none] ∧ r.1.phase = .shown ∧ r.1.handled = [] ∧ Bare exprs r.1 := by
  have h0 : Bare exprs ({ start O exprs sc h with inst := is } : Page V H) := by
    intro j a ha
    have ha : (exprs.map (fun e => (⟨e, O.undefined, none⟩ : Att V)))[j]? = some a := ha
    rw [List.getElem?_map] at ha
    cases he : exprs[j]? with
    | none => rw [he] at ha; cases ha
    | some e => rw [he] at ha; cases ha; exact ⟨rfl, List.mem_of_getElem? he⟩
  obtain ⟨q, h1, h2, h3, h4⟩ := evalAll_bare (O := O) (b := b) (re := fun _ => true)
    ({ start O exprs sc h with inst := is } : Page V H).all _ h0 hv
  have hc : create O b T exprs sc h = (q, none) := by unfold create; simp only [hm]; exact h1
  have hb : Bare exprs ({ q with phase := .shown } : Page V H) := h2
  have h5 : mountPage O b T el exprs sc h = ({ q with phase := .shown }, none) := by
    rw [mount_flush hc h3]; exact flush_bare _ _ hb
  dsimp only
  show (mountPage O b T el exprs sc h).2 :: [] = _ ∧ (mountPage O b T el exprs sc h).1.phase = _ ∧
    (mountPage O b T el exprs sc h).1.handled = _ ∧ Bare exprs (mountPage O b T el exprs sc h).1
  rw [h5]
  exact ⟨rfl, rfl, h4, hb⟩

/-- **attach.falsy, "no error is thrown"**, in a change: the same for a flush of a page that has no
    attachment, such as the one after `attach_falsy_mount`; the page after it is such a page again. -/
theorem attach_falsy_change {p : Page V H} (hs : p.phase = .shown) (hp : Bare exprs p) {sc' : Scope V}
    {re rr : Nat → Bool} {is : List (Inst V)}
    (hu : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc' [T.node] p.inst = .ok is)
    (hv : ∀ e ∈ exprs, FalsyIn O sc' e) :
    let r := step O b T el p (.change sc' re rr)
    r.2 = none ∧ r.1.phase = .shown ∧ r.1.handled = p.handled ∧ Bare exprs r.1 := by
  obtain ⟨q, h1, h2, h3, h4⟩ := evalAll_bare (O := O) (b := b) (re := re)
    ({ p with sc := sc', gen := p.gen + 1, inst := is } : Page V H).all
    { p with sc := sc', gen := p.gen + 1, inst := is } hp hv
  have h1 : evalAll O b re { p with sc := sc', gen := p.gen + 1, inst := is } = (q, none) := h1
  have hq : q.phase = .shown := h3.trans hs
  have h5 : step O b T el p (.change sc' re rr) = (q, none) := by
    rw [change_flush hs hu (by rw [h1]; exact ⟨rfl, shown_ne hq⟩), h1]
    exact flush_bare _ _ h2
  dsimp only
  rw [h5]
  exact ⟨rfl, hq, h4, h2⟩

/-! ## attach.cleanup: a removal that an exception ends -/

/-- A destruction gets to the cleanup of a tag, unless the cleanup of an earlier one has ended it. -/
theorem tearAll_reaches (live : Bool) {g : V} : ∀ (is : List Nat) (p : Page V H), is.Nodup → i ∈ is →
    ∀ {a : Att V}, p.atts[i]? = some a → a.cleanup? = some g →
    proj i (tearAll O live is p).1.log = proj i p.log ++ p.mark i [.clean g O.null []] ∨
      ∃ xs j ys c h0 e, is = xs ++ j :: ys ∧ i ∈ ys ∧ p.atts[j]? = some c ∧
        (tearTag O (hostH p.sc) c h0).err = some e ∧ (tearAll O live is p).2 = some e
  | [], _, _, hi, _, _, _ => by cases hi
  | j :: is, p, hn, hi, a, ha, hg => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst hji
      left
      have ev : proj j (p.add j (tearTag O (hostH p.sc) a p.heap)).log =
          proj j p.log ++ p.mark j [.clean g O.null []] := by
        rw [add_proj_same]
        show _ ++ p.mark j (callClean O (hostH p.sc) a.cleanup? p.heap).2.1 = _
        rw [callClean_evs, hg]; rfl
      rcases tearAll_cons (O := O) live j is p with ⟨h0, _⟩ | ⟨c, h0, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;>
        (rw [ha] at h0; cases h0) <;> rw [h]
      · exact (tearAll_other (O := O) live is
          { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs } hn1).2.trans ev
      · exact ev
    · have hi' : i ∈ is := (List.mem_cons.mp hi).resolve_left (fun he => hji he.symm)
      cases hj : p.atts[j]? with
      | none =>
        have h : tearAll O live (j :: is) p = tearAll O live is p := by
          conv => lhs; unfold tearAll
          simp only [hj]
        rw [h]
        rcases tearAll_reaches live is p hn2 hi' ha hg with h1 | ⟨xs, k, ys, c, h0, e, h1, h2, h3, h4, h5⟩
        · exact .inl h1
        · exact .inr ⟨j :: xs, k, ys, c, h0, e, by rw [h1]; rfl, h2, h3, h4, h5⟩
      | some c =>
        -- the destruction goes on after the tag at position `j`
        have next : ∀ hs, tearAll O live (j :: is) p =
              tearAll O live is { p.add j (tearTag O (hostH p.sc) c p.heap) with handled := hs } →
            proj i (tearAll O live (j :: is) p).1.log = proj i p.log ++ p.mark i [.clean g O.null []] ∨
            ∃ xs k ys c h0 e, j :: is = xs ++ k :: ys ∧ i ∈ ys ∧ p.atts[k]? = some c ∧
              (tearTag O (hostH p.sc) c h0).err = some e ∧ (tearAll O live (j :: is) p).2 = some e := by
          intro hs h
          rw [h]
          rcases tearAll_reaches live is
              { p.add j (tearTag O (hostH p.sc) c p.heap) with handled := hs } hn2 hi'
              ((add_atts_other hji _).trans ha) hg with h1 | ⟨xs, k, ys, c', h0, e, h1, h2, h3, h4, h5⟩
          · left
            rw [h1, show proj i ({ p.add j (tearTag O (hostH p.sc) c p.heap) with handled := hs } : Page V H).log =
              proj i p.log from add_proj_other hji _]
            rfl
          · have hk : j ≠ k := fun he => hn1 (by rw [h1, he]; simp)
            exact .inr ⟨j :: xs, k, ys, c', h0, e, by rw [h1]; rfl, h2, (add_atts_other hk _).symm.trans h3, h4, h5⟩
        have ended : ∀ e, (tearTag O (hostH p.sc) c p.heap).err = some e →
            tearAll O live (j :: is) p = (p.add j (tearTag O (hostH p.sc) c p.heap), some e) →
            ∃ xs k ys c h0 e, j :: is = xs ++ k :: ys ∧ i ∈ ys ∧ p.atts[k]? = some c ∧
              (tearTag O (hostH p.sc) c h0).err = some e ∧ (tearAll O live (j :: is) p).2 = some e :=
          fun e he h => ⟨[], j, is, c, p.heap, e, rfl, hi', hj, he, by rw [h]⟩
        cases he : (tearTag O (hostH p.sc) c p.heap).err with
        | none =>
          refine next p.handled ?_
          conv => lhs; unfold tearAll
          simp only [hj, he]; rfl
        | some e =>
          cases e with
          | model m =>
            refine .inr (ended _ he ?_)
            conv => lhs; unfold tearAll
            simp only [hj, he]
          | js v =>
            cases live with
            | false =>
              refine .inr (ended _ he ?_)
              conv => lhs; unfold tearAll
              simp only [hj, he, Bool.false_eq_true, ite_false]
            | true =>
              refine next (p.handled ++ [v]) ?_
              conv => lhs; unfold tearAll
              simp only [hj, he, ite_true]

/-- **attach.cleanup, "when the host element is destroyed"**, also for a removal that throws: in any page
    whose element is in the document, whatever happened before (also exceptions), when the last call of the
    attachment returned the function `g`, the removal of the element by its block or with its component
    calls `g`, when the element is not in the document any more, and does nothing else for the tag; unless
    the cleanup of an earlier attach tag threw the exception `e` with which the removal ends
    (reactivity.error.teardown-no-boundary). -/
theorem attach_cleanup_remove (hi : i < exprs.length) (ops : List (Op V))
    (hs : (run O b T el exprs sc h ops).1.phase = .shown) {live : Bool} {x e : List (Ev V)} {g : V}
    (hx : evsOf i (run O b T el exprs sc h ops).1.log = x ++ .ret g true :: e) (he : Evals e) :
    let p := (run O b T el exprs sc h ops).1
    proj i (remove O live p).1.log = proj i p.log ++ [⟨i, .clean g O.null [], false, Inst.viewL p.inst⟩] ∨
      ∃ j c h0 e, j < i ∧ p.atts[j]? = some c ∧ (tearTag O (hostH p.sc) c h0).err = some e ∧
        (remove O live p).2 = some e := by
  obtain ⟨a, ha, hr⟩ := run_at (runs_rules (O := O) (el := el)) b T hi sc h ops
  rw [hx] at hr
  obtain ⟨m, _, h2⟩ := hr.split
  have hg : a.cleanup? = some g := by
    cases h2 with
    | ret _ _ h2 =>
      rcases h2.open_next with ⟨_, h4⟩ | ⟨e', y', _, h4⟩
      · exact h4
      · obtain ⟨v, hv⟩ := he (.clean g O.null []) (by rw [h4]; simp)
        cases hv
  dsimp only
  generalize (run O b T el exprs sc h ops).1 = p at *
  rw [show remove O live p = tearAll O live p.all { p with phase := .gone } from ite_eq_right (shown_ne hs)]
  rcases tearAll_reaches (O := O) live p.all { p with phase := .gone } (all_nodup p) (mem_all ha) ha hg with
    h1 | ⟨xs, j, ys, c, h0, e, h1, h2, h3, h4, h5⟩
  · exact .inl h1
  · refine .inr ⟨j, c, h0, e, ?_, h3, h4, h5⟩
    have hp : List.Pairwise (· < ·) p.all := List.pairwise_lt_range
    rw [h1] at hp
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 i h2

end SvelteRender.Pkg14ElementDirectives07
