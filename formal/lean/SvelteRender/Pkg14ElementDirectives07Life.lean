/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: what the runs of the effects of one
  attach tag can do (`EvalR`, `RunR`), and the principle by which a property of the events of one attach
  tag holds in the whole life of a page, whatever the other attach tags, the oracle and the operations
  are (`run_at`).
-/
import SvelteRender.Pkg14ElementDirectives07

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

variable {V H : Type} (O : JsOracle V H)

/-! ## The runs of the effects of one attach tag -/

/-- The events of RunTeardown (sec-runteardown): the call of the teardown with null and without
    arguments. -/
def cleanEvs (g : Option V) : List (Ev V) :=
  match g with
  | none => []
  | some g => [.clean g O.null []]

theorem callClean_evs (hst : JsHost (HM V H) V H) (g : Option V) (h : H) :
    (callClean O hst g h).2.1 = cleanEvs O g := by cases g <;> rfl

/-- The results of a run of the `block` effect (step 3 of sec-applyattachment). -/
inductive EvalR (a : Att V) : TR V H → Prop
  | threw (h : H) (e : Err V) : EvalR a ⟨a, h, [], some e⟩
  | same (h : H) (v : V) (hs : O.isStrictlyEqual v a.cur = true) : EvalR a ⟨a, h, [.eval v], none⟩
  | failed (h : H) (v g : V) (e : Err V) (hs : O.isStrictlyEqual v a.cur = false) (hg : a.cleanup? = some g) :
      EvalR a ⟨{ a with cur := v, child := none }, h, .eval v :: cleanEvs O a.cleanup?, some e⟩
  | changed (h : H) (v : V) (hs : O.isStrictlyEqual v a.cur = false) :
      EvalR a ⟨{ a with cur := v, child := if O.toBoolean v then some ⟨v, none, true⟩ else none }, h,
        .eval v :: cleanEvs O a.cleanup?, none⟩

theorem evalTag_spec (hst : JsHost (HM V H) V H) (a : Att V) (h : H) : EvalR O a (evalTag O hst a h) := by
  unfold evalTag
  split
  · exact .threw _ _
  · rename_i v h1 _
    split
    · rename_i hs; exact .same _ _ hs
    · rename_i hs
      have hs : O.isStrictlyEqual v a.cur = false := by simpa using hs
      dsimp only
      rw [callClean_evs]
      split
      · rename_i e he
        cases hg : a.cleanup? with
        | none => rw [hg] at he; cases he
        | some g => rw [← hg]; exact .failed _ _ g _ hs hg
      · exact .changed _ _ hs

/-- The results of a run of the `user` effect (step 3.e.i of sec-applyattachment, sec-runeffect). -/
inductive RunR (el : V) (a : Att V) : TR V H → Prop
  | idle (h : H) (hc : a.child = none) : RunR el a ⟨a, h, [], none⟩
  | failed (h : H) (c : Child V) (g : V) (e : Err V) (hc : a.child = some c) (hg : c.cleanup = some g) :
      RunR el a ⟨{ a with child := some ⟨c.fn, none, false⟩ }, h, cleanEvs O c.cleanup, some e⟩
  | notCallable (h : H) (c : Child V) (hc : a.child = some c) :
      RunR el a ⟨{ a with child := some ⟨c.fn, none, false⟩ }, h, cleanEvs O c.cleanup,
        some (.js (O.intrinsic "TypeError"))⟩
  | threw (h : H) (c : Child V) (e : Err V) (hc : a.child = some c) :
      RunR el a ⟨{ a with child := some ⟨c.fn, none, false⟩ }, h,
        cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el]], some e⟩
  | called (h : H) (c : Child V) (r : V) (k : Bool) (hc : a.child = some c) :
      RunR el a ⟨{ a with child := some ⟨c.fn, if k then some r else none, false⟩ }, h,
        cleanEvs O c.cleanup ++ [.call c.fn O.undefined [el], .ret r k], none⟩

theorem runTag_spec (hst : JsHost (HM V H) V H) (el : V) (a : Att V) (h : H) :
    RunR O el a (runTag O hst el a h) := by
  unfold runTag
  split
  · rename_i hc; exact .idle _ hc
  · rename_i c hc
    dsimp only
    rw [callClean_evs]
    split
    · rename_i e he
      cases hg : c.cleanup with
      | none => rw [hg] at he; cases he
      | some g => rw [← hg]; exact .failed _ _ g _ hc hg
    · split
      · split
        · exact .threw _ _ _ hc
        · exact .called _ _ _ _ hc
      · exact .notCallable _ _ hc

/-! ## The events of one attach tag in a page -/

/-- The entries of the attach tag at position `i`. -/
def proj (i : Nat) (log : List (Entry V)) : List (Entry V) := log.filter (fun e => e.pos == i)

/-- The events of the attach tag at position `i`. -/
def evsOf (i : Nat) (log : List (Entry V)) : List (Ev V) := (proj i log).map (·.ev)

theorem proj_append (i : Nat) (a b : List (Entry V)) : proj i (a ++ b) = proj i a ++ proj i b := by
  simp [proj]

theorem evsOf_append (i : Nat) (a b : List (Entry V)) : evsOf i (a ++ b) = evsOf i a ++ evsOf i b := by
  simp [evsOf, proj_append]

theorem proj_mark_same (i : Nat) (p : Page V H) (l : List (Ev V)) : proj i (p.mark i l) = p.mark i l := by
  simp [proj, Page.mark, List.filter_eq_self]

theorem proj_mark_other {i j : Nat} (h : j ≠ i) (p : Page V H) (l : List (Ev V)) :
    proj i (p.mark j l) = [] := by
  simp [proj, Page.mark, List.filter_eq_nil_iff, h]

theorem evsOf_mark_same (i : Nat) (p : Page V H) (l : List (Ev V)) : evsOf i (p.mark i l) = l := by
  unfold evsOf; rw [proj_mark_same]; simp [Page.mark, Function.comp_def]

theorem evsOf_mark_other {i j : Nat} (h : j ≠ i) (p : Page V H) (l : List (Ev V)) :
    evsOf i (p.mark j l) = [] := by unfold evsOf; rw [proj_mark_other h]; rfl

/-- A property of the events of an attach tag and its state that every run of its effects keeps. -/
structure Rules (el : V) (I : List (Ev V) → Att V → Prop) : Prop where
  init : ∀ e, I [] ⟨e, O.undefined, none⟩
  eval : ∀ {L a} {t : TR V H}, I L a → EvalR O a t → I (L ++ t.evs) t.att
  run : ∀ {L a} {t : TR V H}, I L a → RunR O el a t → I (L ++ t.evs) t.att
  tear : ∀ {L a}, I L a → I (L ++ cleanEvs O a.cleanup?) { a with child := none }
  drop : ∀ {L a}, I L a → I L a.drop

/-- The property holds for the attach tag at position `i`. -/
def At (I : List (Ev V) → Att V → Prop) (i : Nat) (p : Page V H) : Prop :=
  ∃ a, p.atts[i]? = some a ∧ I (evsOf i p.log) a

variable {O} {el : V} {I : List (Ev V) → Att V → Prop} {i : Nat}

theorem at_add {p : Page V H} (h : At I i p) {j : Nat} {a : Att V} (hj : p.atts[j]? = some a) {o : TR V H}
    (hs : ∀ L, I L a → I (L ++ o.evs) o.att) : At I i (p.add j o) := by
  obtain ⟨b, h1, h2⟩ := h
  by_cases hij : j = i
  · subst hij
    rw [hj] at h1; cases h1
    refine ⟨o.att, ?_, ?_⟩
    · show (p.atts.set j o.att)[j]? = _
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hj).1]
    · show I (evsOf j (p.log ++ p.mark j o.evs)) _
      rw [evsOf_append, evsOf_mark_same]; exact hs _ h2
  · refine ⟨b, ?_, ?_⟩
    · show (p.atts.set j o.att)[i]? = _
      rw [List.getElem?_set_ne hij]; exact h1
    · show I (evsOf i (p.log ++ p.mark j o.evs)) _
      rw [evsOf_append, evsOf_mark_other hij, List.append_nil]; exact h2

theorem tearAll_at (hr : Rules O (H := H) el I) (live : Bool) : ∀ (is : List Nat) (p : Page V H), At I i p →
    At I i (tearAll O live is p).1
  | [], _, h => h
  | j :: is, p, h => by
    unfold tearAll
    split
    · exact tearAll_at hr live is p h
    · rename_i a hj
      have key : At I i (p.add j (tearTag O (hostH p.sc) a p.heap)) := at_add h hj (fun L hL => by
        show I (L ++ (callClean O (hostH p.sc) a.cleanup? p.heap).2.1) _
        rw [callClean_evs]; exact hr.tear hL)
      dsimp only
      split
      · exact tearAll_at hr live is _ key
      · split
        · exact tearAll_at hr live is _ key
        · exact key
      · exact key

theorem remove_at (hr : Rules O (H := H) el I) (live : Bool) {p : Page V H} (h : At I i p) :
    At I i (remove O live p).1 := by
  unfold remove
  split
  · exact h
  · exact tearAll_at hr live _ _ h

theorem fail_at (hr : Rules O (H := H) el I) (b : Bool) {p : Page V H} (h : At I i p) (e : Err V) :
    At I i (fail O b p e).1 := by
  have hd : At I i { p with atts := p.atts.map Att.drop } := by
    obtain ⟨a, h1, h2⟩ := h
    exact ⟨a.drop, by simp [h1], hr.drop h2⟩
  unfold fail
  split
  · split
    · exact remove_at hr true h
    · exact hd
  · exact hd

/-- A destruction leaves a tag without a child alone. -/
theorem tearAll_keep {a : Att V} (hc : a.child = none) (live : Bool) : ∀ (is : List Nat) (p : Page V H),
    p.atts[i]? = some a →
    (tearAll O live is p).1.atts[i]? = some a ∧ evsOf i (tearAll O live is p).1.log = evsOf i p.log
  | [], _, h => ⟨h, rfl⟩
  | j :: is, p, h => by
    have key : ∀ c, p.atts[j]? = some c → (p.add j (tearTag O (hostH p.sc) c p.heap)).atts[i]? = some a ∧
        evsOf i (p.add j (tearTag O (hostH p.sc) c p.heap)).log = evsOf i p.log := by
      intro c hj
      show (p.atts.set j _)[i]? = _ ∧ evsOf i (p.log ++ p.mark j _) = _
      rw [evsOf_append]
      by_cases hij : j = i
      · subst hij
        rw [h] at hj; cases hj
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1, evsOf_mark_same]
        constructor
        · show some { a with child := none } = _
          rw [← hc]
        · show _ ++ (callClean O (hostH p.sc) a.cleanup? p.heap).2.1 = _
          rw [callClean_evs]
          unfold Att.cleanup?; rw [hc]; exact List.append_nil _
      · rw [List.getElem?_set_ne hij, evsOf_mark_other hij, List.append_nil]; exact ⟨h, rfl⟩
    unfold tearAll
    split
    · exact tearAll_keep hc live is p h
    · rename_i c hj
      obtain ⟨h1, h2⟩ := key c hj
      dsimp only
      split
      · obtain ⟨h3, h4⟩ := tearAll_keep hc live is _ h1; exact ⟨h3, h4.trans h2⟩
      · split
        · rename_i v _ _
          obtain ⟨h3, h4⟩ := tearAll_keep hc live is
            { p.add j (tearTag O (hostH p.sc) c p.heap) with handled := p.handled ++ [v] } h1
          exact ⟨h3, h4.trans h2⟩
        · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩

theorem fail_keep {a : Att V} (hc : a.child = none) (b : Bool) {p : Page V H} (h : p.atts[i]? = some a) (e : Err V) :
    (fail O b p e).1.atts[i]? = some a ∧ evsOf i (fail O b p e).1.log = evsOf i p.log := by
  have hd : (p.atts.map Att.drop)[i]? = some a := by
    have : a.drop = a := by unfold Att.drop; cases a; cases hc; rfl
    rw [List.getElem?_map, h]; exact congrArg some this
  unfold fail
  split
  · split
    · show (remove O true p).1.atts[i]? = some a ∧ evsOf i (remove O true p).1.log = _
      unfold remove
      split
      · exact ⟨h, rfl⟩
      · exact tearAll_keep hc true p.all { p with phase := .gone } h
    · exact ⟨hd, rfl⟩
  · exact ⟨hd, rfl⟩

theorem pass_at (hr : Rules O (H := H) el I) {f : JsHost (HM V H) V H → Att V → H → TR V H}
    (hf : ∀ hst a h L, I L a → I (L ++ (f hst a h).evs) (f hst a h).att)
    (sel : Nat → Att V → Bool) (b : Bool) : ∀ (is : List Nat) (p : Page V H), At I i p → At I i (pass O f sel b is p).1
  | [], _, h => h
  | j :: is, p, h => by
    unfold pass
    split
    · exact pass_at hr hf sel b is p h
    · rename_i a hj
      split
      · have key := at_add h hj (hf (hostH p.sc) a p.heap)
        dsimp only
        split
        · exact pass_at hr hf sel b is _ key
        · exact fail_at hr b key _
      · exact pass_at hr hf sel b is p h

theorem evalAll_at (hr : Rules O (H := H) el I) (b : Bool) (re : Nat → Bool) {p : Page V H} (h : At I i p) :
    At I i (evalAll O b re p).1 :=
  pass_at hr (fun hst a h _ hL => hr.eval hL (evalTag_spec O hst a h)) _ b _ _ h

theorem flush_at (hr : Rules O (H := H) el I) (b : Bool) (rr : Nat → Bool) {p : Page V H} (h : At I i p) :
    At I i (flush O b el rr p).1 :=
  pass_at hr (fun hst a h _ hL => hr.run hL (runTag_spec O hst el a h)) _ b _ _ h

theorem mountPage_at (hr : Rules O (H := H) el I) (b : Bool) (T : Tmpl V) {exprs : List Js} (hi : i < exprs.length)
    (sc : Scope V) (h : H) : At I i (mountPage O b T el exprs sc h).1 := by
  have h0 : At I i (start O exprs sc h) :=
    ⟨⟨exprs[i], O.undefined, none⟩, by simp [start, hi], hr.init _⟩
  have h1 : At I i (create O b T exprs sc h).1 := by
    unfold create
    split
    · exact fail_at hr b h0 _
    · exact evalAll_at hr b _ h0
  unfold mountPage
  dsimp only
  split
  · exact flush_at hr b _ h1
  · exact h1

theorem step_at (hr : Rules O (H := H) el I) (b : Bool) (T : Tmpl V) {p : Page V H} (h : At I i p) (o : Op V) :
    At I i (step O b T el p o).1 := by
  cases o with
  | change sc re rr =>
    have h' : At I i { p with sc := sc, gen := p.gen + 1 } := h
    unfold step
    dsimp only
    split
    · split
      · exact fail_at hr b h' _
      · split
        · exact flush_at hr b rr (evalAll_at hr b re h)
        · exact evalAll_at hr b re h
    · exact h
  | remove => exact remove_at hr b h
  | unmount => exact remove_at hr false h

theorem steps_at (hr : Rules O (H := H) el I) (b : Bool) (T : Tmpl V) : ∀ (ops : List (Op V)) (p : Page V H),
    At I i p → At I i (steps O b T el p ops).1
  | [], _, h => h
  | o :: os, _, h => steps_at hr b T os _ (step_at hr b T h o)

/-- **The principle**: what every run of an effect of an attach tag keeps holds for the attach tag at
    each position in the whole life of the page. -/
theorem run_at (hr : Rules O (H := H) el I) (b : Bool) (T : Tmpl V) {exprs : List Js} (hi : i < exprs.length)
    (sc : Scope V) (h : H) (ops : List (Op V)) : At I i (run O b T el exprs sc h ops).1 :=
  steps_at hr b T ops _ (mountPage_at hr b T hi sc h)

end SvelteRender.Pkg14ElementDirectives07
