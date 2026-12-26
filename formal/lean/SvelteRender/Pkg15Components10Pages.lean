/-
  Annex D.6 (SvelteRender), work package 15-components-10: the pages that `run` reaches.

  `run_ok`: every page that a list of events reaches satisfies the invariant (`Fit`), its shown elements have the text of
  the current values, and a `bind:this` holds an instance that is in the document or null. `Along` says that a condition on the
  values holds after each event of a list, and `along_ind` carries a property along such a list.
-/
import SvelteRender.Pkg15Components10Moves
import SvelteRender.Pkg15Components10Outros
import SvelteRender.Pkg13Transitions02Motion

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The template of the mounted root of a program. -/
abbrev Prog.tmpl (P : Prog F) : List CNode := rootT P.root

/-- Each element and component element of the program has its own number, and none has the number 0 of the root. -/
def Prog.Distinct (P : Prog F) : Prop := (idsL P.tmpl).Nodup

theorem ctx_noThrow (P : Prog F) : NoThrow P.ctx := by
  intro f
  unfold UCtx.fn Prog.ctx
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P.fns[f]? <;> rfl

/-- The elements show what the template says: besides the records of the machine (`Rec`), the text of a shown element is the current
    value of its expression. -/
def Disp (p : Page F) (b : Bool) (iid : Nat) (ms : List Nat) (r : InfoRec) (dirs : List UDir) : Prop :=
  Rec p.S b iid ms r dirs ∧ (b = true → p.texts iid = p.S.var (r.2.2.getD 0))

/-- The invariant of pages. -/
structure Ok (P : Prog F) (p : Page F) : Prop where
  fit : Fit P.tmpl p.S
  texts : ∀ i ∈ liveL p.S.tree, p.texts i = p.S.var (textVar p.S i)
  binds : ∀ n x, p.binds n = some x → x ∈ p.S.els
  /-- an outro of a removal that was not cancelled is not stopped before it has finished -/
  hn : Hn p.S

theorem ok_next {P : Prog F} (p : Page F) (S : UState F) (u : Bool) (h : Fit P.tmpl S) (hn : Hn S) : Ok P (p.next S u) := by
  refine ⟨h, fun i hi => ?_, fun n x e => ?_, hn⟩
  · simp only [Page.next, textsAfter]
    have hi : i ∈ liveL S.tree := hi
    rw [ite_eq_left (List.contains_iff_mem.mpr hi)]
  · simp only [Page.next, bindsAfter] at e ⊢
    have := (Option.filter_eq_some_iff.mp e).2
    simpa using this

theorem step_unmount (P : Prog F) (p : Page F) : step P p .unmount =
    if p.prom.isSome then p else p.next (flushC P.ctx (rootT P.root) p.S [(0, [])]) true := rfl

theorem step_mv (P : Prog F) (p : Page F) (e : Event F) : Mv P.ctx P.tmpl p.S (step P p e).S := by
  cases e with
  | set ws => exact .flush _
  | frame T => exact .frame T
  | unmount =>
    rw [step_unmount]
    split
    · exact .stay
    · exact .flush _

theorem step_ok {P : Prog F} {p : Page F} (h : Ok P p) (e : Event F) : Ok P (step P p e) := by
  have f := (step_mv P p e).fit (ctx_noThrow P) h.fit
  cases e with
  | set ws => exact ok_next _ _ _ f (h.hn.flush (ctx_noThrow P) h.fit _)
  | frame T => exact ok_next _ _ _ f (h.hn.frame h.fit.doc T)
  | unmount =>
    rw [step_unmount] at f ⊢
    split
    · exact h
    · rename_i hp; rw [ite_eq_right hp] at f; exact ok_next _ _ _ f (h.hn.flush (ctx_noThrow P) h.fit _)

theorem run_ok (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) : Ok P (run P init intro es) := by
  unfold run
  suffices h : ∀ p, Ok P p → Ok P (es.foldl (step P) p) from h _ (ok_next _ _ _ (.mount (ctx_noThrow P) _ _ _) (.mount (ctx_noThrow P) _ _ _))
  induction es with
  | nil => exact fun p h => h
  | cons e es ih => intro p h; exact ih _ (step_ok h e)

theorem run_append (P : Prog F) (init : List (Nat × Val)) (intro : Bool) (es es' : List (Event F)) :
    run P init intro (es ++ es') = es'.foldl (step P) (run P init intro es) := by unfold run; rw [List.foldl_append]

/-- After each of the events `es` from the page `p`, the values of the variables satisfy `G`. -/
def Along (P : Prog F) (p : Page F) (es : List (Event F)) (G : (Nat → Val) → Prop) : Prop :=
  ∀ pre e, pre ++ [e] <+: es → G ((pre ++ [e]).foldl (step P) p).S.var

theorem along_cons {P : Prog F} {p : Page F} {e : Event F} {es : List (Event F)} {G : (Nat → Val) → Prop} (h : Along P p (e :: es) G) :
    G (step P p e).S.var ∧ Along P (step P p e) es G :=
  ⟨h [] e (by simp), fun pre e' hp => h (e :: pre) e' (by simpa using hp)⟩

theorem along_ind {P : Prog F} {G : (Nat → Val) → Prop} {I : Page F → Prop}
    (hs : ∀ p e, Ok P p → I p → G (step P p e).S.var → I (step P p e)) :
    ∀ (es : List (Event F)) (p : Page F), Ok P p → I p → Along P p es G → I (es.foldl (step P) p)
  | [], _, _, h, _ => h
  | e :: es, p, o, h, a => by
    obtain ⟨g, a'⟩ := along_cons a
    exact along_ind hs es _ (step_ok o e) (hs p e o h g) a'

/-- The content of a page shows the current values. -/
theorem ok_disp {P : Prog F} {p : Page F} (h : Ok P p) : Cf (Disp p) (some p.S.var) [] P.tmpl p.S.tree := by
  refine cf_map _ _ _ _ (fun b i ms r d hb hr => ⟨hr, fun e => ?_⟩) h.fit.cf
  rw [h.texts i (hb e)]
  unfold textVar infoOf
  rw [List.getD_eq_getElem?_getD, hr.1]; rfl

/-! ## Outros that have not finished -/

/-- An outro that reports to the removal `q` has not finished. An outro that was stopped before its end would count as not finished
    here for ever; `Hn` excludes it. So `¬ Playing S q` says that each outro of the removal has finished. -/
def Playing (S : UState F) (q : Nat) : Prop :=
  ∃ x ∈ S.runs, x.pend = some q ∧ x.phase.isFin = false

theorem playing_iff {t} {S : UState F} (h : Fit t S) (hn : Hn S) {q : Nat} (hl : liveb S q = true) : Playing S q ↔ pendb S q = true := by
  constructor
  · rintro ⟨x, hx, a, d⟩
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨b, c⟩ : x.active = true ∧ x.aborted = false := by
      rcases hn.1 r x q hr a hl with e | e
      · rw [d] at e; cases e
      · exact e
    exact (inv_outro_pending h.doc.inv hr (p := q) (by simp [outb, a, b, c, d]) hl).1
  · intro hp
    have e := inv_counts h.doc.inv h.doc.fl q hp
    have : 0 < rem S q := by
      unfold pendb at hp; unfold MotionU.rem
      cases hx : S.pends[q]? with
      | none => rw [hx] at hp; cases hp
      | some x =>
        rw [hx] at hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
        rcases Nat.eq_zero_or_pos x.remaining with h0 | h0
        · have := h.doc.li.1 x (List.mem_of_getElem? hx) h0
          rw [this] at hp; cases hp.2
        · exact h0
    rw [e] at this
    unfold MotionU.cnt at this
    obtain ⟨x, hx, ho⟩ := List.countP_pos_iff.mp this
    simp only [outb, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ho
    exact ⟨x, hx, ho.1.1.1, ho.2⟩

theorem stage_pages {P : Prog F} {n v args cands gs qs k q L} {p : Page F} (o : Ok P p)
    (h : Stage n v args cands P.tmpl gs qs k q L p.S) {es : List (Event F)}
    (a : Along P p es (fun E => (∀ g ∈ gs, g.holds E) ∧ E (v.at qs) ≠ k)) : Stage n v args cands P.tmpl gs qs k q L (es.foldl (step P) p).S :=
  along_ind (I := fun p => Stage n v args cands P.tmpl gs qs k q L p.S)
    (fun p e o h g => stage_step (ctx_noThrow P) (step_mv P p e) o.fit h g.1 g.2) es p o h a

/-- What a stage says about the document: until the outros have finished the elements are all there, and then they are gone, each after one
    run of its teardown. -/
theorem stage_doc {P : Prog F} {n v args cands gs qs k q L} {p : Page F} (o : Ok P p) (h : Stage n v args cands P.tmpl gs qs k q L p.S) :
    (Playing p.S q → ∀ i ∈ L, i ∈ p.S.els ∧ i ∉ tds p.S) ∧ (¬ Playing p.S q → ∀ i ∈ L, i ∉ p.S.els ∧ (tds p.S).count i = 1) := by
  obtain ⟨lv, bd, us, a, st⟩ := h
  rw [playing_iff o.fit o.hn lv]
  have els := o.fit.doc.els
  have cnt : ∀ i ∈ L, (tds p.S).count i = if i ∈ p.S.els then 0 else 1 := by
    intro i hi
    rw [els.td i (bd i hi)]; simp only [els.mem i]
  rcases st with ⟨hp, g, kids, hu, hL⟩ | ⟨hp, hL⟩
  · refine ⟨fun _ i hi => ?_, fun h => absurd hp h⟩
    have hm : i ∈ p.S.els := (els.mem i).mpr (List.mem_map.mpr ⟨_, at_it a (leaving_it hu (hL i hi)), rfl⟩)
    refine ⟨hm, List.count_eq_zero.mp ?_⟩
    rw [cnt i hi, ite_eq_left hm]
  · refine ⟨fun h => (by rw [hp] at h; cases h), fun _ i hi => ⟨hL i hi, ?_⟩⟩
    rw [cnt i hi, ite_eq_right (hL i hi)]

/-! ## Instances and bindings -/

theorem noNew_trans {n : Nat} {A B D : UState F} (h1 : NoNew n A B) (h2 : NoNew n B D) (p : B.info <+: D.info) : NoNew n A D := by
  intro i x hi hx
  by_cases hb : i < B.info.length
  · refine h1 i x hi ?_
    have := pre_get p (List.getElem?_eq_getElem hb)
    rw [hx] at this; cases this
    exact List.getElem?_eq_getElem hb
  · exact h2 i x (Nat.le_of_not_lt hb) hx

theorem infoOf_get {S : UState F} {i : Nat} (h : i < S.info.length) : S.info[i]? = some (infoOf S i) := by
  unfold infoOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem created_none {n : Nat} {S S' : UState F} (h : NoNew n S S') : created S S' n = [] := by
  unfold created
  rw [List.filter_eq_nil_iff]
  intro i hi e
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  exact h i _ e.1 (infoOf_get (List.mem_range.mp hi)) e.2

theorem created_one {n iid : Nat} {S S' : UState F} (h : OneNew n iid S S') : created S S' n = [iid] := by
  obtain ⟨h1, ⟨x, hx, ex⟩, h3⟩ := h
  have hl : iid < S'.info.length := by
    rcases Nat.lt_or_ge iid S'.info.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  unfold created
  have e : (List.range S'.info.length).filter (fun i => decide (S.info.length ≤ i) && (infoOf S' i).1 == mark n) =
      (List.range S'.info.length).filter (fun i => i == iid) := by
    apply List.filter_congr
    intro i hi
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨a, b⟩; exact h3 i _ a (infoOf_get (List.mem_range.mp hi)) b
    · rintro rfl
      have := infoOf_get hl; rw [hx] at this; cases this
      exact ⟨h1, ex⟩
  rw [e, List.filter_beq, List.nodup_range.count, ite_eq_left (List.mem_range.mpr hl)]; rfl

/-- The value of `bind:this` after a step that creates no instance of the element: null when the instance it held left the document. -/
theorem step_binds {P : Prog F} {p : Page F} (o : Ok P p) (e : Event F) {n : Nat} (h : NoNew n p.S (step P p e).S) :
    (step P p e).binds n = (p.binds n).filter (fun i => (step P p e).S.els.contains i) := by
  have key : ∀ S u, NoNew n p.S S → (p.next S u).binds n = (p.binds n).filter (fun i => S.els.contains i) := by
    intro S u h
    simp only [Page.next, bindsAfter]
    rw [created_none h]; rfl
  cases e with
  | set ws => exact key _ _ h
  | frame T => exact key _ _ h
  | unmount =>
    rw [step_unmount] at h ⊢
    split
    · cases hb : p.binds n with
      | none => rfl
      | some x => simp [Option.filter, o.binds n x hb]
    · rename_i hp
      rw [ite_eq_right hp] at h
      exact key _ _ h

end SvelteRender.Pkg15Components10
