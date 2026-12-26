/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: attach.multiple. In a page without
  exceptions, the events of the attach tag at a position are those of the page whose element has that
  attach tag alone (`attach_multiple`), also when several expressions evaluate to the same function.
-/
import SvelteRender.Pkg14ElementDirectives07Cleanup

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

variable {V H : Type} {O : JsOracle V H} {b : Bool} {T : Tmpl V} {el : V} {exprs : List Js} {sc : Scope V}
  {h : H} {i : Nat} {f : JsHost (HM V H) V H → Att V → H → TR V H} {sel : Nat → Att V → Bool}

/-! ## Handled exceptions are never forgotten -/

theorem tearAll_handled (live : Bool) : ∀ (is : List Nat) (p : Page V H),
    (tearAll O live is p).1.handled = [] → p.handled = []
  | [], _, h => h
  | j :: is, p, h => by
    unfold tearAll at h
    split at h
    · exact tearAll_handled live is p h
    · rename_i a _
      dsimp only at h
      split at h
      · exact tearAll_handled live is (p.add j (tearTag O (hostH p.sc) a p.heap)) h
      · split at h
        · exact absurd (tearAll_handled live is _ h) (by simp)
        · exact h
      · exact h

theorem remove_handled {live : Bool} {p : Page V H} (h : (remove O live p).1.handled = []) : p.handled = [] := by
  unfold remove at h
  split at h
  · exact h
  · exact tearAll_handled live p.all { p with phase := .gone } h

/-- An operation in which no exception has been thrown or handled. -/
def Clean (r : Page V H × Option (Err V)) : Prop := r.2 = none ∧ r.1.handled = []

theorem fail_unclean {p : Page V H} {e : Err V} : ¬ Clean (fail O b p e) := by
  rintro ⟨h1, h2⟩
  cases e with
  | model m => cases h1
  | js v =>
    cases b with
    | false => cases h1
    | true => have h2 : (remove O true p).1.handled ++ [v] = [] := h2; simp at h2

theorem fail_handled {p : Page V H} {e : Err V} (h : (fail O b p e).1.handled = []) : p.handled = [] := by
  cases e with
  | model m => exact h
  | js v =>
    cases b with
    | false => exact h
    | true => have h2 : (remove O true p).1.handled ++ [v] = [] := h; simp at h2

theorem pass_handled : ∀ (is : List Nat) (p : Page V H), (pass O f sel b is p).1.handled = [] → p.handled = []
  | [], _, h => h
  | j :: is, p, h' => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at h'
    · exact pass_handled is p h'
    · exact pass_handled is p h'
    · exact pass_handled is (p.add j (f (hostH p.sc) a p.heap)) h'
    · exact fail_handled (p := p.add j (f (hostH p.sc) a p.heap)) h'

theorem step_handled {p : Page V H} {o : Op V} (h : (step O b T el p o).1.handled = []) : p.handled = [] := by
  cases o with
  | remove => exact remove_handled h
  | unmount => exact remove_handled h
  | change sc re rr =>
    unfold step at h
    dsimp only at h
    split at h
    · split at h
      · exact fail_handled (p := { p with sc := sc, gen := p.gen + 1 }) h
      · split at h
        · exact pass_handled _ { p with sc := sc, gen := p.gen + 1, inst := _ } (pass_handled _ _ h)
        · exact pass_handled _ { p with sc := sc, gen := p.gen + 1, inst := _ } h
    · exact h

theorem steps_handled : ∀ (ops : List (Op V)) (p : Page V H), (steps O b T el p ops).1.handled = [] → p.handled = []
  | [], _, h => h
  | _ :: os, _, h => step_handled (steps_handled os _ h)

/-! ## The page with one of the attach tags -/

/-- The entry of the attach tag in the page in which it is the only one. -/
def Entry.alone (e : Entry V) : Entry V := { e with pos := 0 }

/-- The operation in the page in which the attach tag at position `i` is the only one. -/
def Op.alone (i : Nat) : Op V → Op V
  | .change sc re rr => .change sc (fun _ => re i) (fun _ => rr i)
  | .remove => .remove
  | .unmount => .unmount

/-- The page `q` is the page `p` with the attach tag at position `i` alone. -/
structure Sim (i : Nat) (p q : Page V H) : Prop where
  sc : q.sc = p.sc
  phase : q.phase = p.phase
  inst : q.inst = p.inst
  gen : q.gen = p.gen
  handled : q.handled = []
  tag : ∃ a, p.atts[i]? = some a ∧ q.atts = [a]
  log : q.log = (proj i p.log).map Entry.alone

theorem pass_gen : ∀ (is : List Nat) (p : Page V H), Fine (pass O f sel b is p) →
    (pass O f sel b is p).1.gen = p.gen
  | [], _, _ => rfl
  | j :: is, p, hf => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at hf ⊢
    · exact pass_gen is p hf
    · exact pass_gen is p hf
    · exact pass_gen is _ hf
    · exact absurd hf fail_not_fine

theorem clean_fine {is : List Nat} {p : Page V H} (hp : p.phase ≠ .gone) (h : Clean (pass O f sel b is p)) :
    Fine (pass O f sel b is p) := by
  refine Classical.byContradiction fun hf => ?_
  obtain ⟨q, e, hq⟩ := pass_failed is p hp hf
  rw [hq] at h; exact fail_unclean h

theorem mark_alone {p q : Page V H} (h1 : q.phase = p.phase) (h2 : q.inst = p.inst) (l : List (Ev V)) :
    q.mark 0 l = (p.mark i l).map Entry.alone := by
  unfold Page.mark; rw [h1, h2, List.map_map]; rfl

variable [Subsingleton H]

theorem pass_sim {sel' : Nat → Att V → Bool} (hsel : ∀ a, sel' 0 a = sel i a) {p q : Page V H} (h : Sim i p q)
    (hp : p.phase ≠ .gone) (hc : Clean (pass O f sel b p.all p)) :
    Clean (pass O f sel' b q.all q) ∧ Sim i (pass O f sel b p.all p).1 (pass O f sel' b q.all q).1 := by
  obtain ⟨a, ha, hq⟩ := h.tag
  have hf := clean_fine hp hc
  have hs := pass_same _ _ hf
  have hg := pass_gen _ _ hf
  have h1 := pass_fine _ _ (all_nodup p) hf (mem_all ha) ha
  have hall : q.all = [0] := by unfold Page.all; rw [hq]; rfl
  have ha0 : q.atts[0]? = some a := by rw [hq]; rfl
  rw [hall]
  rcases pass_cons (O := O) (f := f) (sel := sel') (b := b) 0 [] q with
    ⟨h0, _⟩ | ⟨a', h0, ⟨h2, h3⟩ | ⟨h2, h4, h3⟩ | ⟨h2, e, h4, _⟩⟩ <;> (rw [ha0] at h0; cases h0)
  · rw [hsel] at h2
    rw [ite_eq_right (by rw [h2]; exact Bool.false_ne_true)] at h1
    rw [h3]
    exact ⟨⟨rfl, h.handled⟩, ⟨h.sc.trans hs.1.symm, h.phase.trans hs.2.2.symm, h.inst.trans hs.2.1.symm,
      h.gen.trans hg.symm, h.handled, ⟨a, h1.1, hq⟩, h.log.trans (by rw [h1.2])⟩⟩
  · rw [hsel] at h2
    rw [ite_eq_left h2] at h1
    obtain ⟨h0', _, h5, h6⟩ := h1
    have hheap : f (hostH q.sc) a q.heap = f (hostH p.sc) a h0' := by rw [h.sc, Subsingleton.elim q.heap h0']
    rw [h3]
    refine ⟨⟨rfl, h.handled⟩, ⟨h.sc.trans hs.1.symm, h.phase.trans hs.2.2.symm, h.inst.trans hs.2.1.symm,
      h.gen.trans hg.symm, h.handled, ⟨_, h5, ?_⟩, ?_⟩⟩
    · show q.atts.set 0 (f (hostH q.sc) a q.heap).att = _
      rw [hq, hheap]; rfl
    · show q.log ++ q.mark 0 (f (hostH q.sc) a q.heap).evs = _
      rw [h6, List.map_append, ← h.log, hheap, mark_alone (i := i) h.phase h.inst]
  · rw [hsel] at h2
    rw [ite_eq_left h2] at h1
    obtain ⟨h0', h5, _⟩ := h1
    rw [h.sc, Subsingleton.elim q.heap h0', h5] at h4; cases h4

omit [Subsingleton H] in
/-- In a destruction without exceptions the cleanup of each tag ends normally. -/
theorem tearAll_clean (live : Bool) : ∀ (is : List Nat) (p : Page V H), is.Nodup →
    Clean (tearAll O live is p) → i ∈ is → ∀ {a : Att V}, p.atts[i]? = some a →
    ∃ h, (tearTag O (hostH p.sc) a h).err = none
  | [], _, _, _, hi, _, _ => by cases hi
  | j :: is, p, hn, hc, hi, a, ha => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    have hcase : (p.atts[j]? = none ∧ Clean (tearAll O live is p)) ∨ ∃ c, p.atts[j]? = some c ∧
        (tearTag O (hostH p.sc) c p.heap).err = none ∧
        Clean (tearAll O live is (p.add j (tearTag O (hostH p.sc) c p.heap))) := by
      unfold tearAll at hc
      split at hc
      · rename_i h0; exact .inl ⟨h0, hc⟩
      · rename_i c h0
        dsimp only at hc
        split at hc
        · rename_i he; exact .inr ⟨c, h0, he, hc⟩
        · split at hc
          · exact absurd (tearAll_handled live is _ hc.2) (by simp)
          · cases hc.1
        · cases hc.1
    by_cases hji : j = i
    · subst hji
      rcases hcase with ⟨h0, _⟩ | ⟨c, h0, h1, _⟩
      · rw [ha] at h0; cases h0
      · rw [ha] at h0; cases h0; exact ⟨_, h1⟩
    · have hi' : i ∈ is := (List.mem_cons.mp hi).resolve_left (fun he => hji he.symm)
      rcases hcase with ⟨_, h1⟩ | ⟨c, _, _, h1⟩
      · exact tearAll_clean live is p hn2 h1 hi' ha
      · exact tearAll_clean live is _ hn2 h1 hi' ((add_atts_other hji _).trans ha)

omit [Subsingleton H] in
theorem tearAll_kept (live : Bool) : ∀ (is : List Nat) (p : Page V H),
    (tearAll O live is p).1.sc = p.sc ∧ (tearAll O live is p).1.inst = p.inst ∧ (tearAll O live is p).1.gen = p.gen
  | [], _ => ⟨rfl, rfl, rfl⟩
  | j :: is, p => by
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_kept live is p
    · exact tearAll_kept live is { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs }
    · exact ⟨rfl, rfl, rfl⟩

theorem remove_sim (live : Bool) {p q : Page V H} (h : Sim i p q) (hc : Clean (remove O live p)) :
    Clean (remove O live q) ∧ Sim i (remove O live p).1 (remove O live q).1 := by
  by_cases hg : p.phase = .gone
  · rw [show remove O live p = (p, none) from ite_eq_left hg,
      show remove O live q = (q, none) from ite_eq_left (h.phase.trans hg)]
    exact ⟨⟨rfl, h.handled⟩, h⟩
  · obtain ⟨a, ha, hq⟩ := h.tag
    have hall : q.all = [0] := by unfold Page.all; rw [hq]; rfl
    have h1 := remove_exact hg hc.1 ha
    have hr : remove O live p = tearAll O live p.all { p with phase := .gone } := ite_eq_right hg
    obtain ⟨k1, k2, k3⟩ := tearAll_kept (O := O) live p.all { p with phase := .gone }
    obtain ⟨h0, h2⟩ := tearAll_clean live p.all { p with phase := .gone } (all_nodup p) (hr ▸ hc) (mem_all ha) ha
    have hrq : remove O live q = (({ q with phase := .gone } : Page V H).add 0
        (tearTag O (hostH q.sc) a q.heap), none) := by
      rw [show remove O live q = tearAll O live q.all { q with phase := .gone } from
        ite_eq_right (by rw [h.phase]; exact hg), hall]
      have he : (tearTag O (hostH q.sc) a q.heap).err = none := by
        rw [h.sc, Subsingleton.elim q.heap h0]; exact h2
      have ha0 : q.atts[0]? = some a := by rw [hq]; rfl
      unfold tearAll
      simp only [ha0, he]
      rfl
    rw [hrq]
    refine ⟨⟨rfl, h.handled⟩, ⟨?_, ?_, ?_, ?_, h.handled, ⟨_, h1.1, ?_⟩, ?_⟩⟩
    · rw [hr, k1]; exact h.sc
    · rw [remove_phase]; rfl
    · rw [hr, k2]; exact h.inst
    · rw [hr, k3]; exact h.gen
    · show q.atts.set 0 _ = _
      rw [hq]; rfl
    · show q.log ++ Page.mark { q with phase := .gone } 0 (callClean O (hostH q.sc) a.cleanup? q.heap).2.1 = _
      rw [h1.2, callClean_evs, List.map_append, ← h.log]
      congr 1
      unfold Page.mark
      rw [List.map_map, h.inst]
      apply List.map_congr_left
      intro e _
      simp [Entry.alone]

theorem step_sim {p q : Page V H} (h : Sim i p q) (o : Op V) (hc : Clean (step O b T el p o)) :
    Clean (step O b T el q (o.alone i)) ∧ Sim i (step O b T el p o).1 (step O b T el q (o.alone i)).1 := by
  cases o with
  | remove => exact remove_sim b h hc
  | unmount => exact remove_sim false h hc
  | change sc re rr =>
    by_cases hs : p.phase = .shown
    · have hsq := h.phase.trans hs
      cases hu : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc [T.node] p.inst with
      | error x =>
        have heq : step O b T el p (.change sc re rr) = fail O b { p with sc := sc, gen := p.gen + 1 } x := by
          unfold step; simp only [hs, ite_true, hu]
        rw [heq] at hc; exact absurd hc fail_unclean
      | ok is =>
        have hu' : update T.prog (ctxOf O ⟨q.heap, T.settled⟩) (q.gen + 1) T.fuel [] sc [T.node] q.inst = .ok is := by
          rw [Subsingleton.elim q.heap p.heap, h.gen, h.inst]; exact hu
        have h0 : Sim i { p with sc := sc, gen := p.gen + 1, inst := is } { q with sc := sc, gen := q.gen + 1, inst := is } :=
          ⟨rfl, h.phase, rfl, by rw [h.gen], h.handled, h.tag, h.log⟩
        have hp1 : ({ p with sc := sc, gen := p.gen + 1, inst := is } : Page V H).phase ≠ .gone := shown_ne hs
        have hf : Fine (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is }) := by
          refine Classical.byContradiction fun hf => ?_
          rw [change_failed hs hu hf] at hc
          exact hf (clean_fine hp1 hc)
        rw [change_flush hs hu hf] at hc ⊢
        have hc1 : Clean (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is }) :=
          ⟨hf.1, pass_handled _ _ hc.2⟩
        obtain ⟨g1, g2⟩ := pass_sim (sel' := fun j _ => (fun _ => re i) j) (fun _ => rfl) h0 hp1 hc1
        have hph : (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is }).1.phase = .shown :=
          (pass_same _ _ hf).2.2.trans hs
        have hfq : Fine (evalAll O b (fun _ => re i) { q with sc := sc, gen := q.gen + 1, inst := is }) :=
          clean_fine (shown_ne hsq) g1
        show Clean (step O b T el q (.change sc (fun _ => re i) (fun _ => rr i))) ∧ _
        rw [show step O b T el q (Op.alone i (.change sc re rr)) = _ from change_flush hsq hu' hfq,
          show step O b T el q (.change sc (fun _ => re i) (fun _ => rr i)) = _ from change_flush hsq hu' hfq]
        exact pass_sim (sel' := fun j a => a.child.any (fun c => c.due || (fun _ => rr i) j)) (fun _ => rfl) g2
          (shown_ne hph) hc
    · have hsq : q.phase ≠ .shown := by rw [h.phase]; exact hs
      have h1 : step O b T el p (.change sc re rr) = ({ p with sc := sc }, none) := by
        unfold step; simp only [hs, ite_false]
      have h2 : step O b T el q (Op.alone i (.change sc re rr)) = ({ q with sc := sc }, none) := by
        unfold step Op.alone; simp only [hsq, ite_false]
      rw [h1, h2]
      exact ⟨⟨rfl, h.handled⟩, ⟨rfl, h.phase, h.inst, h.gen, h.handled, h.tag, h.log⟩⟩

theorem steps_sim : ∀ (ops : List (Op V)) {p q : Page V H}, Sim i p q →
    (∀ x ∈ (steps O b T el p ops).2, x = none) → (steps O b T el p ops).1.handled = [] →
    (∀ x ∈ (steps O b T el q (ops.map (Op.alone i))).2, x = none) ∧
      Sim i (steps O b T el p ops).1 (steps O b T el q (ops.map (Op.alone i))).1
  | [], _, _, h, _, _ => ⟨fun x hx => (by cases hx), h⟩
  | o :: os, p, q, h, hn, hh => by
    obtain ⟨h1, h2⟩ := step_sim h o ⟨hn _ List.mem_cons_self, steps_handled os _ hh⟩
    obtain ⟨h3, h4⟩ := steps_sim os h2 (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hh
    refine ⟨fun x hx => ?_, h4⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.1
    · exact h3 x hx

theorem mount_sim {e : Js} (he : exprs[i]? = some e) (hc : Clean (mountPage O b T el exprs sc h)) :
    Clean (mountPage O b T el [e] sc h) ∧
      Sim i (mountPage O b T el exprs sc h).1 (mountPage O b T el [e] sc h).1 := by
  have h2 : (create O b T exprs sc h).2 = none := by
    unfold mountPage at hc
    dsimp only at hc
    split at hc
    · assumption
    · exact hc.1
  have h3 : (create O b T exprs sc h).1.handled = [] := by
    unfold mountPage at hc
    dsimp only at hc
    split at hc
    · exact pass_handled _ { (create O b T exprs sc h).1 with phase := .shown } hc.2
    · exact hc.2
  cases hm : mount T.prog (ctxOf O ⟨h, T.settled⟩) 0 T.fuel [] sc [T.node] with
  | error x =>
    have heq : create O b T exprs sc h = fail O b (start O exprs sc h) x := by unfold create; simp only [hm]
    rw [heq] at h2 h3
    exact absurd ⟨h2, h3⟩ fail_unclean
  | ok is =>
    have heq : ∀ l, create O b T l sc h = evalAll O b (fun _ => true) { start O l sc h with inst := is } := by
      intro l; unfold create; simp only [hm]
    have h0 : Sim i { start O exprs sc h with inst := is } { start O [e] sc h with inst := is } := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨⟨e, O.undefined, none⟩, ?_, rfl⟩, rfl⟩
      show (exprs.map _)[i]? = _
      rw [List.getElem?_map, he]; rfl
    have hb : ({ start O exprs sc h with inst := is } : Page V H).phase ≠ .gone := by intro h; cases h
    have hc1 : Clean (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }) := by
      rw [← heq]; exact ⟨h2, h3⟩
    have hf := clean_fine hb hc1
    obtain ⟨g1, g2⟩ := pass_sim (sel' := fun j _ => (fun _ => true) j) (fun _ => rfl) h0 hb hc1
    have hph : (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1.phase = .built :=
      (pass_same _ _ hf).2.2
    have k1 : mountPage O b T el exprs sc h = flush O b el (fun _ => false)
        { (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1 with phase := .shown } :=
      mount_flush (by rw [heq, ← hc1.1]) hph
    have k2 : mountPage O b T el [e] sc h = flush O b el (fun _ => false)
        { (evalAll O b (fun _ => true) { start O [e] sc h with inst := is }).1 with phase := .shown } :=
      mount_flush (by rw [heq]; exact Prod.ext rfl g1.1) (g2.phase.trans hph)
    rw [k1] at hc ⊢
    rw [k2]
    have g3 : Sim i
        { (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1 with phase := .shown }
        { (evalAll O b (fun _ => true) { start O [e] sc h with inst := is }).1 with phase := .shown } :=
      ⟨g2.sc, rfl, g2.inst, g2.gen, g2.handled, g2.tag, g2.log⟩
    exact pass_sim (sel' := fun j a => a.child.any (fun c => c.due || (fun _ => false) j)) (fun _ => rfl)
      g3 (by intro h; cases h) hc

/-- **attach.multiple**: in a page without exceptions the events of the attach tag at position `i` are
    those of the page whose element has this attach tag alone, with the same operations: the other attach
    tags, also those whose expressions evaluate to the same function, change neither its calls nor its
    cleanups. (The calls of an oracle whose heap has only one state leave nothing behind; otherwise
    attachments can influence each other through what they write. What each attach tag does for any oracle,
    and with exceptions, is stated tag by tag by the other theorems.) -/
theorem attach_multiple {e : Js} (he : exprs[i]? = some e) (ops : List (Op V))
    (hn : ∀ x ∈ (run O b T el exprs sc h ops).2, x = none) (hh : (run O b T el exprs sc h ops).1.handled = []) :
    (run O b T el [e] sc h (ops.map (Op.alone i))).1.log =
        (proj i (run O b T el exprs sc h ops).1.log).map Entry.alone ∧
      ∀ x ∈ (run O b T el [e] sc h (ops.map (Op.alone i))).2, x = none := by
  obtain ⟨h1, h2⟩ := mount_sim he ⟨hn _ List.mem_cons_self, steps_handled ops _ hh⟩
  obtain ⟨h3, h4⟩ := steps_sim (b := b) (T := T) (el := el) ops h2 (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hh
  refine ⟨h4.log, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h1.1
  · exact h3 x hx

end SvelteRender.Pkg14ElementDirectives07
