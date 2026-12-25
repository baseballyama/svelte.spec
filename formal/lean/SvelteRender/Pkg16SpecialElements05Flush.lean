/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: what a flush does to a binding of
  `svelte:window` or `svelte:document`, whatever the effects of the program do in it.

  * `ro_flush`: the variable of a read-only binding is the property at the end of the flush in
    which the element is instantiated (sec-createwindowbinding step 4.a);
  * `init_flush`: in the flush in which a scroll binding is created, it does not scroll the window,
    and its variable is the position that its effect of step 6 read;
  * `write_flush`: in a flush that starts when the binding does not consider the window to be
    scrolling, the binding calls `scrollTo` at most once, and it does so if its effect of step 7
    last read a value that is new and neither undefined nor null;
  * `calm_flush`: while the binding considers the window to be scrolling, a flush does not scroll it.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements05Inv

namespace SvelteRender.Pkg16SpecialElements05

open SvelteReactivity

set_option linter.unusedSectionVars false

section
variable {A : App} (hw : A.WF)
include hw

/-! ## Moves and one effect, one variable, one property -/

/-- What a move does to the record of an effect `x` with a role that does not run in it. -/
inductive Nr (x : Nat) (a b : St W) : Prop
  | keep : b.dead x = a.dead x → b.effRan x = a.effRan x → b.effDeps x = a.effDeps x → cnt x b = cnt x a → Nr x a b
  | gone : b.dead x = true → cnt x b = cnt x a → Nr x a b
  | new : a.dead x = true → cnt x b = cnt x a + 1 → b.effRan x = false → Nr x a b

/-- The run of the effect `e`, which has a role. -/
structure Run (e : Nat) (a b : St W) : Prop where
  role : A.role e ≠ .prog
  alive : a.dead e = false
  dirty : A.role e ≠ .elem → a.effStatus e ≠ .clean
  kids : ∀ k, k < A.nB → (A.b k).p.isScroll = true → (A.b k).inst = e →
    a.dead (A.b k).r = true ∧ a.dead (A.b k).u = true
  val : b.src.val = rv (A.graph.eff e) (before A e a)
  dead : b.dead = a.dead
  cnt : ∀ x, cnt x b = cnt x a
  deps : (b.effDeps e).map (fun d => (d.sig, d.val)) = tracked A e (before A e a)
  ran : b.effRan e = true
  oth : ∀ x, x ≠ e → Nr x a b

/-- A move is the run of an effect with a role, or no such effect runs in it and it only writes
    what the program may write. -/
inductive Kind (Q : Nat → W → Prop) (a b : St W) : Prop
  | run (e : Nat) : Run (A := A) e a b → Kind Q a b
  | rest : (∀ x, A.role x ≠ .prog → Nr x a b) → (∀ c, (∀ k, c ≠ .lis k) → cel b c = cel a c) →
      (∀ i, vr b i = vr a i ∨ ∃ v, Q (var i) v ∧ vr b i = v) → Kind Q a b

omit hw in
theorem kind_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) : Kind (A := A) Q a b := by
  cases m with
  | same hv hd hc ho _ =>
    exact .rest (fun x _ => .keep (by rw [hd]) (ho.ran _ (fun h => h)) (ho.deps _ (fun h => h)) (cnt_of_cr hc))
      (fun c _ => by unfold cel; rw [hv]) (fun i => .inl (by unfold vr; rw [hv]))
  | uset i v hi hq hv hd hc ho _ =>
    refine .rest (fun x _ => .keep (by rw [hd]) (ho.ran _ (fun h => h)) (ho.deps _ (fun h => h)) (cnt_of_cr hc))
      (fun c _ => by unfold cel; rw [hv, fset_ne _ _ (by have := ix_odd c; omega)]) (fun j => ?_)
    by_cases hj : var j = i
    · subst hj; exact .inr ⟨v, hq, by unfold vr; rw [hv]; simp⟩
    · exact .inl (by unfold vr; rw [hv, fset_ne _ _ hj])
  | kill e hv hd hc ho _ _ _ _ _ =>
    refine .rest (fun x _ => ?_) (fun c h => by unfold cel; rw [hv]; exact before_cell e a c h)
      (fun i => .inl (by unfold vr; rw [hv]; exact before_var e a i))
    by_cases he : x = e
    · subst he; exact .gone (by rw [hd]; simp) (cnt_of_cr hc)
    · exact .keep (by rw [hd, fset_ne _ _ he]) (ho.ran _ he) (ho.deps _ he) (cnt_of_cr hc)
  | fresh e hda _ hv hd hc ho _ hr _ _ _ =>
    refine .rest (fun x _ => ?_) (fun c _ => by unfold cel; rw [hv]) (fun i => .inl (by unfold vr; rw [hv]))
    by_cases he : x = e
    · subst he; exact .new hda (by rw [cnt_create hc]; simp) hr
    · exact .keep (by rw [hd, fset_ne _ _ he]) (ho.ran _ he) (ho.deps _ he)
        (by rw [cnt_create hc, ite_eq_right (Ne.symm he)]; rfl)
  | prun e he hv hd hc ho _ =>
    refine .rest (fun x hx => ?_) (fun c _ => by unfold cel; rw [hv]) (fun i => .inl (by unfold vr; rw [hv]))
    have hne : x ≠ e := fun h => by rw [h] at hx; exact hx he
    exact .keep (by rw [hd]) (ho.ran _ hne) (ho.deps _ hne) (cnt_of_cr hc)
  | role e he hda hcl hk hv hd hc ho hdeps hran _ _ _ _ =>
    exact .run e ⟨he, hda, hcl, hk, hv, hd, fun _ => cnt_of_cr hc, hdeps, hran, fun x hx =>
      .keep (by rw [hd]) (ho.ran _ hx) (ho.deps _ hx) (cnt_of_cr hc)⟩

/-- A property that is not a scroll position does not change (svelte-window.bind.readonly). -/
theorem prop_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (p : HProp) (hp : p.isScroll = false) :
    cel b (.prop p) = cel a (.prop p) := by
  refine mv_cell hw m _ (by simp) (fun e he hv => ?_)
  unfold cel; rw [hv]
  refine role_cell hw e he a _ (by simp) (by simp) (by simp) (fun _ _ => ⟨?_, ?_⟩) (by simp) <;>
    (intro h; cases h; cases hp)

/-- The variable of a binding in the run of an effect with a role. -/
theorem var_run {e : Nat} {a b : St W} (h : Run (A := A) e a b) (k : Nat) (hk : k < A.nB) :
    (vr b (A.b k).x = vr a (A.b k).x ∧ ¬ (e = (A.b k).inst ∧ (A.b k).p.isScroll = false) ∧ A.role e ≠ .usr k) ∨
    (((e = (A.b k).inst ∧ (A.b k).p.isScroll = false) ∨ A.role e = .usr k) ∧
      vr b (A.b k).x = cel a (.prop (A.b k).p)) := by
  have hb := before_var (A := A) e a (A.b k).x
  cases hr : A.role e with
  | prog => exact absurd hr h.role
  | elem =>
    by_cases ho : k ∈ A.own e ∧ (A.b k).p.isScroll = false
    · refine .inr ⟨.inl ⟨((mem_own A).mp ho.1).2.symm, ho.2⟩, ?_⟩
      unfold vr; rw [h.val]; simp only [App.graph, hr]
      rw [rv_setup_var A k ho.2 _ _ ho.1 (fun j hj h => hw.inj j k ((mem_own A).mp hj).1 hk h)]
      exact before_cell e a _ (by simp)
    · refine .inl ⟨?_, fun h => ho ⟨(mem_own A).mpr ⟨hk, h.1.symm⟩, h.2⟩, by simp⟩
      unfold vr; rw [h.val]; simp only [App.graph, hr]
      rw [rv_setup_ne]
      · exact hb
      · rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨hs, h'⟩⟩
        · exact var_ne_ix _ _ h'
        · exact var_ne_ix _ _ h'
        · exact var_ne_ix _ _ h'
        · have := hw.inj k j hk ((mem_own A).mp hj).1 (var_inj.mp h')
          subst this; exact ho ⟨hj, hs⟩
  | scr j =>
    refine .inl ⟨?_, (fun h => by rw [h.1, (hw.inst k hk).1] at hr; cases hr), by simp⟩
    unfold vr; rw [h.val]; simp only [App.graph, hr, rv_scr]
    split
    · rw [fset_ne _ _ (var_ne_ix _ _)]; exact hb
    · split
      · exact hb
      · simp only [scrolled]
        rw [fset_ne _ _ (var_ne_ix _ _), fset_ne _ _ (var_ne_ix _ _), fset_ne _ _ (var_ne_ix _ _),
          fset_ne _ _ (var_ne_ix _ _), fset_ne _ _ (var_ne_ix _ _)]; exact hb
  | usr j =>
    obtain ⟨hj, _, _⟩ := hw.usr e j hr
    by_cases hjk : j = k
    · subst hjk
      refine .inr ⟨.inr rfl, ?_⟩
      unfold vr; rw [h.val]; simp only [App.graph, hr, rv_usr, fset_same]
      exact before_cell e a _ (by simp)
    · refine .inl ⟨?_, (fun h => by rw [h.1, (hw.inst k hk).1] at hr; cases hr), by simp [hjk]⟩
      unfold vr; rw [h.val]; simp only [App.graph, hr, rv_usr]
      rw [fset_ne _ _ (fun h => hjk (hw.inj k j hk hj (var_inj.mp h)).symm), fset_ne _ _ (var_ne_ix _ _),
        fset_ne _ _ (var_ne_ix _ _), fset_ne _ _ (var_ne_ix _ _)]; exact hb
  | txt j i =>
    refine .inl ⟨?_, (fun h => by rw [h.1, (hw.inst k hk).1] at hr; cases hr), by simp⟩
    unfold vr; rw [h.val]; simp only [App.graph, hr, rv_txt]
    rw [fset_ne _ _ (var_ne_ix _ _)]; exact hb

/-- An instance that runs clears the mark of its scroll bindings; no other effect clears a mark. -/
theorem scr_run {e : Nat} {a b : St W} (h : Run (A := A) e a b) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (h1 : A.role e ≠ .scr k) (h2 : A.role e ≠ .usr k) :
    cel b (.scr k) = cel a (.scr k) ∨ (a.dead (A.b k).r = true ∧ a.dead (A.b k).u = true) := by
  by_cases ho : (A.b k).inst = e
  · exact .inr (h.kids k hk hs ho)
  · refine .inl ?_
    unfold cel; rw [h.val]
    refine role_cell hw e h.role a _ (by simp) (fun j hj => ⟨by simp, ?_⟩) (fun j hj => ⟨?_, by simp, by simp⟩)
      (by simp) (by simp)
    · intro hc; cases hc
      rcases hj with ⟨_, h', _⟩ | h'
      · exact ho ((mem_own A).mp h').2
      · exact h1 h'
    · intro hc; cases hc
      rcases hj with h' | h'
      · exact h1 h'
      · exact h2 h'

/-! ## The read-only bindings -/

/-- **The instantiation of a read-only binding.** In a flush from a state in which the instance
    has not run, if the program does not assign the variable in it, the variable is the property
    when the flush ends with the instance there. -/
theorem ro_flush {a b : St W} (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = false)
    (s : Steps A (fun i _ => i ≠ var (A.b k).x) a b)
    (h : ¬ Alive A k a ∨ vr a (A.b k).x = cel a (.prop (A.b k).p)) :
    cel b (.prop (A.b k).p) = cel a (.prop (A.b k).p) ∧
      (¬ Alive A k b ∨ vr b (A.b k).x = cel a (.prop (A.b k).p)) := by
  refine s.keep (I := fun st => cel st (.prop (A.b k).p) = cel a (.prop (A.b k).p) ∧
    (¬ Alive A k st ∨ vr st (A.b k).x = cel a (.prop (A.b k).p))) (fun c d m ⟨h1, h2⟩ => ?_) ⟨rfl, h⟩
  refine ⟨(prop_mv hw m _ hs).trans h1, ?_⟩
  have hinst := (hw.inst k hk).1
  have nr : Nr (A.b k).inst c d → vr d (A.b k).x = vr c (A.b k).x →
      ¬ Alive A k d ∨ vr d (A.b k).x = cel a (.prop (A.b k).p) := by
    intro hn hv
    rcases h2 with h2 | h2
    · cases hn with
      | keep e1 e2 _ _ => exact .inl (by unfold Alive at *; rw [e1, e2]; exact h2)
      | gone e1 _ => exact .inl (by unfold Alive; rw [e1]; simp)
      | new _ _ e2 => exact .inl (by unfold Alive; rw [e2]; simp)
    · exact .inr (hv.trans h2)
  cases kind_mv m with
  | rest r1 _ r3 =>
    rcases r3 (A.b k).x with hv | ⟨v, hv, _⟩
    · exact nr (r1 _ (by rw [hinst]; simp)) hv
    · exact absurd rfl hv
  | run e hr =>
    rcases var_run hw hr k hk with ⟨hv, hne, _⟩ | ⟨_, hv⟩
    · exact nr (hr.oth _ (fun h => hne ⟨h.symm, hs⟩)) hv
    · exact .inr (hv.trans h1)

/-! ## The scroll bindings -/

/-- An entry of the history that is a call of `scrollTo` by the binding `k`. -/
def isCall (k : Nat) : Act → Bool
  | .call j _ _ _ => decide (j = k)
  | _ => false

/-- The calls of `scrollTo` by the binding `k` in a history. -/
def calls (k : Nat) (l : List Act) : List Act := l.filter (isCall k)

omit hw in
theorem calls_append (k : Nat) (l l' : List Act) : calls k (l ++ l') = calls k l ++ calls k l' :=
  List.filter_append ..

/-- An entry that a flush adds to the history: the initial read or a call of a scroll binding. -/
def Of (A : App) (x : Act) : Prop := ∃ j, j < A.nB ∧ (A.b j).p.isScroll = true ∧
  ((∃ t v, x = .read j t v) ∨ ∃ t y z, x = .call j t y z)

/-- `new` is what the effects have added to the history, and the position of the window follows. -/
def Added (a s : St W) (new : List Act) : Prop :=
  hst s = hst a ++ new ∧ posOf s = posAt A (posOf a) new ∧ ∀ x ∈ new, Of A x

omit hw in
theorem Added.trans {a s s' : St W} {l l' : List Act} (h : Added (A := A) a s l) (h' : Added (A := A) s s' l') :
    Added (A := A) a s' (l ++ l') :=
  ⟨by rw [h'.1, h.1, List.append_assoc], by rw [h'.2.1, h.2.1]; simp [posAt, List.foldl_append],
    fun x hx => (List.mem_append.mp hx).elim (h.2.2 x) (h'.2.2 x)⟩

/-- What a move means for a scroll binding: its effect of step 6 runs; its effect of step 7 runs
    and calls `scrollTo`; or neither, and then what is added to the history (`ext`) is not a call of
    the binding, and only the program assigns the variable. -/
inductive Km (Q : Nat → W → Prop) (k : Nat) (a b : St W) : Prop
  | read : a.dead (A.b k).u = false → a.effStatus (A.b k).u ≠ .clean → b.dead = a.dead →
      Added (A := A) a b [.read k (clock a) (axis (A.b k).p (posOf a))] →
      (vr b (A.b k).x).v = axis (A.b k).p (posOf a) → cel b (.scr k) = flag true → Km Q k a b
  | call : a.dead (A.b k).r = false → a.effStatus (A.b k).r ≠ .clean → cel a (.first k) ≠ flag true →
      cel a (.scr k) ≠ flag true → (vr a (A.b k).x).v.nullish = false →
      Added (A := A) a b [.call k (clock a) (scrollArgs (A.b k).p (vr a (A.b k).x).v (posOf a).1 (posOf a).2).1
            (scrollArgs (A.b k).p (vr a (A.b k).x).v (posOf a).1 (posOf a).2).2] →
      vr b (A.b k).x = vr a (A.b k).x → cel b (.scr k) = flag true →
      (∀ x, cnt x b = cnt x a) → b.dead = a.dead → Nr (A.b k).u a b → Km Q k a b
  | rest (ext : List Act) : Added (A := A) a b ext → calls k ext = [] →
      (vr b (A.b k).x = vr a (A.b k).x ∨ ∃ v, Q (var (A.b k).x) v ∧ vr b (A.b k).x = v) →
      (cel b (.scr k) = cel a (.scr k) ∨
        (a.dead (A.b k).r = true ∧ a.dead (A.b k).u = true ∧ b.dead = a.dead)) →
      Nr (A.b k).u a b →
      (Nr (A.b k).r a b ∨ (b.dead = a.dead ∧ (∀ x, cnt x b = cnt x a) ∧
        (b.effDeps (A.b k).r).map (fun d => d.val) = [vr a (A.b k).x] ∧
        (cel a (.first k) = flag true ∨ cel a (.scr k) = flag true ∨ (vr a (A.b k).x).v.nullish = true))) →
      Km Q k a b

theorem km_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) : Km (A := A) Q k a b := by
  have hrr := (hw.r k hk hs).1
  have hru := (hw.u k hk hs).1
  have hpos : (cel a (.prop (A.b k).p)).v = axis (A.b k).p (posOf a) := by
    unfold axis posOf
    cases hp : (A.b k).p <;> simp [hp, HProp.isScroll] at hs ⊢
  cases kind_mv m with
  | rest r1 r2 r3 =>
    exact .rest [] ⟨by unfold hst; rw [r2 _ (by simp)]; simp, by
      unfold posOf; rw [r2 _ (by simp), r2 _ (by simp)]; rfl, by simp⟩ rfl (r3 _) (.inl (r2 _ (by simp)))
      (r1 _ (by rw [hru]; simp)) (.inl (r1 _ (by rw [hrr]; simp)))
  | run e h =>
    have val : ∀ c, cel b c = rv (A.graph.eff e) (before A e a) (ix c) := fun c => by unfold cel; rw [h.val]
    by_cases hu : A.role e = .usr k
    · have he := (hw.usr e k hu).2.2
      subst he
      have hv : vr b (A.b k).x = cel a (.prop (A.b k).p) := by
        rcases var_run hw h k hk with ⟨_, _, h'⟩ | ⟨_, h'⟩
        · exact absurd hu h'
        · exact h'
      refine .read h.alive (h.dirty (by rw [hu]; simp)) h.dead ⟨?_, ?_, fun x hx => ⟨k, hk, hs, .inl ⟨_, _, List.mem_singleton.mp hx⟩⟩⟩ (by rw [hv]; exact hpos) ?_
      · unfold hst; rw [val]; simp only [App.graph, hu, rv_usr]
        rw [fset_ne _ _ (ix_ne_var _ _), fset_same, before_cell _ a _ (by simp), before_cell _ a _ (by simp),
          before_cell _ a _ (by simp), hpos]; rfl
      · unfold posOf; rw [val, val]; simp only [App.graph, hu, rv_usr]
        rw [fset_ne _ _ (ix_ne_var _ _), fset_ne _ _ (ix_ne_var _ _)]
        simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, before_cell _ a (.prop _) (by simp)]; rfl
      · rw [val]; simp only [App.graph, hu, rv_usr]
        rw [fset_ne _ _ (ix_ne_var _ _)]
        simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, ite_true]
    · have hnu : Nr (A.b k).u a b := h.oth _ (fun hc => hu (by rw [← hc]; exact hru))
      have hvar : vr b (A.b k).x = vr a (A.b k).x := by
        rcases var_run hw h k hk with ⟨h', _, _⟩ | ⟨h' | h', _⟩
        · exact h'
        · rw [hs] at h'; cases h'.2
        · exact absurd h' hu
      by_cases hr : A.role e = .scr k
      · have he := (hw.scr e k hr).2.2
        subst he
        have b1 : before A (A.b k).r a (ix (.first k)) = cel a (.first k) := before_cell _ a _ (by simp)
        have b2 : before A (A.b k).r a (ix (.scr k)) = cel a (.scr k) := before_cell _ a _ (by simp)
        have b3 : before A (A.b k).r a (var (A.b k).x) = vr a (A.b k).x := before_var _ a _
        have hdeps : (b.effDeps (A.b k).r).map (fun d => d.val) = [vr a (A.b k).x] := by
          have := congrArg (List.map Prod.snd) h.deps
          rw [List.map_map] at this
          simp only [tracked, hr, b3] at this
          exact this
        by_cases hq : cel a (.first k) = flag true ∨ cel a (.scr k) = flag true ∨ (vr a (A.b k).x).v.nullish = true
        · have hc : ∀ c, (∀ j, c ≠ .lis j) → c ≠ .first k → cel b c = cel a c := by
            intro c c1 c2
            rw [val]; simp only [App.graph, hr, rv_scr, b1, b2, b3]
            split
            · simp only [fset_apply, ix_inj, c2, ite_false]; exact before_cell _ a _ c1
            · rename_i hf
              rw [ite_eq_left (hq.resolve_left hf)]; exact before_cell _ a _ c1
          exact .rest [] ⟨by unfold hst; rw [hc _ (by simp) (by simp)]; simp, by
            unfold posOf; rw [hc _ (by simp) (by simp), hc _ (by simp) (by simp)]; rfl, by simp⟩ rfl (.inl hvar)
            (.inl (hc _ (by simp) (by simp))) hnu (.inr ⟨h.dead, h.cnt, hdeps, hq⟩)
        · rw [not_or, not_or] at hq
          obtain ⟨q1, q2, q3⟩ := hq
          have val' : ∀ c, cel b c = scrolled A k (before A (A.b k).r a) (ix c) := by
            intro c; rw [val]; simp only [App.graph, hr, rv_scr, b1, b2, b3, q1, ite_false]
            rw [ite_eq_right (by rw [not_or]; exact ⟨q2, q3⟩)]
          simp only [scrolled, b3, before_cell _ a (.prop _) (by simp), before_cell _ a .now (by simp),
            before_cell _ a .hist (by simp)] at val'
          refine .call h.alive (h.dirty (by rw [hr]; simp)) q1 q2 (by simpa using q3) ⟨?_, ?_, fun x hx => ⟨k, hk, hs, .inr ⟨_, _, _, List.mem_singleton.mp hx⟩⟩⟩ hvar ?_ h.cnt h.dead hnu
          · unfold hst; rw [val']
            simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, ite_true]; rfl
          · unfold posOf; rw [val', val']
            simp only [fset_apply, ix_inj, reduceCtorEq, Cell.prop.injEq, ite_false, ite_true]; rfl
          · rw [val']
            simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, ite_true]
      · have hscr : cel b (.scr k) = cel a (.scr k) ∨
            (a.dead (A.b k).r = true ∧ a.dead (A.b k).u = true ∧ b.dead = a.dead) :=
          (scr_run hw h k hk hs hr hu).imp id (fun h' => ⟨h'.1, h'.2, h.dead⟩)
        have hnr : Nr (A.b k).r a b := h.oth _ (fun hc => hr (by rw [← hc]; exact hrr))
        cases win_role hw e h.role a b h.alive h.val with
        | none h1 h2 _ _ =>
          exact .rest [] ⟨by rw [h1]; simp, by rw [h2]; rfl, by simp⟩ rfl (.inl hvar) hscr hnu (.inl hnr)
        | act j x hj _ h1 _ h3 _ _ _ _ h7 =>
          have hjk : j ≠ k := by
            intro hjk; subst hjk
            rcases h7 with ⟨e', he', hr', _⟩ | ⟨e', he', hr', _⟩
            · subst he'; exact hr hr'
            · subst he'; exact hu hr'
          refine .rest [x] ⟨h1, h3, fun y hy => by
            rw [List.mem_singleton.mp hy]
            rcases h7 with ⟨_, _, hr', _, _, _, _, hx⟩ | ⟨_, _, hr', hx⟩
            · exact ⟨j, hj, (hw.scr _ j hr').2.1, .inr ⟨_, _, _, hx⟩⟩
            · exact ⟨j, hj, (hw.usr _ j hr').2.1, .inl ⟨_, _, hx⟩⟩⟩ ?_ (.inl hvar) hscr hnu (.inl hnr)
          rcases h7 with ⟨_, _, _, _, _, _, _, hx⟩ | ⟨_, _, _, hx⟩ <;> rw [hx] <;> simp [calls, isCall, hjk]

/-- An effect of the binding that is clean after its run stays clean while the variable is not
    assigned. -/
theorem clean_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (hsh : Shown A a) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (hQ : ∀ v, ¬ Q (var (A.b k).x) v) (hus : Usr A a) (hnu : Nr (A.b k).u a b)
    (h1 : a.effRan (A.b k).r = true) (h2 : a.effStatus (A.b k).r = .clean) :
    b.effRan (A.b k).r = false ∨ b.effStatus (A.b k).r = .clean := by
  obtain ⟨hrole, _, _, _⟩ := hw.r k hk hs
  obtain ⟨d, hd, hds⟩ := (hsh (A.b k).r).1 k hrole h1
  have off : ∀ Z : Nat → Prop, ¬ Z (var (A.b k).x) → Off a (A.b k).r Z := by
    intro Z hZ d' hd'; rw [hd, List.mem_singleton] at hd'; subst hd'; exact ⟨_, hds, hZ⟩
  cases m with
  | same _ _ _ _ hc => exact .inr (hc _ h2)
  | uset i v _ hq _ _ _ _ hc =>
    exact .inr (hc _ h2 (off _ (fun h => by subst h; exact hQ v hq)))
  | kill e _ _ _ _ _ _ _ _ hc => exact .inr (hc _ h2 (off _ (fun h => h)))
  | fresh e _ _ _ _ _ _ _ hr _ _ hc =>
    by_cases he : (A.b k).r = e
    · subst he; exact .inl hr
    · exact .inr (hc _ he h2)
  | prun e he _ _ _ _ hc =>
    exact .inr (hc _ (fun h => by rw [h] at hrole; rw [hrole] at he; cases he) h2)
  | role e he hda hcl _ _ hdd _ _ _ hran _ _ hcl' hc =>
    by_cases hre : (A.b k).r = e
    · subst hre; exact .inr hcl'
    · refine .inr (hc _ hre h2 (off _ ?_))
      unfold Asg
      cases hr : A.role e with
      | usr j =>
        intro h
        have := hw.inj k j hk (hw.usr e j hr).1 (var_inj.mp h)
        subst this
        have he := (hw.usr e k hr).2.2
        subst he
        cases hnu with
        | keep _ e1 _ _ => exact hcl (by rw [hr]; simp) (hus _ k hr (by rw [← e1]; exact hran)).1
        | gone e1 _ => rw [hdd, hda] at e1; cases e1
        | new e1 _ _ => rw [hda] at e1; cases e1
      | elem =>
        rintro ⟨j, hj, _, hjs, h⟩
        have := hw.inj k j hk hj (var_inj.mp h); subst this; rw [hs] at hjs; cases hjs
      | prog => exact fun h => h
      | scr _ => exact fun h => h
      | txt _ _ => exact fun h => h

omit hw in
/-- The first run of an effect leaves it clean. -/
theorem ran_clean {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (x : Nat)
    (h1 : a.effRan x = false) (h2 : b.effRan x = true) (hx : A.role x ≠ .prog) : b.effStatus x = .clean := by
  have no : ¬ b.effRan x = a.effRan x := fun h => by rw [h, h1] at h2; cases h2
  cases m with
  | same _ _ _ ho _ => exact absurd (ho.ran _ (fun h => h)) no
  | uset i v _ _ _ _ _ ho _ => exact absurd (ho.ran _ (fun h => h)) no
  | kill e _ _ _ ho _ hr _ _ _ =>
    by_cases he : x = e
    · subst he; exact absurd hr no
    · exact absurd (ho.ran _ he) no
  | fresh e _ _ _ _ _ ho _ hr _ _ _ =>
    by_cases he : x = e
    · subst he; rw [hr] at h2; cases h2
    · exact absurd (ho.ran _ he) no
  | prun e he _ _ _ ho _ =>
    exact absurd (ho.ran _ (fun h => by rw [h] at hx; exact hx he)) no
  | role e _ _ _ _ _ _ _ ho _ _ _ _ hc _ =>
    by_cases he : x = e
    · subst he; exact hc
    · exact absurd (ho.ran _ he) no

omit hw in
/-- The log of the creations only grows. -/
theorem cnt_le {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (x : Nat) (hx : A.role x ≠ .prog) :
    cnt x a ≤ cnt x b := by
  cases kind_mv m with
  | run e h => exact Nat.le_of_eq (h.cnt x).symm
  | rest n _ _ =>
    cases n x hx with
    | keep _ _ _ e => omega
    | gone _ e => omega
    | new _ e _ => omega

/-- **The creation of a scroll binding.** From a state in which its two effects do not exist, a
    flush in which the program does not assign the variable makes no call of `scrollTo` for the
    binding; and once its effect of step 6 has run, the variable is the position that it read. -/
theorem init_flush {a b : St W} (k : Nat) (hk : k < A.nB) (hs : (A.b k).p.isScroll = true)
    (s : Steps A (fun i _ => i ≠ var (A.b k).x) a b) (hg : Good A a)
    (hr : a.dead (A.b k).r = true ∨ a.effRan (A.b k).r = false)
    (hu : a.dead (A.b k).u = true ∨ a.effRan (A.b k).u = false) :
    ∃ new, Added (A := A) a b new ∧ calls k new = [] ∧ (b.dead (A.b k).u = false → b.effRan (A.b k).u = true →
      ∃ pre t post, new = pre ++ .read k t (vr b (A.b k).x).v :: post ∧
        (vr b (A.b k).x).v = axis (A.b k).p (posAt A (posOf a) pre)) := by
  have hrne : A.role (A.b k).r ≠ .prog := by rw [(hw.r k hk hs).1]; simp
  let Ph1 : St W → Prop := fun st => (st.dead (A.b k).u = true ∨ st.effRan (A.b k).u = false) ∧
    (st.dead (A.b k).r = true ∨ st.effRan (A.b k).r = false ∨ st.effStatus (A.b k).r = .clean)
  let Ph2 : St W → List Act → Prop := fun st new => cel st (.scr k) = flag true ∧
    ∃ pre t post, new = pre ++ .read k t (vr st (A.b k).x).v :: post ∧
        (vr st (A.b k).x).v = axis (A.b k).p (posAt A (posOf a) pre)
  have key := s.keep (I := fun st => (Fst A st ∧ Shown A st ∧ Usr A st) ∧ ∃ new, Added (A := A) a st new ∧
      calls k new = [] ∧ (Ph1 st ∨ Ph2 st new)) (fun c d m ⟨⟨hf, hsh, hus⟩, new, hadd, hnc, hph⟩ => ?_)
    ⟨⟨hg.fst, hg.shown, hg.usr⟩, [], ⟨by simp, rfl, by simp⟩, rfl, .inl ⟨hu, hr.imp id .inl⟩⟩
  · obtain ⟨_, new, hadd, hnc, hph⟩ := key
    refine ⟨new, hadd, hnc, fun h1 h2 => ?_⟩
    rcases hph with ⟨h | h, _⟩ | ⟨_, h⟩
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · exact h
  refine ⟨⟨fst_mv hw m hf, shown_mv hw m hsh, usr_mv hw m hus⟩, ?_⟩
  cases km_mv hw m k hk hs with
  | read _ _ _ h1 h2 h3 =>
    exact ⟨_, hadd.trans h1, by rw [calls_append, hnc]; rfl,
      .inr ⟨h3, new, clock c, [], by rw [h2], by rw [h2, hadd.2.1]⟩⟩
  | call h1 h2 h3 h4 =>
    exfalso
    rcases hph with ⟨_, h | h | h⟩ | ⟨h, _⟩
    · rw [h1] at h; cases h
    · exact h3 ((hf k hk hs h1).2 h)
    · exact h2 h
    · exact h4 h
  | rest ext h1 h2 h3 h4 h5 h6 =>
    refine ⟨new ++ ext, hadd.trans h1, by rw [calls_append, hnc, h2]; rfl, ?_⟩
    have hv : vr d (A.b k).x = vr c (A.b k).x := by
      rcases h3 with h | ⟨_, h, _⟩
      · exact h
      · exact absurd rfl h
    rcases hph with ⟨p1, p2⟩ | ⟨p1, pre, t, post, p2, p3⟩
    · refine .inl ⟨?_, ?_⟩
      · cases h5 with
        | keep e1 e2 _ _ => rw [e1, e2]; exact p1
        | gone e1 _ => exact .inl e1
        | new _ _ e1 => exact .inr e1
      · rcases p2 with p2 | p2 | p2
        · rcases h6 with h6 | ⟨h6, _⟩
          · cases h6 with
            | keep e1 e2 _ _ => rw [e1]; exact .inl p2
            | gone e1 _ => exact .inl e1
            | new _ _ e1 => exact .inr (.inl e1)
          · rw [h6]; exact .inl p2
        · by_cases hrn : d.effRan (A.b k).r = false
          · exact .inr (.inl hrn)
          exact .inr (.inr (ran_clean m _ p2 (by simpa using hrn) hrne))
        · by_cases hrn : c.effRan (A.b k).r = true
          · exact .inr (clean_mv hw m hsh k hk hs (fun v h => h rfl) hus h5 hrn p2)
          · by_cases hrn' : d.effRan (A.b k).r = false
            · exact .inr (.inl hrn')
            exact .inr (.inr (ran_clean m _ (by simpa using hrn) (by simpa using hrn') hrne))
    · rcases h4 with h4 | ⟨e1, e2, e3⟩
      · refine .inr ⟨h4.trans p1, pre, t, post ++ ext, by rw [hv, p2]; simp, by rw [hv]; exact p3⟩
      · exact .inl ⟨.inl (by rw [e3]; exact e2), .inl (by rw [e3]; exact e1)⟩

/-- **The effect of step 7 in a flush.** In a flush in which the two effects of the binding are not
    created again and that starts when the binding does not consider the window to be scrolling, let
    `P` hold of the value of the variable and of every value that the program assigns to it in the
    flush. If the effect of step 7 is there at the end, the value has `P` then, and either the binding made no call of `scrollTo`, and that
    effect did not run or its last run read undefined or null; or it made exactly one call, with a
    value that has `P`, on its axis, and on the other axis the position at the time of the call. -/
theorem write_flush {a b : St W} {Q : Nat → W → Prop} (P : W → Prop) (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (s : Steps A Q a b) (hg : Good A a)
    (hP : P (vr a (A.b k).x)) (hQ : ∀ v, Q (var (A.b k).x) v → P v)
    (hr : a.dead (A.b k).r = false) (hr' : a.effRan (A.b k).r = true)
    (hu : a.dead (A.b k).u = true ∨ a.effRan (A.b k).u = true)
    (kr : cnt (A.b k).r b = cnt (A.b k).r a) (ku : cnt (A.b k).u b = cnt (A.b k).u a)
    (hb : b.dead (A.b k).r = false) (hsc : cel a (.scr k) ≠ flag true) :
    ∃ new, Added (A := A) a b new ∧ P (vr b (A.b k).x) ∧
      ((calls k new = [] ∧ (b.effDeps (A.b k).r = a.effDeps (A.b k).r ∨
          ∃ v, v.v.nullish = true ∧ P v ∧ (b.effDeps (A.b k).r).map (fun d => d.val) = [v])) ∨
        ∃ pre t post v, new = pre ++ .call k t
            (scrollArgs (A.b k).p v.v (posAt A (posOf a) pre).1 (posAt A (posOf a) pre).2).1
            (scrollArgs (A.b k).p v.v (posAt A (posOf a) pre).1 (posAt A (posOf a) pre).2).2 :: post ∧
          v.v.nullish = false ∧ P v ∧ calls k pre = [] ∧ calls k post = []) := by
  let r := (A.b k).r
  let u := (A.b k).u
  let Out : St W → Prop := fun st => cnt r a < cnt r st ∨ cnt u a < cnt u st ∨ (cnt r st = cnt r a ∧ st.dead r = true)
  let Ph0 : St W → List Act → Prop := fun st new => cel st (.scr k) ≠ flag true ∧ calls k new = [] ∧
    (st.effDeps r = a.effDeps r ∨ ∃ v, v.v.nullish = true ∧ P v ∧ (st.effDeps r).map (fun d => d.val) = [v])
  let Ph1 : St W → List Act → Prop := fun st new => cel st (.scr k) = flag true ∧
    ∃ pre t post v, new = pre ++ .call k t
            (scrollArgs (A.b k).p v.v (posAt A (posOf a) pre).1 (posAt A (posOf a) pre).2).1
            (scrollArgs (A.b k).p v.v (posAt A (posOf a) pre).1 (posAt A (posOf a) pre).2).2 :: post ∧
          v.v.nullish = false ∧ P v ∧ calls k pre = [] ∧ calls k post = []
  have key := s.keep (I := fun st => (Fst A st ∧ Usr A st) ∧ (Out st ∨
      (P (vr st (A.b k).x) ∧ (cnt r st = cnt r a ∧ st.dead r = false ∧ st.effRan r = true) ∧
        (cnt u st = cnt u a ∧ (st.dead u = true ∨ st.effRan u = true)) ∧
        ∃ new, Added (A := A) a st new ∧ (Ph0 st new ∨ Ph1 st new))))
    (fun c d m ⟨⟨hf, hus⟩, hph⟩ => ?_)
    ⟨⟨hg.fst, hg.usr⟩, .inr ⟨hP, ⟨rfl, hr, hr'⟩, ⟨rfl, hu⟩, [], ⟨by simp, rfl, by simp⟩, .inl ⟨hsc, rfl, .inl rfl⟩⟩⟩
  · obtain ⟨_, (h | h | ⟨_, h⟩) | ⟨hpb, _, _, new, hadd, h⟩⟩ := key
    · exact absurd kr (by show ¬ cnt r b = cnt r a; omega)
    · exact absurd ku (by show ¬ cnt u b = cnt u a; omega)
    · exact absurd (hb.symm.trans h) (by simp)
    · refine ⟨new, hadd, hpb, ?_⟩
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact .inl h
      · exact .inr h
  refine ⟨⟨fst_mv hw m hf, usr_mv hw m hus⟩, ?_⟩
  have hrole := (hw.r k hk hs).1
  have hroleu := (hw.u k hk hs).1
  have hrne : A.role r ≠ .prog := by show A.role (A.b k).r ≠ .prog; rw [hrole]; simp
  have hune : A.role u ≠ .prog := by show A.role (A.b k).u ≠ .prog; rw [hroleu]; simp
  rcases hph with h | ⟨hp, ⟨r1, r2, r3⟩, ⟨u1, u2⟩, new, hadd, hph⟩
  · -- created again, or destroyed
    refine .inl ?_
    rcases h with h | h | ⟨h1, h2⟩
    · exact .inl (Nat.lt_of_lt_of_le h (cnt_le m r hrne))
    · exact .inr (.inl (Nat.lt_of_lt_of_le h (cnt_le m u hune)))
    · cases kind_mv m with
      | run e h => exact .inr (.inr ⟨(h.cnt r).trans h1, by rw [h.dead]; exact h2⟩)
      | rest n _ _ =>
        cases n r hrne with
        | keep e1 _ _ e2 => exact .inr (.inr ⟨e2.trans h1, e1.trans h2⟩)
        | gone e1 e2 => exact .inr (.inr ⟨e2.trans h1, e1⟩)
        | new _ e2 _ => exact .inl (by omega)
  -- the effect of step 6 does not run
  have uout : Nr u c d → cnt u a < cnt u d ∨ (cnt u d = cnt u a ∧ (d.dead u = true ∨ d.effRan u = true)) := by
    intro n
    cases n with
    | keep e1 e2 _ e3 => exact .inr ⟨e3.trans u1, by rw [e1, e2]; exact u2⟩
    | gone e1 e2 => exact .inr ⟨e2.trans u1, .inl e1⟩
    | new _ e2 _ => exact .inl (by omega)
  cases km_mv hw m k hk hs with
  | read h1 h2 _ _ _ _ =>
    exfalso
    rcases u2 with h | h
    · have := h1.symm.trans h; cases this
    · exact h2 (hus _ k hroleu h).1
  | call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    rcases uout h11 with h | hu'
    · exact .inl (.inr (.inl h))
    refine .inr ⟨by rw [h7]; exact hp, ⟨(h9 r).trans r1, by rw [h10]; exact r2, ?_⟩, hu', _, hadd.trans h6, ?_⟩
    · -- the effect ran
      cases kind_mv m with
      | run e h =>
        by_cases he : r = e
        · subst he; exact h.ran
        · cases h.oth r he with
          | keep _ e2 _ _ => exact e2.trans r3
          | gone e1 _ => rw [h10, r2] at e1; cases e1
          | new e1 _ _ => rw [r2] at e1; cases e1
      | rest n _ _ =>
        cases n r hrne with
        | keep _ e2 _ _ => exact e2.trans r3
        | gone e1 _ => rw [h10, r2] at e1; cases e1
        | new e1 _ _ => rw [r2] at e1; cases e1
    · rcases hph with ⟨_, p2, _⟩ | ⟨p1, _⟩
      · exact .inr ⟨h8, new, clock c, [], _, by rw [hadd.2.1], h5, hp, p2, rfl⟩
      · exact absurd p1 h4
  | rest ext h1 h2 h3 h4 h5 h6 =>
    rcases uout h5 with h | hu'
    · exact .inl (.inr (.inl h))
    have hscr : cel d (.scr k) = cel c (.scr k) := by
      rcases h4 with h | ⟨h, _⟩
      · exact h
      · have := r2.symm.trans h; cases this
    have hp' : P (vr d (A.b k).x) := by
      rcases h3 with h | ⟨v, h, h'⟩
      · rw [h]; exact hp
      · rw [h']; exact hQ v h
    have ph1 : Ph1 c new → Ph1 d (new ++ ext) := by
      rintro ⟨p1, pre, t, post, v, p2, p3, p4, p5, p6⟩
      exact ⟨hscr.trans p1, pre, t, post ++ ext, v, by rw [p2]; simp, p3, p4, p5, by rw [calls_append, p6, h2]; rfl⟩
    rcases h6 with h6 | ⟨e1, e2, e3, e4⟩
    · cases h6 with
      | gone e1 e2 => exact .inl (.inr (.inr ⟨e2.trans r1, e1⟩))
      | new e1 _ _ => have := r2.symm.trans e1; cases this
      | keep e1 e2 e3 e4 =>
        refine .inr ⟨hp', ⟨e4.trans r1, e1.trans r2, e2.trans r3⟩, hu', _, hadd.trans h1, hph.imp ?_ ph1⟩
        rintro ⟨p1, p2, p3⟩
        exact ⟨by rw [hscr]; exact p1, by rw [calls_append, p2, h2]; rfl, by
          show d.effDeps (A.b k).r = _ ∨ ∃ v, _ ∧ _ ∧ (d.effDeps (A.b k).r).map _ = _
          rw [e3]; exact p3⟩
    · refine .inr ⟨hp', ⟨(e2 r).trans r1, by rw [e1]; exact r2, ?_⟩, hu', _, hadd.trans h1, hph.imp ?_ ph1⟩
      · cases kind_mv m with
        | run e h =>
          by_cases he : r = e
          · subst he; exact h.ran
          · cases h.oth r he with
            | keep _ e2 _ _ => exact e2.trans r3
            | gone e1' _ => rw [e1, r2] at e1'; cases e1'
            | new e1 _ _ => rw [r2] at e1; cases e1
        | rest n _ _ =>
          cases n r hrne with
          | keep _ e2 _ _ => exact e2.trans r3
          | gone e1' _ => rw [e1, r2] at e1'; cases e1'
          | new e1 _ _ => rw [r2] at e1; cases e1
      · rintro ⟨p1, p2, p3⟩
        refine ⟨by rw [hscr]; exact p1, by rw [calls_append, p2, h2]; rfl, .inr ⟨_, ?_, hp, e3⟩⟩
        rcases e4 with h | h | h
        · exact absurd h ((hf k hk hs r2).1 r3)
        · exact absurd h p1
        · exact h

/-- **A value that is undefined or null does not scroll** (svelte-window.bind.scroll-write): while the
    variable and every value that the program assigns to it are undefined or null, a flush in
    which the effects of the binding are not created again makes no call of `scrollTo` for it. -/
theorem null_flush {a b : St W} {Q : Nat → W → Prop} (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (s : Steps A Q a b) (hg : Good A a)
    (hP : (vr a (A.b k).x).v.nullish = true) (hQ : ∀ v, Q (var (A.b k).x) v → v.v.nullish = true)
    (hu : a.dead (A.b k).u = true ∨ a.effRan (A.b k).u = true)
    (ku : cnt (A.b k).u b = cnt (A.b k).u a) :
    ∃ new, Added (A := A) a b new ∧ calls k new = [] := by
  have hroleu := (hw.u k hk hs).1
  let u := (A.b k).u
  have hune : A.role u ≠ .prog := by show A.role (A.b k).u ≠ .prog; rw [hroleu]; simp
  have key := s.keep (I := fun st => Usr A st ∧ (cnt u a < cnt u st ∨ ((cnt u st = cnt u a ∧
      (st.dead u = true ∨ st.effRan u = true)) ∧ (vr st (A.b k).x).v.nullish = true ∧
      ∃ new, Added (A := A) a st new ∧ calls k new = [])))
    (fun c d m h => ?_) ⟨hg.usr, .inr ⟨⟨rfl, hu⟩, hP, [], ⟨by simp, rfl, by simp⟩, rfl⟩⟩
  · rcases key.2 with h | ⟨_, _, h⟩
    · exact absurd ku (by show ¬ cnt u b = cnt u a; omega)
    · exact h
  obtain ⟨hus, h⟩ := h
  refine ⟨usr_mv hw m hus, ?_⟩
  rcases h with h | ⟨⟨u1, u2⟩, hp, new, hadd, hn⟩
  · exact .inl (Nat.lt_of_lt_of_le h (cnt_le m u hune))
  have uout : Nr u c d → cnt u a < cnt u d ∨ (cnt u d = cnt u a ∧ (d.dead u = true ∨ d.effRan u = true)) := by
    intro n
    cases n with
    | keep e1 e2 _ e3 => exact .inr ⟨e3.trans u1, by rw [e1, e2]; exact u2⟩
    | gone e1 e2 => exact .inr ⟨e2.trans u1, .inl e1⟩
    | new _ e2 _ => exact .inl (by omega)
  cases km_mv hw m k hk hs with
  | read h1 h2 _ _ _ _ =>
    exfalso
    rcases u2 with h | h
    · have := h1.symm.trans h; cases this
    · exact h2 (hus _ k hroleu h).1
  | call _ _ _ _ h5 => rw [hp] at h5; cases h5
  | rest ext e1 e2 e3 _ e5 _ =>
    rcases uout e5 with h | h
    · exact .inl h
    · refine .inr ⟨h, ?_, _, hadd.trans e1, by rw [calls_append, hn, e2]; rfl⟩
      rcases e3 with e3 | ⟨v, e3, e4⟩
      · rw [e3]; exact hp
      · rw [e4]; exact hQ v e3

/-- **While the binding considers the window to be scrolling, a flush does not scroll it**
    (svelte-window.bind.scroll-write), when the effects of the binding are not created again in it. -/
theorem calm_flush {a b : St W} {Q : Nat → W → Prop} (k : Nat) (hk : k < A.nB)
    (hs : (A.b k).p.isScroll = true) (s : Steps A Q a b)
    (kr : cnt (A.b k).r b = cnt (A.b k).r a)
    (hsc : cel a (.scr k) = flag true) :
    ∃ new, Added (A := A) a b new ∧ calls k new = [] := by
  have hrne : A.role (A.b k).r ≠ .prog := by rw [(hw.r k hk hs).1]; simp
  let r := (A.b k).r
  have key := s.keep (I := fun st => cnt r a < cnt r st ∨ (cnt r st = cnt r a ∧ (st.dead r = true ∨ cel st (.scr k) = flag true) ∧
      ∃ new, Added (A := A) a st new ∧ calls k new = []))
    (fun c d m h => ?_) (.inr ⟨rfl, .inr hsc, [], ⟨by simp, rfl, by simp⟩, rfl⟩)
  · rcases key with h | ⟨_, _, h⟩
    · exact absurd kr (by show ¬ cnt r b = cnt r a; omega)
    · exact h
  rcases h with h | ⟨h1, h2, new, hadd, hn⟩
  · exact .inl (Nat.lt_of_lt_of_le h (cnt_le m r hrne))
  have out : cnt r a < cnt r d ∨ (cnt r d = cnt r a ∧ (c.dead r = true → d.dead r = true)) := by
    cases kind_mv m with
    | run e h => exact .inr ⟨(h.cnt r).trans h1, by rw [h.dead]; exact id⟩
    | rest n _ _ =>
      cases n r hrne with
      | keep e1 _ _ e2 => exact .inr ⟨e2.trans h1, by rw [e1]; exact id⟩
      | gone e1 e2 => exact .inr ⟨e2.trans h1, fun _ => e1⟩
      | new _ e2 _ => exact .inl (by omega)
  rcases out with h | ⟨o1, o2⟩
  · exact .inl h
  refine .inr ⟨o1, ?_⟩
  cases km_mv hw m k hk hs with
  | read _ _ _ e1 _ e2 => exact ⟨.inr e2, _, hadd.trans e1, by rw [calls_append, hn]; rfl⟩
  | call e1 _ _ e2 =>
    rcases h2 with h | h
    · have := e1.symm.trans h; cases this
    · exact absurd h e2
  | rest ext e1 e2 _ e4 _ _ =>
    refine ⟨?_, _, hadd.trans e1, by rw [calls_append, hn, e2]; rfl⟩
    rcases h2 with h | h
    · exact .inl (o2 h)
    · rcases e4 with e4 | ⟨e4, _, e5⟩
      · exact .inr (e4.trans h)
      · exact .inl (by rw [e5]; exact e4)

/-! ## After the destruction -/

/-- The effects that assign the variable of the binding `k`: its instance, for a read-only
    binding, and its effect of step 6, for a scroll binding, do not exist. -/
def Gone (A : App) (k : Nat) (st : St W) : Prop :=
  st.dead (A.b k).inst = true ∧ ((A.b k).p.isScroll = true → st.dead (A.b k).u = true)

/-- The effects of the binding `k` have been created again since `a`. -/
def Again (A : App) (k : Nat) (a st : St W) : Prop :=
  cnt (A.b k).inst a < cnt (A.b k).inst st ∨
    ((A.b k).p.isScroll = true ∧ cnt (A.b k).u a < cnt (A.b k).u st)

/-- While the effects of the binding do not exist and the program does not assign the variable, a
    flush, a creation or a destruction does not change it (svelte-window.bind.teardown). -/
theorem gone_flush {a0 a b : St W} (k : Nat) (hk : k < A.nB) (s : Steps A (fun i _ => i ≠ var (A.b k).x) a b)
    (h : Again A k a0 a ∨ (Gone A k a ∧ vr a (A.b k).x = vr a0 (A.b k).x ∧
      cnt (A.b k).inst a = cnt (A.b k).inst a0 ∧ ((A.b k).p.isScroll = true → cnt (A.b k).u a = cnt (A.b k).u a0))) :
    Again A k a0 b ∨ (Gone A k b ∧ vr b (A.b k).x = vr a0 (A.b k).x ∧
      cnt (A.b k).inst b = cnt (A.b k).inst a0 ∧ ((A.b k).p.isScroll = true → cnt (A.b k).u b = cnt (A.b k).u a0)) := by
  have hin : A.role (A.b k).inst ≠ .prog := by rw [(hw.inst k hk).1]; simp
  have hun : (A.b k).p.isScroll = true → A.role (A.b k).u ≠ .prog := fun hs => by rw [(hw.u k hk hs).1]; simp
  refine s.keep (I := fun st => Again A k a0 st ∨ (Gone A k st ∧ vr st (A.b k).x = vr a0 (A.b k).x ∧
      cnt (A.b k).inst st = cnt (A.b k).inst a0 ∧ ((A.b k).p.isScroll = true → cnt (A.b k).u st = cnt (A.b k).u a0)))
    (fun c d m h => ?_) h
  rcases h with (h | ⟨hs, h⟩) | ⟨⟨g1, g2⟩, hv, n1, n2⟩
  · exact .inl (.inl (Nat.lt_of_lt_of_le h (cnt_le m _ hin)))
  · exact .inl (.inr ⟨hs, Nat.lt_of_lt_of_le h (cnt_le m _ (hun hs))⟩)
  have one : ∀ x, Nr x c d → c.dead x = true → ∀ n, cnt x c = n → n < cnt x d ∨ (d.dead x = true ∧ cnt x d = n) := by
    intro x h h1 n h2
    cases h with
    | keep e1 _ _ e2 => exact .inr ⟨e1.trans h1, e2.trans h2⟩
    | gone e1 e2 => exact .inr ⟨e1, e2.trans h2⟩
    | new _ e2 _ => exact .inl (by omega)
  cases kind_mv m with
  | run e h =>
    refine .inr ⟨⟨by rw [h.dead]; exact g1, fun hs => by rw [h.dead]; exact g2 hs⟩, ?_, (h.cnt _).trans n1,
      fun hs => (h.cnt _).trans (n2 hs)⟩
    rcases var_run hw h k hk with ⟨h', _, _⟩ | ⟨⟨h', _⟩ | h', _⟩
    · exact h'.trans hv
    · have := h.alive; rw [h', g1] at this; cases this
    · obtain ⟨_, hs, he⟩ := hw.usr e k h'
      have := h.alive; rw [he, g2 hs] at this; cases this
  | rest r1 _ r3 =>
    have hv' : vr d (A.b k).x = vr a0 (A.b k).x := by
      rcases r3 (A.b k).x with h | ⟨_, h, _⟩
      · exact h.trans hv
      · exact absurd rfl h
    rcases one _ (r1 _ hin) g1 _ n1 with h | ⟨h1, h2⟩
    · exact .inl (.inl h)
    by_cases hs : (A.b k).p.isScroll = true
    · rcases one _ (r1 _ (hun hs)) (g2 hs) _ (n2 hs) with h | ⟨h3, h4⟩
      · exact .inl (.inr ⟨hs, h⟩)
      · exact .inr ⟨⟨h1, fun _ => h3⟩, hv', h2, fun _ => h4⟩
    · exact .inr ⟨⟨h1, fun h => absurd h hs⟩, hv', h2, fun h => absurd h hs⟩

end

end SvelteRender.Pkg16SpecialElements05
