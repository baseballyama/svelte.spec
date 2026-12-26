/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: every change of the machine keeps the
  invariant (`Step.inv`).
-/
import SvelteStdlib.Pkg20StdlibReactivity09Inv

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Pkg03Scoping05 (Val Exn Res safeEq strictEq)
open Store (upd)

variable {b n : Nat} {w w' : World}

theorem Inv.note (I : Inv w) (e : Ev) (hv : ∀ s, ((look w.log s).next s e).val = (look w.log s).val ∧ ((look w.log s).next s e).subs = (look w.log s).subs ∧ ((look w.log s).next s e).stop = (look w.log s).stop)
    (hi : ∀ s, (look w.log s).stopping = true → ((look w.log s).next s e).stopping = true) (ho : ∀ s, (look w.log s).unstarted = true → ((look w.log s).next s e).unstarted = true)
    (hm : ∀ s v a b c, e ≠ .made s v a b c) (hj : ∀ s sid r i, e ≠ .join s sid r i) (hf : ∀ sid f x, e = .call (.first sid) f x → sid < w.nsub)
    (ha : Allowed w.log e) : Inv (w.note e) := by
  have M : ∀ x, x ∈ (w.note e).log ↔ x ∈ w.log ∨ x = e := by intro x; simp [World.note]
  have L : ∀ s, look (w.note e).log s = (look w.log s).next s e := look_snoc _ _
  refine ⟨fun s => ?_, I.unborn, fun s hs => ?_, fun s v a b c h => ?_, I.heapLt, fun f g h => ?_, fun sid h => ?_, fun s sid r i h => ?_, I.mem, I.sorted, fun sid f x h => ?_, fun sid h h' => ?_,
    fun t sid v h => ?_, fun s h h' => ?_, fun s h h' => ?_, I.legal.snoc ha, I.follows.snoc fun s sid r i h => absurd h (hj s sid r i)⟩
  · rw [L]; have := hv s; have := I.view s; simp only [World.note]; grind
  · obtain ⟨⟨v, h1⟩, h2⟩ := I.made s hs; exact ⟨⟨v, (M _).2 (.inl h1)⟩, h2⟩
  · rcases (M _).1 h with h | h; exact I.madeLt _ _ _ _ _ h; exact absurd h.symm (hm _ _ _ _ _)
  · have := I.fns f g h
    cases g <;> simp only [FnOK] at this ⊢ <;> try exact this
    obtain ⟨h1, h2, f, x, h3⟩ := this; exact ⟨h1, h2, f, x, (M _).2 (.inl h3)⟩
  · exact (M _).2 (.inl (I.joined sid h))
  · rcases (M _).1 h with h | h; exact I.joinLt _ _ _ _ h; exact absurd h.symm (hj _ _ _ _)
  · rcases (M _).1 h with h | h; exact I.firstLt _ _ _ h; exact hf _ _ _ h.symm
  · exact I.present sid h fun f x h3 => h' f x ((M _).2 (.inl h3))
  · exact (M _).2 (.inl (I.queued _ _ _ h))
  · rw [L]; exact hi s (I.idle s h h')
  · rw [L]; exact ho s (I.open_ s h h')

theorem pairwise_snoc {l : List Nat} {x : Nat} (h : l.Pairwise (· < ·)) (hx : ∀ y ∈ l, y < x) : (l ++ [x]).Pairwise (· < ·) := by
  rw [List.pairwise_append]; exact ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; exact hx a ha⟩

/-- A subscriber joins (steps 2 and 3 of StoreSubscribe); the invariant about `unstarted` is a condition. -/
theorem Inv.join (I : Inv w) {s : Nat} (r i : Val) (hs : s < w.nstore) :
    let w2 := w.join s r i
    (∀ s, (look w2.log s).val = (w2.store s).value ∧ (look w2.log s).subs = (w2.store s).subs ∧ (look w2.log s).stop = (w2.store s).stop) ∧ Legal w2.log := by
  have L : ∀ s', look (w.join s r i).log s' = (look w.log s').next s' (.join s w.nsub r i) := look_snoc _ _
  refine ⟨fun s' => ?_, I.legal.snoc fun s' sid' r' i' h => (I.joinLt _ _ _ _ h).1⟩
  rw [L]; have := I.view s'
  simp only [View.next, World.join, upd]
  by_cases h : s' = s
  · subst h; simp_all
  · simp_all [Ne.symm h]

/-- A subscriber leaves (step 6.a of StoreSubscribe), and the stop function is called if it was the last one (step 6.b.i). -/
theorem Inv.leave (I : Inv w) {s sid : Nat} {es : List Ev} (h : sid ∈ (w.store s).subs) (hf : ∃ f x, Ev.call (.first sid) f x ∈ w.log)
    (hes : (es = [] ∧ ((w.store s).subs.filter (· ≠ sid) ≠ [] ∨ (w.store s).stop = none)) ∨
      ∃ f, es = [.call (.stop s) f []] ∧ (w.store s).subs.filter (· ≠ sid) = [] ∧ (w.store s).stop = some f) :
    Inv { w with store := upd w.store s { w.store s with subs := (w.store s).subs.filter (· ≠ sid) }, log := w.log ++ .leave s sid :: es } := by
  generalize hw : ({ w with store := upd w.store s { w.store s with subs := (w.store s).subs.filter (· ≠ sid) }, log := w.log ++ .leave s sid :: es } : World) = w2
  have M1 : ∀ x, x ∈ w.log → x ∈ w2.log := by intro x hx; subst hw; exact List.mem_append_left _ hx
  have M2 : ∀ x, x ∈ w2.log → x ∈ w.log ∨ x = .leave s sid ∨ ∃ f, x = .call (.stop s) f [] := by
    intro x hx; subst hw
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hes with ⟨rfl, _⟩ | ⟨f, rfl, _⟩
      · cases h
      · simp at h; exact .inr (.inr ⟨f, h⟩)
  have S : ∀ s', (w2.store s').subs = if s' = s then (w.store s').subs.filter (· ≠ sid) else (w.store s').subs := by
    intro s'; subst hw; simp only [upd]; split <;> simp_all
  have R : ∀ s', (w2.store s').value = (w.store s').value ∧ (w2.store s').stop = (w.store s').stop ∧ (w2.store s').start = (w.store s').start ∧
      (w2.store s').setFn = (w.store s').setFn ∧ (w2.store s').updFn = (w.store s').updFn := by
    intro s'; subst hw; simp only [upd]; split <;> simp_all
  have L0 : ∀ s', look (w.log ++ [.leave s sid]) s' = (look w.log s').next s' (.leave s sid) := look_snoc _ _
  have L : ∀ s', look w2.log s' = ⟨(look w.log s').val, if s' = s then (look w.log s').subs.filter (· ≠ sid) else (look w.log s').subs, (look w.log s').stop,
      (look w.log s').stopping || (decide (s' = s) && !es.isEmpty), (look w.log s').unstarted⟩ := by
    intro s'; subst hw
    rcases hes with ⟨rfl, _⟩ | ⟨f, rfl, _⟩
    · show look (w.log ++ [_]) s' = _
      rw [look_snoc]; simp only [View.next]
      by_cases e : s' = s
      · subst e; simp
      · simp [e, Ne.symm e]
    · show look (w.log ++ [_, _]) s' = _
      rw [look_snoc2]; simp only [View.next]
      by_cases e : s' = s
      · subst e; simp
      · simp [e, Ne.symm e]
  have sub : ∀ s' x, x ∈ (w2.store s').subs → x ∈ (w.store s').subs := by
    intro s' x hx; rw [S] at hx; split at hx
    · exact (List.mem_filter.1 hx).1
    · exact hx
  have F : w2.nstore = w.nstore ∧ w2.nsub = w.nsub ∧ w2.sub = w.sub ∧ w2.queue = w.queue ∧ w2.heap = w.heap ∧ w2.next = w.next ∧ ∀ f, w2.fnOf f = w.fnOf f := by subst hw; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun f => by cases f <;> rfl⟩
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := F
  refine ⟨fun s' => ?_, fun s' hs' => ?_, fun s' hs => ?_, fun s v a b c h => ?_, ?_, fun f g' h => ?_, fun sid h => ?_, fun s sid r i h => ?_, fun s' x hx => ?_, fun s' => ?_, fun sid f x h => ?_, fun x hx hx' => ?_,
      fun t sid v h => ?_, fun s' => ?_, fun s' => ?_, ?_, ?_⟩
  · have := I.view s'; have r := R s'
    rw [L, S, r.1, r.2.1]; dsimp only
    rw [this.1, this.2.1, this.2.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [F1] at hs'; have := I.unborn s' hs'; rw [S, (R s').2.1, this.1, this.2]; simp
  · rw [F1] at hs; obtain ⟨⟨x, h1⟩, h2⟩ := I.made s' hs
    have r := R s'; rw [r.2.2.1, r.2.2.2.1, r.2.2.2.2, F7, F7]
    exact ⟨⟨x, M1 _ h1⟩, h2⟩
  · rw [F1]; rcases M2 _ h with h | h | ⟨_, h⟩; exact I.madeLt _ _ _ _ _ h; cases h; cases h
  · rw [F5, F6]; exact I.heapLt
  · rw [F7] at h; have := I.fns _ _ h
    cases g' <;> simp only [FnOK, F1, F2, F3] at this ⊢ <;> try exact this
    obtain ⟨h1, h2, f, x, h3⟩ := this; exact ⟨h1, h2, f, x, M1 _ h3⟩
  · rw [F2] at h; rw [F3]; exact M1 _ (I.joined sid h)
  · rw [F2, F3]; rcases M2 _ h with h | h | ⟨_, h⟩; exact I.joinLt _ _ _ _ h; cases h; cases h
  · rw [F2, F3]; exact I.mem s' x (sub s' x hx)
  · rw [S]; split
    · exact (I.sorted s').sublist List.filter_sublist
    · exact I.sorted s'
  · rw [F2]; rcases M2 _ h with h | h | ⟨_, h⟩; exact I.firstLt _ _ _ h; cases h; cases h
  · rw [F2] at hx
    have := I.present x hx fun f y h3 => hx' f y (M1 _ h3)
    rw [F3, S]; split
    · obtain ⟨f, y, h3⟩ := hf
      have ne : x ≠ sid := by rintro rfl; exact hx' f y (M1 _ h3)
      exact List.mem_filter.2 ⟨this, by simpa using ne⟩
    · exact this
  · rw [F4] at h; exact M1 _ (I.queued _ _ _ h)
  · rw [S, (R s').2.1, L]; intro h1 h2
    by_cases e : s' = s
    · subst e; rw [ite_eq_left rfl] at h2
      rcases hes with ⟨rfl, h3⟩ | ⟨f, rfl, _⟩
      · rcases h3 with h3 | h3
        · exact absurd h2 h3
        · exact absurd h3 h1
      · simp
    · rw [ite_eq_right e] at h2; have := I.idle s' h1 h2; simp [this]
  · rw [S, (R s').2.1, L]; intro h1 h2
    refine I.open_ s' h1 fun h3 => h2 ?_
    rw [h3]; simp
  · have A : Legal (w.log ++ [.leave s sid]) := I.legal.snoc (by refine ⟨?_, hf⟩; rw [(I.view s).2.1]; exact h)
    subst hw
    rcases hes with ⟨rfl, _⟩ | ⟨f, rfl, h1, h2⟩
    · exact A
    · have := A.snoc (x := .call (.stop s) f []) (by
        refine ⟨rfl, ?_, ?_⟩
        · rw [L0]; simp only [View.next, ite_true, (I.view s).2.1]; exact h1
        · rw [L0]; simp only [View.next, ite_true, (I.view s).2.2]; exact h2)
      simpa using this
  · have A : StartFollows (w.log ++ [.leave s sid]) := I.follows.snoc (by simp)
    subst hw
    rcases hes with ⟨rfl, _⟩ | ⟨f, rfl, h1, h2⟩
    · exact A
    · simpa using A.snoc (x := .call (.stop s) f []) (by simp)

theorem Step.inv (h : Step b n w w') (I : Inv w) : Inv w' := by
  have g := h.grow
  cases h
  case call y f args h =>
    refine I.note _ ?_ ?_ ?_ (by simp) (by simp) ?_ ?_
    · intro s; cases y <;> simp only [View.next] <;> (try split) <;> simp
    · intro s; cases y <;> simp only [View.next] <;> (try split) <;> simp
    · intro s; cases y <;> simp only [View.next] <;> (try split) <;> simp
    · intro sid f' x e; cases e; exact h.2.1
    · cases y <;> simp only [Can] at h <;> simp only [Allowed]
      · obtain ⟨rfl, h1, h2⟩ := h; rename_i s; have := I.view s; exact ⟨rfl, by rw [this.2.1]; exact h1, by rw [this.2.2]; exact h2⟩
      · obtain ⟨_, h1, rfl, rfl, h2⟩ := h; exact ⟨_, _, I.joined _ h1, by rw [(I.view _).1], h2⟩
      · obtain ⟨_, rfl, rfl, h1, h2, ⟨v, h3⟩, h4, h5⟩ := h
        exact ⟨rfl, _, _, v, I.joined _ h2, by rw [(I.view _).2.1]; exact h1, h3, h4, h5⟩
      · rename_i t0 sid0
        obtain ⟨v, rfl, h1, rfl⟩ := h
        have q := I.queued _ _ _ h1
        obtain ⟨a, c, e⟩ := List.append_of_mem q
        obtain ⟨s, r, i, hj, _⟩ := I.legal _ _ _ e
        have hj := show Ev.join s sid0 r i ∈ w.log by rw [e]; exact List.mem_append_left _ hj
        have := (I.joinLt _ _ _ _ hj).2
        exact ⟨s, i, v, by rw [this]; exact hj, q, rfl⟩
      · rename_i s; rw [(I.view s).1]; exact h
  case threw y =>
    exact I.note _ (fun s => ⟨rfl, rfl, rfl⟩) (fun _ h => h) (fun _ h => h) (by simp) (by simp) (by simp) trivial
  case clear => exact ⟨I.view, I.unborn, I.made, I.madeLt, I.heapLt, I.fns, I.joined, I.joinLt, I.mem, I.sorted, I.firstLt, I.present, by simp, I.idle, I.open_, I.legal, I.follows⟩
  case push t sid hb hs h hn =>
    have J := I.note (.enq t sid (w.store (w.sub sid).store).value) (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => h) (fun _ h => h) (by simp) (by simp) (by simp)
      ⟨_, _, _, I.joined _ hs, h, ((I.view _).1).symm, hn⟩
    refine ⟨J.view, J.unborn, J.made, J.madeLt, J.heapLt, J.fns, J.joined, J.joinLt, J.mem, J.sorted, J.firstLt, J.present, fun t' sid' v' h' => ?_, J.idle, J.open_, J.legal, J.follows⟩
    simp only [World.push, List.mem_append, List.mem_singleton] at h' ⊢
    rcases h' with h' | h'
    · exact .inl (I.queued _ _ _ h')
    · cases h'; exact .inr rfl
  case alloc x h =>
    refine ⟨I.view, I.unborn, fun s hs => ?_, I.madeLt, fun o y => ?_, fun f g' => ?_, I.joined, I.joinLt, I.mem, I.sorted, I.firstLt, I.present, I.queued, I.idle, I.open_, I.legal, I.follows⟩
    · exact ⟨(I.made s hs).1, g.fnOf I (I.made s hs).2.1, g.fnOf I (I.made s hs).2.2⟩
    · simp only [World.alloc, upd]; split
      · intro _; omega
      · intro h; have := I.heapLt o y h; omega
    · rw [fnOf_alloc I]; split
      · intro h1; exact g.fnOK (h g' h1)
      · intro h1; exact g.fnOK (I.fns f g' h1)
  case make v start =>
    have M : ∀ x, x ∈ (w.make v start).log ↔ x ∈ w.log ∨ x = .made w.nstore v (if start = .undef then noopFn else start) (.obj w.next) (.obj (w.next + 1)) := by intro x; simp [World.make]
    have L : ∀ s, look (w.make v start).log s = (look w.log s).next s (.made w.nstore v (if start = .undef then noopFn else start) (.obj w.next) (.obj (w.next + 1))) := look_snoc _ _
    have F : ∀ f g', (w.make v start).fnOf f = some g' → w.fnOf f = some g' ∨ g' = .set w.nstore ∨ g' = .update w.nstore ∨ g' = .subscribe w.nstore := by
      intro f g'
      cases f <;> try exact .inl
      rename_i o
      simp only [World.fnOf, World.make, World.alloc, upd]
      repeat' split
      all_goals first | exact .inl | (intro h; cases h; simp)
    refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s v a b c h => ?_, fun o y => ?_, fun f g' h => ?_, fun sid h => ?_, fun s sid r i h => ?_, fun s sid h => ?_, fun s => ?_, fun sid f x h => ?_, fun sid h h' => ?_,
      fun t sid v h => ?_, fun s h h' => ?_, fun s h h' => ?_, I.legal.snoc ?_, I.follows.snoc (by simp)⟩
    · rw [L]; have := I.view s
      by_cases h : s = w.nstore
      · subst h; have := I.unborn _ (Nat.le_refl _); simp [View.next, World.make, upd]; simp_all
      · simp [View.next, World.make, upd, h, Ne.symm h]; exact this
    · have hs : w.nstore + 1 ≤ s := hs
      have := I.unborn s (by omega)
      simp only [World.make, upd]; rw [ite_eq_right (by omega)]; exact this
    · have hs : s < w.nstore + 1 := hs
      by_cases h : s = w.nstore
      · subst h
        refine ⟨⟨v, (M _).2 (.inr ?_)⟩, ?_, ?_⟩
        · simp [World.make, upd]
        · simp only [World.make, upd, World.fnOf, World.alloc, ite_true]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · simp [World.make, upd, World.fnOf, World.alloc]
      · obtain ⟨⟨x, h1⟩, h2, h3⟩ := I.made s (by omega)
        have e : (w.make v start).store s = w.store s := by simp [World.make, upd, h]
        rw [e]
        exact ⟨⟨x, (M _).2 (.inl h1)⟩, g.fnOf I h2, g.fnOf I h3⟩
    · show s < w.nstore + 1
      rcases (M _).1 h with h | h
      · exact Nat.lt_succ_of_lt (I.madeLt _ _ _ _ _ h)
      · cases h; exact Nat.lt_succ_self _
    · simp only [World.make, World.alloc, upd]
      repeat' split
      · intro _; omega
      · intro _; omega
      · intro _; omega
      · intro h; have := I.heapLt o y h; omega
    · rcases F f g' h with h | rfl | rfl | rfl
      · exact g.fnOK (I.fns _ _ h)
      all_goals exact Nat.lt_succ_self _
    · exact (M _).2 (.inl (I.joined sid h))
    · rcases (M _).1 h with h | h
      · exact I.joinLt _ _ _ _ h
      · cases h
    · simp only [World.make, upd] at h
      split at h
      · simp at h
      · exact I.mem s sid h
    · simp only [World.make, upd]; split
      · simp
      · exact I.sorted s
    · rcases (M _).1 h with h | h
      · exact I.firstLt _ _ _ h
      · cases h
    · have := I.present sid h fun f x h3 => h' f x ((M _).2 (.inl h3))
      have ne : (w.sub sid).store ≠ w.nstore := by intro e; rw [e, (I.unborn _ (Nat.le_refl _)).1] at this; simp at this
      show sid ∈ (upd w.store w.nstore _ (w.sub sid).store).subs
      rw [Store.upd_other _ _ _ _ ne]; exact this
    · exact (M _).2 (.inl (I.queued _ _ _ h))
    · have ne : s ≠ w.nstore := by rintro rfl; simp [World.make, upd] at h
      simp only [World.make, upd, ne, ite_false] at h h'
      rw [L]; simp only [View.next, Ne.symm ne, ite_false]; exact I.idle s h h'
    · have ne : s ≠ w.nstore := by rintro rfl; simp [World.make, upd] at h'
      simp only [World.make, upd, ne, ite_false] at h h'
      rw [L]; simp only [View.next, Ne.symm ne, ite_false]; exact I.open_ s h h'
    · intro v x y z h; exact Nat.lt_irrefl _ (I.madeLt _ _ _ _ _ h)
  case write s v hs h =>
    have M : ∀ x, x ∈ (w.write s v).log ↔ x ∈ w.log ∨ x = .wrote s v := by intro x; simp [World.write]
    have L : ∀ s', look (w.write s v).log s' = (look w.log s').next s' (.wrote s v) := look_snoc _ _
    have S : ∀ s', ((w.write s v).store s').subs = (w.store s').subs ∧ ((w.write s v).store s').stop = (w.store s').stop ∧ ((w.write s v).store s').start = (w.store s').start ∧
        ((w.write s v).store s').setFn = (w.store s').setFn ∧ ((w.write s v).store s').updFn = (w.store s').updFn := by
      intro s'; simp only [World.write, upd]; split <;> simp_all
    refine ⟨fun s' => ?_, fun s' => ?_, fun s' hs => ?_, fun s v a b c h => ?_, I.heapLt, fun f g' h => ?_, fun sid h => ?_, fun s sid r i h => ?_, fun s' => ?_, fun s' => ?_, fun sid f x h => ?_, fun sid h h' => ?_,
      fun t sid v h => ?_, fun s' => ?_, fun s' => ?_, I.legal.snoc ?_, I.follows.snoc (by simp)⟩
    · rw [L]; have := I.view s'
      by_cases h : s' = s
      · subst h; simp [View.next, World.write, upd]; simp_all
      · simp [View.next, World.write, upd, h, Ne.symm h]; exact this
    · rw [(S s').1, (S s').2.1]; exact I.unborn s'
    · obtain ⟨⟨x, h1⟩, h2⟩ := I.made s' hs
      rw [(S s').2.2.1, (S s').2.2.2.1, (S s').2.2.2.2]
      exact ⟨⟨x, (M _).2 (.inl h1)⟩, h2⟩
    · rcases (M _).1 h with h | h; exact I.madeLt _ _ _ _ _ h; cases h
    · exact g.fnOK (I.fns _ _ h)
    · exact (M _).2 (.inl (I.joined sid h))
    · rcases (M _).1 h with h | h; exact I.joinLt _ _ _ _ h; cases h
    · rw [(S s').1]; exact I.mem s'
    · rw [(S s').1]; exact I.sorted s'
    · rcases (M _).1 h with h | h; exact I.firstLt _ _ _ h; cases h
    · rw [(S _).1]; exact I.present sid h fun f x h3 => h' f x ((M _).2 (.inl h3))
    · exact (M _).2 (.inl (I.queued _ _ _ h))
    · rw [(S s').1, (S s').2.1, L]; intro h h'; have := I.idle s' h h'; simp only [View.next]; split <;> exact this
    · rw [(S s').1, (S s').2.1, L]; intro h h'; have := I.open_ s' h h'; simp only [View.next]; split <;> exact this
    · show safeEq (look w.log s).val v = false
      rw [(I.view s).1]; exact h
  case join s r i hs h =>
    have J := I.join r i hs
    have M : ∀ x, x ∈ (w.join s r i).log ↔ x ∈ w.log ∨ x = .join s w.nsub r i := by intro x; simp [World.join]
    have L : ∀ s', look (w.join s r i).log s' = (look w.log s').next s' (.join s w.nsub r i) := look_snoc _ _
    have S : ∀ s', ((w.join s r i).store s').subs = (if s' = s then (w.store s').subs ++ [w.nsub] else (w.store s').subs) ∧ ((w.join s r i).store s').stop = (w.store s').stop := by
      intro s'; simp only [World.join, upd]; split <;> simp_all
    refine ⟨J.1, fun s' hs' => ?_, fun s' hs => ?_, fun s v a b c h => ?_, I.heapLt, fun f g' h => ?_, fun sid h => ?_, fun s' sid r' i' h => ?_, fun s' sid => ?_, fun s' => ?_, fun sid f x h => ?_, fun sid h h' => ?_,
      fun t sid v h => ?_, fun s' => ?_, fun s' => ?_, J.2, I.follows.snoc ?_⟩
    · have hs' : w.nstore ≤ s' := hs'
      rw [(S s').1, (S s').2, ite_eq_right (by omega)]; exact I.unborn s' hs'
    · obtain ⟨⟨x, h1⟩, h2⟩ := I.made s' hs
      have := g.start s' hs
      rw [this.1, this.2.1, this.2.2]
      exact ⟨⟨x, (M _).2 (.inl h1)⟩, h2⟩
    · rcases (M _).1 h with h | h; exact I.madeLt _ _ _ _ _ h; cases h
    · exact g.fnOK (I.fns _ _ h)
    · have h : sid < w.nsub + 1 := h
      by_cases e : sid = w.nsub
      · subst e; exact (M _).2 (.inr (by simp [World.join, upd]))
      · have : sid < w.nsub := by omega
        rw [g.sub sid this]; exact (M _).2 (.inl (I.joined sid this))
    · rcases (M _).1 h with h | h
      · have := I.joinLt _ _ _ _ h
        exact ⟨Nat.lt_succ_of_lt this.1, by rw [g.sub sid this.1]; exact this.2⟩
      · cases h; exact ⟨Nat.lt_succ_self _, by simp [World.join, upd]⟩
    · intro h'
      rw [(S s').1] at h'
      have : sid ∈ (w.store s').subs ∨ (sid = w.nsub ∧ s' = s) := by split at h' <;> simp_all
      rcases this with h | ⟨rfl, rfl⟩
      · have := I.mem s' sid h
        exact ⟨Nat.lt_succ_of_lt this.1, by rw [g.sub sid this.1]; exact this.2⟩
      · exact ⟨Nat.lt_succ_self _, by simp [World.join, upd]⟩
    · rw [(S s').1]; split
      · exact pairwise_snoc (I.sorted s') fun y hy => (I.mem s' y hy).1
      · exact I.sorted s'
    · rcases (M _).1 h with h | h; exact Nat.lt_succ_of_lt (I.firstLt _ _ _ h); cases h
    · have h : sid < w.nsub + 1 := h
      rw [(S _).1]
      by_cases e : sid = w.nsub
      · subst e; simp [World.join, upd]
      · have lt : sid < w.nsub := by omega
        rw [g.sub sid lt]
        have := I.present sid lt fun f x h3 => h' f x ((M _).2 (.inl h3))
        split <;> simp_all
    · exact (M _).2 (.inl (I.queued _ _ _ h))
    · rw [(S s').1, (S s').2, L]; intro h h'
      split at h'
      · simp at h'
      · have := I.idle s' h h'; simp only [View.next]; split <;> exact this
    · rw [(S s').2, L]; intro h1 h'
      have : (w.store s').subs ≠ [] := by
        rw [(S s').1] at h'; split at h'
        · next e => rw [e]; exact h
        · exact h'
      have := I.open_ s' h1 this; simp only [View.next]; split <;> exact this
    · intro s' sid r' i' e; cases e; rw [(I.view s).2.1]; exact h
  case join1 s r i hs h =>
    have J := I.join r i hs
    have M : ∀ x, x ∈ ((w.join s r i).note (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn])).log ↔ x ∈ w.log ∨ x = .join s w.nsub r i ∨
        x = .call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn] := by intro x; simp [World.join, World.note]
    have L : ∀ s', look ((w.join s r i).note (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn])).log s' =
        (look (w.join s r i).log s').next s' (.call (.start s) (w.store s).start [(w.store s).setFn, (w.store s).updFn]) := look_snoc _ _
    have S : ∀ s', ((w.join s r i).store s').subs = (if s' = s then (w.store s').subs ++ [w.nsub] else (w.store s').subs) ∧ ((w.join s r i).store s').stop = (w.store s').stop := by
      intro s'; simp only [World.join, upd]; split <;> simp_all
    refine ⟨fun s' => ?_, fun s' hs' => ?_, fun s' hs => ?_, fun s v a b c h => ?_, I.heapLt, fun f g' h => ?_, fun sid h => ?_, fun s' sid r' i' h => ?_, fun s' sid => ?_, fun s' => ?_, fun sid f x h => ?_, fun sid h h' => ?_,
      fun t sid v h => ?_, fun s' => ?_, fun s' => ?_, J.2.snoc ?_, ?_⟩
    · rw [L]; have := J.1 s'; simp only [View.next]; split <;> exact this
    · have hs' : w.nstore ≤ s' := hs'
      have := I.unborn s' hs'
      show ((w.join s r i).store s').subs = [] ∧ ((w.join s r i).store s').stop = none
      rw [(S s').1, (S s').2, ite_eq_right (by omega)]; exact this
    · obtain ⟨⟨x, h1⟩, h2⟩ := I.made s' hs
      have := g.start s' hs
      rw [this.1, this.2.1, this.2.2]
      exact ⟨⟨x, (M _).2 (.inl h1)⟩, h2⟩
    · rcases (M _).1 h with h | h | h; exact I.madeLt _ _ _ _ _ h; cases h; cases h
    · exact g.fnOK (I.fns _ _ h)
    · have h : sid < w.nsub + 1 := h
      by_cases e : sid = w.nsub
      · subst e; exact (M _).2 (.inr (.inl (by simp [World.join, World.note, upd])))
      · have : sid < w.nsub := by omega
        rw [g.sub sid this]; exact (M _).2 (.inl (I.joined sid this))
    · rcases (M _).1 h with h | h | h
      · have := I.joinLt _ _ _ _ h
        exact ⟨Nat.lt_succ_of_lt this.1, by rw [g.sub sid this.1]; exact this.2⟩
      · cases h; exact ⟨Nat.lt_succ_self _, by simp [World.join, World.note, upd]⟩
      · cases h
    · intro h'
      replace h' : sid ∈ ((w.join s r i).store s').subs := h'
      rw [(S s').1] at h'
      have : sid ∈ (w.store s').subs ∨ (sid = w.nsub ∧ s' = s) := by split at h' <;> simp_all
      rcases this with h | ⟨rfl, rfl⟩
      · have := I.mem s' sid h
        exact ⟨Nat.lt_succ_of_lt this.1, by rw [g.sub sid this.1]; exact this.2⟩
      · exact ⟨Nat.lt_succ_self _, by simp [World.join, World.note, upd]⟩
    · show ((w.join s r i).store s').subs.Pairwise (· < ·)
      rw [(S s').1]; split
      · exact pairwise_snoc (I.sorted s') fun y hy => (I.mem s' y hy).1
      · exact I.sorted s'
    · rcases (M _).1 h with h | h | h; exact Nat.lt_succ_of_lt (I.firstLt _ _ _ h); cases h; cases h
    · have h : sid < w.nsub + 1 := h
      show sid ∈ ((w.join s r i).store ((w.join s r i).sub sid).store).subs
      rw [(S _).1]
      by_cases e : sid = w.nsub
      · subst e; simp [World.join, upd]
      · have lt : sid < w.nsub := by omega
        have e1 : (w.join s r i).sub sid = w.sub sid := g.sub sid lt
        rw [e1]
        have := I.present sid lt fun f x h3 => h' f x ((M _).2 (.inl h3))
        split <;> simp_all
    · exact (M _).2 (.inl (I.queued _ _ _ h))
    · show ((w.join s r i).store s').stop ≠ none → ((w.join s r i).store s').subs = [] → _
      rw [(S s').1, (S s').2]; intro h h'
      split at h'
      · simp at h'
      · rename_i ne; have := I.idle s' h h'; rw [L]; simp only [View.next, Ne.symm ne, ite_false]
        rw [show look (w.join s r i).log s' = (look w.log s').next s' (.join s w.nsub r i) from look_snoc _ _ _]; simp only [View.next, Ne.symm ne, ite_false]; exact this
    · show ((w.join s r i).store s').stop = none → ((w.join s r i).store s').subs ≠ [] → _
      rw [(S s').1, (S s').2, L]; intro h1 h'
      by_cases e : s' = s
      · subst e; simp [View.next]
      · rw [ite_eq_right e] at h'
        have := I.open_ s' h1 h'; simp only [View.next, Ne.symm e, ite_false]
        rw [show look (w.join s r i).log s' = (look w.log s').next s' (.join s w.nsub r i) from look_snoc _ _ _]; simp only [View.next, Ne.symm e, ite_false]; exact this
    · obtain ⟨⟨x, h1⟩, _⟩ := I.made s hs
      exact ⟨w.log, w.nsub, r, i, x, _, _, rfl, by rw [(I.view s).2.1]; exact h, List.mem_append_left _ h1, rfl⟩
    · have := I.follows.snoc2 (s := s) (sid := w.nsub) (r := r) (i := i) (f := (w.store s).start) (args := [(w.store s).setFn, (w.store s).updFn])
      simpa [World.join, World.note] using this
  case leave s sid h hf h2 =>
    have := I.leave (es := []) h hf (.inl ⟨rfl, h2⟩)
    simpa only [World.leave, h, ite_true] using this
  case leaveLast s sid f h hf h1 h2 =>
    have := I.leave (es := [.call (.stop s) f []]) h hf (.inr ⟨f, rfl, h1, h2⟩)
    simpa only [World.leave, World.note, h, ite_true, List.append_assoc, List.cons_append, List.nil_append] using this
  case begin s sid0 f hs h hn0 ha =>
    have M : ∀ x, x ∈ (w.begin s sid0 f).log ↔ x ∈ w.log ∨ x = .started s sid0 f := by intro x; simp [World.begin]
    have L : ∀ s', look (w.begin s sid0 f).log s' = (look w.log s').next s' (.started s sid0 f) := look_snoc _ _
    have S : ∀ s', ((w.begin s sid0 f).store s').subs = (w.store s').subs := by intro s'; simp only [World.begin, upd]; split <;> simp_all
    have T : ∀ s', ((w.begin s sid0 f).store s').stop = if s' = s then some f else (w.store s').stop := by intro s'; simp only [World.begin, upd]; split <;> simp_all
    refine ⟨fun s' => ?_, fun s' hs' => ?_, fun s' hs => ?_, fun s v a b c h => ?_, I.heapLt, fun f g' h => ?_, fun sid h => ?_, fun s sid r i h => ?_, fun s' => ?_, fun s' => ?_, fun sid f x h => ?_, fun sid h h' => ?_,
      fun t sid v h => ?_, fun s' => ?_, fun s' => ?_, I.legal.snoc ha, I.follows.snoc (by simp)⟩
    · rw [L, S, T]; have := I.view s'
      by_cases h : s' = s
      · subst h; simp [View.next, World.begin, upd]; simp_all
      · simp [View.next, World.begin, upd, h, Ne.symm h]; exact this
    · have hs' : w.nstore ≤ s' := hs'
      rw [S, T, ite_eq_right (by omega)]; exact I.unborn s' hs'
    · obtain ⟨⟨x, h1⟩, h2⟩ := I.made s' hs
      have := g.start s' hs
      rw [this.1, this.2.1, this.2.2]
      exact ⟨⟨x, (M _).2 (.inl h1)⟩, h2⟩
    · rcases (M _).1 h with h | h; exact I.madeLt _ _ _ _ _ h; cases h
    · exact g.fnOK (I.fns _ _ h)
    · exact (M _).2 (.inl (I.joined sid h))
    · rcases (M _).1 h with h | h; exact I.joinLt _ _ _ _ h; cases h
    · rw [S]; exact I.mem s'
    · rw [S]; exact I.sorted s'
    · rcases (M _).1 h with h | h; exact I.firstLt _ _ _ h; cases h
    · rw [S]; exact I.present sid h fun f x h3 => h' f x ((M _).2 (.inl h3))
    · exact (M _).2 (.inl (I.queued _ _ _ h))
    · rw [S, T, L]; intro h1 h2
      split at h1
      · next e => subst e; exact absurd h2 h
      · next e => simp only [View.next, Ne.symm e, ite_false]; exact I.idle s' h1 h2
    · rw [S, T, L]; intro h1 h2
      split at h1
      · cases h1
      · next e => simp only [View.next, Ne.symm e, ite_false]; exact I.open_ s' h1 h2
  case halt s =>
    have M : ∀ x, x ∈ (w.halt s).log ↔ x ∈ w.log ∨ x = .stopped s (!(w.store s).subs.isEmpty) := by intro x; simp [World.halt]
    have L : ∀ s', look (w.halt s).log s' = (look w.log s').next s' (.stopped s (!(w.store s).subs.isEmpty)) := look_snoc _ _
    have S : ∀ s', ((w.halt s).store s').subs = (w.store s').subs := by intro s'; simp only [World.halt, upd]; split <;> simp_all
    have T : ∀ s', ((w.halt s).store s').stop = if s' = s then none else (w.store s').stop := by intro s'; simp only [World.halt, upd]; split <;> simp_all
    refine ⟨fun s' => ?_, fun s' hs' => ?_, fun s' hs => ?_, fun s v a b c h => ?_, I.heapLt, fun f g' h => ?_, fun sid h => ?_, fun s sid r i h => ?_, fun s' => ?_, fun s' => ?_, fun sid f x h => ?_, fun sid h h' => ?_,
      fun t sid v h => ?_, fun s' => ?_, fun s' => ?_, I.legal.snoc trivial, I.follows.snoc (by simp)⟩
    · rw [L, S, T]; have := I.view s'
      by_cases h : s' = s
      · subst h; simp [View.next, World.halt, upd]; simp_all
      · simp [View.next, World.halt, upd, h, Ne.symm h]; exact this
    · rw [S, T]; have := I.unborn s' hs'; split <;> simp_all
    · obtain ⟨⟨x, h1⟩, h2⟩ := I.made s' hs
      have := g.start s' hs
      rw [this.1, this.2.1, this.2.2]
      exact ⟨⟨x, (M _).2 (.inl h1)⟩, h2⟩
    · rcases (M _).1 h with h | h; exact I.madeLt _ _ _ _ _ h; cases h
    · exact g.fnOK (I.fns _ _ h)
    · exact (M _).2 (.inl (I.joined sid h))
    · rcases (M _).1 h with h | h; exact I.joinLt _ _ _ _ h; cases h
    · rw [S]; exact I.mem s'
    · rw [S]; exact I.sorted s'
    · rcases (M _).1 h with h | h; exact I.firstLt _ _ _ h; cases h
    · rw [S]; exact I.present sid h fun f x h3 => h' f x ((M _).2 (.inl h3))
    · exact (M _).2 (.inl (I.queued _ _ _ h))
    · rw [S, T, L]; intro h1 h2
      split at h1
      · simp at h1
      · next e => simp only [View.next, Ne.symm e, ite_false]; exact I.idle s' h1 h2
    · rw [S, T, L]; intro h1 h2
      split at h1
      · next e => subst e; simpa [View.next] using h2
      · next e => simp only [View.next, Ne.symm e, ite_false]; exact I.open_ s' h1 h2

theorem Steps.inv (h : Steps b n w w') (I : Inv w) : Inv w' := by
  induction h with
  | refl => exact I
  | tail _ s ih => exact s.inv ih

theorem look_nil (s : Nat) : look [] s = ⟨.undef, [], none, false, false⟩ := rfl

/-- The invariant holds at the start of a program. -/
theorem init_inv (nfn : Nat) : Inv (init nfn) := by
  refine ⟨fun s => ⟨rfl, rfl, rfl⟩, fun s _ => ⟨rfl, rfl⟩, fun s hs => absurd hs (Nat.not_lt_zero _), by simp [init], fun o x h => ?_, fun f g h => ?_, fun sid hs => absurd hs (Nat.not_lt_zero _), by simp [init],
    by simp [init], by simp [init], by simp [init], fun sid hs => absurd hs (Nat.not_lt_zero _), by simp [init], by simp [init], by simp [init], fun a e c h => ?_, fun a s sid r i c h => ?_⟩
  · simp only [init] at h ⊢; split at h
    · omega
    · split at h
      · omega
      · cases h
  · cases f <;> simp only [World.fnOf] at h <;> try cases h
    simp only [init] at h; split at h
    · simp at h; subst h; trivial
    · split at h <;> simp at h; subst h; trivial
  · simp [init] at h
  · simp [init] at h

end Pkg20StdlibReactivity09
end SvelteStdlib
