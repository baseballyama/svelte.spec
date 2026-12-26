/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the destruction of items and the tasks of the
  microtask queue.
-/
import SvelteRender.Pkg21StdlibMotion06Update

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (keyOf normKey at_put callDeferred flip)

variable {C : Ctx}

/-! ### Destroying items -/

theorem sweep_get (S : St) (r : Nat) : (sweep C S).runs[r]? = (S.runs[r]?).map fun x => if (dead C S).contains x.node then x.abort .destroyed else x :=
  List.getElem?_map

theorem sweep_core {S : St} (h : Core C S) : Core C (sweep C S) ∧ Le S (sweep C S) := by
  have l : Le S (sweep C S) := by
    refine ⟨Rat.le_refl, Nat.le_refl _, fun r x e => ⟨_, by rw [sweep_get, e]; rfl, ?_⟩, fun b p hp => .inl (sweep_ids C hp)⟩
    dsimp only; split
    · exact (abort_soft .destroyed x).keep
    · exact .refl x
  refine ⟨⟨sweep_bi C h.bi, fun r y e => ?_, fun b i hi => ?_, h.shown, fun b i hi => h.out b i (List.mem_filter.1 hi).1⟩, l⟩
  · rw [sweep_get] at e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    have ok := (h.runs r x hx).mono C l
    split
    · next hd =>
      refine (abort_ok C ok .destroyed fun _ => ?_).2
      intro b p hp
      obtain ⟨i, hi, rfl⟩ := mem_ids.1 hp
      intro e
      have := sweep_alive C h.bi hi
      rw [show i.node = x.node from e] at this
      simp [this] at hd
    · exact ok
  · refine (h.items b i ?_).mono C l
    rcases mem_items.1 hi with hi | hi
    · exact mem_items.2 (.inl hi)
    · exact mem_items.2 (.inr (List.mem_filter.1 hi).1)

/-- The element of a run whose deferred configuration has not been called is not destroyed. -/
theorem pend_alive {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} (h : Mid C M I0 D rem none S) {r : Nat} {x : Run}
    (hr : Task.deferred r ∈ rem ++ S.tasks) (hx : S.runs[r]? = some x) : x.node ∉ dead C S ∧ ∃ b k j, x.src = .dir b k j := by
  obtain ⟨_, x', hx', _, _, _, _, ⟨i, c, hg⟩, _⟩ := h.pend r hr
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  have ok := (h.core.runs r x hx).src
  unfold SrcOk at ok
  cases hs : x.src with
  | anim b k f =>
    rw [hs] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ok⟩ := ok
    rw [hg] at ok; cases ok
  | dir b k j =>
    refine ⟨fun hd => ?_, b, k, j, rfl⟩
    have hi := h.item r hr x b k j hx hs
    split at hi
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 hi
      exact shown_alive C h.core.bi hi ((show i.node = x.node from congrArg Prod.snd e) ▸ hd)
    · obtain ⟨i, hi, e, g, l, ho, hj⟩ := hi
      obtain ⟨b', i', hi', hg', e'⟩ := mem_dead C hd
      have e : i.node = x.node := congrArg Prod.snd e
      obtain ⟨rfl, e2⟩ := h.core.bi.nodes b b' i.id i'.id (mem_ids.2 ⟨i, mem_items.2 (.inr hi), rfl⟩) (mem_ids.2 ⟨i', mem_items.2 (.inr hi'), rfl⟩) (e.trans e'.symm)
      obtain rfl := h.core.bi.item (mem_items.2 (.inr hi)) (mem_items.2 (.inr hi')) (congrArg Prod.fst e2)
      unfold Blk.gone at hg'
      rw [ho] at hg'
      cases l with
      | nil => cases hj
      | cons _ _ => cases hg'

theorem sweep_mid {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} (h : Mid C M I0 D [] none S) :
    Mid C M I0 D [] none (sweep C S) := by
  obtain ⟨c, l⟩ := sweep_core h.core
  have len : (sweep C S).runs.length = S.runs.length := List.length_map ..
  have back : ∀ {r : Nat} {y : Run}, (sweep C S).runs[r]? = some y → ∃ x, S.runs[r]? = some x ∧ Soft x y ∧ (x.node ∉ dead C S → y = x) := fun {r y} hy => by
    rw [sweep_get] at hy
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
    refine ⟨x, hx, ?_, fun hn => by simp [hn]⟩
    split
    · exact abort_soft _ x
    · exact .refl x
  have items : ∀ b, ∀ i ∈ ((sweep C S).blocks b).items, i ∈ (S.blocks b).items := fun b i hi => by
    rcases mem_items.1 hi with hi | hi
    · exact mem_items.2 (.inl hi)
    · exact mem_items.2 (.inr (List.mem_filter.1 hi).1)
  refine ⟨c, by rw [len]; exact h.len, fun r hr => ?_, h.nodup, fun r hr => ?_, fun r y hy ha hp hh => ?_, fun r y tm hy ha hp => ?_,
    fun b i hi => h.refs b i (items b i hi), fun b i hi => h.base b i (items b i hi), fun r y c hy hM hc => ?_, fun r hr y b k j hy hs => ?_,
    fun r y b k j hy hM hs => ?_, fun r1 r2 y1 y2 b k j h1 h2 m1 m2 s1 s2 => ?_, fun q hq d hd hi => made_mono l rfl (h.made q hq d hd hi)⟩
  · obtain ⟨_, x, hx, p⟩ := h.pend r hr
    obtain ⟨y, hy, _⟩ := l.runs r x hx
    obtain ⟨x', hx', _, e⟩ := back hy
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    rw [e (pend_alive h hr hx).1] at hy
    exact ⟨fun e => (by cases e), x, hy, p⟩
  · obtain ⟨x, cf, hx, hc, hi⟩ := h.begin_ r hr
    obtain ⟨y, hy, k⟩ := l.runs r x hx
    exact ⟨y, cf, hy, k.cf cf hc, hi⟩
  · obtain ⟨x, hx, s, _⟩ := back hy
    rw [s.cf]; exact h.task r x hx (s.aborted ha) (s.phase ▸ hp) hh
  · obtain ⟨x, hx, s, _⟩ := back hy
    exact h.play r x tm hx (s.aborted ha) (s.phase ▸ hp)
  · obtain ⟨x, hx, s, _⟩ := back hy
    exact h.cps r x c hx hM (s.keep.cp ▸ hc)
  · obtain ⟨x, hx, s, _⟩ := back hy
    have := h.item r hr x b k j hx (s.keep.src ▸ hs)
    rw [s.keep.intro, s.keep.node]
    split at this
    · next hi => rw [ite_eq_left hi]; exact this
    · next hi =>
      rw [ite_eq_right hi]
      obtain ⟨i, hi, e, h2⟩ := this
      refine ⟨i, List.mem_filter.2 ⟨hi, ?_⟩, e, h2⟩
      have := (pend_alive h hr hx).1
      rw [← show i.node = x.node from congrArg Prod.snd e] at this
      simpa using this
  · obtain ⟨x, hx, s, _⟩ := back hy
    rw [s.keep.intro]; exact h.log r x b k j hx hM (s.keep.src ▸ hs)
  · obtain ⟨x1, hx1, t1, _⟩ := back h1
    obtain ⟨x2, hx2, t2, _⟩ := back h2
    exact h.uniq r1 r2 x1 x2 b k j hx1 hx2 m1 m2 (t1.keep.src ▸ s1) (t2.keep.src ▸ s2)

/-! ### A task of a run -/

/-- The task `t` changes only its run `r`, which is launched next (`hole`), aborted, or begins its delay. -/
theorem Mid.taskRun {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S S' : St} {t : Task} {hole : Option Nat} (h : Mid C M I0 D (t :: rem) none S)
    (r : Nat) (f : Run → Run) (c : Core C S') (l : Le S S') (now : S'.now = S.now) (tasks : S'.tasks = S.tasks) (blocks : S'.blocks = S.blocks)
    (runs : S'.runs = (S.onRun r f).runs) (ht : t.run? = some r ∨ t = .begin r) (nd : Task.deferred r ∉ rem ++ S.tasks)
    (hh : hole = none ∨ hole = some r)
    (hf : ∀ x, S.runs[r]? = some x → ((f x).aborted = none → (f x).phase = .task → hole = some r) ∧ ∀ tm, (f x).phase = .play tm → x.phase = .play tm ∧ (f x).aborted = x.aborted) :
    Mid C M I0 D rem hole S' := by
  have get : ∀ r', S'.runs[r']? = if r' = r then (S.runs[r']?).map f else S.runs[r']? := fun r' => by rw [runs]; exact onRun_get S r f r'
  have len : S'.runs.length = S.runs.length := by rw [runs]; simp [St.onRun]
  have back : ∀ {r' : Nat} {y : Run}, S'.runs[r']? = some y → ∃ x, S.runs[r']? = some x ∧ Keep x y := fun h' => l.back len h'
  have sub : ∀ t', t' ∈ rem ++ S'.tasks → t' ∈ t :: rem ++ S.tasks := fun t' h' => by rw [tasks] at h'; exact List.mem_cons_of_mem _ h'
  have other : ∀ t', t' ∈ t :: rem ++ S.tasks → t' = t ∨ t' ∈ rem ++ S'.tasks := fun t' h' => by rw [tasks]; exact List.mem_cons.1 h'
  have ne : ∀ r', Task.deferred r' ∈ rem ++ S'.tasks → r' ≠ r := fun r' h' e => nd (by rw [tasks] at h'; exact e ▸ h')
  refine ⟨c, by rw [len]; exact h.len, fun r' hr' => ?_, ?_, fun r' hr' => ?_, fun r' y hy ha hp hh' => ?_, fun r' y tm hy ha hp => ?_, ?_, ?_,
    fun r' y c hy hM hc => ?_, fun r' hr' y b k j hy hs => ?_, fun r' y b k j hy hM hs => ?_, fun r1 r2 y1 y2 b k j h1 h2 m1 m2 s1 s2 => ?_,
    fun q hq d hd hi => made_mono l now (h.made q hq d hd hi)⟩
  · obtain ⟨_, x, hx, p⟩ := h.pend r' (sub _ hr')
    refine ⟨fun e => ?_, x, by rw [get, ite_eq_right (ne r' hr')]; exact hx, by rw [now]; exact p⟩
    rcases hh with hh | hh <;> rw [hh] at e
    · cases e
    · exact ne r' hr' (Option.some.inj e).symm
  · have := h.nodup
    rw [tasks]
    exact this.sublist ((List.sublist_cons_self t _).filterMap _)
  · obtain ⟨x, cf, hx, hc, hi⟩ := h.begin_ r' (sub _ hr')
    obtain ⟨y, hy, k⟩ := l.runs r' x hx
    exact ⟨y, cf, hy, k.cf cf hc, hi⟩
  · rw [get] at hy
    split at hy
    · next e =>
      subst e
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact absurd ((hf x hx).1 ha hp) hh'
    · next e =>
      have nt : ∀ t', t' = Task.deferred r' ∨ t' = Task.begin r' → t' ≠ t := fun t' h' e' => by
        rcases ht with ht | ht <;> rw [← e'] at ht <;> rcases h' with h' | h' <;> rw [h'] at ht
        · exact e (Option.some.inj ht)
        · cases ht
        · cases ht
        · injection ht with ht; exact e ht
      rcases h.task r' y hy ha hp (fun e => by cases e) with ⟨h1, h2⟩ | h1
      · exact .inl ⟨h1, (other _ h2).resolve_left (nt _ (.inl rfl))⟩
      · exact .inr ((other _ h1).resolve_left (nt _ (.inr rfl)))
  · rw [now]
    rw [get] at hy
    split at hy
    · next e =>
      subst e
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨h1, h2⟩ := (hf x hx).2 tm hp
      exact h.play r' x tm hx (h2 ▸ ha) h1
    · exact h.play r' y tm hy ha hp
  · rw [blocks]; exact h.refs
  · rw [blocks]; exact h.base
  · obtain ⟨x, hx, k⟩ := back hy
    exact h.cps r' x c hx hM (k.cp ▸ hc)
  · obtain ⟨x, hx, kp⟩ := back hy
    have := h.item r' (sub _ hr') x b k j hx (kp.src ▸ hs)
    rw [kp.intro, kp.node]
    simp only [St.shownIds, blocks]; exact this
  · obtain ⟨x, hx, kp⟩ := back hy
    rw [kp.intro]; exact h.log r' x b k j hx hM (kp.src ▸ hs)
  · obtain ⟨x1, hx1, k1⟩ := back h1
    obtain ⟨x2, hx2, k2⟩ := back h2
    exact h.uniq r1 r2 x1 x2 b k j hx1 hx2 m1 m2 (k1.src ▸ s1) (k2.src ▸ s2)

/-- A task that changes nothing. -/
theorem Mid.skip {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {t : Task} (h : Mid C M I0 D (t :: rem) none S)
    (ht : ∀ r x, (t = .deferred r ∨ t = .begin r) → S.runs[r]? = some x → x.aborted ≠ none) : Mid C M I0 D rem none S := by
  refine ⟨h.core, h.len, fun r hr => h.pend r (List.mem_cons_of_mem _ hr), h.nodup.sublist ((List.sublist_cons_self t _).filterMap _),
    fun r hr => h.begin_ r (List.mem_cons_of_mem _ hr), fun r x hx ha hp hh => ?_, h.play, h.refs, h.base, h.cps, fun r hr => h.item r (List.mem_cons_of_mem _ hr),
    h.log, h.uniq, h.made⟩
  rcases h.task r x hx ha hp hh with ⟨h1, h2⟩ | h1
  · refine .inl ⟨h1, (List.mem_cons.1 h2).resolve_left fun e => ht r x (.inl e.symm) hx ha⟩
  · exact .inr ((List.mem_cons.1 h1).resolve_left fun e => ht r x (.inr e.symm) hx ha)

/-- A deferred configuration changes only an entry of the maps. -/
theorem Core.maps {S : St} (h : Core C S) (mp : Nat → Pkg21StdlibMotion05.St) : Core C { S with maps := mp } ∧ Le S { S with maps := mp } :=
  h.congr C Rat.le_refl rfl rfl rfl

/-- What a task of a run leaves: the elements, the clock, and in the queue only the beginning of a delay. -/
structure Calm (S S' : St) : Prop where
  le : Le S S'
  skel : SameSkel S S'
  now : S'.now = S.now
  groups : S'.groups = S.groups
  tasks : ∃ extra, S'.tasks = S.tasks ++ extra ∧ ∀ t ∈ extra, ∃ r, t = Task.begin r

theorem Calm.refl (S : St) : Calm S S := ⟨.refl S, .refl S, rfl, rfl, [], by simp, by simp⟩
theorem Calm.trans {A B D : St} (h : Calm A B) (g : Calm B D) : Calm A D := by
  obtain ⟨e1, h1, h2⟩ := h.tasks
  obtain ⟨e2, g1, g2⟩ := g.tasks
  refine ⟨h.le.trans g.le, h.skel.trans g.skel, g.now.trans h.now, g.groups.trans h.groups, e1 ++ e2, by rw [g1, h1, List.append_assoc], fun t ht => ?_⟩
  exact (List.mem_append.1 ht).elim (h2 t) (g2 t)

end Pkg21StdlibMotion06
end SvelteRender
