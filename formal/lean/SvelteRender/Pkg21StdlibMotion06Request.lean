/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: a request (TransitionIn, TransitionOut) during a
  flush, and the entries that it makes in the maps of `crossfade`.
-/
import SvelteRender.Pkg21StdlibMotion06Mid

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js transition)
open Pkg21StdlibMotion05 (keyOf normKey at_put Closure Trans)

variable {C : Ctx}

theorem Asked.mono {D D' : List Req} (h : ∀ q ∈ D, q ∈ D') {b k j : Nat} (a : Asked D b k j) : Asked D' b k j := by
  obtain ⟨q, hq, e⟩ := a; exact ⟨q, h q hq, e⟩

/-- A step that may append one run, abort runs of earlier flushes, and change the managers of requested
    directives. -/
theorem Mid.step {M : Nat} {I0 : Nat → Nat → Item} {D D' : List Req} {rem : List Task} {S S' : St} {hole : Option Nat}
    (h : Mid C M I0 D rem none S) (c : Core C S') (l : Le S S') (now : S'.now = S.now) (new : Option Run) (extra : List Task)
    (tasks : S'.tasks = S.tasks ++ extra) (len : S'.runs.length = S.runs.length + new.toList.length)
    (old : ∀ (r : Nat) (y' : Run), r < S.runs.length → S'.runs[r]? = some y' → ∃ y, S.runs[r]? = some y ∧ (y' = y ∨ ((r < M ∨ ∃ cf, y.got = .now cf) ∧ Soft y y')))
    (get : S'.runs[S.runs.length]? = new)
    (new0 : new = none → extra = [] ∧ hole = none)
    (new1 : ∀ x, new = some x → x.phase = .task ∧ x.aborted = none ∧ x.req = S.now ∧ (∀ c, x.cp = some c → c < M) ∧
      ((x.cf ≠ none ∧ extra = [] ∧ hole = some S.runs.length) ∨ (x.cf = none ∧ extra = [.deferred S.runs.length] ∧ hole = none ∧ ∃ i c, x.got = .later i c)))
    (sub : ∀ q ∈ D, q ∈ D')
    (src : ∀ x b k j, new = some x → x.src = .dir b k j → (⟨b, k, j, x.intro⟩ : Req) ∈ D' ∧ ¬ Asked D b k j ∧
      (x.cf = none → if x.intro then (k, x.node) ∈ S.shownIds b else ∃ i ∈ (S.blocks b).leaving, i.id = (k, x.node) ∧ ∃ g l, i.out = some (g, l) ∧ j ∈ l))
    (made : ∀ q ∈ D', q ∉ D → ∀ d, (C.dirs q.blk)[q.j]? = some d → (q.intro = true → d.isIn = true) → ∃ x, new = some x ∧
      x.src = .dir q.blk q.key q.j ∧ x.intro = q.intro ∧ x.called = ((I0 q.blk q.key).mans q.j).got.isNone ∧ x.node = (I0 q.blk q.key).node)
    (shown : ∀ b, S'.shownIds b = S.shownIds b)
    (items : ∀ b, ∀ i' ∈ (S'.blocks b).items, ∃ i ∈ (S.blocks b).items, i'.id = i.id ∧ i'.out = i.out ∧ ∀ j, i'.mans j = i.mans j ∨ Asked D' b i.key j)
    (fwd : ∀ b, ∀ i ∈ (S.blocks b).leaving, ∃ i' ∈ (S'.blocks b).leaving, i'.id = i.id ∧ i'.out = i.out) :
    Mid C M I0 D' rem hole S' := by
  have split : ∀ {r : Nat} {y : Run}, S'.runs[r]? = some y → r < S.runs.length ∨ (r = S.runs.length ∧ new = some y) := fun {r y} hy => by
    have := run_lt hy
    rw [len] at this
    cases hn : new with
    | none => rw [hn] at this; exact .inl this
    | some x =>
      rw [hn] at this
      by_cases hr : r < S.runs.length
      · exact .inl hr
      · obtain rfl : r = S.runs.length := by simp at this; omega
        rw [get, hn] at hy; exact .inr ⟨rfl, hy⟩
  have back : ∀ {r : Nat} {y : Run}, S'.runs[r]? = some y → r < S.runs.length → ∃ x, S.runs[r]? = some x ∧ Keep x y := fun {r y} hy hr => by
    obtain ⟨z, hz, o⟩ := old r y hr hy
    rcases o with rfl | ⟨_, o⟩
    · exact ⟨y, hz, .refl y⟩
    · exact ⟨z, hz, o.keep⟩
  have mem : ∀ t, t ∈ rem ++ S'.tasks ↔ t ∈ rem ++ S.tasks ∨ t ∈ extra := fun t => by
    rw [tasks]; simp only [List.mem_append, or_assoc]
  have dfr : ∀ r, Task.deferred r ∈ rem ++ S'.tasks → (Task.deferred r ∈ rem ++ S.tasks ∧ r < S.runs.length) ∨
      (r = S.runs.length ∧ ∃ x, new = some x ∧ x.cf = none ∧ hole = none ∧ (∃ i c, x.got = .later i c) ∧ x.phase = .task ∧ x.aborted = none ∧ x.req = S.now) := fun r hr => by
    rcases (mem _).1 hr with hr | hr
    · obtain ⟨_, x, hx, _⟩ := h.pend r hr
      exact .inl ⟨hr, run_lt hx⟩
    · cases hn : new with
      | none => rw [(new0 hn).1] at hr; cases hr
      | some x =>
        obtain ⟨p1, p2, p3, p4, p5⟩ := new1 x hn
        rcases p5 with ⟨_, p6, _⟩ | ⟨p6, p7, p8, p9⟩
        · rw [p6] at hr; cases hr
        · rw [p7] at hr
          have := List.mem_singleton.1 hr
          injection this with this
          exact .inr ⟨this, x, rfl, p6, p8, p9, p1, p2, p3⟩
  have hole_lt : ∀ r, r < S.runs.length → hole ≠ some r := fun r hr => by
    cases hn : new with
    | none => rw [(new0 hn).2]; exact fun e => by cases e
    | some x =>
      obtain ⟨_, _, _, _, p⟩ := new1 x hn
      rcases p with ⟨_, _, p⟩ | ⟨_, _, p, _⟩ <;> rw [p]
      · exact fun e => by injection e with e; omega
      · exact fun e => by cases e
  refine ⟨c, by rw [len]; exact Nat.le_trans h.len (Nat.le_add_right _ _), fun r hr => ?_, ?_, fun r hr => ?_, fun r y hy ha hp hh => ?_, fun r y tm hy ha hp => ?_,
    fun b i' hi j r hr hM => ?_, fun b i' hi => ?_, fun r y c hy hM hc => ?_, fun r hr y b k j hy hs => ?_, fun r y b k j hy hM hs => ?_,
    fun r1 r2 y1 y2 b k j h1 h2 m1 m2 s1 s2 => ?_, fun q hq d hd hi => ?_⟩
  · rcases dfr r hr with ⟨hr, hl⟩ | ⟨rfl, x, hn, h1, h2, h3, h4, h5, h6⟩
    · refine ⟨hole_lt r hl, ?_⟩
      obtain ⟨_, x, hx, p1, p⟩ := h.pend r hr
      have p' := p
      obtain ⟨y, hy, _⟩ := l.runs r x hx
      obtain ⟨z, hz, o⟩ := old r y hl hy
      obtain rfl : x = z := Option.some.inj (hx.symm.trans hz)
      rcases o with rfl | ⟨o, _⟩
      · exact ⟨y, hy, p1, by rw [now]; exact p⟩
      · rcases o with o | ⟨cf, o⟩
        · omega
        · obtain ⟨_, _, _, ⟨i, c, e⟩, _⟩ := p'
          rw [o] at e; cases e
    · rw [h2]; exact ⟨fun e => (by cases e), x, by rw [get, hn], h.len, h5, h4, h1, h3, by rw [now]; exact h6⟩
  · rw [tasks, ← List.append_assoc, List.filterMap_append, List.nodup_append]
    refine ⟨h.nodup, ?_, fun a ha b hb e => ?_⟩
    · cases hn : new with
      | none => rw [(new0 hn).1]; exact List.nodup_nil
      | some x =>
        obtain ⟨_, _, _, _, p⟩ := new1 x hn
        rcases p with ⟨_, p, _⟩ | ⟨_, p, _⟩ <;> rw [p] <;> simp [Task.run?]
    · subst e
      obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 ha
      obtain ⟨t', ht', e'⟩ := List.mem_filterMap.1 hb
      cases t with
      | deferred r =>
        obtain ⟨_, x, hx, _⟩ := h.pend r ht
        have := run_lt hx
        cases hn : new with
        | none => rw [(new0 hn).1] at ht'; cases ht'
        | some x =>
          obtain ⟨_, _, _, _, p⟩ := new1 x hn
          rcases p with ⟨_, p, _⟩ | ⟨_, p, _⟩ <;> rw [p] at ht'
          · cases ht'
          · rw [List.mem_singleton.1 ht'] at e'
            simp only [Task.run?, Option.some.injEq] at e e'
            omega
      | begin r => cases e
      | apply _ _ => cases e
  · rcases (mem _).1 hr with hr | hr
    · obtain ⟨x, cf, hx, hc, hi⟩ := h.begin_ r hr
      obtain ⟨y, hy, k⟩ := l.runs r x hx
      exact ⟨y, cf, hy, k.cf cf hc, hi⟩
    · cases hn : new with
      | none => rw [(new0 hn).1] at hr; cases hr
      | some x =>
        obtain ⟨_, _, _, _, p⟩ := new1 x hn
        rcases p with ⟨_, p, _⟩ | ⟨_, p, _⟩ <;> rw [p] at hr
        · cases hr
        · have := List.mem_singleton.1 hr; cases this
  · rcases split hy with hl | ⟨rfl, hn⟩
    · obtain ⟨z, hz, o⟩ := old r y hl hy
      rcases o with rfl | ⟨_, o⟩
      · rcases h.task r y hz ha hp (fun e => by cases e) with ⟨h1, h2⟩ | h1
        · exact .inl ⟨h1, (mem _).2 (.inl h2)⟩
        · exact .inr ((mem _).2 (.inl h1))
      · rcases h.task r z hz (o.aborted ha) (o.phase ▸ hp) (fun e => by cases e) with ⟨h1, h2⟩ | h1
        · exact .inl ⟨by rw [o.cf]; exact h1, (mem _).2 (.inl h2)⟩
        · exact .inr ((mem _).2 (.inl h1))
    · obtain ⟨_, _, _, _, p⟩ := new1 y hn
      rcases p with ⟨_, _, p⟩ | ⟨p1, p, _⟩
      · exact absurd p hh
      · exact .inl ⟨p1, (mem _).2 (.inr (by rw [p]; exact List.mem_singleton.2 rfl))⟩
  · rw [now]
    rcases split hy with hl | ⟨rfl, hn⟩
    · obtain ⟨z, hz, o⟩ := old r y hl hy
      rcases o with rfl | ⟨_, o⟩
      · exact h.play r y tm hz ha hp
      · exact h.play r z tm hz (o.aborted ha) (o.phase ▸ hp)
    · rw [(new1 y hn).1] at hp; cases hp
  · obtain ⟨i, hi, e1, _, e3⟩ := items b i' hi
    rw [show i'.key = i.key from congrArg Prod.fst e1]
    rcases e3 j with e | e
    · rw [e] at hr; exact (h.refs b i hi j r hr hM).mono sub
    · exact e
  · obtain ⟨i, hi, e1, e2, e3⟩ := items b i' hi
    obtain ⟨b1, b2, b3⟩ := h.base b i hi
    rw [show i'.key = i.key from congrArg Prod.fst e1, show i'.node = i.node from congrArg Prod.snd e1, e2]
    refine ⟨b1, fun j hj => ?_, fun g m hg => ?_⟩
    · rcases e3 j with e | e
      · rw [e]; exact b2 j fun a => hj (a.mono sub)
      · exact absurd e hj
    · obtain ⟨m', h1, h2⟩ := b3 g m hg
      exact ⟨m', h1, fun j hj hj' => h2 j hj fun a => hj' (a.mono sub)⟩
  · rcases split hy with hl | ⟨rfl, hn⟩
    · obtain ⟨z, hz, kp⟩ := back hy hl
      exact h.cps r z c hz hM (kp.cp ▸ hc)
    · exact (new1 y hn).2.2.2.1 c hc
  · have fin : (if y.intro then (k, y.node) ∈ S.shownIds b else ∃ i ∈ (S.blocks b).leaving, i.id = (k, y.node) ∧ ∃ g l, i.out = some (g, l) ∧ j ∈ l) := by
      rcases dfr r hr with ⟨hr, hl⟩ | ⟨rfl, x, hn, h1, _⟩
      · obtain ⟨z, hz, kp⟩ := back hy hl
        have := h.item r hr z b k j hz (kp.src ▸ hs)
        rwa [← kp.intro, ← kp.node] at this
      · obtain rfl : y = x := by rw [get, hn] at hy; exact (Option.some.inj hy).symm
        exact (src y b k j hn hs).2.2 h1
    rw [shown]
    split at fin
    · next hi => rw [ite_eq_left hi]; exact fin
    · next hi =>
      rw [ite_eq_right hi]
      obtain ⟨i, hi, h1, g, m, h2, h3⟩ := fin
      obtain ⟨i', hi', e1, e2⟩ := fwd b i hi
      exact ⟨i', hi', e1.trans h1, g, m, e2.trans h2, h3⟩
  · rcases split hy with hl | ⟨rfl, hn⟩
    · obtain ⟨z, hz, kp⟩ := back hy hl
      have := h.log r z b k j hz hM (kp.src ▸ hs)
      rw [kp.intro]; exact sub _ this
    · exact (src y b k j hn hs).1
  · rcases split h1 with l1 | ⟨rfl, n1⟩ <;> rcases split h2 with l2 | ⟨rfl, n2⟩
    · obtain ⟨z1, hz1, k1⟩ := back h1 l1
      obtain ⟨z2, hz2, k2⟩ := back h2 l2
      exact h.uniq r1 r2 z1 z2 b k j hz1 hz2 m1 m2 (k1.src ▸ s1) (k2.src ▸ s2)
    · obtain ⟨z1, hz1, k1⟩ := back h1 l1
      exact absurd ⟨_, h.log r1 z1 b k j hz1 m1 (k1.src ▸ s1), rfl, rfl, rfl⟩ (src y2 b k j n2 s2).2.1
    · obtain ⟨z2, hz2, k2⟩ := back h2 l2
      exact absurd ⟨_, h.log r2 z2 b k j hz2 m2 (k2.src ▸ s2), rfl, rfl, rfl⟩ (src y1 b k j n1 s1).2.1
    · rfl
  · by_cases hD : q ∈ D
    · exact made_mono l now (h.made q hD d hd hi)
    · obtain ⟨x, hn, e1, e2, e3, e4⟩ := made q hq hD d hd hi
      exact ⟨S.runs.length, x, h.len, by rw [get, hn], e1, e2, by rw [now]; exact (new1 x hn).2.2.1, e3, e4⟩

/-! ### The maps during the update -/

/-- The entries of the maps of `crossfade` are those of the calls whose deferred configurations have not run, and
    each such call has an entry under its key. (sec-makecrossfadetransition, step 1.b) -/
def Ent (C : Ctx) (S : St) : Prop :=
  (∀ i w κ n, (S.maps i).at w κ = some n → ∃ (r : Nat) (x : Run) (p : Nat), Task.deferred r ∈ S.tasks ∧ S.runs[r]? = some x ∧ x.called = true ∧
    x.got = .later i (clos w n p) ∧ normKey (keyOf C.H p) = normKey κ) ∧
  ∀ (r : Nat) (x : Run) i w n p, Task.deferred r ∈ S.tasks → S.runs[r]? = some x → x.called = true → x.got = .later i (clos w n p) →
    (S.maps i).at w (keyOf C.H p) ≠ none

theorem clos_inj {w w' : Bool} {n n' p p' : Nat} (h : clos w n p = clos w' n' p') : w = w' ∧ n = n' ∧ p = p' := by
  simp only [clos, Closure.mk.injEq, Trans.mk.injEq] at h
  exact ⟨h.1.1, h.2.1, h.2.2.1⟩

/-- A step that calls neither `send` nor `receive`. -/
theorem Ent.keep {S S' : St} (h : Ent C S) (l : Le S S') (hm : S'.maps = S.maps) (hr : ∀ r, Task.deferred r ∈ S.tasks → Task.deferred r ∈ S'.tasks)
    (hn : ∀ (r : Nat) (y : Run), Task.deferred r ∈ S'.tasks → S'.runs[r]? = some y → y.called = true →
      ∃ x, Task.deferred r ∈ S.tasks ∧ S.runs[r]? = some x) : Ent C S' := by
  refine ⟨fun i w κ n e => ?_, fun r y i w n p ht hy hc hg => ?_⟩
  · rw [hm] at e
    obtain ⟨r, x, p, h1, h2, h3, h4, h5⟩ := h.1 i w κ n e
    obtain ⟨y, hy, k⟩ := l.runs r x h2
    exact ⟨r, y, p, hr r h1, hy, k.called.trans h3, k.got.trans h4, h5⟩
  · obtain ⟨x, h1, h2⟩ := hn r y ht hy hc
    obtain ⟨y', hy', k⟩ := l.runs r x h2
    obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    rw [hm]
    exact h.2 r x i w n p h1 h2 (k.called ▸ hc) (k.got ▸ hg)

/-- A call of `send` or `receive`. -/
theorem Ent.call {S S' : St} (h : Ent C S) (l : Le S S') (i0 : Nat) (w0 : Bool) (n0 p0 : Nat) (r0 : Nat) (x0 : Run)
    (hm : S'.maps = fun i => if i = i0 then (S.maps i0).put w0 (keyOf C.H p0) (some n0) else S.maps i)
    (hr : ∀ r, Task.deferred r ∈ S'.tasks ↔ Task.deferred r ∈ S.tasks ∨ r = r0) (h0 : S'.runs[r0]? = some x0) (hc0 : x0.called = true)
    (hg0 : x0.got = .later i0 (clos w0 n0 p0))
    (hp : ∀ r, Task.deferred r ∈ S.tasks → ∃ x, S.runs[r]? = some x) : Ent C S' := by
  refine ⟨fun i w κ n e => ?_, fun r y i w n p ht hy hc hg => ?_⟩
  · rw [hm] at e
    dsimp only at e
    have old : (S.maps i).at w κ = some n → ∃ (r : Nat) (x : Run) (p : Nat), Task.deferred r ∈ S'.tasks ∧ S'.runs[r]? = some x ∧ x.called = true ∧
        x.got = .later i (clos w n p) ∧ normKey (keyOf C.H p) = normKey κ := fun e => by
      obtain ⟨r, x, p, h1, h2, h3, h4, h5⟩ := h.1 i w κ n e
      obtain ⟨y, hy, k⟩ := l.runs r x h2
      exact ⟨r, y, p, (hr r).2 (.inl h1), hy, k.called.trans h3, k.got.trans h4, h5⟩
    split at e
    · next hi =>
      subst hi
      rw [at_put] at e
      split at e
      · next hw =>
        obtain ⟨rfl, hk⟩ := hw
        obtain rfl := Option.some.inj e
        exact ⟨r0, x0, p0, (hr r0).2 (.inr rfl), h0, hc0, hg0, hk.symm⟩
      · exact old e
    · exact old e
  · have put : ∀ v, (S.maps i).at w (keyOf C.H p) = some v → (S'.maps i).at w (keyOf C.H p) ≠ none := fun v hv => by
      rw [hm]
      dsimp only
      split
      · next hi =>
        subst hi
        rw [at_put]; split
        · exact fun e => by cases e
        · rw [hv]; exact fun e => by cases e
      · rw [hv]; exact fun e => by cases e
    rcases (hr r).1 ht with ht | rfl
    · obtain ⟨x, hx⟩ := hp r ht
      obtain ⟨y', hy', k⟩ := l.runs r x hx
      obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
      have := h.2 r x i w n p ht hx (k.called ▸ hc) (k.got ▸ hg)
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 this
      exact put v hv
    · obtain rfl : y = x0 := Option.some.inj (hy.symm.trans h0)
      rw [hg0] at hg
      injection hg with e1 e2
      obtain ⟨rfl, rfl, rfl⟩ := clos_inj e2
      rw [hm]
      dsimp only
      rw [e1, ite_eq_left rfl, at_put, ite_eq_left ⟨rfl, rfl⟩]
      exact fun e => by cases e

end Pkg21StdlibMotion06
end SvelteRender
