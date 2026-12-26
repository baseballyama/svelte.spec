/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: which runs a flush makes, and which nodes `send` and
  `receive` pair in it.
-/
import SvelteRender.Pkg21StdlibMotion06Styles

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (keyOf normKey at_put callDeferred flip)
open Pkg21StdlibMotion03 (Val crossfadeConfiguration isFn callVal)

variable {C : Ctx}

/-! ### Every deferred configuration that is recorded waits in the queue -/

/-- A step that queues a task for every run that it makes with a deferred configuration. (sec-runtransition, step 2.b) -/
def Queues (S S' : St) : Prop := (∀ t ∈ S.tasks, t ∈ S'.tasks) ∧ ∀ (r : Nat) (y : Run) i c, S'.runs[r]? = some y → y.got = .later i c →
  (∃ x, S.runs[r]? = some x ∧ x.got = .later i c) ∨ Task.deferred r ∈ S'.tasks

theorem Queues.refl (S : St) : Queues S S := ⟨fun _ h => h, fun _ y _ _ h g => .inl ⟨y, h, g⟩⟩
theorem Queues.trans {A B D : St} (h : Queues A B) (g : Queues B D) : Queues A D := ⟨fun t m => g.1 t (h.1 t m), fun r y i c hy hg => by
  rcases g.2 r y i c hy hg with ⟨x, hx, hg'⟩ | m
  · exact (h.2 r x i c hx hg').imp id (g.1 _)
  · exact .inr m⟩

theorem Queues.same {S S' : St} (ht : S'.tasks = S.tasks) (hr : S'.runs = S.runs) : Queues S S' :=
  ⟨fun _ h => by rw [ht]; exact h, fun _ y _ _ h g => .inl ⟨y, by rw [← hr]; exact h, g⟩⟩

theorem Queues.onRun (S : St) (r : Nat) (f : Run → Run) (hf : ∀ x, (f x).got = x.got) : Queues S (S.onRun r f) :=
  ⟨fun _ h => h, fun r' y i c hy hg => by
    rw [onRun_get] at hy
    split at hy
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact .inl ⟨x, hx, (hf x).symm.trans hg⟩
    · exact .inl ⟨y, hy, hg⟩⟩

theorem abort_got (w : Why) (x : Run) : (x.abort w).got = x.got := by unfold Run.abort; split <;> rfl

theorem Queues.abortOpt (S : St) (w : Why) (o : Option Nat) : Queues S (abortOpt S w o) := by
  cases o with
  | none => exact .refl S
  | some r => exact .onRun S r _ (abort_got w)

theorem Queues.onItem (S : St) (b k n : Nat) (f : Item → Item) : Queues S (S.onItem b k n f) := .same rfl rfl

theorem Queues.finish (S : St) (r : Nat) : Queues S (finishRun S r) := by
  unfold finishRun
  split
  · exact .refl S
  · dsimp only
    have h1 : Queues S (S.onRun r fun x => { x with phase := .fin }) := .onRun S r _ fun _ => rfl
    split
    · exact h1
    · split
      · exact h1.trans (.onRun _ r _ (abort_got _))
      · split
        · exact (h1.trans (.onRun _ r _ (abort_got _))).trans (.onItem ..)
        · exact h1.trans (.onItem ..)

theorem Queues.start (S : St) (r : Nat) : Queues S (startRun C S r) := by
  unfold startRun
  split
  · exact .refl S
  · split
    · exact .refl S
    · dsimp only
      have h1 := fun o => Queues.abortOpt S (.replaced r) o
      split
      · refine Queues.trans ((h1 _).trans (.onRun _ r _ ?_)) (.finish _ r); exact fun _ => rfl
      · exact (h1 _).trans (.onRun _ r _ fun _ => rfl)

theorem Queues.launch (S : St) (r : Nat) (cf : Cf) (cp : Option Nat) : Queues S (launch C S r cf cp) := by
  unfold Pkg21StdlibMotion06.launch
  have h1 : Queues S (deactivate S cp) := by
    cases cp with
    | none => exact .refl S
    | some c => exact .onRun S c _ fun _ => rfl
  dsimp only
  split
  · exact h1.trans (.start _ r)
  · exact h1.trans ⟨fun _ h => List.mem_append_left _ h, fun _ y _ _ h g => .inl ⟨y, h, g⟩⟩

theorem Queues.run (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) :
    Queues S (runTransition C S node src intro g called cp) := by
  have h1 : Queues S (appended S (newRun S node src intro g called cp)) := by
    refine ⟨fun t h => ?_, fun r y i c hy hg => ?_⟩
    · unfold appended; dsimp only; split
      · exact h
      · exact List.mem_append_left _ h
    · have hy : (S.runs ++ [newRun S node src intro g called cp])[r]? = some y := hy
      by_cases hr : r < S.runs.length
      · rw [List.getElem?_append_left hr] at hy; exact .inl ⟨y, hy, hg⟩
      · have hl := (List.getElem?_eq_some_iff.1 hy).1
        rw [List.length_append, List.length_singleton] at hl
        obtain rfl : r = S.runs.length := by omega
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hy
        obtain rfl := Option.some.inj hy
        refine .inr ?_
        unfold appended; dsimp only; rw [hg]; exact List.mem_append_right _ List.mem_cons_self
  rw [runTransition_eq]
  split
  · exact h1.trans (.launch _ _ _ _)
  · exact h1

theorem Queues.request (S : St) (q : Req) : Queues S (request C S q) := by
  unfold Pkg21StdlibMotion06.request
  dsimp only
  split
  · next it d _ _ =>
    split
    · exact .abortOpt ..
    · have h1 : Queues S (if (q.intro && !d.isOut) = true then Pkg21StdlibMotion06.abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) := by
        split
        · exact .abortOpt ..
        · exact .refl S
      generalize (if (q.intro && !d.isOut) = true then Pkg21StdlibMotion06.abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) = S1 at *
      have h2 : Queues S1 (match (it.mans q.j).got with | some g => (S1, g) | none => callDir C S1 it.node d q.key).1 := by
        split
        · exact .refl S1
        · unfold callDir
          split
          · exact .refl S1
          · exact .same rfl rfl
      exact ((h1.trans h2).trans (.onItem ..)).trans (.run ..)
  · exact .refl S

theorem Queues.fold {α : Type} {f : St → α → St} (hf : ∀ S a, Queues S (f S a)) : ∀ (l : List α) (S : St), Queues S (l.foldl f S)
  | [], S => .refl S
  | a :: l, S => (hf S a).trans (Queues.fold hf l _)

theorem Queues.updDom (S : St) (b : Nat) (ks : List Nat) : Queues S (updDom C b ks S) := ⟨fun t h => by
  unfold Pkg21StdlibMotion06.updDom; dsimp only; split
  · exact List.mem_append_left _ h
  · exact h, fun _ y _ _ h g => .inl ⟨y, h, g⟩⟩

theorem Queues.update (S : St) (want : Nat → List Nat) : Queues S (update C S want) := by
  unfold Pkg21StdlibMotion06.update
  dsimp only
  refine ((Queues.fold (fun S b => ?_) _ S).trans (.fold .request _ _)).trans ⟨fun _ h => h, fun r y i c hy hg => ?_⟩
  · exact (Queues.updDom S b _).trans (.fold .request _ _)
  · obtain ⟨x, hx, s⟩ := sweep_soft hy
    refine .inl ⟨x, hx, ?_⟩
    rw [sweep_get, hx] at hy
    have hy := Option.some.inj hy
    rw [← hg, ← hy]
    dsimp only
    split
    · exact (abort_got _ _).symm
    · rfl

/-! ### The requests of a flush -/

/-- The update of `S` to the collections `want` requests the transition `q` of the directive `d`: the outro of a
    directive with `out` of an item that is removed; the intro of a directive with `in` of an item that is inserted, or
    that is selected again while it was being removed. (sec-pausetransitions, sec-resumetransitions, sec-maybescheduleintro) -/
def Asks (C : Ctx) (S : St) (want : Nat → List Nat) (q : Req) (d : Dir) : Prop :=
  q.blk < C.n ∧ (C.dirs q.blk)[q.j]? = some d ∧ (if q.intro then d.isIn else d.isOut) = true ∧
    if q.intro then q.key ∈ want q.blk ∧ (S.blocks q.blk).find q.key = none else q.key ∉ want q.blk ∧ ∃ i ∈ (S.blocks q.blk).shown, i.key = q.key

/-- The configuration that the manager of the directive has kept, if any: the function is not called then.
    (sec-transitionin, sec-transitionout, sec-transition-config-reuse) -/
def kept (C : Ctx) (S : St) (want : Nat → List Nat) (q : Req) : Option Got :=
  if q.intro then ((itemFor C S q.blk (want q.blk) q.key).mans q.j).got
  else match (S.blocks q.blk).find q.key with
    | some i => (i.mans q.j).got
    | none => none

theorem Flushed.asks {S : St} {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2) (q : Req) (d : Dir)
    (hd : (C.dirs q.blk)[q.j]? = some d) (hi : (if q.intro then d.isIn else d.isOut) = true) : q ∈ D ↔ Asks C S want q d := by
  rw [h.asked, mem_updReqs, mem_newReqs]
  unfold Asks
  constructor
  · rintro ⟨h1, ⟨_, d', hd', (⟨e, h2, h3, _⟩ | ⟨e, h2, _, h3⟩)⟩ | ⟨_, e, h2, h3, _⟩⟩
    · exact ⟨h1, hd, hi, by rw [ite_eq_left e]; exact ⟨h2, h3⟩⟩
    · exact ⟨h1, hd, hi, by rw [ite_eq_right (by rw [e]; exact Bool.false_ne_true)]; exact ⟨h2, h3⟩⟩
    · exact ⟨h1, hd, hi, by rw [ite_eq_left e]; exact ⟨h2, h3⟩⟩
  · rintro ⟨h1, _, _, h2⟩
    refine ⟨h1, ?_⟩
    split at h2
    · next e =>
      rw [ite_eq_left e] at hi
      cases ho : (S.blocks q.blk).findOut q.key with
      | none => exact .inr ⟨rfl, e, h2.1, h2.2, rfl, d, hd, hi⟩
      | some i => exact .inl ⟨rfl, d, hd, .inl ⟨e, h2.1, h2.2, by simp⟩⟩
    · next e =>
      rw [ite_eq_right e] at hi
      exact .inl ⟨rfl, d, hd, .inr ⟨by simpa using e, h2.1, hi, h2.2⟩⟩

/-- The run of a request: the directive and the direction, the moment of the flush, whether the function was
    called, and the element. (sec-runtransition) -/
def RunOf (C : Ctx) (S S' : St) (want : Nat → List Nat) (q : Req) (r : Nat) (x : Run) : Prop :=
  S.runs.length ≤ r ∧ S'.runs[r]? = some x ∧ x.src = .dir q.blk q.key q.j ∧ x.intro = q.intro ∧ x.req = S.now ∧ x.called = (kept C S want q).isNone ∧
    if q.intro then (q.key, x.node) ∈ S'.shownIds q.blk else (q.key, x.node) ∈ S.shownIds q.blk

theorem RunOf.mono {S S1 S2 : St} {want : Nat → List Nat} {q : Req} {r : Nat} {x : Run} (h : RunOf C S S1 want q r x) (l : Le S1 S2)
    (sk : ∀ b, S2.shownIds b = S1.shownIds b) : ∃ y, RunOf C S S2 want q r y ∧ Keep x y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨y, hy, k⟩ := l.runs r x h2
  refine ⟨y, ⟨h1, hy, k.src.trans h3, k.intro.trans h4, k.req.trans h5, k.called.trans h6, ?_⟩, k⟩
  rw [sk, k.node]; exact h7

theorem Flushed.shown1 {S : St} {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2) (b : Nat) :
    N.shownIds b = S1.shownIds b := by rw [h.destroyed]; rfl

theorem Flushed.made {S : St} (h0 : Rest C S) {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2)
    {q : Req} {d : Dir} (hq : Asks C S want q d) : ∃ r x, RunOf C S N want q r x := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hD := (h.asks q d h2 h3).2 ⟨h1, h2, h3, h4⟩
  obtain ⟨r, x, m1, m2, m3, m4, m5, m6, m7⟩ := h.mid.made q hD d h2 fun e => by rw [ite_eq_left e] at h3; exact h3
  refine ⟨r, x, m1, m2, m3, m4, m5.trans h.nowN, ?_, ?_⟩
  · rw [m6]
    unfold kept
    split at h4
    · next e => rw [ite_eq_left e, (h.upd.mans _ h1 _ h4.1).1]
    · next e =>
      rw [ite_eq_right e] at h3 ⊢
      obtain ⟨i, hi, hk⟩ := h4.2
      have hf := h0.core.bi.find hi
      rw [hk] at hf
      have := (h.upd.gone _ h1 i hi (by rw [hk]; exact h4.1)).2 q.j d h2 h3
      rw [hk] at this
      rw [this, hf]
  · rw [m7]
    split at h4
    · next e => rw [ite_eq_left e, h.shown1]; exact (h.upd.mans _ h1 _ h4.1).2.1
    · next e =>
      rw [ite_eq_right e]
      obtain ⟨i, hi, hk⟩ := h4.2
      have := (h.upd.gone _ h1 i hi (by rw [hk]; exact h4.1)).1
      rw [hk] at this
      rw [this]
      exact List.mem_map.2 ⟨i, hi, by rw [← hk]; rfl⟩

/-- A run of this flush with a deferred configuration comes from a request of that function of `crossfade`, and it
    waits in the queue. (sec-runtransition, step 2.b) -/
theorem Flushed.origin {S : St} {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2)
    {r : Nat} {x : Run} {i n p : Nat} {w : Bool} (hr : S.runs.length ≤ r) (hx : N.runs[r]? = some x) (hg : x.got = .later i (clos w n p)) :
    Task.deferred r ∈ N.tasks ∧ n = x.node ∧ ∃ q d, Asks C S want q d ∧ d.fn = .cross i w ∧ d.par q.key = p ∧ x.src = .dir q.blk q.key q.j ∧ x.intro = q.intro := by
  refine ⟨?_, ?_⟩
  · have g := Queues.update (C := C) S want
    rw [← h.updated] at g
    rcases g.2 r x i _ hx hg with ⟨y, hy, _⟩ | m
    · have := run_lt hy; omega
    · exact m
  · have s := (h.mid.core.runs r x hx).src
    unfold SrcOk at s
    split at s
    · next b k j e =>
      obtain ⟨d, hd, hi, got⟩ := s
      unfold GotOk at got
      split at got
      · obtain ⟨_, _, _, _, e'⟩ := got; rw [hg] at e'; cases e'
      · next i' w' hf =>
        rw [hg] at got
        injection got with e1 e2
        obtain ⟨rfl, rfl, rfl⟩ := clos_inj e2
        subst e1
        have hD := h.mid.log r x b k j hx hr e
        exact ⟨rfl, ⟨b, k, j, x.intro⟩, d, (h.asks _ d hd hi).1 hD, hf, rfl, e, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, e'⟩ := s
      rw [hg] at e'; cases e'

theorem Flushed.got {S : St} {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2)
    {q : Req} {d : Dir} (hq : Asks C S want q d) {r : Nat} {x : Run} (hr : RunOf C S N want q r x) {i : Nat} {w : Bool} (hf : d.fn = .cross i w) :
    x.got = .later i (clos w x.node (d.par q.key)) ∧ Task.deferred r ∈ N.tasks := by
  have s := (h.mid.core.runs r x hr.2.1).src
  unfold SrcOk at s
  rw [hr.2.2.1] at s
  dsimp only at s
  obtain ⟨d', hd', _, got⟩ := s
  obtain rfl := Option.some.inj (hq.2.1.symm.trans hd')
  unfold GotOk at got
  rw [hf] at got
  exact ⟨got, (h.origin hr.1 hr.2.1 got).1⟩

/-- Two requests of a flush with the same directive, item and block are the same. -/
theorem Flushed.same {S : St} {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2)
    {q : Req} {r r' : Nat} {x x' : Run} (hr : RunOf C S N want q r x) (hr' : S.runs.length ≤ r') (hx' : N.runs[r']? = some x') (hs : x'.src = .dir q.blk q.key q.j) :
    r' = r := h.mid.uniq r' r x' x _ _ _ hx' hr.2.1 hr' hr.1 hs hr.2.2.1

/-- The directive `d` of the request `q` is the function `send` (`w` false) or `receive` of the call `i` of `crossfade`,
    with the key `κ`. Two keys are the same if SameValueZero says so. (sec-makecrossfadetransition) -/
def Uses (C : Ctx) (q : Req) (d : Dir) (i : Nat) (w : Bool) (κ : Val) : Prop := d.fn = .cross i w ∧ normKey (keyOf C.H (d.par q.key)) = normKey κ

/-- If in a flush one function is called for exactly one request with a key and the other function for exactly one
    request with this key, the run of each request uses the counterpart configuration, computed from the document
    after the update. (lib.transition.crossfade.directive) -/
theorem Flushed.pair {S : St} (h0 : Rest C S) {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2)
    {i : Nat} {w : Bool} {κ : Val} {q q' : Req} {d d' : Dir} (hq : Asks C S want q d) (hq' : Asks C S want q' d') (u : Uses C q d i w κ) (u' : Uses C q' d' i (!w) κ)
    (k : kept C S want q = none) (k' : kept C S want q' = none)
    (only : ∀ p e v, Asks C S want p e → Uses C p e i v κ → p = q ∨ p = q') :
    ∃ r x r' x' T cfg, RunOf C S (Pkg21StdlibMotion06.flush C S want) want q r x ∧ RunOf C S (Pkg21StdlibMotion06.flush C S want) want q' r' x' ∧
      (∃ l1 l2, N.tasks = l1 ++ .deferred r :: l2 ∧ T = l1.foldl (doTask C) { N with tasks := [] }) ∧ T.now = S.now ∧ T.doc = (update C S want).doc ∧
      x.cf = some (.lib cfg) ∧ crossfadeConfiguration C.J (C.world T) x'.node x.node (C.pairs i).defaults (C.H (d.par q.key)).forIn = some cfg := by
  obtain ⟨r, x, hr⟩ := h.made h0 hq
  obtain ⟨r', x', hr'⟩ := h.made h0 hq'
  obtain ⟨g, m⟩ := h.got hq hr u.1
  obtain ⟨g', m'⟩ := h.got hq' hr' u'.1
  have hk : normKey (keyOf C.H (d'.par q'.key)) = normKey (keyOf C.H (d.par q.key)) := u'.2.trans u.2.symm
  have ww : ∀ v, v = w ∨ v = !w := fun v => by cases v <;> cases w <;> simp
  have nw : (!w) ≠ w := by cases w <;> simp
  have dq : ∀ {p : Req} {e : Dir}, Asks C S want p e → p = q → e = d := fun hp e => by subst e; exact Option.some.inj (hp.2.1.symm.trans hq.2.1)
  have dq' : ∀ {p : Req} {e : Dir}, Asks C S want p e → p = q' → e = d' := fun hp e => by subst e; exact Option.some.inj (hp.2.1.symm.trans hq'.2.1)
  have which : ∀ (a : Nat) (y : Run) v n p', Task.deferred a ∈ N.tasks → N.runs[a]? = some y → y.got = .later i (clos v n p') →
      normKey (keyOf C.H p') = normKey (keyOf C.H (d.par q.key)) → (a = r ∧ v = w) ∨ (a = r' ∧ v = !w) := fun a y v n p' ha hy hg he => by
    obtain ⟨_, z, hz, hM, _⟩ := h.mid.pend a (List.mem_append_right _ ha)
    obtain ⟨_, _, p, e, hp, hf, rfl, hs, _⟩ := h.origin hM hy hg
    rcases only p e v hp ⟨hf, he.trans u.2⟩ with rfl | rfl
    · refine .inl ⟨h.same hr hM hy hs, ?_⟩
      rw [dq hp rfl, u.1] at hf; injection hf with _ e; exact e.symm
    · refine .inr ⟨h.same hr' hM hy hs, ?_⟩
      rw [dq' hp rfl, u'.1] at hf; injection hf with _ e; exact e.symm
  have here : (N.maps i).at (!w) (keyOf C.H (d.par q.key)) = some x'.node := by
    have ne := h.ent.2 r' x' i (!w) x'.node _ m' hr'.2.1 (by rw [hr'.2.2.2.2.2.1, k']; rfl) g'
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ne
    obtain ⟨a, y, p, ha, hy, _, hg, he⟩ := h.ent.1 i (!w) _ n hn
    rcases which a y (!w) n p ha hy hg (he.trans hk) with ⟨_, e⟩ | ⟨rfl, _⟩
    · exact absurd e nw
    · obtain rfl := Option.some.inj (hy.symm.trans hr'.2.1)
      rw [g'] at hg
      injection hg with _ e
      rw [at_norm _ _ hk] at hn
      rw [hn, (clos_inj e).2.1]
  obtain ⟨T, cfg, y, t0, t1, t2, hy, hc, hcf⟩ := paired r r' i w (d.par q.key) x'.node N.tasks _ h.mid.shift h.applyOk m x hr.2.1 g here
    (fun _ => h.ent.2 r x i w x.node _ m hr.2.1 (by rw [hr.2.2.2.2.2.1, k]; rfl) g)
    fun a y v n p' ha hy hg he => (which a y v n p' ha hy hg he).imp And.left id
  obtain ⟨l1, l2, _, _, sk, _⟩ := h.le2
  rw [← h.first] at hy
  obtain ⟨z, hz, kz⟩ := l1.runs r x hr.2.1
  obtain rfl := Option.some.inj (hz.symm.trans hy)
  obtain ⟨x2, hx2, k2⟩ := hr.mono (l1.trans l2) sk
  obtain ⟨x2', hx2', k2'⟩ := hr'.mono (l1.trans l2) sk
  obtain ⟨z2, hz2, kz2⟩ := l2.runs r _ hy
  obtain rfl := Option.some.inj (hz2.symm.trans hx2.2.1)
  refine ⟨r, _, r', x2', T, cfg, hx2, hx2', t0, t1.trans h.nowN, t2.trans (by rw [← h.updated]; rfl), kz2.cf _ hc, ?_⟩
  rw [k2.node, k2'.node]; exact hcf

/-- If the other function is not called with the key in the flush, the run of a request of `send` or `receive` uses the
    fallback. (lib.transition.crossfade.directive) -/
theorem Flushed.alone {S : St} (h0 : Rest C S) {want : Nat → List Nat} {I : Nat → Nat → Item} {D : List Req} {S1 N N1 N2 : St} (h : Flushed C S want I D S1 N N1 N2)
    {i : Nat} {w : Bool} {κ : Val} {q : Req} {d : Dir} (hq : Asks C S want q d) (u : Uses C q d i w κ)
    (none' : ∀ p e, Asks C S want p e → Uses C p e i (!w) κ → kept C S want p ≠ none) :
    ∃ r x, RunOf C S (Pkg21StdlibMotion06.flush C S want) want q r x ∧ Falls C i w x.node (d.par q.key) x.cf := by
  obtain ⟨r, x, hr⟩ := h.made h0 hq
  obtain ⟨g, m⟩ := h.got hq hr u.1
  have here : (N.maps i).at (!w) (keyOf C.H (d.par q.key)) = none := by
    cases hn : (N.maps i).at (!w) (keyOf C.H (d.par q.key)) with
    | none => rfl
    | some n =>
      obtain ⟨a, y, p', ha, hy, hc, hg, he⟩ := h.ent.1 i (!w) _ n hn
      obtain ⟨_, z, hz, hM, _⟩ := h.mid.pend a (List.mem_append_right _ ha)
      obtain ⟨_, _, p, e, hp, hf, rfl, hs, _⟩ := h.origin hM hy hg
      obtain ⟨r2, x2, hr2⟩ := h.made h0 hp
      obtain rfl := h.same hr2 hM hy hs
      obtain rfl := Option.some.inj (hy.symm.trans hr2.2.1)
      have := hr2.2.2.2.2.2.1
      rw [hc] at this
      exact absurd (Option.isNone_iff_eq_none.1 this.symm) (none' p e hp ⟨hf, he.trans u.2⟩)
  obtain ⟨y, hy, hF⟩ := Pkg21StdlibMotion06.alone r i w (d.par q.key) N.tasks _ h.mid.shift h.applyOk m x hr.2.1 g here
  obtain ⟨l1, l2, _, _, sk, _⟩ := h.le2
  rw [← h.first] at hy
  obtain ⟨x2, hx2, k2⟩ := hr.mono (l1.trans l2) sk
  obtain ⟨z2, hz2, kz2⟩ := l2.runs r _ hy
  obtain rfl := Option.some.inj (hz2.symm.trans hx2.2.1)
  refine ⟨r, _, hx2, ?_⟩
  rw [k2.node]
  exact ⟨fun e => kz2.cf _ (hF.1 e), fun e => kz2.cf _ (hF.2 e)⟩

/-- For the outro of an `out:` directive, if the implementation does not reuse the configuration of an aborted outro,
    and for the intro of an `in:` directive, the function is called at every request.
    (sec-transitionin, sec-transitionout, sec-transition-config-reuse) -/
theorem fresh {S : St} (h : Rest C S) {want : Nat → List Nat} {q : Req} {d : Dir} (hq : Asks C S want q d)
    (hd : (d.isIn = false ∧ C.reuse = false) ∨ d.isOut = false) : kept C S want q = none := by
  obtain ⟨_, h2, h3, h4⟩ := hq
  unfold kept
  split at h4
  · next e =>
    rw [ite_eq_left e] at h3 ⊢
    have ho : d.isOut = false := hd.resolve_left fun h => by rw [h.1] at h3; cases h3
    rcases itemFor_cases C S q.blk (want q.blk) q.key with ⟨i, hi, _⟩ | ⟨i, _, hi, e2⟩ | ⟨_, _, e2⟩
    · rw [h4.2] at hi; cases hi
    · rw [e2]
      have := h.core.out _ i (findOut_some hi).1 q.j d h2 ho
      unfold Item.back
      dsimp only
      rw [h2]
      dsimp only
      split
      · rfl
      · exact this
    · rw [e2]; rfl
  · next e =>
    rw [ite_eq_right e] at h3 ⊢
    have := hd.resolve_right fun h => by rw [h] at h3; cases h3
    split
    · next i hi => exact h.core.shown _ i (find_some hi).1 q.j d h2 this.1 this.2
    · rfl

/-! ### `animate:flip` in a flush -/

theorem apply_ran {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {b : Nat} {par : Nat → Nat} (hb : (C.blocks b).anim = some par) (mv : List (Nat × Nat × (String → Dbl))) :
    ∀ (l : List Task) (S : St), Mid C M I0 D l none S → ApplyOk S l → Task.apply b mv ∈ l → ∀ x ∈ mv, ∃ S0,
      (∃ l1 l2 m1 m2, l = l1 ++ .apply b mv :: l2 ∧ mv = m1 ++ x :: m2 ∧ S0 = measured b (m1.foldl (applyAnimation C b par) (l1.foldl (doTask C) S)) x) ∧ S0.now = S.now ∧ S0.doc = S.doc ∧
      FlipRun C S0 (l.foldl (doTask C) S) M b x.1 x.2.1 x.2.2 par
  | [], _, _, _, h, _, _ => by cases h
  | t :: l, S, h, ha, hm, x, hx => by
    obtain ⟨m1, c1⟩ := doTask_mid h ha
    rcases List.mem_cons.1 hm with rfl | hm
    · have h' := h.skip fun r x e _ => by rcases e with e | e <;> cases e
      obtain ⟨_, _, _, f⟩ := apply_fold hb mv S h' (ha b mv List.mem_cons_self)
      obtain ⟨S0, ⟨a1, a2, s1, s2⟩, n0, d0, f0⟩ := f x hx
      refine ⟨S0, ⟨[], l, a1, a2, rfl, s1, s2⟩, n0, d0, ?_⟩
      have e : doTask C S (.apply b mv) = mv.foldl (applyAnimation C b par) S := by unfold doTask; simp only [hb]
      rw [← e] at f0
      exact f0.mono (tasks_mid l _ m1 (ha.tail.calm c1)).2.le
    · obtain ⟨S0, ⟨l1, l2, m1, m2, s1, s2, s3⟩, n0, d0, f0⟩ := apply_ran hb mv l _ m1 (ha.tail.calm c1) hm x hx
      exact ⟨S0, ⟨t :: l1, l2, m1, m2, by rw [s1]; rfl, s2, s3⟩, n0.trans c1.now, d0.trans c1.doc, f0⟩

end Pkg21StdlibMotion06
end SvelteRender
