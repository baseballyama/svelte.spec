/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: what is true during a flush, between the
  requests of the update and the tasks of the microtask queue.
-/
import SvelteRender.Pkg21StdlibMotion06Ops

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js transition)
open Pkg21StdlibMotion05 (keyOf normKey)

variable (C : Ctx)

/-- The run whose deferred configuration a task calls. (sec-runtransition, step 2.b) -/
def Task.run? : Task → Option Nat
  | .deferred r => some r
  | _ => none

/-- A run whose deferred configuration has not been called: it was requested in this flush, whose first run has
    the index `M`, and nothing has aborted it. (sec-runtransition, step 2.b) -/
def Pend (M : Nat) (S : St) (r : Nat) : Prop :=
  ∃ x, S.runs[r]? = some x ∧ M ≤ r ∧ x.aborted = none ∧ x.phase = .task ∧ x.cf = none ∧ (∃ i c, x.got = .later i c) ∧ x.req = S.now

/-- The directive has been requested. -/
def Asked (D : List Req) (b k j : Nat) : Prop := ∃ q ∈ D, q.blk = b ∧ q.key = k ∧ q.j = j

/-- What is true during a flush. `M` is the number of runs at its beginning; `I0` gives the items of each block
    after the update of its DOM and before its requests; `D` are the requests that were performed; `rem` the
    tasks that are not in the queue but will run, and `hole` a run that is being launched. -/
structure Mid (M : Nat) (I0 : Nat → Nat → Item) (D : List Req) (rem : List Task) (hole : Option Nat) (S : St) : Prop where
  core : Core C S
  len : M ≤ S.runs.length
  pend : ∀ r, Task.deferred r ∈ rem ++ S.tasks → hole ≠ some r ∧ Pend M S r
  nodup : ((rem ++ S.tasks).filterMap Task.run?).Nodup
  begin_ : ∀ r, Task.begin r ∈ rem ++ S.tasks → ∃ x cf, S.runs[r]? = some x ∧ x.cf = some cf ∧ cf.immediate C = false
  task : ∀ (r : Nat) (x : Run), S.runs[r]? = some x → x.aborted = none → x.phase = .task → hole ≠ some r →
    (x.cf = none ∧ Task.deferred r ∈ rem ++ S.tasks) ∨ Task.begin r ∈ rem ++ S.tasks
  play : ∀ (r : Nat) (x : Run) tm, S.runs[r]? = some x → x.aborted = none → x.phase = .play tm → S.now < tm.start + tm.dur.val
  refs : ∀ b, ∀ i ∈ (S.blocks b).items, ∀ j r, ((i.mans j).introRun = some r ∨ (i.mans j).outroRun = some r) → M ≤ r → Asked D b i.key j
  base : ∀ b, ∀ i ∈ (S.blocks b).items, i.node = (I0 b i.key).node ∧
    (∀ j, ¬ Asked D b i.key j → i.mans j = (I0 b i.key).mans j) ∧
    ∀ g l, (I0 b i.key).out = some (g, l) → ∃ l', i.out = some (g, l') ∧ ∀ j ∈ l, ¬ Asked D b i.key j → j ∈ l'
  cps : ∀ (r : Nat) (x : Run) c, S.runs[r]? = some x → M ≤ r → x.cp = some c → c < M
  item : ∀ r, Task.deferred r ∈ rem ++ S.tasks → ∀ (x : Run) b k j, S.runs[r]? = some x → x.src = .dir b k j → if x.intro then (k, x.node) ∈ S.shownIds b
    else ∃ i ∈ (S.blocks b).leaving, i.id = (k, x.node) ∧ ∃ g l, i.out = some (g, l) ∧ j ∈ l
  log : ∀ (r : Nat) (x : Run) b k j, S.runs[r]? = some x → M ≤ r → x.src = .dir b k j → (⟨b, k, j, x.intro⟩ : Req) ∈ D
  uniq : ∀ (r r' : Nat) (x x' : Run) b k j, S.runs[r]? = some x → S.runs[r']? = some x' → M ≤ r → M ≤ r' → x.src = .dir b k j → x'.src = .dir b k j → r = r'
  made : ∀ q ∈ D, ∀ d, (C.dirs q.blk)[q.j]? = some d → (q.intro = true → d.isIn = true) → ∃ (r : Nat) (x : Run), M ≤ r ∧ S.runs[r]? = some x ∧
    x.src = .dir q.blk q.key q.j ∧ x.intro = q.intro ∧ x.req = S.now ∧ x.called = ((I0 q.blk q.key).mans q.j).got.isNone ∧ x.node = (I0 q.blk q.key).node

variable {C}

theorem run_lt {S : St} {r : Nat} {x : Run} (h : S.runs[r]? = some x) : r < S.runs.length := (List.getElem?_eq_some_iff.1 h).1

/-- Runs after a step, and what they were before. -/
theorem Le.back {S S' : St} (l : Le S S') (hl : S'.runs.length = S.runs.length) {r : Nat} {y : Run} (h : S'.runs[r]? = some y) :
    ∃ x, S.runs[r]? = some x ∧ Keep x y := by
  have hr := run_lt h
  rw [hl] at hr
  obtain ⟨z, hz, k⟩ := l.runs r _ (List.getElem?_eq_getElem hr)
  obtain rfl : y = z := Option.some.inj (h.symm.trans hz)
  exact ⟨_, List.getElem?_eq_getElem hr, k⟩

theorem Eff.skel {x : Run} {r : Nat} {S S' : St} (e : Eff x r S S') : SameSkel S S' := by
  obtain ⟨φ, h1, h2⟩ := e.blocks
  have f : ∀ b, Item.id ∘ φ b = Item.id := fun b => funext fun i => (h1 b i).id
  exact ⟨e.next, fun b => by simp only [St.shownIds, h2, List.map_map, f], fun b => by simp only [St.outIds, h2, List.map_map, f], fun b => by rw [h2]⟩

/-- A step of a run leaves the other blocks as they are. -/
theorem Eff.block {x : Run} {r : Nat} {S S' : St} (e : Eff x r S S') {b : Nat} (hb : ∀ k j, x.src ≠ .dir b k j) : S'.blocks b = S.blocks b := by
  obtain ⟨φ, h1, h2⟩ := e.blocks
  have f : ∀ i, φ b i = i := fun i => by
    have h := h1 b i
    have hm : (φ b i).mans = i.mans := funext fun j => (h.mans j).resolve_right fun e => hb _ _ e.1
    have ho : (φ b i).out = i.out := h.out.resolve_right fun ⟨_, e, _⟩ => hb _ _ e
    have hk : (φ b i).key = i.key := congrArg Prod.fst h.id
    have hn : (φ b i).node = i.node := congrArg Prod.snd h.id
    have ha := h.anim
    generalize φ b i = i' at *
    cases i; cases i'; simp only at hm ho hk hn ha; subst hm; subst ho; subst hk; subst hn; subst ha; rfl
  rw [h2, List.map_congr_left (fun i _ => f i), List.map_congr_left (g := id) (fun i _ => f i)]
  simp

theorem made_mono {M : Nat} {I0 : Nat → Nat → Item} {S S' : St} (l : Le S S') (hn : S'.now = S.now) {q : Req}
    (h : ∃ (r : Nat) (x : Run), M ≤ r ∧ S.runs[r]? = some x ∧ x.src = .dir q.blk q.key q.j ∧ x.intro = q.intro ∧ x.req = S.now ∧
      x.called = ((I0 q.blk q.key).mans q.j).got.isNone ∧ x.node = (I0 q.blk q.key).node) :
    ∃ (r : Nat) (x : Run), M ≤ r ∧ S'.runs[r]? = some x ∧ x.src = .dir q.blk q.key q.j ∧ x.intro = q.intro ∧ x.req = S'.now ∧
      x.called = ((I0 q.blk q.key).mans q.j).got.isNone ∧ x.node = (I0 q.blk q.key).node := by
  obtain ⟨r, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨y, hy, k⟩ := l.runs r x h2
  exact ⟨r, y, h1, hy, k.src.trans h3, k.intro.trans h4, by rw [k.req, h5, hn], k.called.trans h6, k.node.trans h7⟩

/-- The launch of a run ends: it has started, or its delay is queued. -/
theorem Mid.eff {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S S' : St} {r : Nat} {x : Run}
    (h : Mid C M I0 D rem (some r) S) (hx : S.runs[r]? = some x) (hM : M ≤ r) (c : Core C S') (l : Le S S') (e : Eff x r S S')
    (extra : List Task) (ht : S'.tasks = S.tasks ++ extra) (hd : extra.filterMap Task.run? = [])
    (hb : ∀ r', Task.begin r' ∈ extra → ∃ x cf, S'.runs[r']? = some x ∧ x.cf = some cf ∧ cf.immediate C = false)
    (hs : ∀ y, S'.runs[r]? = some y → y.phase = .task → Task.begin r ∈ extra)
    (hp : ∀ y tm, S'.runs[r]? = some y → y.phase = .play tm → S.now < tm.start + tm.dur.val) :
    Mid C M I0 D rem none S' := by
  have back : ∀ {r' : Nat} {y : Run}, S'.runs[r']? = some y → ∃ x, S.runs[r']? = some x ∧ Keep x y := fun h' => l.back e.len h'
  have dfr : ∀ r', Task.deferred r' ∈ rem ++ S'.tasks → Task.deferred r' ∈ rem ++ S.tasks := fun r' hr' => by
    rw [ht, ← List.append_assoc] at hr'
    rcases List.mem_append.1 hr' with hr' | hr'
    · exact hr'
    · have : r' ∈ extra.filterMap Task.run? := List.mem_filterMap.2 ⟨_, hr', rfl⟩
      rw [hd] at this; cases this
  have same : ∀ r', Task.deferred r' ∈ rem ++ S.tasks → ∀ y, S.runs[r']? = some y → S'.runs[r']? = some y := fun r' hr' y hy => by
    obtain ⟨ne, z, hz, hz', _⟩ := h.pend r' hr'
    have ne : r' ≠ r := fun e => ne (by rw [e])
    obtain ⟨y', hy', _⟩ := l.runs r' y hy
    obtain ⟨w, hw, o⟩ := e.other r' y' ne hy'
    obtain rfl : y = w := Option.some.inj (hy.symm.trans hw)
    rcases o with rfl | ⟨hc, _⟩
    · exact hy'
    · have := h.cps r x r' hx hM hc; omega
  obtain ⟨φ, φ1, φ2⟩ := e.blocks
  have key : ∀ b i, (φ b i).key = i.key := fun b i => congrArg Prod.fst (φ1 b i).id
  have node : ∀ b i, (φ b i).node = i.node := fun b i => congrArg Prod.snd (φ1 b i).id
  have items : ∀ b, ∀ i ∈ (S'.blocks b).items, ∃ i0 ∈ (S.blocks b).items, i = φ b i0 := fun b i hi => by
    rw [φ2] at hi
    rcases mem_items.1 hi with hi | hi <;> obtain ⟨i0, hi0, rfl⟩ := List.mem_map.1 hi
    · exact ⟨i0, mem_items.2 (.inl hi0), rfl⟩
    · exact ⟨i0, mem_items.2 (.inr hi0), rfl⟩
  have asked : ∀ b k j, x.src = .dir b k j → Asked D b k j := fun b k j hs => ⟨_, h.log r x b k j hx hM hs, rfl, rfl, rfl⟩
  refine ⟨c, by rw [e.len]; exact h.len, fun r' hr' => ⟨fun h => (by cases h), ?_⟩, ?_, fun r' hr' => ?_, fun r' y hy ha hph _ => ?_, fun r' y tm hy ha hph => ?_,
    fun b i hi j r' hr' hM' => ?_, fun b i hi => ?_, fun r' y c hy hM' hc => ?_, fun r' hr' y b k j hy hsrc => ?_, fun r' y b k j hy hM' hsrc => ?_,
    fun r1 r2 y1 y2 b k j h1 h2 m1 m2 s1 s2 => ?_, fun q hq d hd' hi => made_mono l e.now (h.made q hq d hd' hi)⟩
  · obtain ⟨_, y, hy, p⟩ := h.pend r' (dfr r' hr')
    exact ⟨y, same r' (dfr r' hr') y hy, by rw [e.now]; exact p⟩
  · rw [ht, ← List.append_assoc, List.filterMap_append, hd, List.append_nil]; exact h.nodup
  · rw [ht, ← List.append_assoc] at hr'
    rcases List.mem_append.1 hr' with hr' | hr'
    · obtain ⟨y, cf, hy, hc, hi⟩ := h.begin_ r' hr'
      obtain ⟨z, hz, k⟩ := l.runs r' y hy
      exact ⟨z, cf, hz, k.cf cf hc, hi⟩
    · exact hb r' hr'
  · rw [ht, ← List.append_assoc]
    by_cases hr : r' = r
    · subst hr; exact .inr (List.mem_append_right _ (hs y hy hph))
    · obtain ⟨z, hz, o⟩ := e.other r' y hr hy
      have : (z.cf = none ∧ Task.deferred r' ∈ rem ++ S.tasks) ∨ Task.begin r' ∈ rem ++ S.tasks := by
        rcases o with rfl | ⟨_, o⟩
        · exact h.task r' y hz ha hph fun e => hr (Option.some.inj e).symm
        · exact h.task r' z hz (o.aborted ha) (o.phase ▸ hph) fun e => hr (Option.some.inj e).symm
      rcases this with ⟨h1, h2⟩ | h1
      · refine .inl ⟨?_, List.mem_append_left _ h2⟩
        rcases o with rfl | ⟨_, o⟩
        · exact h1
        · rw [o.cf]; exact h1
      · exact .inr (List.mem_append_left _ h1)
  · rw [e.now]
    by_cases hr : r' = r
    · subst hr; exact hp y tm hy hph
    · obtain ⟨z, hz, o⟩ := e.other r' y hr hy
      rcases o with rfl | ⟨_, o⟩
      · exact h.play r' y tm hz ha hph
      · exact h.play r' z tm hz (o.aborted ha) (o.phase ▸ hph)
  · obtain ⟨i0, hi0, rfl⟩ := items b i hi
    rw [key]
    refine h.refs b i0 hi0 j r' ?_ hM'
    rcases (φ1 b i0).mans j with e' | ⟨_, e'⟩ <;> rw [e'] at hr'
    · exact hr'
    · rcases hr' with hr' | hr'
      · cases hr'
      · exact .inr hr'
  · obtain ⟨i0, hi0, rfl⟩ := items b i hi
    obtain ⟨b1, b2, b3⟩ := h.base b i0 hi0
    rw [key, node]
    refine ⟨b1, fun j hj => ?_, fun g m hg => ?_⟩
    · rcases (φ1 b i0).mans j with e' | ⟨e1, _⟩
      · rw [e']; exact b2 j hj
      · exact absurd (asked _ _ _ e1) hj
    · obtain ⟨m', h1, h2⟩ := b3 g m hg
      rcases (φ1 b i0).out with e' | ⟨j0, e1, e'⟩
      · exact ⟨m', by rw [e']; exact h1, h2⟩
      · refine ⟨m'.filter (· != j0), by rw [e', h1]; rfl, fun j hj hj' => List.mem_filter.2 ⟨h2 j hj hj', ?_⟩⟩
        have : j ≠ j0 := fun e => hj' (e ▸ asked _ _ _ e1)
        simpa using this
  · obtain ⟨z, hz, k⟩ := back hy
    exact h.cps r' z c hz hM' (k.cp ▸ hc)
  · obtain ⟨z, hz, kp⟩ := back hy
    have := h.item r' (dfr r' hr') z b k j hz (kp.src ▸ hsrc)
    rw [kp.intro, kp.node]
    split at this
    · next hi => rw [ite_eq_left hi]; rw [e.skel.shown]; exact this
    · next hi =>
      rw [ite_eq_right hi]
      obtain ⟨i, hi, h1, g, m, h2, h3⟩ := this
      refine ⟨φ b i, by rw [φ2]; exact List.mem_map.2 ⟨i, hi, rfl⟩, (φ1 b i).id.trans h1, g, ?_⟩
      rcases (φ1 b i).out with e' | ⟨j0, e1, e'⟩
      · exact ⟨m, by rw [e']; exact h2, h3⟩
      · refine ⟨m.filter (· != j0), by rw [e', h2]; rfl, List.mem_filter.2 ⟨h3, ?_⟩⟩
        have : j ≠ j0 := fun e => by
          subst e
          rw [show i.key = k from congrArg Prod.fst h1] at e1
          have := h.uniq r r' x z b k j hx hz hM (by obtain ⟨_, _, _, p, _⟩ := h.pend r' (dfr r' hr'); exact p) e1 (kp.src ▸ hsrc)
          exact (h.pend r' (dfr r' hr')).1 (by rw [this])
        simpa using this
  · obtain ⟨z, hz, kp⟩ := back hy
    have := h.log r' z b k j hz hM' (kp.src ▸ hsrc)
    rw [kp.intro]; exact this
  · obtain ⟨z1, hz1, k1⟩ := back h1
    obtain ⟨z2, hz2, k2⟩ := back h2
    exact h.uniq r1 r2 z1 z2 b k j hz1 hz2 m1 m2 (k1.src ▸ s1) (k2.src ▸ s2)

/-- Steps 3 to 6 of RunTransition. (sec-runtransition) -/
theorem Mid.launch {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {rem : List Task} {S : St} {r : Nat} {x : Run} {cf : Cf}
    (h : Mid C M I0 D rem (some r) S) (hx : S.runs[r]? = some x) (hM : M ≤ r) (ha : x.aborted = none) (hc : x.cf = some cf) (hq : x.req = S.now) :
    let S' := launch C S r cf x.cp
    Mid C M I0 D rem none S' ∧ Le S S' ∧ SameSkel S S' ∧ S'.maps = S.maps ∧ S'.now = S.now ∧ S'.runs.length = S.runs.length ∧ S'.groups = S.groups ∧
      (∀ b, (∀ k j, x.src ≠ .dir b k j) → S'.blocks b = S.blocks b) ∧
      ∃ extra, S'.tasks = S.tasks ++ extra ∧ ∀ t ∈ extra, t = .begin r := by
  intro S'
  have ok := h.core.runs r x hx
  obtain ⟨c1, l1⟩ := h.core.deactivate C x.cp fun c y hc hy => by
    obtain ⟨_, z, hz, z1, _⟩ := ok.cp c hc
    obtain rfl : y = z := Option.some.inj (hy.symm.trans hz)
    have := ok.src
    unfold SrcOk at this
    cases hs : x.src with
    | dir b k j => exact ⟨b, k, j, z1.trans hs⟩
    | anim b k f => rw [hs] at this; rw [this.2.1] at hc; cases hc
  have e1 : Eff x r S (Pkg21StdlibMotion06.deactivate S x.cp) := by
    cases hc : x.cp with
    | none => exact .refl x r S
    | some c => exact .counterpart x r S c hc _ fun y _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun _ e => e⟩, rfl, rfl, id⟩
  have hx1 : (Pkg21StdlibMotion06.deactivate S x.cp).runs[r]? = some x := by
    cases hc : x.cp with
    | none => exact hx
    | some c =>
      have := (ok.cp c hc).1
      show (S.onRun c _).runs[r]? = _
      rw [onRun_get, ite_eq_right (by omega)]; exact hx
  have t1 : (Pkg21StdlibMotion06.deactivate S x.cp).tasks = S.tasks := by cases x.cp <;> rfl
  have hS' : S' = if cf.immediate C then startRun C (Pkg21StdlibMotion06.deactivate S x.cp) r
      else { Pkg21StdlibMotion06.deactivate S x.cp with tasks := (Pkg21StdlibMotion06.deactivate S x.cp).tasks ++ [.begin r] } := rfl
  generalize Pkg21StdlibMotion06.deactivate S x.cp = S1 at *
  cases hi : cf.immediate C with
  | true =>
    rw [hi, ite_eq_left rfl] at hS'
    obtain ⟨c2, l2, e2, t2, y, hy, hph⟩ := start_core C c1 (cf := cf) ⟨hx1, ha, hc, fun _ => by rw [e1.now, hq], fun h => by rw [hi] at h; cases h⟩
    rw [← hS'] at c2 l2 e2 t2 hy
    have e := e1.trans e2
    refine ⟨h.eff hx hM c2 (l1.trans l2) e [] (by rw [t2, t1, List.append_nil]) rfl (fun _ h => by cases h) (fun z hz hp => ?_) (fun z tm hz hp => ?_),
      l1.trans l2, e.skel, e.maps, e.now, e.len, e.groups, fun b hb => e.block hb, [], by rw [t2, t1, List.append_nil], fun _ h => by cases h⟩
    · obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
      rcases hph with hph | ⟨_, hph, _⟩ <;> rw [hph] at hp <;> cases hp
    · obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
      rcases hph with hph | ⟨_, hph, hlt⟩ <;> rw [hph] at hp <;> cases hp
      rwa [e1.now] at hlt
  | false =>
    rw [hi, ite_eq_right (by simp)] at hS'
    have c2 := c1.congr C (S' := S') (by rw [hS']; exact Rat.le_refl) (by rw [hS']) (by rw [hS']) (by rw [hS'])
    have e : Eff x r S S' := e1.trans (by
      rw [hS']
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ y _ h => ⟨y, h, .inl rfl⟩, fun _ i => i, fun b i => .refl x b i, fun b => by simp⟩)
    have hr : S'.runs[r]? = some x := by rw [hS']; exact hx1
    have ht : S'.tasks = S.tasks ++ [.begin r] := by rw [hS', ← t1]
    refine ⟨h.eff hx hM c2.1 (l1.trans c2.2) e [.begin r] ht rfl (fun r' h => ?_) (fun _ _ _ => List.mem_singleton.2 rfl) (fun z tm hz hp => ?_),
      l1.trans c2.2, e.skel, e.maps, e.now, e.len, e.groups, fun b hb => e.block hb, _, ht, fun t h => List.mem_singleton.1 h⟩
    · obtain rfl : r' = r := by have := List.mem_singleton.1 h; injection this
      exact ⟨x, cf, hr, hc, hi⟩
    · obtain rfl : z = x := Option.some.inj (hz.symm.trans hr)
      have p := ok.phase
      unfold PhaseOk at p
      rw [hp] at p
      obtain ⟨cf', W, _, _⟩ := p
      exact h.play r z tm hx ha hp

end Pkg21StdlibMotion06
end SvelteRender
