/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: StartRun, FinishRun and the beginning of
  RunTransition keep the facts of Pkg21StdlibMotion06Runs.lean, and what else they change (`Eff`).
-/
import SvelteRender.Pkg21StdlibMotion06Runs

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js transition)

variable (C : Ctx)

theorem Timed.of {cf : Cf} {x y : Run} {tm : Tm} (h : Timed C cf x tm) (hi : y.intro = x.intro) (hc : y.cp = x.cp) (hr : y.req = x.req) :
    Timed C cf y tm := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hi]; exact h.target
  · rw [hi]; exact h.dur
  · rw [hi, hc]; exact h.t1
  · rw [hr]; exact h.now
  · rw [hr]; exact h.delay

theorem Ended.of {T : Rat} {x y : Run} (h : Ended C T x) (hi : y.intro = x.intro) (hc : y.cp = x.cp) (hr : y.req = x.req)
    (hf : y.cf = x.cf) (hs : y.frames = x.frames) : Ended C T y := by
  obtain ⟨cf, tm, h1, h2, h3, h4⟩ := h
  exact ⟨cf, tm, by rw [hf]; exact h1, h2.of C hi hc hr, h3, by rw [hi, hs]; exact h4⟩

/-! ### The change of the other parts -/

/-- A counterpart after the run that replaces it has started or deactivated it. (sec-startrun, step 3) -/
structure Soft (y y' : Run) : Prop where
  keep : Keep y y'
  phase : y'.phase = y.phase
  cf : y'.cf = y.cf
  aborted : y'.aborted = none → y.aborted = none

theorem Soft.refl (y : Run) : Soft y y := ⟨.refl y, rfl, rfl, id⟩
theorem Soft.trans {a b c : Run} (h : Soft a b) (g : Soft b c) : Soft a c :=
  ⟨h.keep.trans g.keep, g.phase.trans h.phase, g.cf.trans h.cf, fun e => h.aborted (g.aborted e)⟩

/-- An item after a step of the run `x`: only the manager of the directive of `x`, and the outros that the item
    waits for, may change. (sec-finishrun) -/
structure ItemEff (x : Run) (b : Nat) (i i' : Item) : Prop where
  id : i'.id = i.id
  anim : i'.anim = i.anim
  mans : ∀ j, i'.mans j = i.mans j ∨ (x.src = .dir b i.key j ∧ i'.mans j = { i.mans j with got := none, introRun := none })
  out : i'.out = i.out ∨ ∃ j, x.src = .dir b i.key j ∧ i'.out = i.out.map fun o => (o.1, o.2.filter (· != j))

theorem ItemEff.refl (x : Run) (b : Nat) (i : Item) : ItemEff x b i i := ⟨rfl, rfl, fun _ => .inl rfl, .inl rfl⟩

/-- What a step of the run `r`, which is `x` before it, leaves as it is. -/
structure Eff (x : Run) (r : Nat) (S S' : St) : Prop where
  now : S'.now = S.now
  next : S'.next = S.next
  groups : S'.groups = S.groups
  maps : S'.maps = S.maps
  len : S'.runs.length = S.runs.length
  other : ∀ (r' : Nat) (y' : Run), r' ≠ r → S'.runs[r']? = some y' → ∃ y, S.runs[r']? = some y ∧ (y' = y ∨ (x.cp = some r' ∧ Soft y y'))
  blocks : ∃ φ : Nat → Item → Item, (∀ b i, ItemEff x b i (φ b i)) ∧
    ∀ b, S'.blocks b = ⟨(S.blocks b).shown.map (φ b), (S.blocks b).leaving.map (φ b), (S.blocks b).dom⟩

theorem Eff.refl (x : Run) (r : Nat) (S : St) : Eff x r S S :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ y _ h => ⟨y, h, .inl rfl⟩, fun _ i => i, fun b i => .refl x b i, fun b => by simp⟩

/-- A step that changes the run itself. -/
theorem Eff.onRun (x : Run) (r : Nat) (S : St) (f : Run → Run) : Eff x r S (S.onRun r f) :=
  ⟨rfl, rfl, rfl, rfl, by simp [St.onRun], fun r' y h e => by rw [onRun_get, ite_eq_right h] at e; exact ⟨y, e, .inl rfl⟩,
    fun _ i => i, fun b i => .refl x b i, fun b => by simp [St.onRun]⟩

/-- A step that changes the counterpart softly. -/
theorem Eff.counterpart (x : Run) (r : Nat) (S : St) (c : Nat) (hc : x.cp = some c) (f : Run → Run) (hf : ∀ y, S.runs[c]? = some y → Soft y (f y)) :
    Eff x r S (S.onRun c f) := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [St.onRun], fun r' y h e => ?_, fun _ i => i, fun b i => .refl x b i, fun b => by simp [St.onRun]⟩
  rw [onRun_get] at e
  split at e
  · next h' =>
    subst h'
    obtain ⟨y0, h0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨y0, h0, .inr ⟨hc, hf y0 h0⟩⟩
  · exact ⟨y, e, .inl rfl⟩

theorem Eff.onItem (x : Run) (r : Nat) (S : St) (b k node : Nat) (f : Item → Item) (hf : ∀ i, i.key = k → ItemEff x b i (f i)) :
    Eff x r S (S.onItem b k node f) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun r' y h e => ⟨y, e, .inl rfl⟩, fun b' i => if b' = b ∧ i.key = k ∧ i.node = node then f i else i, fun b' i => ?_, fun b' => ?_⟩
  · dsimp only; split
    · next h => rw [h.1]; exact hf i h.2.1
    · exact .refl x b' i
  · have e1 := onItem_shown S b k node f b'
    have e2 := onItem_leaving S b k node f b'
    have e3 : ((S.onItem b k node f).blocks b').dom = (S.blocks b').dom := by
      unfold St.onItem Blk.onItem; dsimp only; split
      · next h => rw [h]
      · rfl
    cases h : (S.onItem b k node f).blocks b' with
    | mk s l d => rw [h] at e1 e2 e3; dsimp only at e1 e2 e3; rw [e1, e2, e3]

theorem ItemEff.trans {x : Run} {b : Nat} {i i' i'' : Item} (h : ItemEff x b i i') (g : ItemEff x b i' i'') : ItemEff x b i i'' := by
  have hk : i'.key = i.key := congrArg Prod.fst h.id
  refine ⟨g.id.trans h.id, g.anim.trans h.anim, fun j => ?_, ?_⟩
  · rcases h.mans j with e | ⟨e1, e⟩ <;> rcases g.mans j with e' | ⟨e1', e'⟩
    · exact .inl (e'.trans e)
    · rw [hk] at e1'; exact .inr ⟨e1', by rw [e', e]⟩
    · exact .inr ⟨e1, e'.trans e⟩
    · exact .inr ⟨e1, by rw [e', e]⟩
  · rcases h.out with e | ⟨j, e1, e⟩ <;> rcases g.out with e' | ⟨j', e1', e'⟩
    · exact .inl (e'.trans e)
    · rw [hk] at e1'; exact .inr ⟨j', e1', by rw [e', e]⟩
    · exact .inr ⟨j, e1, e'.trans e⟩
    · rw [hk, e1] at e1'
      obtain rfl : j = j' := by injection e1'
      refine .inr ⟨j, e1, ?_⟩
      rw [e', e]
      cases i.out <;> simp

theorem Eff.trans {x : Run} {r : Nat} {A B D : St} (h : Eff x r A B) (g : Eff x r B D) : Eff x r A D := by
  refine ⟨g.now.trans h.now, g.next.trans h.next, g.groups.trans h.groups, g.maps.trans h.maps, g.len.trans h.len, fun r' z hr e => ?_, ?_⟩
  · obtain ⟨y, hy, k⟩ := g.other r' z hr e
    obtain ⟨w, hw, k'⟩ := h.other r' y hr hy
    refine ⟨w, hw, ?_⟩
    rcases k with rfl | ⟨k1, k⟩ <;> rcases k' with rfl | ⟨k1', k'⟩
    · exact .inl rfl
    · exact .inr ⟨k1', k'⟩
    · exact .inr ⟨k1, k⟩
    · exact .inr ⟨k1, k'.trans k⟩
  · obtain ⟨φ, h1, h2⟩ := h.blocks
    obtain ⟨ψ, g1, g2⟩ := g.blocks
    exact ⟨fun b i => ψ b (φ b i), fun b i => (h1 b i).trans (g1 b _), fun b => by rw [g2, h2]; simp⟩

/-! ### FinishRun -/

theorem onMan_ok {S : St} {b : Nat} {i : Item} (h : ItemOk C S b i) (j : Nat) (f : Man → Man)
    (h1 : ∀ r, (f (i.mans j)).introRun = some r → Ref S r (.dir b i.key j) i.node true)
    (h2 : ∀ r, (f (i.mans j)).outroRun = some r → Ref S r (.dir b i.key j) i.node false)
    (h3 : ∀ d g, (C.dirs b)[j]? = some d → (f (i.mans j)).got = some g → GotOk C d i.key i.node g S.now)
    (h4 : ∀ g, (f (i.mans j)).got = some g → ∃ r x, ((f (i.mans j)).introRun = some r ∨ (f (i.mans j)).outroRun = some r) ∧ S.runs[r]? = some x ∧ x.got = g) :
    ItemOk C S b (i.onMan j f) := by
  refine ⟨h.anim, fun j' r e => ?_, fun j' r e => ?_, fun j' d g hd e => ?_, fun j' g e => ?_⟩ <;> simp only [Item.onMan] at e ⊢ <;> split at e
  · next hj => subst hj; exact h1 r e
  · exact h.introRun j' r e
  · next hj => subst hj; exact h2 r e
  · exact h.outroRun j' r e
  · next hj => subst hj; exact h3 d g hd e
  · exact h.got j' d g hd e
  · next hj => subst hj; rw [ite_eq_left rfl]; exact h4 g e
  · next hj => rw [ite_eq_right hj]; exact h.kept j' g e

/-- The frames of a run, set. -/
def setFrames (fs : List Kf) (x : Run) : Run := { x with frames := fs }

theorem fin_ok {S : St} {r : Nat} {x : Run} (h : RunOk C S r x) (fs : List Kf) (e : Ended C S.now (setFrames fs x))
    (w : Option Why) (hw : ∀ v, x.aborted = some v → w = some v) (hw' : x.aborted = none → w = none ∨ (w = some .finished ∧ x.intro = true))
    (hi : x.intro = true → x.active = true → w.isSome = true) :
    Keep x { x with frames := fs, phase := .fin, aborted := w } ∧ RunOk C S r { x with frames := fs, phase := .fin, aborted := w } := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, hw⟩, h.node, h.req, h.src, h.cf, h.cp, ⟨e.of C rfl rfl rfl rfl rfl, hi⟩, ?_⟩
  cases ha : x.aborted with
  | none =>
    rcases hw' ha with rfl | ⟨rfl, h'⟩
    · trivial
    · exact ⟨h', rfl⟩
  | some v =>
    have := h.why
    rw [hw v ha]
    unfold WhyOk at this ⊢
    dsimp only
    rw [ha] at this
    cases v <;> dsimp only at this ⊢
    · exact ⟨this.1, rfl⟩
    all_goals exact this

/-- FinishRun for a run whose time has elapsed; its frames may have been set just before. (sec-finishrun) -/
theorem finish_core {S : St} (h : Core C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) (fs : List Kf) (e : Ended C S.now (setFrames fs x)) :
    let S' := finishRun (S.onRun r (setFrames fs)) r
    Core C S' ∧ Le S S' ∧ Eff x r S S' ∧ S'.tasks = S.tasks ∧ ∃ y, S'.runs[r]? = some y ∧ y.phase = .fin := by
  intro S'
  have g : (S.onRun r (setFrames fs)).runs[r]? = some (setFrames fs x) := by rw [onRun_get, ite_eq_left rfl, hx]; rfl
  have ok := h.runs r x hx
  by_cases ha : x.active = true
  · cases hs : x.src with
    | anim b k from_ =>
      have hin : x.intro = true := by have := ok.src; unfold SrcOk at this; rw [hs] at this; exact this.1
      have e1 : S' = S.onRun r fun y => { y with frames := fs, phase := .fin, aborted := match y.aborted with | some v => some v | none => some .finished } := by
        show finishRun _ r = _
        unfold finishRun
        rw [g]
        simp only [setFrames, ha, hs, Bool.not_true, Bool.false_eq_true, ite_false, onRun_onRun]
        congr 1; funext y; unfold Run.abort; cases hy : y.aborted <;> simp
      rw [e1]
      obtain ⟨c, l⟩ := h.onRun C r (fun y => { y with frames := fs, phase := .fin, aborted := match y.aborted with | some v => some v | none => some .finished }) (fun y hy ok => by
        obtain rfl : y = x := by rw [hx] at hy; exact (Option.some.inj hy).symm
        exact fin_ok C ok fs e _ (fun v hv => by rw [hv]) (fun hv => .inr ⟨by rw [hv], hin⟩) (fun _ _ => by cases y.aborted <;> rfl))
      exact ⟨c, l, .onRun x r S _, rfl, _, by rw [onRun_get, ite_eq_left rfl, hx]; rfl, rfl⟩
    | dir b k j =>
      cases hin : x.intro with
      | true =>
        have e1 : S' = (S.onRun r fun y => { y with frames := fs, phase := .fin, aborted := match y.aborted with | some v => some v | none => some .finished }).onItem b k x.node
            fun i => i.onMan j fun m => { m with got := none, introRun := none } := by
          show finishRun _ r = _
          unfold finishRun
          rw [g]
          simp only [setFrames, ha, hs, hin, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, onRun_onRun]
          congr 2; funext y; unfold Run.abort; cases hy : y.aborted <;> simp
        rw [e1]
        obtain ⟨c, l⟩ := h.onRun C r (fun y => { y with frames := fs, phase := .fin, aborted := match y.aborted with | some v => some v | none => some .finished }) (fun y hy ok => by
          obtain rfl : y = x := by rw [hx] at hy; exact (Option.some.inj hy).symm
          exact fin_ok C ok fs e _ (fun v hv => by rw [hv]) (fun hv => .inr ⟨by rw [hv], hin⟩) (fun _ _ => by cases y.aborted <;> rfl))
        have none_got : ∀ (i : Item) (j' : Nat), (i.mans j').got = none → ((i.onMan j fun m => { m with got := none, introRun := none }).mans j').got = none := by
          intro i j' h; simp only [Item.onMan]; split
          · rfl
          · exact h
        obtain ⟨c', l'⟩ := c.onItem C b k x.node (fun i => i.onMan j fun m => { m with got := none, introRun := none }) (fun _ => rfl)
          (fun i _ _ _ ok => onMan_ok C ok j _ (fun _ h => by cases h) (fun r h => ok.outroRun j r h) (fun _ _ _ h => by cases h) (fun _ h => by cases h))
          (fun i _ _ _ j' d _ _ _ h => none_got i j' h) (fun i _ _ _ j' d _ _ h => none_got i j' h)
        refine ⟨c', l.trans l', (Eff.onRun x r S _).trans (.onItem x r _ b k x.node _ fun i hi => ⟨rfl, rfl, fun j' => ?_, .inl rfl⟩), rfl, _,
          by show (S.onRun r _).runs[r]? = _; rw [onRun_get, ite_eq_left rfl, hx]; rfl, rfl⟩
        simp only [Item.onMan]; split
        · next hj => subst hj; exact .inr ⟨by rw [hi]; exact hs, rfl⟩
        · exact .inl rfl
      | false =>
        have e1 : S' = (S.onRun r fun y => { y with frames := fs, phase := .fin, aborted := y.aborted }).onItem b k x.node
            fun i => { i with out := i.out.map fun o => (o.1, o.2.filter (· != j)) } := by
          show finishRun _ r = _
          unfold finishRun
          rw [g]
          simp only [setFrames, ha, hs, hin, Bool.not_true, Bool.false_eq_true, ite_false, onRun_onRun]
        rw [e1]
        obtain ⟨c, l⟩ := h.onRun C r (fun y => { y with frames := fs, phase := .fin, aborted := y.aborted }) (fun y hy ok => by
          obtain rfl : y = x := by rw [hx] at hy; exact (Option.some.inj hy).symm
          exact fin_ok C ok fs e _ (fun v hv => hv) (fun hv => .inl hv) (fun h => by rw [hin] at h; cases h))
        obtain ⟨c', l'⟩ := c.onItem C b k x.node (fun i => { i with out := i.out.map fun o => (o.1, o.2.filter (· != j)) }) (fun _ => rfl)
          (fun i _ _ _ ok => ⟨ok.anim, ok.introRun, ok.outroRun, ok.got, ok.kept⟩) (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
        exact ⟨c', l.trans l', (Eff.onRun x r S _).trans (.onItem x r _ b k x.node _ fun i hi => ⟨rfl, rfl, fun _ => .inl rfl, .inr ⟨j, by rw [hi]; exact hs, rfl⟩⟩), rfl, _,
          by show (S.onRun r _).runs[r]? = _; rw [onRun_get, ite_eq_left rfl, hx]; rfl, rfl⟩
  · have e1 : S' = S.onRun r fun y => { y with frames := fs, phase := .fin, aborted := y.aborted } := by
      show finishRun _ r = _
      unfold finishRun
      rw [g]
      simp only [setFrames, ha, Bool.not_false, ite_true, onRun_onRun]
    rw [e1]
    obtain ⟨c, l⟩ := h.onRun C r (fun y => { y with frames := fs, phase := .fin, aborted := y.aborted }) (fun y hy ok => by
      obtain rfl : y = x := by rw [hx] at hy; exact (Option.some.inj hy).symm
      exact fin_ok C ok fs e _ (fun v hv => hv) (fun hv => .inl hv) (fun _ h => absurd h ha))
    exact ⟨c, l, .onRun x r S _, rfl, _, by rw [onRun_get, ite_eq_left rfl, hx]; rfl, rfl⟩

/-- FinishRun at the end of an animation. (sec-startrun, step 10) -/
theorem finish_play {S : St} (h : Core C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) (e : Ended C S.now x) :
    Core C (finishRun S r) ∧ Le S (finishRun S r) ∧ Eff x r S (finishRun S r) ∧ (finishRun S r).tasks = S.tasks ∧
      ∃ y, (finishRun S r).runs[r]? = some y ∧ y.phase = .fin := by
  have e1 : S.onRun r (setFrames x.frames) = S := by
    show { S with runs := S.runs.modify r (setFrames x.frames) } = S
    have : S.runs.modify r (setFrames x.frames) = S.runs := by
      apply List.ext_getElem?
      intro r'
      rw [List.getElem?_modify]
      by_cases hr : r = r'
      · subst hr; rw [hx]; simp [setFrames]
      · simp [hr]
    rw [this]
  have := finish_core C h hx x.frames (e.of C rfl rfl rfl rfl rfl)
  rwa [e1] at this

/-! ### StartRun -/

/-- A run that begins to play. -/
def setPlay (tm : Tm) (fs : List Kf) (x : Run) : Run := { x with phase := .play tm, frames := fs }

/-- A run with a configuration may start: at the time of the request if it has neither delay nor duration, and
    otherwise after its delay. (sec-runtransition, steps 5 and 6) -/
structure Ready (S : St) (r : Nat) (x : Run) (cf : Cf) : Prop where
  get : S.runs[r]? = some x
  aborted : x.aborted = none
  cfg : x.cf = some cf
  now : cf.immediate C = true → S.now = x.req
  delay : cf.immediate C = false → x.req + (cf.num C "delay").val ≤ S.now

theorem self_unchanged {S : St} (h : Core C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) (w : Why) : (abortOpt S w x.cp).runs[r]? = some x := by
  cases hc : x.cp with
  | none => exact hx
  | some c =>
    have := ((h.runs r x hx).cp c hc).1
    show (S.onRun c _).runs[r]? = _
    rw [onRun_get, ite_eq_right (by omega)]; exact hx

/-- StartRun: the counterpart is aborted; a run with a positive duration plays from now, and any other one
    finishes. (sec-startrun) -/
theorem start_core {S : St} (h : Core C S) {r : Nat} {x : Run} {cf : Cf} (hr : Ready C S r x cf) :
    Core C (startRun C S r) ∧ Le S (startRun C S r) ∧ Eff x r S (startRun C S r) ∧ (startRun C S r).tasks = S.tasks ∧
      ∃ y, (startRun C S r).runs[r]? = some y ∧ (y.phase = .fin ∨ ∃ tm, y.phase = .play tm ∧ S.now < tm.start + tm.dur.val) := by
  obtain ⟨hx, ha, hcf, hn, hd⟩ := hr
  have ok := h.runs r x hx
  have step1 := h.abortOpt C (.replaced r) x.cp (fun c y hc hy _ => by
    obtain ⟨hlt, z, hz, z1, z2, z3⟩ := ok.cp c hc
    obtain rfl : y = z := Option.some.inj (hy.symm.trans hz)
    have dir : ∃ b k j, y.src = .dir b k j := by
      have := ok.src
      unfold SrcOk at this
      cases hs : x.src with
      | dir b k j => exact ⟨b, k, j, z1.trans hs⟩
      | anim b k f => rw [hs] at this; rw [this.2.1] at hc; cases hc
    refine ⟨hlt, dir, x, hx, z1.symm, z2.symm, .inl ⟨by rw [z3, Bool.not_not], hc, cf, hcf, ?_⟩⟩
    cases hi : cf.immediate C with
    | true => exact .inl rfl
    | false => exact .inr (hd hi))
  have eff1 : Eff x r S (abortOpt S (.replaced r) x.cp) := by
    cases hc : x.cp with
    | none => exact .refl x r S
    | some c =>
      refine .counterpart x r S c hc _ fun y hy => ?_
      unfold Run.abort
      cases ha : y.aborted with
      | some w => exact .refl y
      | none => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun w e => by rw [ha] at e; cases e⟩, rfl, rfl, fun e => by cases e⟩
  have hx1 := self_unchanged C h hx (.replaced r)
  have now1 : (abortOpt S (.replaced r) x.cp).now = S.now := eff1.now
  have tasks1 : (abortOpt S (.replaced r) x.cp).tasks = S.tasks := by cases x.cp <;> rfl
  have unfolded : startRun C S r = (let t1 := startAt C S x
      let S := abortOpt S (.replaced r) x.cp
      let tm : Tm := ⟨t1, tgt x.intro, S.now, (cf.num C "duration").mul ((tgt x.intro).sub t1).abs⟩
      if tm.dur.val ≤ 0 then
        let fs := if x.intro then [] else firstFrame C (C.world S) cf
        finishRun (S.onRun r fun x => { x with frames := fs }) r
      else
        let fs := keyframes C (C.world S) cf tm
        S.onRun r fun x => { x with phase := .play tm, frames := fs }) := by
    unfold startRun; simp only [hx, hcf]
  rw [unfolded]
  dsimp only
  generalize hS1 : abortOpt S (.replaced r) x.cp = S1 at *
  generalize ht1 : startAt C S x = t1
  have timed : ∀ y : Run, y.intro = x.intro → y.cp = x.cp → y.req = x.req →
      Timed C cf y ⟨t1, tgt x.intro, S1.now, (cf.num C "duration").mul ((tgt x.intro).sub t1).abs⟩ := fun y e1 e2 e3 => by
    refine ⟨by rw [e1], by rw [e1], fun hc => ?_, fun hi => ?_, fun hi => ?_⟩
    · rw [e2] at hc; unfold startAt at ht1; rw [hc] at ht1; rw [e1]; exact ht1.symm
    · dsimp only; rw [now1, e3]; exact hn hi
    · dsimp only; rw [now1, e3]; exact hd hi
  split
  · next hle =>
    obtain ⟨c, l, ef, ts, y, hy, hp⟩ := finish_core C step1.1 hx1 (if x.intro then [] else firstFrame C (C.world S1) cf) ⟨cf, _, hcf, timed _ rfl rfl rfl,
      by have := Rat.add_le_add_left (c := S1.now) |>.2 hle; rwa [Rat.add_zero] at this, C.world S1, .inr ⟨hle, rfl⟩⟩
    exact ⟨c, step1.2.trans l, eff1.trans ef, ts.trans tasks1, y, hy, .inl hp⟩
  · next hle =>
    have hlt : 0 < ((cf.num C "duration").mul ((tgt x.intro).sub t1).abs).val := Rat.not_le.1 hle
    obtain ⟨c, l⟩ := step1.1.onRun C r (setPlay ⟨t1, tgt x.intro, S1.now, (cf.num C "duration").mul ((tgt x.intro).sub t1).abs⟩
        (keyframes C (C.world S1) cf ⟨t1, tgt x.intro, S1.now, (cf.num C "duration").mul ((tgt x.intro).sub t1).abs⟩)) (fun y hy ok' => by
      obtain rfl : y = x := by rw [hx1] at hy; exact (Option.some.inj hy).symm
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun _ e => e⟩, ok'.node, ok'.req, ok'.src, ok'.cf, ok'.cp,
        ⟨cf, C.world S1, hcf, timed _ rfl rfl rfl, Rat.le_refl, hlt, rfl⟩, ?_⟩
      unfold WhyOk setPlay
      dsimp only
      rw [ha]; trivial)
    exact ⟨c, step1.2.trans l, eff1.trans (.onRun x r S1 _), tasks1, _, by rw [onRun_get, ite_eq_left rfl, hx1]; rfl, .inr ⟨_, rfl, by
      have := Rat.add_lt_add_left (c := S1.now) |>.2 hlt; rw [Rat.add_zero, now1] at this; simpa [now1] using this⟩⟩

end Pkg21StdlibMotion06
end SvelteRender
