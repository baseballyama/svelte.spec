/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: what is true of every run of the machine of
  Pkg21StdlibMotion06.lean, in every state: where its configuration comes from, when it waits, plays and has
  finished, and why it was aborted.
-/
import SvelteRender.Pkg21StdlibMotion04Proofs
import SvelteRender.Pkg21StdlibMotion05Proofs
import SvelteRender.Pkg21StdlibMotion05FlipProofs
import SvelteRender.Pkg21StdlibMotion06Blocks

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js transition)
open Pkg21StdlibMotion05 (Obj Factory Closure Page callT callDeferred flip normKey keyOf at_put transOf_eq)

variable (C : Ctx)

/-! ### The facts about a run -/

/-- The deferred configuration that `send` (`r` false) or `receive` returns for an element and a parameters
    object. (sec-makecrossfadetransition, step 1.c) -/
def clos (r : Bool) (node p : Nat) : Closure :=
  ⟨⟨r, !r, r⟩, node, p, .ifHas .counterparts (.get "other_node" .counterparts (.del .counterparts (.config "other_node")))
    (.del .items .fallback)⟩

theorem callT_eq (J : Js) (W : World) (H : Nat → Obj) (F : Factory) (r : Bool) (n p : Nat) (st : Pkg21StdlibMotion05.St) :
    callT J W H F r n p st = (st.put r (keyOf H p) (some n), [], some (.deferred (clos r n p))) := by
  unfold callT
  rw [transOf_eq]; rfl

/-- A moment not after `T` at which the element was in the document. (sec-transition-functions) -/
def Seen (S0 : St) (node : Nat) (T : Rat) : Prop := S0.now ≤ T ∧ ∃ b, node ∈ (S0.blocks b).dom

theorem Seen.mono {S0 : St} {node : Nat} {T T' : Rat} (h : Seen S0 node T) (hT : T ≤ T') : Seen S0 node T' := ⟨Rat.le_trans h.1 hT, h.2⟩

/-- What the function of a directive returned for an element, at a moment not after `T`: the configuration of a
    function of the module, called with the page of that moment, or the deferred configuration of `send` or
    `receive`. (lib.transition.directive) -/
def GotOk (d : Dir) (k node : Nat) (g : Got) (T : Rat) : Prop :=
  match d.fn with
  | .lib f => ∃ S0 c, Seen S0 node T ∧ transition C.J (C.world S0) f.name node (C.arg (d.par k)) = some c ∧ g = .now (.lib c)
  | .cross i rcv => g = .later i (clos rcv node (d.par k))

theorem GotOk.mono {d : Dir} {k node : Nat} {g : Got} {T T' : Rat} (h : GotOk C d k node g T) (hT : T ≤ T') : GotOk C d k node g T' := by
  unfold GotOk at h ⊢
  split at h
  · obtain ⟨S0, c, h1, h2⟩ := h; exact ⟨S0, c, h1.mono hT, h2⟩
  · exact h

/-- What a run belongs to: a directive with that direction, whose function returned what the run has; or
    `animate:flip`, called with the rectangle before the update and that of now, which are different.
    (sec-transition-manager, sec-applyanimation) -/
def SrcOk (x : Run) : Prop :=
  match x.src with
  | .dir b k j => ∃ d, (C.dirs b)[j]? = some d ∧ (if x.intro then d.isIn else d.isOut) = true ∧ GotOk C d k x.node x.got x.req
  | .anim b k from_ => x.intro = true ∧ x.cp = none ∧ x.active = true ∧ ∃ par S0 c, (C.blocks b).anim = some par ∧ Seen S0 x.node x.req ∧
      sameRect from_ ((C.world S0).rect x.node) = false ∧
      flip C.J (flipPage (C.page S0) x.node from_) x.node 1 0 (C.arg (par k)) = some c ∧ x.got = .now (.lib c)

/-- The configuration of a run is the one that the function returned, or the result of the deferred
    configuration. (sec-runtransition) -/
def CfOk (x : Run) : Prop :=
  match x.got with
  | .now cf => x.cf = some cf
  | .later i c => ∀ cf, x.cf = some cf → ∃ S0 st, cfOf (callDeferred C.J (C.world S0) C.H (C.pairs i) c st).2.2 = some cf

/-- The timing of StartRun: the end and the duration, the beginning of a run without counterpart, and the moment:
    at the request if there is neither delay nor duration, and otherwise not before the end of the delay.
    (sec-runtransition, sec-startrun) -/
structure Timed (cf : Cf) (x : Run) (tm : Tm) : Prop where
  target : tm.target = tgt x.intro
  dur : tm.dur = (cf.num C "duration").mul ((tgt x.intro).sub tm.t1).abs
  t1 : x.cp = none → tm.t1 = one.sub (tgt x.intro)
  now : cf.immediate C = true → tm.start = x.req
  delay : cf.immediate C = false → x.req + (cf.num C "delay").val ≤ tm.start

/-- The end of a run: its time has elapsed; its last keyframe stays, or, for a duration of 0, the styles of
    `css(0, 1)` after an outro. (sec-startrun, steps 5 and 10) -/
def Ended (now : Rat) (x : Run) : Prop :=
  ∃ cf tm, x.cf = some cf ∧ Timed C cf x tm ∧ tm.start + tm.dur.val ≤ now ∧ ∃ W,
    (0 < tm.dur.val ∧ x.frames = keyframes C W cf tm) ∨ (tm.dur.val ≤ 0 ∧ x.frames = if x.intro then [] else firstFrame C W cf)

/-- The phase of a run at the time `now`. (sec-runtransition, sec-startrun) -/
def PhaseOk (now : Rat) (x : Run) : Prop :=
  match x.phase with
  | .task => x.frames = []
  | .delay due => ∃ cf W, x.cf = some cf ∧ cf.immediate C = false ∧ due = x.req + (cf.num C "delay").val ∧
      x.frames = if x.intro && x.cp.isNone then firstFrame C W cf else []
  | .play tm => ∃ cf W, x.cf = some cf ∧ Timed C cf x tm ∧ tm.start ≤ now ∧ 0 < tm.dur.val ∧ x.frames = keyframes C W cf tm
  | .fin => Ended C now x ∧ (x.intro = true → x.active = true → x.aborted.isSome = true)

/-- The run `c` belongs to the same directive and element, with the given direction. (sec-transition-manager) -/
def Ref (S : St) (c : Nat) (src : Src) (node : Nat) (intro : Bool) : Prop :=
  ∃ y, S.runs[c]? = some y ∧ y.src = src ∧ y.node = node ∧ y.intro = intro

/-- Why a run was aborted (sec-abortrun). `finished`: it is an intro or an animation whose time has elapsed (`PhaseOk`);
    `replaced r'`: the later run `r'` of the same directive and element has the other direction and replaces this one as its
    counterpart, and its delay has elapsed (sec-startrun, step 3), or both are intros of an `in:` directive;
    `resumed`: it is an outro of an `out:` directive; `destroyed`: the element is in no block; `threw`: its deferred
    configuration did not return a configuration. `flush_stops` and `frame_stops` say when `moved` and `resumed` occur. -/
def WhyOk (S : St) (r : Nat) (x : Run) : Prop :=
  match x.aborted with
  | none => True
  | some .finished => x.intro = true ∧ x.phase = .fin
  | some (.replaced r') => r < r' ∧ (∃ b k j, x.src = .dir b k j) ∧ ∃ y, S.runs[r']? = some y ∧ y.src = x.src ∧ y.node = x.node ∧
      ((y.intro = !x.intro ∧ y.cp = some r ∧ ∃ cf, y.cf = some cf ∧ (cf.immediate C = true ∨ y.req + (cf.num C "delay").val ≤ S.now)) ∨
       (x.intro = true ∧ y.intro = true))
  | some .moved => ∃ b k f, x.src = .anim b k f
  | some .resumed => x.intro = false ∧ ∃ b k j d, x.src = .dir b k j ∧ (C.dirs b)[j]? = some d ∧ d.isIn = false
  | some .destroyed => ∀ b p, p ∈ S.ids b → p.2 ≠ x.node
  | some .threw => ∃ i c S0 st, x.got = .later i c ∧ cfOf (callDeferred C.J (C.world S0) C.H (C.pairs i) c st).2.2 = none

/-- The facts about a run. (sec-transition-run-record) -/
structure RunOk (S : St) (r : Nat) (x : Run) : Prop where
  node : x.node < S.next
  req : x.req ≤ S.now
  src : SrcOk C x
  cf : CfOk C x
  cp : ∀ c, x.cp = some c → c < r ∧ Ref S c x.src x.node (!x.intro)
  phase : PhaseOk C S.now x
  why : WhyOk C S r x

/-- The facts about an item: its animation and the runs of its managers belong to it, and the configuration that a
    manager keeps was returned by the function of its directive and is that of one of its two runs.
    (sec-transition-manager) -/
structure ItemOk (S : St) (b : Nat) (i : Item) : Prop where
  anim : ∀ r : Nat, i.anim = some r → ∃ x, S.runs[r]? = some x ∧ ∃ f, x.src = .anim b i.key f
  introRun : ∀ j r, (i.mans j).introRun = some r → Ref S r (.dir b i.key j) i.node true
  outroRun : ∀ j r, (i.mans j).outroRun = some r → Ref S r (.dir b i.key j) i.node false
  got : ∀ j d g, (C.dirs b)[j]? = some d → (i.mans j).got = some g → GotOk C d i.key i.node g S.now
  kept : ∀ j g, (i.mans j).got = some g → ∃ r x, ((i.mans j).introRun = some r ∨ (i.mans j).outroRun = some r) ∧ S.runs[r]? = some x ∧ x.got = g

/-- What is true in every state. -/
structure Core (S : St) : Prop where
  bi : BI S
  runs : ∀ (r : Nat) (x : Run), S.runs[r]? = some x → RunOk C S r x
  items : ∀ b, ∀ i ∈ (S.blocks b).items, ItemOk C S b i
  shown : ∀ b, ∀ i ∈ (S.blocks b).shown, ∀ j d, (C.dirs b)[j]? = some d → d.isIn = false → C.reuse = false → (i.mans j).got = none
  out : ∀ b, ∀ i ∈ (S.blocks b).leaving, ∀ j d, (C.dirs b)[j]? = some d → d.isOut = false → (i.mans j).got = none

/-! ### What the steps keep -/

/-- A run after a step: the request is the same, a configuration stays, and an aborted run stays aborted. -/
structure Keep (x y : Run) : Prop where
  node : y.node = x.node
  src : y.src = x.src
  intro : y.intro = x.intro
  got : y.got = x.got
  called : y.called = x.called
  cp : y.cp = x.cp
  req : y.req = x.req
  cf : ∀ c, x.cf = some c → y.cf = some c
  aborted : ∀ w, x.aborted = some w → y.aborted = some w

theorem Keep.refl (x : Run) : Keep x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩
theorem Keep.trans {x y z : Run} (h : Keep x y) (g : Keep y z) : Keep x z :=
  ⟨g.node.trans h.node, g.src.trans h.src, g.intro.trans h.intro, g.got.trans h.got, g.called.trans h.called, g.cp.trans h.cp,
    g.req.trans h.req, fun c e => g.cf c (h.cf c e), fun w e => g.aborted w (h.aborted w e)⟩

/-- A state after some steps: time does not go back, runs stay, and items are old or have new elements. -/
structure Le (S S' : St) : Prop where
  now : S.now ≤ S'.now
  next : S.next ≤ S'.next
  runs : ∀ (r : Nat) (x : Run), S.runs[r]? = some x → ∃ y, S'.runs[r]? = some y ∧ Keep x y
  ids : ∀ b p, p ∈ S'.ids b → p ∈ S.ids b ∨ S.next ≤ p.2

theorem Le.refl (S : St) : Le S S := ⟨Rat.le_refl, Nat.le_refl _, fun _ x h => ⟨x, h, .refl x⟩, fun _ _ h => .inl h⟩
theorem Le.trans {A B D : St} (h : Le A B) (g : Le B D) : Le A D := by
  refine ⟨Rat.le_trans h.now g.now, Nat.le_trans h.next g.next, fun r x e => ?_, fun b p hp => ?_⟩
  · obtain ⟨y, hy, k⟩ := h.runs r x e
    obtain ⟨z, hz, k'⟩ := g.runs r y hy
    exact ⟨z, hz, k.trans k'⟩
  · rcases g.ids b p hp with hp | hp
    · exact h.ids b p hp
    · exact .inr (Nat.le_trans h.next hp)

theorem Ref.mono {S S' : St} (l : Le S S') {c : Nat} {src : Src} {node : Nat} {i : Bool} (h : Ref S c src node i) : Ref S' c src node i := by
  obtain ⟨y, hy, h1, h2, h3⟩ := h
  obtain ⟨z, hz, k⟩ := l.runs c y hy
  exact ⟨z, hz, k.src.trans h1, k.node.trans h2, k.intro.trans h3⟩

theorem PhaseOk.mono {T T' : Rat} {x : Run} (h : PhaseOk C T x) (hT : T ≤ T') : PhaseOk C T' x := by
  unfold PhaseOk at h ⊢
  split at h
  · exact h
  · exact h
  · obtain ⟨cf, W, h1, h2, h3, h4⟩ := h; exact ⟨cf, W, h1, h2, Rat.le_trans h3 hT, h4⟩
  · obtain ⟨⟨cf, tm, h1, h2, h3, h4⟩, h5⟩ := h; exact ⟨⟨cf, tm, h1, h2, Rat.le_trans h3 hT, h4⟩, h5⟩

theorem RunOk.mono {S S' : St} (l : Le S S') {r : Nat} {x : Run} (h : RunOk C S r x) : RunOk C S' r x := by
  refine ⟨Nat.lt_of_lt_of_le h.node l.next, Rat.le_trans h.req l.now, h.src, h.cf, fun c e => ⟨(h.cp c e).1, (h.cp c e).2.mono l⟩, h.phase.mono C l.now, ?_⟩
  have w := h.why
  unfold WhyOk at w ⊢
  split at w
  · trivial
  · exact w
  · obtain ⟨w1, w2, y, hy, y1, y2, y3⟩ := w
    obtain ⟨z, hz, k⟩ := l.runs _ y hy
    refine ⟨w1, w2, z, hz, k.src.trans y1, k.node.trans y2, ?_⟩
    rw [k.intro, k.cp, k.req]
    exact y3.imp (fun ⟨e1, e2, cf, e3, e4⟩ => ⟨e1, e2, cf, k.cf cf e3, e4.imp id fun h => Rat.le_trans h l.now⟩) id
  · exact w
  · exact w
  · intro b p hp
    rcases l.ids b p hp with hp | hp
    · exact w b p hp
    · have := h.node; omega
  · exact w

theorem ItemOk.mono {S S' : St} (l : Le S S') {b : Nat} {i : Item} (h : ItemOk C S b i) : ItemOk C S' b i := by
  refine ⟨fun r e => ?_, fun j r e => (h.introRun j r e).mono l, fun j r e => (h.outroRun j r e).mono l,
    fun j d g hd hg => (h.got j d g hd hg).mono C l.now,
    fun j g hg => by
      obtain ⟨r, x, h1, h2, h3⟩ := h.kept j g hg
      obtain ⟨y, hy, k⟩ := l.runs r x h2
      exact ⟨r, y, h1, hy, k.got.trans h3⟩⟩
  obtain ⟨x, hx, f, hf⟩ := h.anim r e
  obtain ⟨y, hy, k⟩ := l.runs r x hx
  exact ⟨y, hy, f, k.src.trans hf⟩

/-- A step that does not change blocks and runs. -/
theorem Core.congr {S S' : St} (h : Core C S) (hn : S.now ≤ S'.now) (hx : S'.next = S.next) (hb : S'.blocks = S.blocks) (hr : S'.runs = S.runs) :
    Core C S' ∧ Le S S' := by
  have sk : SameSkel S S' := ⟨hx, fun b => by simp only [St.shownIds, hb], fun b => by simp only [St.outIds, hb], fun b => by rw [hb]⟩
  have l : Le S S' := ⟨hn, Nat.le_of_eq hx.symm, fun r x e => ⟨x, by rw [hr]; exact e, .refl x⟩, fun b p hp => .inl (by rw [← sk.ids]; exact hp)⟩
  refine ⟨⟨h.bi.same sk, fun r x e => (h.runs r x (by rw [← hr]; exact e)).mono C l, ?_, ?_, ?_⟩, l⟩
  · rw [hb]; exact fun b i hi => (h.items b i hi).mono C l
  · rw [hb]; exact h.shown
  · rw [hb]; exact h.out

/-! ### Changing a run -/

theorem onRun_get (S : St) (r : Nat) (f : Run → Run) (r' : Nat) :
    (S.onRun r f).runs[r']? = if r' = r then (S.runs[r']?).map f else S.runs[r']? := by
  show (S.runs.modify r f)[r']? = _
  rw [List.getElem?_modify]
  by_cases h : r' = r
  · subst h; simp
  · have : ¬ r = r' := fun e => h e.symm
    simp [h, this]

theorem onRun_onRun (S : St) (r : Nat) (f g : Run → Run) : (S.onRun r f).onRun r g = S.onRun r fun x => g (f x) := by
  show { S with runs := (S.runs.modify r f).modify r g } = { S with runs := S.runs.modify r fun x => g (f x) }
  congr 1
  apply List.ext_getElem?
  intro r'
  simp only [List.getElem?_modify]
  cases S.runs[r']? <;> simp <;> split <;> rfl

theorem onRun_le (S : St) (r : Nat) (f : Run → Run) (hf : ∀ x, S.runs[r]? = some x → Keep x (f x)) : Le S (S.onRun r f) := by
  refine ⟨Rat.le_refl, Nat.le_refl _, fun r' x e => ?_, fun _ _ h => .inl h⟩
  rw [onRun_get]
  split
  · next h => subst h; rw [e]; exact ⟨f x, rfl, hf x e⟩
  · exact ⟨x, e, .refl x⟩

/-- A step that changes one run. -/
theorem Core.onRun {S : St} (h : Core C S) (r : Nat) (f : Run → Run)
    (hf : ∀ x, S.runs[r]? = some x → RunOk C S r x → Keep x (f x) ∧ RunOk C S r (f x)) :
    Core C (S.onRun r f) ∧ Le S (S.onRun r f) := by
  have l := onRun_le S r f fun x e => (hf x e (h.runs r x e)).1
  refine ⟨⟨h.bi.same ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun r' y e => ?_, fun b i hi => (h.items b i hi).mono C l, h.shown, h.out⟩, l⟩
  rw [onRun_get] at e
  split at e
  · next hr =>
    subst hr
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (hf x hx (h.runs _ x hx)).2.mono C l
  · exact (h.runs r' y e).mono C l

/-- AbortRun. (sec-abortrun) -/
theorem abort_ok {S : St} {r : Nat} {x : Run} (h : RunOk C S r x) (w : Why) (hw : x.aborted = none → WhyOk C S r { x with aborted := some w }) :
    Keep x (x.abort w) ∧ RunOk C S r (x.abort w) := by
  unfold Run.abort
  cases ha : x.aborted with
  | some w' => exact ⟨.refl x, h⟩
  | none =>
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun w' e => by rw [ha] at e; cases e⟩, h.node, h.req, h.src, h.cf, h.cp, ?_, hw ha⟩
    have p := h.phase
    unfold PhaseOk at p ⊢
    dsimp only
    split <;> rename_i e <;> rw [e] at p
    · exact p
    · exact p
    · obtain ⟨cf, W, p1, p2, p3⟩ := p; exact ⟨cf, W, p1, ⟨p2.target, p2.dur, p2.t1, p2.now, p2.delay⟩, p3⟩
    · obtain ⟨⟨cf, tm, p1, p2, p3⟩, _⟩ := p
      exact ⟨⟨cf, tm, p1, ⟨p2.target, p2.dur, p2.t1, p2.now, p2.delay⟩, p3⟩, fun _ _ => rfl⟩

theorem Core.abortOpt {S : St} (h : Core C S) (w : Why) (o : Option Nat)
    (hw : ∀ r x, o = some r → S.runs[r]? = some x → RunOk C S r x → WhyOk C S r { x with aborted := some w }) :
    Core C (abortOpt S w o) ∧ Le S (abortOpt S w o) := by
  cases o with
  | none => exact ⟨h, .refl S⟩
  | some r => exact h.onRun C r _ fun x e ok => abort_ok C ok w fun _ => hw r x rfl e ok

/-- DeactivateRun. (sec-deactivaterun) -/
theorem Core.deactivate {S : St} (h : Core C S) (o : Option Nat)
    (hd : ∀ c x, o = some c → S.runs[c]? = some x → ∃ b k j, x.src = .dir b k j) :
    Core C (deactivate S o) ∧ Le S (deactivate S o) := by
  cases o with
  | none => exact ⟨h, .refl S⟩
  | some r =>
    refine h.onRun C r _ fun x e ok => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun _ e => e⟩, ok.node, ok.req, ?_, ok.cf, ok.cp, ?_, ok.why⟩
    · obtain ⟨b, k, j, hs⟩ := hd r x rfl e
      have := ok.src
      unfold SrcOk at this ⊢
      dsimp only
      rw [hs] at this ⊢; exact this
    · have p := ok.phase
      unfold PhaseOk at p ⊢
      dsimp only
      split <;> rename_i e <;> rw [e] at p
      · exact p
      · exact p
      · obtain ⟨cf, W, p1, p2, p3⟩ := p; exact ⟨cf, W, p1, ⟨p2.target, p2.dur, p2.t1, p2.now, p2.delay⟩, p3⟩
      · obtain ⟨⟨cf, tm, p1, p2, p3⟩, _⟩ := p
        exact ⟨⟨cf, tm, p1, ⟨p2.target, p2.dur, p2.t1, p2.now, p2.delay⟩, p3⟩, fun _ h => by cases h⟩

/-! ### Changing an item -/

theorem onItem_shown (S : St) (b k node : Nat) (f : Item → Item) (b' : Nat) :
    ((S.onItem b k node f).blocks b').shown = (S.blocks b').shown.map fun i => if b' = b ∧ i.key = k ∧ i.node = node then f i else i := by
  unfold St.onItem Blk.onItem
  dsimp only
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

theorem onItem_leaving (S : St) (b k node : Nat) (f : Item → Item) (b' : Nat) :
    ((S.onItem b k node f).blocks b').leaving = (S.blocks b').leaving.map fun i => if b' = b ∧ i.key = k ∧ i.node = node then f i else i := by
  unfold St.onItem Blk.onItem
  dsimp only
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

theorem onItem_skel (S : St) (b k node : Nat) (f : Item → Item) (hf : ∀ i, (f i).id = i.id) : SameSkel S (S.onItem b k node f) := by
  have e : ∀ (b' : Nat), Item.id ∘ (fun i : Item => if b' = b ∧ i.key = k ∧ i.node = node then f i else i) = Item.id := fun b' => by
    funext i; simp only [Function.comp]; split
    · exact hf i
    · rfl
  refine ⟨rfl, fun b' => ?_, fun b' => ?_, fun b' => ?_⟩
  · simp only [St.shownIds, onItem_shown, List.map_map, e]
  · simp only [St.outIds, onItem_leaving, List.map_map, e]
  · unfold St.onItem Blk.onItem; dsimp only; split
    · next h => rw [h]
    · rfl

/-- A step that changes one item. -/
theorem Core.onItem {S : St} (h : Core C S) (b k node : Nat) (f : Item → Item) (hid : ∀ i, (f i).id = i.id)
    (ok : ∀ i ∈ (S.blocks b).items, i.key = k → i.node = node → ItemOk C S b i → ItemOk C S b (f i))
    (shown : ∀ i ∈ (S.blocks b).shown, i.key = k → i.node = node → ∀ j d, (C.dirs b)[j]? = some d → d.isIn = false → C.reuse = false →
      (i.mans j).got = none → ((f i).mans j).got = none)
    (out : ∀ i ∈ (S.blocks b).leaving, i.key = k → i.node = node → ∀ j d, (C.dirs b)[j]? = some d → d.isOut = false →
      (i.mans j).got = none → ((f i).mans j).got = none) :
    Core C (S.onItem b k node f) ∧ Le S (S.onItem b k node f) := by
  have sk := onItem_skel S b k node f hid
  have l : Le S (S.onItem b k node f) := ⟨Rat.le_refl, Nat.le_refl _, fun r x e => ⟨x, e, .refl x⟩, fun b p hp => .inl (by rw [← sk.ids]; exact hp)⟩
  refine ⟨⟨h.bi.same sk, fun r x e => (h.runs r x e).mono C l, fun b' i hi => ?_, fun b' i hi => ?_, fun b' i hi => ?_⟩, l⟩
  · rw [Blk.items, onItem_shown, onItem_leaving, ← List.map_append] at hi
    obtain ⟨i0, hi0, rfl⟩ := List.mem_map.1 hi
    refine ItemOk.mono C l ?_
    split
    · next e => obtain ⟨rfl, e1, e2⟩ := e; exact ok i0 hi0 e1 e2 (h.items _ i0 hi0)
    · exact h.items b' i0 hi0
  · rw [onItem_shown] at hi
    obtain ⟨i0, hi0, rfl⟩ := List.mem_map.1 hi
    split
    · next e => obtain ⟨rfl, e1, e2⟩ := e; exact fun j d hd h1 h2 => shown i0 hi0 e1 e2 j d hd h1 h2 (h.shown _ i0 hi0 j d hd h1 h2)
    · exact h.shown b' i0 hi0
  · rw [onItem_leaving] at hi
    obtain ⟨i0, hi0, rfl⟩ := List.mem_map.1 hi
    split
    · next e => obtain ⟨rfl, e1, e2⟩ := e; exact fun j d hd h1 => out i0 hi0 e1 e2 j d hd h1 (h.out _ i0 hi0 j d hd h1)
    · exact h.out b' i0 hi0

end Pkg21StdlibMotion06
end SvelteRender
