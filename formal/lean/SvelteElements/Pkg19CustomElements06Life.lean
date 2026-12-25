/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the transitions of a hosted instance
  (ce.lifecycle.no-intro), stated on the host: `hosted_no_intro` for its creation, and
  `hosted_then_intros` for the first flush after it, and `hosted_flush_intros` for the content that any
  block creates in any later flush. The theorems on the machine of the transitions are in
  `Pkg19CustomElements06Motion.lean`, `Pkg19CustomElements06Intro.lean` and
  `Pkg19CustomElements06New.lean`.
-/
import SvelteElements.Pkg19CustomElements06Reqs
import SvelteElements.Pkg19CustomElements06New

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03
open SvelteRender (MotionU.UNode MotionU.UDir MotionU.Val MotionU.truthy)
open SvelteRender.Comp (CMap)

variable {K W F V : Type} [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F] [DecidableEq F] [DecidableLT F]
  {C : Hosted K W F V} {O : Oracle V}

/-- The transitions of a new hosted instance are those of a `mount` with the intro option false. -/
theorem created_motion {x y : EHost K W F V}
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y)
    (hy : y.p.h.inst.isSome = true) :
    ∃ l, y.live = some l ∧ l.mo = SvelteRender.MotionU.mount C.motion C.env0 false ∧ l.pend = [] := by
  obtain ⟨hd, ms, mo, p, _, he, _, rfl⟩ := create_made hc hi h hy
  have hmo : mo = SvelteRender.MotionU.mount C.motion C.env0 false := by
    unfold evalBody at he
    split at he
    · cases he
    · split at he
      · cases he
      · cases he
      · cases he; rfl
  refine ⟨{ target := (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).target,
            res := (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).res, ms, mo, pend := [] },
    ?_, hmo, rfl⟩
  cases (hostedOpts x (slotsStep C x).1 hd.data : MountOpts K W V).target <;> rfl

/-- ce.lifecycle.no-intro: the creation of a hosted instance, in any state of the host,
    calls no transition function and runs no transition, also with `|global`. -/
theorem hosted_no_intro {x y : EHost K W F V}
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y)
    (hy : y.p.h.inst.isSome = true) (hn : noNested C.motion.prog = true) :
    ∃ l, y.live = some l ∧ l.mo.runs = [] ∧ l.mo.log = [] ∧ l.mo.pends = [] := by
  obtain ⟨l, hl, hm, _⟩ := created_motion hc hi h hy
  obtain ⟨h1, h2, h3, _⟩ := mount_no_intro (C := C.motion) C.env0 hn
  exact ⟨l, hl, by rw [hm]; exact h1, by rw [hm]; exact h2, by rw [hm]; exact h3⟩

/-- The writes `w` of a program are pending for the next flush. -/
theorem run_writes : ∀ (w : List (Nat × MotionU.Val)) {y : EHost K W F V} {l : Live K W F V},
    y.live = some l → ∃ y', runE C O y (w.map fun p => .write p.1 p.2) = .ok y' ∧
      y'.live = some { l with pend := l.pend ++ w }
  | [], y, l, h => ⟨y, rfl, by simpa using h⟩
  | p :: w, y, l, h => by
    have hs : stepE C O y (.write p.1 p.2) = .ok (touch y fun l => { l with pend := l.pend ++ [(p.1, p.2)] }) :=
      rfl
    have hl : (touch y fun l => { l with pend := l.pend ++ [(p.1, p.2)] }).live =
        some { l with pend := l.pend ++ [(p.1, p.2)] } := by simp only [touch, h]
    obtain ⟨y', h1, h2⟩ := run_writes w hl
    refine ⟨y', ?_, by rw [h2]; simp⟩
    simp only [List.map_cons, runE, hs]
    exact h1

/-- ce.lifecycle.no-intro: after the creation, any writes `w` of the component to its state, then a
    flush: when they make the condition of an `{#if}` block true that was false at the creation, the
    intros of the new content run as usual (`dueL`). -/
theorem hosted_then_intros {x y z : EHost K W F V}
    (hc : x.p.h.connected = true) (hi : x.p.h.inst = none) (h : createE C O x = .ok y)
    (hy : y.p.h.inst.isSome = true) (hn : noNested C.motion.prog = true)
    (w : List (Nat × MotionU.Val)) {id k v : Nat} {kids : List MotionU.UNode}
    (hk : C.motion.prog[k]? = some (.ifb id v kids))
    (h0 : MotionU.truthy ((start (F := F) C.env0 false).var v) = false)
    (h1 : MotionU.truthy ((begun (SvelteRender.MotionU.mount C.motion C.env0 false) w).var v) = true)
    (hz : runE C O y (w.map (fun p => .write p.1 p.2) ++ [.flushSync]) = .ok z) :
    ∃ l, z.live = some l ∧ (l.mo.failed = false →
      IntrosRun (SvelteRender.MotionU.mount C.motion C.env0 false).mgrs.length l.mo
        (dueL (begun (SvelteRender.MotionU.mount C.motion C.env0 false) w).var (some true) kids)) := by
  obtain ⟨l, hl, hm, hp⟩ := created_motion hc hi h hy
  obtain ⟨y', hw, hl'⟩ := run_writes (C := C) (O := O) w hl
  rw [runE_append, hw] at hz
  simp only [runE, stepE, bind, Except.bind, pure, Except.pure] at hz
  split at hz
  · cases hz
  next p' hp' =>
    split at hp'
    · cases hp'
    · cases hp'
      cases hz
      refine ⟨_, by simp only [flushLive, hl']; rfl, fun hf => ?_⟩
      simp only [hm, hp, List.nil_append] at hf ⊢
      exact (no_intro_then_intros (C := C.motion) C.env0 w hn hk h0 h1 hf).2.2

/-- ce.lifecycle.no-intro, content created later: in any state with an instance, when a flush
    (`flushSync()` or the microtask flush) makes a block of the instance create content (`Creates`:
    `{#if}`, `{#key}`, `{#each}` or `<svelte:element>`, at any depth), the intros of the content run as
    usual (`dueL`), as if the instance had not been created without intros. -/
theorem hosted_flush_intros {y z : EHost K W F V} {l : Live K W F V} (hl : y.live = some l)
    {d : List (Nat × MotionU.UDir)}
    (hd : Creates (begun l.mo l.pend).var C.motion.prog l.mo.tree d)
    (hz : stepE C O y .flushSync = .ok z ∨
      ∃ ts, y.p.h.queue = .flush :: ts ∧ stepE C O y .micro = .ok z) :
    ∃ l', z.live = some l' ∧ (l'.mo.failed = false → IntrosRun l.mo.mgrs.length l'.mo d) := by
  have key : ∀ p : PHost (HV V), z = flushLive C { y with p } →
      ∃ l', z.live = some l' ∧ (l'.mo.failed = false → IntrosRun l.mo.mgrs.length l'.mo d) := by
    rintro p rfl
    exact ⟨_, by simp only [flushLive, hl]; rfl, fun hf => flush_intros C.motion l.pend hd hf⟩
  rcases hz with h | ⟨ts, hq, h⟩
  · obtain ⟨p, _, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact key p h.symm
  · simp only [stepE, hq] at h
    obtain ⟨p, _, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact key p h.symm

end SvelteElements.Pkg19CustomElements06
