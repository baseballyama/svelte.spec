/-
  Annex D.6 (SvelteRender): transitions as an overlay on the DOM of an instance.

  Lowering drops `transition:`, `in:`, `out:` and `animate:` directives, so `render`, `mount` and
  `update` give the DOM once every transition has finished. While transitions run, the document
  differs from that DOM only by an overlay of runs (`TRun`): an intro gives its element the
  inline style of its current keyframe (transition.run.css, transition.run.intro-initial-state),
  and an outro keeps the nodes of the removed content in the document at the place they were
  (transition.outro.wait). `observe dom runs t` is the document `t` milliseconds after the flush
  that started the runs. The theorems state that each kind of run stops affecting the document
  once it has finished: an intro removes its styles when it finishes (sec-transitionin,
  transition.run.fill) and an outro removes its nodes (transition.outro.wait), so after every run
  has finished the document is the DOM of the instance, which `update_view` relates to `render`.

  The overlay is an abstraction: the runs are a parameter, not derived from the template or from
  an update, and the durations, delays, easing and keyframes of the runs, the reversal of runs,
  outro groups of each blocks and animations are not modelled. The theorems below follow from
  the definition of the overlay (`applyRun` keeps a run exactly while it has not finished): they
  check that definition, not a property of the algorithms of sec-intros-outros.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-transitions.
-/
import SvelteRender.UpdateProofs

namespace SvelteRender

open SvelteCore

variable {V : Type}

/-- A transition run in progress (sec-transition-run), with the time `dur` at which it
    finishes (its delay plus its duration, transition.run.delay):
    * `intro path css dur`: the element at `path` of the DOM has the inline style `css` of the
      current keyframe until the intro finishes (transition.run.css, sec-transitionin);
    * `outro path nodes dur`: the `nodes` of removed content stay in the document at the place
      `path` until the outro finishes (transition.outro.wait, sec-transitionout): `path` is the
      path of the parent element (child positions from the forest down, empty for the forest
      itself) followed by the position among its children. -/
inductive TRun (V : Type) where
  | intro (path : List Nat) (css : List (String × String × Bool)) (dur : Nat)
  | outro (path : List Nat) (nodes : List (Tree V)) (dur : Nat)

/-- The time at which a run finishes (sec-transition-run). -/
def TRun.dur : TRun V → Nat
  | .intro _ _ d => d
  | .outro _ _ d => d

/-- The inline style of an element while a keyframe applies (transition.run.css): the
    declarations of the keyframe, which replace the declarations of the same properties, after the
    other declarations of the element's style (sec-styledeclarations). -/
def overlayStyle (css : List (String × String × Bool)) :
    Option (List (String × String × Bool)) → Option (List (String × String × Bool))
  | none => some css
  | some ds => some (ds.filter (fun x => !(css.any (fun y => y.1 == x.1))) ++ css)

/-- The forest with the keyframe `css` applied to the inline style of the element at `path`
    (transition.run.css). -/
def setStyleAt (css : List (String × String × Bool)) : List Nat → List (Tree V) → List (Tree V)
  | [], ts => ts
  | i :: rest, ts => match ts[i]? with
    | some (.elem ns t d cs) =>
      ts.set i (match rest with
        | [] => .elem ns t { d with style := overlayStyle css d.style } cs
        | _ => .elem ns t d (setStyleAt css rest cs))
    | _ => ts

/-- The forest with the nodes `ns` inserted at the place `path` (transition.outro.wait): the
    last position of `path` among the children of the element at the rest of the path. -/
def insertAt (ns : List (Tree V)) : List Nat → List (Tree V) → List (Tree V)
  | [], ts => ts
  | [i], ts => ts.take i ++ ns ++ ts.drop i
  | i :: rest, ts => match ts[i]? with
    | some (.elem n t d cs) => ts.set i (.elem n t d (insertAt ns rest cs))
    | _ => ts

/-- The document at time `t` with one run applied (sec-transition-run). -/
def applyRun (t : Nat) (dom : List (Tree V)) : TRun V → List (Tree V)
  | .intro path css d => if t < d then setStyleAt css path dom else dom
  | .outro path ns d => if t < d then insertAt ns path dom else dom

/-- The document at time `t` (milliseconds after the flush that started the runs): the DOM `dom`
    of the instance with the runs that have not finished applied in order
    (sec-transition-run, sec-intros-outros). -/
def observe (dom : List (Tree V)) (runs : List (TRun V)) (t : Nat) : List (Tree V) :=
  runs.foldl (applyRun t) dom

/-- **After every run has finished, the document is the DOM of the instance**
    (transition.outro.wait, sec-transitionin, transition.run.fill): once `t` is past the end of
    every run, no intro style and no outroing node is left. -/
theorem observe_final (dom : List (Tree V)) (t : Nat) :
    ∀ runs : List (TRun V), (∀ r ∈ runs, r.dur ≤ t) → observe dom runs t = dom
  | [], _ => rfl
  | r :: runs, h => by
    have hr := h r (List.mem_cons_self ..)
    have hd : applyRun t dom r = dom := by
      cases r with
      | intro path css d =>
        simp only [TRun.dur] at hr
        simp only [applyRun, Nat.not_lt.mpr hr, ite_false]
      | outro path ns d =>
        simp only [TRun.dur] at hr
        simp only [applyRun, Nat.not_lt.mpr hr, ite_false]
    simp only [observe, List.foldl_cons, hd]
    exact observe_final dom t runs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- **An outro keeps the nodes until it finishes** (transition.outro.wait): while an outro runs,
    the nodes of the removed content are in the document at their place. -/
theorem outro_wait (dom : List (Tree V)) (path : List Nat) (ns : List (Tree V)) (d t : Nat)
    (ht : t < d) : observe dom [.outro path ns d] t = insertAt ns path dom := by
  simp [observe, applyRun, ht]

/-- **An intro styles its element until it finishes** (transition.run.css): while an intro runs,
    the element has the inline style of the current keyframe. -/
theorem intro_running (dom : List (Tree V)) (path : List Nat) (css : List (String × String × Bool))
    (d t : Nat) (ht : t < d) : observe dom [.intro path css d] t = setStyleAt css path dom := by
  simp [observe, applyRun, ht]

/-- **Outro final state** (transition.outro.wait): once an outro has finished, its nodes are
    removed: the document is the DOM of the instance. -/
theorem outro_final (dom : List (Tree V)) (path : List Nat) (ns : List (Tree V)) (d t : Nat)
    (ht : d ≤ t) : observe dom [.outro path ns d] t = dom :=
  observe_final dom t _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ht)

/-- **Intro final state** (sec-transitionin, transition.run.fill): once an intro has finished, its
    styles are removed: the document is the DOM of the instance. -/
theorem intro_final (dom : List (Tree V)) (path : List Nat) (css : List (String × String × Bool))
    (d t : Nat) (ht : d ≤ t) : observe dom [.intro path css d] t = dom :=
  observe_final dom t _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ht)

/-- **Without transitions, removed content goes in the flush** (transition.outro.immediate): with
    no run, the document is the DOM of the instance at every time. -/
theorem no_transitions (dom : List (Tree V)) (t : Nat) : observe dom [] t = dom := rfl

/-- **Transitions do not change the final DOM** (sec-intros-outros, sec-effects): for a
    well-formed instance with no failed boundary, once every run started by an update has
    finished, the document is the DOM that `render` gives in the new scope. -/
theorem transitions_final (P : Prog) (C : RCtx V) (g n : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is is' : List (Inst V)) (ts : List (Tree V)) (hw : WFs P ns is)
    (hh : Inst.healthyL is = true) (hu : update P C g n p sc ns is = .ok is')
    (hr : render P C n sc ns = .ok ts) (runs : List (TRun V)) (t : Nat)
    (hdone : ∀ r ∈ runs, r.dur ≤ t) : observe (Inst.viewL is') runs t = ts := by
  have h := update_view P C g n p sc ns is hw hh
  rw [hu, hr] at h
  simp only [Except.map, Except.ok.injEq] at h
  rw [observe_final _ t runs hdone, h]

end SvelteRender
