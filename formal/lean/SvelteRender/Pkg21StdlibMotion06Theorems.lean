/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the theorems for lib.transition.directive,
  lib.transition.crossfade.directive and lib.animate.flip.directive.
-/
import SvelteRender.Pkg21StdlibMotion06Stops

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion05 (keyOf normKey flip flipDecls nums Given flip_css xDecls)
open Pkg21StdlibMotion03 (Val World Js isWs Decl ValueSpells Spells crossfadeConfiguration isFn callVal transition opacityOf)

variable {C : Ctx}

/-- The state `S'` is reached from `S` by flushes and animation frames. -/
inductive Later (C : Ctx) (S : St) : St → Prop where
  | refl : Later C S S
  | flush {S' : St} (h : Later C S S') (want : Nat → List Nat) (hw : ∀ b, (want b).Nodup) : Later C S (flush C S' want)
  | frame {S' : St} (h : Later C S S') (T : Rat) (hT : S'.now ≤ T) : Later C S (frame C S' T)

theorem Later.reach {S S' : St} (h : Later C S S') (r : Reach C S) : Reach C S' := by
  induction h with
  | refl => exact r
  | flush _ want hw ih => exact .flush ih want hw
  | frame _ T hT ih => exact .frame ih T hT

/-- A run stays in all later states: its directive, element, direction and time of request, and its configuration
    once it is known. (sec-transition-run-record) -/
theorem Later.run {S S' : St} (h : Later C S S') (r : Reach C S) {i : Nat} {x : Run} (hx : S.runs[i]? = some x) : ∃ y, S'.runs[i]? = some y ∧ Keep x y := by
  induction h with
  | refl => exact ⟨x, hx, .refl x⟩
  | flush h want hw ih =>
    obtain ⟨y, hy, k⟩ := ih
    obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts (reach_rest (h.reach r)) hw
    obtain ⟨z, hz, k'⟩ := ((f.leN.trans f.le2.1).trans f.le2.2.1).runs i y hy
    exact ⟨z, hz, k.trans k'⟩
  | frame h T hT ih =>
    obtain ⟨y, hy, k⟩ := ih
    obtain ⟨z, hz, k'⟩ := (frame_rest (reach_rest (h.reach r)).toCalmed hT).2.1.runs i y hy
    exact ⟨z, hz, k.trans k'⟩

/-! ### lib.transition.directive -/

/-- lib.transition.directive, the run: in every state that the client reaches, a run of a directive that names a
    function of the module has the configuration that the function returned when it was called for the element, and it
    follows sec-transition-run with this configuration: it waits for `delay`, plays for `duration` times the
    distance to its target, and the styles that it applies at the progress *t* are the declarations of the
    function at (*t*, 1 - *t*) (`libDecls`, by function), with the page of the moment of the call. It is aborted only
    for a reason of `WhyOk`. `run_origin` and `directive_called` say in which flush and in which state the function was called. -/
theorem transition_directive {S : St} (h : Reach C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {b k j : Nat} (hs : x.src = .dir b k j)
    {d : Dir} (hd : (C.dirs b)[j]? = some d) {f : LibFn} (hf : d.fn = .lib f) :
    (if x.intro then d.isIn else d.isOut) = true ∧ (∃ S0 c, Seen S0 x.node x.req ∧
      transition C.J (C.world S0) f.name x.node (.obj (C.H (d.par k)).get) = some c ∧ x.cf = some (.lib c) ∧
      Follows C S x (.lib c) fun t kf => Shows C.J (libDecls C.J (C.world S0) x.node (C.H (d.par k)).get t (one.sub t) f) kf) ∧ WhyOk C S r x := by
  have ok := (reach_rest h).core.runs r x hx
  have s := ok.src
  unfold SrcOk at s
  rw [hs] at s
  dsimp only at s
  obtain ⟨d', hd', hi, got⟩ := s
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  unfold GotOk at got
  rw [hf] at got
  obtain ⟨S0, c, h1, h2, h3⟩ := got
  have hc : x.cf = some (.lib c) := by have := ok.cf; unfold CfOk at this; rw [h3] at this; exact this
  exact ⟨hi, ⟨S0, c, h1, h2, hc, lib_follows (reach_rest h) hx hc (lib_css C.J (C.world S0) x.node _ f h2)⟩, ok.why⟩

/-- Every run of a directive in a reached state was made by a flush for one of its requests, and only runs of this flush
    and of later ones come after the runs that were there. (sec-runtransition) -/
theorem run_origin {S : St} (h : Reach C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {b k j : Nat} (hs : x.src = .dir b k j) :
    ∃ S0 want q d x0, Reach C S0 ∧ (∀ b, (want b).Nodup) ∧ Later C (flush C S0 want) S ∧ Asks C S0 want q d ∧ RunOf C S0 (flush C S0 want) want q r x0 ∧ Keep x0 x := by
  have key : ∃ S0 want, Reach C S0 ∧ (∀ b, (want b).Nodup) ∧ Later C (flush C S0 want) S ∧ S0.runs.length ≤ r ∧ r < (flush C S0 want).runs.length := by
    have hr := run_lt hx
    clear hx hs
    induction h with
    | mount want _ =>
      have : (mount C want).runs = [] := by
        have key : ∀ (l : List Nat) (S : St), (l.foldl (fun S b => updDom C b (want b) S) S).runs = S.runs := fun l => by
          induction l with
          | nil => exact fun _ => rfl
          | cons b l ih => exact fun S => ih _
        exact key _ _
      rw [this] at hr; cases hr
    | @flush S h want hw ih =>
      by_cases hl : r < S.runs.length
      · obtain ⟨S0, want0, a1, a2, a3, a4⟩ := ih hl
        exact ⟨S0, want0, a1, a2, .flush a3 want hw, a4⟩
      · exact ⟨S, want, h, hw, .refl, by omega, hr⟩
    | @frame S h T hT ih =>
      have e : (frame C S T).runs.length = S.runs.length := by have := congrArg List.length (frame_stats (C := C) S T); simpa [St.stats] using this
      obtain ⟨S0, want0, a1, a2, a3, a4⟩ := ih (e ▸ hr)
      exact ⟨S0, want0, a1, a2, .frame a3 T hT, a4⟩
  obtain ⟨S0, want, a1, a2, a3, a4, a5⟩ := key
  have hx0 := List.getElem?_eq_getElem a5
  obtain ⟨y, hy, k'⟩ := a3.run (.flush a1 want a2) hx0
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain ⟨q, d, b1, b2, _⟩ := flush_origin (reach_rest a1) a2 a4 hx0 (k'.src.symm.trans hs)
  exact ⟨S0, want, q, d, _, a1, a2, a3, b1, b2, k'⟩

/-- lib.transition.directive, the requests: a flush makes a run for every directive with `out` of an element that it
    removes and for every directive with `in` of an element that it inserts or selects again. The run uses the
    configuration that the manager has kept, or what the function returns when it is called, in the state `S0` in which the
    request is performed (`During`); its counterpart is the run in the other direction that the manager had recorded. After the
    flush the run plays on, unless it has finished, its element was destroyed after its outros, or its deferred
    configuration did not return a configuration. (sec-pausetransitions, sec-resumetransitions, sec-maybescheduleintro) -/
theorem directive_requested {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {q : Req} {d : Dir} (hq : Asks C S want q d) :
    ∃ r x S0, RunOf C S (flush C S want) want q r x ∧ During C S want q S0 ∧ S0.now = S.now ∧ x.node ∈ (S0.blocks q.blk).dom ∧
      x.got = (kept C S want q).getD (callDir C (ready S0 q d (manBefore C S want q)) x.node d q.key).2 ∧
      x.cp = (if q.intro then (manBefore C S want q).outroRun else (manBefore C S want q).introRun) ∧
      (x.aborted = none ∨ x.aborted = some .finished ∨ x.aborted = some .destroyed ∨ x.aborted = some .threw) := by
  obtain ⟨r, x, S0, it, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, _⟩ := run_made (reach_rest h) hw hq
  refine ⟨r, x, S0, a1, a2, a3, a7, ?_, a10, flush_lives (reach_rest h) hw a1.1 a1.2.1⟩
  rw [a9, kept_eq, ← a8, ← a6]
  unfold obtained
  cases (it.mans q.j).got <;> rfl

/-- lib.transition.directive, the reversal and the reuse: a configuration that the manager has kept is the one of its run
    in the other direction or of its last run in the same direction, for the same element and directive, so the new run
    uses what the function returned for that run (`run_origin`, `directive_called`). (sec-transition-config-reuse) -/
theorem directive_kept {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {q : Req} {d : Dir} (hq : Asks C S want q d)
    {g : Got} (hk : kept C S want q = some g) :
    ∃ r x c z, RunOf C S (flush C S want) want q r x ∧ x.got = g ∧ S.runs[c]? = some z ∧ z.got = g ∧ z.src = x.src ∧ z.node = x.node ∧
      ((manBefore C S want q).introRun = some c ∨ (manBefore C S want q).outroRun = some c) := by
  have h0 := reach_rest h
  obtain ⟨r, x, S0, it, a1, a2, _, a4, a5, a6, _, a8, a9, _, a11, a12⟩ := run_made h0 hw hq
  rw [kept_eq] at hk
  have hg : x.got = g := by rw [a9]; unfold obtained; rw [a8, hk]
  -- the item before the flush
  obtain ⟨i, hi, hik, hm⟩ : ∃ i ∈ (S.blocks q.blk).items, i.key = q.key ∧ ((i.mans q.j).got = some g ∧ (manBefore C S want q).introRun = (i.mans q.j).introRun ∧
      (manBefore C S want q).outroRun = (i.mans q.j).outroRun) := by
    unfold manBefore at hk ⊢
    split at hk
    · next e =>
      rw [ite_eq_left e]
      rcases itemFor_cases C S q.blk (want q.blk) q.key with ⟨i, h1, h2⟩ | ⟨i, _, h1, h2⟩ | ⟨_, _, h2⟩ <;> rw [h2] at hk ⊢
      · exact ⟨i, mem_items.2 (.inl (find_some h1).1), (find_some h1).2, hk, rfl, rfl⟩
      · refine ⟨i, mem_items.2 (.inr (findOut_some h1).1), (findOut_some h1).2, ?_⟩
        simp only [Item.back, hq.2.1] at hk ⊢
        split at hk
        · cases hk
        · next e => rw [ite_eq_right e]; exact ⟨hk, rfl, rfl⟩
      · cases hk
    · next e =>
      rw [ite_eq_right e]
      split at hk
      · next i h1 => exact ⟨i, mem_items.2 (.inl (find_some h1).1), (find_some h1).2, ⟨hk, rfl, rfl⟩⟩
      · cases hk
  have ok := h0.core.items q.blk i hi
  obtain ⟨c, z, b1, b2, b3⟩ := ok.kept q.j g hm.1
  obtain ⟨e1, e2⟩ : z.src = .dir q.blk q.key q.j ∧ z.node = i.node := by
    rcases b1 with b1 | b1
    · obtain ⟨y, hy, y1, y2, _⟩ := ok.introRun q.j c b1
      obtain rfl := Option.some.inj (b2.symm.trans hy)
      exact ⟨hik ▸ y1, y2⟩
    · obtain ⟨y, hy, y1, y2, _⟩ := ok.outroRun q.j c b1
      obtain rfl := Option.some.inj (b2.symm.trans hy)
      exact ⟨hik ▸ y1, y2⟩
  have b1' : (it.mans q.j).introRun = some c ∨ (it.mans q.j).outroRun = some c := by rw [a8, hm.2.1, hm.2.2]; exact b1
  refine ⟨r, x, c, z, a1, hg, b2, b3, e1.trans a1.2.2.1.symm, ?_, by rw [hm.2.1, hm.2.2]; exact b1⟩
  -- the element is the same: the manager still has the run `c` when the request is performed
  have ok0 : ItemOk C S0 q.blk it := a12.items q.blk it (by
    split at a11
    · exact mem_items.2 (.inl a11)
    · exact mem_items.2 (.inr a11))
  obtain ⟨y, hy, hn⟩ : ∃ y, S0.runs[c]? = some y ∧ y.node = it.node := by
    rcases b1' with b1 | b1
    · obtain ⟨y, hy, _, y2, _⟩ := ok0.introRun q.j c b1; exact ⟨y, hy, y2⟩
    · obtain ⟨y, hy, _, y2, _⟩ := ok0.outroRun q.j c b1; exact ⟨y, hy, y2⟩
  have hs : S.stats[c]? = some (stat z) := by rw [St.stats, List.getElem?_map, b2]; rfl
  obtain ⟨e, he⟩ := (a2.prefix h0 hw).1
  have hs' : S0.stats[c]? = some (stat y) := by rw [St.stats, List.getElem?_map, hy]; rfl
  have hl : c < S.stats.length := by have := run_lt b2; simpa [St.stats] using this
  rw [← he, List.getElem?_append_left hl, hs] at hs'
  rw [← a6, ← hn]
  exact congrArg (·.1) (Option.some.inj hs')

/-- lib.transition.directive, the call: when a flush requests a transition of a directive that names a function of the
    module, and the manager has kept no configuration, the run has the configuration that the function returns for the
    element and the parameters object with the page of the state in which the request is performed, and in all later states
    it follows sec-transition-run with this configuration and the declarations of the function for that page.
    (sec-gettransitionconfiguration) -/
theorem directive_called {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {q : Req} {d : Dir} (hq : Asks C S want q d)
    {f : LibFn} (hf : d.fn = .lib f) (hk : kept C S want q = none) :
    ∃ r x S0 W c, RunOf C S (flush C S want) want q r x ∧ During C S want q S0 ∧ S0.now = S.now ∧ x.node ∈ (S0.blocks q.blk).dom ∧
      W = C.world (ready S0 q d (manBefore C S want q)) ∧ transition C.J W f.name x.node (.obj (C.H (d.par q.key)).get) = some c ∧ x.cf = some (.lib c) ∧
      ∀ S', Later C (flush C S want) S' → ∃ y, S'.runs[r]? = some y ∧ y.node = x.node ∧ y.src = x.src ∧ y.cf = some (.lib c) ∧ WhyOk C S' r y ∧
        Follows C S' y (.lib c) fun t kf => Shows C.J (libDecls C.J W x.node (C.H (d.par q.key)).get t (one.sub t) f) kf := by
  obtain ⟨r, x, S0, a1, a2, a3, a4, a5, _⟩ := directive_requested h hw hq
  obtain ⟨c, hc⟩ := lib_some C.J (C.world (ready S0 q d (manBefore C S want q))) f x.node (C.H (d.par q.key))
  have hc' : transition C.J (C.world (ready S0 q d (manBefore C S want q))) f.name x.node (C.arg (d.par q.key)) = some c := hc
  have hg : x.got = .now (.lib c) := by
    rw [a5, hk]; unfold callDir; rw [hf]; dsimp only [Option.getD_none]; rw [hc']
  have r1 : Reach C (flush C S want) := .flush h want hw
  have hcf : x.cf = some (.lib c) := by have := ((reach_rest r1).core.runs r x a1.2.1).cf; unfold CfOk at this; rw [hg] at this; exact this
  refine ⟨r, x, S0, _, c, a1, a2, a3, a4, rfl, hc, hcf, fun S' l => ?_⟩
  obtain ⟨y, hy, ky⟩ := l.run r1 a1.2.1
  have rs := reach_rest (l.reach r1)
  exact ⟨y, hy, ky.node, ky.src, ky.cf _ hcf, (rs.core.runs r y hy).why, lib_follows rs hy (ky.cf _ hcf) (lib_css C.J _ x.node _ f hc)⟩

/-- An animation frame aborts a run only because it has finished, another run replaces it, or its element is destroyed
    (or, for a run that was aborted before, for the same reason as before). (sec-transition-run) -/
theorem frame_lives {S : St} (h : Reach C S) {T : Rat} (hT : S.now ≤ T) {r : Nat} {x y : Run} (hx : S.runs[r]? = some x) (ha : x.aborted = none)
    (hy : (frame C S T).runs[r]? = some y) : y.aborted ≠ some .moved ∧ y.aborted ≠ some .resumed ∧ WhyOk C (frame C S T) r y := by
  have no : ¬ Again y := fun a => by
    obtain ⟨z, hz, e, _⟩ := frame_quiet S T r y hy a
    obtain rfl := Option.some.inj (hx.symm.trans hz)
    rcases a with a | a <;> rw [← e, ha] at a <;> cases a
  exact ⟨fun e => no (.inl e), fun e => no (.inr e), ((reach_rest (.frame h T hT)).core.runs r y hy).why⟩

/-- The value of a property of an element is that of the last run that applies it. (transition.run.css) -/
theorem style_of_last {S : St} {r : Nat} {x : Run} {p v : String} (hx : S.runs[r]? = some x) (hv : (runStyle C S x).get p = some v)
    (last : ∀ (r' : Nat) (y : Run), r < r' → S.runs[r']? = some y → y.node = x.node → (runStyle C S y).get p = none) : styleOf C S x.node p = some v := by
  obtain ⟨hr, e⟩ := List.getElem?_eq_some_iff.1 hx
  have split : S.runs = S.runs.take r ++ x :: S.runs.drop (r + 1) := by rw [← e, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  unfold styleOf
  rw [split, List.reverse_append, List.reverse_cons, List.append_assoc, List.filter_append, List.findSome?_append]
  have : ((S.runs.drop (r + 1)).reverse.filter fun y => y.node = x.node).findSome? (fun y => (runStyle C S y).get p) = none := by
    rw [List.findSome?_eq_none_iff]
    intro y hy
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_reverse.1 h1)
    rw [List.getElem?_drop] at hn
    exact last _ y (by omega) hn (by simpa using h2)
  rw [this]
  simp [hv]

theorem runs_onRun {S : St} {r r' : Nat} {f : Run → Run} : (S.onRun r f).runs[r']? = if r' = r then (S.runs[r']?).map f else S.runs[r']? := onRun_get S r f r'

/-- lib.transition.directive, reversal: when a run with a counterpart starts, it starts from the progress that the
    counterpart has at that moment, and the counterpart is aborted, so that its styles are removed.
    (sec-startrun, steps 2 and 3) -/
theorem reversed_start {S : St} {r c : Nat} {x y : Run} {cf : Cf} (hx : S.runs[r]? = some x) (hc : x.cf = some cf) (hcp : x.cp = some c) (hy : S.runs[c]? = some y)
    (hne : c ≠ r) (hya : y.aborted = none) :
    (∃ z, (startRun C S r).runs[r]? = some z ∧ (z.phase = .fin ∨ ∃ tm, z.phase = .play tm ∧ tm.t1 = runProgress C S c ∧ tm.start = S.now ∧ tm.target = tgt x.intro)) ∧
    ∃ z, (startRun C S r).runs[c]? = some z ∧ z.aborted = some (.replaced r) ∧ ∀ S', runStyle C S' z = [] := by
  have fin : ∀ S1 : St, ∀ x1, S1.runs[r]? = some x1 → (∃ z, (finishRun S1 r).runs[r]? = some z ∧ z.phase = .fin) ∧ (finishRun S1 r).runs[c]? = S1.runs[c]? := fun S1 x1 h1 => by
    have ab : ∀ w (x : Run), (x.abort w).phase = x.phase := fun w x => by unfold Run.abort; split <;> rfl
    unfold finishRun
    rw [h1]
    dsimp only
    split
    · simp [runs_onRun, h1, hne]
    · split
      · simp [runs_onRun, h1, hne, ab]
      · split
        · simp [runs_onRun, h1, hne, ab, St.onItem]
        · simp [runs_onRun, h1, hne, St.onItem]
  have ya : y.abort (.replaced r) = { y with aborted := some (.replaced r) } := by unfold Run.abort; rw [hya]
  have ha : (abortOpt S (.replaced r) (some c)).runs[c]? = some { y with aborted := some (.replaced r) } := by
    unfold abortOpt; rw [runs_onRun, ite_eq_left rfl, hy, Option.map_some, ya]
  have hr : (abortOpt S (.replaced r) (some c)).runs[r]? = some x := by
    unfold abortOpt; rw [runs_onRun, ite_eq_right hne.symm, hx]
  have sty : ∀ S', runStyle C S' { y with aborted := some (.replaced r) } = [] := fun _ => rfl
  have st : startAt C S x = runProgress C S c := by unfold startAt; rw [hcp]
  unfold startRun
  rw [hx]
  dsimp only
  rw [hc]
  dsimp only
  rw [hcp]
  split
  · have h1 : ∀ g : Run → Run, ((abortOpt S (.replaced r) (some c)).onRun r g).runs[r]? = some (g x) := fun g => by rw [runs_onRun, ite_eq_left rfl, hr]; rfl
    have h2 := fun g => fin _ _ (h1 g)
    refine ⟨(h2 _).1.imp fun z hz => ⟨hz.1, .inl hz.2⟩, _, ?_, rfl, sty⟩
    rw [(h2 _).2, runs_onRun, ite_eq_right hne, ha]
  · refine ⟨⟨_, by rw [runs_onRun, ite_eq_left rfl, hr]; rfl, .inr ⟨_, rfl, st, by cases c <;> rfl, rfl⟩⟩, _, ?_, rfl, sty⟩
    rw [runs_onRun, ite_eq_right hne, ha]

/-- The value of the only declaration that a keyframe shows. (sec-parsetransitioncss) -/
theorem Shows.single {J : Js} {p : String} {v : List Pkg21StdlibMotion03.Tok} {k : Kf} (h : Shows J [(p, v)] k) (hc : Clean J [(p, v)]) :
    ∃ s, ValueSpells J v s ∧ k = [(p, String.ofList (trim s.toList))] ∧ k.get p = some (String.ofList (trim s.toList)) := by
  obtain ⟨s, k', hs, hk, rfl⟩ := h.declares hc
  refine ⟨s, hs, hk, ?_⟩
  rw [hk]; simp [Kf.get]

/-- Numbers are written without white space and `;`, as Number::toString does. (sec-stdlib-motion-conventions) -/
def PlainNumbers (J : Js) : Prop := ∀ x, ∀ c ∈ (J.toStr x).toList, isWs c = false ∧ c ≠ ';'

/-- lib.transition.directive, the example: while a run of `transition:fade`, `in:fade` or `out:fade` plays, the
    `opacity` that it sets at each offset of its keyframes is `t * o`, written as a Number, for the current progress *t*
    and the opacity *o* that the element had when `fade` was called. -/
theorem fade_opacity (hJ : PlainNumbers C.J) {S : St} (h : Reach C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {b k j : Nat} (hs : x.src = .dir b k j)
    {d : Dir} (hd : (C.dirs b)[j]? = some d) (hf : d.fn = .lib .fade) (ha : x.aborted = none) {tm : Tm} (hp : x.phase = .play tm) :
    ∃ S0 cf, Seen S0 x.node x.req ∧ x.cf = some cf ∧ ((∃ i : Nat, tm.elapsed S.now * ((C.kf tm.dur + 1 : Nat) : Rat) = (i : Rat)) →
      (runStyle C S x).get "opacity" = some (C.J.toStr ((progress C cf tm S.now).mul (opacityOf C.J (C.world S0) x.node)))) := by
  obtain ⟨_, ⟨S0, c, h1, _, h3, h4⟩, _⟩ := transition_directive h hx hs hd hf
  refine ⟨S0, _, h1, h3, fun ⟨i, hi⟩ => ?_⟩
  unfold Follows at h4
  rw [ha, hp] at h4
  obtain ⟨_, _, _, h5⟩ := h4
  rcases h5 with ⟨_, _, _, h5⟩ | ⟨i', _, a1, a2, _⟩
  · have cl : Clean C.J (libDecls C.J (C.world S0) x.node (C.H (d.par k)).get (progress C (.lib c) tm S.now) (one.sub (progress C (.lib c) tm S.now)) .fade) := by
      intro e he
      rw [show libDecls C.J (C.world S0) x.node (C.H (d.par k)).get (progress C (.lib c) tm S.now) (one.sub (progress C (.lib c) tm S.now)) .fade =
        [("opacity", [.num ((progress C (.lib c) tm S.now).mul (opacityOf C.J (C.world S0) x.node))])] from rfl, List.mem_singleton] at he
      subst he
      exact ⟨by dsimp only; decide, by dsimp only; decide, value_clean (fun x m => (hJ x _ m).2 rfl) _ fun s hs => by simp at hs⟩
    obtain ⟨s, hs, _, hg⟩ := Shows.single h5 cl
    obtain ⟨a, e, ha, he, rfl⟩ := hs
    have ha : a = _ := ha
    have he : e = "" := he
    subst ha; subst he
    rw [hg, String.append_empty, trim_solid fun c hc => (hJ _ c hc).1, String.ofList_toList]
  · rw [hi] at a1 a2
    have a1 := Rat.natCast_lt_natCast.1 a1
    have a2 := Rat.natCast_lt_natCast.1 a2
    omega

/-- The same for the element: its `opacity` is `t * o`, if no run that was requested later applies an opacity to it. -/
theorem fade_element (hJ : PlainNumbers C.J) {S : St} (h : Reach C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {b k j : Nat} (hs : x.src = .dir b k j)
    {d : Dir} (hd : (C.dirs b)[j]? = some d) (hf : d.fn = .lib .fade) (ha : x.aborted = none) {tm : Tm} (hp : x.phase = .play tm)
    (last : ∀ (r' : Nat) (y : Run), r < r' → S.runs[r']? = some y → y.node = x.node → (runStyle C S y).get "opacity" = none) :
    ∃ S0 cf, Seen S0 x.node x.req ∧ x.cf = some cf ∧ ((∃ i : Nat, tm.elapsed S.now * ((C.kf tm.dur + 1 : Nat) : Rat) = (i : Rat)) →
      styleOf C S x.node "opacity" = some (C.J.toStr ((progress C cf tm S.now).mul (opacityOf C.J (C.world S0) x.node)))) := by
  obtain ⟨S0, cf, h1, h2, h3⟩ := fade_opacity hJ h hx hs hd hf ha hp
  exact ⟨S0, cf, h1, h2, fun e => style_of_last hx (h3 e) last⟩

/-! ### lib.transition.crossfade.directive -/

/-- lib.transition.crossfade.directive, the pair: let `q` be the request of `send` (`w` false) or `receive` (`w`
    true) of a call of `crossfade` for an element with the key `κ` in a flush, and `q'` the request of the other function
    for an element with this key. If both functions are called for these elements and for no other element with this key,
    the run of `q` uses CrossfadeConfiguration of the element of `q'` and its own element, with the page of the microtask
    that calls its deferred configuration (`T`), after the update of the document, and in all later states its styles at the progress *t* are the declarations of step 8 of
    CrossfadeConfiguration at (*t*, 1 - *t*). The same holds for `q'`, by exchanging the two. -/
theorem crossfade_pair {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {i : Nat} {w : Bool} {κ : Val} {q q' : Req} {d d' : Dir}
    (hq : Asks C S want q d) (hq' : Asks C S want q' d') (u : Uses C q d i w κ) (u' : Uses C q' d' i (!w) κ) (k : kept C S want q = none) (k' : kept C S want q' = none)
    (only : ∀ p e v, Asks C S want p e → Uses C p e i v κ → p = q ∨ p = q') :
    ∃ r x r' x' T cfg, RunOf C S (flush C S want) want q r x ∧ RunOf C S (flush C S want) want q' r' x' ∧
      (∃ l1 l2, (update C S want).tasks = l1 ++ .deferred r :: l2 ∧ T = l1.foldl (doTask C) { update C S want with tasks := [] }) ∧ T.now = S.now ∧ T.doc = (update C S want).doc ∧
      crossfadeConfiguration C.J (C.world T) x'.node x.node (C.pairs i).defaults (C.H (d.par q.key)).forIn = some cfg ∧ x.cf = some (.lib cfg) ∧
      ∀ S', Later C (flush C S want) S' → ∃ y, S'.runs[r]? = some y ∧ y.node = x.node ∧ y.src = x.src ∧ y.cf = some (.lib cfg) ∧
        Follows C S' y (.lib cfg) fun t kf => Shows C.J (xDecls C.J (C.world T) x'.node x.node t (one.sub t)) kf := by
  have h0 := reach_rest h
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h0 hw
  obtain ⟨r, x, r', x', T, cfg, a1, a2, a0, a3, a4, a5, a6⟩ := f.pair h0 hq hq' u u' k k' only
  rw [f.updated] at a0
  refine ⟨r, x, r', x', T, cfg, a1, a2, a0, a3, a4, a6, a5, fun S' l => ?_⟩
  obtain ⟨y, hy, ky⟩ := l.run (.flush h want hw) a1.2.1
  have hc := ky.cf _ a5
  refine ⟨y, hy, ky.node, ky.src, hc, lib_follows (reach_rest (l.reach (.flush h want hw))) hy hc fun W t u => ?_⟩
  obtain ⟨c, e, _, _, e2⟩ := Pkg21StdlibMotion05.crossfade_css C.J (C.world T) x'.node x.node (C.pairs i).defaults (C.H (d.par q.key)).forIn
  obtain rfl := Option.some.inj (a6.symm.trans e)
  exact e2 W t u

/-- lib.transition.crossfade.directive, the fallback: if the other function of the call of `crossfade` is not called
    with this key in the flush, the run uses what `fallback` returns for the element, the parameters object and
    `false` for `send` or `true` for `receive` (or `fallback` itself if it is falsy, `undefined` included), and it
    follows sec-transition-run with this configuration. -/
theorem crossfade_alone {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {i : Nat} {w : Bool} {κ : Val} {q : Req} {d : Dir}
    (hq : Asks C S want q d) (u : Uses C q d i w κ) (none' : ∀ p e, Asks C S want p e → Uses C p e i (!w) κ → kept C S want p ≠ none) :
    ∃ r x, RunOf C S (flush C S want) want q r x ∧ Falls C i w x.node (d.par q.key) x.cf ∧
      ∀ S', Later C (flush C S want) S' → ∃ y, S'.runs[r]? = some y ∧ y.node = x.node ∧ y.src = x.src ∧ (∀ cf, x.cf = some cf → y.cf = some cf ∧
        (cf.hasCss C.H = true → Follows C S' y cf fun t kf => ∃ W, kf = frameAt C W cf t)) := by
  have h0 := reach_rest h
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h0 hw
  obtain ⟨r, x, a1, a2⟩ := f.alone h0 hq u none'
  refine ⟨r, x, a1, a2, fun S' l => ?_⟩
  obtain ⟨y, hy, ky⟩ := l.run (.flush h want hw) a1.2.1
  exact ⟨y, hy, ky.node, ky.src, fun cf hc => ⟨ky.cf _ hc, run_follows (reach_rest (l.reach (.flush h want hw))) hy (ky.cf _ hc)⟩⟩

/-- The functions of `out:` and `in:` directives are called at every request, so that the hypotheses of
    `crossfade_pair` about kept configurations hold, if the implementation does not reuse the configuration of an
    aborted outro of an `out:` directive (sec-transition-config-reuse). -/
theorem crossfade_fresh {S : St} (h : Reach C S) {want : Nat → List Nat} {q : Req} {d : Dir} (hq : Asks C S want q d)
    (hd : (d.isIn = false ∧ C.reuse = false) ∨ d.isOut = false) : kept C S want q = none := fresh (reach_rest h) hq hd

/-! ### lib.animate.flip.directive -/

/-- `T` is the state in which a flush measures the item `m` (its key, element and rectangle before the update) of the block
    `b` again: in the microtask of the block, after the tasks before it and the items before `m`.
    (sec-animateeachupdate, step 7) -/
def Measures (C : Ctx) (S : St) (want : Nat → List Nat) (b : Nat) (par : Nat → Nat) (m : Nat × Nat × (String → Dbl)) (T : St) : Prop :=
  ∃ l1 mv l2 m1 m2, (update C S want).tasks = l1 ++ .apply b mv :: l2 ∧ mv = m1 ++ m :: m2 ∧
    T = measured b (m1.foldl (applyAnimation C b par) (l1.foldl (doTask C) { update C S want with tasks := [] })) m

/-- lib.animate.flip.directive, the call: when a flush updates a keyed each block with `animate:flip`, each item that
    stays and whose rectangle after the update of the document (in the state `T`) is not the one before it (in the state in
    which the update of the block begins) gets a run with the configuration that `flip` returns for its element and these two
    rectangles. After the flush the run plays on, unless it has finished; and in all later states, its styles are the
    `transform` declaration of `flip` (sec-animate-flip, step 12) at the current progress. (sec-animateeachupdate,
    sec-applyanimation) -/
theorem flip_directive {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {b : Nat} (hb : b < C.n) {par : Nat → Nat}
    (ha : (C.blocks b).anim = some par) {i : Item} (hi : i ∈ (S.blocks b).shown) (hk : i.key ∈ want b) (hg : Given ((C.H (par i.key)).get "duration")) :
    ∃ from_ T, from_ = (C.world ((List.range b).foldl (updBlock C want) S)).rect i.node ∧ Measures C S want b par (i.key, i.node, from_) T ∧
      T.now = S.now ∧ T.doc = (update C S want).doc ∧
      (sameRect from_ ((C.world T).rect i.node) = false → ∃ c r x,
        flip C.J (flipPage (C.page T) i.node from_) i.node 1 0 (.obj (C.H (par i.key)).get) = some c ∧
        S.runs.length ≤ r ∧ (flush C S want).runs[r]? = some x ∧ x.src = .anim b i.key from_ ∧ x.node = i.node ∧ x.req = S.now ∧
        x.cf = some (.lib c) ∧ (x.aborted = none ∨ x.aborted = some .finished) ∧
        ∀ S', Later C (flush C S want) S' → ∃ y, S'.runs[r]? = some y ∧ y.node = i.node ∧ y.src = x.src ∧ WhyOk C S' r y ∧
          Follows C S' y (.lib c) fun t kf => Shows C.J (flipDecls (flipPage (C.page T) i.node from_) i.node
            (nums C.J (flipPage (C.page T) i.node from_) i.node 1 0) t (one.sub t)) kf) := by
  have h0 := reach_rest h
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h0 hw
  have a1 := updBlocks_other want h0 hw b
  have a3 : (b, moving C ((List.range b).foldl (updBlock C want) S) b (want b)) ∈ (update C S want).apps := by
    rw [update_apps S want h0.tasks]
    exact List.mem_map.2 ⟨b, List.mem_filter.2 ⟨List.mem_range.2 hb, by rw [ha]; rfl⟩, rfl⟩
  generalize (List.range b).foldl (updBlock C want) S = S0 at *
  have a4 : Task.apply b (moving C S0 b (want b)) ∈ N.tasks := by
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 a3
    rw [f.updated]
    cases t with
    | apply b' mv => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ht
    | deferred _ => cases e
    | begin _ => cases e
  have a5 : (i.key, i.node, (C.world S0).rect i.node) ∈ moving C S0 b (want b) := by
    refine List.mem_map.2 ⟨i, List.mem_filterMap.2 ⟨i.key, hk, ?_⟩, rfl⟩
    rw [a1]; exact h0.core.bi.find hi
  obtain ⟨T, ⟨l1, l2, m1, m2, s1, s2, s3⟩, t1, t2, t3⟩ := apply_ran ha _ N.tasks _ f.mid.shift f.applyOk a4 _ a5
  refine ⟨_, T, rfl, ⟨l1, _, l2, m1, m2, by rw [← f.updated]; exact s1, s2, by rw [← f.updated]; exact s3⟩, t1.trans f.nowN, t2.trans (by rw [← f.updated]; rfl), fun hr => ?_⟩
  obtain ⟨c, hc, hd⟩ := flip_css C.J (flipPage (C.page T) i.node ((C.world S0).rect i.node)) i.node 1 0 (.obj (C.H (par i.key)).get) (by simp) hg
  rw [← f.first] at t3
  obtain ⟨r, x, e1, e2, e3, e4, e5, e6⟩ := (t3.mono f.le2.2.1) hr c hc
  have r1 : Reach C (flush C S want) := .flush h want hw
  have ok := (reach_rest r1).core.runs r x e2
  have hcf : x.cf = some (.lib c) := by have := ok.cf; unfold CfOk at this; rw [e5] at this; exact this
  refine ⟨c, r, x, hc, e1, e2, e3, e4, e6.trans (t1.trans f.nowN), hcf, ?_, fun S' l => ?_⟩
  · have wy := ok.why
    unfold WhyOk at wy
    rcases flush_lives h0 hw e1 e2 with e | e | e | e
    · exact .inl e
    · exact .inr e
    · rw [e] at wy
      refine absurd e4.symm (wy b (i.key, i.node) ?_)
      rw [St.ids, f.le2.2.2.2.2.1]
      exact List.mem_append_left _ (f.applyOk b _ a4 _ a5)
    · rw [e] at wy
      obtain ⟨_, _, _, _, g, _⟩ := wy
      rw [e5] at g; cases g
  · obtain ⟨y, hy, ky⟩ := l.run r1 e2
    have rs := reach_rest (l.reach r1)
    exact ⟨y, hy, ky.node.trans e4, ky.src, (rs.core.runs r y hy).why, lib_follows rs hy (ky.cf _ hcf) fun W t u => hd W t u⟩

/-- lib.animate.flip.directive, how long it runs: a run of `animate:flip` that has not been aborted is aborted by an animation
    frame only if it has finished or its element is destroyed, and by a flush only if it has finished, if its item stays in
    the block (which animates it again), or if its element is destroyed. (sec-applyanimation, step 1) -/
theorem flip_lives {S : St} (h : Reach C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) (ha : x.aborted = none) {b k : Nat} {from_ : String → Dbl}
    (hs : x.src = .anim b k from_) :
    (∀ T y, S.now ≤ T → (frame C S T).runs[r]? = some y → y.aborted = none ∨ y.aborted = some .finished ∨ y.aborted = some .destroyed) ∧
    ∀ want y, (∀ b, (want b).Nodup) → (flush C S want).runs[r]? = some y → y.aborted = none ∨ y.aborted = some .finished ∨ y.aborted = some .destroyed ∨
      (y.aborted = some .moved ∧ k ∈ want b ∧ ((S.blocks b).find k).isSome = true) := by
  have only : ∀ (S' : St) (y : Run), Rest C S' → S'.runs[r]? = some y → y.src = .anim b k from_ →
      y.aborted = none ∨ y.aborted = some .finished ∨ y.aborted = some .destroyed ∨ y.aborted = some .moved := fun S' y rs hy e => by
    have ok := rs.core.runs r y hy
    have wy := ok.why
    have so := ok.src
    unfold SrcOk at so
    rw [e] at so
    obtain ⟨_, _, _, _, _, _, _, _, _, _, g⟩ := so
    unfold WhyOk at wy
    cases hw : y.aborted with
    | none => exact .inl rfl
    | some w =>
      rw [hw] at wy
      cases w with
      | finished => exact .inr (.inl rfl)
      | destroyed => exact .inr (.inr (.inl rfl))
      | moved => exact .inr (.inr (.inr rfl))
      | replaced r' => obtain ⟨_, ⟨_, _, _, e'⟩, _⟩ := wy; rw [e] at e'; cases e'
      | resumed => obtain ⟨_, _, _, _, _, e', _⟩ := wy; rw [e] at e'; cases e'
      | threw => obtain ⟨_, _, _, _, g', _⟩ := wy; rw [g] at g'; cases g'
  refine ⟨fun T y hT hy => ?_, fun want y hw hy => ?_⟩
  · obtain ⟨z, hz, kz⟩ := (Later.frame .refl T hT).run h hx
    obtain rfl := Option.some.inj (hy.symm.trans hz)
    rcases only _ y (reach_rest (.frame h T hT)) hy (kz.src.trans hs) with e | e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact absurd e (frame_lives h hT hx ha hy).1
  · obtain ⟨z, hz, kz⟩ := (Later.flush .refl want hw).run h hx
    obtain rfl := Option.some.inj (hy.symm.trans hz)
    rcases only _ y (reach_rest (.flush h want hw)) hy (kz.src.trans hs) with e | e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · refine .inr (.inr (.inr ⟨e, ?_⟩))
      rcases flush_stops (reach_rest h) hw r y hy (.inl e) with ⟨z, hz, e'⟩ | ⟨_, ⟨_, _, _, _, e', w⟩ | ⟨e', _⟩⟩
      · obtain rfl := Option.some.inj (hx.symm.trans hz)
        rw [ha, e] at e'; cases e'
      · rw [kz.src, hs] at e'
        injection e' with e1 e2
        subst e1; subst e2; exact w
      · rw [e] at e'; cases e'

/-- lib.animate.flip.directive, the styles: in every state that the client reaches, a run of `animate:flip` has the
    configuration that `flip` returned for the element, its rectangle before the update and the one at the call; while it
    runs, the styles that it applies are the one `transform` declaration of `flip` (sec-animate-flip, step 12) at the
    current progress *t* and 1 - *t*; and when its duration has elapsed it is finished and applies none. -/
theorem flip_styles {S : St} (h : Reach C S) {r : Nat} {x : Run} (hx : S.runs[r]? = some x) {b k : Nat} {from_ : String → Dbl} (hs : x.src = .anim b k from_)
    (hg : ∀ par, (C.blocks b).anim = some par → Given ((C.H (par k)).get "duration")) :
    ∃ par S0 c, (C.blocks b).anim = some par ∧ Seen S0 x.node x.req ∧
      flip C.J (flipPage (C.page S0) x.node from_) x.node 1 0 (.obj (C.H (par k)).get) = some c ∧ x.cf = some (.lib c) ∧
      Follows C S x (.lib c) (fun t kf => Shows C.J (flipDecls (flipPage (C.page S0) x.node from_) x.node
        (nums C.J (flipPage (C.page S0) x.node from_) x.node 1 0) t (one.sub t)) kf) ∧
      (∀ tm, x.phase = .play tm → tm.start + tm.dur.val ≤ S.now → runStyle C S x = []) ∧ (x.phase = .fin → runStyle C S x = []) := by
  have h0 := reach_rest h
  have ok := h0.core.runs r x hx
  have s := ok.src
  unfold SrcOk at s
  rw [hs] at s
  obtain ⟨hi, _, hact, par, S0, c, h1, h2, _, h3, h4⟩ := s
  have hc : x.cf = some (.lib c) := by have := ok.cf; unfold CfOk at this; rw [h4] at this; exact this
  have ab : ∀ w, x.aborted = some w → runStyle C S x = [] := fun w e => by unfold runStyle; rw [e]
  refine ⟨par, S0, c, h1, h2, h3, hc, lib_follows h0 hx hc fun W t u => ?_, fun tm hp hle => ?_, fun hp => ?_⟩
  · obtain ⟨c', e, e2⟩ := flip_css C.J (flipPage (C.page S0) x.node from_) x.node 1 0 (.obj (C.H (par k)).get) (by simp) (hg par h1)
    have h3 : flip C.J (flipPage (C.page S0) x.node from_) x.node 1 0 (.obj (C.H (par k)).get) = some c := h3
    obtain rfl := Option.some.inj (h3.symm.trans e)
    exact e2 W t u
  · cases e : x.aborted with
    | some w => exact ab w e
    | none =>
      have := h0.due r x _ hx (by unfold Run.due; rw [e, hp])
      exact absurd hle (Rat.not_le.2 this)
  · have p := ok.phase
    unfold PhaseOk at p
    rw [hp] at p
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (p.2 hi hact)
    exact ab w e

/-- lib.animate.flip.directive, the order: after a flush, and in all states that animation frames reach from it, the
    shown items of each block have the keys of the collection, in its order, and their elements are in this order in
    the document, whether or not animations run. (sec-createeachblock) -/
theorem flush_order {S : St} (h : Reach C S) {want : Nat → List Nat} (hw : ∀ b, (want b).Nodup) {b : Nat} (hb : b < C.n) :
    ∀ Ts : List Rat, (Ts.Pairwise (· ≤ ·)) → (∀ T ∈ Ts, S.now ≤ T) → let S' := Ts.foldl (frame C) (flush C S want)
      ((S'.blocks b).shown.map (·.key) = want b) ∧ (S'.blocks b).dom.filter ((S'.blocks b).shown.map (·.node)).contains = (S'.blocks b).shown.map (·.node) := by
  have h0 := reach_rest h
  obtain ⟨I, D, S1, N, N1, N2, f⟩ := flush_parts h0 hw
  have key : ∀ (Ts : List Rat) (S1 : St), Rest C S1 → (S1.shownIds b).map (·.1) = want b → Ts.Pairwise (· ≤ ·) → (∀ T ∈ Ts, S1.now ≤ T) →
      Rest C (Ts.foldl (frame C) S1) ∧ ((Ts.foldl (frame C) S1).shownIds b).map (·.1) = want b := by
    intro Ts
    induction Ts with
    | nil => exact fun S1 r k _ _ => ⟨r, k⟩
    | cons T Ts ih =>
      intro S1 r k p a
      obtain ⟨r2, _, n2, k2⟩ := frame_rest r.toCalmed (a T List.mem_cons_self)
      rw [List.pairwise_cons] at p
      exact ih _ r2 ((congrArg _ (k2 b)).trans k) p.2 fun T' h => by rw [n2]; exact p.1 T' h
  intro Ts hp hT S'
  obtain ⟨_, _, n, r, sk, _⟩ := f.le2
  obtain ⟨r', k'⟩ := key Ts _ r (by rw [sk, f.shown1]; exact f.upd.keys b hb) hp fun T h => by rw [n]; exact hT T h
  have o := r'.core.bi.order b
  simp only [St.shownIds, List.map_map] at k' o
  exact ⟨k', o⟩

end Pkg21StdlibMotion06
end SvelteRender
