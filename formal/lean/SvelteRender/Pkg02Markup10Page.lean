/-
  Annex D.6 (SvelteRender), work package 02-markup-10: an element with a spread attribute on a page whose state is
  that of the reactivity machine (`SvelteReactivity`), for attr.spread.update.

  `Page` couples the machine and the element. The only things that change the element are the runs of the `render`
  effect of its start tag, each of which applies the items that it evaluated, and edits of other parts. That a flush
  runs the effect when a signal that it read has changed is not assumed: when a flush does not run it, the element
  stays as it is, and `page_current` proves that it then already shows the current values.
-/
import SvelteRender.Pkg02Markup10Reqs
import SvelteReactivity.Pkg05DerivedEffects06Rounds

namespace SvelteRender.Pkg02Markup10

open SvelteCore SvelteRender.Pkg02Markup09
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas lastOf)
open SvelteReactivity (Graph Reachable flush flushLoop oracle trueVal)
open SvelteReactivity.Pkg05DerivedEffects06 (Fe Touched EffKeep)

/-! ## What a flush keeps of an effect that it does not run -/

section frame
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- One round of a flush (sec-processbatch). -/
theorem step_fe (st : SvelteReactivity.St V) : ∃ L, Fe L st (SvelteReactivity.step g st) := by
  obtain ⟨T, h1, -⟩ := SvelteReactivity.Pkg05DerivedEffects06.pass_segs g st
  unfold SvelteReactivity.step
  dsimp only
  split
  · exact ⟨_, h1⟩
  split
  · exact ⟨_, h1.trans (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  · obtain ⟨U, h2, -⟩ := SvelteReactivity.Pkg05DerivedEffects06.foldl_visit_segs g
      (SvelteReactivity.userRun g (SvelteReactivity.pass g st))
      { SvelteReactivity.pass g st with prev := fun _ => none }
    have h0 : Fe [] (SvelteReactivity.pass g st) { SvelteReactivity.pass g st with prev := fun _ => none } :=
      Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨_, h1.trans ((h0.trans h2.fe).trans (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl))⟩

theorem loop_fe : ∀ (n : Nat) (st st' : SvelteReactivity.St V), flushLoop g n st = .ok st' → ∃ L, Fe L st st'
  | 0, st, st', h => by
    unfold flushLoop at h
    split at h
    · cases h; exact ⟨[], Fe.refl _⟩
    · cases h
  | n + 1, st, st', h => by
    unfold flushLoop at h
    split at h
    · cases h; exact ⟨[], Fe.refl _⟩
    · dsimp only at h
      split at h
      · cases h
      · obtain ⟨L1, h1⟩ := step_fe g st
        obtain ⟨L2, h2⟩ := loop_fe n _ _ h
        exact ⟨_, h1.trans h2⟩

/-- **A flush that neither runs nor destroys an effect keeps what its last run read** (sec-flush): its events `L` are
    appended to those of the state, and such an effect still exists, has the same dependencies, and is dirty if it
    was. -/
theorem flush_keeps {g : Graph V} (hg : g.Acyclic) (hrm : g.Std) {st st' : SvelteReactivity.St V}
    (hr : Reachable g st) {n : Nat} (hf : flush g n st = .ok st') :
    ∃ L, st'.ev = st.ev ++ L ∧ ∀ e, st.dead e = false → ¬ Touched e L → EffKeep e st st' := by
  unfold SvelteReactivity.flush at hf
  split at hf
  · rename_i s hs
    cases hf
    obtain ⟨L, h1⟩ := loop_fe g _ _ _ hs
    have h0 : Fe [] st { st with flushing := true, tview := st.prev, mid := false, exc := false } :=
      Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
    have h2 := (h0.trans h1).trans (Fe.same (st' := { s with flushing := false, prev := fun _ => none })
      rfl rfl rfl rfl rfl rfl rfl rfl)
    rw [List.nil_append, List.append_nil] at h2
    exact ⟨L, h2.ev, h2.eff (SvelteReactivity.reachable_inv g hg hrm hr).1.srcVer⟩
  · cases hf
  · cases hf

end frame

/-! ## The page -/

variable {V : Type}

/-- Any number of applications one after the other, without an edit between them: the runs of the effect in one
    flush. -/
inductive Apps (C : SCtx V) (I : Idl) (T : Tag) :
    List (Obj V) → Obj V → Dom V → List (Obj V) → Obj V → Dom V → Prop
  | refl {h p d} : Apps C I T h p d h p d
  | apply {h p d h' p' d' items p'' d''} : Apps C I T h p d h' p' d' →
      spreadApply C I T p' items d' = .ok (p'', d'') → Apps C I T h p d (items :: h') p'' d''

variable [Inhabited V] [DecidableEq V]

/-- The states of a page with an element whose start tag `is` is applied by effect `x`: the state of the reactivity
    machine, the items of the applications so far (the last one first), the previous merged object and the element.

    * `created`: the element and its effect are new, and the effect has not run;
    * `edit`: the user or a script changes a part of the element other than `S`;
    * `op`: an operation outside a flush, such as a write (`Page.set`), that leaves the last run of the effect as it is;
    * `idle`: a flush that neither runs nor destroys the effect: the element stays as it is;
    * `ran`: a flush that runs the effect and does not destroy it (the element of an effect that is created again is new): every run applies the items it evaluated,
      and those of the last run are what its read program gives for the values that this run read. -/
inductive Page (G : Graph V) (x : Nat) (P : Rd V (R V (Obj V))) (C : SCtx V) (I : Idl) (T : Tag) (text : String)
    (S : List Slot) : SvelteReactivity.St V → List (Obj V) → Obj V → Dom V → Prop
  | created {st} : Reachable G st → st.dead x = false → st.effStatus x = .dirty →
      Page G x P C I T text S st [] [] { text := text }
  | edit {st h p d} (e : Edit V) : Page G x P C I T text S st h p d → e.slot ∉ S →
      Page G x P C I T text S st h p (edit e d)
  | op {st st' h p d} : Page G x P C I T text S st h p d → Reachable G st' → st'.dead x = false →
      st'.effDeps x = st.effDeps x → (st.effStatus x = .dirty → st'.effStatus x = .dirty) →
      Page G x P C I T text S st' h p d
  | idle {st st' h p d L n} : Page G x P C I T text S st h p d → flush G n st = .ok st' → st'.ev = st.ev ++ L →
      ¬ Touched x L → Page G x P C I T text S st' h p d
  | ran {st st' h p d L n b h' items p' d'} : Page G x P C I T text S st h p d → flush G n st = .ok st' →
      st'.ev = st.ev ++ L → .run x b ∈ L → .destroy x ∉ L → st'.dead x = false → Apps C I T h p d (items :: h') p' d' →
      P.eval (oracle (st'.effDeps x)) = .ok items → Page G x P C I T text S st' (items :: h') p' d'

variable {G : Graph V} {x : Nat} {P : Rd V (R V (Obj V))} {C : SCtx V} {I : Idl} {T : Tag} {text : String}
  {S : List Slot} {st st' : SvelteReactivity.St V} {h : List (Obj V)} {p : Obj V} {d : Dom V}

theorem Page.reachable (hP : Page G x P C I T text S st h p d) : Reachable G st := by
  induction hP with
  | created h => exact h
  | edit _ _ _ ih => exact ih
  | op _ h => exact h
  | idle _ hf _ _ ih => exact .flushOk _ ih hf
  | ran _ hf _ _ _ _ _ _ ih => exact .flushOk _ ih hf

omit [Inhabited V] [DecidableEq V] in
theorem Reach.mono {S' : List Slot} (hR : Reach C I T text S h p d) (hS : ∀ s ∈ S', s ∈ S) :
    Reach C I T text S' h p d := by
  induction hR with
  | init => exact .init
  | apply _ ha ih => exact .apply ih ha
  | edit e _ he ih => exact .edit e ih fun hm => he (hS _ hm)

omit [Inhabited V] [DecidableEq V] in
theorem Apps.reach {h' : List (Obj V)} {p' : Obj V} {d' : Dom V} (ha : Apps C I T h p d h' p' d')
    (hR : Reach C I T text S h p d) : Reach C I T text S h' p' d' := by
  induction ha with
  | refl => exact hR
  | apply _ hs ih => exact .apply ih hs

/-- What holds in every state of the page: the element is a state of `Reach`, its effect exists, and it is dirty or
    the last application has the items that the read program gives for the values of the last run. -/
theorem Page.inv (hg : G.Acyclic) (hrm : G.Std) (hP : Page G x P C I T text S st h p d) :
    Reach C I T text S h p d ∧ st.dead x = false ∧ (h = [] → st.effStatus x = .dirty) ∧
      ∀ items t, h = items :: t → P.eval (oracle (st.effDeps x)) = .ok items := by
  induction hP with
  | created _ hd hs => exact ⟨.init, hd, fun _ => hs, fun _ _ e => (nomatch e)⟩
  | edit e _ he ih => exact ⟨.edit e ih.1 he, ih.2⟩
  | op _ _ hd he hs ih => exact ⟨ih.1, hd, fun e => hs (ih.2.2.1 e), fun i t e => by rw [he]; exact ih.2.2.2 i t e⟩
  | idle hP hf hL ht ih =>
    obtain ⟨L', h1, h2⟩ := flush_keeps hg hrm hP.reachable hf
    have : L' = _ := List.append_cancel_left (h1.symm.trans hL)
    subst this
    have h3 := h2 x ih.2.1 ht
    exact ⟨ih.1, h3.dead, fun e => h3.dirty (ih.2.2.1 e), fun i t e => by rw [h3.deps]; exact ih.2.2.2 i t e⟩
  | ran _ _ _ _ _ hd ha he ih =>
    exact ⟨ha.reach ih.1, hd, fun e => (nomatch e), fun i t e => by cases e; exact he⟩

/-- **After every flush the element shows the current merged object** (attr.spread.update): on every page, after a flush
    that ends normally, whatever was written before it, the last application of the element has the items that the
    start tag gives in the current state, also those of a spread object that is reactive itself; and for every name
    the element shows the last value among them. This includes a flush that did not run the effect. (`served`
    leaves out an effect that is paused, was dropped by the round limit, or threw in its last run.) -/
theorem page_current (HL : SLaws C) (hg : G.Acyclic) (hrm : G.Std) {site : Js → Rd V (R V V)}
    {spreadSite : Js → Rd V (R V (Obj V))} (sc : Scope V) {is : List SItem} (hx : x < G.nEff)
    (he : G.eff x = (itemsRd C site spreadSite is).toEff)
    {st0 : SvelteReactivity.St V} (hr : Reachable G st0) {n : Nat} (hf : flush G n st0 = .ok st)
    (hs : served st x = true) (hP : Page G x (itemsRd C site spreadSite is) C I T text S st h p d) :
    ∃ items t, h = items :: t ∧
      itemsValue { C with eval := fun _ e => (site e).eval (trueVal G st.src) }
        (fun e => (spreadSite e).eval (trueVal G st.src)) sc is = .ok items ∧
      Reach C I T text S (items :: t) p d ∧
      ∀ k v, lastOf items k = some v → (∀ s ∈ kslots I T k, s ∈ S) → Alone I T k (kslots I T k) (items :: t) →
        Shows C I T k v d := by
  obtain ⟨h1, -, h3, h4⟩ := hP.inv hg hrm
  cases h with
  | nil =>
    obtain ⟨hl, hh, hsu, hfl⟩ := served_parts hs
    have := (SvelteReactivity.no_lost_updates hg hrm hr n hf x hx hl hh hsu hfl).1
    rw [h3 rfl] at this; cases this
  | cons items t =>
    have hi := h4 items t rfl
    refine ⟨items, t, rfl, ?_, h1, fun k v hv hS ha => spread_shows HL hv (h1.mono hS) ha⟩
    rw [← itemsRd_eval, ← effect_output_current hg hrm hr n hf hx he hs]
    exact hi

/-- A write outside a flush (sec-set) is an operation of the page: it can only make the effect dirty. -/
theorem Page.set (hg : G.Acyclic) (hrm : G.Std) (hP : Page G x P C I T text S st h p d) (i : Nat) (v : V) :
    Page G x P C I T text S (SvelteReactivity.set G st i v) h p d := by
  have h1 := (SvelteReactivity.Pkg05DerivedEffects06.set_fr G st i v).fe.eff
    (SvelteReactivity.reachable_inv G hg hrm hP.reachable).1.srcVer x (hP.inv hg hrm).2.1 (by simp [Touched])
  exact .op hP (.set i v hP.reachable) h1.dead h1.deps h1.dirty

/-- Every flush that ends normally and does not destroy the effect leads to a state of the page, when the runs of the
    effect in it have applied their items. So `Page` leaves out no flush of an element that stays. -/
theorem Page.flush_any (hP : Page G x P C I T text S st h p d) {n : Nat} (hf : flush G n st = .ok st')
    {L : List SvelteReactivity.Event} (hL : st'.ev = st.ev ++ L) (hd : .destroy x ∉ L) (hd' : st'.dead x = false)
    (ha : ∀ b, .run x b ∈ L → ∃ items h' p' d', Apps C I T h p d (items :: h') p' d' ∧
      P.eval (oracle (st'.effDeps x)) = .ok items) :
    ∃ h' p' d', Page G x P C I T text S st' h' p' d' := by
  by_cases hr : ∃ b, SvelteReactivity.Event.run x b ∈ L
  · obtain ⟨b, hb⟩ := hr
    obtain ⟨items, h', p', d', h1, h2⟩ := ha b hb
    exact ⟨_, _, _, .ran hP hf hL hb hd hd' h1 h2⟩
  · exact ⟨_, _, _, .idle hP hf hL fun h => h.elim hr hd⟩

end SvelteRender.Pkg02Markup10
