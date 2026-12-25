/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: the theorems for the requirements of
  sec-transition-run-requirements and sec-transition-events about the log of a run.

  `Reach C S` is any state after `mount` and any flushes and animation frames, for every template, all
  configurations, every easing function and every number of keyframes. `S.sub r` are the entries of run `r`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Reach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress natF fabs)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy Phase)
open SvelteRender.MotionU.Rows091321 (tgt progR)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## The life of a run -/

theorem mem_initActs {x : URun F} {a : Act F} (h : a ∈ initActs C x) : a = .tick .init 0 1 ∨ a = .css .init 0 1 := by
  unfold initActs at h
  cases h1 : (C.cfg x.cfg).tick <;> cases h2 : (C.cfg x.cfg).css <;> simp [h1, h2] at h <;> grind

theorem mem_keyActs {x : URun F} {tm : Timing F} {a : Act F} (h : a ∈ keyActs C x tm) : ∃ t, a = .css .key t (1 - t) := by
  unfold keyActs at h
  split at h
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp h; exact ⟨t, rfl⟩
  · cases h

theorem mem_stillActs {x : URun F} {a : Act F} (h : a ∈ stillActs C x) : a = .css .still 0 1 ∧ x.intro = false := by
  unfold stillActs at h
  split at h
  · rename_i hc; simp at h; simp at hc; exact ⟨h, hc.2⟩
  · cases h

theorem mem_finActs {x : URun F} {b : Bool} {a : Act F} (h : a ∈ finActs C x b) :
    a = .tick .final (tgt x) (1 - tgt x) ∨ (a = .finish (endEv x) ∧ b = true) := by
  unfold finActs at h
  cases h1 : (C.cfg x.cfg).tick <;> cases b <;> simp [h1] at h <;> grind

/-- What a run has written before StartRun, and after it. -/
inductive Life (C : Ctx F) (runs : List (URun F)) (r : Nat) (x : URun F) (l : List (Ent F)) : Prop where
  /-- The run has not started. -/
  | before {t0 : F} {k0 : Nat} {d : Bool} {ini rs : List (Ent F)}
      (hl : l = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ rs)
      (hi : ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧ (C.cfg x.cfg).immediate = false))
      (hp : x.phase = .wait (t0 + (C.cfg x.cfg).delay))
      (hr : ∀ e ∈ rs, e.act = .tick .reset 1 0) (ha : rs ≠ [] → x.aborted = true ∧ x.intro = false)
  /-- The run has started. -/
  | after {t0 : F} {k0 : Nat} {d : Bool} {ini rs : List (Ent F)} {tm : Timing F} {k : Nat} {K : List (Act F)}
      {fr E : List (Ent F)}
      (hl : l = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ ents r tm.start k (.begin (startEv x) :: K) ++ fr ++ E ++ rs)
      (hi : ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧ (C.cfg x.cfg).immediate = false))
      (hb : Begun C runs x t0 k0 tm k)
      (hK : K = if tm.dur = 0 then stillActs C x else keyActs C x tm)
      (hf : FrOK C x tm fr) (hf0 : tm.dur = 0 → fr = [])
      (hE : (E = [] ∧ x.phase = .play tm ∧ tm.dur ≠ 0) ∨ (∃ T k' b, E = ents r T k' (finActs C x b) ∧ x.phase = .fin ∧ tm.endsAt ≤ T ∧
        (x.active = true → b = true) ∧ (tm.dur = 0 → T = tm.start ∧ k' = k ∧
          ((C.cfg x.cfg).immediate = true → d = false → b = true))))
      (hr : ∀ e ∈ rs, e.act = .tick .reset 1 0) (ha : rs ≠ [] → x.aborted = true ∧ x.intro = false)

theorem Shape.life {runs : List (URun F)} {r : Nat} {x : URun F} {l : List (Ent F)} (h : Shape C runs r x l) :
    Life C runs r x l := by
  obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := h
  generalize hp : x.phase = p at h3
  cases h3 with
  | wait => exact .before (by simpa using h1) h2 hp h5 h4
  | @play tm k fr hb hd hf =>
    exact .after (d := d) (tm := tm) (k := k) (K := keyActs C x tm) (fr := fr) (E := []) (by rw [h1]; simp) h2 hb
      (by rw [ite_eq_right hd]) hf (fun h => absurd h hd) (.inl ⟨rfl, hp, hd⟩) h5 h4
  | @zero tm k b hb hd ha hz =>
    exact .after (d := d) (tm := tm) (k := k) (K := stillActs C x) (fr := []) (E := ents r tm.start k (finActs C x b))
      (by rw [h1, ← List.cons_append, ents_append]; simp) h2 hb
      (by rw [ite_eq_left hd]) ⟨fun _ => rfl, by simp⟩ (fun _ => rfl)
      (.inr ⟨_, _, b, rfl, hp, by unfold Timing.endsAt; rw [hd]; grind, ha, fun _ => ⟨rfl, rfl, hz⟩⟩) h5 h4
  | @fin tm k fr T k' b hb hd hf hT ha =>
    exact .after (d := d) (tm := tm) (k := k) (K := keyActs C x tm) (fr := fr) (E := ents r T k' (finActs C x b))
      (by rw [h1]; simp) h2 hb (by rw [ite_eq_right hd]) hf (fun h => absurd h hd)
      (.inr ⟨T, k', b, rfl, hp, hT, ha, fun h => absurd h hd⟩) h5 h4

theorem reach_life {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) :
    Life C S.u.runs r x (S.sub r) := ((reach_ok h).1.sh r x hx).life

theorem mem_sub {S : St F} {r : Nat} {e : Ent F} : e ∈ S.sub r ↔ e ∈ S.log ∧ e.run = r := by
  simp [St.sub]

/-- Every entry of the log belongs to a run of the state. -/
theorem run_of_entry {S : St F} (h : Reach C S) {e : Ent F} (he : e ∈ S.log) : ∃ x, S.u.run? e.run = some x :=
  ⟨S.u.runs[e.run]'((reach_ok h).1.out e he), List.getElem?_eq_getElem _⟩

/-- The entries of a run around one of them, from the log. -/
theorem sub_split {S : St F} {l1 l2 : List (Ent F)} {e : Ent F} (h : S.log = l1 ++ e :: l2) :
    S.sub e.run = subL l1 e.run ++ e :: subL l2 e.run := by
  unfold St.sub; rw [h]; simp [subL]

/-- Actions other than a request, `begin`, a frame's `tick`, a keyframe's `css` and `finish`. -/
def Act.isBegin : Act F → Bool
  | .begin _ => true
  | _ => false

theorem ini_acts {r : Nat} {t0 : F} {k0 : Nat} {x : URun F} {ini : List (Ent F)} {p : Prop}
    (hi : ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ p)) {e : Ent F} (he : e ∈ ini) :
    (e.act = .tick .init 0 1 ∨ e.act = .css .init 0 1) ∧ e.time = t0 ∧ e.step = k0 ∧ p := by
  rcases hi with hi | ⟨hi, hp⟩
  · rw [hi] at he; cases he
  · rw [hi] at he
    obtain ⟨-, a, b, c⟩ := mem_ents he
    exact ⟨mem_initActs c, a, b, hp⟩

theorem K_acts {x : URun F} {tm : Timing F} {K : List (Act F)}
    (hK : K = if tm.dur = 0 then stillActs C x else keyActs C x tm) {a : Act F} (ha : a ∈ K) :
    (tm.dur = 0 ∧ a = .css .still 0 1 ∧ x.intro = false) ∨ (tm.dur ≠ 0 ∧ ∃ t, a = .css .key t (1 - t)) := by
  rw [hK] at ha
  split at ha
  · rename_i h; exact .inl ⟨h, mem_stillActs ha⟩
  · rename_i h; exact .inr ⟨h, mem_keyActs ha⟩

theorem E_acts {r : Nat} {x : URun F} {E : List (Ent F)} {p : Prop} {q : F → Nat → Bool → Prop}
    (hE : (E = [] ∧ p) ∨ ∃ T k' b, E = ents r T k' (finActs C x b) ∧ x.phase = .fin ∧ q T k' b) {e : Ent F} (he : e ∈ E) :
    (e.act = .tick .final (tgt x) (1 - tgt x) ∨ e.act = .finish (endEv x)) ∧ x.phase = .fin := by
  rcases hE with ⟨hE, -⟩ | ⟨T, k', b, hE, hp, -⟩
  · rw [hE] at he; cases he
  · rw [hE] at he
    exact ⟨(mem_finActs (mem_ents he).2.2.2).imp id (fun h => h.1), hp⟩

/-! ## The delay -/

/-- **A run does not start before its delay has elapsed since it was requested** (transition.run.delay): before
    every entry for StartRun (the call of [[OnBegin]], which dispatches the start event) the log has the request of the
    same run, and the clock has advanced by the `delay` of its configuration at least. -/
theorem run_delay {S : St F} (h : Reach C S) {l1 l2 : List (Ent F)} {e : Ent F} {ev : Option EvName}
    (hl : S.log = l1 ++ e :: l2) (he : e.act = .begin ev) :
    ∃ q ∈ l1, q.run = e.run ∧ ∃ el intro cfg d, q.act = .request el intro cfg d ∧
      q.time + (C.cfg cfg).delay ≤ e.time := by
  have hm : e ∈ S.log := by rw [hl]; simp
  obtain ⟨x, hx⟩ := run_of_entry h hm
  have hs := sub_split hl
  have hms : e ∈ S.sub e.run := mem_sub.mpr ⟨hm, rfl⟩
  have key : ∀ {t0 : F} {k0 : Nat} {d : Bool} {rest : List (Ent F)},
      S.sub e.run = ents e.run t0 k0 [.request x.el x.intro x.cfg d] ++ rest → t0 + (C.cfg x.cfg).delay ≤ e.time →
      ∃ q ∈ l1, q.run = e.run ∧ ∃ el intro cfg d, q.act = .request el intro cfg d ∧
        q.time + (C.cfg cfg).delay ≤ e.time := by
    intro t0 k0 d rest h1 h2
    rw [hs] at h1
    cases hc : subL l1 e.run with
    | nil =>
      rw [hc] at h1
      simp only [ents, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h1
      rw [h1.1] at he; cases he
    | cons q l =>
      rw [hc] at h1
      simp only [ents, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h1
      have hq : q ∈ subL l1 e.run := by rw [hc]; simp
      have hq := List.mem_filter.mp hq
      exact ⟨q, hq.1, by simpa using hq.2, x.el, x.intro, x.cfg, d, by rw [h1.1], by rw [h1.1]; exact h2⟩
  cases reach_life h hx with
  | before hl' hi hp hr ha =>
    exfalso
    rw [hl'] at hms
    simp only [List.mem_append] at hms
    rcases hms with (h1 | h1) | h1
    · have := (mem_ents h1).2.2.2; simp [he] at this
    · have := (ini_acts hi h1).1; simp [he] at this
    · have := hr e h1; simp [he] at this
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    refine key (t0 := t0) (k0 := k0) (d := d) (rest := ini ++ (ents e.run tm.start k (.begin (startEv x) :: K) ++ (fr ++ (E ++ rs))))
      (by rw [hl']; simp only [List.append_assoc]) ?_
    rw [hl'] at hms
    simp only [List.mem_append] at hms
    rcases hms with ((((h1 | h1) | h1) | h1) | h1) | h1
    · have := (mem_ents h1).2.2.2; simp [he] at this
    · have := (ini_acts hi h1).1; simp [he] at this
    · rw [(mem_ents h1).2.1]; exact hb.del
    · have := (hf.2 e h1).2.2; simp [he] at this
    · have := (E_acts hE h1).1; simp [he] at this
    · have := hr e h1; simp [he] at this

/-- **A run whose delay has elapsed has started** (sec-runtransition step 6.a.iii), unless it was aborted: in
    every reachable state, a run that waits was requested less than its `delay` before the clock time. -/
theorem run_starts {S : St F} (h : Reach C S) {r : Nat} {x : URun F} {a : F} (hx : S.u.run? r = some x)
    (hp : x.phase = .wait a) (hab : x.aborted = false) :
    ∃ q ∈ S.log, q.run = r ∧ (∃ d, q.act = .request x.el x.intro x.cfg d) ∧ S.u.now < q.time + (C.cfg x.cfg).delay := by
  have hn := (MotionU.Liveness.nextDue_none S.u S.u.now (reach_ok h).2.1 r x hx hab).1 a hp
  cases reach_life h hx with
  | @before t0 k0 d ini rs hl' hi hp' hr ha =>
    rw [hp] at hp'; cases hp'
    have : (⟨r, t0, k0, .request x.el x.intro x.cfg d⟩ : Ent F) ∈ S.sub r := by rw [hl']; simp [ents]
    exact ⟨_, (mem_sub.mp this).1, rfl, ⟨d, rfl⟩, hn⟩
  | after hl' hi hb hK hf hf0 hE hr ha =>
    rcases hE with ⟨-, h1, -⟩ | ⟨T, k', b, -, h1, -⟩ <;> rw [hp] at h1 <;> cases h1

/-! ## The second argument -/

/-- **The second argument of every call of `css` and `tick` is 1 - t** (transition.run.u): for the calls at the
    beginning of a delay, on animation frames, for keyframes, by FinishRun and by ResetRun. -/
theorem run_u {S : St F} (h : Reach C S) {e : Ent F} (he : e ∈ S.log) :
    (∀ k t u, e.act = .tick k t u → u = 1 - t) ∧ (∀ k t u, e.act = .css k t u → u = 1 - t) := by
  obtain ⟨x, hx⟩ := run_of_entry h he
  have hms : e ∈ S.sub e.run := mem_sub.mpr ⟨he, rfl⟩
  have one : (1 : F) = 1 - 0 := by grind
  have zero : (0 : F) = 1 - 1 := by grind
  have key : (∃ a b c d, e.act = .request a b c d) ∨ (∃ ev, e.act = .begin ev) ∨ (∃ ev, e.act = .finish ev) ∨
      (∃ k t, e.act = .tick k t (1 - t)) ∨ (∃ k t, e.act = .css k t (1 - t)) := by
    have hreq : ∀ {t0 : F} {k0 : Nat} {d : Bool}, e ∈ ents e.run t0 k0 [.request x.el x.intro x.cfg d] →
        ∃ a b c d, e.act = .request a b c d := by
      intro t0 k0 d h1; have := (mem_ents h1).2.2.2; simp at this; exact ⟨_, _, _, _, this⟩
    have hini : (e.act = .tick .init 0 1 ∨ e.act = .css .init 0 1) → (∃ k t, e.act = .tick k t (1 - t)) ∨ (∃ k t, e.act = .css k t (1 - t)) := by
      rintro (h1 | h1)
      · exact .inl ⟨.init, 0, by rw [← one]; exact h1⟩
      · exact .inr ⟨.init, 0, by rw [← one]; exact h1⟩
    cases reach_life h hx with
    | before hl' hi hp hr ha =>
      rw [hl'] at hms
      simp only [List.mem_append] at hms
      rcases hms with (h1 | h1) | h1
      · exact .inl (hreq h1)
      · exact .inr (.inr (.inr (hini (ini_acts hi h1).1)))
      · exact .inr (.inr (.inr (.inl ⟨.reset, 1, by rw [← zero]; exact hr e h1⟩)))
    | after hl' hi hb hK hf hf0 hE hr ha =>
      rw [hl'] at hms
      simp only [List.mem_append] at hms
      rcases hms with ((((h1 | h1) | h1) | h1) | h1) | h1
      · exact .inl (hreq h1)
      · exact .inr (.inr (.inr (hini (ini_acts hi h1).1)))
      · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
        · exact .inr (.inl ⟨_, h2⟩)
        · rcases K_acts hK h2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩
          · exact .inr (.inr (.inr (.inr ⟨.still, 0, by rw [← one]; exact h3⟩)))
          · exact .inr (.inr (.inr (.inr ⟨_, t, h3⟩)))
      · exact .inr (.inr (.inr (.inl ⟨_, _, (hf.2 e h1).2.2⟩)))
      · rcases (E_acts hE h1).1 with h2 | h2
        · exact .inr (.inr (.inr (.inl ⟨_, _, h2⟩)))
        · exact .inr (.inr (.inl ⟨_, h2⟩))
      · exact .inr (.inr (.inr (.inl ⟨.reset, 1, by rw [← zero]; exact hr e h1⟩)))
  constructor <;> intro k t u hh <;> rw [hh] at key <;> simp at key <;> exact key

/-! ## Lists -/

theorem split_mem {α : Type} {f e : α} : ∀ {A a B b : List α}, A ++ f :: B = a ++ e :: b → e ∈ A ∨ e = f ∨ f ∈ a
  | [], [], _, _, h => by simp at h; exact .inr (.inl h.1.symm)
  | [], x :: a, _, _, h => by simp at h; exact .inr (.inr (by simp [h.1]))
  | y :: A, [], _, _, h => by simp at h; exact .inl (by simp [h.1])
  | y :: A, x :: a, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_mem h.2 with h1 | h1 | h1
    · exact .inl (List.mem_cons_of_mem _ h1)
    · exact .inr (.inl h1)
    · exact .inr (.inr (List.mem_cons_of_mem _ h1))

theorem split_uniq {α : Type} {p : α → Bool} {f e : α} (he : p e = true) :
    ∀ {A a B b : List α}, (∀ y ∈ A, p y = false) → (∀ y ∈ B, p y = false) → A ++ f :: B = a ++ e :: b →
      a = A ∧ e = f ∧ b = B
  | [], [], _, _, _, _, h => by simp at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
  | [], x :: a, B, b, _, hB, h => by
    simp at h; have := hB e (by rw [h.2]; simp); rw [he] at this; cases this
  | y :: A, [], _, _, hA, _, h => by
    simp at h; have := hA y (by simp); rw [h.1, he] at this; cases this
  | y :: A, x :: a, B, b, hA, hB, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := split_uniq he (fun z hz => hA z (List.mem_cons_of_mem _ hz)) hB h.2
    exact ⟨by rw [h1, h.1], h2, h3⟩

theorem split_prefix {α : Type} {f : α} : ∀ {S L A B : List α}, S ++ L = A ++ f :: B → f ∉ S →
    ∃ M, L = M ++ f :: B ∧ A = S ++ M
  | [], L, A, B, h, _ => ⟨A, h, rfl⟩
  | s :: S, L, [], B, h, hf => by simp at h; exact absurd (by simp [h.1]) hf
  | s :: S, L, a :: A, B, h, hf => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨M, h1, h2⟩ := split_prefix h.2 (fun hh => hf (List.mem_cons_of_mem _ hh))
    exact ⟨M, h1, by rw [h.1, h2]; rfl⟩

/-! ## The progress -/

/-- **The configuration without an `easing` has the identity** (transition.run.easing,
    transition.config.defaults). -/
theorem easing_default (C : Ctx F) (i : Nat) (c : Option (Pkg13Transitions03.Raw F)) (hc : C.raws[i]? = some c)
    (h : ∀ raw, c = some raw → raw.easing = none) : (C.cfg i).easing = fun t => t := by
  have h1 : C.cfg i = Config.ofRaw c := by simp [Ctx.cfg, MotionU.UCtx.cfg, Ctx.u, hc]
  rw [h1]
  cases c with
  | none => rfl
  | some raw => simp [Config.ofRaw, h raw rfl]

/-- Run `r` with the record `x` started at time `s` from the progress `t1` and lasts `d` (sec-startrun steps 1 to
    4): its start event has the time `s`; without a counterpart `t1` is 1 - target, and otherwise the progress that
    the counterpart, aborted by StartRun, had at `s`; `d` is the duration of the configuration × |target - `t1`|. -/
structure Started (C : Ctx F) (S : St F) (r : Nat) (x : URun F) (t1 s d : F) : Prop where
  begins : ∃ e ∈ S.sub r, e.time = s ∧ e.act = .begin (startEv x)
  alone : x.cp = none → t1 = 1 - tgt x
  replaces : ∀ c, x.cp = some c → ∃ w, S.u.run? c = some w ∧ w.aborted = true ∧ t1 = progR w s
  dur : d = (C.cfg x.cfg).duration * fabs (tgt x - t1)

/-- The time and the first argument of a call of `css` for a keyframe. -/
def keyArg (e : Ent F) : Option (F × F) :=
  match e.act with
  | .css .key t _ => some (e.time, t)
  | _ => none

theorem filterMap_none {α β : Type} {f : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = none) : l.filterMap f = [] := by
  simpa using h

theorem not_begun_before {S : St F} {r : Nat} {x : URun F} {t0 : F} {k0 : Nat} {d : Bool} {ini rs : List (Ent F)} {p : Prop}
    (hl : S.sub r = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ rs)
    (hi : ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ p)) (hr : ∀ e ∈ rs, e.act = .tick .reset 1 0) :
    ∀ e ∈ S.sub r, e.act.isBegin = false ∧ e.act.isFin = false ∧ e.act.isFrame = false ∧ keyArg e = none ∧
      (∀ k t u, e.act = .tick k t u → k = .init ∧ t = 0 ∧ p ∨ k = .reset ∧ t = 1) := by
  intro e he
  rw [hl] at he
  simp only [List.mem_append] at he
  rcases he with (h1 | h1) | h1
  · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this
    simp [keyArg, this, Act.isBegin, Act.isFin, Act.isFrame]
  · obtain ⟨h2, -, -, hp⟩ := ini_acts hi h1
    rcases h2 with h2 | h2 <;> simp [keyArg, h2, Act.isBegin, Act.isFin, Act.isFrame]
    exact hp
  · have := hr e h1
    simp [keyArg, this, Act.isBegin, Act.isFin, Act.isFrame]

/-- **The progress passed to `css` and `tick` is t1 + Δ × easing(p)** (transition.run.easing), where p is the
    linear fraction of the run's duration that has elapsed: at a call of `tick` on an animation frame at time `T` it
    is (T - s) / d, with T in [s, s + d); the calls of `css` are, at the time `s` of the start, those for the
    fractions k / n (k = 0, ..., n) of an integer n ≥ 1. A run that starts with duration 0 has neither. -/
theorem run_easing {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    (hb : ∃ e ∈ S.sub r, e.act.isBegin = true) :
    ∃ t1 s d, Started C S r x t1 s d ∧
      (∀ e ∈ S.sub r, ∀ t u, e.act = .tick .frame t u → s ≤ e.time ∧ e.time < s + d ∧
        t = t1 + (tgt x - t1) * (C.cfg x.cfg).easing ((e.time - s) / d)) ∧
      ∃ n, 0 < n ∧ (S.sub r).filterMap keyArg =
        if (C.cfg x.cfg).css = true ∧ d ≠ 0 then
          (List.range (n + 1)).map (fun k => (s, t1 + (tgt x - t1) * (C.cfg x.cfg).easing (natF k / natF n)))
        else [] := by
  cases reach_life h hx with
  | before hl' hi hp hr ha =>
    obtain ⟨e, he, h1⟩ := hb
    rw [(not_begun_before hl' hi hr e he).1] at h1; cases h1
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have htgt : tm.target = tgt x := by rw [hb.eq]; rfl
    have hea : tm.easing = (C.cfg x.cfg).easing := by rw [hb.eq]; rfl
    have hdu : tm.dur = (C.cfg x.cfg).duration * fabs (tgt x - tm.t1) := by rw [congrArg Timing.dur hb.eq]; rfl
    refine ⟨tm.t1, tm.start, tm.dur, ⟨?_, hb.t1.1, hb.t1.2, hdu⟩, ?_, C.kf tm.dur + 1, Nat.succ_pos _, ?_⟩
    · exact ⟨⟨r, tm.start, k, .begin (startEv x)⟩, by rw [hl']; simp [ents], rfl, rfl⟩
    · intro e he t u hact
      rw [hl'] at he
      simp only [List.mem_append] at he
      rcases he with ((((h1 | h1) | h1) | h1) | h1) | h1
      · have := (mem_ents h1).2.2.2; simp [hact] at this
      · have := (ini_acts hi h1).1; simp [hact] at this
      · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
        · simp [hact] at h2
        · rcases K_acts hK h2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> simp [hact] at h3
      · obtain ⟨a1, a2, a3⟩ := hf.2 e h1
        refine ⟨a1, a2, ?_⟩
        rw [hact] at a3; simp only [Act.tick.injEq, true_and] at a3
        rw [a3.1, Timing.progress, ite_eq_left a2, Timing.delta, htgt, hea]
      · have := (E_acts hE h1).1; simp [hact] at this
      · have := hr e h1; simp [hact] at this
    · have n1 : ∀ e ∈ ents r t0 k0 [.request x.el x.intro x.cfg d], keyArg e = none := by
        intro e he; have := (mem_ents he).2.2.2; simp only [List.mem_singleton] at this; simp [keyArg, this]
      have n2 : ∀ e ∈ ini, keyArg e = none := by
        intro e he; rcases (ini_acts hi he).1 with h1 | h1 <;> simp [keyArg, h1]
      have n3 : ∀ e ∈ fr, keyArg e = none := by intro e he; simp [keyArg, (hf.2 e he).2.2]
      have n4 : ∀ e ∈ E, keyArg e = none := by
        intro e he; rcases (E_acts hE he).1 with h1 | h1 <;> simp [keyArg, h1]
      have n5 : ∀ e ∈ rs, keyArg e = none := by intro e he; simp [keyArg, hr e he]
      rw [hl']
      simp only [List.filterMap_append, filterMap_none n1, filterMap_none n2, filterMap_none n3, filterMap_none n4,
        filterMap_none n5, List.nil_append, List.append_nil]
      rw [hK]
      by_cases hd : tm.dur = 0
      · rw [ite_eq_left hd, ite_eq_right (by simp [hd])]
        apply filterMap_none
        intro e he
        rcases List.mem_cons.mp (mem_ents he).2.2.2 with h2 | h2
        · simp [keyArg, h2]
        · simp [keyArg, (mem_stillActs h2).1]
      · rw [ite_eq_right hd]
        unfold keyActs
        cases hc : (C.cfg x.cfg).css
        · simp [ents, keyArg]
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hd⟩]
          simp only [ents, keyframeProgress, List.map_cons, List.map_map, List.filterMap_cons, keyArg, List.filterMap_map]
          rw [← List.filterMap_eq_map]
          congr 1
          funext j
          simp [Function.comp, Timing.delta, htgt, hea, keyArg]

/-- **The other calls have the progress at an end of the run** (transition.run.easing): 1 - target, at which a
    run without counterpart starts, in the calls at the beginning of the delay and in ResetRun, and the target in
    the calls of FinishRun and in the call of `css` for an outro of duration 0. -/
theorem run_ends {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {e : Ent F}
    (he : e ∈ S.sub r) :
    (∀ k t u, e.act = .tick k t u → k ≠ .frame → t = if k = .final then tgt x else 1 - tgt x) ∧
    (∀ k t u, e.act = .css k t u → k ≠ .key → t = if k = .still then tgt x else 1 - tgt x) := by
  have hini : ∀ {ini : List (Ent F)} {t0 : F} {k0 : Nat}, (ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧ (C.cfg x.cfg).immediate = false)) →
      e ∈ ini → (e.act = .tick .init (1 - tgt x) 1 ∨ e.act = .css .init (1 - tgt x) 1) := by
    intro ini t0 k0 hi h1
    obtain ⟨h2, -, -, h3, -⟩ := ini_acts hi h1
    have : (1 : F) - tgt x = 0 := by unfold tgt; rw [h3]; simp; grind
    rw [this]; exact h2
  have hrs : ∀ {rs : List (Ent F)}, (∀ e ∈ rs, e.act = .tick .reset 1 0) → (rs ≠ [] → x.aborted = true ∧ x.intro = false) →
      e ∈ rs → e.act = .tick .reset (1 - tgt x) 0 := by
    intro rs hr ha h1
    have h3 := (ha (by intro hh; rw [hh] at h1; cases h1)).2
    have : (1 : F) - tgt x = 1 := by unfold tgt; rw [h3]; simp; grind
    rw [this]; exact hr e h1
  have key : (∃ a b c d, e.act = .request a b c d) ∨ (∃ ev, e.act = .begin ev) ∨ (∃ ev, e.act = .finish ev) ∨
      (∃ t u, e.act = .tick .frame t u) ∨ (∃ t u, e.act = .css .key t u) ∨ (∃ u, e.act = .tick .init (1 - tgt x) u) ∨
      (∃ u, e.act = .css .init (1 - tgt x) u) ∨ (∃ u, e.act = .tick .reset (1 - tgt x) u) ∨
      (∃ u, e.act = .tick .final (tgt x) u) ∨ (∃ u, e.act = .css .still (tgt x) u) := by
    cases reach_life h hx with
    | before hl' hi hp hr ha =>
      rw [hl'] at he
      simp only [List.mem_append] at he
      rcases he with (h1 | h1) | h1
      · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this; simp [this]
      · rcases hini hi h1 with h2 | h2 <;> simp [h2]
      · simp [hrs hr ha h1]
    | after hl' hi hb hK hf hf0 hE hr ha =>
      rw [hl'] at he
      simp only [List.mem_append] at he
      rcases he with ((((h1 | h1) | h1) | h1) | h1) | h1
      · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this; simp [this]
      · rcases hini hi h1 with h2 | h2 <;> simp [h2]
      · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
        · simp [h2]
        · rcases K_acts hK h2 with ⟨-, h3, h4⟩ | ⟨-, t, h3⟩
          · have : tgt x = 0 := by unfold tgt; rw [h4]; rfl
            simp [h3, this]
          · simp [h3]
      · simp [(hf.2 e h1).2.2]
      · rcases (E_acts hE h1).1 with h2 | h2 <;> simp [h2]
      · simp [hrs hr ha h1]
  constructor <;> intro k t u hh hk <;> rw [hh] at key <;> simp at key
  · rcases key with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hk
    all_goals subst h1; simp [h2]
  · rcases key with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hk
    all_goals subst h1; simp [h2]

/-! ## The order of the events -/

/-- **The start event precedes every `tick` with a progress other than the initial one, and the end event
    follows the final `tick`** (transition.events.order, transition.run.tick). Before a call of `tick` in the log of
    a run there is its start event, or the call has the progress 1 - target; the end event is that of the direction
    of the run, comes after the start event and, for a run with a `tick`, directly after the call with the
    target, at the same time; after it only ResetRun calls `tick`. -/
theorem events_order {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    {a b : List (Ent F)} {e : Ent F} (hl : S.sub r = a ++ e :: b) :
    (∀ k t u, e.act = .tick k t u → (∃ q ∈ a, q.act = .begin (startEv x)) ∨ t = 1 - tgt x) ∧
    (∀ ev, e.act = .finish ev → ev = endEv x ∧ (∃ q ∈ a, q.act = .begin (startEv x)) ∧
      ((C.cfg x.cfg).tick = true → ∃ a', a = a' ++ [⟨r, e.time, e.step, .tick .final (tgt x) (1 - tgt x)⟩]) ∧
      (∀ q ∈ a, q.act.isFin = false) ∧ ∀ q ∈ b, q.act = .tick .reset 1 0) := by
  have he : e ∈ S.sub r := by rw [hl]; simp
  cases reach_life h hx with
  | before hl' hi hp hr ha =>
    have h1 := not_begun_before hl' hi hr e he
    refine ⟨fun k t u hact => .inr ?_, fun ev hact => by rw [hact] at h1; exact absurd h1.2.1 (by simp [Act.isFin])⟩
    have h2 := (run_ends h hx he).1 k t u hact (by intro hk; subst hk; rw [hact] at h1; exact absurd h1.2.2.1 (by simp [Act.isFrame]))
    rw [h2, ite_eq_right]
    intro hk; subst hk
    rcases h1.2.2.2.2 _ t u hact with ⟨h3, -⟩ | ⟨h3, -⟩ <;> cases h3
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have key : ((∃ q ∈ a, q.act = .begin (startEv x)) ∨ ∀ k t u, e.act = .tick k t u → t = 1 - tgt x) := by
      have h1 : (ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini) ++ (⟨r, tm.start, k, .begin (startEv x)⟩ : Ent F) :: (ents r tm.start k K ++ fr ++ E ++ rs) = a ++ e :: b := by
        rw [← hl, hl']; simp [ents]
      rcases split_mem h1 with h2 | h2 | h2
      · right
        intro k t u hact
        rcases List.mem_append.mp h2 with h3 | h3
        · have := (mem_ents h3).2.2.2; simp [hact] at this
        · have h4 := (ini_acts hi h3).1
          rw [(run_ends h hx he).1 k t u hact (by intro hk; subst hk; simp [hact] at h4), ite_eq_right]
          intro hk; subst hk; simp [hact] at h4
      · right; intro k t u hact; rw [h2] at hact; cases hact
      · exact .inl ⟨_, h2, rfl⟩
    refine ⟨fun k t u hact => key.imp id (fun h1 => h1 k t u hact), fun ev hact => ?_⟩
    have hef : e.act.isFin = true := by rw [hact]; rfl
    have nA : ∀ q ∈ ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ ents r tm.start k (.begin (startEv x) :: K) ++ fr,
        q.act.isFin = false := by
      intro q hq
      simp only [List.mem_append] at hq
      rcases hq with ((h1 | h1) | h1) | h1
      · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this; rw [this]; rfl
      · rcases (ini_acts hi h1).1 with h2 | h2 <;> rw [h2] <;> rfl
      · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
        · rw [h2]; rfl
        · rcases K_acts hK h2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> rw [h3] <;> rfl
      · rw [(hf.2 q h1).2.2]; rfl
    have nB : ∀ q ∈ rs, q.act.isFin = false := by intro q hq; rw [hr q hq]; rfl
    have hbeg : ∃ q ∈ ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ ents r tm.start k (.begin (startEv x) :: K) ++ fr,
        q.act = .begin (startEv x) := ⟨⟨r, tm.start, k, .begin (startEv x)⟩, by simp [ents], rfl⟩
    generalize ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ ents r tm.start k (.begin (startEv x) :: K) ++ fr = A at nA hl' hbeg
    rcases hE with ⟨hE, -⟩ | ⟨T, k', b', hE, -⟩
    · exfalso
      rw [hl', hE] at he
      simp only [List.append_nil, List.mem_append] at he
      rcases he with h1 | h1
      · rw [nA e h1] at hef; cases hef
      · rw [nB e h1] at hef; cases hef
    · cases b' with
      | false =>
        exfalso
        rw [hl', hE] at he
        simp only [List.mem_append] at he
        rcases he with (h1 | h1) | h1
        · rw [nA e h1] at hef; cases hef
        · rcases mem_finActs (mem_ents h1).2.2.2 with h2 | ⟨-, h2⟩
          · rw [h2] at hef; cases hef
          · cases h2
        · rw [nB e h1] at hef; cases hef
      | true =>
        have hfa : finActs C x true = (if (C.cfg x.cfg).tick then [.tick .final (tgt x) (1 - tgt x)] else []) ++ [.finish (endEv x)] := by
          unfold finActs; simp
        have h1 : (A ++ ents r T k' (if (C.cfg x.cfg).tick then [.tick .final (tgt x) (1 - tgt x)] else [])) ++
            (⟨r, T, k', .finish (endEv x)⟩ : Ent F) :: rs = a ++ e :: b := by
          rw [← hl, hl', hE, hfa, ents_append]; simp [ents]
        have nA' : ∀ q ∈ A ++ ents r T k' (if (C.cfg x.cfg).tick then [.tick .final (tgt x) (1 - tgt x)] else []),
            q.act.isFin = false := by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact nA q hq
          · have := (mem_ents hq).2.2.2
            split at this
            · simp only [List.mem_singleton] at this; rw [this]; rfl
            · cases this
        obtain ⟨e1, e2, e3⟩ := split_uniq (p := fun q => q.act.isFin) hef nA' nB h1
        rw [e2] at hact; cases hact
        obtain ⟨q, hq, hq'⟩ := hbeg
        refine ⟨rfl, ⟨q, by rw [e1]; exact List.mem_append_left _ hq, hq'⟩, fun ht => ⟨A, ?_⟩, by rw [e1]; exact nA', by rw [e3]; exact hr⟩
        rw [e1, ite_eq_left ht, e2]; rfl

/-- **The final call of `tick`** (transition.run.tick), for every way in which a run finishes, also for one of
    duration 0 and for one that has been deactivated: the log of a run with a `tick` has no call by FinishRun
    before it has finished, and exactly one afterwards, with the target (1 for an intro or an animation, 0 for an outro) and 1 minus
    it, after the start event; only the end event and the calls of ResetRun follow it. -/
theorem run_final {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    (ht : (C.cfg x.cfg).tick = true) :
    (x.phase ≠ .fin → ∀ e ∈ S.sub r, ∀ t u, e.act ≠ .tick .final t u) ∧
    (x.phase = .fin → ∃ a e b, S.sub r = a ++ e :: b ∧ e.act = .tick .final (tgt x) (1 - tgt x) ∧
      (∃ q ∈ a, q.act = .begin (startEv x)) ∧ (∀ q ∈ a, (∀ ev, q.act ≠ .finish ev) ∧ ∀ t u, q.act ≠ .tick .final t u) ∧
      ∀ q ∈ b, q.act = .finish (endEv x) ∨ q.act = .tick .reset 1 0) := by
  cases reach_life h hx with
  | before hl' hi hp hr ha =>
    refine ⟨fun _ e he t u hact => ?_, fun h1 => by rw [hp] at h1; cases h1⟩
    rcases (not_begun_before hl' hi hr e he).2.2.2.2 _ t u hact with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have nA : ∀ q ∈ ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ ents r tm.start k (.begin (startEv x) :: K) ++ fr,
        (∀ ev, q.act ≠ .finish ev) ∧ ∀ t u, q.act ≠ .tick .final t u := by
      intro q hq
      simp only [List.mem_append] at hq
      rcases hq with ((h1 | h1) | h1) | h1
      · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this; simp [this]
      · rcases (ini_acts hi h1).1 with h2 | h2 <;> simp [h2]
      · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
        · simp [h2]
        · rcases K_acts hK h2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> simp [h3]
      · simp [(hf.2 q h1).2.2]
    rcases hE with ⟨hE, hp, -⟩ | ⟨T, k', b', hE, hp, -⟩
    · refine ⟨fun _ e he t u hact => ?_, fun h1 => by rw [hp] at h1; cases h1⟩
      rw [hl', hE, List.append_nil] at he
      rcases List.mem_append.mp he with h1 | h1
      · exact (nA e h1).2 t u hact
      · rw [hr e h1] at hact; cases hact
    · refine ⟨fun h1 => absurd hp h1, fun _ => ⟨_, ⟨r, T, k', .tick .final (tgt x) (1 - tgt x)⟩,
        ents r T k' (if b' then [.finish (endEv x)] else []) ++ rs, ?_, rfl, ?_, nA, fun q hq => ?_⟩⟩
      · rw [hl', hE, finActs, ite_eq_left ht]; simp [ents]
      · exact ⟨⟨r, tm.start, k, .begin (startEv x)⟩, by simp [ents], rfl⟩
      · rcases List.mem_append.mp hq with h1 | h1
        · left
          have := (mem_ents h1).2.2.2
          split at this
          · simpa using this
          · cases this
        · exact .inr (hr q h1)

/-! ## Runs without delay and duration -/

/-- **A run without delay and duration starts and finishes inside its request** (transition.run.zero): in every
    reachable state everything that the run did has the clock time and the step of its request, in this order: the
    start event, `css(0, 1)` for an outro with a `css` function and no call of `css` for an intro, the `tick` with
    the target, and the end event. The end event is missing only for a run whose configuration was deferred and which another run
    replaced before the microtask of the same flush (`b` false), and a deferred run that was aborted before
    it does nothing at all. The calls of ResetRun (`rs`) belong to a later intro. -/
theorem run_zero {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    (hd : (C.cfg x.cfg).delay = 0) (hu : (C.cfg x.cfg).duration = 0) :
    ∃ t0 k0 d rs, (∀ e ∈ rs, e.act = .tick .reset 1 0) ∧
      ((d = true ∧ x.aborted = true ∧ S.sub r = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ rs) ∨
       (x.phase = .fin ∧ ∃ b : Bool, (d = false → b = true) ∧ (x.active = true → b = true) ∧
         S.sub r = ents r t0 k0 ([.request x.el x.intro x.cfg d, .begin (startEv x)] ++
           (if (C.cfg x.cfg).css && !x.intro then [.css .still 0 1] else []) ++
           (if (C.cfg x.cfg).tick then [.tick .final (tgt x) (1 - tgt x)] else []) ++
           (if b then [.finish (endEv x)] else [])) ++ rs)) := by
  have him : (C.cfg x.cfg).immediate = true := by simp [Config.immediate, hd, hu]
  have ini0 : ∀ {ini : List (Ent F)} {t0 : F} {k0 : Nat}, (ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧ (C.cfg x.cfg).immediate = false)) → ini = [] := by
    intro ini t0 k0 hi
    rcases hi with hi | ⟨-, -, -, hi⟩
    · exact hi
    · rw [him] at hi; cases hi
  cases reach_life h hx with
  | @before t0 k0 d ini rs hl' hi hp hr ha =>
    rw [ini0 hi, List.append_nil] at hl'
    rcases (reach_ok h).1.im r x _ (by simp) hx him hp with ⟨t, ht, -⟩ | ⟨hab, e, he, hr', a, b, c, hact⟩
    · cases ht
    · refine ⟨t0, k0, d, rs, hr, .inl ⟨?_, hab, hl'⟩⟩
      have : e ∈ S.sub r := mem_sub.mpr ⟨he, hr'⟩
      rw [hl'] at this
      rcases List.mem_append.mp this with h1 | h1
      · have := (mem_ents h1).2.2.2; simp [hact] at this; exact this.2.2.2
      · have := hr e h1; simp [hact] at this
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have hd0 : tm.dur = 0 := by rw [hb.eq]; simp [startTiming, hu]; grind
    obtain ⟨e1, e2⟩ := hb.imm him
    rcases hE with ⟨-, -, h1⟩ | ⟨T, k', b, hE, hp, -, hac, hz⟩
    · exact absurd hd0 h1
    · obtain ⟨z1, z2, z3⟩ := hz hd0
      refine ⟨t0, k0, d, rs, hr, .inr ⟨hp, b, z3 him, hac, ?_⟩⟩
      rw [hl', ini0 hi, hf0 hd0, hK, ite_eq_left hd0, hE, z1, z2, e1, e2]
      simp only [ents_append, stillActs, finActs, ents, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
        List.cons_append, List.append_assoc]

/-- **RunTransition of a run without delay and duration starts and finishes it before it returns**
    (transition.run.zero, sec-runtransition step 5): for every state, what the request adds to the log of all runs
    is the request, the start event, `css(0, 1)` for an outro, the `tick` with the target and the end event of
    the new run, without anything in between; the clock and the microtask queue do not change. -/
theorem request_zero (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → q < S.u.runs.length) (hd : (C.cfg c).delay = 0) (hu : (C.cfg c).duration = 0) :
    let x : URun F := ⟨el, m, intro, c, cp, .wait S.u.now, true, false, false, pend⟩
    (runTransition C S el m c false intro cp pend).log = S.log ++ ents S.u.runs.length S.u.now S.step
      ([.request el intro c false, .begin (startEv x)] ++
        (if (C.cfg c).css && !intro then [.css .still 0 1] else []) ++
        (if (C.cfg c).tick then [.tick .final (tgt x) (1 - tgt x)] else []) ++ [.finish (endEv x)]) ∧
    (runTransition C S el m c false intro cp pend).tasks = S.tasks := by
  intro x
  have him : (C.cfg c).immediate = true := by simp [Config.immediate, hd, hu]
  have h0 : S.u.now + (C.cfg c).delay = S.u.now := by rw [hd]; grind
  have hrun : (pushRun C S el m c false intro cp pend).u.run? S.u.runs.length = some x := by
    unfold pushRun UState.run?
    dsimp only
    rw [h0]
    cases cp with
    | none => simp [x, deactCp]
    | some q =>
      have := hcp q rfl
      simp only [UState.setRun, deactCp, Bool.false_eq_true, ite_false]
      simp [x, Nat.ne_of_lt this]
  have hlog : (pushRun C S el m c false intro cp pend).log = S.log ++ ents S.u.runs.length S.u.now S.step [.request el intro c false] := rfl
  have hstep : (pushRun C S el m c false intro cp pend).step = S.step := rfl
  have hnow : (pushRun C S el m c false intro cp pend).u.now = S.u.now := by
    unfold pushRun; cases cp <;> rfl
  have htk : (pushRun C S el m c false intro cp pend).tasks = S.tasks := rfl
  unfold runTransition
  dsimp only
  generalize pushRun C S el m c false intro cp pend = S1 at hrun hlog hstep hnow htk
  have hdur : (timing C S1.u x).dur = 0 := by simp [timing, startTiming, x, hu]; grind
  simp only [Bool.false_eq_true, ite_false, launch, hrun]
  rw [ite_eq_left (show (C.cfg x.cfg).immediate = true from him)]
  simp only [startRun, hrun]
  rw [ite_eq_left hdur]
  refine ⟨?_, htk⟩
  change S1.log ++ ents S.u.runs.length S1.u.now S1.step _ = _
  rw [hlog, hstep, hnow, List.append_assoc, ← ents_append]
  simp [stillActs, finActs, x]

/-! ## The calls of `tick` on the animation frames -/

/-- What an animation frame adds to a run. -/
theorem frame_run {S : St F} (h : Reach C S) {T : F} (hT : S.u.now ≤ T) (r : Nat) :
    ∃ L, (frame C S T).sub r = S.sub r ++ L ∧ (∀ e ∈ L, e.time = T ∧ e.step = S.step + 1) ∧
      L.filter (fun e => e.act.isFrame) = ents r T (S.step + 1) (tickActs C T (frame C S T).u r) ∧
      (∀ x, S.u.run? r = some x → ∃ x', (frame C S T).u.run? r = some x' ∧ Idn x x' ∧
        (x.aborted = true → x'.phase = x.phase) ∧
        ((∀ a, x.phase ≠ .wait a) → x'.phase = x.phase ∨ x'.phase = .fin) ∧
        ((x.active = false ∨ x.aborted = true) → ∀ e ∈ L, e.act.isFin = false)) := by
  obtain ⟨S1, h1, e1, hd, a1, a2, a3, a4⟩ := frame_eq (reach_ok h).1 hT
  obtain ⟨L, l1, l2, l3⟩ := e1.lg
  have ht : ∀ e ∈ ents r T (S.step + 1) (tickActs C T S1.u r), e.act.isFrame = true ∧ e.act.isFin = false := by
    intro e he
    have := (mem_ents he).2.2.2
    unfold tickActs at this
    split at this
    · split at this
      · split at this
        · simp only [List.mem_singleton] at this; rw [this]; exact ⟨rfl, rfl⟩
        · cases this
      · cases this
    · cases this
  refine ⟨subL L r ++ ents r T (S.step + 1) (tickActs C T S1.u r), ?_, ?_, ?_, ?_⟩
  · change subL (frame C S T).log r = subL S.log r ++ _
    rw [a4, l1, subL_append, List.append_assoc]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨b1, b2, -⟩ := l2 e (List.mem_filter.mp he).1; exact ⟨b1, b2⟩
    · obtain ⟨-, b1, b2, -⟩ := mem_ents he; exact ⟨b1, b2⟩
  · rw [List.filter_append, a2]
    have h2 : (subL L r).filter (fun e => e.act.isFrame) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he; rw [(l2 e (List.mem_filter.mp he).1).2.2]; simp
    rw [h2, List.nil_append, List.filter_eq_self]
    intro e he; exact (ht e he).1
  · intro x hx
    obtain ⟨x', hx', hi, hp, hq⟩ := e1.rg r x hx
    refine ⟨x', by rw [a2]; exact hx', hi, hp, hq, fun hdead e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · obtain ⟨b1, b2⟩ := List.mem_filter.mp he
      exact l3 r x hx hdead e b1 (by simpa using b2)
    · exact (ht e he).2

/-- The start of a run that plays is not after the clock time. -/
theorem play_start {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {tm : Timing F}
    (hp : x.phase = .play tm) : tm.start ≤ S.u.now := by
  cases reach_life h hx with
  | before hl' hi hp' hr ha => rw [hp] at hp'; cases hp'
  | @after t0 k0 d ini rs tm' k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    rcases hE with ⟨-, h1, -⟩ | ⟨T, k', b, -, h1, -⟩ <;> rw [hp] at h1 <;> cases h1
    have : (⟨r, tm.start, k, .begin (startEv x)⟩ : Ent F) ∈ S.sub r := by rw [hl']; simp [ents]
    exact ((reach_ok h).1.tm _ (mem_sub.mp this).1).1

/-- **On each animation frame `tick` is called once for each run that plays, with the current progress**
    (transition.run.tick): the calls of `tick` of this kind that the frame at `T` adds to a run are exactly one, with the
    progress at `T` and 1 minus it, for a run with a `tick` that plays after the frame and is not
    aborted, and none for every other run. -/
theorem run_tick {S : St F} (h : Reach C S) {T : F} (hT : S.u.now ≤ T) {r : Nat} {x' : URun F}
    (hx' : (frame C S T).u.run? r = some x') :
    ∃ L, (frame C S T).sub r = S.sub r ++ L ∧ L.filter (fun e => e.act.isFrame) =
      match x'.phase with
      | .play tm => if x'.aborted = false ∧ (C.cfg x'.cfg).tick = true then
          [⟨r, T, S.step + 1, .tick .frame (tm.progress T) (1 - tm.progress T)⟩] else []
      | _ => [] := by
  obtain ⟨L, h1, -, h3, -⟩ := frame_run h hT r
  refine ⟨L, h1, h3.trans ?_⟩
  have hnow : (frame C S T).u.now = T := by
    obtain ⟨S1, -, e1, -, -, a2, -⟩ := frame_eq (reach_ok h).1 hT
    rw [a2]; exact e1.now
  have hst := fun tm hp => play_start (Reach.frame h T hT) hx' (tm := tm) hp
  rw [hnow] at hst
  unfold tickActs
  rw [hx']
  dsimp only
  cases hp : x'.phase with
  | wait a => rfl
  | fin => rfl
  | play tm =>
    dsimp only
    have : ¬ T < tm.start := by have := hst tm hp; grind
    cases x'.aborted <;> cases (C.cfg x'.cfg).tick <;> simp [this, ents]

/-- **When a run finishes, `tick` is called once more with the final progress** (transition.run.tick): a run with a
    `tick` that plays is, after an animation frame at `T`, aborted, or it still plays, with the same start and
    duration, and its time has not come, or its time has come and the frame called `tick` with the target (1 for an intro or an animation, 0 for
    an outro) and 1 minus it, once, and not on the frame itself. -/
theorem run_tick_end {S : St F} (h : Reach C S) {T : F} (hT : S.u.now ≤ T) {r : Nat} {x : URun F}
    (hx : S.u.run? r = some x) {tm : Timing F} (hp : x.phase = .play tm) (ht : (C.cfg x.cfg).tick = true) :
    ∃ x', (frame C S T).u.run? r = some x' ∧ (x'.aborted = true ∨ (x'.phase = .play tm ∧ T < tm.endsAt) ∨
      (x'.phase = .fin ∧ tm.endsAt ≤ T ∧ ∃ L, (frame C S T).sub r = S.sub r ++ L ∧
        L.filter (fun e => match e.act with | .tick _ _ _ => true | _ => false) =
          [⟨r, T, S.step + 1, .tick .final (tgt x) (1 - tgt x)⟩])) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := frame_run h hT r
  obtain ⟨x', hx', hi, -, hq, -⟩ := h4 x hx
  refine ⟨x', hx', ?_⟩
  rcases hq (by rw [hp]; intro a ha; cases ha) with hq | hq
  · cases hab' : x'.aborted with
    | true => exact .inl rfl
    | false =>
      have hpl := hq.trans hp
      have hr' := (reach_ok (Reach.frame h T hT)).2.1
      have hnow : (frame C S T).u.now = T := by
        obtain ⟨S1, -, e1, -, -, a2, -⟩ := frame_eq (reach_ok h).1 hT
        rw [a2]; exact e1.now
      rw [hnow] at hr'
      exact .inr (.inl ⟨hpl, (MotionU.Liveness.nextDue_none _ T hr' r x' hx' hab').2 tm hpl⟩)
  cases hab' : x'.aborted with
  | true => exact .inl rfl
  | false =>
  have hab : x.aborted = false := by
    cases ha : x.aborted
    · rfl
    · rw [hi.2.2.2.2.2.2 ha] at hab'; cases hab'
  refine .inr (.inr ⟨hq, ?_⟩)
  cases reach_life h hx with
  | before hl' hi' hp' hr ha => rw [hp] at hp'; cases hp'
  | @after t0 k0 d ini rs tm1 k K fr E hl' hi' hb hK hf hf0 hE hr ha =>
  have hrs : rs = [] := by
    cases rs with
    | nil => rfl
    | cons e l => rw [hab] at ha; exact absurd (ha (by simp)).1 (by simp)
  subst hrs
  rcases hE with ⟨hE, h5, hdur⟩ | ⟨T1, k1, b, -, h5, -⟩ <;> rw [hp] at h5 <;> cases h5
  subst hE
  cases reach_life (Reach.frame h T hT) hx' with
  | before hl2 hi2 hp2 hr2 ha2 => rw [hq] at hp2; cases hp2
  | @after t0' k0' d' ini' rs' tm' k' K' fr' E' hl2 hi2 hb2 hK2 hf2 hf02 hE2 hr2 ha2 =>
  have hrs : rs' = [] := by
    cases rs' with
    | nil => rfl
    | cons e l => rw [hab'] at ha2; exact absurd (ha2 (by simp)).1 (by simp)
  subst hrs
  rcases hE2 with ⟨-, h5, -⟩ | ⟨T1, k1, b, hE2, -, hend, -, -⟩
  · rw [hq] at h5; cases h5
  have hcfg : x'.cfg = x.cfg := hi.2.2.2.1
  have hcp : x'.cp = x.cp := hi.2.2.2.2.1
  have htg : tgt x' = tgt x := by unfold tgt; rw [hi.2.2.1]
  -- both states have the same StartRun
  have hstart : tm.start = tm'.start := by
    have hm : (⟨r, tm.start, k, .begin (startEv x)⟩ : Ent F) ∈ (frame C S T).sub r := by rw [h1, hl']; simp [ents]
    rw [hl2] at hm
    simp only [List.mem_append] at hm
    rcases hm with ((((h5 | h5) | h5) | h5) | h5) | h5
    · have := (mem_ents h5).2.2.2; simp at this
    · have := (ini_acts hi2 h5).1; simp at this
    · exact (mem_ents h5).2.1
    · have := (hf2.2 _ h5).2.2; simp at this
    · rw [hE2] at h5; have h6 := mem_finActs (mem_ents h5).2.2.2; simp at h6
    · cases h5
  have ht1 : tm.t1 = tm'.t1 := by
    cases hc : x.cp with
    | none => rw [hb.t1.1 hc, hb2.t1.1 (by rw [hcp]; exact hc), htg]
    | some c =>
      obtain ⟨w, hw, hwa, hwt⟩ := hb.t1.2 c hc
      obtain ⟨w', hw', -, hwt'⟩ := hb2.t1.2 c (by rw [hcp]; exact hc)
      obtain ⟨_, _, _, _, h6⟩ := frame_run h hT c
      obtain ⟨w2, hw2, hi6, hp6, -, -⟩ := h6 w hw
      have hw2' : (frame C S T).u.runs[c]? = some w2 := hw2
      rw [hw'] at hw2'; cases hw2'
      rw [hwt, hwt', ← hstart]
      unfold progR; rw [hp6 hwa, hi6.2.2.1]
  have htm : tm' = tm := by rw [hb2.eq, hb.eq, hcfg, htg, ← ht1, ← hstart]
  subst htm
  -- the call with the target is new
  have hfa : finActs C x' b = .tick .final (tgt x) (1 - tgt x) :: (if b then [.finish (endEv x')] else []) := by
    unfold finActs; rw [hcfg, ht, htg]; rfl
  have hS : ∀ e ∈ S.sub r, (∀ t u, e.act ≠ .tick .final t u) ∧ e.step ≤ S.step := by
    intro e he
    refine ⟨fun t u hact => ?_, ((reach_ok h).1.tm e (mem_sub.mp he).1).2⟩
    rw [hl'] at he
    simp only [List.mem_append] at he
    rcases he with ((((h5 | h5) | h5) | h5) | h5) | h5
    · have := (mem_ents h5).2.2.2; simp [hact] at this
    · have := (ini_acts hi' h5).1; simp [hact] at this
    · rcases List.mem_cons.mp (mem_ents h5).2.2.2 with h6 | h6
      · simp [hact] at h6
      · rcases K_acts hK h6 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> simp [hact] at h3
    · have := (hf.2 _ h5).2.2; simp [hact] at this
    · cases h5
    · cases h5
  have hk0 : k0' ≤ S.step := by
    have h5 := h1
    rw [hl', hl2] at h5
    simp only [ents, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      Ent.mk.injEq] at h5
    have h6 : (⟨r, t0, k0, .request x.el x.intro x.cfg d⟩ : Ent F) ∈ S.sub r := by rw [hl']; simp [ents]
    rw [h5.1.2.2.1]; exact (hS _ h6).2
  generalize hA : ents r t0' k0' [.request x'.el x'.intro x'.cfg d'] ++ ini' ++ ents r tm'.start k' (.begin (startEv x') :: K') ++ fr' = A at hl2
  have hsplit : S.sub r ++ L = A ++ (⟨r, T1, k1, .tick .final (tgt x) (1 - tgt x)⟩ : Ent F) ::
      ents r T1 k1 (if b then [.finish (endEv x')] else []) := by
    rw [← h1, hl2, hE2, hfa]; simp [ents]
  obtain ⟨M, hM, hAM⟩ := split_prefix hsplit (fun hh => (hS _ hh).1 _ _ rfl)
  have hT1 := h2 ⟨r, T1, k1, .tick .final (tgt x) (1 - tgt x)⟩ (by rw [hM]; simp)
  simp only at hT1
  obtain ⟨rfl, rfl⟩ := hT1
  refine ⟨hend, L, h1, ?_⟩
  have hM0 : M.filter (fun e => match e.act with | .tick _ _ _ => true | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have heL : e ∈ L := by rw [hM]; exact List.mem_append_left _ he
    have heA : e ∈ A := by rw [hAM]; exact List.mem_append_right _ he
    rw [← hA] at heA
    simp only [List.mem_append] at heA
    rcases heA with ((h5 | h5) | h5) | h5
    · have := (mem_ents h5).2.2.2; simp only [List.mem_singleton] at this; simp [this]
    · have h6 := (ini_acts hi2 h5).2.2.1
      have h7 := (h2 e heL).2
      omega
    · rcases List.mem_cons.mp (mem_ents h5).2.2.2 with h6 | h6
      · simp [h6]
      · rcases K_acts hK2 h6 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> simp [h3]
    · exfalso
      have h6 := (hf2.2 _ h5).2.2
      have h7 : e ∈ L.filter (fun e => e.act.isFrame) := List.mem_filter.mpr ⟨heL, by rw [h6]; rfl⟩
      rw [h3] at h7
      have h8 := (mem_ents h7).2.2.2
      unfold tickActs at h8
      rw [hx'] at h8; dsimp only at h8; rw [hq] at h8; cases h8
  rw [hM, List.filter_append, hM0, List.nil_append]
  cases b <;> simp [ents]

/-! ## Aborted and deactivated runs -/

/-- `S'` is reached from `S` by flushes and animation frames. -/
inductive Later (C : Ctx F) (S : St F) : St F → Prop where
  | refl : Later C S S
  | flush {S' : St F} (h : Later C S S') (writes : List (Nat × Val)) : Later C S (flush C S' writes)
  | frame {S' : St F} (h : Later C S S') (T : F) (hT : S'.u.now ≤ T) : Later C S (frame C S' T)

/-- What the log of a run gets later: a run that is aborted or deactivated stays so and does not call
    [[OnFinish]]. -/
theorem later_run {S S' : St F} (h : Reach C S) (hl : Later C S S') : Reach C S' ∧
    ∀ (r : Nat) (x : URun F), S.u.run? r = some x → ∃ x', S'.u.run? r = some x' ∧ Idn x x' ∧
      ∃ L, S'.sub r = S.sub r ++ L ∧ ((x.active = false ∨ x.aborted = true) → ∀ e ∈ L, e.act.isFin = false) := by
  have mono : ∀ {x x' : URun F}, Idn x x' → (x.active = false ∨ x.aborted = true) → (x'.active = false ∨ x'.aborted = true) := by
    intro x x' hi hd
    rcases hd with hd | hd
    · left; cases ha : x'.active
      · rfl
      · rw [hi.2.2.2.2.2.1 ha] at hd; cases hd
    · exact .inr (hi.2.2.2.2.2.2 hd)
  induction hl with
  | refl => exact ⟨h, fun r x hx => ⟨x, hx, .refl x, [], by simp, by simp⟩⟩
  | @flush S' hl writes ih =>
    obtain ⟨h', ih⟩ := ih
    refine ⟨.flush h' writes, fun r x hx => ?_⟩
    obtain ⟨x', hx', hi, L, l1, l2⟩ := ih r x hx
    obtain ⟨-, -, -, e⟩ := flush_ok (reach_ok h').1 (reach_ok h').2.1 (reach_ok h').2.2 writes
    obtain ⟨x2, hx2, hi2, -⟩ := e.rg r x' hx'
    obtain ⟨L2, m1, -, m3⟩ := e.lg
    refine ⟨x2, hx2, hi.trans hi2, L ++ subL L2 r, ?_, fun hd e' he' => ?_⟩
    · change subL (flush C S' writes).log r = _
      rw [m1, subL_append, ← List.append_assoc, ← l1]; rfl
    · rcases List.mem_append.mp he' with he' | he'
      · exact l2 hd e' he'
      · obtain ⟨b1, b2⟩ := List.mem_filter.mp he'
        exact m3 r x' hx' (mono hi hd) e' b1 (by simpa using b2)
  | @frame S' hl T hT ih =>
    obtain ⟨h', ih⟩ := ih
    refine ⟨.frame h' T hT, fun r x hx => ?_⟩
    obtain ⟨x', hx', hi, L, l1, l2⟩ := ih r x hx
    obtain ⟨L2, m1, -, -, m4⟩ := frame_run h' hT r
    obtain ⟨x2, hx2, hi2, -, -, m5⟩ := m4 x' hx'
    refine ⟨x2, hx2, hi.trans hi2, L ++ L2, by rw [m1, l1, List.append_assoc], fun hd e' he' => ?_⟩
    rcases List.mem_append.mp he' with he' | he'
    · exact l2 hd e' he'
    · exact m5 (mono hi hd) e' he'

theorem finish_isFin {e : Ent F} (h : e.act.isFin = false) (ev : Option EvName) : e.act ≠ .finish ev := by
  intro h1; rw [h1] at h; cases h

/-- **A run that is aborted or deactivated does not dispatch its end event** (transition.events.deactivated),
    whatever flushes and animation frames follow: the log of the run gets no more call of [[OnFinish]]. When it was
    aborted before it finished, there is none in its log at all. -/
theorem deactivated_no_end {S S' : St F} (h : Reach C S) (hl : Later C S S') {r : Nat} {x : URun F}
    (hx : S.u.run? r = some x) (hd : x.active = false ∨ x.aborted = true) :
    (∃ L, S'.sub r = S.sub r ++ L ∧ ∀ e ∈ L, ∀ ev, e.act ≠ .finish ev) ∧
    (x.phase ≠ .fin → ∀ e ∈ S'.sub r, ∀ ev, e.act ≠ .finish ev) := by
  obtain ⟨-, h1⟩ := later_run h hl
  obtain ⟨x', hx', hi, L, l1, l2⟩ := h1 r x hx
  refine ⟨⟨L, l1, fun e he => finish_isFin (l2 hd e he)⟩, fun hp e he => ?_⟩
  rw [l1] at he
  rcases List.mem_append.mp he with he | he
  · apply finish_isFin
    cases reach_life h hx with
    | before hl' hi hp hr ha => exact (not_begun_before hl' hi hr e he).2.1
    | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
      rcases hE with ⟨hE, -⟩ | ⟨T, k', b, -, hp', -⟩
      · rw [hl', hE] at he
        simp only [List.mem_append] at he
        rcases he with ((((h5 | h5) | h5) | h5) | h5) | h5
        · have := (mem_ents h5).2.2.2; simp only [List.mem_singleton] at this; rw [this]; rfl
        · rcases (ini_acts hi h5).1 with h6 | h6 <;> rw [h6] <;> rfl
        · rcases List.mem_cons.mp (mem_ents h5).2.2.2 with h6 | h6
          · rw [h6]; rfl
          · rcases K_acts hK h6 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> rw [h3] <;> rfl
        · rw [(hf.2 _ h5).2.2]; rfl
        · cases h5
        · rw [hr e h5]; rfl
      · exact absurd hp' hp
  · exact finish_isFin (l2 hd e he)

/-- **A run that another run of the opposite direction replaces does not dispatch its end event**
    (transition.events.deactivated): when run `r` was requested with the counterpart `c` (sec-runtransition step 3), `c` is
    a run of the same element and transition with the other direction, and after the request of `r` the log has no
    call of its [[OnFinish]]: no `introend` when `r` is an outro, no `outroend` when it is an intro.
    The exception is a request with a deferred configuration (step 2.b): DeactivateRun is then performed in the
    microtask that calls the configuration. An end event of `c` after the request then has the time and the step of the request, that is,
    `c` finished in an earlier microtask of the same flush (a deferred run without delay and duration that the same flush
    requested), or `r` was aborted before its configuration was called and never replaced `c`. -/
theorem reversed_no_end {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {c : Nat}
    (hc : x.cp = some c) :
    ∃ w, S.u.run? c = some w ∧ w.el = x.el ∧ w.mgr = x.mgr ∧ w.intro = !x.intro ∧
      endEv w = some (if x.intro then .outroend else .introend) ∧
      (w.active = false ∨ (x.aborted = true ∧ ∃ a, x.phase = .wait a)) ∧
      ∃ l1 q l2, S.log = l1 ++ q :: l2 ∧ q.run = r ∧ q.act.isReq = true ∧
        ∀ e ∈ l2, e.run = c → ∀ ev, e.act = .finish ev → (∃ el intro cfg, q.act = .request el intro cfg true) ∧
          ((e.time = q.time ∧ e.step = q.step) ∨ (x.aborted = true ∧ ∃ a, x.phase = .wait a)) := by
  obtain ⟨-, w, hw, a1, a2, a3, a4, a5⟩ := (reach_ok h).1.cp r x c hx hc
  obtain ⟨l1, q, l2, b1, b2, b3, b4⟩ := (reach_ok h).1.nf r x c hx hc
  refine ⟨w, hw, a1, a2, a4, ?_, ?_, l1, q, l2, b1, b2, b3, fun e he hr ev hact => b4 e he hr (by rw [hact]; rfl)⟩
  · unfold endEv
    rw [a2, ite_eq_left a3, a4]
    cases x.intro <;> rfl
  · rcases a5 with a5 | ⟨g1, -, g3 | ⟨-, g3 | g3⟩⟩
    · exact .inl a5
    · exact .inr ⟨g3, g1⟩
    · cases g3
    · cases g3

/-- The same for a request with a configuration that is not deferred: no end event of the counterpart follows it. -/
theorem reversed_no_end_plain {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {c : Nat}
    (hc : x.cp = some c) {q : Ent F} (hq : q ∈ S.sub r) {el cfg : Nat} {intro : Bool} (ha : q.act = .request el intro cfg false) :
    ∃ l1 l2, S.log = l1 ++ q :: l2 ∧ ∀ e ∈ l2, e.run = c → ∀ ev, e.act ≠ .finish ev := by
  obtain ⟨w, -, -, -, -, -, -, l1, q', l2, b1, b2, b3, b4⟩ := reversed_no_end h hx hc
  have : q' = q := ((reach_ok h).1.sh r x hx).req_unique (mem_sub.mpr ⟨by rw [b1]; simp, b2⟩) hq b3 (by rw [ha]; rfl)
  subst this
  refine ⟨l1, l2, b1, fun e he hr ev hact => ?_⟩
  obtain ⟨⟨_, _, _, h1⟩, -⟩ := b4 e he hr ev hact
  rw [ha] at h1; cases h1

theorem runTransition_cp (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (i : Nat) (pend : Option Nat)
    (hi : i < S.u.runs.length) :
    ∃ w, (runTransition C S el m c d intro (some i) pend).u.runs[S.u.runs.length]? = some w ∧ w.cp = some i ∧ w.intro = intro := by
  have h1 : ∃ w, (pushRun C S el m c d intro (some i) pend).u.runs[S.u.runs.length]? = some w ∧ w.cp = some i ∧ w.intro = intro := by
    refine ⟨⟨el, m, intro, c, some i, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩, ?_, rfl, rfl⟩
    unfold pushRun
    cases d <;> simp [UState.setRun, deactCp, Nat.ne_of_lt hi]
  unfold runTransition
  dsimp only
  generalize pushRun C S el m c d intro (some i) pend = S1 at h1
  split
  · exact h1
  · unfold launch startRun
    obtain ⟨w, hw, a, b⟩ := h1
    simp only [UState.run?, hw]
    split
    · obtain ⟨w', hw', hid, -⟩ := (q_startRun C S1.u S.u.runs.length hw (by rw [a]; intro h; cases h; exact Nat.lt_irrefl _ hi)).1.fwd hw
      exact ⟨w', hw', by rw [hid.2.2.2.2.1, a], by rw [hid.2.2.1, b]⟩
    · exact ⟨w, hw, a, b⟩

/-- **A reversal requests a run with a counterpart** (sec-transitionout, sec-transitionin): when an element
    whose `transition:` has an intro `i` that has not finished is removed, TransitionOut requests an outro with the
    counterpart `i`, and TransitionIn an intro with the counterpart `i` for an outro `i`; `reversed_no_end` is then about
    `i`. The hypothesis on `failed` says that the transition function did not throw. -/
theorem reversal_counterpart (S : St F) {m : Nat} {x : UMgr} (hx : S.u.mgr? m = some x) (hf : S.u.failed = false)
    {i : Nat} (hi : i < S.u.runs.length) (ho : x.dir.isOut = true) :
    (∀ p, x.introRun = some i → (transitionOut C p S m).u.failed = false →
      ∃ w, (transitionOut C p S m).u.run? S.u.runs.length = some w ∧ w.cp = some i ∧ w.intro = false) ∧
    (x.dir.isIn = true → x.outroRun = some i → (transitionIn C S m).u.failed = false →
      ∃ w, (transitionIn C S m).u.run? S.u.runs.length = some w ∧ w.cp = some i ∧ w.intro = true) := by
  constructor
  · intro p h1 h2
    unfold transitionOut at h2 ⊢
    rw [ite_eq_right (by simp [hf])] at h2 ⊢
    simp only [hx, ho, Bool.false_eq_true, ite_false, Bool.not_true] at h2 ⊢
    have hr : (MotionU.getConfig C.u { S.u with inert := x.el :: S.u.inert.filter (· != x.el) } m).1.runs = S.u.runs :=
      MotionU.Rows091321.getConfig_runs _ m
    split
    · rename_i hn; rw [hn] at h2; simp at h2
    · rename_i cd _
      have := runTransition_cp (C := C) { S with u := (MotionU.getConfig C.u { S.u with inert := x.el :: S.u.inert.filter (· != x.el) } m).1 }
        x.el (some m) cd.1 cd.2 false i (some p) (by rw [hr]; exact hi)
      rw [h1]
      simp only [hr] at this
      exact this
  · intro hin h1 h2
    unfold transitionIn at h2 ⊢
    rw [ite_eq_right (by simp [hf])] at h2 ⊢
    simp only [hx, ho, hin, Bool.false_eq_true, ite_false, Bool.not_true] at h2 ⊢
    have hr : (MotionU.getConfig C.u { S.u with inert := S.u.inert.filter (· != x.el) } m).1.runs = S.u.runs :=
      MotionU.Rows091321.getConfig_runs _ m
    split
    · rename_i hn; rw [hn] at h2; simp at h2
    · rename_i cd _
      have := runTransition_cp (C := C) { S with u := (MotionU.getConfig C.u { S.u with inert := S.u.inert.filter (· != x.el) } m).1 }
        x.el (some m) cd.1 cd.2 true i none (by rw [hr]; exact hi)
      rw [h1]
      simp only [hr] at this
      exact this

end SvelteRender.Pkg13Transitions05
