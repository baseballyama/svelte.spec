/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: the requirements on the evaluation of
  transition directives and on transition events, for every template, all directives and handlers, and
  every state that `mount` and operations reach (`Reach`): transition.params.bind-this,
  transition.fn.untracked, transition.fn.error, transition.events, transition.events.handlers.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Events

namespace SvelteRender.Pkg13Transitions04

open SvelteRender.BindEvents (Lis Call)

variable {C : Ctx} {S : St}

/-! ## The history determines the variables and the listeners -/

theorem ScOK.at {c : Sc} {h1 h2 : List Ev} {e : Ev} (h : ScOK S c (h1 ++ e :: h2)) :
    EvSc S (h1.foldl Sc.step c) e := by
  induction h1 generalizing c with
  | nil => exact h.1
  | cons a h1 ih => exact ih h.2

theorem ScOK.init {c : Sc} {h1 h2 : List Ev} (h : ScOK S c (h1 ++ h2)) : ScOK S c h1 := by
  induction h1 generalizing c with
  | nil => trivial
  | cons a h1 ih => exact ⟨h.1, ih h.2⟩

theorem lookup_filter {b b' : Nat} (l : List (Nat × Nat)) (h : b ≠ b') :
    (l.filter (·.1 != b')).lookup b = l.lookup b := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, c⟩ := p
    rw [List.filter_cons]
    by_cases e : a = b'
    · subst e
      have : (b == a) = false := by simpa using h
      simp [List.lookup_cons, ih, this]
    · simp only [bne_iff_ne, ne_eq, e, not_false_eq_true, ite_true, List.lookup_cons, ih]

theorem lookup_filter_self {b : Nat} (l : List (Nat × Nat)) : (l.filter (·.1 != b)).lookup b = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  have := (List.mem_filter.mp hp).2
  simp only [bne_iff_ne, ne_eq] at this
  simpa using fun e => this e.symm

/-- A variable has a value only when that was assigned. -/
theorem bound_of_lookup {b j : Nat} : ∀ {n : Nat} {t : List Ev}, t.length = n →
    (t.foldl Sc.step {}).binds.lookup b = some j → .bound b j ∈ t
  | 0, t, hn, h => by
    rw [List.length_eq_zero_iff.mp hn] at h; simp at h
  | n + 1, t, hn, h => by
    obtain ⟨u, e, rfl⟩ := (List.eq_nil_or_concat t).resolve_left (by rintro rfl; simp at hn)
    rw [List.concat_eq_append] at h hn ⊢
    rw [List.foldl_append] at h
    have ih := @bound_of_lookup b j n u (by simpa using hn)
    simp only [List.foldl_cons, List.foldl_nil] at h
    rw [List.mem_append]
    cases e with
    | bound b' i =>
      simp only [Sc.step, List.lookup_cons] at h
      by_cases k : b = b'
      · subst k; simp at h; subst h; simp
      · rw [show (b == b') = false by simpa using k] at h
        exact .inl (ih (by rwa [lookup_filter _ k] at h))
    | unbound b' i =>
      simp only [Sc.step] at h
      by_cases k : b = b'
      · subst k; rw [lookup_filter_self] at h; cases h
      · exact .inl (ih (by rwa [lookup_filter _ k] at h))
    | _ => exact .inl (ih h)

/-- The value of a variable that only the element `i` is assigned to, before its teardown. -/
theorem lookup_bound {b i : Nat} : ∀ {n : Nat} {t : List Ev}, t.length = n → ScOK S {} t →
    .bound b i ∈ t → .unbound b i ∉ t → (∀ j, .bound b j ∈ t → j = i) →
    (t.foldl Sc.step {}).binds.lookup b = some i
  | 0, t, hn, _, h, _, _ => by rw [List.length_eq_zero_iff.mp hn] at h; simp at h
  | n + 1, t, hn, k, h, hu, ho => by
    obtain ⟨u, e, rfl⟩ := (List.eq_nil_or_concat t).resolve_left (by rintro rfl; simp at hn)
    rw [List.concat_eq_append] at *
    have ih := @lookup_bound b i n u (by simpa using hn) k.init
    have ih' : .bound b i ∈ u → (u.foldl Sc.step {}).binds.lookup b = some i := fun m =>
      ih m (fun x => hu (List.mem_append_left _ x)) fun j hj => ho j (List.mem_append_left _ hj)
    have last := k.at
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have back : e ≠ .bound b i → .bound b i ∈ u := fun ne =>
      (List.mem_append.mp h).elim id fun x => absurd (List.mem_singleton.mp x).symm ne
    cases e with
    | bound b' j =>
      by_cases c : b = b'
      · subst c
        have := ho j (by simp)
        subst this; simp [Sc.step]
      · simp only [Sc.step, List.lookup_cons]
        rw [show (b == b') = false by simpa using c]
        rw [lookup_filter _ c]
        exact ih' (back (by simp; exact fun x => absurd x.symm c))
    | unbound b' j =>
      by_cases c : b = b'
      · subst c
        have := ho j (List.mem_append_left _ (bound_of_lookup rfl last))
        subst this; exact absurd (by simp) hu
      · simp only [Sc.step]
        rw [lookup_filter _ c]
        exact ih' (back (by simp))
    | _ => exact ih' (back (by simp))

theorem mem_lis {x : Nat} {l : Lis HD} : ∀ (t : List Ev) (c : Sc),
    (x, l) ∈ (t.foldl Sc.step c).lis ↔ (x, l) ∈ c.lis ∨ .added x l ∈ t
  | [], c => by simp
  | e :: t, c => by
    rw [List.foldl_cons, mem_lis t]
    cases e <;> simp [Sc.step, or_assoc]

theorem mem_lisOf {ls : List (Nat × Lis HD)} {x : Nat} {l : Lis HD} : l ∈ lisOf ls x ↔ (x, l) ∈ ls := by
  simp only [lisOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨y, l'⟩, h, e⟩
    dsimp only at e
    split at e
    · rename_i k; subst k; cases e; exact h
    · cases e
  · intro h; exact ⟨_, h, by simp⟩

/-! ## transition.params.bind-this -/

/-- **The element is assigned first** (transition.params.bind-this): whenever GetTransitionConfiguration
    starts for an element, `b` is the variable of the `bind:this` of that element, the element was
    assigned to it before, and the teardown of that `bind:this` has not happened. This holds for the first
    intro and for every later evaluation. -/
theorem bind_this_first (h : Reach C S) {h1 h2 : List Ev} {w : Who} {m i : Nat} {b : Option Nat}
    {intro : Bool} (e : S.hist = h1 ++ .call w m i b intro :: h2) :
    (∃ x, S.els[i]? = some x ∧ b = x.d.bind) ∧
      ∀ n, b = some n → .bound n i ∈ h1 ∧ .unbound n i ∉ h1 := by
  obtain ⟨_, x, _, _, a, b'⟩ := h.inv.1.ok (.call w m i b intro) (e ▸ by simp)
  exact ⟨⟨x, a, b'⟩, h.inv.2.g.call _ _ _ _ _ _ _ e⟩

/-- **The code of the directive reads the element** (transition.params.bind-this): the function
    reference (`p` = 0), the parameters expression (`p` = 1) and the transition function (`p` = 2) of a
    directive of the element `i` that read the variable of the `bind:this` of `i` get `i`, when no other
    element was assigned to that variable. -/
theorem bind_this_read (h : Reach C S) {h1 h2 : List Ev} {m i p n : Nat} {x : ElI} {rx ax : Option Rx}
    {u : Bool} {v : Option Nat} (hx : S.els[i]? = some x) (hb : x.d.bind = some n)
    (e : S.hist = h1 ++ .code (.trans m i p) rx ax u (.bread n v) :: h2)
    (only : ∀ j, .bound n j ∈ h1 → j = i) : v = some i := by
  obtain ⟨gi, si⟩ := h.inv
  obtain ⟨h0, w, b, intro, h3, e1, h3'⟩ := si.g.code _ _ _ _ _ _ _ _ _ e
  have e' : S.hist = h0 ++ .call w m i b intro :: (h3 ++ .code (.trans m i p) rx ax u (.bread n v) :: h2) := by
    rw [e, e1]; simp
  obtain ⟨⟨x', a, b'⟩, f⟩ := bind_this_first h e'
  rw [hx] at a; cases a
  obtain ⟨f1, f2⟩ := f n (b'.trans hb)
  have k := gi.scok
  rw [e] at k
  have hv : v = (h1.foldl Sc.step {}).binds.lookup n := k.at
  rw [hv]
  refine lookup_bound rfl k.init (by rw [e1]; simp [f1]) ?_ only
  rw [e1]
  simp only [List.mem_append, List.mem_cons, not_or]
  refine ⟨f2, by simp, fun hu => ?_⟩
  obtain ⟨_, _, _, _, _, k⟩ := h3' _ hu
  cases k

/-! ## transition.fn.untracked -/

/-- **No active reaction, no active effect** (transition.fn.untracked): so every action of the function
    reference, the parameters expression and the transition function runs, and `$effect.tracking()`
    returns false in them and `$effect` throws. -/
theorem directive_untracked (h : Reach C S) {m i p : Nat} {rx ax : Option Rx} {u : Bool} {o : Obs}
    (e : .code (.trans m i p) rx ax u o ∈ S.hist) :
    rx = none ∧ ax = none ∧ ∀ t, o = .track t ∨ o = .owner t → t = false := h.inv.1.ok _ e

theorem runCode_quiet (site : Site) : ∀ (c : Code) {S : St}, S.rx = none →
    (runCode C site c S).deps = S.deps ∧ (runCode C site c S).dirty = S.dirty ∧ (runCode C site c S).rx = none
  | [], _, h => ⟨rfl, rfl, h⟩
  | a :: c, S, h => by
    have h1 : (act C site S a).deps = S.deps ∧ (act C site S a).dirty = S.dirty ∧ (act C site S a).rx = none := by
      cases a
      · exact ⟨by simp [act, emit, addDep, h], rfl, h⟩
      · exact ⟨rfl, rfl, h⟩
      · exact ⟨rfl, rfl, h⟩
      · exact ⟨rfl, rfl, h⟩
    obtain ⟨a1, a2, a3⟩ := runCode_quiet site c h1.2.2
    exact ⟨a1.trans h1.1, a2.trans h1.2.1, a3⟩

theorem evalDir_quiet (m i : Nat) (d : Dir) {S : St} (h : S.rx = none) :
    (evalDir C m i d S).1.deps = S.deps ∧ (evalDir C m i d S).1.dirty = S.dirty := by
  obtain ⟨a1, a2, a3⟩ := runCode_quiet (C := C) (.trans m i 0) d.ref.code h
  unfold evalDir evalPart
  dsimp only
  split
  · exact ⟨a1, a2⟩
  cases d.params with
  | none =>
    dsimp only
    obtain ⟨b1, b2, _⟩ := runCode_quiet (C := C) (.trans m i 2) d.fn.code a3
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨b1.trans a1, b2.trans a2⟩
  | some p =>
    dsimp only
    obtain ⟨b1, b2, b3⟩ := runCode_quiet (C := C) (.trans m i 1) p.code a3
    split
    · exact ⟨b1.trans a1, b2.trans a2⟩
    · obtain ⟨c1, c2, _⟩ := runCode_quiet (C := C) (.trans m i 2) d.fn.code b3
      exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2)⟩

/-- **The evaluation adds no dependency** (transition.fn.untracked): whatever reaction and effect are
    active when GetTransitionConfiguration starts, no reaction gets a dependency. -/
theorem getConfig_quiet (w : Who) (intro : Bool) (m : Nat) (S : St) :
    (getConfig C w intro m S).1.deps = S.deps ∧ (getConfig C w intro m S).1.dirty = S.dirty := by
  unfold getConfig
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  rename_i y _ _ x _ _
  have k : (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1.deps = S.deps ∧
      (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1.dirty = S.dirty :=
    evalDir_quiet (C := C) m y.i y.d
      (S := { emit (.call w m y.i x.d.bind intro) S with rx := none, ax := none, unt := S.unt }) rfl
  dsimp only
  split
  · unfold raise
    split <;> exact k
  · exact k

/-- **Every dependency is a read by an effect's own code** (transition.fn.untracked), never one by the
    code of a directive. -/
theorem dependencies (h : Reach C S) {r : Rx} {s : Sig} (d : (r, s) ∈ S.deps) :
    ∃ e v, r = .eff e ∧ .code (.eff e) (some (.eff e)) (some (.eff e)) false (.read s v) ∈ S.hist :=
  h.inv.1.deps r s d

/-- What an operation adds: every effect that runs was dirty or is new. -/
def Runs (S S' : St) : Prop := S.effs.length ≤ S'.effs.length ∧
  (∀ e ∈ S'.dirty, e ∈ S.dirty ∨ S.effs.length ≤ e) ∧
  ∃ t, S'.hist = S.hist ++ t ∧ ∀ e, .run e ∈ t → e ∈ S.dirty ∨ S.effs.length ≤ e

theorem Le.runs {P : Ev → Prop} {S S' : St} (h : Le P S S') : Runs S S' := by
  obtain ⟨t, h1, _, _, _, _, _, h2⟩ := h.hist
  exact ⟨h.sta.len, h.dirty, t, h1, h2⟩

theorem Runs.trans {a b c : St} (h : Runs a b) (k : Runs b c) : Runs a c := by
  obtain ⟨h1, h2, t, h3, h4⟩ := h
  obtain ⟨k1, k2, u, k3, k4⟩ := k
  have back : ∀ e, e ∈ b.dirty ∨ b.effs.length ≤ e → e ∈ a.dirty ∨ a.effs.length ≤ e := fun e he =>
    he.elim (h2 e) fun x => .inr (Nat.le_trans h1 x)
  refine ⟨Nat.le_trans h1 k1, fun e he => back e (k2 e he), t ++ u, by rw [k3, h3, List.append_assoc], ?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (h4 e) fun x => back e (k4 e x)

theorem halt_runs (S : St) : Runs S (halt S) :=
  ⟨Nat.le_refl _, fun _ h => .inl h, [.uncaught], rfl, by simp⟩

/-- `failT` handles an exception with `fail` and destruction, or changes nothing. -/
theorem failT_runs (i : Nat) (t : Tree) : ∀ S : St, Runs S (failT i t S).1 := by
  induction t with
  | nil => exact fun S => (le_refl (P := Calm) S).runs
  | el j ms k r ihk ihr =>
    intro S; have h := ihk S
    unfold failT
    split
    · exact (le_refl (P := Calm) S).runs
    split
    · rename_i e; rw [e] at h; exact h.trans (ihr _)
    · rename_i e; rw [e] at h; exact h
  | blk _ _ _ _ k r ihk ihr | unit _ _ k r ihk ihr | comp _ k r ihk ihr =>
    intro S; have h := ihk S
    unfold failT
    split
    · rename_i e; rw [e] at h; exact h.trans (ihr _)
    · rename_i e; rw [e] at h; exact h
  | eff e c r ihr => exact ihr
  | bnd b able f k r ihk ihr =>
    intro S; have h := ihk S
    unfold failT
    split
    · rename_i e; rw [e] at h; exact h.trans (ihr _)
    · rename_i e; rw [e] at h
      split
      · exact (h.trans (fail_le b _).runs).trans (destroy_le _ _).runs
      · exact h
    · rename_i e; rw [e] at h; exact h

theorem runQ1_runs (S : St) (x : Q) : Runs S (runQ1 C S x) := by
  have stay : Runs S S := (le_refl (P := Calm) S).runs
  cases x with
  | bind b i =>
    unfold runQ1; dsimp only
    split
    · exact (le_emit (P := Calm) (S := S) (e := .bound b i) trivial trivial (fun _ => trivial) (by simp)).runs
    · exact stay
  | attach i =>
    unfold runQ1; dsimp only
    split
    · split
      · exact (le_foldl (P := Calm) (f := fun S (n : String × Bool × HD) =>
          emit (.added (nodeOf i) (.native n.1 n.2.1 n.2.2)) S)
          (fun S n => le_emit trivial trivial (fun _ => trivial) (by simp)) _ S).runs
      · exact stay
    · exact stay
  | user e c =>
    unfold runQ1; dsimp only
    split
    · rename_i d
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at d
      exact (runEff_le C c (.inl d.2)).runs
    · exact stay
  | intro m i =>
    unfold runQ1; dsimp only
    split
    rotate_left
    · exact stay
    have l : Le NoUnbind S (inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S).1 :=
      inCtx_le (transitionIn_le C _ _ _)
    generalize inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S = K at l
    split
    rotate_left
    · exact l.runs
    have f := failT_runs i K.1.tree K.1
    split
    · rename_i e; rw [e] at f; exact l.runs.trans f
    · rename_i e; rw [e] at f; exact (l.runs.trans f).trans (halt_runs _)

theorem runQ_runs : ∀ (q : List Q) (S : St), Runs S (runQ C q S)
  | [], S => (le_refl (P := Calm) S).runs
  | x :: q, S => by
    unfold runQ
    split
    · exact (le_refl (P := Calm) S).runs
    · exact (runQ1_runs S x).trans (runQ_runs q _)

/-- **Only an effect that read a changed signal itself runs again** (transition.fn.untracked): when a
    flush runs an effect, the effect is new, or was waiting to run before the writes, or has read, in its
    own code, a signal whose value the writes `ws` change. A signal that only the code of
    directives reads makes nothing run. -/
theorem flush_runs (h : Reach C S) (ws : List (Nat × Val)) :
    ∃ t, (step C S (.flush ws)).hist = S.hist ++ t ∧ ∀ e, .run e ∈ t →
      S.effs.length ≤ e ∨ e ∈ S.dirty ∨ ∃ s v,
        .code (.eff e) (some (.eff e)) (some (.eff e)) false (.read s v) ∈ S.hist ∧
        sigVal C S.env s ≠ sigVal C (ws.reverse ++ S.env) s := by
  have key : Runs (write C ws S) (step C S (.flush ws)) ∨ step C S (.flush ws) = S := by
    unfold step
    split
    · exact .inr rfl
    refine .inl ?_
    dsimp only
    have l := (upd_le C S.tree none (write C ws S)).runs
    generalize upd C none S.tree (write C ws S) = K at l
    split
    · exact Runs.trans (b := { K.1 with tree := K.2.1 }) l (halt_runs _)
    · exact Runs.trans (b := { K.1 with tree := K.2.1 }) l (runQ_runs _ _)
  rcases key with ⟨_, _, t, h1, h2⟩ | k
  · refine ⟨t, h1, fun e he => ?_⟩
    rcases h2 e he with k | k
    · refine .inr ((List.mem_append.mp k).imp id fun k => ?_)
      obtain ⟨⟨r, s⟩, d, k⟩ := List.mem_filterMap.mp k
      obtain ⟨e', v, rfl, c⟩ := dependencies h d
      dsimp only at k
      split at k
      · cases k
      · rename_i ne; cases k; exact ⟨s, v, c, ne⟩
    · exact .inl k
  · exact ⟨[], by rw [k]; simp, by simp⟩

/-! ## transition.fn.error -/

/-- **An exception of a directive goes to the nearest boundary** (transition.fn.error). When
    GetTransitionConfiguration has thrown for `w`:

    * `bs` are the boundaries around `w`: around the target for an intro of new content, and around the
      block whose update removes the content for an outro (or shows it again), not around the target;
    * the next event is that the nearest of them that can handle errors handles the exception, or that
      the exception leaves the flush when there is none;
    * what threw is the evaluation of a directive of an element `i`, all of whose code ran
      directly before; for a target, `i` is the target and the evaluation is one of an intro. -/
theorem error_boundary (h : Reach C S) {h1 h2 : List Ev} {w : Who} {bs : List (Nat × Bool)}
    (e : S.hist = h1 ++ .raise w bs :: h2) :
    bsOf S w = some bs ∧ (∃ h3, h2 = handledBy (firstAble bs) :: h3) ∧
      ∃ h0 m i b intro h3, h1 = h0 ++ .call w m i b intro :: h3 ∧ (∀ a ∈ h3, DirCode m i a) ∧
        Cause w i intro :=
  ⟨h.inv.1.ok (.raise w bs) (e ▸ by simp), h.inv.2.g.raise _ _ _ _ e, h.inv.2.g.who _ _ _ _ e⟩

/-- **The boundaries of the records are those of the content** (transition.fn.error): in every state that
    no exception has ended, the boundaries `bs` in the record of each element and each block of the
    content are the boundaries that enclose it there, from the nearest outwards (`WT`). -/
theorem content_boundaries (h : Reach C S) (hh : S.halted = false) : WT S [] S.tree :=
  (h.inv.2.content hh).1

/-! ## transition.events -/

/-- **Every transition event** (transition.events) is a `CustomEvent` of one of the four types that does
    not bubble, is not cancelable and not composed, and has no detail (the attributes of an event created
    without options), dispatched with no active reaction and no active effect. -/
theorem transition_events (h : Reach C S) {r : EvRec} {rx ax : Option Rx} {i : Nat}
    {path : List (Nat × List (Lis HD))} {calls : List (HD × Nat)} (e : .disp r rx ax i path calls ∈ S.hist) :
    r.custom = true ∧ r.bubbles = false ∧ r.cancelable = false ∧ r.type ∈ eventTypes ∧
      rx = none ∧ ax = none ∧ r.composed = false ∧ r.detail = none := by
  obtain ⟨a, b, c, d, e, f, _, g⟩ := h.inv.1.ok (.disp r rx ax i path calls) e
  exact ⟨a, b, c, f, d, e, g⟩

/-- The handlers run in that context (transition.events). -/
theorem handlers_untracked (h : Reach C S) {n x : Nat} {rx ax : Option Rx} {u : Bool} {o : Obs}
    (e : .code (.handler n x) rx ax u o ∈ S.hist) :
    rx = none ∧ ax = none ∧ ∀ t, o = .track t ∨ o = .owner t → t = false := h.inv.1.ok _ e

/-- What an action observes with no active reaction. -/
def seen (C : Ctx) (S : St) : Act → Obs
  | .read s => .read s (sigVal C S.env s)
  | .bread b => .bread b (S.sc.binds.lookup b)
  | .track => .track false
  | .owner => .owner false

theorem runCode_hist (site : Site) : ∀ (c : Code) {S : St}, S.rx = none → S.ax = none →
    let S' := runCode C site c S
    S'.hist = S.hist ++ c.map (fun a => .code site none none S.unt (seen C S a)) ∧ S'.env = S.env ∧
      S'.sc = S.sc ∧ S'.rx = none ∧ S'.ax = none ∧ S'.unt = S.unt ∧ S'.els = S.els
  | [], _, h, k => ⟨by simp [runCode], rfl, rfl, h, k, rfl, rfl⟩
  | a :: c, S, h, k => by
    have h1 : (act C site S a).hist = S.hist ++ [.code site none none S.unt (seen C S a)] ∧
        (act C site S a).env = S.env ∧ (act C site S a).sc = S.sc ∧ (act C site S a).rx = none ∧
        (act C site S a).ax = none ∧ (act C site S a).unt = S.unt ∧ (act C site S a).els = S.els := by
      cases a <;> exact ⟨by simp [act, emit, seen, h, k, St.tracks], rfl, rfl, h, k, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := runCode_hist site c a4 a5
    have sn : seen C (act C site S a) = seen C S := by funext x; cases x <;> simp [seen, a2, a3]
    refine ⟨?_, b2.trans a2, b3.trans a3, b4, b5, b6.trans a6, b7.trans a7⟩
    show (runCode C site c (act C site S a)).hist = _
    rw [b1, a1, a6, sn]; simp

theorem runCalls_hist : ∀ (cs : List (HD × Nat)) {S : St}, S.rx = none → S.ax = none →
    (cs.foldl (fun S c => runCode C (.handler c.1.id c.2) c.1.code S) S).hist =
      S.hist ++ cs.flatMap (fun c => c.1.code.map
        (fun a => .code (.handler c.1.id c.2) none none S.unt (seen C S a)))
  | [], _, _, _ => by simp
  | c :: cs, S, h, k => by
    obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := runCode_hist (C := C) (.handler c.1.id c.2) c.1.code h k
    have sn : seen C (runCode C (.handler c.1.id c.2) c.1.code S) = seen C S := by
      funext x; cases x <;> simp [seen, a2, a3]
    rw [List.foldl_cons, runCalls_hist cs a4 a5, a1, a6, sn]
    simp

/-- **One dispatch** (transition.events, transition.events.handlers): in any context, the event is a
    `CustomEvent` created without options, dispatched with no active reaction and no active
    effect on the element with the listeners that its path has now, and the code of each handler that is
    called runs, in the order of the calls. -/
theorem dispatchEv_hist (type : String) {i : Nat} {S : St} {x : ElI} (hx : S.els[i]? = some x) :
    (dispatchEv C type i S).hist = S.hist ++
      .disp (newCustomEvent type) none none i (pathLis S i x.anc)
        (callsOf (newCustomEvent type) (pathLis S i x.anc)) ::
      (callsOf (newCustomEvent type) (pathLis S i x.anc)).flatMap (fun c => c.1.code.map
        (fun a => .code (.handler c.1.id c.2) none none S.unt (seen C S a))) := by
  unfold dispatchEv
  rw [hx]
  simp only [withoutCtx, inCtx]
  rw [runCalls_hist _ rfl rfl]
  simp only [emit, List.append_assoc, List.singleton_append]
  congr 2

/-- **The start event** (transition.events): StartRun of an intro dispatches `introstart`, that of an outro
    `outrostart`, on the element of the run, before anything else. -/
theorem startRun_event {r dur : Nat} {S : St} {x : Run} {y : ElI} (hr : S.runs[r]? = some x)
    (hx : S.els[x.i]? = some y) : ∃ t, (startRun C r dur S).hist = S.hist ++
      .disp (newCustomEvent (if x.intro then "introstart" else "outrostart")) none none x.i
        (pathLis S x.i y.anc)
        (callsOf (newCustomEvent (if x.intro then "introstart" else "outrostart")) (pathLis S x.i y.anc)) :: t := by
  have d := dispatchEv_hist (C := C) (if x.intro then "introstart" else "outrostart") hx
  unfold startRun
  rw [hr]; dsimp only
  have l0 : Le Calm (dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S)
      (abortOpt x.cp (dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S)) := abortOpt_le _ _
  have l : Le Calm (dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S)
      (if dur = 0 then finishRun C r (abortOpt x.cp (dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S))
       else setRun r (fun x => { x with phase := .play })
         (abortOpt x.cp (dispatchEv C (if x.intro then "introstart" else "outrostart") x.i S))) := by
    by_cases hd : dur = 0
    · rw [ite_eq_left hd]; exact l0.trans (finishRun_le C r _)
    · rw [ite_eq_right hd]; exact l0.trans (setRun_le _ _ _)
  obtain ⟨t, h1, _⟩ := l.hist
  rw [h1, d]
  exact ⟨_, by rw [List.append_assoc, List.cons_append]⟩

/-- **The end event** (transition.events): FinishRun of an active intro dispatches `introend`, that of an
    active outro `outroend`, on the element of the run. -/
theorem finishRun_event {r : Nat} {S : St} {x : Run} {y : ElI} (hr : S.runs[r]? = some x)
    (ha : x.active = true) (hx : S.els[x.i]? = some y) : ∃ t, (finishRun C r S).hist = S.hist ++
      .disp (newCustomEvent (if x.intro then "introend" else "outroend")) none none x.i
        (pathLis S x.i y.anc)
        (callsOf (newCustomEvent (if x.intro then "introend" else "outroend")) (pathLis S x.i y.anc)) :: t := by
  have hx' : (setRun r (fun x => { x with phase := .fin }) S).els[x.i]? = some y := hx
  unfold finishRun
  rw [hr]; dsimp only
  simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false]
  cases x.intro with
  | true =>
    simp only [ite_true]
    have d := dispatchEv_hist (C := C) "introend" hx'
    have l := (abortOpt_le (P := Calm) (some r)
      (dispatchEv C "introend" x.i (setRun r (fun x => { x with phase := .fin }) S))).trans
      (setMgr_le x.m (fun y => (false, none, y.outRun)) _)
    obtain ⟨t, h1, _⟩ := l.hist
    rw [h1, d]
    exact ⟨_, by rw [List.append_assoc, List.cons_append]; rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have d := dispatchEv_hist (C := C) "outroend" hx'
    cases x.pend with
    | some p => exact ⟨_, d⟩
    | none => exact ⟨_, d⟩

/-! ## transition.events.handlers -/

/-- The listener of an event attribute for a transition event (transition.events.handlers): `onintrostart` and
    the like, and with the suffix `capture`, add a listener for that event type. -/
theorem attrLis_transition (h : HD) : ∀ t ∈ eventTypes,
    attrLis ("on" ++ t, h) = some (.managed t false h) ∧
    attrLis ("on" ++ t ++ "capture", h) = some (.managed t true h) := by
  intro t ht
  have k : ∀ t ∈ eventTypes, Pkg12Events02.startsWithOn ("on" ++ t) = true ∧
      Pkg12Events02.startsWithOn ("on" ++ t ++ "capture") = true ∧
      Pkg12Events02.eventAttributeTarget ("on" ++ t) = ⟨t, false⟩ ∧
      Pkg12Events02.eventAttributeTarget ("on" ++ t ++ "capture") = ⟨t, true⟩ ∧
      Pkg12Events02.isDelegatedEventType t = false := by decide
  obtain ⟨a, b, c, d, e⟩ := k t ht
  simp [attrLis, a, b, c, d, e]

/-- The calls of a dispatch in a reachable state are those of the listeners that were added before. -/
theorem event_calls (h : Reach C S) {h1 h2 : List Ev} {r : EvRec} {rx ax : Option Rx} {i : Nat}
    {path : List (Nat × List (Lis HD))} {calls : List (HD × Nat)}
    (e : S.hist = h1 ++ .disp r rx ax i path calls :: h2) :
    ∃ x, S.els[i]? = some x ∧ (∀ a ∈ x.d.attrs, ∀ l, attrLis a = some l → .added (nodeOf i) l ∈ h1) ∧
      ∀ (g : HD) (n : Nat), (g, n) ∈ calls ↔ ∃ l c, .added n l ∈ h1 ∧ handlerIn r.type c l = some g ∧
        (c = true ∧ n ∈ pathNodes i x.anc ∨ c = false ∧ n = nodeOf i) := by
  obtain ⟨gi, _⟩ := h.inv
  obtain ⟨_, hb, _, _, _, _, hc, _⟩ := gi.ok (.disp r rx ax i path calls) (e ▸ by simp)
  have k := gi.scok
  rw [e] at k
  obtain ⟨x, hx, hp, ha⟩ : EvSc S _ (.disp r rx ax i path calls) := k.at
  have ml : ∀ n l, l ∈ lisOf (h1.foldl Sc.step {}).lis n ↔ .added n l ∈ h1 := fun n l => by
    rw [mem_lisOf, mem_lis]; simp
  refine ⟨x, hx, fun a m l hl => by simpa [mem_lis] using ha a m l hl, fun g n => ?_⟩
  have hp' : path = (nodeOf i :: (x.anc.map nodeOf ++ [0, 1])).map
      (fun n => (n, lisOf (h1.foldl Sc.step {}).lis n)) := hp
  rw [hc, hp', callsOf_eq r hb (fun n => lisOf (h1.foldl Sc.step {}).lis n)]
  have hn : pathNodes i x.anc = nodeOf i :: (x.anc.map nodeOf ++ [0, 1]) := rfl
  rw [hn, List.mem_append, List.mem_flatMap]
  generalize nodeOf i :: (x.anc.map nodeOf ++ [0, 1]) = ns
  constructor
  · rintro (⟨p, hp, hm⟩ | hm)
    · obtain ⟨n', hn', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
      obtain ⟨g', hg, e'⟩ := List.mem_map.mp hm
      cases e'
      obtain ⟨l, hl, hg⟩ := List.mem_filterMap.mp hg
      exact ⟨l, true, (ml _ _).mp hl, hg, .inl ⟨rfl, hn'⟩⟩
    · obtain ⟨g', hg, e'⟩ := List.mem_map.mp hm
      cases e'
      obtain ⟨l, hl, hg⟩ := List.mem_filterMap.mp hg
      exact ⟨l, false, (ml _ _).mp hl, hg, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨l, c, hl, hg, ⟨rfl, hn'⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl ⟨_, List.mem_reverse.mpr (List.mem_map.mpr ⟨n, hn', rfl⟩),
        List.mem_map.mpr ⟨g, List.mem_filterMap.mpr ⟨l, (ml _ _).mpr hl, hg⟩, rfl⟩⟩
    · exact .inr (List.mem_map.mpr ⟨g, List.mem_filterMap.mpr ⟨l, (ml _ _).mpr hl, hg⟩, rfl⟩)

/-- **Event attributes observe transition events** (transition.events.handlers): the handler of an
    `on…` attribute of the target for the type of the event, with or without `capture`, is called. -/
theorem event_attributes (h : Reach C S) {h1 h2 : List Ev} {r : EvRec} {rx ax : Option Rx} {i : Nat}
    {path : List (Nat × List (Lis HD))} {calls : List (HD × Nat)} {x : ElI} {g : HD}
    (e : S.hist = h1 ++ .disp r rx ax i path calls :: h2) (hx : S.els[i]? = some x)
    (ha : ("on" ++ r.type, g) ∈ x.d.attrs ∨ ("on" ++ r.type ++ "capture", g) ∈ x.d.attrs) :
    (g, nodeOf i) ∈ calls := by
  have ht := (transition_events h (e ▸ by simp : .disp r rx ax i path calls ∈ S.hist)).2.2.2.1
  obtain ⟨x', hx', at', cs⟩ := event_calls h e
  rw [hx] at hx'; cases hx'
  obtain ⟨a, b⟩ := attrLis_transition g r.type ht
  rcases ha with ha | ha
  · exact (cs g _).mpr ⟨_, false, at' _ ha _ a, by simp [handlerIn], .inr ⟨rfl, rfl⟩⟩
  · exact (cs g _).mpr ⟨_, true, at' _ ha _ b, by simp [handlerIn], .inl ⟨rfl, by simp [pathNodes]⟩⟩

/-- **`addEventListener` observes transition events** (transition.events.handlers): a listener that user
    code has added for the type of the event is called when it is one of the target, or a capture listener
    of an element around the target, of the document or of the Window. (The event does not bubble, so other
    listeners of these are not called: `event_calls`.) -/
theorem event_listeners (h : Reach C S) {h1 h2 : List Ev} {r : EvRec} {rx ax : Option Rx} {i n : Nat}
    {path : List (Nat × List (Lis HD))} {calls : List (HD × Nat)} {x : ElI} {g : HD} {c : Bool}
    (e : S.hist = h1 ++ .disp r rx ax i path calls :: h2) (hx : S.els[i]? = some x)
    (ha : .added n (.native r.type c g) ∈ h1) (hn : n = nodeOf i ∨ c = true ∧ n ∈ pathNodes i x.anc) :
    (g, n) ∈ calls := by
  obtain ⟨x', hx', _, cs⟩ := event_calls h e
  rw [hx] at hx'; cases hx'
  refine (cs g n).mpr ⟨_, c, ha, by simp [handlerIn], ?_⟩
  rcases hn with rfl | ⟨rfl, hn⟩
  · cases c
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by simp [pathNodes]⟩
  · exact .inl ⟨rfl, hn⟩

end SvelteRender.Pkg13Transitions04
