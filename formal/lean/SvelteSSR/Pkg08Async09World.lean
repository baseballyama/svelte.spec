/-
  Annex D.7 (SvelteSSR), package 08-async-09: a server on which renders run side by side, each with its abort
  signal, and the theorems of the package about it.

  A program reads and awaits the results of `render()`, promises settle, and `getAbortSignal()` is called outside any
  render, in any order (`In`, `run`). A read is a complete synchronous render; an awaited render goes on whenever a
  promise settles, in between the others. When a render has ended, RenderComponent (`Api.renderComponent`,
  sec-rendercomponent steps 6 to 14) gives its result and aborts its signal. The log records every call of
  `getAbortSignal()` with the signal that it returned and whether that signal was aborted then.

  `run_inv` is the invariant of all these states. The theorems of the requirements follow at the end of the file.
-/
import SvelteSSR.Pkg08Async09Ends

namespace SvelteSSR.Pkg08Async09

open SvelteSSR

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The machine -/

/-- An abort signal: that of the render with this number, or the one that the `k`-th call outside any render created. -/
inductive Sig where
  | render (i : Nat)
  | outside (k : Nat)
deriving Repr, DecidableEq

/-- The result of a render: what a read of the render result returns or throws, or how its promise settles. -/
abbrev Res (V : Type) := Except (Api.Exc V) Api.RenderResult

/-- What can be observed: `say` and `load` in a render, a call of `getAbortSignal()` in a render or outside any render,
    with the signal and whether it was aborted, and the end of a render. -/
inductive Ev (V : Type) where
  | say (i : Nat) (v : V)
  | load (i : Nat) (p : Nat)
  | signal (i : Option Nat) (s : Sig) (aborted : Bool)
  | ended (i : Nat) (r : Res V)

/-- A render record (sec-rendercomponent step 2): the template and `transformError`, how the result is used, what has been
    rendered, whether the signal of its AbortController is aborted, and its result once it has ended. -/
structure Rd (V : Type) where
  t : T V
  tf : Option (V → Except V V)
  mode : Api.Mode
  p : Proc V
  aborted : Bool := false
  res : Option (Res V) := none

/-- The state of the server: the outcomes of the promises that have settled, the renders, the AbortControllers of the
    calls outside any render (whether they are aborted), and the log. -/
structure W (V : Type) where
  σ : Store V := fun _ => none
  rds : List (Rd V) := []
  outside : List Bool := []
  log : List (Ev V) := []

/-- What happens: `render(t, { transformError }).body` is read, `render(t, { transformError })` is awaited, a promise
    settles, `getAbortSignal()` is called outside any render. -/
inductive In (V : Type) where
  | read (t : T V) (tf : Option (V → Except V V))
  | await (t : T V) (tf : Option (V → Except V V))
  | settle (p : Nat) (r : Except V V)
  | outside

/-- There are no hydratable values. -/
def noHydr : Api.Hydr Unit := { serialize := fun _ => .ok none, hash := id }

/-- The HTML text of a piece of content. -/
def bodyOf (h : Html) : String := String.ofList (serList h)

/-- The rendering of the root instance as the parameter of RenderComponent, when it has ended with `o`. -/
def rootOf (o : Out V) : Api.Component V Unit where
  run _ := match o with
    | .ok h => .ok { head := [], body := [bodyOf h], title := "", styles := [], hydratables := () }
    | .threw e => .error (.user e)
    | .invalid => .error (.svelte "await_invalid")
  started _ := match o with
    | .invalid => true
    | _ => false
  callbacks _ := []

/-- Steps 6 to 14 of RenderComponent: the result, and the events, with the abort of the signal. -/
def complete (m : Api.Mode) (o : Out V) : Res V × List Api.Event := Api.renderComponent noHydr (rootOf o) {} m

/-- How an awaited render has ended, for RenderComponent. -/
def Out.ofEnd : Except V Html → Out V
  | .ok h => .ok h
  | .error e => .threw e

/-- The entries of the log for what render `i` does while its signal is aborted or not. -/
def evs (i : Nat) (aborted : Bool) (l : List (Act V)) : List (Ev V) := l.map fun
  | .say v => .say i v
  | .load p => .load i p
  | .signal => .signal (some i) (.render i) aborted

/-- Render `i` ends with `o`. -/
def Rd.finish (i : Nat) (rd : Rd V) (o : Out V) : Rd V × List (Ev V) :=
  ({ rd with res := some (complete rd.mode o).1, aborted := rd.aborted || (complete rd.mode o).2.contains .abort },
    [.ended i (complete rd.mode o).1])

/-- Render `i` goes on after the promises of `σ` have settled, if it has not ended (async.ssr.concurrent). -/
def Rd.adv (H : Host V) (σ : Store V) (i : Nat) (rd : Rd V) : Rd V × List (Ev V) :=
  if rd.res.isSome then (rd, [])
  else
    let rd' := { rd with p := (rd.p.adv H σ).1 }
    let es := evs i rd.aborted (rd.p.adv H σ).2
    match rd'.p.result with
    | none => (rd', es)
    | some o => ((rd'.finish i (.ofEnd o)).1, es ++ (rd'.finish i (.ofEnd o)).2)

/-- All renders go on. -/
def advAll (H : Host V) (σ : Store V) : Nat → List (Rd V) → List (Rd V) × List (Ev V)
  | _, [] => ([], [])
  | i, rd :: rds => ((rd.adv H σ i).1 :: (advAll H σ (i + 1) rds).1, (rd.adv H σ i).2 ++ (advAll H σ (i + 1) rds).2)

/-- The environment of the root: no names. -/
def env0 (H : Host V) : Env V := fun _ => .val H.undef

/-- One thing happens. -/
def step (H : Host V) (w : W V) : In V → W V
  | .read t tf =>
    let r := (den H w.rds.length tf t (env0 H)).sync (some (H.err "await_invalid"))
    let rd : Rd V := { t, tf, mode := .sync, p := .done [] }
    let f := rd.finish w.rds.length r.2
    { w with rds := w.rds ++ [f.1], log := w.log ++ evs w.rds.length rd.aborted r.1 ++ f.2 }
  | .await t tf =>
    let f := Rd.adv H w.σ w.rds.length { t, tf, mode := .async, p := den H w.rds.length tf t (env0 H) }
    { w with rds := w.rds ++ [f.1], log := w.log ++ f.2 }
  | .settle p r =>
    if (w.σ p).isSome then w
    else
      let σ' : Store V := fun q => if q = p then some r else w.σ q
      { w with σ := σ', rds := (advAll H σ' 0 w.rds).1, log := w.log ++ (advAll H σ' 0 w.rds).2 }
  | .outside =>
    { w with outside := w.outside ++ [false], log := w.log ++ [.signal none (.outside w.outside.length) false] }

/-- The state after a sequence of happenings. -/
def run (H : Host V) (is : List (In V)) : W V := is.foldl (step H) {}

theorem run_snoc (H : Host V) (is : List (In V)) (i : In V) : run H (is ++ [i]) = step H (run H is) i := by
  simp [run]

/-! ## Results -/

theorem complete_sync_ok (h : Html) : (complete (V := V) .sync (.ok h)).1 = .ok { head := "", body := bodyOf h, hashes := [] } := by
  simp [complete, Api.renderComponent, Api.completion, rootOf, Api.finish, Api.firstThrow, Api.resultOf, String.join]

theorem complete_async_ok (h : Html) : (complete (V := V) .async (.ok h)).1 = .ok { head := "", body := bodyOf h, hashes := [] } := by
  simp [complete, Api.renderComponent, Api.completion, rootOf, Api.finish, Api.firstThrow, Api.resultOf, String.join, noHydr]

theorem complete_threw (m : Api.Mode) (e : V) : (complete m (.threw e)).1 = .error (.user e) := by
  simp [complete, Api.renderComponent, Api.completion, rootOf, Api.finish]

theorem complete_invalid : (complete (V := V) .sync .invalid).1 = .error (.svelte "await_invalid") := by
  simp [complete, Api.renderComponent, Api.completion, rootOf, Api.finish]

/-- RenderComponent aborts the signal, however the render has ended (sec-rendercomponent steps 9 and 10). -/
theorem complete_abort (m : Api.Mode) (o : Out V) : (complete m o).2.contains .abort = true := by
  simp [complete, Api.renderComponent, rootOf, Api.destroyEvents]
  rfl

/-! ## The invariant -/

/-- What holds of render `i` in every state. -/
structure RdInv (H : Host V) (σ : Store V) (i : Nat) (rd : Rd V) : Prop where
  abort : rd.aborted = rd.res.isSome
  sync : rd.mode = .sync → rd.res = some (complete .sync (syncOut H i rd.tf (some (H.err "await_invalid")) rd.t (env0 H))).1
  wait : rd.res = none → (∃ q, σ q = none ∧ rd.p.Awaits q) ∧
    ∀ σ' o, σ.Le σ' → rd.p.Ends H σ' o → (den H i rd.tf rd.t (env0 H)).Ends H σ' o
  ends : rd.mode = .async → ∀ r, rd.res = some r → ∃ o, r = (complete .async (.ofEnd o)).1 ∧
    ∀ σ', σ.Le σ' → (den H i rd.tf rd.t (env0 H)).Ends H σ' o

/-- What holds of an entry of the log in every state with `n` calls outside any render. -/
def EvInv (n : Nat) : Ev V → Prop
  | .signal (some i) s b => s = .render i ∧ b = false
  | .signal none s b => (∃ k, k < n ∧ s = .outside k) ∧ b = false
  | _ => True

/-- The invariant of the server. -/
structure Inv (H : Host V) (w : W V) : Prop where
  rds : ∀ i rd, w.rds[i]? = some rd → RdInv H w.σ i rd
  log : ∀ e ∈ w.log, EvInv w.outside.length e
  outside : ∀ b ∈ w.outside, b = false

theorem evs_inv (n i : Nat) (l : List (Act V)) : ∀ e ∈ evs i false l, EvInv n e := by
  intro e he
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 he
  cases a <;> simp [EvInv]

theorem EvInv.mono {n m : Nat} (h : n ≤ m) {e : Ev V} (he : EvInv n e) : EvInv m e := by
  cases e with
  | signal i s b =>
    cases i with
    | some i => exact he
    | none => obtain ⟨⟨k, hk, hs⟩, hb⟩ := he; exact ⟨⟨k, by omega, hs⟩, hb⟩
  | _ => trivial

theorem result_ends {H : Host V} {p : Proc V} {o : Except V Html} (h : p.result = some o) (σ : Store V) : p.Ends H σ o := by
  cases p <;> simp [Proc.result] at h <;> subst h <;> rfl

/-- An awaited render that goes on. -/
theorem adv_inv {H : Host V} {σ σ' : Store V} (hle : σ.Le σ') {i : Nat} {rd : Rd V} (n : Nat)
    (ha : rd.aborted = rd.res.isSome)
    (hs : rd.mode = .sync → rd.res = some (complete .sync (syncOut H i rd.tf (some (H.err "await_invalid")) rd.t (env0 H))).1)
    (hw : rd.res = none → ∀ σ'' o, σ.Le σ'' → rd.p.Ends H σ'' o → (den H i rd.tf rd.t (env0 H)).Ends H σ'' o)
    (he : rd.mode = .async → ∀ r, rd.res = some r → ∃ o, r = (complete .async (.ofEnd o)).1 ∧
      ∀ σ', σ.Le σ' → (den H i rd.tf rd.t (env0 H)).Ends H σ' o) :
    RdInv H σ' i (rd.adv H σ' i).1 ∧ ∀ e ∈ (rd.adv H σ' i).2, EvInv n e := by
  unfold Rd.adv
  split
  · rename_i hr
    refine ⟨⟨ha, hs, fun h => ?_, fun hm r h => ?_⟩, by simp⟩
    · rw [h] at hr; cases hr
    · obtain ⟨o, h1, h2⟩ := he hm r h
      exact ⟨o, h1, fun σ'' h' => h2 σ'' (hle.trans h')⟩
  · rename_i hr
    have hn : rd.res = none := by simpa using hr
    have hab : rd.aborted = false := by rw [ha, hn]; rfl
    have hm : rd.mode ≠ .sync := fun h => by rw [hs h] at hn; cases hn
    have hm' : rd.mode = .async := by cases h : rd.mode with | sync => exact absurd h hm | async => rfl
    have key : ∀ σ'' o, σ'.Le σ'' → (rd.p.adv H σ').1.Ends H σ'' o →
        (den H i rd.tf rd.t (env0 H)).Ends H σ'' o := fun σ'' o h' h =>
      hw hn σ'' o (hle.trans h') (ends_adv H h' _ _ h)
    simp only
    cases hp : (rd.p.adv H σ').1.result with
    | none =>
      refine ⟨⟨by simpa using ha, fun h => absurd h hm, fun _ => ⟨?_, key⟩, fun _ r h => ?_⟩, ?_⟩
      · rcases adv_awaits H σ' rd.p with h | h
        · rw [hp] at h; cases h
        · exact h
      · simp only at h; rw [hn] at h; cases h
      · rw [hab]; exact evs_inv n i _
    | some o =>
      simp only [Rd.finish, hm']
      refine ⟨⟨?_, fun h => (by simp only at h; cases h), fun h => (by cases h), fun _ r h => ?_⟩, ?_⟩
      · simp only [complete_abort, Bool.or_true, Option.isSome_some]
      · simp only [Option.some.injEq] at h
        exact ⟨o, h.symm, fun σ'' h' => key σ'' o h' (result_ends hp σ'')⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hab] at he; exact evs_inv n i _ e he
        · simp only [List.mem_singleton] at he; subst he; trivial

theorem advAll_inv {H : Host V} {σ σ' : Store V} (hle : σ.Le σ') (n : Nat) : ∀ (rds : List (Rd V)) (j : Nat),
    (∀ i rd, rds[i]? = some rd → RdInv H σ (j + i) rd) →
    (∀ i rd, (advAll H σ' j rds).1[i]? = some rd → RdInv H σ' (j + i) rd) ∧ ∀ e ∈ (advAll H σ' j rds).2, EvInv n e
  | [], _, _ => ⟨fun i rd h => by simp [advAll] at h, by simp [advAll]⟩
  | rd :: rds, j, h => by
    have h0 := h 0 rd rfl
    have h1 := adv_inv (H := H) hle n h0.abort h0.sync (fun hr => (h0.wait hr).2) h0.ends
    have h2 := advAll_inv hle n rds (j + 1) fun i rd' hi => by
      have := h (i + 1) rd' (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    refine ⟨fun i rd' hi => ?_, fun e he => ?_⟩
    · cases i with
      | zero => simp only [advAll, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact h1.1
      | succ i =>
        simp only [advAll, List.getElem?_cons_succ] at hi
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact h2.1 i rd' hi
    · rcases List.mem_append.1 he with he | he
      · exact h1.2 e he
      · exact h2.2 e he

theorem getElem?_snoc {α : Type} {l : List α} {a b : α} {i : Nat} (h : (l ++ [a])[i]? = some b) :
    l[i]? = some b ∨ (i = l.length ∧ b = a) := by
  rw [List.getElem?_append] at h
  split at h
  · exact .inl h
  · rename_i hi
    have : i = l.length := by
      by_cases h' : i = l.length
      · exact h'
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    subst this
    simp at h
    exact .inr ⟨rfl, h.symm⟩

theorem step_inv {H : Host V} {w : W V} (hw : Inv H w) (x : In V) : Inv H (step H w x) := by
  cases x with
  | read t tf =>
    refine ⟨fun i rd h => ?_, fun e he => ?_, hw.outside⟩
    · rcases getElem?_snoc h with h | ⟨rfl, rfl⟩
      · exact hw.rds i rd h
      · refine ⟨?_, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
        simp only [Rd.finish, complete_abort, Bool.or_true, Option.isSome_some]
    · simp only [step, List.mem_append] at he
      rcases he with (he | he) | he
      · exact hw.log e he
      · exact evs_inv _ _ _ e he
      · simp only [Rd.finish, List.mem_singleton] at he; subst he; trivial
  | await t tf =>
    have h1 := adv_inv (H := H) (Store.Le.refl w.σ) (i := w.rds.length)
      (rd := { t, tf, mode := .async, p := den H w.rds.length tf t (env0 H) }) w.outside.length rfl
      (fun h => (by cases h)) (fun _ σ' o _ h => h) (fun _ r h => (by cases h))
    refine ⟨fun i rd h => ?_, fun e he => ?_, hw.outside⟩
    · rcases getElem?_snoc h with h | ⟨rfl, rfl⟩
      · exact hw.rds i rd h
      · exact h1.1
    · rcases List.mem_append.1 he with he | he
      · exact hw.log e he
      · exact h1.2 e he
  | settle p r =>
    simp only [step]
    split
    · exact hw
    · rename_i hp
      have hle : w.σ.Le (fun q => if q = p then some r else w.σ q) := by
        intro q r' hq
        simp only
        split
        · rename_i h; subst h; rw [hq] at hp; simp at hp
        · exact hq
      have h1 := advAll_inv (H := H) hle w.outside.length w.rds 0 fun i rd h => by
        rw [Nat.zero_add]; exact hw.rds i rd h
      refine ⟨fun i rd h => ?_, fun e he => ?_, hw.outside⟩
      · have := h1.1 i rd h; rwa [Nat.zero_add] at this
      · rcases List.mem_append.1 he with he | he
        · exact hw.log e he
        · exact h1.2 e he
  | outside =>
    refine ⟨hw.rds, fun e he => ?_, fun b hb => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact (hw.log e he).mono (by simp [step])
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨⟨_, by simp [step], rfl⟩, rfl⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact hw.outside b hb
      · simpa using hb

/-- The invariant holds in every state, for all templates, all numbers of concurrent renders and all orders of
    settlement. -/
theorem run_inv (H : Host V) (is : List (In V)) : Inv H (run H is) := by
  have : ∀ (is : List (In V)) (w : W V), Inv H w → Inv H (is.foldl (step H) w) := by
    intro is
    induction is with
    | nil => intro w h; exact h
    | cons x is ih => intro w h; exact ih _ (step_inv h x)
  exact this is _ ⟨fun i rd h => by simp at h, by simp, by simp⟩

section
variable (H : Host V) (is : List (In V))

/-! ## The abort signal -/

/-- **The abort signal of a render** (async.ssr.abort-signal). In every state of the server: every call of `getAbortSignal()` that
    a render has made, in a script, a template, a `failed` snippet, before or after an `await`, returned the signal of this
    render, whatever other renders were running, and it was not aborted then; and the signal of a render is aborted exactly
    when the render has ended, with a result or an exception. -/
theorem abort_signal :
    (∀ i s b, Ev.signal (some i) s b ∈ (run H is).log → s = .render i ∧ b = false) ∧
      ∀ (i : Nat) (rd : Rd V), (run H is).rds[i]? = some rd → (rd.aborted = true ↔ ∃ r, rd.res = some r) := by
  refine ⟨fun i s b h => (run_inv H is).log _ h, fun i rd h => ?_⟩
  rw [((run_inv H is).rds i rd h).abort, Option.isSome_iff_exists]

/-- The signals that calls outside any render have returned: each is a new one that is not aborted, and none is that of a render.
    -/
theorem outside_inv (k : Nat) (hk : k < (run H is).outside.length) : (run H is).outside[k]? = some false := by
  rw [List.getElem?_eq_getElem hk]
  exact congrArg some ((run_inv H is).outside _ (List.getElem_mem hk))

theorem log_step (w : W V) (x : In V) : ∃ l, (step H w x).log = w.log ++ l := by
  cases x with
  | read t tf => exact ⟨_, List.append_assoc _ _ _⟩
  | await t tf => exact ⟨_, rfl⟩
  | settle p r =>
    simp only [step]
    split
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩
  | outside => exact ⟨_, rfl⟩

theorem log_grows (js : List (In V)) : ∀ e ∈ (run H is).log, e ∈ (run H (is ++ js)).log := by
  have : ∀ (js : List (In V)) (w : W V), ∀ e ∈ w.log, e ∈ (js.foldl (step H) w).log := by
    intro js
    induction js with
    | nil => intro w e h; exact h
    | cons x js ih =>
      intro w e h
      obtain ⟨l, hl⟩ := log_step H w x
      exact ih _ e (by rw [hl]; exact List.mem_append_left _ h)
  intro e h
  have := this js (run H is) e h
  simpa [run, List.foldl_append] using this

/-- **Outside any render** (async.ssr.abort-signal-outside-render): in every state, also while renders are waiting, a call of
    `getAbortSignal()` outside any render returns a new signal that is not aborted, and whatever happens afterwards, this
    signal is not aborted: the end of a render aborts only the signal of that render. -/
theorem abort_signal_outside (js : List (In V)) :
    (run H (is ++ [.outside])).log = (run H is).log ++ [.signal none (.outside (run H is).outside.length) false] ∧
      (run H (is ++ .outside :: js)).outside[(run H is).outside.length]? = some false := by
  refine ⟨by rw [run_snoc]; rfl, outside_inv H _ _ ?_⟩
  have grow : ∀ (js : List (In V)) (w : W V), w.outside.length ≤ (js.foldl (step H) w).outside.length := by
    intro js
    induction js with
    | nil => intro w; exact Nat.le_refl _
    | cons x js ih =>
      intro w
      refine Nat.le_trans ?_ (ih _)
      cases x with
      | settle p r => simp only [step]; split <;> exact Nat.le_refl _
      | outside => simp [step]
      | _ => exact Nat.le_refl _
  have h := grow js (step H (run H is) .outside)
  have : run H (is ++ .outside :: js) = js.foldl (step H) (step H (run H is) .outside) := by simp [run]
  rw [this]
  refine Nat.lt_of_lt_of_le ?_ h
  simp [step]

/-! ## Reading the result -/

/-- **`await_invalid`** (async.ssr.sync-invalid), for every read of a result, in every state of the server: it throws `await_invalid`
    if and only if the rendering reaches, outside the content of boundaries with a `pending` snippet, an async expression of a
    template or content that depends on a binding declared or assigned in a script step, and no boundary handles the error: none
    around it has a `failed` snippet, or `transformError` is not given; or `transformError` returned a value for the error, and the
    `failed` snippet reaches such content too. -/
theorem read_invalid {i : Nat} {rd : Rd V} (h : (run H is).rds[i]? = some rd) (hm : rd.mode = .sync) :
    rd.res = some (.error (.svelte "await_invalid")) ↔ Reaches H i rd.tf (some (H.err "await_invalid")) rd.t (env0 H) := by
  rw [← invalid_iff, ((run_inv H is).rds i rd h).sync hm]
  cases ho : syncOut H i rd.tf (some (H.err "await_invalid")) rd.t (env0 H) with
  | ok x => rw [complete_sync_ok]; simp
  | threw e => rw [complete_threw]; simp
  | invalid => rw [complete_invalid]; simp

/-- The result of the last render. -/
def W.last (w : W V) : Option (Res V) := (w.rds.getLast?).bind (·.res)

theorem read_last (t : T V) (tf : Option (V → Except V V)) :
    (run H (is ++ [.read t tf])).last = some (complete .sync (syncOut H (run H is).rds.length tf (some (H.err "await_invalid")) t (env0 H))).1 := by
  rw [run_snoc]
  simp only [W.last, step, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.bind_some]
  rfl

theorem env0_settled (b : Nat → Bool) : Settled (env0 H) b := fun _ _ => rfl

/-- **Script steps on which nothing depends** (async.ssr.sync-independent-step): when no content of the templates outside the content
    of boundaries with a `pending` snippet is asynchronous or depends on a script step, reading the result does not throw
    `await_invalid`, whatever the scripts wait for, and gives the same result as the program without the script steps: the rendered
    template. (`StepsStart`: a step that throws before its first suspension makes the read fail with that exception.) -/
theorem read_independent (t : T V) (tf : Option (V → Except V V)) (hf : t.asyncFree (fun _ => false) = true) :
    (run H (is ++ [.read t tf])).last ≠ some (.error (.svelte "await_invalid")) ∧
      (StepsStart H (run H is).rds.length t →
        (run H (is ++ [.read t tf])).last = (run H (is ++ [.read t.cut tf])).last) := by
  constructor
  · rw [read_last]
    have := asyncFree_valid H (w := some (H.err "await_invalid")) (run H is).rds.length tf t _ (env0 H) hf (env0_settled H _)
    cases ho : syncOut H (run H is).rds.length tf (some (H.err "await_invalid")) t (env0 H) with
    | ok x => rw [complete_sync_ok]; simp
    | threw e => rw [complete_threw]; simp
    | invalid => exact absurd ho this
  · intro hst
    rw [read_last, read_last,
      cut_sync H (run H is).rds.length tf t _ (env0 H) (env0 H) hf hst (env0_settled H _) fun _ _ => rfl]

/-- **Script steps on which nothing that is rendered depends** (async.ssr.sync-independent-step): the same for every program, also with
    async content and content that depends on a step in branches that are not rendered. Either the rendering reaches such content
    (`Reaches` with `none`: also where a boundary handles the error), or the read has the result of the program without the script steps. -/
theorem read_independent_reached (t : T V) (tf : Option (V → Except V V)) (hst : StepsStart H (run H is).rds.length t)
    (hr : ¬ Reaches H (run H is).rds.length tf none t (env0 H)) :
    (run H (is ++ [.read t tf])).last = (run H (is ++ [.read t.cut tf])).last := by
  have h0 : syncOut H (run H is).rds.length tf none t (env0 H) ≠ .invalid := fun h => hr ((invalid_iff H _ tf t _).1 h)
  have h1 := cut_sync_reached H (run H is).rds.length tf t (env0 H) (env0 H) hst (fun _ _ => rfl) h0
  have h2 : syncOut H (run H is).rds.length tf none t.cut (env0 H) ≠ .invalid := h1 ▸ h0
  have e1 : ∀ w, syncOut H (run H is).rds.length tf w t (env0 H) = syncOut H (run H is).rds.length tf none t (env0 H) :=
    fun w => congrArg (·.2) (strict_sync _ h0 w)
  have e2 : ∀ w, syncOut H (run H is).rds.length tf w t.cut (env0 H) = syncOut H (run H is).rds.length tf none t.cut (env0 H) :=
    fun w => congrArg (·.2) (strict_sync _ h2 w)
  rw [read_last, read_last, e1, e2, h1]

/-- **The read succeeds** (async.ssr.sync-independent-step): if moreover the program throws no exception and calls no function that the
    server does not have, the result has the HTML of the rendered template. -/
theorem read_independent_ok (hH : H.Total) (t : T V) (tf : Option (V → Except V V))
    (hf : t.asyncFree (fun _ => false) = true) (hq : t.quiet = true) :
    ∃ h, ((den H (run H is).rds.length tf t (env0 H)).sync (some (H.err "await_invalid"))).2 = .ok h ∧
      (run H (is ++ [.read t tf])).last = some (.ok { head := "", body := bodyOf h, hashes := [] }) := by
  obtain ⟨h, hc⟩ := quiet_calm hH (run H is).rds.length tf true t _ (env0 H) hf hq (.inl rfl) (env0_settled H _)
  refine ⟨h, hc.sync _, ?_⟩
  rw [read_last, syncOut, hc.sync _, complete_sync_ok]

/-- **All async work in boundaries with a `pending` snippet** (async.ssr.sync-pending): when no async expression, no script step and no
    content that depends on one is outside the content of such boundaries, reading the result never throws `await_invalid`; and if
    the program throws no exception and calls no function that the server does not have, the read succeeds, with the HTML that
    awaiting the result at this moment gives, at once and without waiting for any promise. -/
theorem read_pending (t : T V) (tf : Option (V → Except V V)) (hf : t.asyncFree (fun _ => false) = true)
    (hn : t.noSteps = true) :
    (run H (is ++ [.read t tf])).last ≠ some (.error (.svelte "await_invalid")) ∧
      (H.Total → t.quiet = true → ∃ r : Api.RenderResult,
        (run H (is ++ [.read t tf])).last = some (.ok r) ∧ (run H (is ++ [.await t tf])).last = some (.ok r)) := by
  refine ⟨(read_independent H is t tf hf).1, fun hH hq => ?_⟩
  obtain ⟨h, hc⟩ := quiet_calm hH (run H is).rds.length tf false t _ (env0 H) hf hq (.inr hn) (env0_settled H _)
  refine ⟨{ head := "", body := bodyOf h, hashes := [] }, ?_, ?_⟩
  · rw [read_last, syncOut, hc.sync _, complete_sync_ok]
  · rw [run_snoc]
    simp only [W.last, step, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.bind_some]
    unfold Rd.adv
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [hc.adv H _]
    simp only [Proc.result, Rd.finish, Out.ofEnd, complete_async_ok]

/-! ## Awaiting the result -/

/-- **An awaited render ends**: as long as it has no result, it waits for a promise that has not settled. So it has one once every
    promise for which it waits has settled. -/
theorem await_waits {i : Nat} {rd : Rd V} (h : (run H is).rds[i]? = some rd) (hr : rd.res = none) :
    ∃ q, (run H is).σ q = none ∧ rd.p.Awaits q :=
  (((run_inv H is).rds i rd h).wait hr).1

/-- **A rejection that no boundary turns into a `failed` snippet** (async.ssr.error-rejects), for every awaited render that has ended, in every
    state of the server, whatever the order of the settlements and the other renders:

    * if the promise of the render is rejected, the reason is an exception with which the template fails (`May`): the reason of
      a rejection, or another exception, that no boundary turned into a `failed` snippet; it is not a new error;
    * if an exception leaves the template (`Escapes`; in particular, every exception outside `pending` content does when
      `transformError` is not given), the promise of the render is rejected with such an exception;
    * so it is rejected with the reason of the rejection, if the template fails with no other exception. -/
theorem await_rejects {i : Nat} {rd : Rd V} {r : Res V} (h : (run H is).rds[i]? = some rd) (hm : rd.mode = .async)
    (hr : rd.res = some r) :
    (∀ e, r = .error e → ∃ e', e = .user e' ∧ May H (run H is).σ i rd.tf rd.t (env0 H) e') ∧
      ∀ e, Escapes H (run H is).σ i rd.tf rd.t (env0 H) e →
        (∃ e', r = .error (.user e') ∧ May H (run H is).σ i rd.tf rd.t (env0 H) e') ∧
        ((∀ e', May H (run H is).σ i rd.tf rd.t (env0 H) e' → e' = e) → r = .error (.user e)) := by
  obtain ⟨o, rfl, ho⟩ := ((run_inv H is).rds i rd h).ends hm r hr
  have ho := ho _ (Store.Le.refl _)
  constructor
  · intro e he
    cases o with
    | ok x => rw [Out.ofEnd, complete_async_ok] at he; cases he
    | error e' =>
      rw [Out.ofEnd, complete_threw] at he
      cases he
      exact ⟨e', rfl, ends_error H _ i rd.tf _ _ _ ho⟩
  · intro e he
    obtain ⟨e', rfl⟩ := escapes_fails H _ i rd.tf he o ho
    have hmay := ends_error H _ i rd.tf _ _ _ ho
    rw [Out.ofEnd, complete_threw]
    exact ⟨⟨e', rfl, hmay⟩, fun hu => by rw [hu e' hmay]⟩

/-- **The `failed` snippet** (async.ssr.error-failed), for every awaited render that has ended, in every state of the server: consider a
    boundary with a `failed` snippet and without a `pending` snippet that the render renders at any depth (`At`), whose content fails with `r`
    and with nothing else, and let `transformError` return `v` for `r`. Then

    * if the render has succeeded, its HTML has, at one place, the HTML of the `failed` snippet, rendered with `v` as its parameter: the
      boundary is this snippet, and nothing of its content;
    * if the render is rejected, it is with an exception of the template (`May`), and `r` is not one because of this boundary
      (only `transformError` and the snippet can make it fail). -/
theorem await_failed {i : Nat} {rd : Rd V} {res : Res V} (h : (run H is).rds[i]? = some rd) (hm : rd.mode = .async)
    (hr : rd.res = some res) {g : V → Except V V} (htf : rd.tf = some g) {x : Nat} {f p cs : T V} {env : Env V} {r v : V}
    (hat : At H (run H is).σ i rd.tf rd.t (env0 H) (.boundary true x f false p cs) env)
    (he : Escapes H (run H is).σ i rd.tf cs env r) (honly : ∀ r', May H (run H is).σ i rd.tf cs env r' → r' = r)
    (hg : g r = .ok v) :
    (∀ R, res = .ok R → ∃ y z, R.body = bodyOf y ∧ Inside z y ∧
      (den H i rd.tf (.boundary true x f false p cs) env).Ends H (run H is).σ (.ok z) ∧
      (den H i rd.tf f (upd env x (.val v))).Ends H (run H is).σ (.ok z)) ∧
    (∀ e, res = .error e → ∃ e', e = .user e' ∧ May H (run H is).σ i rd.tf rd.t (env0 H) e') ∧
    (∀ e, (den H i rd.tf (.boundary true x f false p cs) env).Ends H (run H is).σ (.error e) →
      May H (run H is).σ i rd.tf f (upd env x (.val v)) e) := by
  refine ⟨fun R hR => ?_, (await_rejects H is h hm hr).1, fun e hb =>
    ends_error H _ i rd.tf _ _ _ (boundary_failed H _ i rd.tf htf he honly hg hb)⟩
  obtain ⟨o, rfl, ho⟩ := ((run_inv H is).rds i rd h).ends hm res hr
  have ho := ho _ (Store.Le.refl _)
  cases o with
  | error e' => rw [Out.ofEnd, complete_threw] at hR; cases hR
  | ok y =>
    rw [Out.ofEnd, complete_async_ok] at hR
    cases hR
    obtain ⟨z, hz, hin⟩ := at_inside H _ i rd.tf hat y ho
    exact ⟨y, z, rfl, hin, hz, boundary_failed H _ i rd.tf htf he honly hg hz⟩

/-- **The `failed` snippet, also when several pieces of the content fail** (async.ssr.error-failed): as `await_failed`, without the condition
    that `r` is the only exception and without a condition on `transformError`. A render that has succeeded has, at the place of the
    boundary, the HTML of the `failed` snippet with the value of `transformError` for one of the exceptions of the content. -/
theorem await_failed_some {i : Nat} {rd : Rd V} {R : Api.RenderResult} (h : (run H is).rds[i]? = some rd) (hm : rd.mode = .async)
    (hr : rd.res = some (.ok R)) {g : V → Except V V} (htf : rd.tf = some g) {x : Nat} {f p cs : T V} {env : Env V} {r : V}
    (hat : At H (run H is).σ i rd.tf rd.t (env0 H) (.boundary true x f false p cs) env)
    (he : Escapes H (run H is).σ i rd.tf cs env r) :
    ∃ y z r' v, R.body = bodyOf y ∧ Inside z y ∧ May H (run H is).σ i rd.tf cs env r' ∧ g r' = .ok v ∧
      (den H i rd.tf f (upd env x (.val v))).Ends H (run H is).σ (.ok z) := by
  obtain ⟨o, hR, ho⟩ := ((run_inv H is).rds i rd h).ends hm _ hr
  have ho := ho _ (Store.Le.refl _)
  cases o with
  | error e' => rw [Out.ofEnd, complete_threw] at hR; cases hR
  | ok y =>
    rw [Out.ofEnd, complete_async_ok] at hR
    cases hR
    obtain ⟨z, hz, hin⟩ := at_inside H _ i rd.tf hat y ho
    obtain ⟨r', hmay, ⟨v, hv, hz'⟩ | ⟨e, _, h⟩⟩ := boundary_failed_some H _ i rd.tf htf he hz
    · exact ⟨y, z, r', v, rfl, hin, hmay, hv, hz'⟩
    · cases h

end

end SvelteSSR.Pkg08Async09
