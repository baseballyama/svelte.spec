/-
  Annex D.6 (SvelteRender), package 02-markup-08: text runs. The String of a run
  (markup.expression-tag.stringify, markup.expression-tag.nullish), the effect that evaluates it and the
  update of its `Text` node (markup.expression-tag.update), the run that reads no reactive value
  (markup.expression-tag.static), and the exception of an expression (markup.expression-tag.throws).

  Clause references: sec-evaluatetextrun, sec-stringifytextvalue, sec-expression-tag-runtime, sec-effects,
  sec-svelte-boundary, sec-updatereaction.
-/
import SvelteRender.Pkg02Markup08Order
import SvelteRender.Reactive
import SvelteRender.Identity
import SvelteRender.Oracle
import SvelteReactivity.Pkg07Reactivity06Sched

namespace SvelteRender.Pkg02Markup08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-! ## The String of a run -/

section
variable (C : RCtx V)

/-- The Strings of the parts of a text run (sec-evaluatetextrun): a text gives its value, and an expression
    gives StringifyTextValue of its value (sec-stringifytextvalue). -/
inductive Strings (sc : Scope V) : List TPart → List String → Prop
  | nil : Strings sc [] []
  | text {s : String} {ps : List TPart} {ss : List String} : Strings sc ps ss → Strings sc (.text s :: ps) (s :: ss)
  | expr {e : Js} {v : V} {s : String} {ps : List TPart} {ss : List String} : C.eval sc e = .ok v →
      C.text v = .ok s → Strings sc ps ss → Strings sc (.expr e :: ps) (s :: ss)

/-- **The text of a run is the texts and the converted values, in order, joined**
    (markup.expression-tag.stringify): the data of the `Text` node (`made_text`, `Piece.run`) is `str` exactly
    when every expression evaluates, every value is converted with StringifyTextValue, and `str` is the
    concatenation. -/
theorem run_string (sc : Scope V) : ∀ (ps : List TPart) (str : String),
    textRun C sc ps = .ok str ↔ ∃ ss, Strings C sc ps ss ∧ str = ss.foldr (· ++ ·) ""
  | [], str => by
    simp only [textRun]
    exact ⟨fun h => ⟨[], .nil, (E.pure_ok h).symm⟩, fun ⟨ss, h, e⟩ => by cases h; subst e; rfl⟩
  | .text s :: ps, str => by
    simp only [textRun]
    constructor
    · intro h
      obtain ⟨r, hr, h⟩ := E.bind_ok h
      obtain ⟨ss, h1, rfl⟩ := (run_string sc ps r).mp hr
      exact ⟨s :: ss, .text h1, (E.pure_ok h).symm⟩
    · rintro ⟨_, h, rfl⟩
      cases h with
      | text h => rw [(run_string sc ps _).mpr ⟨_, h, rfl⟩]; rfl
  | .expr e :: ps, str => by
    simp only [textRun]
    constructor
    · intro h
      obtain ⟨v, hv, h⟩ := E.bind_ok h
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨r, hr, h⟩ := E.bind_ok h
      obtain ⟨ss, h1, rfl⟩ := (run_string sc ps r).mp hr
      exact ⟨s :: ss, .expr hv hs h1, (E.pure_ok h).symm⟩
    · rintro ⟨_, h, rfl⟩
      cases h with
      | expr hv hs h => rw [hv]; show (C.text _ >>= _) = _; rw [hs, (run_string sc ps _).mpr ⟨_, h, rfl⟩]; rfl

variable {C}

theorem run_append (sc : Scope V) (qs : List TPart) : ∀ ps : List TPart,
    textRun C sc (ps ++ qs) = (do let a ← textRun C sc ps; let b ← textRun C sc qs; pure (a ++ b))
  | [] => by
    simp only [List.nil_append, textRun]
    cases textRun C sc qs with
    | error e => rfl
    | ok b => show _ = Except.ok ("" ++ b); simp
  | .text s :: ps => by
    simp only [List.cons_append, textRun, run_append sc qs ps]
    cases textRun C sc ps with
    | error e => rfl
    | ok a => cases textRun C sc qs with
      | error e => rfl
      | ok b => show Except.ok (s ++ (a ++ b)) = Except.ok (s ++ a ++ b); rw [String.append_assoc]
  | .expr e :: ps => by
    simp only [List.cons_append, textRun, run_append sc qs ps]
    cases C.eval sc e with
    | error e => rfl
    | ok v =>
      show (C.text v >>= _) = _
      cases h : C.text v with
      | error e => show _ = (do let a ← (C.text v >>= _); _); rw [h]; rfl
      | ok s =>
        show _ = (do let a ← (C.text v >>= _); _)
        rw [h]
        cases textRun C sc ps with
        | error e => rfl
        | ok a => cases textRun C sc qs with
          | error e => rfl
          | ok b => show Except.ok (s ++ (a ++ b)) = Except.ok (s ++ a ++ b); rw [String.append_assoc]

end

/-- **The conversion of a value is StringifyTextValue** (markup.expression-tag.stringify,
    sec-stringifytextvalue), for the operations that `render` takes from any runtime oracle (`ctxOf`): the empty
    String for `undefined` and `null`, and ToString of ECMA-262 for every other value. With `run_string` this
    is EvaluateTextRun of the run. -/
theorem stringify_value {H : Type} (O : JsOracle V H) (E : Env V H) (v : V) :
    ((O.typeOf v = .undefined ∨ O.typeOf v = .null) → (ctxOf O E).text v = .ok "") ∧
      (O.typeOf v ≠ .undefined → O.typeOf v ≠ .null → (ctxOf O E).text v = runO E (O.toStr (host []) v)) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · have : isNullish O v = true := by rcases h with h | h <;> simp [isNullish, h] <;> decide
    simp only [ctxOf, this, ite_true]; rfl
  · have : isNullish O v = false := by
      unfold isNullish
      cases h : O.typeOf v <;> first | rfl | exact absurd h h1 | exact absurd h h2
    simp only [ctxOf, this, Bool.false_eq_true, ite_false]

/-- **`undefined` and `null` render as the empty String** (markup.expression-tag.nullish), for the operations
    that `render` takes from any runtime oracle (`ctxOf`): a run with an expression whose value is `undefined`
    or `null` is the run without the expression. -/
theorem run_nullish {H : Type} (O : JsOracle V H) (E : Env V H) (sc : Scope V) (pre post : List TPart) (e : Js)
    {v : V} (he : (ctxOf O E).eval sc e = .ok v) (hv : O.typeOf v = .undefined ∨ O.typeOf v = .null) :
    textRun (ctxOf O E) sc (pre ++ .expr e :: post) = textRun (ctxOf O E) sc (pre ++ post) := by
  have ht : (ctxOf O E).text v = .ok "" := by
    have : isNullish O v = true := by rcases hv with h | h <;> simp [isNullish, h] <;> decide
    simp only [ctxOf, this, ite_true]; rfl
  have h1 : textRun (ctxOf O E) sc (.expr e :: post) = textRun (ctxOf O E) sc post := by
    simp only [textRun]
    rw [he]
    show ((ctxOf O E).text v >>= _) = _
    rw [ht]
    cases textRun (ctxOf O E) sc post with
    | error e => rfl
    | ok b => show Except.ok ("" ++ b) = _; simp
  rw [run_append, run_append, h1]

/-- **The value of an expression is inserted as text** (markup.expression-tag.no-html): the DOM of the
    instance of a run is one `Text` node with the String of the run as its data, whatever code points it
    has: no element and no parsed markup. -/
theorem run_is_text {P : Prog} {C : RCtx V} {sc : Scope V} {ps : List TPart} {x : Inst V}
    (h : Made P C sc (.text ps) x) : ∃ id str, dom x = [.text id str] ∧ textRun C sc ps = .ok str := by
  obtain ⟨id, s, rfl, he⟩ := made_text h
  exact ⟨id, s, rfl, he⟩

/-! ## The update of the `Text` node -/

section
variable {P : Prog} {C : RCtx V}

/-- **An update keeps the `Text` node and gives it the new String** (markup.expression-tag.update): in any
    fragment (the root, the content of an element, of a block, of a component), at any position. The kept
    identities of all nodes of the fragment, inside its elements too, are `uList_ownIds`. -/
theorem text_update {g : Nat} {cm : List Nat → Scope V → List RNode → R V (List (Inst V))}
    {cu : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V))} {sc : Scope V} :
    ∀ {ns : List RNode} {p : List Nat} {i : Nat} {is is' : List (Inst V)},
      uList P C g cm cu p i sc ns is = .ok is' → ∀ {j : Nat} {ps : List TPart}, ns[j]? = some (.text ps) →
        ∃ id s s', is[j]? = some (.text id s) ∧ is'[j]? = some (.text id s') ∧ textRun C sc ps = .ok s'
  | [], _, _, _, _, _, _, _, hj => by simp at hj
  | n :: ns, p, i, is, is', h, j, ps, hj => by
    cases is with
    | nil => simp only [uList] at h; cases h
    | cons x xs =>
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
        subst hj
        cases x <;> simp only [uNode] at ha
        case text id s =>
          obtain ⟨s', hs, ha⟩ := E.bind_ok ha
          cases E.pure_ok ha
          exact ⟨id, s, s', rfl, rfl, hs⟩
        all_goals cases ha
      | succ j => simpa using text_update hb (j := j) (by simpa using hj)

mutual
/-- The `Text` nodes of text runs of an instance with their data (sec-expression-tag-runtime). -/
def texts : Inst V → List (NodeId × String)
  | .text id s => [(id, s)]
  | .elem _ _ _ _ cs => textsL cs
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .dyn _ c | .boundary _ c => textsL c
  | .each items _ fb => textsL items ++ textsL fb
  | _ => []
/-- `texts` for a list of instances (sec-expression-tag-runtime). -/
def textsL : List (Inst V) → List (NodeId × String)
  | [] => []
  | x :: xs => texts x ++ textsL xs
end

/-- The `Text` nodes whose data an update sets (markup.expression-tag.update): those that were there before,
    with another data; a node whose data does not differ is not written. -/
def textWrites (old new : List (Inst V)) : List (NodeId × String) :=
  (textsL new).filter fun p => match (textsL old).lookup p.1 with
    | some s => s != p.2
    | none => false

/-- The data of a kept `Text` node is set to the new String of its run if and only if it differs
    (markup.expression-tag.update). -/
theorem text_written {old new : List (Inst V)} {id : NodeId} {s s' : String}
    (ho : (textsL old).lookup id = some s) (hn : (id, s') ∈ textsL new) :
    (id, s') ∈ textWrites old new ↔ s ≠ s' := by
  simp [textWrites, hn, ho]

end

/-! ## The effect of a run -/

/-- The program that runs `p` and then, from its result, another one (sec-get). -/
def rdBind {V α β : Type} : Rd V α → (α → Rd V β) → Rd V β
  | .pure a, k => k a
  | .read s r, k => .read s (fun v => rdBind (r v) k)

theorem rdBind_eval {α β : Type} (o : SvelteReactivity.Sig → V) (k : α → Rd V β) : ∀ p : Rd V α,
    (rdBind p k).eval o = (k (p.eval o)).eval o
  | .pure _ => rfl
  | .read s r => rdBind_eval o k (r (o s))

/-- **The function of the effect of a text run** (markup.expression-tag.update, sec-evaluatetextrun): it
    evaluates the expressions of the run in order, each with its reads (`site`), converts each value, and
    joins the Strings. It ends at the first exception. -/
def runRd (text : V → R V String) (site : Js → Rd V (R V V)) : List TPart → Rd V (R V String)
  | [] => .pure (.ok "")
  | .text s :: ps => rdBind (runRd text site ps) fun r => .pure (r.map (s ++ ·))
  | .expr e :: ps => rdBind (site e) fun r => match r with
    | .error w => .pure (.error w)
    | .ok v => match text v with
      | .error w => .pure (.error w)
      | .ok s => rdBind (runRd text site ps) fun r => .pure (r.map (s ++ ·))

/-- The effect of a run computes EvaluateTextRun of the run in the state that it reads
    (markup.expression-tag.stringify, markup.expression-tag.update). -/
theorem runRd_eval (C : RCtx V) (site : Js → Rd V (R V V)) (sc : Scope V) (o : SvelteReactivity.Sig → V) :
    ∀ ps, (runRd C.text site ps).eval o = textRun (withEval C fun _ e => (site e).eval o) sc ps
  | [] => rfl
  | .text s :: ps => by
    simp only [runRd, rdBind_eval, Rd.eval, runRd_eval C site sc o ps, textRun]
    cases textRun (withEval C fun _ e => (site e).eval o) sc ps <;> rfl
  | .expr e :: ps => by
    simp only [runRd, rdBind_eval, textRun]
    cases (site e).eval o with
    | error w => rfl
    | ok v =>
      dsimp only
      show _ = (C.text v >>= _)
      cases C.text v with
      | error w => rfl
      | ok s =>
        simp only [rdBind_eval, Rd.eval, runRd_eval C site sc o ps]
        show _ = (textRun (withEval C fun _ e => (site e).eval o) sc ps >>= _)
        cases textRun (withEval C fun _ e => (site e).eval o) sc ps <;> rfl

section
variable [Inhabited V] [DecidableEq V]
open SvelteReactivity (Graph St Sig Reachable flush trueVal oracle)

/-- **After a flush the String of a run is that of the current state** (markup.expression-tag.update): let
    effect `x` be the effect of the run `ps`. When a flush of a reachable state ends normally, whatever was
    written before it, the String that the last run of `x` computed, from the values that it read then, is
    EvaluateTextRun of the run with the current values of the signals. So a change of a dependency that
    changes the String makes the effect run again; with `text_update` and `text_written`, that String is the
    data of the same `Text` node. -/
theorem run_effect {G : Graph V} (hg : G.Acyclic) (hrm : G.Std) (C : RCtx V) (site : Js → Rd V (R V V))
    (sc : Scope V) (ps : List TPart) {st st' : St V} (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st')
    {x : Nat} (hx : x < G.nEff) (he : G.eff x = (runRd C.text site ps).toEff) (hs : served st' x = true) :
    (runRd C.text site ps).eval (oracle (st'.effDeps x)) =
      textRun (withEval C fun _ e => (site e).eval (trueVal G st'.src)) sc ps := by
  rw [effect_output_current hg hrm hr n hf hx he hs, runRd_eval]

/-- After a flush, the values that the last run of the effect read are the current values of its dependencies
    (markup.expression-tag.update). `run_again` says that the effect ran for it. -/
theorem run_dependency_change {G : Graph V} (hg : G.Acyclic) (hrm : G.Std) {st st' : St V}
    (hr : Reachable G st) (n : Nat) (hf : flush G n st = .ok st') {x : Nat} (hx : x < G.nEff)
    (hs : served st' x = true) : ∀ d ∈ st'.effDeps x, d.val = trueVal G st'.src d.sig := by
  obtain ⟨h1, h2, h3, h4⟩ := served_parts hs
  exact fun d hd => ((SvelteReactivity.no_lost_updates hg hrm hr n hf x hx h1 h2 h3 h4).2.2.1 d hd).2.1

/-! ### A run without a reactive value -/

omit [Inhabited V] [DecidableEq V] in
/-- When no expression of a run reads a signal, neither does the effect of the run
    (markup.expression-tag.static). -/
theorem runRd_static (text : V → R V String) (site : Js → Rd V (R V V)) : ∀ ps : List TPart,
    (∀ e, .expr e ∈ ps → ∃ r, site e = .pure r) → (runRd text site ps).toEff = .done := by
  have key : ∀ ps : List TPart, (∀ e, .expr e ∈ ps → ∃ r, site e = .pure r) →
      ∃ r, runRd text site ps = .pure r := by
    intro ps
    induction ps with
    | nil => exact fun _ => ⟨_, rfl⟩
    | cons q ps ih =>
      intro h
      obtain ⟨r, hr⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      cases q with
      | text s => exact ⟨r.map (s ++ ·), by simp only [runRd, hr, rdBind]⟩
      | expr e =>
        obtain ⟨q, hq⟩ := h e (List.mem_cons_self ..)
        simp only [runRd, hq, rdBind, hr]
        cases q with
        | error w => exact ⟨_, rfl⟩
        | ok v => dsimp only; cases text v with
          | error w => exact ⟨_, rfl⟩
          | ok s => exact ⟨_, rfl⟩
  intro ps h
  obtain ⟨r, hr⟩ := key ps h
  rw [hr]; rfl

open SvelteReactivity.Pkg07Reactivity06 (Hist Path Micro Met Tr InFlush creates createdIn outState RunRec
  rerun_needs_change runReads execTrail tracked flush_steps inFlush_why Good1 path_good)

/-- The history knows no read of effect `e`, neither now nor in the record of an earlier run. -/
def NoReads (e : Nat) (H : Hist) : Prop := H.reads e = [] ∧ ∀ r ∈ H.runs, r.eff = e → r.reads = []

theorem path_noReads {G : Graph V} {e : Nat} (he : G.eff e = .done) {L : List (Tr V)} {a b : Hist × St V}
    (p : Path G L a b) : NoReads e a.1 → NoReads e b.1 := by
  induction p with
  | nil _ => exact id
  | @cons l a b c L hm _ ih =>
    refine fun h => ih ?_
    cases hm with
    | check H st x => dsimp only; split <;> exact h
    | run H st x w _ _ =>
      refine ⟨?_, fun r hr hre => ?_⟩
      · dsimp only; rw [SvelteReactivity.fset_apply]
        split
        · rename_i hxe; subst hxe; simp [runReads, he, execTrail, tracked]
        · exact h.1
      · rcases List.mem_append.mp hr with hr | hr
        · exact h.2 r hr hre
        · rw [List.mem_singleton] at hr; subst hr
          dsimp only at hre ⊢; subst hre; exact h.1
    | create H st x _ _ =>
      refine ⟨?_, h.2⟩
      dsimp only; rw [SvelteReactivity.fset_apply]; split
      · rfl
      · exact h.1
    | _ => exact h

/-! ### A run whose dependency changes -/

theorem path_deps {G : Graph V} {x : Nat} {L : List (Tr V)} {a b : Hist × St V} (p : Path G L a b) :
    ∃ new, b.1.runs = a.1.runs ++ new ∧
      ((∃ r ∈ new, r.eff = x) ∨ b.2.effDeps x = a.2.effDeps x ∨ b.2.effDeps x = []) := by
  induction p with
  | nil _ => exact ⟨[], by simp, .inr (.inl rfl)⟩
  | @cons l a b c L hm _ ih =>
    obtain ⟨new, hnew, h⟩ := ih
    have h1 : ∃ n1, b.1.runs = a.1.runs ++ n1 ∧
        ((∃ r ∈ n1, r.eff = x) ∨ b.2.effDeps x = a.2.effDeps x ∨ b.2.effDeps x = []) := by
      cases hm with
      | set H st i v => exact ⟨[], by simp, .inr (.inl (by rw [(SvelteReactivity.set_ds G st i v).2.2.2.2.2.1]))⟩
      | get H st s => exact ⟨[], by simp, .inr (.inl rfl)⟩
      | check H st e =>
        refine ⟨[], by dsimp only; split <;> simp, .inr (.inl ?_)⟩
        dsimp only; unfold SvelteReactivity.isDirtyEff
        split
        · rfl
        · rfl
        · dsimp only; split <;> rfl
      | run H st e w _ _ =>
        refine ⟨_, rfl, ?_⟩
        by_cases hx : x = e
        · exact .inl ⟨_, List.mem_singleton_self _, hx.symm⟩
        · exact .inr (.inl (SvelteReactivity.runEff_frame G e st x hx).1)
      | create H st e _ _ =>
        refine ⟨[], by simp, .inr ?_⟩
        simp only [SvelteReactivity.fresh, SvelteReactivity.fset_apply]
        split
        · exact .inr rfl
        · exact .inl rfl
      | destroy H st st' e _ _ hd _ _ _ _ _ => exact ⟨[], by simp, .inr (.inl (by rw [hd]))⟩
      | suspend H st st' e _ _ hd _ _ _ _ _ =>
        refine ⟨[], by simp, .inr ?_⟩
        dsimp only; rw [hd, SvelteReactivity.fset_apply]
        split
        · exact .inr rfl
        · exact .inl rfl
      | resume H st e _ => exact ⟨[], by simp, .inr (.inl rfl)⟩
      | other H st st' ha => exact ⟨[], by simp, .inr (.inl (by rw [ha.effDeps]))⟩
    obtain ⟨n1, e1, h1⟩ := h1
    refine ⟨n1 ++ new, by rw [hnew, e1, List.append_assoc], ?_⟩
    rcases h with ⟨r, hr, he⟩ | h | h
    · exact .inl ⟨r, List.mem_append_right _ hr, he⟩
    · rcases h1 with ⟨r, hr, he⟩ | h1 | h1
      · exact .inl ⟨r, List.mem_append_left _ hr, he⟩
      · exact .inr (.inl (h.trans h1))
      · exact .inr (.inr (h.trans h1))
    · exact .inr (.inr h)

/-- The state after writes to sources (sec-set). -/
def writes (G : Graph V) (st : St V) (ws : List (Nat × V)) : St V :=
  ws.foldl (fun st w => SvelteReactivity.set G st w.1 w.2) st

theorem writes_keep (G : Graph V) : ∀ (ws : List (Nat × V)) (st : St V),
    (writes G st ws).effDeps = st.effDeps ∧ (writes G st ws).log = st.log
  | [], _ => ⟨rfl, rfl⟩
  | w :: ws, st => by
    have := writes_keep G ws (SvelteReactivity.set G st w.1 w.2)
    exact ⟨this.1.trans (SvelteReactivity.set_ds G st w.1 w.2).2.2.2.2.2.1,
      this.2.trans (SvelteReactivity.set_log G st w.1 w.2)⟩

theorem writes_reachable {G : Graph V} : ∀ (ws : List (Nat × V)) {st : St V}, Reachable G st →
    Reachable G (writes G st ws)
  | [], _, h => h
  | w :: ws, _, h => writes_reachable ws (.set w.1 w.2 h)

/-- **When a dependency of the effect of a run changes, the run is evaluated again**
    (markup.expression-tag.update): let `st'` be the state after a flush, `d` a dependency of the effect `x`
    there (with the value that its last run read), and `st''` the state after any writes and the next flush.
    When the value of `d` is not the same any more, that flush ran `x`: `x` is among the runs that it adds to
    the log. By `run_effect` the String of this run is that of the current state. -/
theorem run_again {α : Type} {G : Graph V} (hg : G.Acyclic) (hrm : G.Std) {st st' st'' : St V}
    (hr : Reachable G st) {n m : Nat} (hf : flush G n st = .ok st') (ws : List (Nat × V))
    (hf' : flush G m (writes G st' ws) = .ok st'') {x : Nat} (hx : x < G.nEff) {q : Rd V α}
    (he : G.eff x = q.toEff) (hs : served st' x = true) (hs' : served st'' x = true)
    {d : SvelteReactivity.Dep V} (hd : d ∈ st'.effDeps x)
    (hv : trueVal G st''.src d.sig ≠ trueVal G st'.src d.sig) :
    ∃ new, st''.log = st'.log ++ new ∧ x ∈ new := by
  have hr1 : Reachable G st' := .flushOk n hr hf
  have hr2 := writes_reachable ws hr1
  obtain ⟨H, hm⟩ := SvelteReactivity.Pkg07Reactivity06.Met.of_reachable hrm hr2
  obtain ⟨L, H', p, _⟩ := flush_steps G m (writes G st' ws) H
  have ho : outState (flush G m (writes G st' ws)) = st'' := by rw [hf']; rfl
  rw [ho] at p
  have hl := (hm.good hg hrm).log
  have hl' := ((hm.path p).good hg hrm).log
  obtain ⟨new, e, h⟩ := path_deps (x := x) p
  dsimp only at e h
  refine ⟨new.map (·.eff), by rw [← hl', e, List.map_append, hl, (writes_keep G ws st').2], ?_⟩
  rcases h with ⟨r, hrm', rfl⟩ | h | h
  · exact List.mem_map.mpr ⟨r, hrm', rfl⟩
  · rw [(writes_keep G ws st').1] at h
    have a1 := run_dependency_change hg hrm hr n hf hx hs d hd
    have a2 := run_dependency_change hg hrm hr2 m hf' hx hs' d (by rw [h]; exact hd)
    exact absurd (a2.symm.trans a1) hv
  · exfalso
    obtain ⟨b1, b2, b3, b4⟩ := served_parts hs'
    have hp := (SvelteReactivity.no_lost_updates hg hrm hr2 m hf' x hx b1 b2 b3 b4).2.2.2.1
    cases q with
    | read s k =>
      have := (hp s (by rw [he, Rd.pre_toEff]; simp [Rd.reads])).1
      rw [h] at this; simp [SvelteReactivity.lookup] at this
    | pure r =>
      obtain ⟨H1, hm1⟩ := SvelteReactivity.Pkg07Reactivity06.Met.of_reachable hrm hr1
      have h0 : NoReads x H1 := by
        obtain ⟨vals, L, p⟩ := hm1
        exact path_noReads he p ⟨rfl, fun r hr => by simp [Hist.init] at hr⟩
      have hdp := (hm1.good hg hrm).deps x
      cases hc : H1.cut x with
      | true => rw [hdp.1 hc] at hd; cases hd
      | false =>
        have := hdp.2 hc
        rw [h0.1] at this
        have hmem : d.sig ∈ SvelteReactivity.sigs (st'.effDeps x) := List.mem_map.mpr ⟨d, hd, rfl⟩
        rw [this] at hmem; simp [SvelteReactivity.Pkg07Reactivity06.firsts] at hmem

/-- **A run without a reactive value is evaluated at instantiation, and no write updates it** (markup.expression-tag.static):
    let no expression of the run read a signal (`runRd_static`). In every state that the machine meets,
    whatever was written before, the runs that a flush adds to the log contain no second run of the effect
    since it was created: each one is the first evaluation after an instantiation. And once it has run, a
    visit of the effect does not run it. -/
theorem run_static {G : Graph V} (hg : G.Acyclic) (hrm : G.Std) {e : Nat} (he : G.eff e = .done) {H : Hist}
    {st : St V} (h : Met G H st) :
    (∀ n, ∃ new : List RunRec, (outState (flush G n st)).log = st.log ++ new.map (·.eff) ∧
      ∀ r ∈ new, r.eff = e → r.again = false) ∧
    (H.ran e = true → (SvelteReactivity.visit G st e).log = st.log) := by
  have h0 : NoReads e H := by
    obtain ⟨vals, L, p⟩ := h
    exact path_noReads he p ⟨rfl, fun r hr => by simp [Hist.init] at hr⟩
  refine ⟨fun n => ?_, fun hran => ?_⟩
  · have hgd := h.good hg hrm
    have hg0 : Good1 G H.noResume st := by
      refine ⟨hgd.core, hgd.known, fun x hx => hgd.why x ?_, fun x hx => hgd.made x ?_, hgd.deps, hgd.runs,
        hgd.log⟩ <;>
      · unfold Hist.noResume at hx; dsimp only at hx; split at hx
        · cases hx
        · exact hx
    have hw0 : ∀ x, H.noResume.why x ≠ some .resumed := by
      intro x hx; unfold Hist.noResume at hx; dsimp only at hx; split at hx
      · cases hx
      · contradiction
    obtain ⟨L, H', p, hf⟩ := flush_steps G n st H.noResume
    obtain ⟨_, new, e1, w1⟩ := inFlush_why p hf hw0
    have hg' := path_good hg hrm p hg0
    have hr' : NoReads e H' := path_noReads he p h0
    dsimp only at e1 hg'
    refine ⟨new, ?_, fun r hr hre => ?_⟩
    · rw [← hg'.log, e1, List.map_append]
      congr 1
      exact hgd.log
    · have hm : r ∈ H'.runs := by rw [e1]; exact List.mem_append_right _ hr
      obtain ⟨h1, h2⟩ := hg'.runs r hm
      cases hw : r.why with
      | created => exact h1 hw
      | resumed => exact absurd hw (w1 r hr)
      | checked =>
        refine (h2 hw).resolve_right ?_
        rintro ⟨s, hs, _⟩
        rw [hr'.2 r hm hre] at hs; cases hs
  · exact (rerun_needs_change hg hrm h hran (fun s hs => by rw [h0.1] at hs; cases hs)).2

end

end SvelteRender.Pkg02Markup08
