/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): which listeners a dispatch calls, in which order
  (`reach_turn`, `plan_mem`, `plan_capture`), and what one call of a listener does (`run_accepts`,
  `run_rejects`, `run_frame`). See SvelteLegacy/Pkg91AnnexBLegacy09.lean.
-/
import SvelteLegacy.Pkg91AnnexBLegacy09

namespace SvelteLegacy.Pkg91AnnexBLegacy09

/-! ## Calls in the log -/

/-- The listener that made a call. -/
def Obs.caller : Obs → Option Lid
  | .call id .. => some id
  | .typeError id => some id
  | _ => none

/-- The calls of the handler of the listener `id` in a log. -/
def callsOf (id : Lid) (log : List Obs) : List Obs := log.filter fun o => decide (o.caller = some id)

theorem callsOf_append (id : Lid) (a b : List Obs) :
    callsOf id (a ++ b) = callsOf id a ++ callsOf id b := by simp [callsOf]

/-! ## One call of a listener -/

/-- What a part of a call of the listener `l` leaves unchanged: the stop flags are not unset, the stop
    immediate propagation flag implies the stop propagation flag, and the log grows by observations of
    which only those of `id := l.id` are calls. -/
structure Grows (id : Lid) (d d' : DSt) : Prop where
  stop : d.stop = true → d'.stop = true
  imm : (d.imm = true → d.stop = true) → d'.imm = true → d'.stop = true
  log : ∃ new, d'.st.log = d.st.log ++ new ∧ ∀ o ∈ new, o.caller = none ∨ o.caller = some id
  lis : d'.st.lis = d.st.lis
  insts : d'.st.insts = d.st.insts
  users : d'.st.users = d.st.users

theorem Grows.refl (id : Lid) (d : DSt) : Grows id d d :=
  ⟨fun h => h, fun h => h, ⟨[], by simp, by simp⟩, rfl, rfl, rfl⟩

theorem Grows.trans {id : Lid} {a b c : DSt} (h : Grows id a b) (h' : Grows id b c) : Grows id a c := by
  obtain ⟨n, hn, hn'⟩ := h.log
  obtain ⟨m, hm, hm'⟩ := h'.log
  refine ⟨fun x => h'.stop (h.stop x), fun x => h'.imm (h.imm x), ⟨n ++ m, by rw [hm, hn]; simp, ?_⟩,
    h'.lis.trans h.lis, h'.insts.trans h.insts, h'.users.trans h.users⟩
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hn' o ho
  · exact hm' o ho

theorem grows_out (id : Lid) (d : DSt) (o : Obs) (h : o.caller = none ∨ o.caller = some id) :
    Grows id d (d.out o) :=
  ⟨fun h => h, fun h => h, ⟨[o], rfl, by simpa using h⟩, rfl, rfl, rfl⟩

theorem grows_stmt (P : Prog) (ev : Event) (l : Lis) (d : DSt) (s : Stmt) : Grows l.id d (stmt P ev l d s) := by
  cases s with
  | read x => exact grows_out _ _ _ (.inl rfl)
  | prevented => exact grows_out _ _ _ (.inl rfl)
  | _ => exact ⟨by simp [stmt, prevent], by simp [stmt, prevent], ⟨[], by simp [stmt, prevent], by simp⟩,
      rfl, rfl, rfl⟩

theorem grows_foldl {α : Type} (id : Lid) (f : DSt → α → DSt) (hf : ∀ d a, Grows id d (f d a)) :
    ∀ (as : List α) (d : DSt), Grows id d (as.foldl f d)
  | [], d => .refl id d
  | a :: as, d => (hf d a).trans (grows_foldl id f hf as (f d a))

theorem grows_callFn (P : Prog) (ev : Event) (l : Lis) (u : Nat) (d : DSt) :
    Grows l.id d (callFn P ev l u d) :=
  (grows_out l.id d _ (.inr rfl)).trans (grows_foldl l.id _ (fun d s => grows_stmt P ev l d s) _ _)

theorem grows_callVal (P : Prog) (ev : Event) (l : Lis) (v : Val) (d : DSt) :
    Grows l.id d (callVal P ev l v d) := by
  cases v with
  | undef => exact .refl _ _
  | null => exact .refl _ _
  | fn u => exact grows_callFn P ev l u d
  | bool b => exact grows_out _ _ _ (.inr rfl)
  | str s => exact grows_out _ _ _ (.inr rfl)

theorem grows_act (P : Prog) (ev : Event) (l : Lis) (fr : Option Val) (h : HE) (d : DSt) (a : Act) :
    Grows l.id d (act P ev l fr h d a) := by
  cases a with
  | call => exact grows_callVal P ev l _ d
  | _ => exact ⟨by simp [act, prevent], by simp [act, prevent], ⟨[], by simp [act, prevent], by simp⟩,
      rfl, rfl, rfl⟩

theorem run_grows (P : Prog) (ev : Event) (d : DSt) (l : Lis) : Grows l.id d (run P ev d l) := by
  unfold run
  split
  · split
    · exact .refl _ _
    · refine Grows.trans ?_ (grows_foldl l.id _ (fun d a => grows_act P ev l _ _ d a) _ _)
      split
      · exact ⟨fun h => h, fun h => h, ⟨[], by simp, by simp⟩, rfl, rfl, rfl⟩
      · exact .refl _ _
  · exact ⟨fun h => h, fun h => h, ⟨[], by simp, by simp⟩, rfl, rfl, rfl⟩
  · exact grows_callFn P ev l _ d

/-- Calling other listeners adds no call of `id`. -/
theorem runs_other (P : Prog) (ev : Event) (id : Lid) : ∀ (ls : List Lis) (d : DSt),
    (∀ l ∈ ls, l.id ≠ id) → callsOf id (ls.foldl (run P ev) d).st.log = callsOf id d.st.log
  | [], _, _ => rfl
  | l :: ls, d, h => by
    rw [List.foldl_cons, runs_other P ev id ls _ fun x hx => h x (.tail _ hx)]
    obtain ⟨new, h1, h2⟩ := (run_grows P ev d l).log
    rw [h1, callsOf_append]
    have : callsOf id new = [] := by
      unfold callsOf
      rw [List.filter_eq_nil_iff]
      intro o ho
      rcases h2 o ho with e | e <;> simp [e, h l (.head _)]
    simp [this]

/-- The function `u` is called once, with the target of the listener as this value and the event as the
    only argument; its statements call no handler. -/
theorem callFn_log (P : Prog) (ev : Event) (l : Lis) (u : Nat) (d : DSt) :
    callsOf l.id (callFn P ev l u d).st.log =
      callsOf l.id d.st.log ++ [.call l.id u l.tgt [.event] (phaseOf ev l)] := by
  have key : ∀ (ss : List Stmt) (d : DSt),
      callsOf l.id (ss.foldl (stmt P ev l) d).st.log = callsOf l.id d.st.log := by
    intro ss
    induction ss with
    | nil => intro d; rfl
    | cons s ss ih =>
      intro d
      rw [List.foldl_cons, ih]
      cases s <;> simp [stmt, prevent, DSt.out, callsOf, Obs.caller]
  unfold callFn
  rw [key]
  simp [DSt.out, callsOf, Obs.caller]

/-- The handler of the listener does something for the event (sec-ondirectivehandler steps 7 to 9):
    `once` was not used up, `self` and `trusted` accept the event. -/
structure Accepts (mods : List Modifier) (ev : Event) (l : Lis) (d : DSt) : Prop where
  once : Modifier.once ∈ mods → l.id ∉ d.st.used
  self : Modifier.self ∈ mods → ev.target = l.tgt
  trusted : Modifier.trusted ∈ mods → ev.trusted = true

/-- What the call `Call(f, t, « event »)` adds to the log: nothing for undefined and null, a call for a
    function, and otherwise a TypeError (sec-ondirectivehandler step 2). -/
def callObs (ev : Event) (l : Lis) : Val → List Obs
  | .undef | .null => []
  | .fn u => [.call l.id u l.tgt [.event] (phaseOf ev l)]
  | _ => [.typeError l.id]

theorem callVal_log (P : Prog) (ev : Event) (l : Lis) (v : Val) (d : DSt) :
    callsOf l.id (callVal P ev l v d).st.log = callsOf l.id d.st.log ++ callObs ev l v := by
  cases v with
  | fn u => exact callFn_log P ev l u d
  | _ => simp [callVal, callObs, callsOf, DSt.out, Obs.caller]

/-- The state in which an accepted handler calls the value of its handler expression: the event methods of
    the modifiers have been called, no variable has changed. -/
structure Ready (P : Prog) (mods : List Modifier) (ev : Event) (l : Lis) (d d' : DSt) : Prop where
  vars : d'.st.vars = d.st.vars
  log : d'.st.log = d.st.log
  canceled : d'.canceled =
    (d.canceled || (decide (Modifier.preventDefault ∈ mods) && (ev.cancelable && !l.isPassive P)))
  stop : d'.stop = (d.stop || decide (Modifier.stopPropagation ∈ mods) ||
    decide (Modifier.stopImmediatePropagation ∈ mods))
  imm : d'.imm = (d.imm || decide (Modifier.stopImmediatePropagation ∈ mods))

/-- An accepted event: the listener calls the value of its handler expression, evaluated then. -/
theorem run_accepts (P : Prog) (ev : Event) (d : DSt) (l : Lis) (mods : List Modifier) (fr : Option Val)
    (h : HE) (hb : l.body = .on (innerHandler mods) (decide (Modifier.once ∈ mods)) fr h)
    (ha : Accepts mods ev l d) :
    ∃ d', Ready P mods ev l d d' ∧ run P ev d l = callVal P ev l (fr.getD (h.eval d.st.vars)) d' := by
  have hc : (decide (Modifier.once ∈ mods) && d.st.used.contains l.id) = false := by
    by_cases ho : Modifier.once ∈ mods <;> simp [ho]
    exact ha.once ho
  unfold run
  rw [hb]
  simp only [hc, Bool.false_eq_true, ite_false]
  generalize hd0 : (if (decide (Modifier.once ∈ mods)) = true then
    { d with st := { d.st with used := l.id :: d.st.used } } else d) = d0
  have e1 : d0.st.vars = d.st.vars := by subst hd0; split <;> rfl
  have e2 : d0.st.log = d.st.log := by subst hd0; split <;> rfl
  have e3 : d0.canceled = d.canceled := by subst hd0; split <;> rfl
  have e4 : d0.stop = d.stop := by subst hd0; split <;> rfl
  have e5 : d0.imm = d.imm := by subst hd0; split <;> rfl
  have hne : innerHandler mods ⟨decide (ev.target = l.tgt), ev.trusted⟩ =
      (if decide (Modifier.preventDefault ∈ mods) then [Act.preventDefault] else []) ++
      (if decide (Modifier.stopImmediatePropagation ∈ mods) then [Act.stopImmediatePropagation]
        else []) ++
      (if decide (Modifier.stopPropagation ∈ mods) then [Act.stopPropagation] else []) ++
      [Act.call] := by
    apply innerHandler_shape
    have hs := ha.self
    have ht := ha.trusted
    simp only [innerHandler]
    by_cases h1 : Modifier.stopPropagation ∈ mods <;>
    by_cases h2 : Modifier.stopImmediatePropagation ∈ mods <;>
    by_cases h3 : Modifier.preventDefault ∈ mods <;>
    by_cases h4 : Modifier.self ∈ mods <;>
    by_cases h5 : Modifier.trusted ∈ mods <;> simp_all
  rw [hne, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, act]
  by_cases h1 : Modifier.stopPropagation ∈ mods <;>
  by_cases h2 : Modifier.stopImmediatePropagation ∈ mods <;>
  by_cases h3 : Modifier.preventDefault ∈ mods <;>
  · simp only [h1, h2, h3, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
      List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, act, prevent]
    refine ⟨_, ?_, by rw [e1]⟩
    constructor <;> simp [e1, e2, e3, e4, e5, h1, h2, h3]

/-- A rejected event: the listener does nothing that is observable. -/
theorem run_rejects (P : Prog) (ev : Event) (d : DSt) (l : Lis) (mods : List Modifier) (fr : Option Val)
    (h : HE) (hb : l.body = .on (innerHandler mods) (decide (Modifier.once ∈ mods)) fr h)
    (ha : ¬Accepts mods ev l d) :
    (run P ev d l).st.log = d.st.log ∧ (run P ev d l).st.vars = d.st.vars ∧
      (run P ev d l).stop = d.stop ∧ (run P ev d l).imm = d.imm ∧
      (run P ev d l).canceled = d.canceled := by
  unfold run
  rw [hb]
  simp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rename_i hc
    have hn : innerHandler mods ⟨decide (ev.target = l.tgt), ev.trusted⟩ = [] := by
      by_cases h4 : Modifier.self ∈ mods ∧ ev.target ≠ l.tgt
      · exact self_rejects mods h4.1 _ (by simp [h4.2])
      · by_cases h5 : Modifier.trusted ∈ mods ∧ ev.trusted = false
        · simp [innerHandler, h5.1, h5.2]
        · exfalso
          apply ha
          refine ⟨fun ho hu => hc (by simp [ho, hu]), fun hs => ?_, fun ht => ?_⟩
          · exact Classical.byContradiction fun hx => h4 ⟨hs, hx⟩
          · cases e : ev.trusted with
            | true => rfl
            | false => exact (h5 ⟨ht, e⟩).elim
    rw [hn]
    simp only [List.foldl_nil]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The dispatch -/

/-- The listeners of a dispatch in the order in which the DOM invokes them when no listener stops the
    propagation. -/
def plan (P : Prog) (st : St) (ev : Event) : List Lis := (groups P st ev).flatten

/-- The state at the start of a dispatch. -/
def start (st : St) : DSt := ⟨st, false, false, false⟩

theorem runs_stop (P : Prog) (ev : Event) : ∀ (ls : List Lis) (d : DSt),
    d.stop = true → (ls.foldl (run P ev) d).stop = true
  | [], _, h => h
  | l :: ls, d, h => runs_stop P ev ls _ ((run_grows P ev d l).stop h)

theorem runs_wf (P : Prog) (ev : Event) : ∀ (ls : List Lis) (d : DSt), (d.imm = true → d.stop = true) →
    (ls.foldl (run P ev) d).imm = true → (ls.foldl (run P ev) d).stop = true
  | [], _, h => h
  | l :: ls, d, h => runs_wf P ev ls _ ((run_grows P ev d l).imm h)

theorem run_imm (P : Prog) (ev : Event) (d : DSt) (l : Lis) (h : d.imm = true) :
    (run P ev d l).imm = true := by
  have hs : ∀ (ss : List Stmt) (d : DSt), d.imm = true → (ss.foldl (stmt P ev l) d).imm = true := by
    intro ss
    induction ss with
    | nil => intro d h; exact h
    | cons s ss ih => intro d h; exact ih _ (by cases s <;> simp [stmt, prevent, DSt.out, h])
  have hv : ∀ v (d : DSt), d.imm = true → (callVal P ev l v d).imm = true := by
    intro v d h
    cases v <;> first | exact h | exact hs _ _ h
  have ha : ∀ fr he (as : List Act) (d : DSt), d.imm = true →
      (as.foldl (act P ev l fr he) d).imm = true := by
    intro fr he as
    induction as with
    | nil => intro d h; exact h
    | cons a as ih =>
      intro d h
      refine ih _ ?_
      cases a with
      | call => exact hv _ _ h
      | _ => simp [act, prevent, h]
  unfold run
  split
  · split
    · exact h
    · exact ha _ _ _ _ (by split <;> exact h)
  · exact h
  · exact hs _ _ h

theorem runs_imm (P : Prog) (ev : Event) : ∀ (ls : List Lis) (d : DSt),
    d.imm = true → (ls.foldl (run P ev) d).imm = true
  | [], _, h => h
  | l :: ls, d, h => runs_imm P ev ls _ (run_imm P ev d l h)

/-- Listeners of one node, up to a point where the stop immediate propagation flag is not set. -/
theorem invokeL_runs (P : Prog) (ev : Event) : ∀ (ls : List Lis) (d : DSt),
    (ls.foldl (run P ev) d).imm = false → ls.foldl (invokeL P ev) d = ls.foldl (run P ev) d
  | [], _, _ => rfl
  | l :: ls, d, h => by
    have hd : d.imm = false := by
      cases hd : d.imm with
      | false => rfl
      | true => rw [runs_imm P ev (l :: ls) d hd] at h; cases h
    have : invokeL P ev d l = run P ev d l := by simp [invokeL, hd]
    rw [List.foldl_cons, List.foldl_cons, this]
    exact invokeL_runs P ev ls _ h

/-- Invoking the listeners of nodes calls some of them, in order. -/
theorem invokeL_some (P : Prog) (ev : Event) : ∀ (ls : List Lis) (d : DSt),
    ∃ ran : List Lis, ran.Sublist ls ∧ ls.foldl (invokeL P ev) d = ran.foldl (run P ev) d
  | [], _ => ⟨[], .refl _, rfl⟩
  | l :: ls, d => by
    rw [List.foldl_cons]
    unfold invokeL
    split
    · obtain ⟨ran, h1, h2⟩ := invokeL_some P ev ls d
      exact ⟨ran, .cons _ h1, h2⟩
    · obtain ⟨ran, h1, h2⟩ := invokeL_some P ev ls (run P ev d l)
      exact ⟨l :: ran, .cons_cons _ h1, h2⟩

theorem nodes_some (P : Prog) (ev : Event) : ∀ (gs : List (List Lis)) (d : DSt),
    ∃ ran : List Lis, ran.Sublist gs.flatten ∧ gs.foldl (invokeNode P ev) d = ran.foldl (run P ev) d
  | [], _ => ⟨[], .refl _, rfl⟩
  | g :: gs, d => by
    rw [List.foldl_cons]
    unfold invokeNode
    split
    · obtain ⟨ran, h1, h2⟩ := nodes_some P ev gs d
      exact ⟨ran, h1.trans (List.sublist_append_right _ _), h2⟩
    · obtain ⟨r1, h1, h2⟩ := invokeL_some P ev g d
      obtain ⟨r2, h3, h4⟩ := nodes_some P ev gs (g.foldl (invokeL P ev) d)
      refine ⟨r1 ++ r2, h1.append h3, ?_⟩
      rw [List.foldl_append, ← h2]; exact h4

theorem nodes_runs (P : Prog) (ev : Event) : ∀ (gs : List (List Lis)) (d : DSt),
    (d.imm = true → d.stop = true) → (gs.flatten.foldl (run P ev) d).stop = false →
    gs.foldl (invokeNode P ev) d = gs.flatten.foldl (run P ev) d
  | [], _, _, _ => rfl
  | g :: gs, d, hw, h => by
    rw [List.flatten_cons, List.foldl_append] at h ⊢
    have h1 : (g.foldl (run P ev) d).stop = false := by
      cases e : (g.foldl (run P ev) d).stop with
      | false => rfl
      | true => rw [runs_stop P ev _ _ e] at h; cases h
    have h0 : d.stop = false := by
      cases e : d.stop with
      | false => rfl
      | true => rw [runs_stop P ev _ _ e] at h1; cases h1
    have h2 : (g.foldl (run P ev) d).imm = false := by
      cases e : (g.foldl (run P ev) d).imm with
      | false => rfl
      | true => rw [runs_wf P ev g d hw e] at h1; cases h1
    have : invokeNode P ev d g = g.foldl (run P ev) d := by
      simp [invokeNode, h0, invokeL_runs P ev g d h2]
    rw [List.foldl_cons, this]
    exact nodes_runs P ev gs _ (runs_wf P ev g d hw) h

/-- The turn of a listener in a dispatch: `before` are the listeners of the nodes and phases that the DOM
    invokes first, `same` the listeners of the same node and phase that were added earlier, `later` those that
    were added later, `after` the listeners of the other nodes and phases. -/
structure Turn (P : Prog) (st : St) (ev : Event) (l : Lis) (before same later after : List Lis) : Prop where
  plan : plan P st ev = before ++ (same ++ l :: later) ++ after
  node : atNode st ev l.capture l.tgt = same ++ l :: later
  other : ∀ l' ∈ before ++ after, l'.tgt ≠ l.tgt ∨ l'.capture ≠ l.capture
  once : ∀ l' ∈ before ++ same ++ later ++ after, l'.id ≠ l.id

/-- The state in which the DOM considers the listener at its turn. -/
def turnSt (P : Prog) (st : St) (ev : Event) (before same : List Lis) : DSt :=
  (before ++ same).foldl (run P ev) (start st)

/-- No earlier listener keeps the event from the listener: none of the nodes and phases before it
    stopped the propagation, and none of the same node and phase stopped the immediate propagation. -/
structure NotStopped (P : Prog) (st : St) (ev : Event) (before same : List Lis) : Prop where
  stop : (before.foldl (run P ev) (start st)).stop = false
  imm : (turnSt P st ev before same).imm = false

/-- The dispatch calls the listener at its turn, once; after it, it calls some of the listeners that come
    later. -/
theorem dispatch_turn (P : Prog) (st : St) (ev : Event) (G1 G2 : List (List Lis)) (g same later : List Lis)
    (l : Lis) (hg : groups P st ev = G1 ++ g :: G2) (hl : g = same ++ l :: later)
    (hn : NotStopped P st ev G1.flatten same) :
    ∃ ran : List Lis, ran.Sublist (later ++ G2.flatten) ∧
      dispatch P st ev = ran.foldl (run P ev) (run P ev (turnSt P st ev G1.flatten same) l) := by
  have e1 := nodes_runs P ev G1 (start st) (by simp [start]) hn.stop
  have e2 : invokeNode P ev (G1.foldl (invokeNode P ev) (start st)) g =
      later.foldl (invokeL P ev) (run P ev (turnSt P st ev G1.flatten same) l) := by
    have hi := hn.imm
    unfold turnSt at hi ⊢
    rw [List.foldl_append] at hi ⊢
    rw [e1]
    unfold invokeNode
    rw [hn.stop, hl, List.foldl_append, invokeL_runs P ev same _ hi, List.foldl_cons]
    simp [invokeL, hi]
  obtain ⟨r1, a1, a2⟩ := invokeL_some P ev later (run P ev (turnSt P st ev G1.flatten same) l)
  obtain ⟨r2, b1, b2⟩ := nodes_some P ev G2 (r1.foldl (run P ev) (run P ev (turnSt P st ev G1.flatten same) l))
  refine ⟨r1 ++ r2, a1.append b1, ?_⟩
  unfold dispatch
  rw [hg, List.foldl_append, List.foldl_cons]
  change List.foldl (invokeNode P ev) (invokeNode P ev (G1.foldl (invokeNode P ev) (start st)) g) G2 = _
  rw [e2, a2, b2, List.foldl_append]

/-! ## The plan -/

theorem chain_mem (els : List El) (i : Nat) : ∀ (fuel k : Nat) (t : Tgt), t ∈ chain els i fuel k →
    ∃ j, j ≤ k ∧ t = .el i j
  | 0, _, _, h => by simp [chain] at h
  | fuel + 1, k, t, h => by
    unfold chain at h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨k, Nat.le_refl k, h⟩
    · split at h
      · split at h
        · obtain ⟨j, h1, h2⟩ := chain_mem els i fuel _ t h
          exact ⟨j, by omega, h2⟩
        · simp at h
      · simp at h

theorem chain_nodup (els : List El) (i : Nat) : ∀ (fuel k : Nat), (chain els i fuel k).Nodup
  | 0, _ => by simp [chain]
  | fuel + 1, k => by
    unfold chain
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      split at h
      · split at h
        · obtain ⟨j, h1, h2⟩ := chain_mem els i fuel _ _ h
          simp only [Tgt.el.injEq, true_and] at h2
          omega
        · simp at h
      · simp at h
    · split
      · split
        · exact chain_nodup els i fuel _
        · simp
      · simp

/-- A node occurs once on an event path. -/
theorem path_nodup (P : Prog) (st : St) (t : Tgt) : (path P st t).Nodup := by
  cases t with
  | el i k =>
    simp only [path]
    split
    · simp
    · split
      · simp
      · split
        · rw [List.nodup_append]
          refine ⟨chain_nodup _ _ _ _, by split <;> decide, ?_⟩
          intro a ha b hb
          obtain ⟨j, _, rfl⟩ := chain_mem _ _ _ _ _ ha
          split at hb
          · simp only [outer, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> simp
          · simp at hb
        · simp
  | _ => simp [path, outer]

theorem mem_atNode {st : St} {ev : Event} {c : Bool} {t : Tgt} {l : Lis} :
    l ∈ atNode st ev c t ↔ l ∈ st.lis ∧ l.tgt = t ∧ l.type = ev.type ∧ l.capture = c := by
  simp [atNode]

/-- The listeners of the plan: those of the type on the event path, in the capture phase, or in the
    bubble phase when the event bubbles or has reached its target. -/
theorem plan_mem {P : Prog} {st : St} {ev : Event} {l : Lis} : l ∈ plan P st ev ↔
    l ∈ st.lis ∧ l.type = ev.type ∧ l.tgt ∈ path P st ev.target ∧
      (l.capture = true ∨ ev.bubbles = true ∨ l.tgt = ev.target) := by
  simp only [plan, groups, List.flatten_append, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_reverse, bubbleNodes, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨_, ⟨t, h1, rfl⟩, h2⟩ | ⟨_, ⟨t, ⟨h1, h3⟩, rfl⟩, h2⟩)
    · obtain ⟨a, b, c, e⟩ := mem_atNode.mp h2
      exact ⟨a, c, b ▸ h1, .inl e⟩
    · obtain ⟨a, b, c, e⟩ := mem_atNode.mp h2
      exact ⟨a, c, b ▸ h1, .inr (b ▸ h3)⟩
  · rintro ⟨a, b, c, h⟩
    cases e : l.capture with
    | true => exact .inl ⟨_, ⟨l.tgt, c, rfl⟩, mem_atNode.mpr ⟨a, rfl, b, e⟩⟩
    | false =>
      rw [e] at h
      simp only [Bool.false_eq_true, false_or] at h
      exact .inr ⟨_, ⟨l.tgt, ⟨c, h⟩, rfl⟩, mem_atNode.mpr ⟨a, rfl, b, e⟩⟩

/-- `a` is the node `b` or a node outside it on the path. -/
def Outside (path : List Tgt) (a b : Tgt) : Prop := ∃ p q, path = p ++ b :: q ∧ a ∈ b :: q

theorem outside_pairwise : ∀ path : List Tgt, path.Pairwise fun a b => Outside path b a
  | [] => .nil
  | a :: as => by
    refine .cons (fun b hb => ⟨[], as, rfl, .tail _ hb⟩) ((outside_pairwise as).imp ?_)
    rintro x y ⟨p, q, h1, h2⟩
    exact ⟨a :: p, q, by rw [h1]; rfl, h2⟩

/-- **Capture listeners come first** (legacy.on.modifier.capture): everything that is invoked before a
    capture listener is a capture listener of the same node or of a node outside it. -/
theorem plan_capture (P : Prog) (st : St) (ev : Event) : (plan P st ev).Pairwise fun a b =>
    b.capture = true → a.capture = true ∧ Outside (path P st ev.target) a.tgt b.tgt := by
  unfold plan groups
  rw [List.flatten_append, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_flatten]
    constructor
    · intro g hg
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
      obtain ⟨p, q, hp⟩ := List.append_of_mem (List.mem_reverse.mp ht)
      refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall (fun _ _ => trivial))
      intro a b ha hb _ _
      obtain ⟨_, a2, _, a4⟩ := mem_atNode.mp ha
      obtain ⟨_, b2, _, _⟩ := mem_atNode.mp hb
      exact ⟨a4, p, q, by rw [b2]; exact hp, by rw [a2, b2]; exact .head _⟩
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (outside_pairwise _).imp ?_
      intro s t h a ha b hb _
      obtain ⟨_, a2, _, a4⟩ := mem_atNode.mp ha
      obtain ⟨_, b2, _, _⟩ := mem_atNode.mp hb
      exact ⟨a4, by rw [a2, b2]; exact h⟩
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall (fun _ _ => trivial))
    intro a b _ hb _ hc
    obtain ⟨_, hg, hb⟩ := List.mem_flatten.mp hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    rw [(mem_atNode.mp hb).2.2.2] at hc; cases hc
  · intro a _ b hb hc
    obtain ⟨_, hg, hb⟩ := List.mem_flatten.mp hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    rw [(mem_atNode.mp hb).2.2.2] at hc; cases hc

theorem id_inj {ls : List Lis} (h : (ls.map (·.id)).Nodup) {a b : Lis} (ha : a ∈ ls) (hb : b ∈ ls)
    (e : a.id = b.id) : a = b := by
  induction ls with
  | nil => cases ha
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exact (h.1 b hb (by rw [← e, ha])).elim
    · exact (h.1 a ha (by rw [e, hb])).elim
    · exact ih h.2 ha hb

/-- Listeners of different identity are invoked at most once each. -/
theorem plan_ids (P : Prog) (st : St) (ev : Event) (h : (st.lis.map (·.id)).Nodup) :
    (plan P st ev).Pairwise fun a b => a.id ≠ b.id := by
  have hn : ∀ c t, (atNode st ev c t).Pairwise fun a b => a.id ≠ b.id := fun c t =>
    (List.pairwise_map.mp h).sublist List.filter_sublist
  have hx : ∀ {c c' t t' a b}, a ∈ atNode st ev c t → b ∈ atNode st ev c' t' → (c ≠ c' ∨ t ≠ t') →
      a.id ≠ b.id := by
    intro c c' t t' a b ha hb hd e
    obtain ⟨a1, a2, _, a4⟩ := mem_atNode.mp ha
    obtain ⟨b1, b2, _, b4⟩ := mem_atNode.mp hb
    have := id_inj h a1 b1 e
    subst this
    rcases hd with hd | hd
    · exact hd (a4.symm.trans b4)
    · exact hd (a2.symm.trans b2)
  have hp := path_nodup P st ev.target
  unfold plan groups
  rw [List.flatten_append, List.pairwise_append, List.pairwise_flatten, List.pairwise_flatten]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact hn _ _
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact List.Pairwise.imp (fun hne a ha b hb => hx ha hb (.inr (Ne.symm hne))) hp
  · intro g hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact hn _ _
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun hne a ha b hb => hx ha hb (.inr hne)) (hp.sublist List.filter_sublist)
  · intro a ha b hb
    obtain ⟨_, hg, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨_, hg, hb⟩ := List.mem_flatten.mp hb
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp hg
    exact hx ha hb (.inl (by simp))

/-- **Each listener of the plan has one turn**; `same` and `later` are given by any splitting of the
    listeners of its node and phase. When nothing stops the event before, the dispatch calls the listener at its
    turn and not again. -/
theorem reach_turn {P : Prog} {st : St} {ev : Event} (h : (st.lis.map (·.id)).Nodup) {l : Lis}
    (hl : l ∈ plan P st ev) {same later : List Lis}
    (hn : atNode st ev l.capture l.tgt = same ++ l :: later) :
    ∃ before after, Turn P st ev l before same later after ∧
      (NotStopped P st ev before same → ∃ ran : List Lis, ran.Sublist (later ++ after) ∧
        dispatch P st ev = ran.foldl (run P ev) (run P ev (turnSt P st ev before same) l)) := by
  obtain ⟨g, hg, hlg⟩ := List.mem_flatten.mp hl
  have hnode : g = atNode st ev l.capture l.tgt := by
    rcases List.mem_append.mp hg with hg | hg <;>
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
      obtain ⟨_, a, _, b⟩ := mem_atNode.mp hlg
      rw [a, b]
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem hg
  have hpl : plan P st ev = G1.flatten ++ (same ++ l :: later) ++ G2.flatten := by
    unfold plan; rw [hG, hnode, hn]; simp
  have hids := plan_ids P st ev h
  rw [hpl] at hids
  have hids' : (G1.flatten ++ same ++ l :: (later ++ G2.flatten)).Pairwise fun a b => a.id ≠ b.id := by
    simpa using hids
  rw [List.pairwise_append, List.pairwise_cons] at hids'
  have honce : ∀ l' ∈ G1.flatten ++ same ++ later ++ G2.flatten, l'.id ≠ l.id := by
    intro l' hl'
    rw [List.append_assoc] at hl'
    rcases List.mem_append.mp hl' with hl' | hl'
    · exact hids'.2.2 l' hl' l (.head _)
    · exact (hids'.2.1.1 l' hl').symm
  refine ⟨G1.flatten, G2.flatten, ⟨hpl, hn, ?_, honce⟩, ?_⟩
  · intro l' hl'
    refine Classical.byContradiction fun hc => ?_
    simp only [not_or, ne_eq, Classical.not_not] at hc
    have hm : l' ∈ plan P st ev := by
      rw [hpl]; simp only [List.mem_append] at hl' ⊢; rcases hl' with a | a <;> simp [a]
    obtain ⟨m1, m2, _, _⟩ := plan_mem.mp hm
    have hs : l' ∈ same ++ l :: later := hn ▸ mem_atNode.mpr ⟨m1, hc.1, m2, hc.2⟩
    have hd : (G1.flatten ++ (same ++ l :: later) ++ G2.flatten).Pairwise fun a b => a.id ≠ b.id := hids
    rw [List.pairwise_append, List.pairwise_append] at hd
    rcases List.mem_append.mp hl' with a | a
    · exact hd.1.2.2 l' a l' hs rfl
    · exact hd.2.2 l' (List.mem_append_right _ hs) l' a rfl
  · intro hns
    exact dispatch_turn P st ev G1 G2 _ same later l hG (hnode.trans hn) hns

/-- The calls of a listener in a dispatch that reaches it. -/
theorem fire_calls {P : Prog} {st : St} {ev : Event} {l : Lis} {before same later after : List Lis}
    (ht : Turn P st ev l before same later after) {ran : List Lis} (hr : ran.Sublist (later ++ after))
    (hd : dispatch P st ev = ran.foldl (run P ev) (run P ev (turnSt P st ev before same) l)) :
    callsOf l.id (step P st (.fire ev)).log =
      callsOf l.id (run P ev (turnSt P st ev before same) l).st.log ∧
    callsOf l.id (turnSt P st ev before same).st.log = callsOf l.id st.log := by
  constructor
  · have : callsOf l.id (dispatch P st ev).st.log =
        callsOf l.id (run P ev (turnSt P st ev before same) l).st.log := by
      rw [hd]
      refine runs_other P ev l.id ran _ fun x hx => ht.once x ?_
      have := hr.subset hx
      simp only [List.mem_append] at this ⊢
      rcases this with a | a <;> simp [a]
    rw [← this]
    simp [step, DSt.out, callsOf, Obs.caller]
  · refine runs_other P ev l.id _ (start st) fun x hx => ht.once x ?_
    simp only [List.mem_append] at hx ⊢
    rcases hx with a | a <;> simp [a]

/-- A dispatch calls listeners that the targets have, and changes no listener. -/
theorem dispatch_grows (P : Prog) (st : St) (ev : Event) :
    ∃ ran : List Lis, (∀ l ∈ ran, l ∈ st.lis) ∧ dispatch P st ev = ran.foldl (run P ev) (start st) := by
  obtain ⟨ran, h1, h2⟩ := nodes_some P ev (groups P st ev) (start st)
  exact ⟨ran, fun l hl => (plan_mem.mp (h1.subset hl)).1, h2⟩

theorem runs_frame (P : Prog) (ev : Event) : ∀ (ls : List Lis) (d : DSt),
    (ls.foldl (run P ev) d).st.lis = d.st.lis ∧ (ls.foldl (run P ev) d).st.insts = d.st.insts ∧
      (ls.foldl (run P ev) d).st.users = d.st.users
  | [], _ => ⟨rfl, rfl, rfl⟩
  | l :: ls, d => by
    obtain ⟨a, b, c⟩ := runs_frame P ev ls (run P ev d l)
    have g := run_grows P ev d l
    exact ⟨a.trans g.lis, b.trans g.insts, c.trans g.users⟩

end SvelteLegacy.Pkg91AnnexBLegacy09
