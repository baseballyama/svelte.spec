/-
  Annex D.1, chapters 04 and 06 (sec-annex-d-lean-rows-04-06): the development diagnostics of
  sec-state-dev-diagnostics that `StateIntDev.lean` left out: `console_log_state` and the equality
  warning of the array methods, related to CreateStateProxy and Clone.

  * A call (sec-state-dev-console) is the original call, preceded in development mode on the client
    by the warning `console_log_state` when it is a console call (`isConsoleCall`, computed from the
    shape of the callee and the scope, state.dev.console-log-syntactic) and an argument is a state
    proxy. The call itself is unchanged (`console_exec`). Logging `$state(o)` for a plain object or
    array warns exactly once (`console_state_warns`: CreateStateProxy returns a state proxy), and
    logging `$state.snapshot(p)` of a state proxy never does (`console_snapshot_quiet`: Clone of a
    proxy of a well-formed memory returns a new ordinary object, `snapshot_not_proxy`).
  * `includes`, `indexOf` and `lastIndexOf` (state.dev.equality-array-methods) are the method, then,
    in development mode on the client after a mount, if it found nothing, a scan of the indices of
    state.dev.equality-array-methods-range that warns when an element unwraps to the item. The
    result and the values of the sources are those of the method (`devSearch_result`). For an array
    state proxy whose indices hold state proxies, `includes` of the target of an element finds
    nothing and warns once (`includes_target_warns`, and in every reachable state
    `treach_includes_target_warns`): that no element is the item and that one unwraps to it follow
    from the memory (`target_identity`, state.proxy.identity).

  Simplifications: both are about one execution (the equality warning also in every reachable state
  of `TReach`, from the memory of the state); the elements are assumed to have sources already (a
  first read inside `includes` that creates them is not covered); whether a component has been
  mounted is a flag.

  Clause references: sec-state-dev-console, sec-state-dev-equality, sec-unwrap, sec-isstateproxy,
  sec-createstateproxy, sec-snapshot, sec-snapshot-clone, sec-stateproxyget, state.dev.console-log,
  state.dev.console-log-syntactic, state.dev.console-log-no-proxy, state.dev.production,
  state.dev.equality-array-methods, state.dev.equality-array-methods-range, state.proxy.identity.
-/
import SvelteReactivity.Rows46Array
import SvelteReactivity.Rows46Modules

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### `console_log_state` -/

/-- The property of the callee of a call that is a `MemberExpression` (sec-state-dev-console): an
  `Identifier` after a dot (`console.log`), an `Identifier` in brackets (`console[log]`, which the
  clause does not distinguish from the dot form), or any other expression (`console['log']`). -/
inductive MemProp where
  | dot (name : String)
  | computedIdent (name : String)
  | other
  deriving DecidableEq, Repr

/-- The callee of a `CallExpression` (sec-state-dev-console), as far as the definition of a console
  call looks at it: an `Identifier` (`log(p)` after `const log = console.log`), a `MemberExpression`
  whose object is an `Identifier`, or any other expression. ECMAScript syntax is not formalized: the
  parser that produces this shape is an external standard. -/
inductive Callee where
  | ident (name : String)
  | member (obj : String) (prop : MemProp)
  | other
  deriving DecidableEq, Repr

/-- The method names of a console call (sec-state-dev-console). -/
def consoleMethods : List String :=
  ["debug", "dir", "error", "group", "groupCollapsed", "info", "log", "trace", "warn"]

/-- Whether a call is a console call (sec-state-dev-console, state.dev.console-log-syntactic): its
  callee is a `MemberExpression` whose object is the `Identifier` `console`, which does not resolve
  to a binding (`bound`, the scope of sec-scoping at the call), and whose property is an `Identifier`
  (after a dot or in brackets) named one of `consoleMethods`. -/
def isConsoleCall (bound : String → Bool) : Callee → Bool
  | .member obj (.dot n) => obj == "console" && !bound "console" && consoleMethods.contains n
  | .member obj (.computedIdent n) => obj == "console" && !bound "console" && consoleMethods.contains n
  | _ => false

/-- A call `callee(...args)` evaluated in development mode or not (sec-state-dev-console,
  state.dev.console-log, state.dev.production): `client` tells whether it runs on the client,
  `bound` is the scope at the call, `call` is the original call with the original arguments. When the
  call is a console call and an argument is a state proxy (IsStateProxy, sec-isstateproxy), the
  warning `console_log_state` comes first. -/
def consoleCall (E : Env P) (client : Bool) (bound : String → Bool) (c : Callee) (args : List (XJ P))
    (call : M P Unit) : M P Unit :=
  M.bind (if E.dev && client && isConsoleCall bound c && args.any (isStateProxy E) then
      warn "console_log_state"
    else M.pure ()) (fun _ => call)

/-- **The call is unchanged (state.dev.console-log).** On every run, a call is the original call
  from the memory with, exactly when the condition holds, the warning `console_log_state` appended:
  same reads, writes, values and result. -/
theorem console_exec (E : Env P) (client : Bool) (bound : String → Bool) (c : Callee)
    (args : List (XJ P)) (call : M P Unit) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    (consoleCall E client bound c args call h).exec eq σ =
      (call (if E.dev && client && isConsoleCall bound c && args.any (isStateProxy E) then
        { h with warns := h.warns ++ ["console_log_state"] } else h)).exec eq σ := by
  unfold consoleCall M.bind
  split <;> simp [warn, M.pure, Prg.bind]

/-- **No warning without a state proxy, in production, on the server, or for a call that is not a
  console call (state.dev.console-log-no-proxy, state.dev.console-log-syntactic,
  state.dev.production).** -/
theorem console_quiet (E : Env P) (client : Bool) (bound : String → Bool) (c : Callee)
    (args : List (XJ P)) (call : M P Unit)
    (hq : E.dev = false ∨ client = false ∨ isConsoleCall bound c = false ∨
      ∀ a ∈ args, isStateProxy E a = false) :
    consoleCall E client bound c args call = call := by
  funext h
  have : (E.dev && client && isConsoleCall bound c && args.any (isStateProxy E)) = false := by
    rcases hq with hq | hq | hq | hq
    · simp [hq]
    · simp [hq]
    · simp [hq]
    · have : args.any (isStateProxy E) = false := by
        rw [List.any_eq_false]; intro a ha; simp [hq a ha]
      simp [this]
  simp [consoleCall, this, M.bind, M.pure, Prg.bind]

/-- **Calls that are not console calls (state.dev.console-log-syntactic).** `console['log'](p)`
  (the property is not an `Identifier`), `log(p)` (the callee is not a member expression), a call on
  a `console` that resolves to a binding, and a method that is not listed are not console calls;
  `console.log(p)` and `console[log](p)` on the global `console` are. -/
theorem console_syntactic (bound : String → Bool) (n : String) :
    isConsoleCall bound (.member "console" .other) = false ∧
    isConsoleCall bound (.ident n) = false ∧
    (bound "console" = true → ∀ q, isConsoleCall bound (.member "console" q) = false) ∧
    (n ∉ consoleMethods → isConsoleCall bound (.member "console" (.dot n)) = false) ∧
    (bound "console" = false → isConsoleCall bound (.member "console" (.dot "log")) = true ∧
      isConsoleCall bound (.member "console" (.computedIdent "log")) = true) := by
  refine ⟨rfl, rfl, fun hb q => ?_, fun hn => ?_, fun hb => ?_⟩
  · cases q <;> simp [isConsoleCall, hb]
  · simp [isConsoleCall, hn]
  · simp [isConsoleCall, hb, consoleMethods]

/-- CreateStateProxy of a plain object or an array returns a state proxy (sec-createstateproxy,
  state.proxy.proxyable). -/
theorem proxify_isProxy (E : Env P) (h : H P) (v : XJ P)
    (hk : kindOf E h.objs v = some .plain ∨ kindOf E h.objs v = some .array) :
    (proxify E v h).All (fun r => match r with
      | .ok p _ => isStateProxy E p = true
      | .err _ _ => True) := by
  unfold proxify proxifyO
  split
  · simp [M.pure, Prg.All]; assumption
  · rcases hk with hk | hk <;> simp only [hk] <;>
    simp [mkProxyO, M.bind, M.getH, M.newSrc, M.setH, M.pure, Prg.bind, Prg.All, isStateProxy] <;>
    split <;> simp [M.bind, M.newSrc, M.pure, Prg.bind, Prg.All, M.getH, M.setH, isStateProxy]

/-- **Logging state warns (state.dev.console-log).** In development mode on the client,
  `let p = $state(o); console.log(p)` (the global `console`) for a plain object or an array `o`
  is, on every path of CreateStateProxy, the original call preceded by exactly one warning
  `console_log_state`: CreateStateProxy returns a state proxy, and the call is a console call. -/
theorem console_state_warns (E : Env P) (hd : E.dev = true) (h : H P) (o : XJ P)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array) (bound : String → Bool)
    (hb : bound "console" = false) (call : XJ P → M P Unit) :
    (proxify E o h).All (fun r => match r with
      | .ok p h1 => consoleCall E true bound (.member "console" (.dot "log")) [p] (call p) h1 =
          call p { h1 with warns := h1.warns ++ ["console_log_state"] }
      | .err _ _ => True) := by
  refine Prg.All.imp (fun r hr => ?_) _ (proxify_isProxy E h o hk)
  cases r with
  | ok p h1 =>
    simp only at hr ⊢
    simp [consoleCall, isConsoleCall, consoleMethods, hb, hd, hr, M.bind, warn, Prg.bind]
  | err e h1 => trivial

/-! ### Clone of a state proxy -/

/-- The first object that `allocObj` creates is the next object of the memory (sec-snapshot-clone). -/
theorem bind_allocObj {β : Type} (o : HObj P) (f : XJ P → M P β) (h : H P) :
    M.bind (allocObj o) f h = f (.ho h.objs.length) { h with objs := h.objs ++ [o] } := rfl

/-- A sequence whose last operation returns a pair whose first component is `c` (sec-snapshot-clone). -/
theorem all_fst {α γ : Type} (m : M P α) (c : XJ P) (f : α → γ) (g : α → M P Unit) (h : H P) :
    (M.bind m (fun x => M.bind (g x) (fun _ => (pure (c, f x) : M P (XJ P × γ)))) h).All
      (fun r => match r with
        | .ok v _ => v.1 = c
        | .err _ _ => True) := by
  refine all_bind_last _ _ _ (fun x h1 => ?_) (fun _ _ => trivial) h
  exact all_bind_last _ _ _ (fun _ h2 => by simp [Prg.All]) (fun _ _ => trivial) h1

/-- What Clone returns for a state proxy (sec-snapshot-clone). -/
def CloneHo : Res P (XJ P × CSt P) → Prop
  | .ok v _ => ∃ j, v.1 = .ho j
  | .err _ _ => True

/-- **Clone of a state proxy is a new ordinary object (sec-snapshot-clone steps 1.d and 1.e).** In a
  well-formed memory, Clone of a state proxy (whose target is a plain object or an array) returns, on
  every path that completes, a new object of the runtime (`ho`), never a state proxy: the copy is
  allocated before the properties are cloned and is what Clone returns. With fuel 0 it returns
  `undefined`. -/
theorem clone_prx (E : Env P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (fuel : Nat) (orig : XJ P) (cl : List (XJ P × XJ P)) (unc : Nat) (hcl : clLookup cl (.prx i) = none) :
    (clone E (fuel + 1) (.prx i) orig (cl, unc) h).All CloneHo := by
  have hk := hw.prx i r hr
  have hvk : vKind E h (.prx i) = some (if r.isArray then .array else .plain) := by
    simp [vKind, proxyOf, hr, hk]
  have hva : vIsArray E h (.prx i) = r.isArray := by simp [vIsArray, proxyOf, hr]
  simp only [clone, hcl, hvk]
  cases harr : r.isArray
  · simp only [harr, Bool.false_eq_true, ↓reduceIte, hva]
    simp only [M.bind_eq]
    rw [bind_allocObj]
    refine all_bind_last (Q := CloneHo) _ _ (fun ks h1 => ?_) (fun _ _ => trivial) _
    refine all_bind_last (Q := CloneHo) _ _ (fun p h2 => ?_) (fun _ _ => trivial) _
    obtain ⟨props, st⟩ := p
    refine all_bind_last (Q := CloneHo) _ _ (fun _ h3 => ?_) (fun _ _ => trivial) _
    exact ⟨_, rfl⟩
  · simp only [harr, ↓reduceIte, hva]
    simp only [M.bind_eq]
    refine all_bind_last (Q := CloneHo) _ _ (fun l h1 => ?_) (fun _ _ => trivial) _
    rw [bind_allocObj]
    refine all_bind_last (Q := CloneHo) _ _ (fun p h2 => ?_) (fun _ _ => trivial) _
    obtain ⟨props, st⟩ := p
    refine all_bind_last (Q := CloneHo) _ _ (fun _ h3 => ?_) (fun _ _ => trivial) _
    exact ⟨_, rfl⟩

/-- **`$state.snapshot` of a state proxy is not a state proxy (sec-snapshot, state.snapshot.deep).**
  In a well-formed memory, the snapshot of a state proxy is, on every path that completes, a new
  object of the runtime. -/
theorem snapshot_not_proxy (E : Env P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P)
    (hr : prxAt h i = some r) (fuel : Nat) (w : Bool) :
    (snapshot E (fuel + 1) w (.prx i) h).All (fun res => match res with
      | .ok v _ => ∃ j, v = .ho j
      | .err _ _ => True) := by
  unfold snapshot
  simp only [M.bind_eq]
  unfold M.bind
  refine Prg.All.bind (Q := CloneHo) (fun res hres => ?_) _ (clone_prx E h hw i r hr fuel .undef [] 0 rfl)
  cases res with
  | err e h1 => trivial
  | ok v h1 =>
    obtain ⟨c, cl, unc⟩ := v
    simp only at hres ⊢
    obtain ⟨j, hj⟩ := hres
    subst hj
    split
    · simp [warn, M.bind, Prg.bind, Prg.All, M.pure]
    · simp [M.bind, Prg.bind, Prg.All, M.pure]

/-- **Logging a snapshot never warns (state.dev.console-log-no-proxy).** In a well-formed memory,
  any call (console call or not) of `$state.snapshot(p)` of a state proxy `p` is, on every path, the
  original call: the snapshot is not a state proxy, so no `console_log_state`. -/
theorem console_snapshot_quiet (E : Env P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P)
    (hr : prxAt h i = some r) (fuel : Nat) (w client : Bool) (bound : String → Bool) (c : Callee) :
    (snapshot E (fuel + 1) w (.prx i) h).All (fun res => match res with
      | .ok v _ => ∀ call : M P Unit, consoleCall E client bound c [v] call = call
      | .err _ _ => True) := by
  refine Prg.All.imp (fun res hres => ?_) _ (snapshot_not_proxy E h hw i r hr fuel w)
  cases res with
  | err e h1 => trivial
  | ok v h1 =>
    simp only at hres ⊢
    obtain ⟨j, rfl⟩ := hres
    intro call
    exact console_quiet E client bound c _ _ (Or.inr (Or.inr (Or.inr (by simp [isStateProxy]))))

/-! ### The equality warning of the array methods -/

/-- The three searching methods (state.dev.equality-array-methods). -/
inductive Search where
  | includes
  | indexOf
  | lastIndexOf
  deriving DecidableEq, Repr

/-- The indices that the check scans (state.dev.equality-array-methods-range), for a length `n` and
  a `fromIndex` (`none` when not given): for `includes`, all of them; for `indexOf`, from `fromIndex`
  (negative used as 0) to the end; for `lastIndexOf`, from 0 to `fromIndex` (default `n - 1`;
  negative scans none). -/
def scanned (m : Search) (n : Nat) (fi : Option Int) : List Nat :=
  match m with
  | .includes => List.range n
  | .indexOf => let f := (fi.getD 0).toNat; List.range' f (n - f)
  | .lastIndexOf => match fi with
    | none => List.range n
    | some f => if f < 0 then [] else List.range (min (f.toNat + 1) n)

/-- The values of the indices of a list, read with [[Get]] (sec-stateproxyget). -/
def readAll (E : Env P) (o : XJ P) : List Nat → M P (List (XJ P))
  | [] => M.pure []
  | j :: js => M.bind (vGet E o (.idx j)) (fun x => M.bind (readAll E o js) (fun xs => M.pure (x :: xs)))

/-- The check of state.dev.equality-array-methods after a search that found nothing: the scanned
  values are read, and the warning is emitted when one of them unwraps to the item. -/
def eqCheck (E : Env P) (o item : XJ P) (idx : List Nat) : M P Unit :=
  M.bind (readAll E o idx) (fun xs h =>
    if xs.any (fun x => xjEq E.O (unwrap E h x) item) then warn "state_proxy_equality_mismatch" h
    else M.pure () h)

/-- A search method (state.dev.equality-array-methods, state.dev.production): the method `search`
  (whose result tells whether it found the item, and the length it read), then, in development mode
  on the client once a component has been mounted or hydrated (`client`, `mounted`), if it found
  nothing, the check over the scanned indices of that length. -/
def devSearch {α : Type} (E : Env P) (client mounted : Bool) (o item : XJ P) (m : Search)
    (fi : Option Int) (search : M P (α × Bool × Nat)) : M P α :=
  M.bind search (fun r => M.bind (if E.dev && client && mounted && !r.2.1 then
      eqCheck E o item (scanned m r.2.2 fi) else M.pure ())
    (fun _ => M.pure r.1))

/-- **No check in production, on the server or before a mount (state.dev.production,
  state.dev.equality-array-methods).** Then the search is the method itself. -/
theorem devSearch_quiet {α : Type} (E : Env P) (client mounted : Bool)
    (hq : (E.dev && client && mounted) = false) (o item : XJ P) (m : Search) (fi : Option Int)
    (search : M P (α × Bool × Nat)) :
    devSearch E client mounted o item m fi search = M.bind search (fun r => M.pure r.1) := by
  unfold devSearch
  congr 1
  funext r
  have : (E.dev && client && mounted && !r.2.1) = false := by simp [hq]
  rw [this]
  rfl

theorem noset_readAll {E : Env P} (hN : EnvNoSet E) (o : XJ P) : ∀ js, NoSet (readAll E o js)
  | [] => NoSet.pure _
  | j :: js => NoSet.bind (noset_vGet hN o _) (fun _ => NoSet.bind (noset_readAll hN o js) (fun _ => NoSet.pure _))

theorem noset_eqCheck {E : Env P} (hN : EnvNoSet E) (o item : XJ P) (idx : List Nat) :
    NoSet (eqCheck E o item idx) := by
  unfold eqCheck
  refine NoSet.bind (noset_readAll hN o idx) (fun xs h => ?_)
  split
  · trivial
  · trivial

/-- **The result is unchanged (state.dev.equality-array-methods).** On every run, the search in
  development mode returns the result of the method and leaves the values of the sources as the
  method leaves them: the check performs no Set (its reads are reads of the array, and a getter
  performs no Set, `EnvNoSet`). -/
theorem devSearch_result {α : Type} {E : Env P} (hN : EnvNoSet E) (client mounted : Bool)
    (o item : XJ P) (m : Search) (fi : Option Int) (search : M P (α × Bool × Nat))
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    match ((search h).exec eq σ).1, ((devSearch E client mounted o item m fi search h).exec eq σ).1 with
    | .ok r _, .ok a _ => a = r.1 ∧
        ((devSearch E client mounted o item m fi search h).exec eq σ).2.2 = ((search h).exec eq σ).2.2
    | .err e _, .err e' _ => e = e'
    | .ok _ _, .err _ _ => True
    | .err _ _, .ok _ _ => False := by
  unfold devSearch M.bind
  rw [Prg.exec_bind]
  generalize (search h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec]
  | ok r h1 =>
    simp only
    rw [Prg.exec_bind]
    have hns : ((if (E.dev && client && mounted && !r.2.1) = true then
        eqCheck E o item (scanned m r.2.2 fi) else M.pure ()) h1).NoSet := by
      split
      · exact noset_eqCheck hN o item _ h1
      · trivial
    have hσ := (Prg.NoSet.exec eq σ1 _ hns).1
    generalize ((if (E.dev && client && mounted && !r.2.1) = true then
        eqCheck E o item (scanned m r.2.2 fi) else M.pure ()) h1).exec eq σ1 = q2 at hσ
    obtain ⟨res2, acts2, σ2⟩ := q2
    simp only at hσ
    subst hσ
    cases res2 with
    | ok u h2 => simp [Prg.exec, M.pure]
    | err e h2 => simp [Prg.exec]

/-- [[Get]] of an index with a source returns the value of the source and changes nothing
  (sec-stateproxyget step 2), tracked or not. -/
theorem vGet_src_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (i : Nat)
    (r : PR P) (hr : prxAt h i = some r) (k : PKey) (s : Nat) (hs : srcOf r.sources k = some s) :
    ((vGet E (.prx i) k h).exec eq σ).1 = .ok (decode (M.resolve h s (σ s))) h ∧
      ((vGet E (.prx i) k h).exec eq σ).2.2 = σ := by
  have hv : vGet E (.prx i) k = pget E i k := rfl
  rw [hv]
  by_cases hc : h.untrack = true ∨ s ∈ h.owned
  · rw [pget_src_untracked E eq σ h i r k s hr hs hc]; exact ⟨rfl, rfl⟩
  · have hu : h.untrack = false := by
      cases hh : h.untrack
      · rfl
      · exact absurd (Or.inl hh) hc
    have ho : s ∉ h.owned := fun hm => hc (Or.inr hm)
    rw [pget_src E eq σ h i r k s hr hs hu ho]; exact ⟨rfl, rfl⟩

/-- A sequence whose first operation returns `a` with the memory and the values unchanged
  (sec-reactivity-error-operations). -/
theorem exec_bind_ok {α β : Type} (m : M P α) (f : α → M P β) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (a : α) (h1 : ((m h).exec eq σ).1 = .ok a h) (h2 : ((m h).exec eq σ).2.2 = σ) :
    ((M.bind m f h).exec eq σ).1 = ((f a h).exec eq σ).1 ∧
      ((M.bind m f h).exec eq σ).2.2 = ((f a h).exec eq σ).2.2 := by
  unfold M.bind
  rw [Prg.exec_bind]
  generalize hq : (m h).exec eq σ = q at h1 h2
  obtain ⟨res, acts, σ1⟩ := q
  simp only at h1 h2
  subst h1; subst h2
  exact ⟨rfl, rfl⟩

/-- Reading indices that all have sources returns the values of those sources and changes nothing
  (sec-stateproxyget step 2). -/
theorem readAll_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (i : Nat)
    (r : PR P) (hr : prxAt h i = some r) (src : Nat → Nat) :
    ∀ js, (∀ j ∈ js, srcOf r.sources (.idx j) = some (src j)) →
      ((readAll E (.prx i) js h).exec eq σ).1 =
        .ok (js.map (fun j => decode (M.resolve h (src j) (σ (src j))))) h ∧
      ((readAll E (.prx i) js h).exec eq σ).2.2 = σ
  | [], _ => by simp [readAll, Prg.exec, M.pure]
  | j :: js, hs => by
    obtain ⟨g1, g2⟩ := vGet_src_exec E eq σ h i r hr (.idx j) (src j) (hs j List.mem_cons_self)
    simp only [readAll]
    obtain ⟨b1, b2⟩ := exec_bind_ok _ _ eq σ h _ g1 g2
    rw [b1, b2]
    obtain ⟨ih1, ih2⟩ := readAll_exec E eq σ h i r hr src js (fun j' hj => hs j' (List.mem_cons_of_mem _ hj))
    obtain ⟨c1, c2⟩ := exec_bind_ok _ (fun xs => M.pure (P := P) (_ :: xs)) eq σ h _ ih1 ih2
    rw [c1, c2]
    simp [M.pure, Prg.exec]

/-- `a.includes(item)` (ECMA-262 23.1.3.16; the method of state.dev.equality-array-methods, read
  through sec-stateproxyget) over the array: the length, the values of all the indices, and whether
  one of them is StrictEquals to the item (sec-strictequals; SameValueZero is the same for objects);
  the result, whether it found the item, and the length. -/
def includesA (E : Env P) (o item : XJ P) : M P (Bool × Bool × Nat) :=
  M.bind (aLen E o) (fun n => M.bind (readAll E o (List.range n)) (fun xs =>
    let b := xs.any (fun x => xjEq E.O x item)
    M.pure (b, b, n)))

/-- A proxy is never its target, and Unwrap of a proxy is its target (state.proxy.identity,
  sec-unwrap): in a well-formed memory the target of a proxy is an object outside the runtime or an
  ordinary object (sec-state-proxy-records), so it is StrictEquals to itself and to no proxy. -/
theorem target_identity (E : Env P) (h : H P) (hw : WF E h) (k : Nat) (r0 : PR P)
    (hr0 : prxAt h k = some r0) :
    (∀ j, xjEq E.O (.prx j) r0.target = false) ∧ unwrap E h (.prx k) = r0.target ∧
      xjEq E.O r0.target r0.target = true := by
  have hk := hw.prx k r0 hr0
  refine ⟨fun j => ?_, by simp [unwrap, proxyOf, hr0], ?_⟩
  · cases ht : r0.target with
    | prx a => rw [ht] at hk; simp [kindOf] at hk
    | _ => simp [xjEq]
  · cases ht : r0.target with
    | undef => rw [ht] at hk; simp [kindOf] at hk
    | prim p => rw [ht] at hk; simp [kindOf] at hk
    | prx a => rw [ht] at hk; simp [kindOf] at hk
    | _ => simp [xjEq]

/-- **Searching the target of an element warns (state.dev.equality-array-methods,
  state.proxy.identity).** Let a well-formed memory hold an array state proxy whose `length` and
  indices below it have sources, the indices holding state proxies (the elements, as step 4.a of
  sec-stateproxyget stores them once read). In development mode on the client after a mount,
  `includes` of the target of one of the elements (the object it was created from) returns false and
  emits exactly one warning `state_proxy_equality_mismatch`, without changing any source. That no
  element is the item and that an element unwraps to it are derived from the memory: a proxy is not
  its target, and Unwrap gives the target (`target_identity`). -/
theorem includes_target_warns (E : Env P) (hd : E.dev = true) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : σ ls = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, σ (src j) = .js (.prx (el j)))
    (j0 : Nat) (hj0 : j0 < E.O.toU32 q) (r0 : PR P) (hr0 : prxAt h (el j0) = some r0) :
    ((devSearch E true true (.prx i) r0.target .includes none (includesA E (.prx i) r0.target) h).exec
        eq σ).1 = .ok false { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } ∧
    ((devSearch E true true (.prx i) r0.target .includes none (includesA E (.prx i) r0.target) h).exec
        eq σ).2.2 = σ := by
  obtain ⟨tne, tun, trefl⟩ := target_identity E h hw (el j0) r0 hr0
  have hdj : ∀ j < E.O.toU32 q, decode (M.resolve h (src j) (σ (src j))) = .prx (el j) := by
    intro j hj; simp [hel j hj, M.resolve, decode]
  have hnone : ∀ j < E.O.toU32 q, xjEq E.O (decode (M.resolve h (src j) (σ (src j)))) r0.target = false := by
    intro j hj; rw [hdj j hj]; exact tne _
  have hsome : ∃ j < E.O.toU32 q,
      xjEq E.O (unwrap E h (decode (M.resolve h (src j) (σ (src j))))) r0.target = true :=
    ⟨j0, hj0, by rw [hdj j0 hj0, tun]; exact trefl⟩
  -- the length
  have hlen := vGet_src_exec E eq σ h i r hr PKey.length ls hls
  have hdec : decode (M.resolve h ls (σ ls)) = .prim q := by simp [hq, M.resolve, decode]
  rw [hdec] at hlen
  have haLen : ((aLen E (.prx i) h).exec eq σ).1 = .ok (E.O.toU32 q) h ∧ ((aLen E (.prx i) h).exec eq σ).2.2 = σ := by
    unfold aLen
    obtain ⟨b1, b2⟩ := exec_bind_ok _ (fun l => M.pure (P := P) (lenOfJ E l)) eq σ h _ hlen.1 hlen.2
    rw [b1, b2]; simp [M.pure, Prg.exec, lenOfJ]
  -- the values
  obtain ⟨vals, hvals⟩ : ∃ vals, vals = (List.range (E.O.toU32 q)).map
      (fun j => decode (M.resolve h (src j) (σ (src j)))) := ⟨_, rfl⟩
  have hread := readAll_exec E eq σ h i r hr src (List.range (E.O.toU32 q))
    (fun j hj => hs j (List.mem_range.mp hj))
  have hany : vals.any (fun x => xjEq E.O x r0.target) = false := by
    rw [List.any_eq_false]
    intro x hx
    rw [hvals] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    simp [hnone j (List.mem_range.mp hj)]
  have hinc : ((includesA E (.prx i) r0.target h).exec eq σ).1 = .ok (false, false, E.O.toU32 q) h ∧
      ((includesA E (.prx i) r0.target h).exec eq σ).2.2 = σ := by
    unfold includesA
    obtain ⟨b1, b2⟩ := exec_bind_ok _ _ eq σ h _ haLen.1 haLen.2
    rw [b1, b2]
    obtain ⟨c1, c2⟩ := exec_bind_ok _ (fun xs => M.pure (P := P) (xs.any (fun x => xjEq E.O x r0.target),
      xs.any (fun x => xjEq E.O x r0.target), E.O.toU32 q)) eq σ h _ hread.1 hread.2
    rw [c1, c2]
    simp only [M.pure, Prg.exec]
    rw [← hvals, hany]
    simp
  have hwarn : vals.any (fun x => xjEq E.O (unwrap E h x) r0.target) = true := by
    obtain ⟨j, hj, hx⟩ := hsome
    rw [List.any_eq_true, hvals]
    exact ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, hx⟩
  unfold devSearch
  obtain ⟨d1, d2⟩ := exec_bind_ok _ _ eq σ h _ hinc.1 hinc.2
  rw [d1, d2]
  simp only [hd, Bool.true_and, Bool.and_true, Bool.not_false, ↓reduceIte, scanned]
  have hchk : ((eqCheck E (.prx i) r0.target (List.range (E.O.toU32 q)) h).exec eq σ).1 =
      .ok () { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } ∧
      ((eqCheck E (.prx i) r0.target (List.range (E.O.toU32 q)) h).exec eq σ).2.2 = σ := by
    unfold eqCheck
    obtain ⟨c1, c2⟩ := exec_bind_ok _ _ eq σ h _ hread.1 hread.2
    rw [c1, c2]
    show ((if (List.map (fun j => decode (M.resolve h (src j) (σ (src j)))) (List.range (E.O.toU32 q))).any
        (fun x => xjEq E.O (unwrap E h x) r0.target) then warn "state_proxy_equality_mismatch" h
        else M.pure () h).exec eq σ).1 = _ ∧ _
    rw [← hvals, hwarn]
    simp [warn, Prg.exec]
  unfold M.bind
  rw [Prg.exec_bind]
  generalize hq2 : (eqCheck E (.prx i) r0.target (List.range (E.O.toU32 q)) h).exec eq σ = q2 at hchk
  obtain ⟨res2, acts2, σ2⟩ := q2
  simp only at hchk
  obtain ⟨rfl, rfl⟩ := hchk
  simp [M.pure, Prg.exec]

/-- **The equality warning in every reachable state (state.dev.equality-array-methods,
  state.proxy.identity).** In every state that programs reach with teardowns, a program at the top
  level (an event handler, after a mount, in development mode on the client) that calls `includes`
  of the target of an element on an array state proxy of the memory, whose `length` and indices
  below it hold sources with state proxies, returns false, warns exactly once and changes no source:
  the memory is well formed in every such state (Theorem F'). -/
theorem treach_includes_target_warns {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hd : E.dev = true) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : st.src.val ls = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, st.src.val (src j) = .js (.prx (el j)))
    (j0 : Nat) (hj0 : j0 < E.O.toU32 q) (r0 : PR P) (hr0 : prxAt h (el j0) = some r0) :
    ((devSearch E true true (.prx i) r0.target .includes none (includesA E (.prx i) r0.target)
        (endRun h)).exec g.srcEquals st.src.val).1 =
      .ok false { endRun h with warns := (endRun h).warns ++ ["state_proxy_equality_mismatch"] } ∧
    ((devSearch E true true (.prx i) r0.target .includes none (includesA E (.prx i) r0.target)
        (endRun h)).exec g.srcEquals st.src.val).2.2 = st.src.val := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hwe : WF E (endRun h) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  exact includes_target_warns E hd g.srcEquals st.src.val (endRun h) hwe i r hr ls hls q hq src el hs hel
    j0 hj0 r0 hr0

end SvelteReactivity.StateExt.Rows46
