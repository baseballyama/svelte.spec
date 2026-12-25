/-
  Annex D.1, the statements labelled `$` of a Svelte module (sec-annex-d-lean-script-labels): req
  source.module.labeled-dollar says that `$: x = y` in a Svelte module "is an ordinary ECMAScript
  labeled statement: it is evaluated once, in order, like any other statement".

  The statements, their evaluation by ECMA-262 (`ev`), their compiled form (`comp`) and the machine
  are those of `Pkg01SourceText02Labels.lean`. A module is evaluated outside any run
  (`evalModule`): no effect function is in progress, and whatever the labels are, `$` included,
  nothing is created for a statement. A component that imports the module is then mounted, and
  operations change the state that the statements of the module read.

  Simplifications: those of `Pkg01SourceText02Labels.lean`; the state variables of the module and of
  the component are numbered together, and the module writes them as variables of its own.

  Clause references: sec-svelte-modules-static-semantics, sec-svelte-modules-runtime, sec-get, sec-set.
-/
import SvelteReactivity.Pkg01SourceText02Labels

namespace SvelteReactivity.Pkg01SourceText04

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg01SourceText02

/-- The evaluation of the body of a module that ECMA-262 specifies: its statements once, in order
  (req source.module.evaluation). -/
def ecma (items : List Item) (env : Env) : Res := ev (block (items.map Item.stm)) env

/-- **The evaluation of a Svelte module on the machine** (req source.module.labeled-dollar): the
  compiled statements run outside any run. No statement is treated in another way because
  of its label. -/
def evalModule (S : Script) (items : List Item) (fuel : Nat) (st : MS Nat Unit Unit) : MS Nat Unit Unit :=
  settle (go (component S) fuel (.exec (comp (block (items.map Item.stm)) fun _ => .done none)) st)

/-- Steps that are enough for a module. -/
def moduleFuel (items : List Item) : Nat := (block (items.map Item.stm)).steps + 1

/-- **A module evaluates its statements once, in order, those labelled `$` included**
  (req source.module.labeled-dollar), for every list of statements and every state in which no run is
  in progress: the console and the state variables are those of one evaluation by ECMA-262; no
  effect is created, no run starts and nothing is scheduled, so nothing can evaluate a statement
  again. -/
theorem module_evaluates (S : Script) (items : List Item) {st : MS Nat Unit Unit} (hi : Idle st) (n : Nat) :
    let st' := evalModule S items (n + moduleFuel items) st
    console st' = console st ++ (ecma items (envOf st)).out ∧ envOf st' = (ecma items (envOf st)).env ∧
      st'.effs = st.effs ∧ st'.next = st.next ∧ st'.ev = st.ev ∧ Idle st' := by
  have hu : Untracked S st := ⟨by unfold tracksTop; rw [hi.stk], hi.lw⟩
  obtain ⟨m, st1, hm, hk, he, hc, hg⟩ := go_comp (block (items.map Item.stm)) (fun _ => .done none) st hu
  have hstk : st1.stk = [] := hk.stk.trans hi.stk
  have hexc : st1.exc = false := hk.exc.trans hi.exc
  have hev : evalModule S items (n + moduleFuel items) st = { st1 with count := 0 } := by
    unfold evalModule moduleFuel
    rw [show n + ((block (items.map Item.stm)).steps + 1) =
      (n + ((block (items.map Item.stm)).steps - m)) + 1 + m by omega, hg]
    have : ∀ k, go (component S) (k + 1) (.exec (.done none)) st1 = st1 := by
      intro k; rw [go]; unfold commitRun; rw [hstk]
    rw [this]
    unfold settle
    rw [hexc]; rfl
  dsimp only
  rw [hev]
  exact ⟨hc, he, hk.effs, hk.next, hk.evs, ⟨fun e r h => hi.deps e r (by rw [← hk.effs]; exact h),
    (hk.sched hi.deps).trans hi.sched, hexc, hk.lw.trans hi.lw, hstk⟩⟩

/-- **It is evaluated once** (req source.module.labeled-dollar, req source.module.evaluation): a module is
  evaluated, a component whose script is `S` is mounted, and then any number of state changes and
  flushes happen. The console has the output of one evaluation of the module, then that of the
  script of the component, and nothing else, and no run starts after the mount: no change of
  state evaluates a statement of the module again. -/
theorem module_once {S : Script} (hS : S.Ordinary) (items : List Item) (vals : Nat → Nat) (n k : Nat)
    (ops : List Later) :
    let st0 := evalModule S items (n + moduleFuel items) (MS.init vals)
    let st1 := (TopOp.mount 0 (k + S.fuel)).run (component S) st0
    let st := ops.foldl (fun s o => o.op.run (component S) s) st1
    let r := ecma items fun i => vals (i + 1)
    console st = r.out ++ (S.run r.env).out ∧ envOf st = ops.foldl Later.env (S.run r.env).env ∧
      st.ev = st1.ev ∧ st0.next = (MS.init vals : MS Nat Unit Unit).next := by
  dsimp only
  obtain ⟨m1, m2, _, m4, _, m6⟩ := module_evaluates S items (idle_init vals) n
  obtain ⟨h1, h2, _, _, _, h3⟩ := mount_evaluates (S := S) hS m6 k
  have key : ∀ (ops : List Later) (st : MS Nat Unit Unit), Idle st →
      console (ops.foldl (fun s o => o.op.run (component S) s) st) = console st ∧
      envOf (ops.foldl (fun s o => o.op.run (component S) s) st) = ops.foldl Later.env (envOf st) ∧
      (ops.foldl (fun s o => o.op.run (component S) s) st).ev = st.ev := by
    intro ops
    induction ops with
    | nil => intro st _; exact ⟨rfl, rfl, rfl⟩
    | cons o ops ih =>
      intro st h
      obtain ⟨a1, a2, a3, a4⟩ := later_step (S := S) h o
      obtain ⟨b1, b2, b3⟩ := ih _ a1
      exact ⟨b1.trans a2, b2.trans (by rw [a3]; rfl), b3.trans a4⟩
  obtain ⟨k1, k2, k3⟩ := key ops _ h3
  have h0 : console (MS.init vals : MS Nat Unit Unit) = [] := rfl
  have he : envOf (MS.init vals : MS Nat Unit Unit) = fun i => vals (i + 1) := rfl
  rw [h0, he, List.nil_append] at m1
  rw [he] at m2
  rw [m1, m2] at h1
  rw [m2] at h2
  exact ⟨k1.trans h1, k2.trans (by rw [h2]), k3, m4⟩

/-- **In order, like any other statement** (req source.module.labeled-dollar): between the statements `a`
  and `b`, a statement with the label `$` has the effect of its body, after `a` and before `b`,
  whatever its body does. The only thing that its label adds is what ECMA-262 gives to every label:
  `break $` in it goes on with `b`. -/
theorem label_in_order (a b : List Item) (l : String) (s : Stm) (env : Env)
    (ha : (ecma a env).c = none) (hs : (ev s (ecma a env).env).c = none ∨ (ev s (ecma a env).env).c = some l) :
    let r := ecma a env
    let q := ev s r.env
    (ecma (a ++ ⟨some l, s⟩ :: b) env).out = r.out ++ q.out ++ (ecma b q.env).out ∧
      (ecma (a ++ ⟨some l, s⟩ :: b) env).env = (ecma b q.env).env := by
  dsimp only
  have happ : ∀ (a c : List Item) (env : Env), (ecma a env).c = none →
      (ecma (a ++ c) env).out = (ecma a env).out ++ (ecma c (ecma a env).env).out ∧
      (ecma (a ++ c) env).env = (ecma c (ecma a env).env).env := by
    intro a c
    induction a with
    | nil => intro env _; exact ⟨rfl, rfl⟩
    | cons x a ih =>
      intro env h
      unfold ecma at h ih ⊢
      simp only [List.cons_append, List.map_cons, block, ev] at h ih ⊢
      cases hx : (ev x.stm env).c with
      | some l => rw [hx] at h; simp only at h; rw [hx] at h; cases h
      | none =>
        rw [hx] at h
        obtain ⟨i1, i2⟩ := ih _ h
        exact ⟨by simp only [i1, List.append_assoc], i2⟩
  obtain ⟨h1, h2⟩ := happ a (⟨some l, s⟩ :: b) env ha
  rw [h1, h2]
  have hl : ev (.labeled l s) (ecma a env).env =
      ⟨none, (ev s (ecma a env).env).env, (ev s (ecma a env).env).out⟩ := by
    simp only [ev]
    rcases hs with hs | hs
    · rw [ite_eq_right (by rw [hs]; exact fun h => by cases h), ← hs]
    · rw [ite_eq_left hs]
  have hb : ecma (⟨some l, s⟩ :: b) (ecma a env).env =
      ⟨(ecma b (ev s (ecma a env).env).env).c, (ecma b (ev s (ecma a env).env).env).env,
        (ev s (ecma a env).env).out ++ (ecma b (ev s (ecma a env).env).env).out⟩ := by
    show ev (.seq (.labeled l s) _) _ = _
    rw [ev, hl]; rfl
  rw [hb]
  exact ⟨by simp only [List.append_assoc], rfl⟩

end SvelteReactivity.Pkg01SourceText04
