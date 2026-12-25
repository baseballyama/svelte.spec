/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: the theorems on `hydratable` on the server
  (sec-hydratable-server, sec-serializehydratables). Each one is about every state that any
  interleaving of any program reaches (`Reach`), for every serialization and in both modes.

  * `call_logged`: a call of `hydratable` is performed by the next step, on the render context that
    its origin determines, with the table that the earlier calls of that render made.
  * `context_required`, `context_throws`: api.hydratable.server.context.
  * `first_call`, `throwing_call`: api.hydratable.server.value.
  * `await_suspends`, `task_waits`, `task_call`, `awaited_unfinished`, `async_context`:
    api.hydratable.server.async-context.
  * `isolation`, `isolation_values`, `isolation_two`: api.hydratable.server.isolation.
  * `content_produced`, `content_table`, `content_kept`, `unresolved_warnings`, `unresolved_waits`, `unresolved_out`:
    api.hydratable.server.unresolved.
  * `clobbering`, `clobbering_fails`: api.hydratable.server.clobbering.
-/
import SvelteSSR.Pkg18SsrHydration03Replay

namespace SvelteSSR.Pkg18SsrHydration03

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

set_option linter.unusedSectionVars false

section
variable {W V S E : Type} [DecidableEq S] (Z : TSer V S) (dev : Bool)

/-! ## The current render -/

/-- An origin has no current render exactly when no asynchronous render is among its reasons to
    run (sec-hydratable-server). -/
theorem owner_none (p : List Origin) : owner p = none ↔ ∀ r, Origin.render r ∉ p := by
  induction p with
  | nil => simp [owner]
  | cons o p ih =>
    cases o with
    | render r => simpa [owner] using ⟨r, by simp⟩
    | _ => simp_all [owner]

/-- The current render is the innermost asynchronous render among the reasons to run. -/
theorem owner_some (p : List Origin) (r : RId) :
    owner p = some r ↔ ∃ a b, p = a ++ .render r :: b ∧ ∀ r', Origin.render r' ∉ a := by
  induction p with
  | nil => simp [owner]
  | cons o p ih =>
    have other : (∀ r', o ≠ .render r') → owner (o :: p) = owner p →
        (owner (o :: p) = some r ↔ ∃ a b, o :: p = a ++ .render r :: b ∧ ∀ r', Origin.render r' ∉ a) := by
      intro ho hw
      rw [hw, ih]
      constructor
      · rintro ⟨a, b, rfl, h⟩
        exact ⟨o :: a, b, rfl, fun r' hr => by
          rcases List.mem_cons.mp hr with hr | hr
          · exact ho r' hr.symm
          · exact h r' hr⟩
      · rintro ⟨a, b, hab, h⟩
        cases a with
        | nil => simp at hab; exact absurd hab.1 (ho r)
        | cons x a =>
          simp at hab
          exact ⟨a, b, hab.2, fun r' hr => h r' (List.mem_cons_of_mem _ hr)⟩
    cases o with
    | render r0 =>
      constructor
      · intro h; simp [owner] at h; subst h; exact ⟨[], p, rfl, by simp⟩
      · rintro ⟨a, b, hab, h⟩
        cases a with
        | nil => simp at hab; simp [owner, hab.1]
        | cons x a => simp at hab; exact absurd (by simp [← hab.1]) (h r0)
    | _ => exact other (by simp) rfl

theorem raise_log (e : Err E) : ∀ (fs : List (Frame W V E)) (s : St W V S E),
    (raise Z e fs s).log = s.log ∧ (raise Z e fs s).heap = s.heap
  | [], s => ⟨rfl, rfl⟩
  | fr :: fs, s => by
    unfold raise
    simp only
    split
    · exact raise_log e fs _
    · exact ⟨rfl, rfl⟩

/-- The call of `hydratable` that the running frame is about to make, as an event: it uses the
    render that the origin of the frame determines, and the data that the calls of that render so
    far have made. -/
def callEvent (s : St W V S E) (fr : Frame W V E) (key : String) (f : Fn W V E) : Event W V E :=
  let r := hydratable Z dev ((owner fr.path).map fun r => (replay Z dev (callsOf r s.log)).1) key f s.now s.heap
  ⟨fr.path, owner fr.path, key, f, s.now, s.heap, r.1, r.2.2⟩

/-- **A call of `hydratable` is performed on the table of its current render**
    (sec-hydratable-server): in every reachable state in which the next statement of the running code is
    a call, the next step performs exactly this call, on the current render that the origin of
    the code determines. -/
theorem call_logged (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (n : Nat) (fr : Frame W V E) (fs : List (Frame W V E)) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (Stm W V E)) (hs : s.stack = fr :: fs) (hc : fr.code = .call key f caught :: rest) :
    (step Z dev n s).log = s.log ++ [callEvent Z dev s fr key f] ∧
      (step Z dev n s).heap = (callEvent Z dev s fr key f).after := by
  have hi := reach_inv Z dev prog w s h
  have hd := hi.curData Z dev hs
  have hx := hi.context Z dev hs
  have key' : (called Z dev s fr key f).log = s.log ++ [callEvent Z dev s fr key f] ∧
      (called Z dev s fr key f).heap = (callEvent Z dev s fr key f).after := by
    rw [hx] at hd
    simp only [called, callEvent, hx]
    rw [hd]
    exact ⟨rfl, rfl⟩
  simp only [step, hs, hc, exec, doCall_eq]
  split
  · rw [(raise_log Z _ _ _).1, (raise_log Z _ _ _).2]; exact key'
  · exact key'

/-- **No current render** (api.hydratable.server.context): a call of `hydratable` throws
    `server_context_required` exactly when no asynchronous render is among the reasons why its
    code runs, whatever else is: a synchronous render, continuations, a function created during a
    render (`Origin.fn` with `createdIn = some r`); it then calls no function. -/
theorem context_required (prog : List (Stm W V E)) (w : W) (s : St W V S E)
    (h : Reach Z dev (init prog w) s) (e : Event W V E) (he : e ∈ s.log) :
    ((∀ r, Origin.render r ∉ e.path) ↔ e.out = .error (.svelte "server_context_required")) ∧
      ((∀ r, Origin.render r ∉ e.path) → e.after = e.before) := by
  have hi := reach_inv Z dev prog w s h
  obtain ⟨pre, post, hl⟩ := List.append_of_mem he
  obtain ⟨h1, h2⟩ := hi.event pre e post hl
  have hcur := (hi.cur e he).1
  rw [← owner_none, ← hcur]
  cases hc : e.cur with
  | none =>
    rw [hc] at h1 h2
    exact ⟨⟨fun _ => h1.symm, fun _ => rfl⟩, fun _ => h2.symm⟩
  | some r =>
    refine ⟨⟨by simp, fun ho => ?_⟩, by simp⟩
    rw [hc, Option.map_some, (hydratable_some Z dev _ _ _ _ _).1, ho] at h1
    unfold callD at h1
    split at h1
    · split at h1
      · split at h1
        · cases h1
        · split at h1 <;> cases h1
      · cases h1
    · split at h1
      · cases h1
      · split at h1 <;> cases h1

/-- **A call without a current render throws** (api.hydratable.server.context): whenever code with
    no asynchronous render among its reasons to run calls `hydratable`, the next step throws
    `server_context_required` to it, and `fn` is not called. -/
theorem context_throws (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (n : Nat) (fr : Frame W V E) (fs : List (Frame W V E)) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (Stm W V E)) (hs : s.stack = fr :: fs) (hc : fr.code = .call key f caught :: rest)
    (hp : ∀ r, Origin.render r ∉ fr.path) :
    ∃ e, (step Z dev n s).log = s.log ++ [e] ∧ e.key = key ∧ e.path = fr.path ∧
      e.out = .error (.svelte "server_context_required") ∧ (step Z dev n s).heap = s.heap := by
  obtain ⟨h1, h2⟩ := call_logged Z dev prog w s h n fr fs key f caught rest hs hc
  refine ⟨_, h1, rfl, rfl, ?_, ?_⟩
  · simp only [callEvent, (owner_none _).mpr hp, Option.map_none, hydratable_none]
  · rw [h2]; simp only [callEvent, (owner_none _).mpr hp, Option.map_none, hydratable_none]

/-! ## The value -/

/-- When no replayed call with a key returned a value, the key has no entry. -/
theorem replay_find_none (cs : List (Call V E)) (k : String)
    (h : ∀ (i : Nat) (c : Call V E), cs[i]? = some c → c.key = k → ∀ v, (replay Z dev cs).2[i]? ≠ some (.ok v)) :
    (replay Z dev cs).1.table.find k = none := by
  obtain ⟨h1, h2⟩ := replay_srvRun Z dev cs
  rw [h1]
  refine srvRun_missing (Z.at 0) dev [] cs k (by simp [Table.find]) fun i c hc hk v t' cl ho => ?_
  refine h i c hc hk v ?_
  rw [h2, List.getElem?_map, ho]; rfl

/-- The calls and the outcomes of a render in a log, position by position. -/
theorem calls_outs (r : RId) (log : List (Event W V E)) (i : Nat) (c : Call V E) (v : Except (Err E) V)
    (hc : (callsOf r log)[i]? = some c) (ho : (outsOf r log)[i]? = some v) :
    ∃ e ∈ log, e.cur = some r ∧ e.key = c.key ∧ e.out = v := by
  simp only [callsOf, outsOf, List.getElem?_map, Option.map_eq_some_iff] at hc ho
  obtain ⟨e, he, rfl⟩ := hc
  obtain ⟨e', he', rfl⟩ := ho
  rw [he] at he'; cases he'
  have := List.mem_filter.mp (List.mem_of_getElem? he)
  exact ⟨e, this.1, by simpa using this.2, rfl, rfl⟩

/-- **A call with a key that has no entry** (api.hydratable.server.value): during an asynchronous
    render `r`, when no earlier call of the render with this key has returned a value (there was
    none, or all of them threw), the call calls `fn` exactly once: the heap after the call is that
    of one application of `fn` to the heap before it, and the number of calls grows by one. Its
    outcome is the exception of `fn`, that of the serialization, or the value that this call of
    `fn` returned. -/
theorem first_call (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (n : Nat) (fr : Frame W V E) (fs : List (Frame W V E)) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (Stm W V E)) (hs : s.stack = fr :: fs) (hc : fr.code = .call key f caught :: rest)
    (r : RId) (hr : owner fr.path = some r)
    (hno : ∀ e ∈ s.log, e.cur = some r → e.key = key → ∀ v, e.out ≠ .ok v) :
    ∃ e, (step Z dev n s).log = s.log ++ [e] ∧ e.cur = some r ∧ e.key = key ∧
      (step Z dev n s).heap = ((f s.now s.heap.1).2, s.heap.2 + 1) ∧
      e.out = match (f s.now s.heap.1).1 with
        | .error x => .error (.user (some x))
        | .ok v => if (Z.ser v).isSome then .ok v else .error (.user none) := by
  obtain ⟨h1, h2⟩ := call_logged Z dev prog w s h n fr fs key f caught rest hs hc
  have hi := reach_inv Z dev prog w s h
  have hlt : r < s.renders.length := by
    have hf := hi.frames fr (by simp [hs])
    exact hf.lt r (by rw [hf.als, hr])
  have hd := hi.data r _ (List.getElem?_eq_getElem hlt)
  have hfind : (replay Z dev (callsOf r s.log)).1.table.find key = none := by
    refine replay_find_none Z dev _ key fun i c hci hk v ho => ?_
    rw [← hd.2] at ho
    obtain ⟨e, he, hcur, hkey, hout⟩ := calls_outs r s.log i c _ hci ho
    exact hno e he hcur (hkey.trans hk) v hout
  refine ⟨_, h1, hr, rfl, ?_, ?_⟩
  · rw [h2]
    simp only [callEvent, hr, Option.map_some, hydratable, hfind, callFn]
    split
    · simp_all
    · rename_i heq
      simp only [Prod.mk.injEq] at heq
      split <;> simp [← heq.2]
  · simp only [callEvent, hr, Option.map_some, hydratable, hfind, callFn]
    generalize f s.now s.heap.1 = q
    obtain ⟨c, w'⟩ := q
    cases c with
    | error x => rfl
    | ok v => simp only; cases Z.ser v <;> rfl

/-- **A call that throws adds no entry** (api.hydratable.server.value): the hydratable data of every
    render are the same after it, so (`first_call`) the next call with its key calls its function
    too. -/
theorem throwing_call (pre : List (Event W V E)) (prog : List (Stm W V E)) (w : W) (s : St W V S E)
    (h : Reach Z dev (init prog w) s) (e : Event W V E) (post : List (Event W V E))
    (hl : s.log = pre ++ e :: post) (x : Err E) (hx : e.out = .error x) (r : RId) :
    (replay Z dev (callsOf r (pre ++ [e]))).1 = (replay Z dev (callsOf r pre)).1 := by
  have hi := reach_inv Z dev prog w s h
  obtain ⟨h1, -⟩ := hi.event pre e post hl
  rw [callsOf_snoc]
  by_cases hc : e.cur = some r
  · simp only [hc, ite_true, replay_snoc]
    rw [hc, Option.map_some, (hydratable_some Z dev _ _ _ _ _).1, hx] at h1
    generalize (replay Z dev (callsOf r pre)).1 = d at *
    unfold callD at h1 ⊢
    cases hfd : d.table.find e.key with
    | some ent =>
      simp only [hfd] at h1 ⊢
      cases dev with
      | false => rfl
      | true =>
        cases hfn : (e.f e.now e.before.1).1 with
        | error e' => rfl
        | ok v => cases hs : Z.ser v <;> simp [hfn, hs] at h1 ⊢
    | none =>
      simp only [hfd] at h1 ⊢
      cases hfn : (e.f e.now e.before.1).1 with
      | error e' => rfl
      | ok v => cases hs : Z.ser v <;> simp [hfn, hs] at h1 ⊢
  · simp [hc]

/-! ## Runs from a state on -/

/-- The log only grows. -/
theorem step_log (n : Nat) (s : St W V S E) : s.log <+: (step Z dev n s).log := by
  unfold step
  split
  · split
    · exact List.prefix_rfl
    · split <;> exact List.prefix_rfl
  · split
    · exact List.prefix_rfl
    · rename_i c _ _
      cases c with
      | call key f caught =>
        simp only [exec, doCall]
        split
        · rw [(raise_log Z _ _ _).1]; exact List.prefix_append _ _
        · exact List.prefix_append _ _
      | await d => simp only [exec]; split <;> first | exact List.prefix_rfl | (rw [(raise_log Z _ _ _).1]; exact List.prefix_rfl)
      | join d => simp only [exec]; split <;> first | exact List.prefix_rfl | (rw [(raise_log Z _ _ _).1]; exact List.prefix_rfl)
      | invoke g => simp only [exec]; split <;> first | exact List.prefix_rfl | (rw [(raise_log Z _ _ _).1]; exact List.prefix_rfl)
      | throw e => simp only [exec]; rw [(raise_log Z _ _ _).1]; exact List.prefix_rfl
      | _ => exact List.prefix_rfl

/-- `rs'` comes after `rs` when no render is lost and a result that is new was made after `n` calls
    or more. -/
def Later (n : Nat) (rs rs' : List (Render V S E)) : Prop :=
  ∀ (r : Nat) (x : Render V S E), rs[r]? = some x → ∃ x', rs'[r]? = some x' ∧
    (x'.result = x.result ∨ ∃ y, x'.result = some y ∧ n ≤ y.calls)

theorem Later.rfl' (n : Nat) (rs : List (Render V S E)) : Later n rs rs :=
  fun _ x hx => ⟨x, hx, .inl rfl⟩

theorem Later.trans {n : Nat} {a b c : List (Render V S E)} (h1 : Later n a b) (h2 : Later n b c) :
    Later n a c := by
  intro r x hx
  obtain ⟨x', hx', h⟩ := h1 r x hx
  obtain ⟨x'', hx'', h'⟩ := h2 r x' hx'
  refine ⟨x'', hx'', ?_⟩
  rcases h' with h' | h'
  · rcases h with h | h
    · exact .inl (h'.trans h)
    · rw [← h'] at h; exact .inr h
  · exact .inr h'

theorem Later.modify (n : Nat) (rs : List (Render V S E)) (i : Nat) (g : Render V S E → Render V S E)
    (hg : ∀ x, (g x).result = x.result ∨ ∃ y, (g x).result = some y ∧ n ≤ y.calls) : Later n rs (rs.modify i g) := by
  intro r x hx
  rw [List.getElem?_modify, hx]
  by_cases h : i = r
  · exact ⟨g x, by simp [h], hg x⟩
  · exact ⟨x, by simp [h], .inl rfl⟩

theorem release_later (n now calls : Nat) (hn : n ≤ calls) (r : Option RId) (e : Option (Err E))
    (rs : List (Render V S E)) : Later n rs (release Z now calls r e rs) := by
  cases r with
  | none => exact Later.rfl' _ _
  | some i =>
    refine Later.modify _ _ _ _ fun x => ?_
    by_cases h : x.live = 1
    · exact .inr ⟨_, by simp only [h, ite_true]; rfl, hn⟩
    · left; simp [h]

theorem raise_later (n : Nat) (e : Err E) : ∀ (fs : List (Frame W V E)) (s : St W V S E), n ≤ s.log.length →
    Later n s.renders (raise Z e fs s).renders
  | [], s, _ => Later.rfl' _ _
  | fr :: fs, s, hn => by
    have h1 := release_later Z n s.now s.log.length hn fr.awaitedBy (some e) s.renders
    unfold raise
    simp only
    split
    · exact h1.trans (raise_later n e fs
        { s with ctx := leave fr.kind s.ctx, stack := fs,
                 renders := release Z s.now s.log.length fr.awaitedBy (some e) s.renders } hn)
    · exact h1

theorem step_later (n : Nat) (s : St W V S E) : Later s.log.length s.renders (step Z dev n s).renders := by
  unfold step
  split
  · split
    · exact Later.rfl' _ _
    · split <;> exact Later.rfl' _ _
  · rename_i fr fs _
    split
    · exact release_later Z _ _ _ (Nat.le_refl _) _ _ _
    · rename_i c rest _
      cases c with
      | call key f caught =>
        have h1 : Later s.log.length s.renders (called Z dev s fr key f).renders := by
          simp only [called]
          split
          · rename_i i d _ _
            refine Later.modify _ _ _ _ fun x => ?_
            cases hr : x.result with
            | none => left; rfl
            | some y =>
              simp only [Option.map_some, extend]
              split
              · exact .inr ⟨_, rfl, Nat.le_succ _⟩
              · exact .inl rfl
          · exact Later.rfl' _ _
        simp only [exec, doCall_eq]
        split
        · exact h1.trans (raise_later Z _ _ _ _ (by simp [called]))
        · exact h1
      | await d => simp only [exec]; split <;> first | exact raise_later Z _ _ _ _ (Nat.le_refl _) | exact Later.rfl' _ _
      | join d => simp only [exec]; split <;> first | exact raise_later Z _ _ _ _ (Nat.le_refl _) | exact Later.rfl' _ _
      | invoke g => simp only [exec]; split <;> first | exact raise_later Z _ _ _ _ (Nat.le_refl _) | exact Later.rfl' _ _
      | throw e => exact raise_later Z _ _ _ _ (Nat.le_refl _)
      | comp b =>
        simp only [exec, retain]
        split
        · exact Later.rfl' _ _
        · exact Later.modify _ _ _ _ fun x => .inl rfl
      | render b =>
        intro r x hx
        exact ⟨x, by simp only [exec]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx, .inl rfl⟩
      | _ => exact Later.rfl' _ _

/-- What was logged stays logged, and results made later cover it. -/
theorem reach_later (s : St W V S E) {s' : St W V S E} (h : Reach Z dev s s') :
    s.log <+: s'.log ∧ Later s.log.length s.renders s'.renders := by
  induction h with
  | refl => exact ⟨List.prefix_rfl, Later.rfl' _ _⟩
  | step n _ ih =>
    rename_i s1 _
    refine ⟨ih.1.trans (step_log Z dev n s1), ih.2.trans ?_⟩
    intro r x hx
    obtain ⟨x', hx', h⟩ := step_later Z dev n s1 r x hx
    refine ⟨x', hx', ?_⟩
    rcases h with h | ⟨y, hy, hl⟩
    · exact .inl h
    · exact .inr ⟨y, hy, Nat.le_trans ih.1.length_le hl⟩

theorem Reach.trans {s₀ s s' : St W V S E} (h1 : Reach Z dev s₀ s) (h2 : Reach Z dev s s') :
    Reach Z dev s₀ s' := by
  induction h2 with
  | refl => exact h1
  | step n _ ih => exact .step n ih

/-! ## After an `await` -/

/-- **An `await` suspends the code with its origin** (api.hydratable.server.async-context): the rest
    of the code waits as a task whose origin is a continuation of the awaiting code, awaited by the
    content of the same render. -/
theorem await_suspends (n : Nat) (s : St W V S E) (fr : Frame W V E) (fs : List (Frame W V E)) (d : Nat)
    (rest : List (Stm W V E)) (hs : s.stack = fr :: fs) (hc : fr.code = .await d :: rest) (hsync : fr.sync = false) :
    ∃ g : Frame W V E, (step Z dev n s).tasks = s.tasks ++ [(.time (s.now + d), g)] ∧ g.code = rest ∧
      g.path = .cont :: fr.path ∧ owner g.path = owner fr.path ∧ g.awaitedBy = fr.awaitedBy := by
  refine ⟨{ fr with code := rest, kind := .task, path := .cont :: fr.path }, ?_, rfl, rfl, rfl, rfl⟩
  simp [step, hs, hc, exec, hsync]

theorem raise_tasks (e : Err E) : ∀ (fs : List (Frame W V E)) (s : St W V S E), (raise Z e fs s).tasks = s.tasks
  | [], s => rfl
  | fr :: fs, s => by
    unfold raise
    simp only
    split
    · exact raise_tasks e fs _
    · rfl

/-- **A task waits until it runs** (api.hydratable.server.async-context): a step keeps a waiting task,
    or resumes it. -/
theorem task_waits (n : Nat) (s : St W V S E) (t : Wait × Frame W V E) (ht : t ∈ s.tasks) :
    t ∈ (step Z dev n s).tasks ∨ s.stack = [] ∧ (step Z dev n s).stack = [t.2] := by
  unfold step
  split
  · rename_i hs
    split
    · exact .inl ht
    · rename_i w fr htn
      split
      · exact .inl ht
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
        by_cases hin : i = n
        · subst hin
          rw [htn] at hi; cases hi
          exact .inr ⟨hs, rfl⟩
        · left
          simp only
          rw [List.mem_eraseIdx_iff_getElem?]
          exact ⟨i, hin, hi⟩
  · split
    · exact .inl ht
    · left
      rename_i c _ _
      cases c with
      | call key f caught =>
        simp only [exec, doCall]
        split
        · rw [raise_tasks]; exact ht
        · exact ht
      | await d => simp only [exec]; split <;> first | (rw [raise_tasks]; exact ht) | exact List.mem_append.mpr (.inl ht)
      | join d => simp only [exec]; split <;> first | (rw [raise_tasks]; exact ht) | exact List.mem_append.mpr (.inl ht)
      | invoke g => simp only [exec]; split <;> first | (rw [raise_tasks]; exact ht) | exact ht
      | throw e => simp only [exec]; rw [raise_tasks]; exact ht
      | react d b => exact List.mem_append.mpr (.inl ht)
      | render b => exact List.mem_append.mpr (.inl ht)
      | _ => exact ht

/-- **The code after an `await` calls `hydratable` in its render** (api.hydratable.server.async-context):
    when the task resumes and calls `hydratable`, the call uses the render that the origin of the
    task determines, at the time and with the heap of that moment. -/
theorem task_call (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (i n : Nat) (wt : Wait) (t : Nat) (g : Frame W V E) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (Stm W V E)) (hs : s.stack = []) (ht : s.tasks[i]? = some (wt, g)) (hr : readyAt s wt = some t)
    (hc : g.code = .call key f caught :: rest) :
    ∃ e, (step Z dev n (step Z dev i s)).log = s.log ++ [e] ∧ e.key = key ∧ e.path = g.path ∧
      e.cur = owner g.path := by
  have hs1 : (step Z dev i s).stack = g :: [] := by simp [step, hs, ht, hr]
  have hl1 : (step Z dev i s).log = s.log := by simp [step, hs, ht, hr]
  obtain ⟨h1, -⟩ := call_logged Z dev prog w _ (.step i h) n g [] key f caught rest hs1 hc
  rw [hl1] at h1
  exact ⟨_, h1, rfl, rfl, rfl⟩

/-- **The content waits for the code** (api.hydratable.server.async-context, sec-rendercomponent
    step 6): while a piece of work that the content of the render awaits is running or waiting, the
    render has no result. -/
theorem awaited_unfinished (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (g : Frame W V E) (hg : g ∈ s.stack ∨ g ∈ s.tasks.map (·.2)) (ha : g.awaitedBy = some r) :
    ∃ x, s.renders[r]? = some x ∧ x.result = none := by
  have hi := reach_inv Z dev prog w s h
  have hok : FrameOK s.renders.length g := by
    rcases hg with hg | hg
    · exact hi.frames g hg
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg; exact hi.tasks t ht
  have hlt : r < s.renders.length := by
    rcases hok.awaited with h1 | h1
    · rw [h1] at ha; cases ha
    · exact hok.lt r (h1 ▸ ha)
  refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
  obtain ⟨h1, h2⟩ := hi.live r _ (List.getElem?_eq_getElem hlt)
  have hpos : 0 < awaiting r s.stack s.tasks := by
    unfold awaiting
    rcases hg with hg | hg
    · have : 0 < s.stack.countP (·.awaitedBy == some r) := List.countP_pos_iff.mpr ⟨g, hg, by simpa using ha⟩
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
      have : 0 < s.tasks.countP (·.2.awaitedBy == some r) := List.countP_pos_iff.mpr ⟨t, ht, by simpa using ha⟩
      omega
  cases hres : s.renders[r].result with
  | none => rfl
  | some y =>
    have := h2.mpr (by rw [hres]; rfl)
    omega

/-- A value that a call returned is the value of the entry of its key in the data of its render, for
    every log that contains the call. -/
theorem returned_entry (cs : List (Call V E)) (i : Nat) (c : Call V E) (v : V) (hc : cs[i]? = some c)
    (ho : (replay Z dev cs).2[i]? = some (.ok v)) :
    ∃ ent, (replay Z dev cs).1.table.find c.key = some ent ∧ ent.value = v := by
  obtain ⟨h1, h2⟩ := replay_srvRun Z dev cs
  rw [h2, List.getElem?_map, Option.map_eq_some_iff] at ho
  obtain ⟨o, ho, hv⟩ := ho
  cases o with
  | ok v' t' cl =>
    simp only [toOut, Except.ok.injEq] at hv
    subst hv
    rw [h1]
    exact srvRun_entry (Z.at 0) dev [] cs i c v' t' cl hc ho
  | contextRequired => cases hv
  | threw e => cases hv
  | unserializable => cases hv

theorem replay_outs_length (cs : List (Call V E)) : (replay Z dev cs).2.length = cs.length := by
  rw [(replay_srvRun Z dev cs).2, List.length_map, srvRun_length]

/-- **The entry goes into the table of the render that is being performed**
    (api.hydratable.server.async-context): the running code belongs to the content of the render
    `r` (after any number of `await`s, in a component created after asynchronous work, in a
    function that it calls) and its next statement calls `hydratable`. If the call returns `v`, then
    in every later state the table of `r` has the value `v` for the key, and so has the table
    that the result of `r` transfers, whatever runs in between. -/
theorem async_context (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (n : Nat) (fr : Frame W V E) (fs : List (Frame W V E)) (key : String) (f : Fn W V E) (caught : Bool)
    (rest : List (Stm W V E)) (hs : s.stack = fr :: fs) (hc : fr.code = .call key f caught :: rest)
    (r : RId) (hr : owner fr.path = some r) (x₀ : Render V S E) (hx₀ : s.renders[r]? = some x₀)
    (hun : x₀.result = none) (v : V) (hv : (callEvent Z dev s fr key f).out = .ok v)
    (s' : St W V S E) (h' : Reach Z dev (step Z dev n s) s') (x : Render V S E) (hx : s'.renders[r]? = some x) :
    (∃ ent, x.data.table.find key = some ent ∧ ent.value = v) ∧
      ∀ y, x.result = some y → (∃ ent, y.data.table.find key = some ent ∧ ent.value = v) := by
  have hlog := (call_logged Z dev prog w s h n fr fs key f caught rest hs hc).1
  obtain ⟨hpre, hlat⟩ := reach_later Z dev _ h'
  rw [hlog] at hpre hlat
  have hi' := reach_inv Z dev prog w s' ((Reach.step n h).trans Z dev h')
  -- in every log that contains the call, the replayed data of the render have the entry
  have main : ∀ l : List (Event W V E), s.log ++ [callEvent Z dev s fr key f] <+: l → l <+: s'.log →
      ∃ ent, (replay Z dev (callsOf r l)).1.table.find key = some ent ∧ ent.value = v := by
    intro l ⟨m, hm⟩ ⟨m', hm'⟩
    have houts : outsOf r l = (replay Z dev (callsOf r l)).2 := by
      have h1 := (hi'.data r x hx).2
      rw [← hm'] at h1
      have h2 : callsOf r (l ++ m') = callsOf r l ++ callsOf r m' := by simp [callsOf]
      have h3 : outsOf r (l ++ m') = outsOf r l ++ outsOf r m' := by simp [outsOf]
      have hlen : (outsOf r l).length = (callsOf r l).length := by simp [callsOf, outsOf]
      have h4 : (replay Z dev (callsOf r l ++ callsOf r m')).2.take (callsOf r l).length =
          (replay Z dev (callsOf r l)).2 := by
        have : ∀ (cs : List (Call V E)) (p : HData V S × List (Except (Err E) V)),
            ∃ os, (replayFrom Z dev p cs).2 = p.2 ++ os := by
          intro cs
          induction cs with
          | nil => intro p; exact ⟨[], by simp [replayFrom]⟩
          | cons c cs ih =>
            intro p
            obtain ⟨os, h⟩ := ih ((callD Z dev p.1 c).2, p.2 ++ [(callD Z dev p.1 c).1])
            exact ⟨[(callD Z dev p.1 c).1] ++ os, by
              rw [← List.append_assoc]; exact h⟩
        obtain ⟨os, h⟩ := this (callsOf r m') (replay Z dev (callsOf r l))
        have h5 : replay Z dev (callsOf r l ++ callsOf r m') =
            replayFrom Z dev (replay Z dev (callsOf r l)) (callsOf r m') := by
          simp [replay, replayFrom, List.foldl_append]
        rw [h5, h, ← replay_outs_length Z dev (callsOf r l), List.take_left]
      rw [h2, h3] at h1
      rw [← h4, ← h1, ← hlen, List.take_left]
    have hc1 : callsOf r l = callsOf r s.log ++
        ⟨key, (f s.now s.heap.1).1⟩ :: callsOf r m := by
      rw [← hm]
      have : callsOf r (s.log ++ [callEvent Z dev s fr key f] ++ m) =
        callsOf r (s.log ++ [callEvent Z dev s fr key f]) ++ callsOf r m := by
          simp only [callsOf, List.filter_append, List.map_append]
      rw [this, callsOf_snoc]; simp [callEvent, hr]
    have ho1 : outsOf r l = outsOf r s.log ++ .ok v :: outsOf r m := by
      rw [← hm]
      have : outsOf r (s.log ++ [callEvent Z dev s fr key f] ++ m) =
        outsOf r (s.log ++ [callEvent Z dev s fr key f]) ++ outsOf r m := by
          simp only [outsOf, List.filter_append, List.map_append]
      rw [this, outsOf_snoc, hv]; simp [callEvent, hr]
    have hlen : (outsOf r s.log).length = (callsOf r s.log).length := by simp [callsOf, outsOf]
    refine returned_entry Z dev (callsOf r l) (callsOf r s.log).length ⟨key, (f s.now s.heap.1).1⟩ v ?_ ?_
    · rw [hc1]; simp
    · rw [← houts, ho1, ← hlen]; simp
  refine ⟨?_, fun y hy => ?_⟩
  · rw [(hi'.data r x hx).1]
    exact main _ hpre List.prefix_rfl
  · obtain ⟨-, -, hle, hyc⟩ := hi'.result r x y hx hy
    have hdat : y.data = (replay Z dev (callsOf r (s'.log.take y.calls))).1 := by rw [hyc]; rfl
    rw [hdat]
    refine main _ ?_ (List.take_prefix _ _)
    -- the render had no result before the call, so its result was made after the call
    have hbefore : ∃ x1, (step Z dev n s).renders[r]? = some x1 ∧
        (x1.result = none ∨ ∃ y1, x1.result = some y1 ∧ s.log.length + 1 ≤ y1.calls) := by
      have : Later (s.log.length + 1) (called Z dev s fr key f).renders (step Z dev n s).renders := by
        simp only [step, hs, hc, exec, doCall_eq]
        split
        · exact raise_later Z _ _ _ _ (by simp [called])
        · exact Later.rfl' _ _
      have hcalled : ∃ x1, (called Z dev s fr key f).renders[r]? = some x1 ∧ x1.result = none := by
        simp only [called]
        split
        · rw [List.getElem?_modify, hx₀]
          simp only [Option.map_eq_map, Option.map_some]
          refine ⟨_, rfl, ?_⟩
          split
          · simp [hun]
          · exact hun
        · exact ⟨x₀, hx₀, hun⟩
      obtain ⟨x1, hx1, hn1⟩ := hcalled
      obtain ⟨x2, hx2, h2⟩ := this r x1 hx1
      refine ⟨x2, hx2, ?_⟩
      rcases h2 with h2 | h2
      · exact .inl (h2.trans hn1)
      · exact .inr h2
    obtain ⟨x1, hx1, h1⟩ := hbefore
    obtain ⟨x2, hx2, h2⟩ := hlat r x1 hx1
    rw [hx] at hx2; cases hx2
    have hcalls : s.log.length + 1 ≤ y.calls := by
      rcases h2 with h2 | ⟨y2, hy2, hle2⟩
      · rcases h1 with h1 | ⟨y1, hy1, hle1⟩
        · rw [h2, h1] at hy; cases hy
        · rw [h2, hy1] at hy; cases hy; exact hle1
      · rw [hy] at hy2; cases hy2; simpa using hle2
    refine List.prefix_take_iff.mpr ⟨hpre, ?_⟩
    simpa using hcalls

/-! ## Independent tables -/

/-- **Independent tables** (api.hydratable.server.isolation): in every state of every interleaving of
    any number of renders, the outcomes of the calls of the render `r` and its table are those of
    `srvRun` for its own calls alone, from the empty table; and the result of `r` (its warnings,
    its error or its script) is made from its own calls alone. -/
theorem isolation (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) :
    x.data.table = (srvRun (Z.at 0) dev [] (callsOf r s.log)).2 ∧
      outsOf r s.log = (srvRun (Z.at 0) dev [] (callsOf r s.log)).1.map toOut ∧
      ∀ y, x.result = some y →
        y = complete Z y.contentAt y.contentCalls (replay Z dev (callsOf r (s.log.take y.contentCalls))).1.table
          y.calls y.err (replay Z dev (callsOf r (s.log.take y.calls))).1 := by
  have hi := reach_inv Z dev prog w s h
  obtain ⟨h1, h2⟩ := hi.data r x hx
  obtain ⟨h3, h4⟩ := replay_srvRun Z dev (callsOf r s.log)
  exact ⟨by rw [h1, h3], by rw [h2, h4], fun y hy => (hi.result r x y hx hy).2.2.2⟩

/-- A call of the render `r` in the log whose function returned `v` for the key. -/
def MadeIn (r : RId) (log : List (Event W V E)) (k : String) (v : V) : Prop :=
  ∃ e ∈ log, owner e.path = some r ∧ e.key = k ∧ (e.f e.now e.before.1).1 = .ok v

/-- **No value crosses renders** (api.hydratable.server.isolation): a value that a call of the render
    `r` returns, one that it compares, and one that the result of `r` transfers were each returned
    by the function of a call of `r` itself, with the same key. -/
theorem isolation_values (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) :
    (∀ e ∈ s.log, e.cur = some r → ∀ v, e.out = .ok v → MadeIn r s.log e.key v) ∧
      (∀ p ∈ x.data.cmps, ∃ k, MadeIn r s.log k p.1 ∧ MadeIn r s.log k p.2) ∧
      ∀ y, x.result = some y → ∀ e ∈ y.data.table, MadeIn r s.log e.1 e.2.value := by
  have hi := reach_inv Z dev prog w s h
  have lift : ∀ (l : List (Event W V E)), l <+: s.log → ∀ k v, Made (callsOf r l) k v → MadeIn r s.log k v := by
    intro l hl k v ⟨c, hc, hk, hf⟩
    simp only [callsOf, List.mem_map, List.mem_filter] at hc
    obtain ⟨e, ⟨he, hcur⟩, rfl⟩ := hc
    have hmem := hl.subset he
    exact ⟨e, hmem, by rw [← (hi.cur e hmem).1]; simpa using hcur, hk, hf⟩
  obtain ⟨h1, h2⟩ := hi.data r x hx
  refine ⟨fun e he hcur v hv => ?_, ?_, fun y hy e he => ?_⟩
  · -- the outcome of the call is the value of the entry of its key, which one of the calls made
    obtain ⟨i, hi'⟩ : ∃ i : Nat, (s.log.filter (·.cur == some r))[i]? = some e :=
      List.mem_iff_getElem?.mp (List.mem_filter.mpr ⟨he, by simpa using hcur⟩)
    obtain ⟨ent, hf, hval⟩ := returned_entry Z dev (callsOf r s.log) i ⟨e.key, (e.f e.now e.before.1).1⟩ v
      (by simp only [callsOf, List.getElem?_map, hi']; rfl)
      (by rw [← h2]; simp only [outsOf, List.getElem?_map, hi', Option.map_some, hv])
    simp only [Table.find, Option.map_eq_some_iff] at hf
    obtain ⟨a, ha, rfl⟩ := hf
    have hk : a.1 = e.key := by simpa using List.find?_some ha
    have := ((replay_values Z dev (callsOf r s.log)).1 a (List.mem_of_find?_eq_some ha)).1
    rw [hk, hval] at this
    exact lift _ List.prefix_rfl _ _ this
  · intro p hp
    rw [h1] at hp
    obtain ⟨k, a, b⟩ := (replay_values Z dev (callsOf r s.log)).2.1 p hp
    exact ⟨k, lift _ List.prefix_rfl _ _ a, lift _ List.prefix_rfl _ _ b⟩
  · have hyc := (hi.result r x y hx hy).2.2.2
    have : y.data = (replay Z dev (callsOf r (s.log.take y.calls))).1 := by rw [hyc]; rfl
    rw [this] at he
    exact lift _ (List.take_prefix _ _) _ _ ((replay_values Z dev _).1 e he).1

/-- **Two runs, one render** (api.hydratable.server.isolation): take two states of any two programs
    under any interleavings. When a render of the one has made the same calls as a render of the
    other, both have the same table and got the same outcomes, whatever the other renders did. -/
theorem isolation_two (prog₁ prog₂ : List (Stm W V E)) (w₁ w₂ : W) (s₁ s₂ : St W V S E)
    (h₁ : Reach Z dev (init prog₁ w₁) s₁) (h₂ : Reach Z dev (init prog₂ w₂) s₂) (r₁ r₂ : RId)
    (x₁ x₂ : Render V S E) (hx₁ : s₁.renders[r₁]? = some x₁) (hx₂ : s₂.renders[r₂]? = some x₂)
    (hc : callsOf r₁ s₁.log = callsOf r₂ s₂.log) :
    x₁.data = x₂.data ∧ outsOf r₁ s₁.log = outsOf r₂ s₂.log := by
  have a := (reach_inv Z dev prog₁ w₁ s₁ h₁).data r₁ x₁ hx₁
  have b := (reach_inv Z dev prog₂ w₂ s₂ h₂).data r₂ x₂ hx₂
  rw [a.1, a.2, b.1, b.2, hc]; exact ⟨rfl, rfl⟩

/-! ## The end of a render -/

/-- **When the content is produced** (sec-rendercomponent step 6, api.hydratable.server.unresolved): a
    render has a result exactly when no piece of work that its content awaits is running or
    waiting. -/
theorem content_produced (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) :
    x.result.isSome = true ↔ ∀ g, g ∈ s.stack ∨ g ∈ s.tasks.map (·.2) → g.awaitedBy ≠ some r := by
  constructor
  · intro hres g hg ha
    obtain ⟨x', hx', hn⟩ := awaited_unfinished Z dev prog w s h r g hg ha
    rw [hx] at hx'; cases hx'
    rw [hn] at hres; cases hres
  · intro hno
    obtain ⟨h1, h2⟩ := (reach_inv Z dev prog w s h).live r x hx
    rw [← h2, h1]
    have a : s.stack.countP (·.awaitedBy == some r) = 0 := by
      rw [List.countP_eq_zero]; intro g hg; simpa using hno g (.inl hg)
    have b : s.tasks.countP (·.2.awaitedBy == some r) = 0 := by
      rw [List.countP_eq_zero]; intro t ht; simpa using hno t.2 (.inr (List.mem_map_of_mem ht))
    simp only [awaiting]; omega

/-- The promises contained in the values of the entries of a table. -/
def promsOf (t : Table V S) : List TProm := t.flatMap fun e => Z.proms e.2.value

theorem filter_pending (t : Table V S) (T : Nat) :
    ((promisesOf (Z.at T) t).filter (fun p => !p.settledEarly)).length =
      ((promsOf Z t).filter (·.pendingAt T)).length := by
  have : promisesOf (Z.at T) t = (promsOf Z t).map fun p => ⟨!p.pendingAt T, p.settle⟩ := by
    simp only [promisesOf, promsOf, TSer.at, List.map_flatMap]
  rw [this, List.filter_map, List.length_map]
  congr 2
  funext p; simp

/-- **One warning for each unresolved promise** (api.hydratable.server.unresolved): when the content
    of an asynchronous render has been produced, at the time `y.contentAt`, the runtime warnings are
    one `unresolved_hydratable` for each promise contained in the value of an entry of its table
    at that time (`content_table`) that has not settled by then, and nothing else. -/
theorem unresolved_warnings (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (hok : y.err = none) :
    y.warnings = List.replicate ((promsOf Z y.contentTable).filter (·.pendingAt y.contentAt)).length
      "unresolved_hydratable" := by
  have hyc := ((reach_inv Z dev prog w s h).result r x y hx hy).2.2.2
  have hw : y.warnings = (serializeHydratables (L := Unit) (Z.at y.contentAt) [] false y.contentTable).1 := by
    rw [hyc]; simp [complete, hok]
  rw [hw]
  cases ht : y.contentTable with
  | nil => simp [serializeHydratables, promsOf]
  | cons e t =>
    rw [serialize_unresolved _ _ _ _ (by simp), ← filter_pending]
    exact List.map_const' ..

/-- **The table at the end of the content** (api.hydratable.server.unresolved,
    sec-serializehydratables): `contentTable` is the table that the calls of the render made until its
    content was produced, and `data` the hydratable data after those made until the render settled. -/
theorem content_table (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y) :
    y.contentTable = (srvRun (Z.at 0) dev [] (callsOf r (s.log.take y.contentCalls))).2 ∧
      y.data.table = (srvRun (Z.at 0) dev [] (callsOf r (s.log.take y.calls))).2 ∧ y.contentCalls ≤ y.calls := by
  obtain ⟨-, h1, -, h2⟩ := (reach_inv Z dev prog w s h).result r x y hx hy
  refine ⟨?_, ?_, h1⟩
  · rw [← (replay_srvRun Z dev _).1, h2]; rfl
  · rw [← (replay_srvRun Z dev _).1, h2]; rfl

/-- The entries at the end of the content are still there when the render settles. -/
theorem content_kept (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y) :
    y.contentTable <+: y.data.table := by
  obtain ⟨-, h1, -, h2⟩ := (reach_inv Z dev prog w s h).result r x y hx hy
  have hc : y.contentTable = (replay Z dev (callsOf r (s.log.take y.contentCalls))).1.table := by rw [h2]; rfl
  have hd : y.data = (replay Z dev (callsOf r (s.log.take y.calls))).1 := by rw [h2]; rfl
  have grow : ∀ (cs : List (Call V E)) (p : HData V S × List (Except (Err E) V)),
      p.1.table <+: (replayFrom Z dev p cs).1.table := by
    intro cs
    induction cs with
    | nil => intro p; exact List.prefix_rfl
    | cons c cs ih =>
      intro p
      refine List.IsPrefix.trans ?_ (ih _)
      simp only [callD]
      split
      · split
        · split
          · exact List.prefix_rfl
          · split <;> exact List.prefix_rfl
        · exact List.prefix_rfl
      · split
        · exact List.prefix_rfl
        · split
          · exact List.prefix_rfl
          · exact List.prefix_append _ _
  obtain ⟨m, hm⟩ : s.log.take y.contentCalls <+: s.log.take y.calls :=
    List.prefix_take_iff.mpr ⟨List.take_prefix _ _, by rw [List.length_take]; omega⟩
  rw [hc, hd, ← hm]
  have : callsOf r (s.log.take y.contentCalls ++ m) = callsOf r (s.log.take y.contentCalls) ++ callsOf r m := by
    simp [callsOf]
  rw [this]
  have h5 : replay Z dev (callsOf r (s.log.take y.contentCalls) ++ callsOf r m) =
      replayFrom Z dev (replay Z dev (callsOf r (s.log.take y.contentCalls))) (callsOf r m) := by
    simp [replay, replayFrom, List.foldl_append]
  rw [h5]; exact grow _ _

theorem settledBy_le (T : Nat) (ps : List TProm) : T ≤ settledBy T ps ∧ ∀ p ∈ ps, p.settlesAt ≤ settledBy T ps := by
  induction ps generalizing T with
  | nil => simp [settledBy]
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := ih (max T p.settlesAt)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 q hq

/-- **The render still waits** (api.hydratable.server.unresolved): its promise settles only when every
    promise contained in the value of an entry has settled. -/
theorem unresolved_waits (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (hok : y.err = none) : y.contentAt ≤ y.at_ ∧ ∀ p ∈ promsOf Z y.data.table, p.settlesAt ≤ y.at_ := by
  have hyc := ((reach_inv Z dev prog w s h).result r x y hx hy).2.2.2
  have hw : y.at_ = settledBy y.contentAt (promsOf Z y.data.table ++
      y.data.cmps.flatMap fun p => Z.proms p.1 ++ Z.proms p.2) := by
    rw [hyc]; simp [complete, hok, promsOf]
  rw [hw]
  obtain ⟨h1, h2⟩ := settledBy_le y.contentAt (promsOf Z y.data.table ++
      y.data.cmps.flatMap fun p => Z.proms p.1 ++ Z.proms p.2)
  exact ⟨h1, fun p hp => h2 p (List.mem_append.mpr (.inl hp))⟩

/-- **And transfers the value** (api.hydratable.server.unresolved, sec-serializehydratables): when the
    promises of the hydratable values are fulfilled with serializable values and the comparisons
    succeed, the render succeeds with the script of all entries as its head, whether or not promises were
    unresolved when the content was produced. -/
theorem unresolved_out (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (hok : y.err = none) (ht : y.data.table ≠ []) (hcmp : compareAll Z y.data.cmps = none)
    (hf : ∀ e ∈ y.data.table, Fulfilled Z e.2.value) :
    ∃ res, y.out = .ok res ∧ res.head = String.ofList (serList
      [scriptElem (L := Unit) (Z.at y.contentAt) [] false y.data.table]) := by
  have hyc := ((reach_inv Z dev prog w s h).result r x y hx hy).2.2.2
  have ho : y.out = (complete (E := E) Z y.contentAt y.contentCalls y.contentTable y.calls none y.data).out := by
    rw [hok] at hyc
    have hdat : y.data = (replay Z dev (callsOf r (s.log.take y.calls))).1 := by rw [hyc]; rfl
    rw [hdat]; exact (congrArg Result.out hyc).trans rfl
  have hs : (serializeHydratables (L := Unit) (Z.at y.contentAt) [] false y.data.table).2 =
      .ok (some (scriptElem (Z.at y.contentAt) [] false y.data.table)) := by
    rw [serialize_script _ _ _ _ ht]
    intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
    simp only [TSer.at, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hf e he q hq
  rw [ho, out_none, hcmp]
  simp only [hydrOf, hs]
  exact ⟨_, rfl, rfl⟩

/-! ## Clobbering -/

/-- The values that the functions given to `hydratable` returned in the render `r` have only promises that are fulfilled with serializable values. -/
def AllFulfilled (r : RId) (log : List (Event W V E)) : Prop :=
  ∀ c ∈ callsOf r log, ∀ v, c.fn = .ok v → Fulfilled Z v

/-- SerializeHydratables fails with no other code than `hydratable_serialization_failed`
    (sec-serializehydratables step 4). -/
theorem serialize_code (Z' : Ser V S) (nonce : Str) (hash : Bool) (sha : String → String) (t : Table V S)
    (code : String) (h : (hydrOf Z' nonce hash sha).serialize t = .error code) :
    code = "hydratable_serialization_failed" := by
  simp only [hydrOf] at h
  cases hs : (serializeHydratables (L := Unit) Z' nonce hash t).2 with
  | ok o => rw [hs] at h; cases o <;> cases h
  | error c =>
    rw [hs] at h
    simp only [Except.error.injEq] at h
    subst h
    simp only [serializeHydratables] at hs
    split at hs
    · cases hs
    · split at hs
      · simp only [Except.error.injEq] at hs; exact hs.symm
      · cases hs

theorem allFulfilled_cmps (cs : List (Call V E)) (hf : ∀ c ∈ cs, ∀ v, c.fn = .ok v → Fulfilled Z v) :
    ∀ p ∈ (replay Z dev cs).1.cmps, Fulfilled Z p.1 ∧ Fulfilled Z p.2 := by
  intro p hp
  obtain ⟨k, ⟨a, ha, -, hav⟩, ⟨b, hb, -, hbv⟩⟩ := (replay_values Z dev cs).2.1 p hp
  exact ⟨hf a ha _ hav, hf b hb _ hbv⟩

/-- **Clobbering** (api.hydratable.server.clobbering, api.hydratable.server.clobbering-equal): let the
    content of the asynchronous render `r` have been produced, and take its calls of `hydratable`
    until it settled, whose promises are all fulfilled. The awaited render fails with
    `hydratable_clobbering` exactly in development mode and when the function of a call returned a
    value whose serialization, with the fulfillment values of its promises, differs from that of
    the first value that was registered for its key. It does not matter whether the component
    catches the exceptions of its calls, how the renders interleave, or when the promises settle. -/
theorem clobbering (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z dev (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (hok : y.err = none) (hf : AllFulfilled Z r (s.log.take y.calls)) :
    y.out = .error (.svelte "hydratable_clobbering") ↔
      dev = true ∧ ∃ (j : Nat) (cj : Call V E) (v : V) (sw sv : S),
        (callsOf r (s.log.take y.calls))[j]? = some cj ∧ cj.fn = .ok v ∧ Z.ser v = some sw ∧
        firstSer (Z.at 0) ((callsOf r (s.log.take y.calls)).take j) cj.key = some sv ∧ sw ≠ sv := by
  have hyc := ((reach_inv Z dev prog w s h).result r x y hx hy).2.2.2
  rw [hok] at hyc
  have ho : y.out = (complete (E := E) Z y.contentAt y.contentCalls
      (replay Z dev (callsOf r (s.log.take y.contentCalls))).1.table y.calls none
      (replay Z dev (callsOf r (s.log.take y.calls))).1).out := congrArg Result.out hyc
  have hiff := render_fails_iff (E := E) (Z.at 0) dev (callsOf r (s.log.take y.calls))
  simp only [TSer.at] at hiff ⊢
  rw [← hiff, ho, out_none]
  have ha := cmps_agree Z dev (callsOf r (s.log.take y.calls))
  simp only [TSer.at] at ha
  rcases compareAll_fulfilled Z _ (allFulfilled_cmps Z dev _ hf) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    refine ⟨fun h3 => ?_, fun h3 => absurd h3 (ha.mp h2)⟩
    cases hs : (hydrOf (Z.at y.contentAt) [] false id).serialize
        (replay Z dev (callsOf r (s.log.take y.calls))).1.table with
    | ok sc => simp only [hs] at h3; cases h3
    | error code =>
      simp only [hs, Except.error.injEq, Api.Exc.svelte.injEq] at h3
      have := serialize_code _ _ _ _ _ _ hs
      rw [h3] at this
      exact absurd this (by decide)
  · rw [h1]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    exact Classical.byContradiction fun h3 => h2 (ha.mpr h3)

/-- **A clobbered render never succeeds** (api.hydratable.server.clobbering): also when promises of the
    values are rejected, in development mode a render in which a call clobbered fails. -/
theorem clobbering_fails (prog : List (Stm W V E)) (w : W) (s : St W V S E) (h : Reach Z true (init prog w) s)
    (r : RId) (x : Render V S E) (hx : s.renders[r]? = some x) (y : Result V S E) (hy : x.result = some y)
    (j : Nat) (cj : Call V E) (v : V) (sw sv : S)
    (h1 : (callsOf r (s.log.take y.calls))[j]? = some cj) (h2 : cj.fn = .ok v) (h3 : Z.ser v = some sw)
    (h4 : firstSer (Z.at 0) ((callsOf r (s.log.take y.calls)).take j) cj.key = some sv) (h5 : sw ≠ sv) :
    ∀ res, y.out ≠ .ok res := by
  intro res hres
  have hyc := ((reach_inv Z true prog w s h).result r x y hx hy).2.2.2
  have ho := congrArg Result.out hyc
  cases he : y.err with
  | some e => rw [he, out_some, hres] at ho; cases ho
  | none =>
    rw [he, out_none, hres] at ho
    have hn : srvRunR (Z.at 0) true [] (callsOf r (s.log.take y.calls)) = none :=
      (render_fails_iff (Z.at 0) true _).mpr ⟨rfl, j, cj, v, sw, sv, h1, h2, h3, h4, h5⟩
    cases hc : compareAll Z (replay Z true (callsOf r (s.log.take y.calls))).1.cmps with
    | some code => rw [hc] at ho; cases ho
    | none => exact (cmps_agree Z true _).mp (compareAll_none Z _ hc) hn

end

end SvelteSSR.Pkg18SsrHydration03
