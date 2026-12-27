/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: a boundary renders its content as a fragment would
  (svelte-boundary.content).

  `strip` replaces each boundary of a template by its content (a component without a script, which is a group of
  nodes and nothing else). `run_strip`: a run in which no boundary takes an exception or creates its pending snippet has the
  same outcomes, events of user code and document as the run of the stripped template: also the nodes have the same
  identity.
-/
import SvelteRender.Pkg16SpecialElements11Log

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type}

mutual
/-- The template with each boundary replaced by its content. -/
def strip : Cm V X → Cm V X
  | .lit s => .lit s
  | .err => .err
  | .text e => .text e
  | .wait => .wait
  | .elem t on cs => .elem t on (stripL cs)
  | .ife e a b => .ife e (stripL a) (stripL b)
  | .comp ds cs => .comp ds (stripL cs)
  | .snip n cs => .snip n cs
  | .bnd _ _ _ _ _ cs => .comp [] (stripL cs)
def stripL : List (Cm V X) → List (Cm V X)
  | [] => []
  | c :: cs => strip c :: stripL cs
end

mutual
/-- The instance with each boundary replaced by its content. -/
def stripI : Inst V X → Inst V X
  | .none => .none
  | .lit id s => .lit id s
  | .err id x => .err id x
  | .text id e seen v => .text id e seen v
  | .wait => .wait
  | .elem id t on ks => .elem id t on (stripIL ks)
  | .ife e seen c a b ev ks => .ife e seen c (stripL a) (stripL b) ev (stripIL ks)
  | .comp its ks => .comp its (stripIL ks)
  | .bnd _ _ _ main _ => .comp [] (stripIL main)
def stripIL : List (Inst V X) → List (Inst V X)
  | [] => []
  | i :: is => stripI i :: stripIL is
end

mutual
/-- Every boundary shows its content. -/
def shown : Inst V X → Bool
  | .elem _ _ _ ks | .ife _ _ _ _ _ _ ks | .comp _ ks => shownL ks
  | .bnd _ _ .content main _ => shownL main
  | .bnd _ _ _ _ _ => false
  | _ => true
def shownL : List (Inst V X) → Bool
  | [] => true
  | i :: is => shown i && shownL is
end

mutual
/-- A boundary that shows its content has the nodes of its content, in place. -/
theorem dom_strip (sv : V → String) (sx : X → String) : ∀ i : Inst V X, shown i = true → dom sv sx (stripI i) = dom sv sx i
  | .none, _ | .lit _ _, _ | .err _ _, _ | .text _ _ _ _, _ | .wait, _ => rfl
  | .elem _ _ _ ks, h => by simp only [stripI, dom, domL_strip sv sx ks (by simpa [shown] using h)]
  | .ife _ _ _ _ _ _ ks, h => by simp only [stripI, dom, domL_strip sv sx ks (by simpa [shown] using h)]
  | .comp _ ks, h => by simp only [stripI, dom, domL_strip sv sx ks (by simpa [shown] using h)]
  | .bnd _ _ .content main _, h => by simp only [stripI, dom, domL_strip sv sx main (by simpa [shown] using h)]
  | .bnd _ _ .pending _ _, h | .bnd _ _ (.hold _ _) _ _, h | .bnd _ _ (.failed _) _ _, h => by simp [shown] at h
theorem domL_strip (sv : V → String) (sx : X → String) : ∀ is : List (Inst V X), shownL is = true →
    domL sv sx (stripIL is) = domL sv sx is
  | [], _ => rfl
  | i :: is, h => by
    simp only [shownL, Bool.and_eq_true] at h
    simp only [stripIL, domL, dom_strip sv sx i h.1, domL_strip sv sx is h.2]
end

/-! ## Related states -/

/-- An event of user code. -/
def Ev.user : Ev V X → Bool
  | .ran _ | .onerror .. => true
  | _ => false

/-- An event other than that a boundary takes an exception or creates its pending snippet. -/
def Ev.calm : Ev V X → Bool
  | .took .. | .pend _ => false
  | _ => true

/-- In these events no boundary takes an exception or creates its pending snippet. -/
def Quiet (l : List (Ev V X)) : Prop := l.all Ev.calm = true

theorem Quiet.left {l m : List (Ev V X)} (h : Quiet (l ++ m)) : Quiet l := by
  simp only [Quiet, List.all_append, Bool.and_eq_true] at h ⊢
  exact h.1

/-- The states of a run and of the run of the stripped template: they differ in the numbers of the boundaries and in the
    events that user code does not see; no boundary task is queued. -/
structure SimS (s t : St V X) : Prop where
  nid : t.nid = s.nid
  nd : t.nd = s.nd
  memo : t.memo = s.memo
  tasks : s.tasks = []
  tasks' : t.tasks = []
  log : t.log.filter Ev.user = s.log.filter Ev.user

theorem SimS.emit {s t : St V X} (h : SimS s t) (e : Ev V X) : SimS (s.emit e) (t.emit e) :=
  ⟨h.nid, h.nd, h.memo, h.tasks, h.tasks', by simp only [St.emit, List.filter_append, h.log]⟩

theorem SimS.emit2 {s t : St V X} (h : SimS s t) {e e' : Ev V X} (he : e.user = false) (he' : e'.user = false) :
    SimS (s.emit e) (t.emit e') :=
  ⟨h.nid, h.nd, h.memo, h.tasks, h.tasks', by simp [St.emit, List.filter_append, h.log, he, he']⟩

theorem SimS.put {s t : St V X} (h : SimS s t) (id : Nat) (m : Memo V X) : SimS (s.put id m) (t.put id m) :=
  ⟨h.nid, h.nd, by simp only [St.put, h.memo], h.tasks, h.tasks', h.log⟩

/-- A scope without the boundaries around the owners. -/
def bare (ds : List (D V X)) : List (D V X) := ds.map fun d => { d with stk := [] }

/-- The result of user code in the two runs: equal, unless a boundary around the owner of a derived takes the exception of
    the derived. -/
def Sim {α : Type} (p q : St V X × Except (Exn X) α) : Prop :=
  (∃ n x, p.2 = .error (.to n x)) ∨ (q.2 = p.2 ∧ SimS p.1 q.1)

theorem Sim.elim {α : Type} {s : St V X} {r : Except (Exn X) α} {q : St V X × Except (Exn X) α} (h : Sim (s, r) q) :
    (∃ n x, r = .error (.to n x)) ∨ ∃ t, q = (t, r) ∧ SimS s t := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨q.1, Prod.ext rfl h1, h2⟩

theorem Sim.same {α : Type} {s t : St V X} (r : Except (Exn X) α) (h : SimS s t) : Sim (s, r) (t, r) := .inr ⟨rfl, h⟩

theorem runEx_sim {rd rd' : Sig → St V X → St V X × Except (Exn X) V}
    (h : ∀ g s t, SimS s t → Sim (rd g s) (rd' g t)) (e : Ex V X) (s t : St V X) (hs : SimS s t) :
    (∃ n x, (runEx rd e s).2.2 = .error (.to n x)) ∨ ∃ t', runEx rd' e t = (t', (runEx rd e s).2) ∧ SimS (runEx rd e s).1 t' := by
  induction e generalizing s t with
  | ret v => exact .inr ⟨t, rfl, hs⟩
  | throw x => exact .inr ⟨t, rfl, hs⟩
  | read g k ih =>
    have h1 := h g s t hs
    simp only [runEx]
    rcases hr : rd g s with ⟨s1, r⟩
    rw [hr] at h1
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r with
      | error e => exact .inr ⟨t1, rfl, h3⟩
      | ok v =>
        rcases ih v s1 t1 h3 with ⟨n, x, h4⟩ | ⟨t2, h4, h5⟩
        · exact .inl ⟨n, x, h4⟩
        · exact .inr ⟨t2, by dsimp only; rw [h4], h5⟩

variable (env : Env V)

theorem readSig_sim {t0 t0' : Touch V X} (h : ∀ n s t, SimS s t → Sim (t0 n s) (t0' n t)) (g : Sig) (s t : St V X) (hs : SimS s t) :
    Sim (readSig env t0 g s) (readSig env t0' g t) := by
  cases g with
  | src i => exact Sim.same _ hs
  | der n =>
    have h1 := h n s t hs
    simp only [readSig]
    rcases hr : t0 n s with ⟨s1, r⟩
    rw [hr] at h1
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      rcases r with e | (x | v)
      · exact Sim.same _ h3
      · exact Sim.same _ h3
      · exact Sim.same _ h3

theorem evalD_sim {rd rd' : Sig → St V X → St V X × Except (Exn X) V}
    (h : ∀ g s t, SimS s t → Sim (rd g s) (rd' g t)) (d : D V X) (s t : St V X) (hs : SimS s t) :
    Sim (evalD env rd d s) (evalD env rd' { d with stk := [] } t) := by
  have h1 := runEx_sim h d.body s t hs
  unfold evalD
  rcases hr : runEx rd d.body s with ⟨s1, seen, r⟩
  rw [hr] at h1
  rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
  · dsimp only at h1
    subst h1
    exact .inl ⟨n, x, rfl⟩
  · rw [h2]
    match r with
    | .ok v => exact Sim.same _ (h3.put ..)
    | .error (.to n x) => exact .inl ⟨n, x, rfl⟩
    | .error (.out x) => exact Sim.same _ h3
    | .error (.up x) =>
      dsimp only [firstAble]
      split
      · split
        · exact .inl ⟨_, _, rfl⟩
        · exact Sim.same _ ((h3.emit2 rfl rfl).put ..)
      · exact Sim.same _ (h3.put ..)

variable [Vals V]

theorem chk_sim {t0 t0' : Touch V X} (h : ∀ n s t, SimS s t → Sim (t0 n s) (t0' n t)) (l : Seen V) (s t : St V X) (hs : SimS s t) :
    Sim (chk t0 l s) (chk t0' l t) := by
  induction l generalizing s t with
  | nil => exact Sim.same _ hs
  | cons p l ih =>
    obtain ⟨g, v⟩ := p
    cases g with
    | src i => exact ih s t hs
    | der n =>
      have h1 := h n s t hs
      simp only [chk]
      rcases hr : t0 n s with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
      · exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        rcases r with e | (x | w)
        · exact Sim.same _ h3
        · exact Sim.same _ h3
        · dsimp only
          split
          · exact ih s1 t1 h3
          · exact Sim.same _ h3

theorem dirty_sim {t0 t0' : Touch V X} (h : ∀ n s t, SimS s t → Sim (t0 n s) (t0' n t)) (l : Seen V) (s t : St V X) (hs : SimS s t) :
    Sim (dirty env t0 l s) (dirty env t0' l t) := by
  unfold dirty
  split
  · exact Sim.same _ hs
  · exact chk_sim h l s t hs

theorem touch_sim (ds : List (D V X)) (n : Nat) (s t : St V X) (hs : SimS s t) :
    Sim (touch env ds n s) (touch env (bare ds) n t) := by
  induction ds generalizing n s t with
  | nil => exact Sim.same _ hs
  | cons d ds ih =>
    cases n with
    | succ n => exact ih n s t hs
    | zero =>
      have he := fun s t hs => evalD_sim env (readSig_sim env ih) d s t hs
      simp only [bare, List.map_cons, touch, hs.memo]
      split
      · exact he s t hs
      · rename_i m _
        have h1 := dirty_sim env ih m.seen s t hs
        rcases hr : dirty env (touch env ds) m.seen s with ⟨s1, r⟩
        rw [hr] at h1
        rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
        · exact .inl ⟨n, x, rfl⟩
        · simp only [bare] at h2
          rw [h2]
          rcases r with e | (_ | _)
          · exact Sim.same _ h3
          · exact Sim.same _ h3
          · exact he s1 t1 h3

theorem call_sim (ds : List (D V X)) (e : Ex V X) (s t : St V X) (hs : SimS s t) :
    (∃ n x, (call env ds e s).2.2 = .error (.to n x)) ∨
      ∃ t', call env (bare ds) e t = (t', (call env ds e s).2) ∧ SimS (call env ds e s).1 t' :=
  runEx_sim (readSig_sim env (touch_sim env ds)) e s t hs

theorem runR_sim (k : Kind) (ds : List (D V X)) (S : List (B V)) (e : Ex V X) (s t : St V X) (hs : SimS s t) :
    Sim (runR env k ds S e s) (runR env k (bare ds) [] e t) := by
  have h1 := call_sim env ds e s t hs
  unfold runR
  rcases hr : call env ds e s with ⟨s1, seen, r⟩
  rw [hr] at h1
  rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
  · dsimp only at h1
    subst h1
    exact .inl ⟨n, x, rfl⟩
  · rw [h2]
    match r with
    | .ok v => exact Sim.same _ h3
    | .error (.to n x) => exact .inl ⟨n, x, rfl⟩
    | .error (.out x) => exact Sim.same _ h3
    | .error (.up x) => exact Sim.same _ (h3.emit2 rfl rfl)

theorem react_sim (k : Kind) (ds : List (D V X)) (S : List (B V)) (e : Ex V X) (l : Option (Seen V)) (s t : St V X) (hs : SimS s t) :
    Sim (react env k ds S e l s) (react env k (bare ds) [] e l t) := by
  have hgo : ∀ s t, SimS s t → Sim
      (match runR env k ds S e s with
        | (s, .ok r) => (s, .ok (some r))
        | (s, .error e) => (s, .error e) : St V X × Except (Exn X) (Option (V × Seen V)))
      (match runR env k (bare ds) [] e t with
        | (s, .ok r) => (s, .ok (some r))
        | (s, .error e) => (s, .error e) : St V X × Except (Exn X) (Option (V × Seen V))) := by
    intro s t hs
    have h1 := runR_sim env k ds S e s t hs
    rcases hr : runR env k ds S e s with ⟨s1, r⟩
    rw [hr] at h1
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r <;> exact Sim.same _ h3
  unfold react
  cases l with
  | none => exact hgo s t hs
  | some l =>
    have h1 := dirty_sim env (touch_sim env ds) l s t hs
    dsimp only
    rcases hr : dirty env (touch env ds) l s with ⟨s1, r⟩
    rw [hr] at h1
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      match r with
      | .ok false => exact Sim.same _ h3
      | .ok true => exact hgo s1 t1 h3
      | .error (.up x) => exact Sim.same _ h3
      | .error (.to n x) => exact Sim.same _ h3
      | .error (.out x) => exact Sim.same _ h3

/-! ## Instantiation -/

theorem mkS_sim (dl : List (Decl V X)) (ds : List (D V X)) (S : List (B V)) (s t : St V X) (hs : SimS s t) :
    (∃ n x, (mkS env S dl ds s).2 = .error (.to n x)) ∨
      ∃ t', mkS env [] dl (bare ds) t = (t', (mkS env S dl ds s).2.map fun r => (r.1, bare r.2)) ∧ SimS (mkS env S dl ds s).1 t' := by
  induction dl generalizing ds s t with
  | nil => exact .inr ⟨t, rfl, hs⟩
  | cons d dl ih =>
    cases d with
    | derived e =>
      have h1 := ih (⟨s.nd, e, S, false⟩ :: ds) { s with nd := s.nd + 1 } { t with nd := t.nd + 1 }
        ⟨hs.nid, congrArg (· + 1) hs.nd, hs.memo, hs.tasks, hs.tasks', hs.log⟩
      simp only [mkS]
      rw [show bare (⟨s.nd, e, S, false⟩ :: ds) = ⟨t.nd, e, [], false⟩ :: bare ds by simp [bare, hs.nd]] at h1
      rcases hr : mkS env S dl (⟨s.nd, e, S, false⟩ :: ds) { s with nd := s.nd + 1 } with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
      · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
      · rw [h2, hs.nd]
        cases r <;> exact .inr ⟨t1, rfl, h3⟩
    | run e =>
      have h1 := runR_sim env .script ds S e s t hs
      simp only [mkS]
      rcases hr : runR env .script ds S e s with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
      · exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r with
        | error e => exact .inr ⟨t1, rfl, h3⟩
        | ok r => exact ih ds _ _ (h3.emit _)
    | pre e =>
      have h1 := runR_sim env .pre ds S e s t hs
      simp only [mkS]
      rcases hr : runR env .pre ds S e s with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
      · exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r with
        | error e => exact .inr ⟨t1, rfl, h3⟩
        | ok r =>
          obtain ⟨v, seen⟩ := r
          have h4 := ih ds _ _ (h3.emit (.ran v))
          dsimp only
          rcases hq : mkS env S dl ds (s1.emit (.ran v)) with ⟨s2, r⟩
          rw [hq] at h4
          rcases h4 with ⟨n, x, h4⟩ | ⟨t2, h5, h6⟩
          · dsimp only at h4; subst h4; exact .inl ⟨n, x, rfl⟩
          · rw [h5]
            cases r <;> exact .inr ⟨t2, rfl, h6⟩
    | effect e =>
      have h1 := ih ds s t hs
      simp only [mkS]
      rcases hr : mkS env S dl ds s with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
      · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r <;> exact .inr ⟨t1, rfl, h3⟩
    | later e =>
      have h1 := ih ds { s with nd := s.nd + 1 } { t with nd := t.nd + 1 }
        ⟨hs.nid, congrArg (· + 1) hs.nd, hs.memo, hs.tasks, hs.tasks', hs.log⟩
      simp only [mkS]
      rcases hr : mkS env S dl ds { s with nd := s.nd + 1 } with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
      · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
      · rw [h2, hs.nd]
        cases r <;> exact .inr ⟨t1, rfl, h3⟩

variable {env} in
omit [Vals V] in
theorem Fits.quiet {O : Prop} {S : List (B V)} {l l' : List (Ev V X)} {e : Option (Exn X)} (h : Fits O env S l l' e) (hq : Quiet l') :
    Quiet l := by
  obtain ⟨L, rfl, _⟩ := h
  exact hq.left

/-- The result of an instantiation in the two runs. -/
def SimR {α : Type} (g : α → α) (ok : α → Bool) (p : St V X × Except (Exn X) α) (q : St V X × Except (Exn X) α) : Prop :=
  Quiet p.1.log → (∃ n x, p.2 = .error (.to n x)) ∨ (q.2 = p.2.map g ∧ SimS p.1 q.1 ∧ ∀ i, p.2 = .ok i → ok i = true)

omit [Vals V] in
theorem SimR.elim {α : Type} {g : α → α} {ok : α → Bool} {s : St V X} {r : Except (Exn X) α} {q : St V X × Except (Exn X) α}
    (h : SimR g ok (s, r) q) (hq : Quiet s.log) :
    (∃ n x, r = .error (.to n x)) ∨ ∃ t, q = (t, r.map g) ∧ SimS s t ∧ ∀ i, r = .ok i → ok i = true := by
  rcases h hq with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨q.1, Prod.ext rfl h1, h2, h3⟩

omit [Vals V] in
theorem not_quiet_take {s : St V X} {b : B V} {x : X} : ¬ Quiet (s.take b x).log := by
  simp [Quiet, St.take, Ev.calm]

variable (cfg : Cfg V X)

omit [Vals V] in
variable {env} in
/-- A boundary that creates its pending snippet is not quiet. -/
theorem pend_not_quiet {s : St V X} {b : B V} {S : List (B V)} {n : Nat} {ftbl : List (Cm V X)} {main : List (Inst V X)}
    {q : St V X × Except (Exn X) (List (Inst V X))} (h : Fits False env (b :: S) (s.emit (.pend b.id)).log q.1.log (exn q.2))
    (hq : Quiet (match (generalizing := false) q with
      | (s, .ok alt) => (s, .ok (.bnd b ftbl .pending main alt))
      | (s, .error e) => match catches env b n e with
        | some x => (s.take b x, .ok (.bnd b ftbl (.hold x (b.fuse env)) [] []))
        | none => (s, .error e) : St V X × Except (Exn X) (Inst V X)).1.log) : False := by
  have : ¬ Quiet (s.emit (.pend b.id)).log := by simp [Quiet, St.emit, Ev.calm]
  apply this
  apply h.quiet
  obtain ⟨s2, r⟩ := q
  cases r with
  | ok alt => exact hq
  | error e =>
    dsimp only at hq
    cases hc : catches env b n e with
    | some x => rw [hc] at hq; exact absurd hq not_quiet_take
    | none => rw [hc] at hq; exact hq

mutual
theorem mkN_sim : ∀ (c : Cm V X) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s t : St V X), OkScope S ds → SimS s t →
    SimR stripI shown (mkN cfg env c ds S ev s) (mkN cfg env (strip c) (bare ds) [] ev t)
  | .lit u, _, _, _, s, t, _, hs => fun _ => .inr ⟨by simp [strip, mkN, Except.map, stripI, hs.nid],
      ⟨congrArg (· + 1) hs.nid, hs.nd, hs.memo, hs.tasks, hs.tasks', hs.log⟩, by simp [mkN, shown]⟩
  | .err, _, _, some x, s, t, _, hs => fun _ => .inr ⟨by simp [strip, mkN, Except.map, stripI, hs.nid],
      ⟨congrArg (· + 1) hs.nid, hs.nd, hs.memo, hs.tasks, hs.tasks', hs.log⟩, by simp [mkN, shown]⟩
  | .err, _, _, none, s, t, _, hs => fun _ => .inr ⟨rfl, hs, by simp [mkN, shown]⟩
  | .wait, _, _, _, s, t, _, hs => fun _ => .inr ⟨rfl, hs, by simp [mkN, shown]⟩
  | .snip _ _, _, _, _, s, t, _, hs => fun _ => .inr ⟨rfl, hs, by simp [mkN, shown]⟩
  | .text e, ds, S, _, s, t, _, hs => by
    intro _
    have h1 := runR_sim env .text ds S e s t hs
    simp only [strip, mkN]
    rcases hr : runR env .text ds S e s with ⟨s1, r⟩
    rw [hr] at h1
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r with
      | error e => exact .inr ⟨rfl, h3, by simp⟩
      | ok r =>
        exact .inr ⟨by simp [Except.map, stripI, h3.nid],
          ⟨congrArg (· + 1) h3.nid, h3.nd, h3.memo, h3.tasks, h3.tasks', h3.log⟩, by simp [shown]⟩
  | .elem u on cs, ds, S, ev, s, t, h, hs => by
    have h1 := mkL_sim cs ds S ev { s with nid := s.nid + 1 } { t with nid := t.nid + 1 } h
      ⟨congrArg (· + 1) hs.nid, hs.nd, hs.memo, hs.tasks, hs.tasks', hs.log⟩
    simp only [strip, mkN]
    rcases hr : mkL cfg env cs ds S ev { s with nid := s.nid + 1 } with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    have hq' : Quiet s1.log := by cases r <;> exact hq
    rcases h1.elim hq' with ⟨n, x, rfl⟩ | ⟨t1, h2, h3, h4⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r with
      | error e => exact .inr ⟨rfl, h3, by simp⟩
      | ok ks => exact .inr ⟨by simp [Except.map, stripI, hs.nid], h3, by simpa [shown] using h4 ks rfl⟩
  | .ife e a b, ds, S, ev, s, t, h, hs => by
    have h1 := runR_sim env .block ds S e s t hs
    simp only [strip, mkN]
    rcases hr : runR env .block ds S e s with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r with
      | error e => exact .inr ⟨rfl, h3, by simp⟩
      | ok r =>
        obtain ⟨v, seen⟩ := r
        dsimp only at hq ⊢
        cases hv : cfg.truthy v with
        | true =>
          have h4 := mkL_sim a ds S ev s1 t1 h h3
          rw [hv] at hq
          dsimp only at hq ⊢
          rcases hr : mkL cfg env a ds S ev s1 with ⟨s2, r⟩
          rw [hr] at h4 hq
          have hq' : Quiet s2.log := by cases r <;> exact hq
          rcases h4.elim hq' with ⟨n, x, rfl⟩ | ⟨t2, h5, h6, h7⟩
          · exact .inl ⟨n, x, rfl⟩
          · rw [h5]
            cases r with
            | error e => exact .inr ⟨rfl, h6, by simp⟩
            | ok ks => exact .inr ⟨rfl, h6, by simpa [shown] using h7 ks rfl⟩
        | false =>
          have h4 := mkL_sim b ds S ev s1 t1 h h3
          rw [hv] at hq
          dsimp only at hq ⊢
          rcases hr : mkL cfg env b ds S ev s1 with ⟨s2, r⟩
          rw [hr] at h4 hq
          have hq' : Quiet s2.log := by cases r <;> exact hq
          rcases h4.elim hq' with ⟨n, x, rfl⟩ | ⟨t2, h5, h6, h7⟩
          · exact .inl ⟨n, x, rfl⟩
          · rw [h5]
            cases r with
            | error e => exact .inr ⟨rfl, h6, by simp⟩
            | ok ks => exact .inr ⟨rfl, h6, by simpa [shown] using h7 ks rfl⟩
  | .comp dl cs, ds, S, ev, s, t, h, hs => by
    have h1 := mkS_sim env dl ds S s t hs
    simp only [strip, mkN]
    rcases hr : mkS env S dl ds s with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
    · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r with
      | error e => exact .inr ⟨rfl, h3, by simp⟩
      | ok r =>
        obtain ⟨is, ds'⟩ := r
        have h4 := mkL_sim cs ds' S ev s1 t1 (mkS_scope h hr) h3
        dsimp only [Except.map] at hq ⊢
        rcases hr : mkL cfg env cs ds' S ev s1 with ⟨s2, r⟩
        rw [hr] at h4 hq
        have hq' : Quiet s2.log := by cases r <;> exact hq
        rcases h4.elim hq' with ⟨n, x, rfl⟩ | ⟨t2, h5, h6, h7⟩
        · exact .inl ⟨n, x, rfl⟩
        · rw [h5]
          cases r with
          | error e => exact .inr ⟨rfl, h6, by simp⟩
          | ok ks => exact .inr ⟨rfl, h6, by simpa [shown] using h7 ks rfl⟩
  | .bnd o f ftbl pu pt cs, ds, S, ev, s, t, h, hs => by
    have h1 := mkL_sim cs ds (⟨s.nb, o, f⟩ :: S) ev { s with nb := s.nb + 1 } t h.weaken
      ⟨hs.nid, hs.nd, hs.memo, hs.tasks, hs.tasks', hs.log⟩
    simp only [strip, mkN, mkS, mkB]
    rcases hr : mkL cfg env cs ds (⟨s.nb, o, f⟩ :: S) ev { s with nb := s.nb + 1 } with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    cases r with
    | error e =>
      dsimp only at hq ⊢
      cases hc : catches env ⟨s.nb, o, f⟩ S.length e with
      | some x => rw [hc] at hq; exact absurd hq not_quiet_take
      | none =>
        rw [hc] at hq
        rcases h1.elim hq with ⟨n, x, h1⟩ | ⟨t1, h2, h3, _⟩
        · cases h1; exact .inl ⟨n, x, rfl⟩
        · rw [h2]; exact .inr ⟨rfl, h3, by simp⟩
    | ok main =>
      dsimp only at hq ⊢
      split at hq
      · exfalso
        have hj : Fits False env (⟨s.nb, o, f⟩ :: S) (s1.emit (.pend s.nb)).log
            ((s1.emit (.pend s.nb)).emit (.threw .task cfg.typeErr (⟨s.nb, o, f⟩ :: S))).log (some (.up cfg.typeErr)) :=
          FitsE.threw (x := cfg.typeErr) (Fits.refl (O := False) (S := ⟨s.nb, o, f⟩ :: S))
        cases hpu : pu env with
        | fn n =>
          simp only [hpu] at hq
          exact pend_not_quiet (b := ⟨s.nb, o, f⟩) (mkT_fits (O := False) cfg env n pt ds (⟨s.nb, o, f⟩ :: S) ev _ h.weaken) hq
        | nullish | falsy | junk =>
          simp only [hpu] at hq
          exact pend_not_quiet (b := ⟨s.nb, o, f⟩) (main := main) (q := (_, .error (.up cfg.typeErr))) hj hq
      · rename_i hw
        rw [ite_eq_right hw]
        rcases h1.elim hq with ⟨n, x, h1⟩ | ⟨t1, h2, h3, h4⟩
        · cases h1
        · rw [h2]; exact .inr ⟨rfl, h3, by simpa [shown] using h4 main rfl⟩
theorem mkL_sim : ∀ (cs : List (Cm V X)) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s t : St V X), OkScope S ds → SimS s t →
    SimR stripIL shownL (mkL cfg env cs ds S ev s) (mkL cfg env (stripL cs) (bare ds) [] ev t)
  | [], _, _, _, s, t, _, hs => fun _ => .inr ⟨rfl, hs, by simp [mkL, shownL]⟩
  | c :: cs, ds, S, ev, s, t, h, hs => by
    have h1 := mkN_sim c ds S ev s t h hs
    simp only [stripL, mkL]
    rcases hr : mkN cfg env c ds S ev s with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    cases r with
    | error e =>
      rcases h1.elim hq with ⟨n, x, h1⟩ | ⟨t1, h2, h3, _⟩
      · cases h1; exact .inl ⟨n, x, rfl⟩
      · rw [h2]; exact .inr ⟨rfl, h3, by simp⟩
    | ok i =>
      dsimp only at hq ⊢
      have h5 := mkL_fits (O := False) cfg env cs ds S ev s1 h
      rcases hr : mkL cfg env cs ds S ev s1 with ⟨s2, r⟩
      rw [hr] at hq h5
      have hq' : Quiet s2.log := by cases r <;> exact hq
      rcases h1.elim (h5.quiet hq') with ⟨n, x, h1⟩ | ⟨t1, h2, h3, h4⟩
      · cases h1
      · rw [h2]
        have h6 := mkL_sim cs ds S ev s1 t1 h h3
        rw [hr] at h6
        dsimp only [Except.map]
        rcases h6.elim hq' with ⟨n, x, rfl⟩ | ⟨t2, h7, h8, h9⟩
        · exact .inl ⟨n, x, rfl⟩
        · rw [h7]
          cases r with
          | error e => exact .inr ⟨rfl, h8, by simp⟩
          | ok is => exact .inr ⟨rfl, h8, by
              intro j hj
              cases hj
              simp only [shownL, h4 i rfl, h9 is rfl, Bool.and_self]⟩
end

/-! ## Walks -/

/-- The result of a walk in the two runs. -/
def SimW {α : Type} (g : α → α) (ok : α → Bool) (p q : Walk V X α) : Prop :=
  Quiet p.2.1.log → (∃ n x, p.2.2 = some (.to n x)) ∨ (q.1 = g p.1 ∧ q.2.2 = p.2.2 ∧ SimS p.2.1 q.2.1 ∧ ok p.1 = true)

omit [Vals V] in
theorem SimW.elim {α : Type} {g : α → α} {ok : α → Bool} {a : α} {s : St V X} {r : Option (Exn X)} {q : Walk V X α}
    (h : SimW g ok (a, s, r) q) (hq : Quiet s.log) :
    (∃ n x, r = some (.to n x)) ∨ ∃ t, q = (g a, t, r) ∧ SimS s t ∧ ok a = true := by
  rcases h hq with h | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · exact .inr ⟨q.2.1, Prod.ext h1 (Prod.ext rfl h2), h3, h4⟩

theorem codeAt_sim (p : Phase) (c : Code) (e : Ex V X) (ds : List (D V X)) (s t : St V X) (hs : SimS s t) :
    (∃ n x, (codeAt env p c e ds s).2 = some (.to n x)) ∨
      ∃ t', codeAt env p c e (bare ds) t = (t', (codeAt env p c e ds s).2) ∧ SimS (codeAt env p c e ds s).1 t' := by
  unfold codeAt
  split
  · have h1 := call_sim env ds e s t hs
    rcases hr : call env ds e s with ⟨s1, seen, r⟩
    rw [hr] at h1
    rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
    · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      match r with
      | .ok v => exact .inr ⟨_, rfl, h3.emit _⟩
      | .error (.to n x) => exact .inl ⟨n, x, rfl⟩
      | .error (.out x) => exact .inr ⟨_, rfl, h3⟩
      | .error (.up x) => exact .inr ⟨_, rfl, h3⟩
  · exact .inr ⟨t, rfl, hs⟩

theorem handlerAt_sim (p : Phase) (id : Nat) (on : Option (Ex V X)) (ds : List (D V X)) (s t : St V X) (hs : SimS s t) :
    (∃ n x, (handlerAt env p id on ds s).2 = some (.to n x)) ∨
      ∃ t', handlerAt env p id on (bare ds) t = (t', (handlerAt env p id on ds s).2) ∧ SimS (handlerAt env p id on ds s).1 t' := by
  cases on with
  | none => exact .inr ⟨t, rfl, hs⟩
  | some e => exact codeAt_sim env p _ e ds s t hs

theorem visit_sim (k : Kind) (ds : List (D V X)) (S : List (B V)) (e : Ex V X) (l : Option (Seen V)) (s t : St V X) (hs : SimS s t) :
    Sim (visit env k ds S e l s) (visit env k (bare ds) [] e l t) := by
  have h1 := react_sim env k ds S e l s t hs
  unfold visit
  rcases hr : react env k ds S e l s with ⟨s1, r⟩
  rw [hr] at h1
  rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
  · exact .inl ⟨n, x, rfl⟩
  · rw [h2]
    rcases r with e | (_ | ⟨v, seen⟩)
    · exact Sim.same _ h3
    · exact Sim.same _ h3
    · exact Sim.same _ (h3.emit _)

omit [Vals V] in
theorem scopeOf_bare (S : List (B V)) (its : List (Item V X)) (ds : List (D V X)) :
    scopeOf [] its (bare ds) = bare (scopeOf S its ds) := by
  induction its generalizing ds with
  | nil => rfl
  | cons i its ih =>
    cases i with
    | derived id e => exact ih (⟨id, e, S, true⟩ :: ds)
    | pre | effect | later => exact ih ds

theorem stepS_sim (p : Phase) (its : List (Item V X)) (S : List (B V)) (ds : List (D V X)) (s t : St V X) (hs : SimS s t) :
    (∃ n x, (stepS env p S its ds s).2.2 = some (.to n x)) ∨
      ∃ t', stepS env p [] its (bare ds) t = ((stepS env p S its ds s).1, t', (stepS env p S its ds s).2.2) ∧
        SimS (stepS env p S its ds s).2.1 t' := by
  induction its generalizing ds s t with
  | nil => exact .inr ⟨t, rfl, hs⟩
  | cons i its ih =>
    cases i with
    | derived id e =>
      rcases ih (⟨id, e, S, true⟩ :: ds) s t hs with h | ⟨t1, h1, h2⟩
      · exact .inl h
      · refine .inr ⟨t1, ?_, h2⟩
        simp only [stepS]
        rw [show bare (⟨id, e, S, true⟩ :: ds) = ⟨id, e, [], true⟩ :: bare ds from rfl] at h1
        rw [h1]
    | pre e seen =>
      have h1 : Sim (if p = .render then visit env .pre ds S e (some seen) s else (s, .ok none))
          (if p = .render then visit env .pre (bare ds) [] e (some seen) t else (t, .ok none)) := by
        split
        · exact visit_sim env _ ds S e _ s t hs
        · exact Sim.same _ hs
      simp only [stepS]
      rcases hr : (if p = .render then visit env .pre ds S e (some seen) s else (s, .ok none)) with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
      · exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r with
        | error e => exact .inr ⟨t1, rfl, h3⟩
        | ok o =>
          rcases ih ds s1 t1 h3 with h | ⟨t2, h4, h5⟩
          · exact .inl h
          · exact .inr ⟨t2, by dsimp only; rw [h4], h5⟩
    | effect e seen =>
      have h1 : Sim (if p = .effects then visit env .effect ds S e seen s else (s, .ok none))
          (if p = .effects then visit env .effect (bare ds) [] e seen t else (t, .ok none)) := by
        split
        · exact visit_sim env _ ds S e _ s t hs
        · exact Sim.same _ hs
      simp only [stepS]
      rcases hr : (if p = .effects then visit env .effect ds S e seen s else (s, .ok none)) with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
      · exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r with
        | error e => exact .inr ⟨t1, rfl, h3⟩
        | ok o =>
          rcases ih ds s1 t1 h3 with h | ⟨t2, h4, h5⟩
          · exact .inl h
          · exact .inr ⟨t2, by dsimp only; rw [h4], h5⟩
    | later id e =>
      have h1 := codeAt_sim env p (.timer id) e ds s t hs
      simp only [stepS]
      rcases hr : codeAt env p (.timer id) e ds s with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
      · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r with
        | some e => exact .inr ⟨t1, rfl, h3⟩
        | none =>
          rcases ih ds s1 t1 h3 with h | ⟨t2, h4, h5⟩
          · exact .inl h
          · exact .inr ⟨t2, by dsimp only; rw [h4], h5⟩

theorem stepN_group (p : Phase) (ks : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s : St V X) :
    stepN cfg env p (.comp [] ks) ds S s = (.comp [] (stepL cfg env p ks ds S s).1, (stepL cfg env p ks ds S s).2) := by
  simp only [stepN, stepS, scopeOf]
  split
  · rcases stepL cfg env p ks ds S s with ⟨ks', s1, r⟩
    cases r <;> rfl
  · rfl

mutual
theorem stepN_sim (p : Phase) : ∀ (i : Inst V X) (ds : List (D V X)) (S : List (B V)) (s t : St V X), OkScope S ds → SimS s t →
    shown i = true → SimW stripI shown (stepN cfg env p i ds S s) (stepN cfg env p (stripI i) (bare ds) [] t)
  | .none, _, _, _, _, _, hs, hi | .lit _ _, _, _, _, _, _, hs, hi | .err _ _, _, _, _, _, _, hs, hi | .wait, _, _, _, _, _, hs, hi =>
    fun _ => .inr ⟨rfl, rfl, hs, hi⟩
  | .text id e seen v, ds, S, s, t, _, hs, _ => by
    intro _
    simp only [stripI, stepN]
    split
    · have h1 := react_sim env .text ds S e (some seen) s t hs
      rcases hr : react env .text ds S e (some seen) s with ⟨s1, r⟩
      rw [hr] at h1
      rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
      · exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        rcases r with e | (_ | ⟨v, seen⟩) <;> exact .inr ⟨rfl, rfl, h3, rfl⟩
    · exact .inr ⟨rfl, rfl, hs, rfl⟩
  | .elem id u on ks, ds, S, s, t, h, hs, hi => by
    have h1 := handlerAt_sim env p id on ds s t hs
    simp only [stripI, stepN]
    rcases hr : handlerAt env p id on ds s with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
    · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      cases r with
      | some e => exact .inr ⟨rfl, rfl, h3, hi⟩
      | none =>
        rcases stepL_sim p ks ds S s1 t1 h h3 (by simpa [shown] using hi) hq with h4 | ⟨h4, h5, h6, h7⟩
        · exact .inl h4
        · exact .inr ⟨by dsimp only; rw [h4]; rfl, h5, h6, by simpa [shown] using h7⟩
  | .ife e seen c a b ev ks, ds, S, s, t, h, hs, hi => by
    have hi' : shownL ks = true := by simpa [shown] using hi
    have h1 : Sim (if p = .render then react env .block ds S e (some seen) s else (s, .ok none))
        (if p = .render then react env .block (bare ds) [] e (some seen) t else (t, .ok none)) := by
      split
      · exact react_sim env _ ds S e _ s t hs
      · exact Sim.same _ hs
    simp only [stripI, stepN]
    rcases hr : (if p = .render then react env .block ds S e (some seen) s else (s, .ok none)) with ⟨s1, r⟩
    rw [hr] at h1
    intro hq
    rcases h1.elim with ⟨n, x, rfl⟩ | ⟨t1, h2, h3⟩
    · exact .inl ⟨n, x, rfl⟩
    · rw [h2]
      rcases r with e | (_ | ⟨v, seen'⟩)
      · exact .inr ⟨rfl, rfl, h3, hi⟩
      · rcases stepL_sim p ks ds S s1 t1 h h3 hi' hq with h4 | ⟨h4, h5, h6, h7⟩
        · exact .inl h4
        · exact .inr ⟨by dsimp only; rw [h4]; rfl, h5, h6, by simpa [shown] using h7⟩
      · dsimp only at hq ⊢
        by_cases hv : cfg.truthy v = c
        · rw [ite_eq_left hv] at hq
          simp only [hv, ite_true]
          rcases stepL_sim p ks ds S s1 t1 h h3 hi' hq with h4 | ⟨h4, h5, h6, h7⟩
          · exact .inl h4
          · exact .inr ⟨by rw [h4]; rfl, h5, h6, by simpa [shown] using h7⟩
        · rw [ite_eq_right hv] at hq
          rw [ite_eq_right hv, ite_eq_right hv]
          have hab : (if cfg.truthy v = true then stripL a else stripL b) = stripL (if cfg.truthy v = true then a else b) := by
            split <;> rfl
          rw [hab]
          have h4 := mkL_sim env cfg (if cfg.truthy v = true then a else b) ds S ev s1 t1 h h3
          rcases hr : mkL cfg env (if cfg.truthy v = true then a else b) ds S ev s1 with ⟨s2, r⟩
          rw [hr] at h4 hq
          have hq' : Quiet s2.log := by cases r <;> exact hq
          rcases h4.elim hq' with ⟨n, x, rfl⟩ | ⟨t2, h5, h6, h7⟩
          · exact .inl ⟨n, x, rfl⟩
          · rw [h5]
            cases r with
            | error e => exact .inr ⟨rfl, rfl, h6, hi⟩
            | ok ks' => exact .inr ⟨rfl, rfl, h6, by simpa [shown] using h7 ks' rfl⟩
  | .comp its ks, ds, S, s, t, h, hs, hi => by
    have hi' : shownL ks = true := by simpa [shown] using hi
    simp only [stripI, stepN, scopeOf_bare S]
    split
    · have h1 := stepL_sim p ks (scopeOf S its ds) S s t (scopeOf_ok h) hs hi'
      rcases hr : stepL cfg env p ks (scopeOf S its ds) S s with ⟨ks', s1, r⟩
      rw [hr] at h1
      intro hq
      cases r with
      | some e =>
        rcases h1.elim hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
        · cases h2; exact .inl ⟨n, x, rfl⟩
        · rw [h2]; exact .inr ⟨rfl, rfl, h3, by simpa [shown] using h4⟩
      | none =>
        have h5 := stepS_fits (O := True) trivial (env := env) p its h s1
        rcases h1.elim (h5.quiet hq) with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
        · cases h2
        · rw [h2]
          rcases stepS_sim env p its S ds s1 t1 h3 with h6 | ⟨t2, h6, h7⟩
          · exact .inl h6
          · refine .inr ⟨?_, ?_, ?_, by simpa [shown] using h4⟩ <;> dsimp only <;> rw [h6]
            · rfl
            · exact h7
    · have h1 := stepS_sim env p its S ds s t hs
      rcases hr : stepS env p S its ds s with ⟨its', s1, r⟩
      rw [hr] at h1
      intro hq
      rcases h1 with ⟨n, x, h1⟩ | ⟨t1, h2, h3⟩
      · dsimp only at h1; subst h1; exact .inl ⟨n, x, rfl⟩
      · rw [h2]
        cases r with
        | some e => exact .inr ⟨rfl, rfl, h3, hi⟩
        | none =>
          rcases stepL_sim p ks (scopeOf S its ds) S s1 t1 (scopeOf_ok h) h3 hi' hq with h4 | ⟨h4, h5, h6, h7⟩
          · exact .inl h4
          · exact .inr ⟨by dsimp only; rw [h4]; rfl, h5, h6, by simpa [shown] using h7⟩
  | .bnd b ftbl .content main alt, ds, S, s, t, h, hs, hi => by
    have h1 := stepL_sim p main ds (b :: S) s t h.weaken hs (by simpa [shown] using hi)
    rw [stripI, stepN_group]
    simp only [stepN, guardB]
    rcases hr : stepL cfg env p main ds (b :: S) s with ⟨main', s1, r⟩
    rw [hr] at h1
    intro hq
    have key : Quiet s1.log → (∃ n x, r = some (.to n x)) ∨ _ := h1.elim
    cases r with
    | none =>
      rcases key hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
      · cases h2
      · rw [h2]
        exact .inr ⟨rfl, rfl, h3, by simpa [shown] using h4⟩
    | some e =>
      dsimp only at hq ⊢
      cases hc : catches env b S.length e with
      | some x => rw [hc] at hq; exact absurd hq not_quiet_take
      | none =>
        rw [hc] at hq
        rcases key hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
        · cases h2; exact .inl ⟨n, x, rfl⟩
        · rw [h2]
          exact .inr ⟨rfl, rfl, h3, by simpa [shown] using h4⟩
  | .bnd _ _ .pending _ _, _, _, _, _, _, _, hi | .bnd _ _ (.hold _ _) _ _, _, _, _, _, _, _, hi
  | .bnd _ _ (.failed _) _ _, _, _, _, _, _, _, hi => by simp [shown] at hi
theorem stepL_sim (p : Phase) : ∀ (is : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s t : St V X), OkScope S ds → SimS s t →
    shownL is = true → SimW stripIL shownL (stepL cfg env p is ds S s) (stepL cfg env p (stripIL is) (bare ds) [] t)
  | [], _, _, _, _, _, hs, _ => fun _ => .inr ⟨rfl, rfl, hs, rfl⟩
  | i :: is, ds, S, s, t, h, hs, hi => by
    simp only [shownL, Bool.and_eq_true] at hi
    have h1 := stepN_sim p i ds S s t h hs hi.1
    simp only [stripIL, stepL]
    rcases hr : stepN cfg env p i ds S s with ⟨i', s1, r⟩
    rw [hr] at h1
    intro hq
    cases r with
    | some e =>
      rcases h1.elim hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
      · cases h2; exact .inl ⟨n, x, rfl⟩
      · rw [h2]; exact .inr ⟨rfl, rfl, h3, by simp [shownL, h4, hi.2]⟩
    | none =>
      have h5 := stepL_fits (O := True) trivial cfg env p is ds S s1 h
      rcases h1.elim (h5.quiet hq) with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
      · cases h2
      · rw [h2]
        rcases stepL_sim p is ds S s1 t1 h h3 hi.2 hq with h6 | ⟨h6, h7, h8, h9⟩
        · exact .inl h6
        · exact .inr ⟨by dsimp only; rw [h6]; rfl, h7, h8, by simp [shownL, h4, h9]⟩
end

/-! ## Runs -/

variable {env} in
omit [Vals V] in
theorem Fits.not_to {O : Prop} {l l' : List (Ev V X)} {n : Nat} {x : X} (h : Fits O env [] l l' (some (.to n x))) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h6⟩ := h
  have := h6.length_le
  simp at this

theorem settle_sim (n : Nat) (k : List (Inst V X)) (s t : St V X) (hs : SimS s t) (hk : shownL k = true) :
    Quiet (settle cfg env n k s).2.1.log →
      (settle cfg env n (stripIL k) t).1 = stripIL (settle cfg env n k s).1 ∧
      (settle cfg env n (stripIL k) t).2.2 = (settle cfg env n k s).2.2 ∧
      SimS (settle cfg env n k s).2.1 (settle cfg env n (stripIL k) t).2.1 ∧ shownL (settle cfg env n k s).1 = true := by
  cases n with
  | zero => intro _; exact ⟨rfl, rfl, hs, hk⟩
  | succ n =>
    simp only [settle, hs.tasks, hs.tasks']
    have h1 := stepL_sim env cfg .render k [] [] s t .nil hs hk
    have f1 := stepL_fits (O := True) trivial cfg env .render k [] [] s .nil
    rcases hr : stepL cfg env .render k [] [] s with ⟨k1, s1, r⟩
    rw [hr] at h1 f1
    intro hq
    cases r with
    | some e =>
      rcases h1.elim hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
      · cases h2; exact f1.not_to.elim
      · simp only [bare, List.map_nil] at h2
        rw [h2]; exact ⟨rfl, rfl, h3, h4⟩
    | none =>
      dsimp only at hq
      have f2 := stepL_fits (O := True) trivial cfg env .effects k1 [] [] s1 .nil
      rcases hr2 : stepL cfg env .effects k1 [] [] s1 with ⟨k2, s2, r⟩
      rw [hr2] at f2 hq
      have hq2 : Quiet s2.log := by
        cases r with
        | some e => exact hq
        | none =>
          dsimp only at hq
          split at hq
          · exact hq
          · obtain ⟨L, h3, _⟩ := settle_fits cfg env n k2 s2
            rw [h3] at hq
            exact hq.left
      rcases h1.elim (f2.quiet hq2) with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
      · cases h2
      · simp only [bare, List.map_nil] at h2
        rw [h2]
        have h5 := stepL_sim env cfg .effects k1 [] [] s1 t1 .nil h3 h4
        rw [hr2] at h5
        rcases h5.elim hq2 with ⟨n, x, h6⟩ | ⟨t2, h6, h7, h8⟩
        · subst h6; exact f2.not_to.elim
        · simp only [bare, List.map_nil] at h6
          simp only [hr2, h6]
          cases r with
          | some e => exact ⟨rfl, rfl, h7, h8⟩
          | none => simp only [h7.tasks, h7.tasks', List.isEmpty_nil, ite_true]; exact ⟨trivial, trivial, h7, h8⟩

/-- The pages of a run and of the run of the stripped template. -/
structure SimP (p q : Page V X) : Prop where
  kids : q.kids = stripIL p.kids
  st : SimS p.st q.st
  env : q.env = p.env
  outs : q.outs = p.outs
  shown : shownL p.kids = true

theorem mount_sim (n : Nat) (cs : List (Cm V X)) (hq : Quiet (mount cfg env n cs).st.log) :
    SimP (mount cfg env n cs) (mount cfg env n (stripL cs)) := by
  have h1 := mkL_sim env cfg cs [] [] none St.init St.init .nil ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f1 := mkL_fits (O := False) cfg env cs [] [] none St.init .nil
  unfold mount at hq ⊢
  rcases hr : mkL cfg env cs [] [] none St.init with ⟨s1, r⟩
  rw [hr] at h1 f1 hq
  cases r with
  | error e =>
    rcases h1.elim hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
    · cases h2; exact (Fits.not_to (h := f1)).elim
    · simp only [bare, List.map_nil] at h2
      rw [h2]; exact ⟨rfl, h3, rfl, rfl, rfl⟩
  | ok k =>
    dsimp only at hq
    have hq1 : Quiet s1.log := by
      obtain ⟨L, h3, _⟩ := settle_fits cfg env n k s1
      rw [h3] at hq
      exact hq.left
    rcases h1.elim hq1 with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
    · cases h2
    · simp only [bare, List.map_nil] at h2
      rw [h2]
      obtain ⟨h5, h6, h7, h8⟩ := settle_sim env cfg n k s1 t1 h3 (h4 k rfl) hq
      exact ⟨h5, h7, rfl, by dsimp only [Except.map]; rw [h6], h8⟩

omit env in
/-- An operation only adds events. -/
theorem step_log (n : Nat) (p : Page V X) (o : Op V) : ∃ L, (p.step cfg n o).st.log = p.st.log ++ L := by
  unfold Page.step
  split
  · exact ⟨[], by simp⟩
  · cases o with
    | set env =>
      obtain ⟨L, h, _⟩ := settle_fits cfg env n p.kids p.st
      exact ⟨L, h⟩
    | code c =>
      have f1 := stepL_fits (O := True) trivial cfg p.env (.code c) p.kids [] [] p.st .nil
      dsimp only
      rcases hr : stepL cfg p.env (.code c) p.kids [] [] p.st with ⟨k, s, r⟩
      rw [hr] at f1
      obtain ⟨L, h1, _⟩ := f1
      cases r with
      | some e => exact ⟨L, h1⟩
      | none =>
        obtain ⟨M, h2, _⟩ := settle_fits cfg p.env n k s
        exact ⟨L ++ M, by dsimp only at h1 ⊢; rw [h2, h1, List.append_assoc]⟩

omit env in
theorem step_sim (n : Nat) (p q : Page V X) (o : Op V) (h : SimP p q) (hq : Quiet (p.step cfg n o).st.log) :
    SimP (p.step cfg n o) (q.step cfg n o) := by
  have ho : q.over = p.over := by simp only [Page.over, h.outs]
  unfold Page.step at hq ⊢
  rw [ho]
  split
  · exact h
  · rename_i hov
    rw [ite_eq_right hov] at hq
    cases o with
    | set env =>
      dsimp only at hq ⊢
      rw [h.kids]
      obtain ⟨h5, h6, h7, h8⟩ := settle_sim env cfg n p.kids p.st q.st h.st h.shown hq
      exact ⟨h5, h7, rfl, by dsimp only; rw [h6, h.outs], h8⟩
    | code c =>
      dsimp only at hq ⊢
      rw [h.kids, h.env]
      have h1 := stepL_sim p.env cfg (.code c) p.kids [] [] p.st q.st .nil h.st h.shown
      have f1 := stepL_fits (O := True) trivial cfg p.env (.code c) p.kids [] [] p.st .nil
      rcases hr : stepL cfg p.env (.code c) p.kids [] [] p.st with ⟨k, s, r⟩
      rw [hr] at h1 f1 hq
      cases r with
      | some e =>
        rcases h1.elim hq with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
        · cases h2; exact f1.not_to.elim
        · simp only [bare, List.map_nil] at h2
          rw [h2]; exact ⟨rfl, h3, rfl, by dsimp only; rw [h.outs], h4⟩
      | none =>
        dsimp only at hq
        have hq1 : Quiet s.log := by
          obtain ⟨L, h3, _⟩ := settle_fits cfg p.env n k s
          rw [h3] at hq
          exact hq.left
        rcases h1.elim hq1 with ⟨n, x, h2⟩ | ⟨t1, h2, h3, h4⟩
        · cases h2
        · simp only [bare, List.map_nil] at h2
          rw [h2]
          obtain ⟨h5, h6, h7, h8⟩ := settle_sim p.env cfg n k s t1 h3 h4 hq
          exact ⟨h5, h7, rfl, by dsimp only; rw [h6, h.outs], h8⟩

/-- A run in which no boundary takes an exception or creates its pending snippet, next to the run of the template without
    boundaries. -/
theorem run_strip (n : Nat) (cs : List (Cm V X)) (ops : List (Op V)) (hq : Quiet (run cfg n env cs ops).st.log) :
    SimP (run cfg n env cs ops) (run cfg n env (stripL cs) ops) := by
  have pre : ∀ (ops : List (Op V)) (p : Page V X), Quiet (ops.foldl (Page.step cfg n) p).st.log → Quiet p.st.log := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons o ops ih =>
      intro p h
      obtain ⟨L, hL⟩ := step_log cfg n p o
      have := ih _ h
      rw [hL] at this
      exact this.left
  unfold run at hq ⊢
  have h0 := mount_sim env cfg n cs (pre ops _ hq)
  revert h0 hq
  generalize mount cfg env n cs = p
  generalize mount cfg env n (stripL cs) = q
  induction ops generalizing p q with
  | nil => exact fun _ h => h
  | cons o ops ih =>
    intro hq h
    exact ih _ _ hq (step_sim cfg n p q o h (pre ops _ hq))

end SvelteRender.Pkg16SpecialElements11
