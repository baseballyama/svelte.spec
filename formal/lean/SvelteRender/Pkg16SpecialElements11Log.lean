/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: the events of a run.

  `Closed`: a list of events in which each exception was taken at once by the innermost boundary that was asked
  and is able to handle errors. `Fits` relates the events of a computation to the exception that it ends with. Every
  function of the machine satisfies it (`mkN_fits`, `stepN_fits`, `settle_fits`).
-/
import SvelteRender.Pkg16SpecialElements11

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type} {O : Prop}

/-! ## The first boundary that is able to handle errors -/

/-- `firstAble` finds the innermost able boundary: those before it are not able, and the number is that of the
    boundaries around it. -/
theorem firstAble_some {env : Env V} {bs : List (B V)} {b : B V} {n : Nat} :
    firstAble env bs = some (b, n) ↔
      ∃ inner outer, bs = inner ++ b :: outer ∧ (∀ c ∈ inner, c.able env = false) ∧ b.able env = true ∧ outer.length = n := by
  induction bs with
  | nil => simp [firstAble]
  | cons c bs ih =>
    unfold firstAble
    by_cases hc : c.able env = true
    · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], bs, rfl, by simp, hc, rfl⟩
      · rintro ⟨inner, outer, h, hi, _, hn⟩
        cases inner with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          exact ⟨h.1, by rw [h.2]; exact hn⟩
        | cons d inner =>
          simp only [List.cons_append, List.cons.injEq] at h
          have := hi d (by simp)
          rw [← h.1, hc] at this
          cases this
    · simp only [hc]
      rw [ite_eq_right (by simp), ih]
      constructor
      · rintro ⟨inner, outer, rfl, hi, hb, hn⟩
        refine ⟨c :: inner, outer, rfl, ?_, hb, hn⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · simpa using hc
        · exact hi d hd
      · rintro ⟨inner, outer, h, hi, hb, hn⟩
        cases inner with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          rw [← h.1] at hb
          exact absurd hb hc
        | cons d inner =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨inner, outer, h.2, fun e he => hi e (List.mem_cons_of_mem _ he), hb, hn⟩

/-- `firstAble` finds nothing exactly if no boundary is able. -/
theorem firstAble_none {env : Env V} {bs : List (B V)} : firstAble env bs = none ↔ ∀ c ∈ bs, c.able env = false := by
  induction bs with
  | nil => simp [firstAble]
  | cons c bs ih =>
    unfold firstAble
    by_cases hc : c.able env = true
    · simp [hc]
    · simp only [hc]
      rw [ite_eq_right (by simp), ih]
      simp at hc
      simp [hc]

/-! ## Lists of events -/

/-- An event that is not about an exception. -/
def Ev.plain : Ev V X → Bool
  | .ran _ | .onerror .. | .pend _ => true
  | _ => false

/-- Every exception in the list was handled: it was taken, next, by the innermost of the boundaries that were asked
    which is able to handle errors in the state `env`; a boundary takes only such exceptions; and an exception
    of a derived is marked as unhandled only if no boundary around the owner is able. -/
inductive Closed (env : Env V) : List (Ev V X) → Prop where
  | nil : Closed env []
  | plain {e : Ev V X} {l} : e.plain = true → Closed env l → Closed env (e :: l)
  | unhandled {x bs l} : firstAble env bs = none → Closed env l → Closed env (.unhandled x bs :: l)
  | took {k x bs b n l} : firstAble env bs = some (b, n) → Closed env l → Closed env (.threw k x bs :: .took b.id x :: l)

theorem Closed.append {env : Env V} {l m : List (Ev V X)} (h : Closed env l) (h' : Closed env m) : Closed env (l ++ m) := by
  induction h with
  | nil => exact h'
  | plain he _ ih => exact .plain he ih
  | unhandled hb _ ih => exact .unhandled hb ih
  | took hb _ ih => exact .took hb ih

/-- The exception that a result has. -/
def exn {α : Type} : Except (Exn X) α → Option (Exn X)
  | .ok _ => none
  | .error e => some e

/-- The new events `L` of a computation inside the boundaries `S` that ends with `e`. With `up x`, the last event says
    that `x` was thrown, and the boundaries that are asked are some that are not able, already left, and then
    `S`; with `to n x`, the boundary with `n` boundaries around it is the first able one, and it is in `S`. `O` is whether
    `out x` can happen: only a check of a reaction and code outside the rendering process give it. -/
def Fits (O : Prop) (env : Env V) (S : List (B V)) (l l' : List (Ev V X)) (e : Option (Exn X)) : Prop :=
  ∃ L, l' = l ++ L ∧ match e with
    | none => Closed env L
    | some (.out _) => O ∧ Closed env L
    | some (.up x) => ∃ L0 k inner, L = L0 ++ [.threw k x (inner ++ S)] ∧ Closed env L0 ∧ ∀ b ∈ inner, b.able env = false
    | some (.to n x) => ∃ L0 k bs b q, L = L0 ++ [.threw k x bs] ∧ Closed env L0 ∧ firstAble env bs = some (b, n) ∧
        q.length = n ∧ (b :: q) <:+ S

/-- `Fits` for user code: an exception `up x` is in the function that runs, and no event says so yet. -/
def FitsE (O : Prop) (env : Env V) (S : List (B V)) (l l' : List (Ev V X)) (e : Option (Exn X)) : Prop :=
  match e with
  | some (.up _) => Fits O env S l l' none
  | e => Fits O env S l l' e

section
variable {env : Env V} {S : List (B V)} {l l1 l2 : List (Ev V X)} {e : Option (Exn X)}

theorem Fits.refl : Fits O env S l l none := ⟨[], by simp, .nil⟩

theorem Fits.trans (h : Fits O env S l l1 none) (h' : Fits O env S l1 l2 e) : Fits O env S l l2 e := by
  obtain ⟨L, rfl, hL⟩ := h
  obtain ⟨M, rfl, hM⟩ := h'
  refine ⟨L ++ M, by simp, ?_⟩
  match e, hM with
  | none, hM => exact Closed.append hL hM
  | some (.out _), hM => exact ⟨hM.1, hL.append hM.2⟩
  | some (.up x), ⟨M0, k, inner, h1, h2, h3⟩ =>
    exact ⟨L ++ M0, k, inner, by rw [h1, List.append_assoc], hL.append h2, h3⟩
  | some (.to n x), ⟨M0, k, bs, b, q, h1, h2, h3⟩ =>
    exact ⟨L ++ M0, k, bs, b, q, by rw [h1, List.append_assoc], hL.append h2, h3⟩

theorem FitsE.trans (h : Fits O env S l l1 none) (h' : FitsE O env S l1 l2 e) : FitsE O env S l l2 e := by
  match e, h' with
  | none, h' => exact Fits.trans (e := none) h h'
  | some (.out x), h' => exact Fits.trans (e := some (.out x)) h h'
  | some (.to n x), h' => exact Fits.trans (e := some (.to n x)) h h'
  | some (.up _), h' => exact Fits.trans (e := none) h h'

theorem Fits.plain {v : Ev V X} (hv : v.plain = true) (h : Fits O env S l l1 none) : Fits O env S l (l1 ++ [v]) none :=
  h.trans ⟨[v], rfl, .plain hv .nil⟩

/-- The exception of user code in a function of the rendering process: the event is recorded, and the boundaries
    around the function are asked. -/
theorem FitsE.threw {k : Kind} {x : X} (h : FitsE O env S l l1 (some (.up x))) :
    Fits O env S l (l1 ++ [.threw k x S]) (some (.up x)) :=
  Fits.trans h ⟨[.threw k x S], rfl, [], k, [], rfl, .nil, by simp⟩

/-- What a computation without an exception recorded does not depend on the boundaries. -/
theorem Fits.any {S' : List (B V)} (h : Fits O env S l l1 none) : Fits O env S' l l1 none := h

/-- An exception that reaches boundary `b`: `b` takes it, or it goes on. -/
theorem Fits.catch {b : B V} {x : Exn X} (h : Fits O env (b :: S) l l1 (some x)) :
    match catches env b S.length x with
    | some y => Fits O env S l (l1 ++ [.took b.id y]) none
    | none => Fits O env S l l1 (some x) := by
  obtain ⟨L, rfl, hL⟩ := h
  match x, hL with
  | .up x, ⟨L0, k, inner, h1, h2, h3⟩ =>
    simp only [catches]
    by_cases hb : b.able env = true
    · simp only [hb, ite_true]
      refine ⟨L ++ [.took b.id x], by simp, ?_⟩
      rw [h1, List.append_assoc]
      exact h2.append (.took (firstAble_some.mpr ⟨inner, S, rfl, h3, hb, rfl⟩) .nil)
    · rw [ite_eq_right hb]
      refine ⟨L, rfl, L0, k, inner ++ [b], by rw [h1]; simp, h2, ?_⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h3 c hc
      · rw [List.mem_singleton.mp hc]; simpa using hb
  | .to n x, ⟨L0, k, bs, c, q, h1, h2, h3, h4, h5⟩ =>
    simp only [catches]
    rcases List.suffix_cons_iff.mp h5 with h5 | h5
    · simp only [List.cons.injEq] at h5
      rw [ite_eq_left (by rw [← h4, h5.2])]
      refine ⟨L ++ [.took b.id x], by simp, ?_⟩
      rw [h1, List.append_assoc, ← h5.1]
      exact h2.append (.took h3 .nil)
    · have := h5.length_le
      simp only [List.length_cons] at this
      rw [ite_eq_right (by omega)]
      exact ⟨L, rfl, L0, k, bs, c, q, h1, h2, h3, h4, h5⟩
  | .out x, hL => exact ⟨L, rfl, hL⟩

end

/-! ## Deriveds and reactions -/

/-- The owners of the deriveds in scope are inside some of the boundaries `S`, from the outermost one on. -/
def OkScope (S : List (B V)) (ds : List (D V X)) : Prop := ∀ d ∈ ds, d.stk <:+ S

theorem OkScope.nil {S : List (B V)} : OkScope S ([] : List (D V X)) := by simp [OkScope]

theorem OkScope.cons {S : List (B V)} {ds : List (D V X)} {d : D V X} (hd : d.stk <:+ S) (h : OkScope S ds) :
    OkScope S (d :: ds) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hd
  · exact h c hc

theorem OkScope.weaken {S : List (B V)} {ds : List (D V X)} {b : B V} (h : OkScope S ds) : OkScope (b :: S) ds :=
  fun d hd => (h d hd).trans (List.suffix_cons b S)

variable {env : Env V} {S : List (B V)}

theorem runEx_fits {rd : Sig → St V X → St V X × Except (Exn X) V}
    (h : ∀ g s, FitsE O env S s.log (rd g s).1.log (exn (rd g s).2)) (e : Ex V X) (s : St V X) :
    FitsE O env S s.log (runEx rd e s).1.log (exn (runEx rd e s).2.2) := by
  induction e generalizing s with
  | ret v => exact Fits.refl (O := O) (S := S)
  | throw x => exact Fits.refl (O := O) (S := S)
  | read g k ih =>
    have h1 := h g s
    unfold runEx
    rcases hr : rd g s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok v => exact FitsE.trans h1 (ih v s1)

theorem readSig_fits {t : Touch V X} (h : ∀ n s, FitsE O env S s.log (t n s).1.log (exn (t n s).2)) (g : Sig) (s : St V X) :
    FitsE O env S s.log (readSig env t g s).1.log (exn (readSig env t g s).2) := by
  cases g with
  | src i => exact Fits.refl (O := O) (S := S)
  | der n =>
    have h1 := h n s
    simp only [readSig]
    rcases hr : t n s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok r => cases r <;> exact h1

theorem evalD_fits {rd : Sig → St V X → St V X × Except (Exn X) V}
    (h : ∀ g s, FitsE O env S s.log (rd g s).1.log (exn (rd g s).2)) {d : D V X} (hd : d.stk <:+ S) (s : St V X) :
    FitsE O env S s.log (evalD env rd d s).1.log (exn (evalD env rd d s).2) := by
  have h1 := runEx_fits h d.body s
  unfold evalD
  rcases hr : runEx rd d.body s with ⟨s1, seen, r⟩
  rw [hr] at h1
  match r, h1 with
  | .ok v, h1 => exact h1
  | .error (.to n x), h1 => exact h1
  | .error (.out x), h1 => exact h1
  | .error (.up x), h1 =>
    dsimp only
    by_cases hran : d.ran = true
    · rw [ite_eq_left hran]
      rcases hf : firstAble env d.stk with _ | ⟨b, n⟩
      · exact Fits.trans (O := O) (S := S) (e := none) h1 ⟨[.unhandled x d.stk], rfl, Closed.unhandled hf .nil⟩
      · obtain ⟨inner, outer, hb, _, _, hn⟩ := firstAble_some.mp hf
        refine Fits.trans (O := O) h1 (e := some (.to n x)) ⟨[.threw .derived x d.stk], rfl, [], .derived, d.stk, b, outer, rfl, .nil, hf, hn, ?_⟩
        exact List.IsSuffix.trans (hb ▸ List.suffix_append inner (b :: outer)) hd
    · rw [ite_eq_right hran]
      exact h1

variable [Vals V]

theorem chk_fits {t : Touch V X} (h : ∀ n s, FitsE O env S s.log (t n s).1.log (exn (t n s).2)) (l : Seen V) (s : St V X) :
    FitsE O env S s.log (chk t l s).1.log (exn (chk t l s).2) := by
  induction l generalizing s with
  | nil => exact Fits.refl (O := O) (S := S)
  | cons p l ih =>
    obtain ⟨g, v⟩ := p
    cases g with
    | src i => exact ih s
    | der n =>
      have h1 := h n s
      unfold chk
      rcases hr : t n s with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | error e => exact h1
      | ok r =>
        cases r with
        | error x => exact h1
        | ok w =>
          dsimp only
          split
          · exact FitsE.trans h1 (ih s1)
          · exact h1

theorem dirty_fits {t : Touch V X} (h : ∀ n s, FitsE O env S s.log (t n s).1.log (exn (t n s).2)) (l : Seen V) (s : St V X) :
    FitsE O env S s.log (dirty env t l s).1.log (exn (dirty env t l s).2) := by
  unfold dirty
  split
  · exact Fits.refl (O := O) (S := S)
  · exact chk_fits h l s

theorem touch_fits {ds : List (D V X)} (hds : OkScope S ds) (n : Nat) (s : St V X) :
    FitsE O env S s.log (touch env ds n s).1.log (exn (touch env ds n s).2) := by
  induction ds generalizing n s with
  | nil => exact Fits.refl (O := O) (S := S)
  | cons d ds ih =>
    have ih' := ih fun c hc => hds c (List.mem_cons_of_mem _ hc)
    cases n with
    | succ n => exact ih' n s
    | zero =>
      have hd := hds d (by simp)
      have he := fun s => evalD_fits (readSig_fits ih') hd s
      unfold touch
      split
      · exact he s
      · rename_i m _
        have h1 := dirty_fits ih' m.seen s
        rcases hr : dirty env (touch env ds) m.seen s with ⟨s1, r⟩
        rw [hr] at h1
        match r, h1 with
        | .error e, h1 => exact h1
        | .ok false, h1 => exact h1
        | .ok true, h1 => exact FitsE.trans h1 (he s1)

theorem call_fits {ds : List (D V X)} (hds : OkScope S ds) (e : Ex V X) (s : St V X) :
    FitsE O env S s.log (call env ds e s).1.log (exn (call env ds e s).2.2) :=
  runEx_fits (readSig_fits (touch_fits hds)) e s

theorem runR_fits {ds : List (D V X)} (hds : OkScope S ds) (k : Kind) (e : Ex V X) (s : St V X) :
    Fits O env S s.log (runR env k ds S e s).1.log (exn (runR env k ds S e s).2) := by
  have h1 := call_fits (O := O) (env := env) hds e s
  unfold runR
  rcases hr : call env ds e s with ⟨s1, seen, r⟩
  rw [hr] at h1
  match r, h1 with
  | .ok v, h1 => exact h1
  | .error (.up x), h1 => exact FitsE.threw h1
  | .error (.to n x), h1 => exact h1
  | .error (.out x), h1 => exact h1

theorem react_fits (hO : O) {ds : List (D V X)} (hds : OkScope S ds) (k : Kind) (e : Ex V X) (l : Option (Seen V)) (s : St V X) :
    Fits O env S s.log (react env k ds S e l s).1.log (exn (react env k ds S e l s).2) := by
  have hgo : ∀ s, Fits O env S s.log
      (match runR env k ds S e s with
        | (s, .ok r) => (s, .ok (some r))
        | (s, .error e) => (s, .error e) : St V X × Except (Exn X) (Option (V × Seen V))).1.log
      (exn (match runR env k ds S e s with
        | (s, .ok r) => (s, .ok (some r))
        | (s, .error e) => (s, .error e) : St V X × Except (Exn X) (Option (V × Seen V))).2) := by
    intro s
    have h1 := runR_fits (O := O) (env := env) hds k e s
    rcases hr : runR env k ds S e s with ⟨s1, r⟩
    rw [hr] at h1
    cases r <;> exact h1
  unfold react
  cases l with
  | none => exact hgo s
  | some l =>
    have h1 := dirty_fits (O := O) (env := env) (touch_fits hds) l s
    dsimp only
    rcases hr : dirty env (touch env ds) l s with ⟨s1, r⟩
    rw [hr] at h1
    match r, h1 with
    | .error (.up x), ⟨L, h2, h3⟩ => exact ⟨L, h2, hO, h3⟩
    | .error (.to n x), h1 => exact h1
    | .error (.out x), h1 => exact h1
    | .ok false, h1 => exact h1
    | .ok true, h1 => exact Fits.trans h1 (hgo s1)

/-! ## Instantiation -/

/-- The scope of the template of a component is inside the boundaries of the component. -/
theorem mkS_scope {dl : List (Decl V X)} {ds : List (D V X)} (hds : OkScope S ds) {s s' : St V X}
    {r : List (Item V X) × List (D V X)} (h : mkS env S dl ds s = (s', .ok r)) : OkScope S r.2 := by
  induction dl generalizing ds s s' r with
  | nil => simp only [mkS, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.2]; exact hds
  | cons d dl ih =>
    cases d with
    | derived e =>
      unfold mkS at h
      split at h
      · rename_i h1
        simp only [Prod.mk.injEq, Except.ok.injEq] at h
        rw [← h.2]
        have h2 := ih (OkScope.cons (List.suffix_refl S) hds) h1
        exact h2
      · cases h
    | run e =>
      unfold mkS at h
      split at h
      · exact ih hds h
      · cases h
    | pre e =>
      unfold mkS at h
      split at h
      · split at h
        · rename_i h1
          simp only [Prod.mk.injEq, Except.ok.injEq] at h
          rw [← h.2]
          have h2 := ih hds h1
          exact h2
        · cases h
      · cases h
    | effect e =>
      unfold mkS at h
      split at h
      · rename_i h1
        simp only [Prod.mk.injEq, Except.ok.injEq] at h
        rw [← h.2]
        have h2 := ih hds h1
        exact h2
      · cases h
    | later e =>
      unfold mkS at h
      split at h
      · rename_i h1
        simp only [Prod.mk.injEq, Except.ok.injEq] at h
        rw [← h.2]
        have h2 := ih hds h1
        exact h2
      · cases h

theorem mkS_fits (dl : List (Decl V X)) {ds : List (D V X)} (hds : OkScope S ds) (s : St V X) :
    Fits O env S s.log (mkS env S dl ds s).1.log (exn (mkS env S dl ds s).2) := by
  induction dl generalizing ds s with
  | nil => exact Fits.refl (O := O) (S := S)
  | cons d dl ih =>
    cases d with
    | derived e =>
      have h1 := ih (ds := ⟨s.nd, e, S, false⟩ :: ds) (OkScope.cons (List.suffix_refl S) hds) { s with nd := s.nd + 1 }
      unfold mkS
      rcases hr : mkS env S dl (⟨s.nd, e, S, false⟩ :: ds) { s with nd := s.nd + 1 } with ⟨s1, r⟩
      rw [hr] at h1
      cases r <;> exact h1
    | run e =>
      have h1 := runR_fits (O := O) (env := env) hds .script e s
      unfold mkS
      rcases hr : runR env .script ds S e s with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | error e => exact h1
      | ok r => exact Fits.trans (Fits.plain rfl h1) (ih hds _)
    | pre e =>
      have h1 := runR_fits (O := O) (env := env) hds .pre e s
      unfold mkS
      rcases hr : runR env .pre ds S e s with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | error e => exact h1
      | ok r =>
        obtain ⟨v, seen⟩ := r
        have h2 := ih hds (s1.emit (.ran v))
        dsimp only
        rcases hq : mkS env S dl ds (s1.emit (.ran v)) with ⟨s2, r⟩
        rw [hq] at h2
        have h3 := Fits.trans (Fits.plain rfl h1) h2
        cases r <;> exact h3
    | effect e =>
      have h1 := ih hds s
      unfold mkS
      rcases hr : mkS env S dl ds s with ⟨s1, r⟩
      rw [hr] at h1
      cases r <;> exact h1
    | later e =>
      have h1 := ih hds { s with nd := s.nd + 1 }
      unfold mkS
      rcases hr : mkS env S dl ds { s with nd := s.nd + 1 } with ⟨s1, r⟩
      rw [hr] at h1
      cases r <;> exact h1

omit [Vals V] in
theorem mkB_fits (cfg : Cfg V X) {b : B V} {ftbl : List (Cm V X)} {puse : PV} {l : List (Ev V X)}
    {r : St V X × Except (Exn X) (List (Inst V X))} {p : St V X → St V X × Except (Exn X) (List (Inst V X))}
    (hr : Fits O env (b :: S) l r.1.log (exn r.2)) (hp : ∀ s, Fits O env (b :: S) s.log (p s).1.log (exn (p s).2)) :
    Fits O env S l (mkB cfg env b ftbl puse S.length r p).1.log (exn (mkB cfg env b ftbl puse S.length r p).2) := by
  have stop : ∀ (s : St V X) (e : Exn X), Fits O env (b :: S) l s.log (some e) →
      Fits O env S l (match catches env b S.length e with
        | some x => (s.take b x, .ok (.bnd b ftbl (.hold x (b.fuse env)) [] []))
        | none => (s, .error e) : St V X × Except (Exn X) (Inst V X)).1.log
        (exn (match catches env b S.length e with
        | some x => (s.take b x, .ok (.bnd b ftbl (.hold x (b.fuse env)) [] []))
        | none => (s, .error e) : St V X × Except (Exn X) (Inst V X)).2) := by
    intro s e h
    have h1 := h.catch
    cases hc : catches env b S.length e with
    | none => rw [hc] at h1; exact h1
    | some x => rw [hc] at h1; exact h1
  unfold mkB
  obtain ⟨s, r⟩ := r
  cases r with
  | error e => exact stop s e hr
  | ok main =>
    dsimp only
    split
    · have h0 : Fits O env (b :: S) l (s.emit (.pend b.id)).log none := Fits.plain rfl hr
      have h1 := hp (s.emit (.pend b.id))
      rcases hq : p (s.emit (.pend b.id)) with ⟨s1, r⟩
      rw [hq] at h1
      cases r with
      | ok alt => exact (Fits.trans h0 h1).any
      | error e => exact stop s1 e (Fits.trans h0 h1)
    · exact hr.any

mutual
/-- The events of an instantiation fit its result. -/
theorem mkN_fits (cfg : Cfg V X) (env : Env V) : ∀ (c : Cm V X) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s : St V X),
    OkScope S ds → Fits O env S s.log (mkN cfg env c ds S ev s).1.log (exn (mkN cfg env c ds S ev s).2)
  | .lit t, _, _, _, s, _ => Fits.refl
  | .err, _, _, some x, s, _ => Fits.refl
  | .err, _, _, none, s, _ => Fits.refl
  | .wait, _, _, _, s, _ => Fits.refl
  | .snip _ _, _, _, _, s, _ => Fits.refl
  | .text e, ds, S, _, s, h => by
    have h1 := runR_fits (O := O) (env := env) h .text e s
    unfold mkN
    rcases hr : runR env .text ds S e s with ⟨s1, r⟩
    rw [hr] at h1
    cases r <;> exact h1
  | .elem t on cs, ds, S, ev, s, h => by
    have h1 := mkL_fits cfg env cs ds S ev { s with nid := s.nid + 1 } h
    unfold mkN
    rcases hr : mkL cfg env cs ds S ev { s with nid := s.nid + 1 } with ⟨s1, r⟩
    rw [hr] at h1
    cases r <;> exact h1
  | .ife e a b, ds, S, ev, s, h => by
    have h1 := runR_fits (O := O) (env := env) h .block e s
    unfold mkN
    rcases hr : runR env .block ds S e s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok r =>
      obtain ⟨v, seen⟩ := r
      dsimp only
      cases cfg.truthy v with
      | true =>
        have h2 := Fits.trans h1 (mkL_fits cfg env a ds S ev s1 h)
        dsimp only
        rcases hq : mkL cfg env a ds S ev s1 with ⟨s2, r⟩
        rw [hq] at h2
        cases r <;> exact h2
      | false =>
        have h2 := Fits.trans h1 (mkL_fits cfg env b ds S ev s1 h)
        dsimp only
        rcases hq : mkL cfg env b ds S ev s1 with ⟨s2, r⟩
        rw [hq] at h2
        cases r <;> exact h2
  | .comp dl cs, ds, S, ev, s, h => by
    have h1 := mkS_fits (O := O) (env := env) dl h s
    unfold mkN
    rcases hr : mkS env S dl ds s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok r =>
      obtain ⟨is, ds'⟩ := r
      have h2 := Fits.trans h1 (mkL_fits cfg env cs ds' S ev s1 (mkS_scope h hr))
      dsimp only
      rcases hq : mkL cfg env cs ds' S ev s1 with ⟨s2, r⟩
      rw [hq] at h2
      cases r <;> exact h2
  | .bnd onerr fuse ftbl puse ptbl cs, ds, S, ev, s, h => by
    unfold mkN
    refine mkB_fits cfg (mkL_fits cfg env cs ds (⟨s.nb, onerr, fuse⟩ :: S) ev { s with nb := s.nb + 1 } h.weaken) fun s => ?_
    split
    · rename_i n _
      exact mkT_fits cfg env n ptbl ds _ ev s h.weaken
    · exact FitsE.threw (x := cfg.typeErr) (Fits.refl (O := O) (S := S))
theorem mkL_fits (cfg : Cfg V X) (env : Env V) : ∀ (cs : List (Cm V X)) (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s : St V X),
    OkScope S ds → Fits O env S s.log (mkL cfg env cs ds S ev s).1.log (exn (mkL cfg env cs ds S ev s).2)
  | [], _, _, _, s, _ => Fits.refl
  | c :: cs, ds, S, ev, s, h => by
    have h1 := mkN_fits cfg env c ds S ev s h
    unfold mkL
    rcases hr : mkN cfg env c ds S ev s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok i =>
      have h2 := Fits.trans h1 (mkL_fits cfg env cs ds S ev s1 h)
      dsimp only
      rcases hq : mkL cfg env cs ds S ev s1 with ⟨s2, r⟩
      rw [hq] at h2
      cases r <;> exact h2
theorem mkT_fits (cfg : Cfg V X) (env : Env V) (n : String) : ∀ (cs : List (Cm V X)) (ds : List (D V X)) (S : List (B V)) (ev : Option X)
    (s : St V X), OkScope S ds → Fits O env S s.log (mkT cfg env n cs ds S ev s).1.log (exn (mkT cfg env n cs ds S ev s).2)
  | [], _, _, _, s, _ => Fits.refl
  | .snip m cs :: ts, ds, S, ev, s, h => by
    unfold mkT
    split
    · exact mkL_fits cfg env cs ds S ev s h
    · exact mkT_fits cfg env n ts ds S ev s h
  | .lit _ :: ts, ds, S, ev, s, h | .err :: ts, ds, S, ev, s, h | .text _ :: ts, ds, S, ev, s, h
  | .wait :: ts, ds, S, ev, s, h | .elem _ _ _ :: ts, ds, S, ev, s, h | .ife _ _ _ :: ts, ds, S, ev, s, h
  | .comp _ _ :: ts, ds, S, ev, s, h | .bnd _ _ _ _ _ _ :: ts, ds, S, ev, s, h => by
    unfold mkT
    exact mkT_fits cfg env n ts ds S ev s h
end

/-! ## Walks -/

theorem codeAt_fits (hO : O) {ds : List (D V X)} (hds : OkScope S ds) (p : Phase) (c : Code) (e : Ex V X) (s : St V X) :
    Fits O env S s.log (codeAt env p c e ds s).1.log (codeAt env p c e ds s).2 := by
  unfold codeAt
  split
  · have h1 := call_fits (O := O) (env := env) hds e s
    rcases hr : call env ds e s with ⟨s1, seen, r⟩
    rw [hr] at h1
    match r, h1 with
    | .ok v, h1 => exact Fits.plain rfl h1
    | .error (.up x), ⟨L, h2, h3⟩ => exact ⟨L, h2, hO, h3⟩
    | .error (.to n x), h1 => exact h1
    | .error (.out x), h1 => exact h1
  · exact Fits.refl (O := O) (S := S)

theorem handlerAt_fits (hO : O) {ds : List (D V X)} (hds : OkScope S ds) (p : Phase) (id : Nat) (on : Option (Ex V X)) (s : St V X) :
    Fits O env S s.log (handlerAt env p id on ds s).1.log (handlerAt env p id on ds s).2 := by
  cases on with
  | none => exact Fits.refl (O := O) (S := S)
  | some e => exact codeAt_fits hO hds ..

theorem visit_fits (hO : O) {ds : List (D V X)} (hds : OkScope S ds) (k : Kind) (e : Ex V X) (l : Option (Seen V)) (s : St V X) :
    Fits O env S s.log (visit env k ds S e l s).1.log (exn (visit env k ds S e l s).2) := by
  have h1 := react_fits hO (O := O) (env := env) hds k e l s
  unfold visit
  rcases hr : react env k ds S e l s with ⟨s1, r⟩
  rw [hr] at h1
  match r, h1 with
  | .ok none, h1 => exact h1
  | .ok (some (v, seen)), h1 => exact Fits.plain rfl h1
  | .error e, h1 => exact h1

omit [Vals V] in
theorem scopeOf_ok {its : List (Item V X)} {ds : List (D V X)} (hds : OkScope S ds) : OkScope S (scopeOf S its ds) := by
  induction its generalizing ds with
  | nil => exact hds
  | cons i its ih =>
    cases i with
    | derived id e => exact ih (OkScope.cons (List.suffix_refl S) hds)
    | pre | effect | later => exact ih hds

theorem stepS_fits (hO : O) (p : Phase) (its : List (Item V X)) {ds : List (D V X)} (hds : OkScope S ds) (s : St V X) :
    Fits O env S s.log (stepS env p S its ds s).2.1.log (stepS env p S its ds s).2.2 := by
  induction its generalizing ds s with
  | nil => exact Fits.refl (O := O) (S := S)
  | cons i its ih =>
    cases i with
    | derived id e => exact ih (OkScope.cons (List.suffix_refl S) hds) s
    | pre e seen =>
      have h1 : Fits O env S s.log (if p = .render then visit env .pre ds S e (some seen) s else (s, .ok none)).1.log
          (exn (if p = .render then visit env .pre ds S e (some seen) s else (s, .ok none)).2) := by
        split
        · exact visit_fits hO hds ..
        · exact Fits.refl (O := O) (S := S)
      unfold stepS
      rcases hr : (if p = .render then visit env .pre ds S e (some seen) s else (s, .ok none)) with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | error e => exact h1
      | ok o => exact Fits.trans h1 (ih hds s1)
    | effect e seen =>
      have h1 : Fits O env S s.log (if p = .effects then visit env .effect ds S e seen s else (s, .ok none)).1.log
          (exn (if p = .effects then visit env .effect ds S e seen s else (s, .ok none)).2) := by
        split
        · exact visit_fits hO hds ..
        · exact Fits.refl (O := O) (S := S)
      unfold stepS
      rcases hr : (if p = .effects then visit env .effect ds S e seen s else (s, .ok none)) with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | error e => exact h1
      | ok o => exact Fits.trans h1 (ih hds s1)
    | later id e =>
      have h1 := codeAt_fits hO (O := O) (env := env) hds p (.timer id) e s
      unfold stepS
      rcases hr : codeAt env p (.timer id) e ds s with ⟨s1, r⟩
      rw [hr] at h1
      cases r with
      | some e => exact h1
      | none => exact Fits.trans h1 (ih hds s1)

omit [Vals V] in
theorem callOnerror_fits (cfg : Cfg V X) (b : B V) (x : X) (s : St V X) :
    Fits O env S s.log (callOnerror cfg env b x S s).1.log (callOnerror cfg env b x S s).2 := by
  unfold callOnerror
  split
  · exact Fits.refl (O := O) (S := S)
  · exact Fits.plain rfl Fits.refl
  · exact FitsE.threw (x := cfg.typeErr) (Fits.refl (O := O) (S := S))

theorem failB_fits (cfg : Cfg V X) (b : B V) (ftbl : List (Cm V X)) (x : X) (f : PV) (main alt : List (Inst V X)) {ds : List (D V X)} (hds : OkScope S ds)
    (s : St V X) : Fits O env S s.log (failB cfg env b ftbl x f main alt ds S s).2.1.log (failB cfg env b ftbl x f main alt ds S s).2.2 := by
  have h1 := callOnerror_fits (O := O) (env := env) (S := S) cfg b x s
  unfold failB
  rcases hr : callOnerror cfg env b x S s with ⟨s1, r⟩
  rw [hr] at h1
  cases r with
  | some e => exact h1
  | none =>
    cases f with
    | nullish | falsy => exact h1
    | junk => exact Fits.trans h1 (FitsE.threw (x := cfg.typeErr) (Fits.refl (O := O) (S := S)))
    | fn n =>
      have h2 := Fits.trans h1 (mkL_fits cfg env (lookup n ftbl) ds S (some x) s1 hds)
      dsimp only
      rcases hq : mkL cfg env (lookup n ftbl) ds S (some x) s1 with ⟨s2, r⟩
      rw [hq] at h2
      cases r <;> exact h2

omit [Vals V] in
theorem guardB_fits {b : B V} (ftbl : List (Cm V X)) {l : List (Ev V X)} {r : Walk V X (Inst V X)}
    (h : Fits O env (b :: S) l r.2.1.log r.2.2) :
    Fits O env S l (guardB env b ftbl S.length r).2.1.log (guardB env b ftbl S.length r).2.2 := by
  obtain ⟨i, s, e⟩ := r
  unfold guardB
  cases e with
  | none => exact h
  | some e =>
    have h1 := h.catch
    dsimp only
    cases hc : catches env b S.length e with
    | none => rw [hc] at h1; exact h1
    | some x => rw [hc] at h1; exact h1

mutual
/-- The events of a walk fit its result. -/
theorem stepN_fits (hO : O) (cfg : Cfg V X) (env : Env V) (p : Phase) : ∀ (i : Inst V X) (ds : List (D V X)) (S : List (B V)) (s : St V X),
    OkScope S ds → Fits O env S s.log (stepN cfg env p i ds S s).2.1.log (stepN cfg env p i ds S s).2.2
  | .none, _, _, s, _ | .lit _ _, _, _, s, _ | .err _ _, _, _, s, _ | .wait, _, _, s, _ => Fits.refl
  | .text id e seen v, ds, S, s, h => by
    unfold stepN
    split
    · have h1 := react_fits hO (O := O) (env := env) h .text e (some seen) s
      rcases hr : react env .text ds S e (some seen) s with ⟨s1, r⟩
      rw [hr] at h1
      match r, h1 with
      | .ok none, h1 => exact h1
      | .ok (some (v, seen)), h1 => exact h1
      | .error e, h1 => exact h1
    · exact Fits.refl (O := O) (S := S)
  | .elem id t on ks, ds, S, s, h => by
    have h1 := handlerAt_fits hO (O := O) (env := env) h p id on s
    unfold stepN
    rcases hr : handlerAt env p id on ds s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | some e => exact h1
    | none => exact Fits.trans h1 (stepL_fits hO cfg env p ks ds S s1 h)
  | .ife e seen c a b ev ks, ds, S, s, h => by
    have h1 : Fits O env S s.log (if p = .render then react env .block ds S e (some seen) s else (s, .ok none)).1.log
        (exn (if p = .render then react env .block ds S e (some seen) s else (s, .ok none)).2) := by
      split
      · exact react_fits hO h ..
      · exact Fits.refl (O := O) (S := S)
    unfold stepN
    rcases hr : (if p = .render then react env .block ds S e (some seen) s else (s, .ok none)) with ⟨s1, r⟩
    rw [hr] at h1
    match r, h1 with
    | .error e, h1 => exact h1
    | .ok none, h1 => exact Fits.trans h1 (stepL_fits hO cfg env p ks ds S s1 h)
    | .ok (some (v, seen')), h1 =>
      dsimp only
      split
      · exact Fits.trans h1 (stepL_fits hO cfg env p ks ds S s1 h)
      · have h2 := Fits.trans h1 (mkL_fits cfg env (if cfg.truthy v then a else b) ds S ev s1 h)
        rcases hq : mkL cfg env (if cfg.truthy v then a else b) ds S ev s1 with ⟨s2, r⟩
        rw [hq] at h2
        cases r <;> exact h2
  | .comp its ks, ds, S, s, h => by
    unfold stepN
    split
    · have h1 := stepL_fits hO cfg env p ks (scopeOf S its ds) S s (scopeOf_ok h)
      rcases hr : stepL cfg env p ks (scopeOf S its ds) S s with ⟨ks', s1, r⟩
      rw [hr] at h1
      cases r with
      | some e => exact h1
      | none => exact Fits.trans h1 (stepS_fits hO p its h s1)
    · have h1 := stepS_fits hO (O := O) (env := env) p its h s
      rcases hr : stepS env p S its ds s with ⟨its', s1, r⟩
      rw [hr] at h1
      cases r with
      | some e => exact h1
      | none => exact Fits.trans h1 (stepL_fits hO cfg env p ks (scopeOf S its ds) S s1 (scopeOf_ok h))
  | .bnd b ftbl m main alt, ds, S, s, h => by
    unfold stepN
    cases m with
    | content => exact guardB_fits ftbl (stepL_fits hO cfg env p main ds (b :: S) s h.weaken)
    | failed x => exact guardB_fits ftbl (stepL_fits hO cfg env p alt ds (b :: S) s h.weaken)
    | hold x f =>
      dsimp only
      split
      · exact failB_fits cfg b ftbl x f main alt h s
      · exact Fits.refl (O := O) (S := S)
    | pending =>
      have h1 : Fits O env (b :: S) s.log (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s).2.1.log
          (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s).2.2 := by
        split
        · exact Fits.refl (O := O) (S := S)
        · exact stepL_fits hO cfg env p main ds (b :: S) s h.weaken
      dsimp only
      rcases hr : (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s) with ⟨main', s1, r⟩
      rw [hr] at h1
      cases r with
      | some e => exact guardB_fits ftbl (r := (_, _, some e)) h1
      | none => exact Fits.trans h1.any (stepL_fits hO cfg env p alt ds S s1 h)
theorem stepL_fits (hO : O) (cfg : Cfg V X) (env : Env V) (p : Phase) : ∀ (is : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s : St V X),
    OkScope S ds → Fits O env S s.log (stepL cfg env p is ds S s).2.1.log (stepL cfg env p is ds S s).2.2
  | [], _, _, s, _ => Fits.refl
  | i :: is, ds, S, s, h => by
    have h1 := stepN_fits hO cfg env p i ds S s h
    unfold stepL
    rcases hr : stepN cfg env p i ds S s with ⟨i', s1, r⟩
    rw [hr] at h1
    cases r with
    | some e => exact h1
    | none => exact Fits.trans h1 (stepL_fits hO cfg env p is ds S s1 h)
end

/-! ## Runs -/

/-- The new events of an operation fit its outcome: they are closed; or an exception left `mount` or the flush,
    which no boundary that was asked was able to handle, or which was thrown to a check. -/
inductive Ends (env : Env V) : List (Ev V X) → Out X → Prop where
  | closed {L o} : Closed env L → (∀ x, o ≠ .mountThrew x ∧ o ≠ .flushThrew x) → Ends env L o
  | threw {L k x bs o} : Closed env L → firstAble env bs = none → (o = .mountThrew x ∨ o = .flushThrew x) →
      Ends env (L ++ [.threw k x bs]) o
  | check {L x} : Closed env L → Ends env L (.flushThrew x)

omit [Vals V] in
theorem Ends.pre {L M : List (Ev V X)} {o : Out X} (h : Closed env L) (h' : Ends env M o) : Ends env (L ++ M) o := by
  cases h' with
  | closed hM ho => exact .closed (h.append hM) ho
  | threw hM hb ho => rw [← List.append_assoc]; exact .threw (h.append hM) hb ho
  | check hM => exact .check (h.append hM)

omit [Vals V] in
/-- At the root of a page: an exception that leaves it was asked for by no able boundary, or was thrown to a check. -/
theorem Fits.root {l l' : List (Ev V X)} {e : Exn X} (h : Fits O env [] l l' (some e)) :
    ∃ L, l' = l ++ L ∧ ((∃ L0 k bs, L = L0 ++ [.threw k e.val bs] ∧ Closed env L0 ∧ firstAble env bs = none) ∨
      ∃ x, e = .out x ∧ O ∧ Closed env L) := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L, h1, ?_⟩
  match e, h2 with
  | .up x, ⟨L0, k, inner, h3, h4, h5⟩ =>
    exact .inl ⟨L0, k, inner, by simpa [Exn.val] using h3, h4, firstAble_none.mpr h5⟩
  | .to n x, ⟨L0, k, bs, b, q, _, _, _, _, h6⟩ =>
    have := h6.length_le
    simp at this
  | .out x, h2 => exact .inr ⟨x, rfl, h2⟩

theorem settle_fits (cfg : Cfg V X) (env : Env V) (n : Nat) (k : List (Inst V X)) (s : St V X) :
    ∃ L, (settle cfg env n k s).2.1.log = s.log ++ L ∧ Ends env L (settle cfg env n k s).2.2 := by
  induction n generalizing k s with
  | zero => exact ⟨[], by simp [settle], .closed .nil (by simp [settle])⟩
  | succ n ih =>
    have fin : ∀ {l l' : List (Ev V X)} {e : Exn X}, Fits True env [] l l' (some e) →
        ∃ L, l' = l ++ L ∧ Ends env L (.flushThrew e.val) := by
      intro l l' e h
      obtain ⟨L, h1, h2⟩ := h.root
      refine ⟨L, h1, ?_⟩
      rcases h2 with ⟨L0, k, bs, rfl, h3, h4⟩ | ⟨x, rfl, _, h3⟩
      · exact .threw h3 h4 (.inr rfl)
      · exact .check h3
    have next : ∀ {l : List (Ev V X)} {k' : List (Inst V X)} {s' : St V X}, Fits True env [] l s'.log none →
        ∃ L, (settle cfg env n k' s').2.1.log = l ++ L ∧ Ends env L (settle cfg env n k' s').2.2 := by
      intro l k' s' h
      obtain ⟨L, h1, h2⟩ := h
      obtain ⟨M, h3, h4⟩ := ih k' s'
      exact ⟨L ++ M, by rw [h3, h1, List.append_assoc], h4.pre h2⟩
    unfold settle
    cases ht : s.tasks with
    | cons t ts =>
      have h1 := stepL_fits (O := True) trivial cfg env (.task t) k [] [] { s with tasks := ts } .nil
      dsimp only
      rcases hr : stepL cfg env (.task t) k [] [] { s with tasks := ts } with ⟨k1, s1, r⟩
      rw [hr] at h1
      cases r with
      | some e => exact fin h1
      | none => exact next h1
    | nil =>
      have h1 := stepL_fits (O := True) trivial cfg env .render k [] [] s .nil
      dsimp only
      rcases hr : stepL cfg env .render k [] [] s with ⟨k1, s1, r⟩
      rw [hr] at h1
      cases r with
      | some e => exact fin h1
      | none =>
        have h2 := Fits.trans h1 (stepL_fits (O := True) trivial cfg env .effects k1 [] [] s1 .nil)
        dsimp only
        rcases hq : stepL cfg env .effects k1 [] [] s1 with ⟨k2, s2, r⟩
        rw [hq] at h2
        cases r with
        | some e => exact fin h2
        | none =>
          dsimp only
          split
          · obtain ⟨L, h3, h4⟩ := h2
            exact ⟨L, h3, .closed h4 (by simp)⟩
          · exact next h2

/-- The events of a mount fit its outcome. -/
theorem mount_fits (cfg : Cfg V X) (env : Env V) (n : Nat) (cs : List (Cm V X)) :
    ∃ o, (mount cfg env n cs).outs = [o] ∧ Ends env (mount cfg env n cs).st.log o := by
  have h1 := mkL_fits (O := False) cfg env cs [] [] none St.init .nil
  unfold mount
  rcases hr : mkL cfg env cs [] [] none St.init with ⟨s1, r⟩
  rw [hr] at h1
  cases r with
  | error e =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨L, h2, h3⟩ := h1.root
    simp only [St.init, List.nil_append] at h2
    dsimp only
    rw [h2]
    rcases h3 with ⟨L0, k, bs, rfl, h3, h4⟩ | ⟨x, rfl, h3, _⟩
    · exact .threw h3 h4 (.inl rfl)
    · exact h3.elim
  | ok k =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨L, h2, h3⟩ := settle_fits cfg env n k s1
    obtain ⟨M, h4, h5⟩ := h1
    simp only [St.init, List.nil_append] at h4
    dsimp only
    rw [h2, h4]
    exact h3.pre h5

end SvelteRender.Pkg16SpecialElements11
