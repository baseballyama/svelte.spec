/-
  Annex D.1, package 05-derived-effects-03: the hypotheses of the theorems are satisfiable, and small
  programs run through the machine.
-/
import SvelteReactivity.Pkg05DerivedEffects03Command

namespace SvelteReactivity.Pkg05DerivedEffects03.Ex

open SvelteReactivity SvelteReactivity.Pkg05DerivedEffects03

/-- Values are numbers, 99 stands for `undefined`. -/
def c : Cfg Nat String :=
  { undef := 99, eqv := fun a b => decide (a = b), async := false, dev := true, referencesSelf := "self",
    hostError := "host", overflow := "overflow", noSignal := "none", conn := fun _ _ => false }

/-- The same with every derived connected. -/
def cc : Cfg Nat String := { c with conn := fun _ _ => true }

/-- The function `() => s0`. -/
def readS0 : Prog Nat String :=
  .read (.src 0) (fun r => match r with | .ok v => .ret v | .error x => .throw x)

/-- A derived `() => s0` whose owner, effect 0, is destroyed (`dead`) or paused (`inert`); it was
  evaluated to 0 (`v`), and `s0` has been written since if `w` is 2 (its version is `w`). -/
def st (dead inert : Bool) (v : Option (Except String Nat)) (w : Nat) : St Nat String :=
  { init c (fun _ => 5) with
    sver := fun i => if i = 0 then w else 0
    wv := 2
    ders := fset (init c (fun _ => 5)).ders 0
      ⟨readS0, some 0, v, if v.isSome then 1 else 0, if v.isSome then [⟨.src 0, 0⟩] else []⟩
    nd := 1
    effs := fun _ => { kind := .plain, parent := none, ran := true, dead := dead, inert := inert, fn := .ret 0 }
    ne := 1 }

theorem st_inv (dead inert : Bool) (v : Option (Except String Nat)) (w : Nat) (hw : w ≤ 2) :
    Inv (st dead inert v w) := by
  refine ⟨fun i => ?_, fun d => ?_, fun d p hp => ?_, fun d hd => ?_⟩
  · show (if i = 0 then w else 0) ≤ 2
    split <;> omega
  · show ((st dead inert v w).ders d).ver ≤ 2
    by_cases h : d = 0
    · subst h; simp only [st, fset, ite_true]; split <;> omega
    · simp [st, fset, h, init]
  · by_cases h : d = 0
    · subst h
      cases v with
      | none => simp [st, fset] at hp
      | some v =>
        have : p = ⟨.src 0, 0⟩ := by simpa [st, fset] using hp
        subst this; exact ⟨rfl, Nat.zero_le _⟩
    · simp [st, fset, h, init] at hp
  · have h : d ≠ 0 := by have : 1 ≤ d := hd; omega
    simp [st, fset, h, init]

/-- The hypotheses of `inert_changed`: an owner destroyed, or paused, and a source written. -/
example : Inv (st true false (some (.ok 0)) 2) ∧ Frozen (st true false (some (.ok 0)) 2) 0 ∧
    Frozen (st false true (some (.ok 0)) 2) 0 ∧
    Changed (updD c 5 [] [0]) ((st true false (some (.ok 0)) 2).ders 0).deps (st true false (some (.ok 0)) 2)
      (st true false (some (.ok 0)) 2) :=
  ⟨st_inv _ _ _ _ (by decide), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨[], ⟨.src 0, 0⟩, [], _, rfl, .nil _, .inl ⟨0, rfl, rfl⟩, by decide⟩⟩

/-- A read outside every evaluation. -/
theorem no : (0 : Nat) ∉ ([] : List Nat) := by simp

/-- `inert_changed` on that state: the last value, 0, and the warning. -/
example : get c 6 (.der 0) (st true false (some (.ok 0)) 2) =
    (warnS c 0 (st true false (some (.ok 0)) 2), .ok 0, some 1) :=
  inert_sources (stk := []) (chk := []) c 5 (st_inv _ _ _ _ (by decide)) no ⟨rfl, rfl⟩ rfl
    (fun p hp => ⟨0, by have : p = ⟨.src 0, 0⟩ := List.mem_singleton.1 hp; rw [this]⟩)

/-- Two reads, a write to `s0` and a read: a derived that is not connected warns each time; a connected one
  warns once, and again after the write (`inert_warns_once`, `inert_silent`, `write_unmutes`). -/
def reads (c : Cfg Nat String) : List (Ev Nat String) :=
  let s1 := (get c 6 (.der 0) (st true false (some (.ok 0)) 2)).1
  let s2 := (get c 6 (.der 0) s1).1
  (get c 6 (.der 0) (write c 0 7 s2)).1.log

example : reads c = [.warn 0, .warn 0, .warn 0] ∧ reads cc = [.warn 0, .muted 0, .warn 0] := ⟨rfl, rfl⟩

/-- The hypothesis of `write_unmutes`. -/
example : DependsOn (st true false (some (.ok 0)) 2) 0 (.der 0) := .der (p := ⟨.src 0, 0⟩) List.mem_cons_self .src

/-- The hypotheses of `inert_unchanged`: the source was not written. -/
example : Passes (updD c 5 [] [0]) ((st true false (some (.ok 0)) 0).ders 0).deps (st true false (some (.ok 0)) 0)
    (st true false (some (.ok 0)) 0) := .src rfl (.nil _)

/-- The hypotheses of `unevaluated_first`. -/
example : ((st true false none 0).ders 0).owner = some 0 ∧ ((st true false none 0).effs 0).dead = true ∧
    ((st true false none 0).ders 0).val = none ∧ 0 < (st true false none 0).nd := ⟨rfl, rfl, rfl, by decide⟩

/-- After the first read, the derived is `Fixed`, the hypothesis of `fixed_forever`. -/
example : Fixed (get c 6 (.der 0) (st true false none 0)).1 0 :=
  (unevaluated_first c 5 (o := 0) (st_inv _ _ _ _ (by decide)) (opens_nil _) no no (by decide) rfl rfl rfl).1

/-- The hypotheses of `teardown_unchanged` and of `teardown_changed`. -/
example : (st true false (some (.ok 0)) 2).cache 0 = none ∧
    checkT (updT c 5 [] [0]) ((st true false (some (.ok 0)) 0).ders 0).deps (st true false (some (.ok 0)) 0) =
      (st true false (some (.ok 0)) 0, .clean) ∧
    checkT (updT c 5 [] [0]) ((st true false (some (.ok 0)) 2).ders 0).deps (st true false (some (.ok 0)) 2) =
      (st true false (some (.ok 0)) 2, .dirty) := ⟨rfl, rfl, rfl⟩

/-- In a teardown, the read of the derived of the destroyed owner gives the current value of `s0`. -/
example : (getT c (updT c 6 [] []) (.der 0) (st true false (some (.ok 0)) 2)).2.1 = .ok 5 := rfl

/-- A boundary (effect 0) with a handler if `handles`, whose content (effect 1) owns a derived that throws. -/
def bst (handles : Bool) (o : Option Nat) (ran : Bool) : St Nat String :=
  { init c (fun _ => 5) with
    ders := fset (init c (fun _ => 5)).ders 0 ⟨.throw "boom", o, none, 0, []⟩
    nd := 1
    effs := fun e =>
      if e = 0 then { kind := .boundary handles, parent := none, ran := true, fn := .ret 0 }
      else { kind := .plain, parent := some 0, ran := ran, fn := .ret 0 }
    ne := 2 }

/-- Effect 1 is not a boundary; its parent, effect 0, handles the exception. -/
theorem handled : HandledBy (runD c 5 [] [] 0 (bst true (some 1) true)).st.effs 1 0 :=
  .up (p := 0) rfl (by decide) (.inl (fun b h => nomatch (show EK.plain = EK.boundary b from h)))
    (.here rfl rfl rfl)

/-- The hypotheses of `error_boundary`. -/
example : Needs c 5 [] [] 0 (bst true (some 1) true) (bst true (some 1) true) ∧
    (runD c 5 [] [] 0 (bst true (some 1) true)).res = .error "boom" ∧
    HandledBy (runD c 5 [] [] 0 (bst true (some 1) true)).st.effs 1 0 ∧
    ∀ w, c.eqv c.undef w = true → c.undef = w :=
  ⟨.inl ⟨rfl, rfl⟩, rfl, handled,
    fun _ h => of_decide_eq_true h⟩

/-- `error_boundary` on that state: the read returns `undefined`. -/
example : (get c 6 (.der 0) (bst true (some 1) true)).2.1 = .ok 99 :=
  (error_boundary c 5 (o := 1) (b := 0) (x := "boom") no no (by decide) (.inl ⟨rfl, rfl⟩) rfl rfl (.inl rfl) rfl handled
    (fun _ h => of_decide_eq_true h)).1

/-- The hypotheses of `error_unowned`, `error_first_run` and `error_no_boundary`. -/
example : (get c 6 (.der 0) (bst true none true)).2.1 = .error "boom" ∧
    (get c 6 (.der 0) (bst true (some 1) false)).2.1 = .error "boom" ∧
    (get c 6 (.der 0) (bst false (some 1) true)).2.1 = .error "boom" := by
  refine ⟨(error_unowned c 5 no no (by decide) (.inl ⟨rfl, rfl⟩) rfl rfl).1,
    (error_first_run c 5 (o := 1) no no (by decide) (.inl ⟨rfl, rfl⟩) rfl rfl rfl (by decide)).1,
    (error_no_boundary c 5 (o := 1) no no (by decide) (.inl ⟨rfl, rfl⟩) rfl rfl rfl ?_).1⟩
  intro b h
  cases h with
  | here hk _ _ => cases hk
  | up hp hlt _ h =>
    cases hp
    cases h with
    | here hk _ _ => cases hk
    | up hp _ _ _ => cases hp

/-- The same content whose effect 1 is a user effect in its first run: the boundary handles the exception
  (step 3 of sec-handleerror), against the literal text of req derived.error.boundary. -/
def bus : St Nat String :=
  { bst true (some 1) false with
    effs := fun e =>
      if e = 0 then { kind := .boundary true, parent := none, ran := true, fn := .ret 0 }
      else { kind := .user, parent := some 0, ran := false, fn := .ret 0 } }

theorem handledUser : HandledBy (runD c 5 [] [] 0 bus).st.effs 1 0 :=
  .up (p := 0) rfl (by decide) (.inl (fun b h => nomatch (show EK.user = EK.boundary b from h)))
    (.here rfl rfl rfl)

example : (get c 6 (.der 0) bus).2.1 = .ok 99 :=
  (error_boundary c 5 (o := 1) (b := 0) (x := "boom") no no (by decide) (.inl ⟨rfl, rfl⟩) rfl rfl (.inr rfl) rfl
    handledUser (fun _ h => of_decide_eq_true h)).1

/-- `error_dead_owner`: a derived that throws, first read after the destruction of its owner. -/
example : (get c 6 (.der 0) { st true false none 0 with ders := fun _ => ⟨.throw "boom", some 0, none, 0, []⟩ }).2.1 =
    .ok 99 :=
  (error_dead_owner c 5 (o := 0) (x := "boom") no no (by decide) (.inl ⟨rfl, rfl⟩) rfl rfl rfl rfl
    (fun _ h => of_decide_eq_true h)).1

/-- The theorems about inert deriveds during another evaluation: derived 1 is being evaluated. -/
example : getM c (updD c 6 [1] []) (.der 0) { st true false (some (.ok 0)) 2 with nd := 2 } =
    (warnS c 0 { st true false (some (.ok 0)) 2 with nd := 2 }, .ok 0, some 1) :=
  inert_sources (stk := [1]) (chk := []) c 5
    (have h := st_inv true false (some (.ok 0)) 2 (by decide)
     ⟨h.sv, h.dv, fun d p hp => by
        refine ⟨?_, (h.dep d p hp).2⟩
        have := (h.dep d p hp).1
        cases hs : p.sig with
        | src i => rfl
        | der m =>
          rw [hs] at this
          exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true this)),
      fun d hd => h.new d (Nat.le_of_succ_le hd)⟩)
    no ⟨rfl, rfl⟩ rfl
    (fun p hp => ⟨0, by have : p = ⟨.src 0, 0⟩ := List.mem_singleton.1 hp; rw [this]⟩)

/-- On the server: a derived that reads itself, in development mode. The read throws. -/
def selfS : List (SOp Nat String) :=
  [.run true (.create (.read (.der 0) (fun r => match r with | .ok v => .ret v | .error x => .throw x))
    (fun d => .read (.der d) (fun _ => .ret 0)))]

example : (stepsS c 5 selfS (init c (fun _ => 0))).log =
    [.create 0 (some 0), .eval 0, .rd (.der 0) (.error "host"), .done 0, .rd (.der 0) (.error "host"),
      .out (.ok 0)] := rfl

/-- The hypotheses of `recompute` for a derived without owner whose source was written, and of
  `unowned_needs`. -/
def ust : St Nat String :=
  { st false false (some (.ok 0)) 2 with ders := fset (init c (fun _ => 5)).ders 0 ⟨readS0, none, some (.ok 0), 1, [⟨.src 0, 0⟩]⟩ }

example : Needs c 5 [] [] 0 ust ust ∧ Open ust 0 ∧ (runD c 5 [] [] 0 ust).res = .ok 5 ∧
    (get c 6 (.der 0) ust).2.1 = .ok 5 :=
  ⟨.inr ⟨rfl, ⟨[], ⟨.src 0, 0⟩, [], _, rfl, .nil _, .inl ⟨0, rfl, rfl⟩, by decide⟩, rfl⟩,
    .inr ⟨⟨.src 0, 0⟩, List.mem_cons_self, by decide⟩, rfl, rfl⟩

/-- The hypothesis `Cl` of `memo`: the events of that read are clean. -/
example : Cl ust (get c 6 (.der 0) ust).1 := by
  refine ⟨[.eval 0, .rd (.src 0) (.ok 5), .done 0, .upd 0 none], rfl, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> trivial

/-- The hypotheses of `on_stack_throws`: derived 0 is being evaluated for the first time. -/
example : Opens [0] [] (st false false none 0) :=
  ⟨by intro d hd; rw [List.mem_singleton.1 hd]; exact ⟨by decide, .inl rfl⟩, by simp⟩

/-- `scan` rejects the logs that the requirement forbids: a nested evaluation of the same derived, and
  a read of a derived, made during its evaluation, that returns a value. -/
example : scan (V := Nat) (X := String) [] none [.eval 0, .eval 0] = none ∧
    scan (V := Nat) (X := String) [] none [.eval 0, .upd 0 none] = none ∧
    scan (V := Nat) (X := String) [] none [.eval 0, .rd (.der 0) (.ok 1)] = none ∧
    scan (V := Nat) (X := String) [] none [.eval 0, .rd (.der 0) (.error "self"), .done 0] = some ([], none) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An effect that creates `const l = $derived(s0)` and reads it. -/
def creates : Prog Nat String := .create readS0 (fun d => .read (.der d) (fun _ => .ret 0))

/-- Without `experimental.async` the effect has no dependencies; with it, it depends on the derived
  (`created_not_dep`, `created_dep_async`). -/
example : (runP c (get c 5) true none creates [] [] (init c (fun _ => 0))).acc = [] ∧
    (runP { c with async := true } (get { c with async := true } 5) true none creates [] []
      (init c (fun _ => 0))).acc = [(.der 0, some 1)] := ⟨rfl, rfl⟩

end SvelteReactivity.Pkg05DerivedEffects03.Ex
