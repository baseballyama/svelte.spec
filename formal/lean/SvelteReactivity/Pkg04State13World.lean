/-
  Annex D.1, package 04-state-13: the global variables with the names of runes (state.rune.outside-svelte, sec-runes-outside-svelte).

  A program is any list of steps: loads of the `svelte` module, assignments to global variables and reads of them by code that is not compiled by Svelte (`World`).

  * `rune_outside`: what a read gives after any list of steps that contains a load in development mode on the client;
  * `rune_outside_iff`: it throws `rune_outside_svelte` exactly if no value, or `undefined`, was assigned last;
  * `rune_not_loaded`: in production mode, on the server or before the load, the variable is an ordinary global variable;
  * `reads_eq`: every read of a program is of this form.
-/
import SvelteReactivity.Pkg04State13

namespace SvelteReactivity.Pkg04State13

variable {V : Type}

/-- The value of the last assignment to `x`; `some none` for an assignment of `undefined`. -/
def lastAssigned (x : String) : List (Step V) → Option (Option V)
  | [] => none
  | .assign y v :: l => match lastAssigned x l with
    | some w => some w
    | none => if y = x then some v else none
  | _ :: l => lastAssigned x l

/-- Whether the steps contain a load in development mode on the client. -/
def loads : List (Step V) → Bool
  | [] => false
  | .load true :: _ => true
  | _ :: l => loads l

theorem loads_iff : ∀ l : List (Step V), loads l = true ↔ Step.load true ∈ l
  | [] => by simp [loads]
  | .load true :: l => by simp [loads]
  | .load false :: l => by simp [loads, loads_iff l]
  | .assign _ _ :: l => by simp [loads, loads_iff l]
  | .read _ :: l => by simp [loads, loads_iff l]

theorem lastAssigned_none (x : String) : ∀ l : List (Step V), lastAssigned x l = none ↔ ∀ v, Step.assign x v ∉ l
  | [] => by simp [lastAssigned]
  | .assign y v :: l => by
    have ih := lastAssigned_none x l
    unfold lastAssigned
    split
    · rename_i w hw
      rw [hw] at ih
      simp only [reduceCtorEq, false_iff, List.mem_cons, not_or] at ih ⊢
      exact fun h => ih (fun v => (h v).2)
    · rename_i hw
      have ih := ih.mp hw
      by_cases hy : y = x
      · subst hy; simp only [ite_true, reduceCtorEq, false_iff]; exact fun h => h v List.mem_cons_self
      · simp only [hy, ite_false, true_iff, List.mem_cons, not_or, Step.assign.injEq, not_and]
        exact fun w => ⟨fun e => absurd e.symm hy, ih w⟩
  | .load _ :: l => by simp [lastAssigned, lastAssigned_none x l]
  | .read _ :: l => by simp [lastAssigned, lastAssigned_none x l]

theorem lookup_define (w : World V) (x y : String) (s : Slot V) : (w.define x s).lookup y = if y = x then some s else w.lookup y := by
  unfold World.define
  rw [List.lookup_cons]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h]

theorem lookup_load (w : World V) (x : String) :
    w.load.lookup x = if x ∈ runeNames then some (.accessor ((w.lookup x).bind Slot.val)) else w.lookup x := by
  have go : ∀ (l : List String) (w : World V), (l.foldl (fun w x => w.define x (.accessor ((w.lookup x).bind Slot.val))) w).lookup x =
      if x ∈ l then some (.accessor ((w.lookup x).bind Slot.val)) else w.lookup x := by
    intro l
    induction l with
    | nil => intro w; simp
    | cons y l ih =>
      intro w
      rw [List.foldl_cons, ih, lookup_define]
      by_cases hxy : x = y
      · subst hxy; simp [Slot.val]
      · simp [hxy]
  exact go runeNames w

theorem lookup_assign (w : World V) (x y : String) (v : Option V) :
    (w.assign x v).lookup y = if y = x then some (match w.lookup x with | some (.accessor _) => .accessor v | _ => .data v) else w.lookup y := lookup_define _ _ _ _

/-- What a read gives for a property. -/
def Slot.got : Slot V → Got V
  | .data v => .value v
  | .accessor (some v) => .value (some v)
  | .accessor none => .runtimeError "rune_outside_svelte"

theorem read_eq (w : World V) (x : String) : w.read x = match w.lookup x with | some s => s.got | none => .referenceError := by
  unfold World.read
  cases w.lookup x with
  | none => rfl
  | some s => cases s with
    | data _ => rfl
    | accessor o => cases o <;> rfl

/-- The property `x` after any list of steps, if it was no property before: an accessor if `x` is a rune name and the module has been loaded in development mode on the client, and a data property if there was only an assignment; its
  value is the one that was assigned last. -/
def slotAfter (x : String) (l : List (Step V)) : Option (Slot V) :=
  if x ∈ runeNames ∧ loads l = true then some (.accessor (lastAssigned x l).join) else (lastAssigned x l).map .data

/-- The same for a property that existed before. -/
def Slot.after (x : String) (l : List (Step V)) (s : Slot V) : Slot V :=
  let v := (lastAssigned x l).getD s.val
  match s with
  | .accessor _ => .accessor v
  | .data _ => if x ∈ runeNames ∧ loads l = true then .accessor v else .data v

theorem lookup_after (x : String) : ∀ (l : List (Step V)) (w : World V), (w.after l).lookup x = match w.lookup x with
    | some s => some (s.after x l)
    | none => slotAfter x l
  | [], w => by
    show w.lookup x = _
    cases w.lookup x with
    | none => simp [slotAfter, lastAssigned, loads]
    | some s => cases s <;> simp [Slot.after, lastAssigned, loads, Slot.val]
  | s :: l, w => by
    have hstep : w.after (s :: l) = (w.step s).after l := rfl
    rw [hstep, lookup_after x l (w.step s)]
    cases s with
    | read y => rfl
    | load on =>
      cases on with
      | false => rfl
      | true =>
        simp only [World.step, ite_true, lookup_load]
        by_cases hx : x ∈ runeNames
        · simp only [hx, ite_true]
          cases w.lookup x with
          | none => cases h : lastAssigned x l <;> simp [slotAfter, Slot.after, lastAssigned, loads, Slot.val, hx, h]
          | some s => cases s <;> simp [Slot.after, lastAssigned, loads, Slot.val, hx]
        · simp only [hx, ite_false]
          cases w.lookup x with
          | none => simp [slotAfter, lastAssigned, hx]
          | some s => cases s <;> simp [Slot.after, lastAssigned, Slot.val, hx]
    | assign y v =>
      simp only [World.step, lookup_assign]
      by_cases hy : x = y
      · subst hy
        simp only [ite_true]
        cases w.lookup x with
        | none => cases h : lastAssigned x l <;> simp [slotAfter, Slot.after, lastAssigned, loads, Slot.val, h] <;> split <;> rfl
        | some s => cases s <;> cases h : lastAssigned x l <;> simp [Slot.after, lastAssigned, loads, Slot.val, h]
      · simp only [hy, ite_false]
        cases w.lookup x with
        | none => cases h : lastAssigned x l <;> simp [slotAfter, lastAssigned, loads, h, Ne.symm hy]
        | some s => cases s <;> cases h : lastAssigned x l <;> simp [Slot.after, lastAssigned, loads, Slot.val, h, Ne.symm hy]

/-- After any list of steps, a read gives what the property of `lookup_after` gives, and a `ReferenceError` if there is none. -/
theorem read_after (x : String) (l : List (Step V)) (w : World V) : (w.after l).read x =
    match (match w.lookup x with | some s => some (s.after x l) | none => slotAfter x l) with
    | some s => s.got
    | none => .referenceError := by rw [read_eq, lookup_after]

/-- **Runes outside Svelte code** (state.rune.outside-svelte). Code that is not compiled by Svelte reads one of the global variables `$state`, `$derived`, `$effect`, `$inspect`, `$props` and `$bindable`, after any list of steps, in any order, that contains a load of the `svelte` module in
  development mode on the client, and starting from a global object without that property. The read gives the value that was assigned last, before or after the load; without an assignment, and if `undefined` was assigned last, it throws the runtime error `rune_outside_svelte`. -/
theorem rune_outside {w : World V} {x : String} (hx : x ∈ ["$state", "$derived", "$effect", "$inspect", "$props", "$bindable"]) (hw : w.lookup x = none) {l : List (Step V)} (hl : Step.load true ∈ l) :
    (w.after l).read x = match lastAssigned x l with | some (some v) => .value (some v) | _ => .runtimeError "rune_outside_svelte" := by
  have hx : x ∈ runeNames := hx
  rw [read_after, hw]
  simp only [slotAfter, hx, (loads_iff l).mpr hl, and_self, ite_true]
  rcases lastAssigned x l with _ | _ | v <;> rfl

/-- **It throws exactly if no value was assigned, or `undefined` was assigned last** (state.rune.outside-svelte). -/
theorem rune_outside_iff {w : World V} {x : String} (hx : x ∈ ["$state", "$derived", "$effect", "$inspect", "$props", "$bindable"]) (hw : w.lookup x = none) {l : List (Step V)} (hl : Step.load true ∈ l) :
    (w.after l).read x = .runtimeError "rune_outside_svelte" ↔ (∀ v, Step.assign x v ∉ l) ∨ lastAssigned x l = some none := by
  rw [rune_outside hx hw hl, ← lastAssigned_none]
  rcases lastAssigned x l with _ | _ | v <;> simp

/-- No other global variable gets an accessor, and in production mode, on the server or before the load, none does: the read is the one of an undeclared variable (state.rune.outside-svelte, its NOTE), until a value, `undefined` included, is assigned. -/
theorem rune_not_loaded {w : World V} {x : String} (hw : w.lookup x = none) {l : List (Step V)} (hl : x ∉ runeNames ∨ Step.load true ∉ l) :
    (w.after l).read x = match lastAssigned x l with | some v => .value v | none => .referenceError := by
  have h : ¬ (x ∈ runeNames ∧ loads l = true) := by
    rintro ⟨h1, h2⟩
    exact hl.elim (fun h => h h1) (fun h => h ((loads_iff l).mp h2))
  rw [read_after, hw]
  simp only [slotAfter, h, ite_false]
  cases lastAssigned x l <;> rfl

/-- The reads of a program: each is a read after the steps before it. -/
theorem reads_eq : ∀ (l r : List (Step V)) (w : World V) (x : String), w.reads (l ++ .read x :: r) = w.reads l ++ (w.after l).read x :: (w.after l).reads r
  | [], _, _, _ => rfl
  | .read y :: l, r, w, x => by
    show w.read y :: w.reads (l ++ .read x :: r) = _
    rw [reads_eq l r w x]; rfl
  | .load on :: l, r, w, x => reads_eq l r (w.step (.load on)) x
  | .assign y v :: l, r, w, x => reads_eq l r (w.step (.assign y v)) x

end SvelteReactivity.Pkg04State13
