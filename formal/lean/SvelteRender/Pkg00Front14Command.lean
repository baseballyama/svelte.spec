/-
  Annex D.6 (SvelteRender), package 00-front-14: the subcommand `svelte-module` of `svelte-model`
  (sec-annex-d-core-executable): the compilation of the Svelte modules of a program and its run
  (conformance.compiler.module).

  Input: one object, or an array of objects, `{"files": [{"name", "stms", "span", "side"}], "compileOptions",
  "filtered", "ops"}`. `stms` are the items of the module as they are written, with TypeScript syntax or without
  (`TStm`); an operation is `{"expr": Ts}`, an expression statement in the scope of the first file, `"flush"`,
  or `{"load": name}`, a dynamic import. The first file is the entry.

  Output: `{"unerasable": file}`, `{"rejected": file, "codes": [{"code", "span"}]}`, `{"outside": file}` (a module that
  is accepted and has a construct outside the fragment, or a name that is not bound in it), or
  `{"steps", "keys", "exports"}` as the subcommand `component-modules`: the run that the theorems are about.
  With `"check": true` only the acceptance is computed: `{"accepted": [files]}` instead of a run.

  `linked` evaluates the static hypotheses of the theorems on a program: every name is bound, no module exports a
  name twice or a derived, and a derived reads only deriveds declared before it (`linked_unique`, `linked_decl`,
  `linked_set`, `linked_derived`). The command does not evaluate the hypothesis on the values, `fine`: for a program
  that adds or reads a property where the machine has not the result of ECMA-262 (`undefined + 1`, `'abc'.length`),
  the output is not that of the program.
-/
import SvelteRender.Pkg00Front14Theorems
import SvelteRender.Pkg01SourceText05Command
import SvelteStatic.UnifiedCommand

namespace SvelteRender.Pkg00Front14

open SvelteCore (Span JsLiteral Ident VarKind)
open SvelteStatic.Es (Es)
open SvelteStatic (OptValue)
open SvelteStatic.Pkg03Scoping09 (Ts)
open SvelteStatic.Pkg00Front14 (Stm Source TStm TSource Outcome)
open SvelteRender.Pkg15Components03 (RP)
open SvelteRender.Pkg01SourceText05

/-! ## The hypotheses of the theorems -/

/-- The names of an expression are in `ok`. -/
def boundE (ok : String → Bool) : Expr → Bool
  | .var x => ok x
  | .mem e _ => boundE ok e
  | .add a b | .eq a b => boundE ok a && boundE ok b
  | _ => true

mutual
/-- The names of a value are in `ok`. -/
def boundI (ok : String → Bool) : Init → Bool
  | .e x => boundE ok x
  | .obj ps => boundL ok ps
/-- The names of the values of the properties are in `ok`. -/
def boundL (ok : String → Bool) : List (String × Init) → Bool
  | [] => true
  | (_, x) :: ps => boundI ok x && boundL ok ps
end

/-- The names of a statement of a function are in `ok`; `assign` tells which names may be assigned. -/
def boundA (ok assign : String → Bool) : Act → Bool
  | .log e => boundE ok e
  | .set x v => assign x && boundI ok v
  | .setMem o _ v => boundE ok o && boundI ok v

/-- The names of a statement are in `ok`. -/
def boundS (ok assign : String → Bool) : Stmt → Bool
  | .act a => boundA ok assign a
  | .call dst f args => (match dst with | some x => assign x | none => true) && boundE ok f && args.all (boundI ok)

/-- The names of an expression. -/
def namesE : Expr → List String
  | .var x => [x]
  | .mem e _ => namesE e
  | .add a b | .eq a b => namesE a ++ namesE b
  | _ => []

/-- The statement at the position `k` of the module `m` meets the hypotheses. -/
def linkedItem (P : Program) (m : Nat) (k : Nat) (it : Item) : Bool :=
  let ok := fun x => (modBnd P m x).isSome
  let assign := fun x => match locate x (P.items m) 0 with
    | some (_, .var false r) => decide (r ≠ .derived)
    | _ => false
  match it with
  | .decl _ r _ v _ => boundI ok v && (decide (r ≠ .derived) || match v with
    | .e e => (namesE e).all fun x => match locate x (P.items m) 0 with
      | some (j, .var _ .derived) => decide (j < k)
      | _ => true
    | _ => false)
  | .func _ ps body ret _ => body.all (boundA (fun x => ps.contains x || ok x) assign) &&
      boundE (fun x => ps.contains x || ok x) ret
  | .exportDefault v => boundI ok v
  | .stmt s => boundS ok assign s
  | .effect e => boundE ok e
  | _ => true

/-- Whether a binding is no derived. -/
def plainBnd (P : Program) : Bnd → Bool
  | .var (.mod m) x => match locate x (P.items m) 0 with
    | some (_, .var _ .derived) => false
    | _ => true
  | .var (.inst _) _ => false
  | _ => true

/-- Whether an export entry does not export a derived by itself (derived_invalid_export). -/
def plainEntry (P : Program) : Entry → Bool
  | .bnd _ b => plainBnd P b
  | _ => true

/-- The program meets the hypotheses: its names are bound, and no module exports a name twice or a derived. -/
def linked (P : Program) : Bool :=
  (List.range P.mods.length).all fun m => (decide (ownNames P m).Nodup && (record P m).all (plainEntry P)) &&
    (P.items m).zipIdx.all fun x => linkedItem P m x.2 x.1

section
variable {P : Program}

theorem linked_item (h : linked P = true) {m k : Nat} {it : Item} (hi : (P.items m)[k]? = some it) :
    linkedItem P m k it = true := by
  have hm : m < P.mods.length := Nat.lt_of_not_le fun hle => by
    simp [Program.items, List.getElem?_eq_none hle] at hi
  have := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  rw [Bool.and_eq_true] at this
  refine List.all_eq_true.mp this.2 (it, k) ?_
  rw [List.mem_zipIdx_iff_getElem?]; exact hi

/-- No module of a linked program exports a name twice (ECMA-262 16.2.1.1). -/
theorem linked_unique (h : linked P = true) (hc : ∀ m, P.comp m = none) : P.Unique := by
  intro m
  by_cases hm : m < P.mods.length
  · have := List.all_eq_true.mp h m (List.mem_range.mpr hm)
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  · have h1 : P.items m = [] := by simp [Program.items, List.getElem?_eq_none (Nat.le_of_not_lt hm)]
    unfold ownNames
    rw [h1, hc m]; simp

theorem boundE_spec {R : Run} {s : Scope} : ∀ {e : Expr}, boundE (fun x => (R.bnd s x).isSome) e = true →
    Bound R s [] e
  | .var x, h => .inr h
  | .mem e _, h => boundE_spec (e := e) h
  | .add a b, h | .eq a b, h => by
    simp only [boundE, Bool.and_eq_true] at h
    exact ⟨boundE_spec h.1, boundE_spec h.2⟩
  | .undef, _ | .bool _, _ | .int _, _ | .str _, _ => trivial

mutual
theorem boundI_spec {R : Run} {s : Scope} : ∀ {i : Init}, boundI (fun x => (R.bnd s x).isSome) i = true →
    BoundI R s [] i
  | .e x, h => by unfold boundI at h; unfold BoundI; exact boundE_spec h
  | .obj ps, h => by unfold boundI at h; unfold BoundI; exact boundL_spec h
theorem boundL_spec {R : Run} {s : Scope} : ∀ {ps : List (String × Init)},
    boundL (fun x => (R.bnd s x).isSome) ps = true → BoundL R s [] ps
  | [], _ => by unfold BoundL; trivial
  | (_, x) :: ps, h => by
    unfold boundL at h; rw [Bool.and_eq_true] at h
    unfold BoundL; exact ⟨boundI_spec h.1, boundL_spec h.2⟩
end

/-- The hypothesis `BoundDecl` of `declared_value` holds for every statement of a linked program. -/
theorem linked_decl {R : Run} (h : linked R.p = true) {m k : Nat} {it : Item}
    (hi : (R.items (.mod m))[k]? = some it) : BoundDecl R (.mod m) it := by
  have := linked_item h (m := m) hi
  cases it with
  | decl c r x v ex =>
    unfold linkedItem at this
    dsimp only at this
    rw [Bool.and_eq_true] at this
    exact boundI_spec (R := R) (s := .mod m) this.1
  | _ => trivial

/-- The hypothesis `BoundSet` of `assigned_value` holds for every statement of a linked program. -/
theorem linked_set {R : Run} (h : linked R.p = true) {m k : Nat} {st : Stmt}
    (hi : (R.items (.mod m))[k]? = some (.stmt st)) : BoundSet R (.mod m) st := by
  have := linked_item h (m := m) hi
  cases st with
  | act a => cases a with
    | set x v =>
      unfold linkedItem at this
      dsimp only at this
      have h2 := this
      simp only [boundS, boundA, Bool.and_eq_true] at h2
      exact boundI_spec (R := R) (s := .mod m) h2.2
    | _ => trivial
  | call => trivial

/-! ### The deriveds that a derived reads -/

theorem linked_record (h : linked P = true) (hc : ∀ m, P.comp m = none) (m : Nat) :
    ∀ e ∈ record P m, plainEntry P e = true := by
  by_cases hm : m < P.mods.length
  · have := List.all_eq_true.mp h m (List.mem_range.mpr hm)
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    exact List.all_eq_true.mp this.1.2
  · have h1 : P.items m = [] := by simp [Program.items, List.getElem?_eq_none (Nat.le_of_not_lt hm)]
    unfold record
    rw [h1, hc m]; simp

theorem direct_mem {x : String} {b : Bnd} : ∀ {l : List Entry}, direct x l = some (.inl b) →
    ∃ n, .bnd n b ∈ l
  | [], h => by cases h
  | .bnd n b' :: es, h => by
    unfold direct at h
    split at h
    · cases h; exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨n', h'⟩ := direct_mem h; exact ⟨n', List.mem_cons_of_mem _ h'⟩
  | .ind n m i :: es, h => by
    unfold direct at h
    split at h
    · cases h
    · obtain ⟨n', h'⟩ := direct_mem h; exact ⟨n', List.mem_cons_of_mem _ h'⟩
  | .star _ :: es, h => by
    unfold direct at h
    obtain ⟨n', h'⟩ := direct_mem h; exact ⟨n', List.mem_cons_of_mem _ h'⟩

theorem joinStar_found {r s : Res} {b : Bnd} (h : joinStar r s = .found b) : r = .found b ∨ s = .found b := by
  unfold joinStar at h
  split at h
  · cases h
  · exact .inl h
  · exact .inr h
  · cases h
  · split at h
    · exact .inl h
    · cases h

theorem foldl_found {b : Bnd} : ∀ {l : List Res} {r : Res}, l.foldl joinStar r = .found b →
    r = .found b ∨ .found b ∈ l
  | [], _, h => .inl h
  | s :: l, r, h => by
    rcases foldl_found (l := l) h with h | h
    · rcases joinStar_found h with h | h
      · exact .inl h
      · exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

/-- No export of a linked program resolves to a derived (derived_invalid_export), through any re-exports. -/
theorem linked_resolve (h : linked P = true) (hc : ∀ m, P.comp m = none) : ∀ (n m : Nat) (x : String) (b : Bnd),
    resolve P n m x = .found b → plainBnd P b = true
  | 0, _, _, _, hr => by cases hr
  | n + 1, m, x, b, hr => by
    unfold resolve at hr
    split at hr
    · rename_i hd
      cases hr
      obtain ⟨n', hm⟩ := direct_mem hd
      exact linked_record h hc m _ hm
    · exact linked_resolve h hc n _ _ b hr
    · split at hr
      · cases hr
      · rcases foldl_found hr with hr | hr
        · cases hr
        · obtain ⟨m', _, hm⟩ := List.mem_map.mp hr
          exact linked_resolve h hc n m' x b hm

theorem read_plain {R : Run} {b : Bnd} (h : plainBnd R.p b = true) (o : SvelteReactivity.Sig → Val) (u : Nat → Val)
    (d : Nat) : .der d ∉ (R.read b).reads o u := by
  cases b with
  | comp | ns => simp [Run.read, RP.reads]
  | var s x =>
    cases s with
    | inst i => cases h
    | mod m =>
      simp only [plainBnd] at h
      unfold Run.read
      dsimp only
      change .der d ∉ RP.reads o u (match locate x (R.p.items m) 0 with
        | some (_, .fn) => .pure (.fn (.mod m) x)
        | some (k, .var _ .derived) => .read (.der (R.der (.mod m) k)) .pure
        | some (k, .var _ .none) => .plain (R.cell (.mod m) k) .pure
        | some (k, .var _ _) => .read (.src (R.cell (.mod m) k)) .pure
        | none => .pure .undef)
      split at h
      · cases h
      · rename_i hn
        split <;> simp_all [RP.reads]

/-- The deriveds that an expression of a module reads are deriveds of this module that it names. -/
theorem linked_reads {R : Run} (h : linked R.p = true) (hc : ∀ m, R.p.comp m = none) {m k : Nat}
    (o : SvelteReactivity.Sig → Val) (u : Nat → Val) {d : Nat} : ∀ {e : Expr},
    ((namesE e).all fun x => match locate x (R.p.items m) 0 with
      | some (j, .var _ .derived) => decide (j < k)
      | _ => true) = true →
    .der d ∈ (R.evalE (.mod m) [] e).reads o u → d < R.der (.mod m) k
  | .undef, _, hr | .bool _, _, hr | .int _, _, hr | .str _, _, hr => by simp [Run.evalE, RP.reads] at hr
  | .var x, hn, hr => by
    simp only [namesE, List.all_cons, List.all_nil, Bool.and_true] at hn
    unfold Run.evalE at hr
    simp only [List.lookup] at hr
    split at hr
    · rename_i b hb
      have hb : modBnd R.p m x = some b := hb
      unfold modBnd at hb
      split at hb
      · rename_i p hl
        cases hb
        have hl' : locate x (R.items (.mod m)) 0 = some p := hl
        unfold Run.read at hr
        dsimp only at hr
        rw [hl'] at hr
        rw [hl] at hn
        obtain ⟨j, dk⟩ := p
        cases dk with
        | fn => simp [RP.reads] at hr
        | var c r =>
          cases r <;> simp [RP.reads] at hr
          subst hr
          have hj : j < k := by simpa using hn
          exact Nat.add_lt_add_left hj _
      · split at hb
        · split at hb
          · rename_i hr'
            cases hb
            exact absurd hr (read_plain (linked_resolve h hc _ _ _ _ hr') o u d)
          · cases hb
        · cases hb; simp [Run.read, RP.reads] at hr
        · cases hb
    · simp [RP.reads] at hr
  | .mem e p, hn, hr => by
    unfold Run.evalE at hr
    rw [reads_bind, List.mem_append] at hr
    rcases hr with hr | hr
    · exact linked_reads h hc o u (e := e) hn hr
    · exfalso
      revert hr
      generalize RP.run o u _ = v
      intro hr
      cases v with
      | obj | undef | bool | int | str | fn | comp => simp [Run.readMem, RP.reads] at hr
      | prx id ps =>
        unfold Run.readMem at hr
        dsimp only at hr
        split at hr <;> simp [RP.reads] at hr
      | ns m' =>
        unfold Run.readMem at hr
        dsimp only at hr
        split at hr
        · rename_i b hb
          unfold nsBnd at hb
          split at hb
          · split at hb
            · rename_i hr'
              cases hb
              exact read_plain (linked_resolve h hc _ _ _ _ hr') o u d hr
            · cases hb
          · cases hb
        · simp [RP.reads] at hr
      | exp i =>
        have hi : R.exportBnd i p = none := by
          unfold Run.exportBnd instanceExports Program.instItems
          rw [hc]; rfl
        unfold Run.readMem at hr
        dsimp only at hr
        rw [hi] at hr
        simp [RP.reads] at hr
  | .add a b, hn, hr | .eq a b, hn, hr => by
    rw [namesE, List.all_append, Bool.and_eq_true] at hn
    unfold Run.evalE at hr
    rw [reads_bind, reads_bind, List.mem_append, List.mem_append] at hr
    rcases hr with hr | hr | hr
    · exact linked_reads h hc o u (e := a) hn.1 hr
    · exact linked_reads h hc o u (e := b) hn.2 hr
    · simp [RP.reads] at hr

/-- **The hypothesis `hd` of `derived_value` holds for every derived of a linked program**: the check of the
    command, on the names, says that every derived that a derived reads, whatever the values are, is declared
    before it. -/
theorem linked_derived {R : Run} (h : linked R.p = true) (hc : ∀ m, R.p.comp m = none) {m k : Nat} {c ex : Bool}
    {x : String} {e : Expr} (hi : (R.items (.mod m))[k]? = some (.decl c .derived x (.e e) ex))
    (o : SvelteReactivity.Sig → Val) (u : Nat → Val) {d : Nat}
    (hr : .der d ∈ (R.evalE (.mod m) [] e).reads o u) : d < R.der (.mod m) k := by
  have := linked_item h (m := m) hi
  unfold linkedItem at this
  dsimp only at this
  rw [Bool.and_eq_true] at this
  exact linked_reads h hc o u (by simpa using this.2) hr

theorem programOf_comp (items : List (List Item)) (m : Nat) : (programOf items).comp m = none := by
  unfold programOf Program.comp
  dsimp only
  rw [List.getElem?_map]
  cases items[m]? <;> rfl

/-- **The deriveds of a compiled program** (conformance.compiler.module, sec-derived): in every state of a program that
    the command runs, a variable declared with `$derived(a)` or `$derived.by(() => a)` has the value that `a` has
    in this state. No hypothesis about the order of the deriveds is left. -/
theorem compiled_derived {items : List (List Item)} (h : linked (programOf items) = true) {k : VarKind} {ex : Bool}
    {x : String} {xs sp : Span} {i : List Es} {it : Item} {m n : Nat} {a : Es} {v : Val}
    (hl : lowerDeclarator k ex (.declarator (.ident x xs) i sp) = some it) (hi : Creates i .derived (some a))
    (hn : ((programOf items).items m)[n]? = some it)
    (hx : locate x ((programOf items).items m) 0 = some (n, .var (k == .const_) .derived)) (w : World)
    (hv : Evals ⟨programOf items, []⟩ w (.mod m) [] a v) : cur ⟨programOf items, []⟩ w (.var (.mod m) x) = v := by
  refine derived_value hl hi hn hx (fun y hy d hd => ?_) hv
  obtain ⟨r, e, v', h1, rfl, _, h3⟩ := lowerDeclarator_creates hl
  have := (initOf_iff.mpr hi).symm.trans (initOf_iff.mpr h1)
  cases this
  obtain ⟨y', h4, rfl⟩ := by simpa using h3 a rfl
  rw [hy] at h4; cases h4
  exact linked_derived h (programOf_comp items) hn _ _ hd

end

/-! ## The command -/

namespace Cmd

open Lean

/-- A file of the input. -/
structure File where
  name : String
  stms : List TStm
  span : Span
deriving FromJson

/-- The input. -/
structure Input where
  files : List File
  filtered : List String := []
  check : Bool := false

/-- An operation: an expression statement in the scope of the entry, a flush, or a dynamic import. -/
def opOf (P : Program) (names : List String) (j : Json) : Except String Op := do
  match j with
  | .str "flush" => return .flush
  | _ => match j.getObjVal? "expr" with
    | .ok t =>
      let t : Ts ← fromJson? t
      match lowerExpr (SvelteStatic.Pkg03Scoping09.erase t) with
      | some s =>
        if linkedItem P 0 0 (.stmt s) then return .stmt (.mod 0) s
        throw "an operation with a name that the entry does not have"
      | none => throw "an operation outside the fragment"
    | .error _ =>
      let n : String ← fromJson? (← j.getObjVal? "load")
      match names.idxOf? n with
      | some m => return .load m
      | none => throw s!"no file {n}"

/-- The module of a file, with its side table. -/
def sourceOf (j : Json) : Except String (String × TSource) := do
  let f : File ← fromJson? j
  let side ← match j.getObjVal? "side" with
    | .ok Json.null | .error _ => pure {}
    | .ok v => SvelteStatic.Unified.SideTable.ofJson v
  return (f.name, ⟨f.stms, f.span, side⟩)

/-- The first file that is not accepted, or none: the acceptance of the files without their translation. -/
def acceptance (co : OptValue) (f : List String) (files : List (String × TSource)) : Json :=
  match files.find? (fun x => match x.2.compile co f with | some (_, .accepted _ _) => false | _ => true) with
  | none => Json.mkObj [("accepted", toJson (files.map (·.1)))]
  | some (n, t) => match t.compile co f with
    | some (_, .rejected codes) => Json.mkObj [("rejected", toJson n), ("codes", codesJson codes)]
    | _ => Json.mkObj [("unerasable", toJson n)]
where
  /-- The codes with their spans. -/
  codesJson (codes : List (String × Option Span)) : Json :=
    toJson (codes.map fun c => Json.mkObj [("code", toJson c.1), ("span", toJson c.2)])

/-- Compile and run one program. -/
def runOne (j : Json) : Except String Json := do
  let files ← (← (← j.getObjVal? "files").getArr?).toList.mapM sourceOf
  let co : OptValue ← match j.getObjVal? "compileOptions" with
    | .ok v => fromJson? v
    | .error _ => pure (.object [])
  let filtered : List String ← match j.getObjVal? "filtered" with
    | .ok v => fromJson? v
    | .error _ => pure []
  let acc := acceptance co filtered files
  match j.getObjVal? "check" with
  | .ok (.bool true) => return acc
  | _ => match compileProgram co filtered files with
    | .unerasable _ | .rejected _ _ => return acc
    | .outside n => return Json.mkObj [("outside", toJson n)]
    | .program items =>
      let P := programOf items
      if !linked P then return Json.mkObj [("outside", toJson "a name")]
      let R : Run := ⟨P, []⟩
      let ops ← match j.getObjVal? "ops" with
        | .ok v => (← v.getArr?).toList.mapM (opOf P (files.map (·.1)))
        | .error _ => pure []
      return Pkg01SourceText05.Cmd.output R (Pkg01SourceText05.Cmd.worlds R (start R 0) ops)

/-- The subcommand `svelte-module` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "svelte-module"
  summary := "the compilation of the Svelte modules of a program from their syntax trees, with TypeScript " ++
    "syntax or without, and its run (input: {files, compileOptions, filtered, ops, check} or an array)"
  run := fun j => match j with
    | .arr xs => return .arr (← xs.mapM runOne)
    | _ => runOne j

end Cmd

end SvelteRender.Pkg00Front14
