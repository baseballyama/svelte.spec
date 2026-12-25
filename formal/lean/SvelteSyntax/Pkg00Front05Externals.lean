/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: the external nonterminals `@Expression`,
  `@EachBlockExpression`, `@Pattern` and `@Program` as algorithms over the ECMAScript parser
  (sec-external-nonterminals).

  `ecmaExt` is the recognizer that the command `ecma-note` runs: every external nonterminal of ECMAScript is computed by
  the steps of its clause, from the parser for the *Module* goal symbol only.
-/
import SvelteSyntax.Pkg00Front05Binding
import SvelteSyntax.Pkg09ControlFlow01Total

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg10TemplateTags01 (Parser tagExt tagExt_spec WordAt)
open SvelteSyntax.Pkg10TemplateTags02 (tag_answers tag_unicode part_none reserved_at_word)

variable {S T : Array Nat} {X Y : Ext} {A : Automaton} {i j k q e f r n p : Nat} {m E : Node} {ms : List Node}

/-! ## @Expression -/

/-- **ExternalExpression(S, i)** (sec-externalexpression). -/
def externalExpression (A : Automaton) (S : Array Nat) (i : Nat) : Option Nat :=
  match parse A S i with
  | .parsed _ f _ => some f
  | .failed _ => none

theorem externalExpression_iff (hi : i ≤ S.size) : externalExpression A S i = some f ↔ ∃ m r, Parsed A S i m f r := by
  unfold externalExpression
  cases h : parse A S i with
  | parsed m f' r =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨m, r, (parse_iff hi).mp h⟩
    · rintro ⟨m', r', h'⟩; rw [(parse_iff hi).mpr h'] at h; cases h; rfl
  | failed p =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨m', r', h'⟩; rw [(parse_iff hi).mpr h'] at h; cases h

/-! ## @EachBlockExpression -/

/-- `T[k, k + 2)` is "as". -/
def AsAt (T : Array Nat) (k : Nat) : Prop := T[k]? = some 97 ∧ T[k + 1]? = some 115

instance : Decidable (AsAt T k) := inferInstanceAs (Decidable (_ ∧ _))

/-- The scan back of steps 2c and 5b (sec-externaleachblockexpression): the last "as" at or before `k`. -/
def asBefore (T : Array Nat) : Nat → Option Nat
  | 0 => if AsAt T 0 then some 0 else none
  | k + 1 => if AsAt T (k + 1) then some (k + 1) else asBefore T k

/-- `k` is the last position of "as" at or before `n`. -/
def LastAs (T : Array Nat) (n k : Nat) : Prop := AsAt T k ∧ k ≤ n ∧ ∀ l, k < l → l ≤ n → ¬ AsAt T l

theorem asBefore_iff : asBefore T n = some k ↔ LastAs T n k := by
  induction n with
  | zero =>
    unfold asBefore LastAs
    split
    · rename_i h
      simp only [Option.some.injEq]
      exact ⟨by rintro rfl; exact ⟨h, Nat.le_refl _, fun l h1 h2 => by omega⟩, fun h => by omega⟩
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2, -⟩; obtain rfl : k = 0 := by omega
      exact h h1
  | succ n ih =>
    unfold asBefore
    split
    · rename_i h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨h, Nat.le_refl _, fun l h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le h2 with h' | h'
        · exact absurd h (h3 _ h' (Nat.le_refl _))
        · exact h'.symm
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by omega, fun l h4 h5 => ?_⟩
        rcases Nat.lt_or_eq_of_le h5 with h' | rfl
        · exact h3 l h4 (by omega)
        · exact h
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le h2 with h' | rfl
        · exact ⟨h1, by omega, fun l h4 h5 => h3 l h4 (by omega)⟩
        · exact absurd h1 h

theorem LastAs.unique {k' : Nat} (h : LastAs T n k) (h' : LastAs T n k') : k = k' := by
  have h1 := asBefore_iff.mpr h
  rw [asBefore_iff.mpr h'] at h1; exact (Option.some.inj h1).symm

/-- Steps 1 and 2 (sec-externaleachblockexpression), for the text `T`: parse an expression, and where that fails, hide
    the text from the last "as" before the failure on. -/
def eachParse (A : Automaton) (S : Array Nat) (i : Nat) : Nat → Array Nat → Option (Node × Nat)
  | 0, _ => none
  | n + 1, T => match parse A T i with
    | .parsed m f _ => some (m, f)
    | .failed p => match asBefore T (p - 2) with
      | some k => if i < k then eachParse A S i n (S.extract 0 k) else none
      | none => none

/-- An expression is read at `i` in `T`, or in the prefix of `S` before the last "as" at which reading `T` fails. -/
inductive EachParsed (A : Automaton) (S : Array Nat) (i : Nat) : Array Nat → Node → Nat → Prop
  | parsed {T : Array Nat} {m : Node} {f r : Nat} : Parsed A T i m f r → EachParsed A S i T m f
  | hidden {T : Array Nat} {m : Node} {f p k : Nat} : parse A T i = .failed p → LastAs T (p - 2) k → i < k →
      EachParsed A S i (S.extract 0 k) m f → EachParsed A S i T m f

theorem eachParse_iff : ∀ (n : Nat) (T : Array Nat), T.size < n → i ≤ T.size → T.size ≤ S.size →
    (eachParse A S i n T = some (m, f) ↔ EachParsed A S i T m f) := by
  intro n
  induction n with
  | zero => intro T h; omega
  | succ n ih =>
    intro T hn hi hS
    unfold eachParse
    cases hp : parse A T i with
    | parsed m' f' r =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact .parsed ((parse_iff hi).mp hp)
      · intro h
        cases h with
        | parsed h => rw [(parse_iff hi).mpr h] at hp; cases hp; exact ⟨rfl, rfl⟩
        | hidden h => rw [h] at hp; cases hp
    | failed p =>
      have no : ∀ {r}, ¬ Parsed A T i m f r := fun h => by rw [(parse_iff hi).mpr h] at hp; cases hp
      simp only
      cases ha : asBefore T (p - 2) with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro h
        cases h with
        | parsed h => exact no h
        | hidden h h' => rw [h] at hp; cases hp; rw [asBefore_iff.mpr h'] at ha; cases ha
      | some k =>
        have hk := asBefore_iff.mp ha
        have hlt := lt_of_get hk.1.1
        simp only
        split
        · rename_i hik
          have hsz : (S.extract 0 k).size = k := by simp; omega
          rw [ih _ (by omega) (by omega) (by omega)]
          constructor
          · exact .hidden hp hk hik
          · intro h
            cases h with
            | parsed h => exact absurd h no
            | hidden h h' _ h'' => rw [h] at hp; cases hp; cases hk.unique h'; exact h''
        · rename_i hik
          simp only [reduceCtorEq, false_iff]
          intro h
          cases h with
          | parsed h => exact no h
          | hidden h h' h'' => rw [h] at hp; cases hp; cases hk.unique h'; exact hik h''

/-- "parentheses removed": the expression in the parentheses. -/
def strip' : Node → Node
  | .mk .paren _ _ [m] => strip' m
  | m => m

/-- Step 4 (sec-externaleachblockexpression): the expression without the parentheses around it, and of a
    sequence expression the first operand, without the parentheses around it. -/
def firstOperand (m : Node) : Node :=
  match strip' m with
  | .mk .sequence _ _ (m :: _) => strip' m
  | m => m

mutual
/-- Step 5 (sec-externaleachblockexpression): the start of the type of the outermost `as` expression in pre-order that
    ends at `e`, and the expression with that `as` expression replaced by its operand. -/
def dropAs (e : Nat) : Node → Option (Nat × Node)
  | .mk (.asType k) a b (m :: ms) =>
    if b = e then some (k, m) else (dropAsList e (m :: ms)).map fun p => (p.1, .mk (.asType k) a b p.2)
  | .mk s a b ms => (dropAsList e ms).map fun p => (p.1, .mk s a b p.2)
def dropAsList (e : Nat) : List Node → Option (Nat × List Node)
  | [] => none
  | m :: ms => match dropAs e m with
    | some (k, m') => some (k, m' :: ms)
    | none => (dropAsList e ms).map fun p => (p.1, m :: p.2)
end

/-- The node is an `as` expression that ends at `e`. -/
def IsAs (e : Nat) (n : Node) : Prop := (∃ k, n.shape = .asType k) ∧ n.stop = e ∧ n.parts ≠ []

/-- An `as` expression that ends at `e` is in the expression. -/
inductive HasAs (e : Nat) : Node → Prop
  | here {n : Node} : IsAs e n → HasAs e n
  | inside {n x : Node} : x ∈ n.parts → HasAs e x → HasAs e n

/-- The outermost `as` expression that ends at `e`, in pre-order, has a type that begins at `k`; replaced by its operand, it
    leaves the last argument. -/
inductive DropAs (e : Nat) : Node → Nat → Node → Prop
  | here {a k : Nat} {m : Node} {ms : List Node} : DropAs e (.mk (.asType k) a e (m :: ms)) k m
  | inside {s : Shape} {a b k : Nat} {pre post : List Node} {n n' : Node} : ¬ IsAs e (.mk s a b (pre ++ n :: post)) →
      (∀ x ∈ pre, ¬ HasAs e x) → DropAs e n k n' → DropAs e (.mk s a b (pre ++ n :: post)) k (.mk s a b (pre ++ n' :: post))

theorem DropAs.has {n' : Node} (h : DropAs e m k n') : HasAs e m := by
  induction h with
  | here => exact .here ⟨⟨_, rfl⟩, rfl, by simp [Node.parts]⟩
  | inside _ _ _ ih => exact .inside (by simp [Node.parts]) ih

theorem dropAs_other {s : Shape} {a b : Nat} {ms : List Node} (h : ¬ IsAs e (.mk s a b ms)) :
    dropAs e (.mk s a b ms) = (dropAsList e ms).map fun p => (p.1, .mk s a b p.2) := by
  cases s with
  | asType k =>
    cases ms with
    | nil => unfold dropAs; rfl
    | cons m ms =>
      unfold dropAs
      rw [ite_eq_right]
      rintro rfl; exact h ⟨⟨_, rfl⟩, rfl, by simp [Node.parts]⟩
  | _ => unfold dropAs; rfl

mutual
theorem dropAs_sound (e : Nat) : ∀ (m : Node), (∀ k m', dropAs e m = some (k, m') → DropAs e m k m') ∧
    (dropAs e m = none → ¬ HasAs e m)
  | .mk s a b ms => by
    have ih := dropAsList_sound e ms
    by_cases h : IsAs e (.mk s a b ms)
    · obtain ⟨⟨k, h1⟩, h2, h3⟩ := h
      simp only [Node.shape, Node.stop, Node.parts] at h1 h2 h3
      subst h1 h2
      cases ms with
      | nil => exact absurd rfl h3
      | cons m ms =>
        have : dropAs b (.mk (.asType k) a b (m :: ms)) = some (k, m) := by unfold dropAs; simp
        rw [this]
        exact ⟨by rintro _ _ ⟨⟩; exact .here, by simp⟩
    · rw [dropAs_other h]
      constructor
      · intro k m' h'
        obtain ⟨⟨k', l⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h'
        cases h2
        obtain ⟨pre, n, n', post, rfl, rfl, h3, h4⟩ := ih.1 _ _ h1
        exact .inside h h3 h4
      · intro h' h''
        rw [Option.map_eq_none_iff] at h'
        cases h'' with
        | here h1 => exact h h1
        | inside h1 h2 => exact ih.2 h' _ h1 h2
theorem dropAsList_sound (e : Nat) : ∀ (ms : List Node), (∀ k l, dropAsList e ms = some (k, l) →
      ∃ pre n n' post, ms = pre ++ n :: post ∧ l = pre ++ n' :: post ∧ (∀ x ∈ pre, ¬ HasAs e x) ∧ DropAs e n k n') ∧
    (dropAsList e ms = none → ∀ x ∈ ms, ¬ HasAs e x)
  | [] => ⟨fun k l h => by simp [dropAsList] at h, fun _ x h => by cases h⟩
  | m :: ms => by
    have h1 := dropAs_sound e m
    have h2 := dropAsList_sound e ms
    unfold dropAsList
    cases hm : dropAs e m with
    | some p =>
      obtain ⟨k, m'⟩ := p
      simp only
      exact ⟨by rintro _ _ ⟨⟩; exact ⟨[], m, m', ms, rfl, rfl, by simp, h1.1 _ _ hm⟩, by simp⟩
    | none =>
      simp only
      constructor
      · intro k l h
        obtain ⟨⟨k', l'⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h
        cases h4
        obtain ⟨pre, n, n', post, rfl, rfl, h5, h6⟩ := h2.1 _ _ h3
        refine ⟨m :: pre, n, n', post, rfl, rfl, fun x hx => ?_, h6⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1.2 hm
        · exact h5 x hx
      · intro h x hx
        rw [Option.map_eq_none_iff] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1.2 hm
        · exact h2.2 h x hx
end

theorem DropAs.eq {n' : Node} (h : DropAs e m k n') : dropAs e m = some (k, n') := by
  induction h with
  | here => unfold dropAs; simp
  | @inside s a b k pre post n n' h1 h2 _ ih =>
    rw [dropAs_other h1]
    have : dropAsList e (pre ++ n :: post) = some (k, pre ++ n' :: post) := by
      clear h1
      induction pre with
      | nil => simp [dropAsList, ih]
      | cons x pre ih' =>
        have hx : dropAs e x = none := by
          cases hx : dropAs e x with
          | none => rfl
          | some p => exact absurd ((dropAs_sound e x).1 _ _ hx).has (h2 x List.mem_cons_self)
        simp [dropAsList, hx, ih' fun y hy => h2 y (List.mem_cons_of_mem _ hy)]
    rw [this]; rfl

theorem dropAs_none : dropAs e m = none ↔ ¬ HasAs e m := by
  refine ⟨(dropAs_sound e m).2, fun h => ?_⟩
  cases hx : dropAs e m with
  | none => rfl
  | some p => exact absurd ((dropAs_sound e m).1 _ _ hx).has h

/-- Steps 3 to 6 (sec-externaleachblockexpression), for the expression `E` that ends at `f`: the expression of the match
    and its end. -/
def eachEnd (S : Array Nat) (E : Node) (f : Nat) : Option (Node × Nat) :=
  let j := skipWsFrom S S.size f
  if AsAt S j then some (E, j)
  else
    let E := firstOperand E
    match dropAs E.stop E with
    | some (k, m) => (asBefore S (k - 2)).map (m, ·)
    | none => some (E, E.stop)

/-- **ExternalEachBlockExpression(S, i)** (sec-externaleachblockexpression), with the expression of the match. -/
def eachExpression (A : Automaton) (S : Array Nat) (i : Nat) : Option (Node × Nat) :=
  match eachParse A S i (S.size + 1) S with
  | some (m, f) => eachEnd S m f
  | none => none

/-- The collection of an each block, `m`, and the end of its text, `e` (sec-externaleachblockexpression). -/
inductive EachRead (A : Automaton) (S : Array Nat) (i : Nat) : Node → Nat → Prop
  /-- step 3: `as` follows the expression -/
  | asClause {m : Node} {f j : Nat} : EachParsed A S i S m f → WsRun S f j → AsAt S j → EachRead A S i m j
  /-- step 5: the expression ends with a TypeScript `as` expression, which is given back -/
  | typeAs {m n : Node} {f j k e : Nat} : EachParsed A S i S m f → WsRun S f j → ¬ AsAt S j →
      DropAs (firstOperand m).stop (firstOperand m) k n → LastAs S (k - 2) e → EachRead A S i n e
  /-- step 6 -/
  | expression {m : Node} {f j : Nat} : EachParsed A S i S m f → WsRun S f j → ¬ AsAt S j →
      ¬ HasAs (firstOperand m).stop (firstOperand m) → EachRead A S i (firstOperand m) (firstOperand m).stop

/-- **The function that the model runs is `EachRead`.** -/
theorem eachExpression_iff (hi : i ≤ S.size) : eachExpression A S i = some (m, e) ↔ EachRead A S i m e := by
  have key := fun m f => eachParse_iff (A := A) (S := S) (i := i) (m := m) (f := f) (S.size + 1) S (by omega) hi (Nat.le_refl _)
  unfold eachExpression
  cases hp : eachParse A S i (S.size + 1) S with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro h
    cases h with
    | asClause h => rw [(key _ _).mpr h] at hp; cases hp
    | typeAs h => rw [(key _ _).mpr h] at hp; cases hp
    | expression h => rw [(key _ _).mpr h] at hp; cases hp
  | some p =>
    obtain ⟨m₀, f₀⟩ := p
    have h0 := (key _ _).mp hp
    have hu : ∀ {m f}, EachParsed A S i S m f → m = m₀ ∧ f = f₀ := fun h => by
      rw [(key _ _).mpr h] at hp; cases hp; exact ⟨rfl, rfl⟩
    obtain ⟨j₀, hj⟩ := exists_run (S := S) f₀
    simp only [eachEnd, skipWs_eq hj]
    split
    · rename_i has
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact .asClause h0 hj has
      · intro h
        cases h with
        | asClause h h' => obtain ⟨rfl, rfl⟩ := hu h; exact ⟨rfl, hj.unique h'⟩
        | typeAs h h' h'' => obtain ⟨rfl, rfl⟩ := hu h; cases hj.unique h'; exact absurd has h''
        | expression h h' h'' => obtain ⟨rfl, rfl⟩ := hu h; cases hj.unique h'; exact absurd has h''
    · rename_i has
      cases hd : dropAs (firstOperand m₀).stop (firstOperand m₀) with
      | none =>
        have hd' := dropAs_none.mp hd
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact .expression h0 hj has hd'
        · intro h
          cases h with
          | asClause h h' h'' => obtain ⟨rfl, rfl⟩ := hu h; cases hj.unique h'; exact absurd h'' has
          | typeAs h _ _ h' => obtain ⟨rfl, rfl⟩ := hu h; exact absurd h'.has hd'
          | expression h => obtain ⟨rfl, rfl⟩ := hu h; exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨k₀, n₀⟩ := p
        have hd' := (dropAs_sound _ _).1 _ _ hd
        simp only [Option.map_eq_some_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h1, rfl, rfl⟩; exact .typeAs h0 hj has hd' (asBefore_iff.mp h1)
        · intro h
          cases h with
          | asClause h h' h'' => obtain ⟨rfl, rfl⟩ := hu h; cases hj.unique h'; exact absurd h'' has
          | typeAs h _ _ h' h'' =>
            obtain ⟨rfl, rfl⟩ := hu h
            rw [h'.eq] at hd; cases hd; exact ⟨_, asBefore_iff.mpr h'', rfl, rfl⟩
          | expression h _ _ h' => obtain ⟨rfl, rfl⟩ := hu h; exact absurd hd'.has h'

/-! ## @Pattern -/

/-- The name from `i` to `e` is a template reserved word (sec-externalpattern step 1b, sec-identifier). -/
def reservedName (S : Array Nat) (i e : Nat) : Bool :=
  Pkg00Front02.reservedWords.any fun w => hasAt S i w && decide (i + w.length = e)

/-- Steps 1 to 3 of ExternalPattern (sec-externalpattern): the end of an identifier or a *BindingPattern*. -/
def patternEnd (E : Ecma) (S : Array Nat) (X : Ext) (i : Nat) : Option Nat :=
  match identifierEnd S X i with
  | some e => if reservedName S i e then none else some e
  | none => bindingPattern E S i

/-- The "?" at `k` that optional white space and ":" follow is replaced by a space (sec-externalpattern step 5a). -/
def blankMark (S : Array Nat) (k d : Nat) : Nat :=
  if d = 63 ∧ S[skipWsFrom S S.size (k + 1)]? = some 58 then 32 else d

/-- The text `U` of step 5a (sec-externalpattern): `_ as ` before the type that begins at `c`. -/
def typeText (S : Array Nat) (c : Nat) : Array Nat :=
  S.extract 0 (c - 5) ++ #[95, 32, 97, 115, 32] ++ (S.extract c S.size).mapIdx fun k d => blankMark S (c + k) d

/-- The last "=" at or before `n` (sec-externalpattern step 5c). -/
def equalsBefore (T : Array Nat) : Nat → Option Nat
  | 0 => if T[0]? = some 61 then some 0 else none
  | n + 1 => if T[n + 1]? = some 61 then some (n + 1) else equalsBefore T n

/-- The expression at `i` in `U`, without the initializer after it (sec-externalpattern steps 5b and 5c). -/
def typeExpression (A : Automaton) (U : Array Nat) (i : Nat) : Option Node :=
  match parse A U i with
  | .failed _ => none
  | .parsed m _ _ => match m.shape with
    | .assignment b => match equalsBefore U b with
      | some b => match parse A (U.extract 0 b) i with
        | .parsed m _ _ => some m
        | .failed _ => none
      | none => none
    | _ => some m

/-- **ExternalPattern(S, i)** (sec-externalpattern). -/
def externalPattern (E : Ecma) (S : Array Nat) (ts : Bool) (X : Ext) (i : Nat) : Option Nat :=
  match patternEnd E S X i with
  | none => none
  | some e =>
    let v := skipWsFrom S S.size e
    -- steps 4 and 5
    if ts = true ∧ S[v]? = some 58 then
      (typeExpression E.assignment (typeText S (v + 1)) (v + 1 - 5)).map fun m => (firstOperand m).stop
    else some e

/-! ## @Program -/

/-- `</script`, optional white space and `>` at `k` (sec-externalprogram step 1). -/
def scriptEnd (S : Array Nat) (k : Nat) : Bool :=
  hasAt S k "</script" && S[skipWsFrom S S.size (k + 8)]? == some 62

/-- The first position from `i` on, of `n` positions, that satisfies `t`. -/
def firstFrom (t : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i => if t i then some i else firstFrom t n (i + 1)

/-- **ExternalProgram(S, i)** (sec-externalprogram). -/
def externalProgram (E : Ecma) (S : Array Nat) (i : Nat) : Option Nat :=
  match firstFrom (scriptEnd S) (S.size - i) i with
  | some k => if E.program S i k then some k else none
  | none => none

/-! ## The recognizer -/

/-- The goal symbols of ECMA-262 (16.1, 16.2): the code of a *Script* is sloppy mode code unless it says otherwise, the code of a
    *Module* is strict mode code. -/
inductive Goal where
  | script | module
deriving DecidableEq, Repr

/-- The parsers of ECMAScript, for each goal symbol and each [TS] (sec-external-nonterminals-ecmascript-parser). -/
abbrev Ecmas := Goal → Bool → Ecma

/-- The external nonterminals of this package by the steps of their clauses, and the others from `X`. -/
def inner (E : Ecma) (S : Array Nat) (ts : Bool) (X : Ext) : Ext := fun x i =>
  match x with
  | .expression => externalExpression E.assignment S i
  | .eachBlockExpression => (eachExpression E.assignment S i).map (·.2)
  | .pattern => externalPattern E S ts (tagExt S ts (E.parser S) X) i
  | .program => externalProgram E S i
  | x => X x i

/-- **The recognizer of the command `ecma-note`** (sec-external-nonterminals): all ECMAScript is parsed by the parser for the
    *Module* goal symbol (notation.external.module-goal). -/
def ecmaExt (E : Ecmas) (S : Array Nat) (ts : Bool) (X : Ext) : Ext :=
  tagExt S ts ((E .module ts).parser S) (inner (E .module ts) S ts X)

/-- The names of the recognizer are those of `X`. -/
theorem identifierEnd_congr (h1 : ∀ q, X .unicodeIDStart q = Y .unicodeIDStart q)
    (h2 : ∀ q, X .unicodeIDContinue q = Y .unicodeIDContinue q) (i : Nat) : identifierEnd S X i = identifierEnd S Y i := by
  have h3 : ∀ q, isIdentifierPartAt S X q = isIdentifierPartAt S Y q := fun q => by unfold isIdentifierPartAt; simp only [h2]
  have h4 : ∀ n q, identifierEnd.go S X n q = identifierEnd.go S Y n q := by
    intro n
    induction n with
    | zero => intro q; rfl
    | succ n ih => intro q; unfold identifierEnd.go; rw [h3, ih]
  unfold identifierEnd isIdentifierStartAt
  simp only [h1, h4]

variable {Es : Ecmas} {ts : Bool}

/-- The bounds of sec-external-nonterminals-conventions for an answer. -/
def Within (S : Array Nat) (i : Nat) (o : Option Nat) : Option Nat := o.bind fun e => if i < e ∧ e ≤ S.size then some e else none

theorem within_eq (h : i < e ∧ e ≤ S.size) : Within S i (some e) = some e := by simp [Within, h]

theorem guard_within {x : External} (h : External.mayBeEmpty x = false) : guardExt S X x i = Within S i (X x i) := by
  unfold guardExt Within answerOk
  cases X x i with
  | none => rfl
  | some e =>
    simp only [h, Bool.or_false, Option.bind_some, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    congr 1
    apply propext; constructor <;> intro h <;> omega

/-- **What the recognizer answers** for each external nonterminal of this package. -/
theorem ecmaExt_expression : ecmaExt Es S ts X .expression i = Within S i (externalExpression (Es .module ts).assignment S i) :=
  guard_within (X := inner (Es .module ts) S ts X) rfl

theorem ecmaExt_each : ecmaExt Es S ts X .eachBlockExpression i =
    Within S i ((eachExpression (Es .module ts).assignment S i).map (·.2)) :=
  guard_within (X := inner (Es .module ts) S ts X) rfl

theorem ecmaExt_pattern : ecmaExt Es S ts X .pattern i = Within S i (externalPattern (Es .module ts) S ts (ecmaExt Es S ts X) i) := by
  have h1 : ecmaExt Es S ts X .pattern i = Within S i (externalPattern (Es .module ts) S ts (tagExt S ts ((Es .module ts).parser S) X) i) :=
    guard_within (X := inner (Es .module ts) S ts X) rfl
  rw [h1]
  unfold externalPattern patternEnd
  rw [identifierEnd_congr (X := tagExt S ts ((Es .module ts).parser S) X) (Y := ecmaExt Es S ts X) (fun _ => rfl) (fun _ => rfl)]

theorem ecmaExt_answers : Answers S (ecmaExt Es S ts X) := tag_answers _ _ _ _

theorem ecmaExt_unicode (hS : ∀ (i c : Nat), S[i]? = some c → c < 0x110000) : Unicode S (ecmaExt Es S ts X) := tag_unicode hS _ _ _

/-- An expression that is read, in the recognizer: no bound is lost. -/
theorem expression_of (hi : i ≤ S.size) (h : Parsed (Es .module ts).assignment S i m f r) : ecmaExt Es S ts X .expression i = some f := by
  have := h.bounds hi
  rw [ecmaExt_expression, (externalExpression_iff hi).mpr ⟨_, _, h⟩]
  exact within_eq (by omega)

theorem no_expression (hi : i ≤ S.size) (h : ∀ m f r, ¬ Parsed (Es .module ts).assignment S i m f r) : ecmaExt Es S ts X .expression i = none := by
  rw [ecmaExt_expression]
  cases h' : externalExpression (Es .module ts).assignment S i with
  | none => rfl
  | some f => obtain ⟨m, r, h'⟩ := (externalExpression_iff hi).mp h'; exact absurd h' (h _ _ _)

/-! ## The name of a pattern -/

theorem part_yes (hU : Unicode S X) {Γ Γ' : Env} (h : Match grammar S X (.ref 4) q Γ (some (j, Γ'))) :
    isIdentifierPartAt S X q = true ∧ j = q + 1 := by
  constructor
  · cases hp : isIdentifierPartAt S X q with
    | true => rfl
    | false => cases h.det (part_none hU hp).1
  · obtain ⟨-, Γ₁, h⟩ := ref_some r4 h
    unfold rule4 at h
    cases h with
    | choiceOk h =>
      have h' := ext_run (S := S) (X := X) (x := .unicodeIDContinue) (i := q) (Γ := Γ)
      cases hx : X .unicodeIDContinue q with
      | none => rw [hx] at h'; cases h.det h'
      | some e => rw [hx] at h'; cases h.det h'; exact (hU.one q _ (.inr hx)).1
    | choiceNext _ h => cases h with
      | choiceOk h => obtain ⟨-, h, -⟩ := lit_some h; exact h
      | choiceNext _ h => cases h with
        | choiceOk h => obtain ⟨-, h, -⟩ := lit_some h; exact h
        | choiceNext _ h => obtain ⟨-, h, -⟩ := lit_some h; exact h

theorem star_parts (hU : Unicode S X) {x : Expr} {Γ : Env} {o : Option (Nat × Env)} (h : Match grammar S X x q Γ o) :
    x = .star (.ref 4) → ∀ e Γ', o = some (e, Γ') → q ≤ e ∧ (∀ k, q ≤ k → k < e → isIdentifierPartAt S X k = true) ∧
      isIdentifierPartAt S X e = false := by
  induction h with
  | starDone h =>
    rintro ⟨⟩ e Γ' ⟨⟩
    exact ⟨Nat.le_refl _, fun k h1 h2 => by omega, part_no hU h⟩
  | starStep h _ _ ih =>
    rintro ⟨⟩ e Γ' he
    obtain ⟨h1, rfl⟩ := part_yes hU h
    obtain ⟨h2, h3, h4⟩ := ih rfl e Γ' he
    refine ⟨by omega, fun k h5 h6 => ?_, h4⟩
    rcases Nat.lt_or_eq_of_le h5 with h | rfl
    · exact h3 k h h6
    · exact h1
  | _ => intro h; cases h

/-- A match of `Identifier` is the whole name. -/
theorem name_of_match (hU : Unicode S X) (hs : ∀ q, isIdentifierPartAt S X q = true → q < S.size)
    (h : Match grammar S X (.ref NT.Identifier) i [] (some (e, []))) :
    identifierEnd S X i = some e := by
  obtain ⟨-, Γ₁, h⟩ := ref_some r2 h
  obtain ⟨j, Γ₂, h1, h⟩ := seq_some h
  obtain ⟨j', Γ₃, h2, h3⟩ := seq_some h
  have hj : j = i := by
    generalize ho : some (j, Γ₂) = o at h1
    cases h1 with
    | @not _ _ _ r _ => cases r <;> simp at ho; exact ho.1
  subst hj
  have hst : isIdentifierStartAt S X j = true := by
    rw [start_iff hU]
    intro hn
    cases h2.det (plain_none rfl hn _)
  have hj' : j' = j + 1 := by
    obtain ⟨-, Γ₁, h⟩ := ref_some r3 h2
    unfold rule3 at h
    cases h with
    | choiceOk h =>
      have h' := ext_run (S := S) (X := X) (x := .unicodeIDStart) (i := j) (Γ := Γ₂)
      cases hx : X .unicodeIDStart j with
      | none => rw [hx] at h'; cases h.det h'
      | some e => rw [hx] at h'; cases h.det h'; exact (hU.one j _ (.inl hx)).1
    | choiceNext _ h => cases h with
      | choiceOk h => obtain ⟨-, h, -⟩ := lit_some h; exact h
      | choiceNext _ h => obtain ⟨-, h, -⟩ := lit_some h; exact h
  subst hj'
  obtain ⟨h4, h5, h6⟩ := star_parts hU h3 rfl _ _ rfl
  unfold identifierEnd
  rw [ite_eq_left hst]
  congr 1
  refine go_end e _ _ h4 ?_ h5 h6
  rcases Nat.lt_or_eq_of_le h4 with h | h
  · have := hs (e - 1) (h5 _ (by omega) (by omega)); omega
  · omega

theorem part_size (h : isIdentifierPartAt S X q = true) : q < S.size := by
  apply Classical.byContradiction
  intro hn
  unfold isIdentifierPartAt cpAt at h
  simp [Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at h

/-- The name at `i` is a reserved word: `Identifier` excludes it. -/
theorem reserved_iff (hU : Unicode S X) (h : identifierEnd S X i = some e) : reservedName S i e = true ↔ ReservedAt S X i [] := by
  unfold reservedName
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    refine reserved_at_word hU hw ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp h1, ?_⟩
    rw [h2]
    unfold identifierEnd at h
    split at h
    · cases h
      have : ∀ n q, S.size ≤ q + n → isIdentifierPartAt S X (identifierEnd.go S X n q) = false := by
        intro n
        induction n with
        | zero =>
          intro q hq
          unfold identifierEnd.go
          cases hp : isIdentifierPartAt S X q with
          | false => rfl
          | true => have := part_size hp; omega
        | succ n ih =>
          intro q hq
          unfold identifierEnd.go
          split
          · exact ih _ (by omega)
          · rename_i hn; exact Bool.eq_false_iff.mpr hn
      exact this _ _ (by omega)
    · cases h
  · rintro ⟨⟨q, Γ₁⟩, hp⟩
    obtain ⟨e', Γ₂, h1, h2⟩ := seq_some hp
    have hw := Pkg00Front02.match_word (S := S) (X := X) i []
    have hd := h1.det hw
    cases hf : Pkg00Front02.words.find? (litAt S false · i) with
    | none => rw [hf] at hd; cases hd
    | some v =>
      rw [hf] at hd
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      obtain ⟨w, hw, rfl⟩ := (Pkg00Front02.words_eq.2.2 v).mp (List.mem_of_find?_eq_some hf)
      have hl := List.find?_some (p := (litAt S false · i)) hf
      have hlow := Pkg00Front02.Reserved.lower (w := Pkg00Front02.codes w) ⟨w, hw, rfl⟩
      have hlen : (Pkg00Front02.codes w).length = w.length := by simp [Pkg00Front02.codes, String.length_toList]
      refine ⟨w, hw, ?_, ?_⟩
      · rw [hasAt_litAt]
        · exact hl
        · rw [List.all_eq_true]; intro c hc
          have := hlow.2 c hc
          simp only [decide_eq_true_eq]; omega
      · -- the word is a name that ends where the text of the name ends
        have hend : isIdentifierPartAt S X (i + (Pkg00Front02.codes w).length) = false := by
          apply part_no hU (Γ := [])
          generalize hr : some (q, Γ₁) = r at h2
          cases h2 with
          | @not _ _ _ r' h2 =>
            cases r' with
            | none => exact h2
            | some p => simp at hr
        have hch : ∀ k, i ≤ k → k < i + (Pkg00Front02.codes w).length → ∃ c, S[k]? = some c ∧ 97 ≤ c ∧ c ≤ 122 := by
          intro k h1 h2
          have := litAt_get hl (k - i) (by omega)
          rw [show i + (k - i) = k by omega] at this
          exact ⟨_, this, hlow.2 _ (List.getElem_mem _)⟩
        have hpos : 0 < (Pkg00Front02.codes w).length := List.length_pos_iff.mpr hlow.1
        have hsz : i + (Pkg00Front02.codes w).length ≤ S.size := by
          obtain ⟨c, hc, -⟩ := hch (i + (Pkg00Front02.codes w).length - 1) (by omega) (by omega)
          have := lt_of_get hc; omega
        unfold identifierEnd at h
        split at h
        · cases h
          rw [go_end (i + (Pkg00Front02.codes w).length) _ _ (by omega) (by omega) (fun k h3 h4 => ?_) hend, hlen]
          obtain ⟨c, hc, h5, h6⟩ := hch k (by omega) h4
          unfold isIdentifierPartAt
          rw [cpAt_some hc]
          simp only [show c < 128 by omega, ite_true]
          simp [isAsciiLetter, h5, h6]
        · cases h

/-- **Step 1 of ExternalPattern is `Identifier`** (sec-externalpattern, sec-identifier): where an *IdentifierStart* is at
    `i`, `@Pattern` reads up to `e` before a type annotation exactly when `Identifier` matches up to `e`. -/
theorem patternEnd_name {E : Ecma} (hA : Answers S X) (hU : Unicode S X) (hs : isIdentifierStartAt S X i = true) :
    patternEnd E S X i = some e ↔ Match grammar S X (.ref NT.Identifier) i [] (some (e, [])) := by
  have hi : i ≤ S.size := by
    have : i < S.size := by
      apply Classical.byContradiction
      intro hn
      unfold isIdentifierStartAt cpAt at hs
      simp [Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at hs
    omega
  obtain ⟨e₀, he⟩ : ∃ e₀, identifierEnd S X i = some e₀ := by unfold identifierEnd; rw [ite_eq_left hs]; exact ⟨_, rfl⟩
  unfold patternEnd
  simp only [he]
  rcases ident_total hA hi with ⟨e', -, -, h⟩ | ⟨c, h⟩
  · have h1 := name_of_match hU (fun _ => part_size) h
    rw [he] at h1; cases h1
    have hr : reservedName S i e₀ = false := by
      cases hr : reservedName S i e₀ with
      | false => rfl
      | true =>
        obtain ⟨p, hp⟩ := (reserved_iff hU he).mp hr
        obtain ⟨-, Γ₁, h⟩ := ref_some r2 h
        obtain ⟨j, Γ₂, h1, -⟩ := seq_some h
        cases h1.det (Match.not hp)
    rw [hr]
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
    exact ⟨by rintro rfl; exact h, fun h' => by cases h.det h'; rfl⟩
  · cases h with
    | start _ h => exact absurd h ((start_iff hU).mp hs)
    | reserved h =>
      rw [ite_eq_left ((reserved_iff hU he).mpr h)]
      simp only [reduceCtorEq, false_iff]
      intro h'
      obtain ⟨p, hp⟩ := h
      obtain ⟨-, Γ₁, h'⟩ := ref_some r2 h'
      obtain ⟨j, Γ₂, h1, -⟩ := seq_some h'
      cases h1.det (Match.not hp)

/-- Steps 2 and 3 of ExternalPattern (sec-externalpattern): where no name begins, a *BindingPattern*. -/
theorem patternEnd_binding {E : Ecma} (hs : isIdentifierStartAt S X i = false) :
    patternEnd E S X i = some e ↔ Bind E S .pattern i e := by
  unfold patternEnd
  rw [identifierEnd_none hs]
  exact bindingPattern_iff

end SvelteSyntax.Pkg00Front05
