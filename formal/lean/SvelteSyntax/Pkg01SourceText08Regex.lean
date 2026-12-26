/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: the regular expression R of
  IsTypeScriptSource (sec-istypescriptsource) as a pattern, with the backtracking matcher of ECMA-262 22.2.2.

  `Re` is the syntax of the patterns that R needs, `Re.run` gives the results of a pattern in the order in
  which ECMA-262 tries them, and `R` is the pattern of the clause, part by part. `isTypeScriptSource`
  is the algorithm of the clause with `exec` for RegExpBuiltinExec. `isTs_eq` proves that `Pkg00Front03.isTs`,
  which the front end of `SvelteSyntax/Pkg01SourceText08.lean` runs, is this algorithm, for every text.
-/
import SvelteSyntax.Pkg00Front03Ts

namespace SvelteSyntax.Pkg01SourceText08

open SvelteSyntax SvelteSyntax.Pkg00Front03

/-- A state of the matcher (ECMA-262 22.2.2.1, *MatchState*): what remains of the text, and the captures of
    the two groups of R (sec-istypescriptsource). -/
structure St where
  rest : List Nat
  one : Option (List Nat) := none
  two : Option (List Nat) := none
deriving Repr, DecidableEq

/-- The state with another rest of the text (sec-istypescriptsource). -/
def St.at (st : St) (r : List Nat) : St := { st with rest := r }

/-- The patterns that R needs (ECMA-262 22.2.1, sec-istypescriptsource): a character class, a sequence, a
    disjunction, `*`, `*?`, `?`, the capturing groups 1 and 2, and the backreference `\1`. -/
inductive Re where
  | cls (p : Nat → Bool)
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  | lazy (a : Re)
  | opt (a : Re)
  | group1 (a : Re)
  | group2 (a : Re)
  | back1

/-- `*` (ECMA-262 22.2.2.3.1, RepeatMatcher): one more repetition first, unless it is empty, then none. `n` bounds the
    number of repetitions, each of which consumes something. -/
def greedy (f : St → List St) : Nat → St → List St
  | 0, st => [st]
  | n + 1, st => ((f st).filter fun t => decide (t.rest.length < st.rest.length)).flatMap (greedy f n) ++ [st]

/-- `*?` (ECMA-262 22.2.2.3.1, RepeatMatcher): no more repetition first. -/
def reluctant (f : St → List St) : Nat → St → List St
  | 0, st => [st]
  | n + 1, st => st :: ((f st).filter fun t => decide (t.rest.length < st.rest.length)).flatMap (reluctant f n)

/-- What `a` consumed between two states (ECMA-262 22.2.2.7, the capture of a group). -/
def between (st t : St) : List Nat := st.rest.take (st.rest.length - t.rest.length)

/-- **The results of a pattern, in the order of the attempts of ECMA-262 22.2.2** (sec-istypescriptsource). The first one is the
    match. -/
def Re.run : Re → St → List St
  | .cls p, st => match st.rest with
    | [] => []
    | c :: r => if p c then [st.at r] else []
  | .seq a b, st => (a.run st).flatMap b.run
  | .alt a b, st => a.run st ++ b.run st
  | .star a, st => greedy a.run st.rest.length st
  | .lazy a, st => reluctant a.run st.rest.length st
  | .opt a, st => a.run st ++ [st]
  | .group1 a, st => (a.run st).map fun t => { t with one := some (between st t) }
  | .group2 a, st => (a.run st).map fun t => { t with two := some (between st t) }
  | .back1, st => match st.one with
    | none => [st]
    | some w => if w.isPrefixOf st.rest then [st.at (st.rest.drop w.length)] else []

/-- `a+` (ECMA-262 22.2.2.3.1). -/
def Re.plus (a : Re) : Re := .seq a (.star a)
/-- A literal text followed by a pattern (sec-istypescriptsource). -/
def Re.lit : List Nat → Re → Re
  | [], b => b
  | c :: w, b => .seq (.cls (· == c)) (.lit w b)

/-- `[^>]` (sec-istypescriptsource). -/
def notGt : Re := .cls (· != 62)
/-- `[^=>'"/]+=(?:"[^"]*"|'[^']*'|[^>\s]+)\s+` (sec-istypescriptsource). -/
def attrRe : Re :=
  .seq (.plus (.cls fun c => !([61, 62, 39, 34, 47].contains c))) (.lit [61]
    (.seq (.alt (.alt (.lit [34] (.seq (.star (.cls (· != 34))) (.cls (· == 34))))
        (.lit [39] (.seq (.star (.cls (· != 39))) (.cls (· == 39)))))
      (.plus (.cls fun c => c != 62 && !Pkg00Front03.isWs c)))
    (.plus (.cls Pkg00Front03.isWs))))
/-- `<!--[^]*?-->` (sec-istypescriptsource). -/
def commentRe : Re := .lit [60, 33, 45, 45] (.seq (.lazy (.cls fun _ => true)) (.lit [45, 45] (.cls (· == 62))))
/-- `<script\s+(?:[^>]*|(?:...)*)lang=(["'])?([^"' >]+)\1[^>]*>` (sec-istypescriptsource). -/
def scriptRe : Re :=
  .lit scriptOpen (.seq (.plus (.cls Pkg00Front03.isWs)) (.seq (.alt (.star notGt) (.star attrRe)) (.lit langOpen
    (.seq (.opt (.group1 (.cls fun c => c == 34 || c == 39)))
      (.seq (.group2 (.plus (.cls fun c => !([34, 39, 32, 62].contains c))))
        (.seq .back1 (.seq (.star notGt) (.cls (· == 62)))))))))
/-- **R** (sec-istypescriptsource). -/
def R : Re := .alt commentRe scriptRe

/-- The match of R at the start of a text (ECMA-262 22.2.7.2, sec-istypescriptsource). -/
def matchAt (s : List Nat) : Option St := (R.run ⟨s, none, none⟩).head?

/-- The first match of R in a text (ECMA-262 22.2.7.2, RegExpBuiltinExec, sec-istypescriptsource step 2.a): the matched text and the
    final state. -/
def exec : List Nat → Option (List Nat × St)
  | [] => (matchAt []).map fun m => ([], m)
  | c :: s => match matchAt (c :: s) with
    | some m => some (between ⟨c :: s, none, none⟩ m, m)
    | none => exec s

/-- Step 2 of IsTypeScriptSource (sec-istypescriptsource); `n` bounds the number of matches. -/
def detect : Nat → List Nat → Bool
  | 0, _ => false
  | n + 1, s => match exec s with
    | none => false
    | some (matched, m) => if matched[1]? = some 115 then m.two == some [116, 115] else detect n m.rest

/-- **IsTypeScriptSource ( text )** (sec-istypescriptsource), step by step. -/
def isTypeScriptSource (s : List Nat) : Bool := detect (s.length + 1) s

/-! ## The parts of R are those of `isTs` -/

@[simp] theorem at_rest (st : St) (r : List Nat) : (st.at r).rest = r := rfl
@[simp] theorem at_at (st : St) (r t : List Nat) : (st.at r).at t = st.at t := rfl
@[simp] theorem at_self (st : St) : st.at st.rest = st := rfl
@[simp] theorem at_one (st : St) (r : List Nat) : (st.at r).one = st.one := rfl

/-- A pattern without groups, by the function on texts that gives what remains (sec-istypescriptsource). -/
def Is (a : Re) (f : List Nat → List (List Nat)) : Prop := ∀ st : St, a.run st = (f st.rest).map st.at

theorem is_congr {a f g} (h : Is a f) (e : ∀ s, f s = g s) : Is a g := by
  intro st; rw [h st, e]

theorem run_seq (a b : Re) (st : St) : (Re.seq a b).run st = (a.run st).flatMap b.run := rfl
theorem run_alt (a b : Re) (st : St) : (Re.alt a b).run st = a.run st ++ b.run st := rfl
theorem run_cls (p : Nat → Bool) (st : St) (c : Nat) (s : List Nat) :
    (Re.cls p).run (st.at (c :: s)) = if p c then [st.at s] else [] := rfl

theorem is_seq {a b f g} (ha : Is a f) (hb : Is b g) : Is (.seq a b) fun s => (f s).flatMap g := by
  intro st
  simp only [Re.run, ha st, List.flatMap_map, List.map_flatMap]
  congr 1
  funext r
  rw [hb]; rfl

theorem is_alt {a b f g} (ha : Is a f) (hb : Is b g) : Is (.alt a b) fun s => f s ++ g s := by
  intro st; simp [Re.run, ha st, hb st]

theorem is_eat1 (c : Nat) : Is (.cls (· == c)) (eat [c]) := by
  rintro ⟨s, a, b⟩
  cases s with
  | nil => rfl
  | cons d s => 
    by_cases h : c = d
    · subst h; simp [Re.run, eat, St.at]
    · have h' : ¬ d = c := fun e => h e.symm
      simp [Re.run, eat, h, h']

theorem eat_cons (c : Nat) (w s : List Nat) : (eat [c] s).flatMap (eat w) = eat (c :: w) s := by
  cases s with
  | nil => rfl
  | cons d s => by_cases h : c = d <;> simp [eat, h]

theorem flatMap_eat (w : List Nat) (g : List Nat → List (List Nat)) : ∀ (c : Nat) (s : List Nat),
    (eat [c] s).flatMap (fun s => (eat w s).flatMap g) = (eat (c :: w) s).flatMap g := by
  intro c s
  rw [← List.flatMap_assoc, eat_cons]

theorem is_lit : ∀ (w : List Nat) {b g}, Is b g → Is (.lit w b) fun s => (eat w s).flatMap g
  | [], b, g, hb => by intro st; simp [Re.lit, eat, hb st]
  | c :: w, b, g, hb => by
    exact is_congr (is_seq (is_eat1 c) (is_lit w hb)) fun s => flatMap_eat w g c s

/-- `greedy` with a class is `many`. -/
theorem greedy_cls (p : Nat → Bool) (st : St) : ∀ (s : List Nat) (n : Nat), s.length ≤ n →
    greedy (Re.cls p).run n (st.at s) = (many p s).map st.at := by
  intro s
  induction s with
  | nil => intro n _; cases n <;> simp [greedy, many, Re.run]
  | cons c s ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    by_cases h : p c = true
    · have h1 : (Re.cls p).run (st.at (c :: s)) = [st.at s] := by simp [Re.run, h]
      simp [greedy, many, h1, h, ih n (by simpa using hn)]
    · simp [greedy, many, Re.run, h]

theorem is_star_cls (p : Nat → Bool) : Is (.star (.cls p)) (many p) := by
  intro st
  have := greedy_cls p st st.rest st.rest.length (Nat.le_refl _)
  simpa [Re.run] using this

theorem is_plus_cls (p : Nat → Bool) : Is (.plus (.cls p)) (many1 p) := by
  intro st
  obtain ⟨s, a, b⟩ := st
  cases s with
  | nil => rfl
  | cons c s =>
    by_cases h : p c = true
    · have := is_star_cls p (St.at ⟨c :: s, a, b⟩ s)
      simp only [Re.plus, Re.run, h, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, many1] at this ⊢
      rw [this]; rfl
    · simp [Re.plus, Re.run, h, many1]

/-- The pattern of an attribute (sec-istypescriptsource). -/
theorem is_attr : Is attrRe tsAttr := by
  refine is_congr (is_seq (is_plus_cls _) (is_lit [61] (is_seq (is_alt (is_alt
    (is_lit [34] (is_seq (is_star_cls _) (is_eat1 34))) (is_lit [39] (is_seq (is_star_cls _) (is_eat1 39))))
    (is_plus_cls _)) (is_plus_cls _)))) ?_
  intro s
  simp only [tsAttr, quotedValue]

theorem many_length {p : Nat → Bool} {r s : List Nat} (h : r ∈ many p s) : r.length ≤ s.length := by
  obtain ⟨u, rfl, -⟩ := many_mem.mp h; simp

theorem many1_length {p : Nat → Bool} {r s : List Nat} (h : r ∈ many1 p s) : r.length < s.length := by
  obtain ⟨d, u, rfl, -⟩ := many1_mem.mp h; simp; omega

theorem eat_length {w r s : List Nat} (h : r ∈ eat w s) : r.length ≤ s.length := by
  rw [eat_mem.mp h]; simp

/-- An attribute consumes something (sec-istypescriptsource). -/
theorem tsAttr_length {r s : List Nat} (h : r ∈ tsAttr s) : r.length < s.length := by
  obtain ⟨a, h1, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, h2, h⟩ := List.mem_flatMap.mp h
  obtain ⟨c, h3, h4⟩ := List.mem_flatMap.mp h
  have q : ∀ q, c ∈ quotedValue q b → c.length ≤ b.length := by
    intro q h
    obtain ⟨x, h5, h⟩ := List.mem_flatMap.mp h
    obtain ⟨y, h6, h7⟩ := List.mem_flatMap.mp h
    have := eat_length h5; have := many_length h6; have := eat_length h7; omega
  have h5 : c.length ≤ b.length := by
    simp only [List.mem_append] at h3
    rcases h3 with (h3 | h3) | h3
    · exact q _ h3
    · exact q _ h3
    · exact Nat.le_of_lt (many1_length h3)
  have := many1_length h1; have := eat_length h2; have := many1_length h4; omega

theorem greedy_attr (st : St) : ∀ (n : Nat) (s : List Nat),
    greedy attrRe.run n (st.at s) = (tsAttrs n s).map st.at := by
  intro n
  induction n with
  | zero => intro s; simp [greedy, tsAttrs]
  | succ n ih =>
    intro s
    have hf : ((tsAttr s).map st.at).filter (fun t => decide (t.rest.length < (st.at s).rest.length)) = (tsAttr s).map st.at := by
      rw [List.filter_eq_self]
      intro t ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact decide_eq_true (by simpa using tsAttr_length hr)
    simp only [greedy, tsAttrs, is_attr (st.at s), at_rest]
    rw [show ((tsAttr s).map (st.at s).at) = (tsAttr s).map st.at from rfl]
    simp only [at_rest] at hf
    rw [hf]
    simp [List.flatMap_map, List.map_flatMap, ih]

theorem is_star_attr : Is (.star attrRe) fun s => tsAttrs s.length s := by
  intro st
  have := greedy_attr st st.rest.length st.rest
  simpa [Re.run] using this

/-! ## The second alternative -/

/-- The value and what follows it, with or without a quotation mark (sec-istypescriptsource). -/
def tailOf (q s : List Nat) : List (List Nat) :=
  (tsValue s).flatMap fun v => (eat q v.2).flatMap fun s => ((many (· != 62) s).flatMap (eat [62])).map fun _ => v.1

theorem tsLang_eq (s : List Nat) : tsLang s =
    (match s with | [] => [] | c :: s' => if c = 34 ∨ c = 39 then tailOf [c] s' else []) ++ tailOf [] s := by
  cases s <;> rfl

theorem isPrefixOf_eat (w s : List Nat) : (if w.isPrefixOf s then [s.drop w.length] else []) = eat w s := by
  induction w generalizing s with
  | nil => simp [eat]
  | cons c w ih =>
    cases s with
    | nil => simp [eat]
    | cons d s =>
      by_cases h : c = d
      · subst h; simp [eat, ← ih]
      · simp [eat, h]

/-- The pattern after `(["'])?`. -/
def restRe : Re := .seq (.group2 (.plus (.cls fun c => !([34, 39, 32, 62].contains c)))) (.seq .back1 (.seq (.star notGt) (.cls (· == 62))))

theorem run_rest (st : St) : (restRe.run st).map (·.two) = (tailOf (st.one.getD []) st.rest).map some := by
  have h1 := is_seq (is_star_cls (· != 62)) (is_eat1 62)
  have h2 := is_plus_cls (fun c => !([34, 39, 32, 62].contains c)) st
  have h3 : ∀ t : St, (Re.back1.run t) = (eat (t.one.getD []) t.rest).map t.at := by
    intro t
    cases h : t.one with
    | none => simp [Re.run, h, eat]
    | some w =>
      simp only [Re.run, h, Option.getD_some, ← isPrefixOf_eat]
      split <;> rfl
  have h4 : ∀ t : St, ((Re.seq .back1 (.seq (.star notGt) (.cls (· == 62)))).run t).map (·.two) =
      ((eat (t.one.getD []) t.rest).flatMap fun s => ((many (· != 62) s).flatMap (eat [62])).map fun _ => t.two) := by
    intro t
    rw [run_seq, h3]
    simp only [List.flatMap_map, List.map_flatMap]
    congr 1
    funext r
    rw [notGt, h1 (t.at r)]
    simp only [List.map_map, at_rest, List.map_flatMap]
    rfl
  have h5 : (Re.group2 (.plus (.cls fun c => !([34, 39, 32, 62].contains c)))).run st =
      (many1 (fun c => !([34, 39, 32, 62].contains c)) st.rest).map fun r => { st.at r with two := some (between st (st.at r)) } := by
    simp only [Re.run, h2, List.map_map]; rfl
  have h6 : restRe.run st = ((Re.group2 (.plus (.cls fun c => !([34, 39, 32, 62].contains c)))).run st).flatMap
      (Re.seq .back1 (.seq (.star notGt) (.cls (· == 62)))).run := rfl
  rw [h6, h5]
  unfold tailOf tsValue
  simp only [List.flatMap_map, List.map_flatMap, h4, List.map_map]
  rfl

/-- A pattern after which no group has matched before: the captures of its second group. -/
def Two (a : Re) (g : List Nat → List (List Nat)) : Prop :=
  ∀ s, (a.run ⟨s, none, none⟩).map (·.two) = (g s).map some

theorem two_seq {a b f g} (ha : Is a f) (hb : Two b g) : Two (.seq a b) fun s => (f s).flatMap g := by
  intro s
  simp only [Re.run, ha ⟨s, none, none⟩, List.flatMap_map, List.map_flatMap]
  congr 1
  funext r
  exact hb r

theorem two_lit : ∀ (w : List Nat) {b g}, Two b g → Two (.lit w b) fun s => (eat w s).flatMap g
  | [], b, g, hb => by intro s; simpa [Re.lit, eat] using hb s
  | c :: w, b, g, hb => by
    intro s
    rw [Re.lit, two_seq (is_eat1 c) (two_lit w hb) s]
    exact congrArg _ (flatMap_eat w g c s)

theorem two_lang : Two (.seq (.opt (.group1 (.cls fun c => c == 34 || c == 39))) restRe) tsLang := by
  intro r
  rw [tsLang_eq]
  cases r with
  | nil =>
    have := run_rest ⟨[], none, none⟩
    simpa [Re.run] using this
  | cons c r =>
    have h1 := run_rest ⟨c :: r, none, none⟩
    by_cases h : c = 34 ∨ c = 39
    · have h2 := run_rest ⟨r, some [c], none⟩
      have h' : (c == 34 || c == 39) = true := by simpa using h
      have h3 : between ⟨c :: r, none, none⟩ (St.at ⟨c :: r, none, none⟩ r) = [c] := by
        simp [between, St.at]
      simp only [Re.run, h', ite_true, List.map_cons, List.map_nil, h3, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append, h, h1]
      rw [show ({ St.at ⟨c :: r, none, none⟩ r with one := some [c] } : St) = ⟨r, some [c], none⟩ from rfl, h2]
      rfl
    · have h' : (c == 34 || c == 39) = false := by simpa using h
      simp only [Re.run, h', Bool.false_eq_true, ite_false, List.map_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, h, h1]
      rfl

/-- **The second alternative of R** (sec-istypescriptsource): the captures of its second group are `tsScript`, in the same order. -/
theorem run_script : Two scriptRe tsScript :=
  two_lit scriptOpen (two_seq (is_plus_cls Pkg00Front03.isWs) (two_seq (is_alt (is_star_cls (· != 62)) is_star_attr) (two_lit langOpen two_lang)))

/-! ## The first alternative -/

theorem reluctant_any (st : St) : ∀ (n : Nat) (s : List Nat), s.length ≤ n →
    ((reluctant (Re.cls fun _ => true).run n (st.at s)).flatMap (Re.lit [45, 45] (.cls (· == 62))).run).head? =
      (afterComment s).map st.at := by
  have h1 : Is (Re.lit [45, 45] (.cls (· == 62))) (eat [45, 45, 62]) :=
    is_congr (is_lit [45, 45] (is_eat1 62)) fun s => by
      match s with
      | [] => rfl
      | [a] => by_cases h : 45 = a <;> simp [eat, h]
      | a :: b :: s =>
        by_cases h : 45 = a
        · by_cases h' : 45 = b
          · subst h h'; simp [eat]
          · subst h; simp [eat, h']
        · simp [eat, h]
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain rfl : s = [] := List.length_eq_zero_iff.mp (by omega)
    simp [reluctant, h1 _, eat, afterComment]
  | succ n ih =>
    intro s hs
    cases s with
    | nil => simp [reluctant, h1 _, eat, afterComment, Re.run]
    | cons c s =>
      have hi := ih s (by simpa using hs)
      have h2 : (Re.cls fun _ => true).run (st.at (c :: s)) = [st.at s] := rfl
      have h3 : reluctant (Re.cls fun _ => true).run (n + 1) (st.at (c :: s)) =
          st.at (c :: s) :: reluctant (Re.cls fun _ => true).run n (st.at s) := by
        simp [reluctant, h2]
      rw [h3, List.flatMap_cons, List.head?_append, hi, h1, at_rest, ← isPrefixOf_eat, afterComment]
      by_cases h : [45, 45, 62].isPrefixOf (c :: s) = true
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- What remains after a comment at the start of a text (sec-istypescriptsource). -/
def comment (s : List Nat) : Option (List Nat) := (eat [60, 33, 45, 45] s).head?.bind afterComment

theorem run_comment (s : List Nat) : (commentRe.run ⟨s, none, none⟩).head? = (comment s).map fun r => ⟨r, none, none⟩ := by
  have lit : ∀ (w : List Nat) (b : Re) (st : St), (Re.lit w b).run st = ((eat w st.rest).map st.at).flatMap b.run := by
    intro w
    induction w with
    | nil => intro b st; simp [Re.lit, eat]
    | cons c w ih =>
      intro b st
      rw [Re.lit, run_seq, is_eat1 c st, List.flatMap_map, ← eat_cons c w, List.flatMap_map, List.flatMap_assoc]
      congr 1; funext x
      rw [ih, List.flatMap_map]; rfl
  unfold commentRe comment
  rw [lit, List.flatMap_map]
  have h : (eat [60, 33, 45, 45] s) = [] ∨ ∃ r, eat [60, 33, 45, 45] s = [r] := by
    rw [← isPrefixOf_eat]; split <;> simp
  rcases h with h | ⟨r, h⟩
  · simp [h]
  · have := reluctant_any ⟨s, none, none⟩ r.length r (Nat.le_refl _)
    rw [h, List.flatMap_singleton, run_seq]
    exact this

/-! ## The algorithm -/

/-- The captured value of the second alternative of R at the start of a text (sec-istypescriptsource step 2.d). -/
def captured (s : List Nat) : Option (List Nat) := (tsScript s).head?

theorem comment_length {s r : List Nat} (h : comment s = some r) : r.length < s.length ∧ s[1]? = some 33 := by
  unfold comment at h
  obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have h3 := eat_mem.mp (List.mem_of_head? h1)
  have h4 : ∀ (s r : List Nat), afterComment s = some r → r.length ≤ s.length := by
    intro s
    induction s with
    | nil => intro r h; cases h
    | cons c s ih =>
      intro r h
      unfold afterComment at h
      split at h
      · cases h; simp; omega
      · have := ih r h; simp; omega
  have := h4 _ _ h2
  subst h3
  simp; omega

theorem captured_start {s v : List Nat} (h : captured s = some v) : ∃ r, s = scriptOpen ++ r := by
  obtain ⟨r, h1, -⟩ := List.mem_flatMap.mp (List.mem_of_head? h)
  exact ⟨r, eat_mem.mp h1⟩

theorem matchAt_comment {s r : List Nat} (h : comment s = some r) : matchAt s = some ⟨r, none, none⟩ := by
  simp [matchAt, R, Re.run, List.head?_append, run_comment, h]

theorem matchAt_script {s : List Nat} (h : comment s = none) :
    (matchAt s).map (·.two) = (captured s).map some := by
  simp only [matchAt, R, Re.run, List.head?_append, run_comment, h, Option.map_none, Option.none_or]
  rw [← List.head?_map, run_script s, List.head?_map]; rfl

/-- A step of `isTsFrom` (sec-istypescriptsource). -/
theorem isTsFrom_step (n c : Nat) (s : List Nat) : isTsFrom (n + 1) (c :: s) =
    match comment (c :: s) with
    | some r => isTsFrom n r
    | none => match captured (c :: s) with
      | some v => v == [116, 115]
      | none => isTsFrom n s := by
  rw [isTsFrom]; rfl

/-- The bound does not matter (sec-istypescriptsource). -/
theorem isTsFrom_enough : ∀ (n m : Nat) (s : List Nat), s.length ≤ n → s.length ≤ m → isTsFrom n s = isTsFrom m s := by
  intro n
  induction n with
  | zero =>
    intro m s h1 _
    obtain rfl : s = [] := List.length_eq_zero_iff.mp (by omega)
    cases m <;> rfl
  | succ n ih =>
    intro m s h1 h2
    cases s with
    | nil => cases m <;> rfl
    | cons c s =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at h2; omega⟩
      simp only [List.length_cons] at h1 h2
      rw [isTsFrom_step, isTsFrom_step]
      cases h : comment (c :: s) with
      | some r =>
        have := (comment_length h).1
        simp only [List.length_cons] at this
        exact ih m r (by omega) (by omega)
      | none =>
        simp only
        cases captured (c :: s) with
        | some v => rfl
        | none => exact ih m s (by omega) (by omega)

theorem isTs_step (c : Nat) (s : List Nat) : isTs (c :: s) =
    match comment (c :: s) with
    | some r => isTs r
    | none => match captured (c :: s) with
      | some v => v == [116, 115]
      | none => isTs s := by
  unfold isTs
  rw [List.length_cons, isTsFrom_step]
  cases h : comment (c :: s) with
  | some r =>
    have := (comment_length h).1
    simp only [List.length_cons] at this
    exact isTsFrom_enough _ _ _ (by omega) (Nat.le_refl _)
  | none => rfl

theorem greedy_rest (f : St → List St) (h : ∀ s t, t ∈ f s → t.rest.length ≤ s.rest.length) : ∀ (n : Nat) (s t : St),
    t ∈ greedy f n s → t.rest.length ≤ s.rest.length := by
  intro n
  induction n with
  | zero => intro s t ht; simp only [greedy, List.mem_singleton] at ht; rw [ht]; exact Nat.le_refl _
  | succ n ih =>
    intro s t ht
    simp only [greedy, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_singleton] at ht
    rcases ht with ⟨u, ⟨h1, -⟩, h2⟩ | rfl
    · exact Nat.le_trans (ih u t h2) (h s u h1)
    · exact Nat.le_refl _

theorem reluctant_rest (f : St → List St) (h : ∀ s t, t ∈ f s → t.rest.length ≤ s.rest.length) : ∀ (n : Nat) (s t : St),
    t ∈ reluctant f n s → t.rest.length ≤ s.rest.length := by
  intro n
  induction n with
  | zero => intro s t ht; simp only [reluctant, List.mem_singleton] at ht; rw [ht]; exact Nat.le_refl _
  | succ n ih =>
    intro s t ht
    simp only [reluctant, List.mem_cons, List.mem_flatMap, List.mem_filter] at ht
    rcases ht with rfl | ⟨u, ⟨h1, -⟩, h2⟩
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih u t h2) (h s u h1)

/-- A pattern only consumes text. -/
theorem run_rest_le : ∀ (a : Re) (s t : St), t ∈ a.run s → t.rest.length ≤ s.rest.length := by
  intro a
  induction a with
  | cls p =>
    intro s t h
    simp only [Re.run] at h
    split at h
    · cases h
    · rename_i c r hr
      split at h
      · rw [List.mem_singleton.mp h, hr]; simp
      · cases h
  | seq a b iha ihb =>
    intro s t h
    obtain ⟨u, h1, h2⟩ := List.mem_flatMap.mp h
    exact Nat.le_trans (ihb u t h2) (iha s u h1)
  | alt a b iha ihb => intro s t h; exact (List.mem_append.mp h).elim (iha s t) (ihb s t)
  | star a ih => intro s t h; exact greedy_rest _ ih _ s t h
  | lazy a ih => intro s t h; exact reluctant_rest _ ih _ s t h
  | opt a ih =>
    intro s t h
    rcases List.mem_append.mp h with h | h
    · exact ih s t h
    · rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | group1 a ih | group2 a ih =>
    intro s t h
    obtain ⟨u, h1, rfl⟩ := List.mem_map.mp h
    exact ih s u h1
  | back1 =>
    intro s t h
    simp only [Re.run] at h
    split at h
    · rw [List.mem_singleton.mp h]; exact Nat.le_refl _
    · split at h
      · rw [List.mem_singleton.mp h]; simp
      · cases h

theorem run_script_shorter {s : List Nat} {m : St} (h1 : comment s = none) (h2 : matchAt s = some m) :
    ∃ r, s = scriptOpen ++ r ∧ m.rest.length ≤ r.length := by
  have h3 : m ∈ scriptRe.run ⟨s, none, none⟩ := by
    simp only [matchAt, R, Re.run, List.head?_append, run_comment, h1, Option.map_none, Option.none_or] at h2
    exact List.mem_of_head? h2
  have lit : ∀ (w : List Nat) (b : Re) (st t : St), t ∈ (Re.lit w b).run st → ∃ r, st.rest = w ++ r ∧ t.rest.length ≤ r.length := by
    intro w
    induction w with
    | nil => intro b st t h; exact ⟨st.rest, rfl, run_rest_le b st t h⟩
    | cons c w ih =>
      intro b st t h
      obtain ⟨u, h4, h5⟩ := List.mem_flatMap.mp h
      rw [is_eat1 c st] at h4
      obtain ⟨r, h6, rfl⟩ := List.mem_map.mp h4
      obtain ⟨r', h7, h8⟩ := ih b _ t h5
      refine ⟨r', ?_, h8⟩
      rw [eat_mem.mp h6]
      simpa using h7
  exact lit _ _ _ _ h3

theorem detect_eq : ∀ (n : Nat) (s : List Nat), s.length < n → detect n s = isTs s := by
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s
    induction s with
    | nil => intro _; rfl
    | cons c s ihs =>
      intro hn
      simp only [List.length_cons] at hn
      rw [isTs_step]
      cases h : comment (c :: s) with
      | some r =>
        have hl := comment_length h
        simp only [List.length_cons] at hl
        have hm : (between ⟨c :: s, none, none⟩ ⟨r, none, none⟩)[1]? ≠ some 115 := by
          unfold between
          rw [List.getElem?_take]
          split
          · simp [hl.2]
          · simp
        simp only [detect, exec, matchAt_comment h, hm, ite_false]
        exact ih r (by omega)
      | none =>
        have hs := matchAt_script h
        cases hc : captured (c :: s) with
        | some v =>
          rw [hc] at hs
          obtain ⟨m, hm, hv⟩ := Option.map_eq_some_iff.mp hs
          obtain ⟨r, h1, h2⟩ := run_script_shorter h hm
          have h3 : (between ⟨c :: s, none, none⟩ m)[1]? = some 115 := by
            unfold between
            rw [List.getElem?_take, h1]
            have : 1 < (scriptOpen ++ r).length - m.rest.length := by simp [scriptOpen]; omega
            rw [ite_eq_left this]; rfl
          simp only [detect, exec, hm, h3, ite_true, hv]
          rfl
        | none =>
          rw [hc] at hs
          have hm : matchAt (c :: s) = none := by simpa using hs
          have := ihs (by omega)
          simp only [detect, exec, hm]
          simp only [detect] at this
          exact this

/-- **`isTs` is IsTypeScriptSource** (sec-istypescriptsource): the function that the front end runs is the algorithm of the
    clause, with the regular expression R matched as ECMA-262 does, for every text. -/
theorem isTs_eq (s : List Nat) : isTypeScriptSource s = isTs s := detect_eq _ s (Nat.lt_succ_self _)

end SvelteSyntax.Pkg01SourceText08
