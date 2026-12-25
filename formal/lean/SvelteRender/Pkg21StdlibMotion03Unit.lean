/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-03 (sec-splitcssunit): the results of
  SplitCssUnit, for every decimal numeral, unit and surrounding white space. The function is the
  regular expression of the clause under the backtracking semantics of ECMA-262, and `parseFloat`.
-/
import SvelteRender.Pkg21StdlibMotion03

namespace SvelteRender
namespace Pkg21StdlibMotion03

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl toDbl)

/-- A greedy `*` takes the longest run of its class if the rest of the pattern then matches; the
    shorter runs are not tried. (sec-splitcssunit) -/
theorem star_run {p : Char → Bool} {k : List Char → List Char → Option (List (List Char))} {r : List (List Char)} :
    ∀ (run acc post : List Char), (∀ c ∈ run, p c = true) → (∀ c, post.head? = some c → p c = false) →
      k (acc ++ run) post = some r → star p k acc (run ++ post) = some r
  | [], acc, [], _, _, h => by simpa [star] using h
  | [], acc, c :: post, _, h2, h => by
    have := h2 c rfl
    simpa [star, this] using h
  | c :: run, acc, post, h1, h2, h => by
    have h' := star_run run (acc ++ [c]) post (fun x hx => h1 x (by simp [hx])) h2 (by simpa using h)
    simp [star, h1 c (by simp), h']

/-- A decimal numeral as written (lib.transition.css-unit): an optional minus sign, digits, and an
    optional point with digits, with at least one digit. -/
structure Numeral where
  neg : Bool
  ip : List Char
  point : Bool
  fp : List Char

namespace Numeral

/-- The digits are digits, there is at least one, and digits after the point need a point.
    (lib.transition.css-unit) -/
def Wf (N : Numeral) : Prop :=
  (∀ c ∈ N.ip, isDig c = true) ∧ (∀ c ∈ N.fp, isDig c = true) ∧ (N.point = false → N.fp = []) ∧ (N.ip ≠ [] ∨ N.fp ≠ [])

/-- The numeral without its sign. (lib.transition.css-unit) -/
def mantissa (N : Numeral) : List Char := N.ip ++ if N.point then '.' :: N.fp else []

/-- The characters of the numeral. (lib.transition.css-unit) -/
def chars (N : Numeral) : List Char := (if N.neg then ['-'] else []) ++ N.mantissa

/-- The Number that the numeral stands for (lib.transition.css-unit): its digits as an integer, divided by 10
    for each digit after the point, rounded to a double; -0 for a negative zero. -/
def value (N : Numeral) : Dbl :=
  let q : Rat := (natOf (N.ip ++ N.fp) : Rat) / 10 ^ N.fp.length
  toDbl N.neg (if N.neg then -q else q)

end Numeral

/-- What may follow a numeral as its unit: characters that are not white space, of which the first
    is not a digit or a point (it would belong to the numeral). (lib.transition.css-unit) -/
def IsUnit (u : List Char) : Prop :=
  (∀ c ∈ u, isWs c = false) ∧ ∀ c, u.head? = some c → isDig c = false ∧ c ≠ '.'

theorem isWs_dig {c : Char} (h : isDig c = true) : isWs c = false := by
  simp only [isDig, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
  have a : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := h
  simp only [isWs, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Bool.and_eq_false_iff]
  omega

theorem ne_minus {c : Char} (h : isDig c = true) : c ≠ '-' := by rintro rfl; revert h; decide

/-- The regular expression on white space, a numeral, a unit and white space: the pieces are the
    sign, the numeral and the unit. (sec-splitcssunit) -/
theorem match_unit (w1 w2 : List Char) (N : Numeral) (u : List Char) (hN : N.Wf) (hu : IsUnit u)
    (h1 : ∀ c ∈ w1, isWs c = true) (h2 : ∀ c ∈ w2, isWs c = true) :
    matchAll unitRe (w1 ++ (N.chars ++ (u ++ w2))) = some [w1, if N.neg then ['-'] else [], N.mantissa, u, w2] := by
  obtain ⟨d1, d2, _, d4⟩ := hN
  -- the characters of the mantissa
  have hm : ∀ c ∈ N.mantissa, Cls.digitDot.has c = true := by
    intro c hc
    simp only [Numeral.mantissa, List.mem_append] at hc
    rcases hc with hc | hc
    · simp [Cls.has, d1 c hc]
    · split at hc
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · rfl
        · simp [Cls.has, d2 c hc]
      · simp at hc
  have hne : N.mantissa ≠ [] := by
    intro h
    simp only [Numeral.mantissa, List.append_eq_nil_iff] at h
    rcases d4 with d | d
    · exact d h.1
    · by_cases hp : N.point <;> simp_all
  have dws : ∀ c, Cls.digitDot.has c = true → isWs c = false := by
    intro c h
    simp only [Cls.has, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | rfl
    · exact isWs_dig h
    · decide
  have dm : ∀ c, Cls.digitDot.has c = true → c ≠ '-' := by
    intro c h
    simp only [Cls.has, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | rfl
    · exact ne_minus h
    · decide
  -- the last two pieces
  have s5 : matchAll [(.star, .ws)] w2 = some [w2] := by
    simp only [matchAll]
    have := star_run (p := Cls.ws.has) (k := fun a rest => (matchAll [] rest).map (a :: ·)) (r := [w2]) w2 [] []
      h2 (by simp) (by simp [matchAll])
    simpa [matchAll] using this
  have s4 : matchAll [(.star, .nonWs), (.star, .ws)] (u ++ w2) = some [u, w2] := by
    rw [matchAll]
    refine star_run u [] w2 (fun c hc => by simp [Cls.has, hu.1 c hc]) (fun c hc => ?_) (by simp [s5])
    have : c ∈ w2 := List.mem_of_mem_head? (by simp [hc])
    simp [Cls.has, h2 c this]
  have s3 : matchAll [(.plus, .digitDot), (.star, .nonWs), (.star, .ws)] (N.mantissa ++ (u ++ w2)) = some [N.mantissa, u, w2] := by
    obtain ⟨c, m, e⟩ := List.exists_cons_of_ne_nil hne
    rw [e] at hm ⊢
    simp only [List.cons_append]
    rw [matchAll]
    simp only [hm c (by simp), ite_true]
    refine star_run m [c] (u ++ w2) (fun x hx => hm x (by simp [hx])) (fun x hx => ?_) (by simp [s4])
    cases u with
    | nil =>
      have : x ∈ w2 := List.mem_of_mem_head? (by simpa using hx)
      have hw := h2 x this
      cases hd : Cls.digitDot.has x with
      | false => rfl
      | true => rw [dws x hd] at hw; cases hw
    | cons y u =>
      have : y = x := by simpa using hx
      subst this
      have := hu.2 y rfl
      simp [Cls.has, this.1, this.2]
  have s2 : matchAll [(.opt, .minus), (.plus, .digitDot), (.star, .nonWs), (.star, .ws)] (N.chars ++ (u ++ w2)) =
      some [if N.neg then ['-'] else [], N.mantissa, u, w2] := by
    cases hn : N.neg with
    | true =>
      simp only [Numeral.chars, hn, ite_true, List.cons_append, List.nil_append]
      rw [matchAll]
      simp [Cls.has, s3]
    | false =>
      obtain ⟨c, m, e⟩ := List.exists_cons_of_ne_nil hne
      have hc : c ≠ '-' := dm c (hm c (by simp [e]))
      simp only [Numeral.chars, hn, Bool.false_eq_true, ite_false, List.nil_append]
      rw [e] at s3 ⊢
      simp only [List.cons_append] at s3 ⊢
      rw [matchAll]
      simp [Cls.has, hc, s3]
  rw [unitRe, matchAll]
  refine star_run w1 [] (N.chars ++ (u ++ w2)) h1 (fun c hc => ?_) (by simp [s2])
  obtain ⟨d, m, e⟩ := List.exists_cons_of_ne_nil hne
  cases hn : N.neg with
  | true =>
    have : c = '-' := by simpa [Numeral.chars, hn, eq_comm] using hc
    subst this; decide
  | false =>
    have : d = c := by simpa [Numeral.chars, hn, e] using hc
    subst this
    exact dws d (hm d (by simp [e]))

theorem takeWhile_all {p : Char → Bool} : ∀ (l r : List Char), (∀ c ∈ l, p c = true) → (∀ c, r.head? = some c → p c = false) →
    (l ++ r).takeWhile p = l ∧ (l ++ r).dropWhile p = r
  | [], [], _, _ => by simp
  | [], c :: r, _, h => by simp [h c rfl]
  | c :: l, r, h1, h2 => by
    have := takeWhile_all l r (fun x hx => h1 x (by simp [hx])) h2
    simp [h1 c (by simp), this]

/-- `parseFloat` of a numeral is the Number that it stands for. (sec-splitcssunit) -/
theorem parseFloat_numeral (N : Numeral) (hN : N.Wf) : parseFloat N.chars = N.value := by
  obtain ⟨d1, d2, d3, d4⟩ := hN
  have hw : N.chars.dropWhile isWs = N.chars := by
    have : ∀ c, N.chars.head? = some c → isWs c = false := by
      intro c hc
      cases hn : N.neg with
      | true =>
        have : c = '-' := by simpa [Numeral.chars, hn, eq_comm] using hc
        subst this; decide
      | false =>
        have hc : c ∈ N.mantissa := List.mem_of_mem_head? (by simpa [Numeral.chars, hn] using hc)
        simp only [Numeral.mantissa, List.mem_append] at hc
        rcases hc with hc | hc
        · exact isWs_dig (d1 c hc)
        · split at hc
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · decide
            · exact isWs_dig (d2 c hc)
          · simp at hc
    simpa using (takeWhile_all (p := isWs) [] N.chars (by simp) this).2
  have hdot : ∀ c, (if N.point then '.' :: N.fp else ([] : List Char)).head? = some c → isDig c = false := by
    intro c hc
    cases hp : N.point with
    | true => have : c = '.' := by simpa [hp, eq_comm] using hc
              subst this; decide
    | false => simp [hp] at hc
  obtain ⟨t1, t2⟩ := takeWhile_all N.ip (if N.point then '.' :: N.fp else []) d1 hdot
  obtain ⟨t3, t4⟩ := takeWhile_all N.fp [] d2 (by simp)
  simp only [List.append_nil] at t3 t4
  -- the sign
  have hsign : (N.chars.head? == some '-') = N.neg ∧
      (if (N.chars.head? == some '-') || N.chars.head? == some '+' then N.chars.drop 1 else N.chars) = N.mantissa := by
    cases hn : N.neg with
    | true => simp [Numeral.chars, hn]
    | false =>
      have : ∀ c, N.mantissa.head? = some c → c ≠ '-' ∧ c ≠ '+' := by
        intro c hc
        have hc := List.mem_of_mem_head? hc
        simp only [Numeral.mantissa, List.mem_append] at hc
        have dg : ∀ c, isDig c = true → c ≠ '-' ∧ c ≠ '+' := by
          intro c h; constructor <;> (rintro rfl; revert h; decide)
        rcases hc with hc | hc
        · exact dg c (d1 c hc)
        · split at hc
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · decide
            · exact dg c (d2 c hc)
          · simp at hc
      have e : N.chars = N.mantissa := by simp [Numeral.chars, hn]
      rw [e]
      cases hh : N.mantissa.head? with
      | none => simp
      | some c => have := this c hh; simp [this.1, this.2]
  have hinf : ("Infinity".toList).isPrefixOf N.mantissa = false := by
    have hI : "Infinity".toList = 'I' :: "nfinity".toList := by decide
    rw [hI]
    cases hh : N.mantissa with
    | nil => rfl
    | cons c m =>
      have hc : c ∈ N.mantissa := by simp [hh]
      have : ('I' == c) = false := by
        simp only [Numeral.mantissa, List.mem_append] at hc
        have dg : ∀ c, isDig c = true → ('I' == c) = false := by
          intro c h
          cases he : ('I' == c) with
          | false => rfl
          | true => have := eq_of_beq he; subst this; revert h; decide
        rcases hc with hc | hc
        · exact dg c (d1 c hc)
        · split at hc
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · decide
            · exact dg c (d2 c hc)
          · simp at hc
      simp [List.isPrefixOf, this]
  have hexp : expPart [] = 0 := rfl
  have hz : (10 : Rat) ^ (0 : Int) = 1 := by decide +kernel
  have hemp : (N.ip.isEmpty && N.fp.isEmpty) = false := by
    rcases d4 with d | d <;> simp [d]
  unfold parseFloat
  simp only [hw, hsign.1]
  rw [hsign.1] at hsign
  simp only [hsign.2, hinf, Bool.false_eq_true, ite_false]
  have m1 : N.mantissa.takeWhile isDig = N.ip := t1
  have m2 : N.mantissa.dropWhile isDig = if N.point then '.' :: N.fp else [] := t2
  rw [m1, m2]
  cases hp : N.point with
  | true =>
    simp [t3, t4, hexp, decimal, Numeral.value, hz, Rat.mul_one]
    intro a b
    simp [a, b] at hemp
  | false =>
    have hf := d3 hp
    have hi : N.ip ≠ [] := by rcases d4 with d | d <;> simp_all
    simp [hexp, decimal, Numeral.value, hz, hf, hi, Rat.mul_one]

/-- The text of a length: white space, a numeral, a unit, white space. (lib.transition.css-unit) -/
def lengthText (w1 w2 : List Char) (N : Numeral) (u : List Char) : String :=
  String.ofList (w1 ++ (N.chars ++ (u ++ w2)))

/-- lib.transition.css-unit, for the function SplitCssUnit: a Number is used in pixels; a String that is a
    numeral with a unit, with or without white space around it, gives the Number of the numeral and
    that unit, and one without a unit gives pixels. For every such String. -/
theorem split_unit :
    (∀ d : Dbl, splitCssUnit (.num d) = (.num d, "px")) ∧
    ∀ (w1 w2 : List Char) (N : Numeral) (u : List Char), N.Wf → IsUnit u →
      (∀ c ∈ w1, isWs c = true) → (∀ c ∈ w2, isWs c = true) →
      splitCssUnit (.str (lengthText w1 w2 N u)) = (.num N.value, if u = [] then "px" else String.ofList u) := by
  refine ⟨fun _ => rfl, fun w1 w2 N u hN hu h1 h2 => ?_⟩
  have e : (if N.neg then ['-'] else []) ++ N.mantissa = N.chars := rfl
  simp only [splitCssUnit, lengthText, String.toList_ofList, match_unit w1 w2 N u hN hu h1 h2, e, parseFloat_numeral N hN]
  cases u <;> simp

end Pkg21StdlibMotion03
end SvelteRender
