/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: `svelte:window`, `svelte:document` and `svelte:body` have no nodes
  on the client (svelte-window.no-output). An instance of a template, without its instances of these elements (`cutL`), is
  the instance of the template without these elements (`dropL`): created, hydrated and updated with the same operations,
  so the document is the same, node by node.
-/
import SvelteSSR.Pkg16SpecialElements07Upd

namespace SvelteSSR.Pkg16SpecialElements07

mutual
/-- An instance without the instances of `svelte:window`, `svelte:document` and `svelte:body` elements in it (these have
    no instances in them). -/
def cutI : Inst → List Inst
  | .mk k cs => match k with
    | .glob g its vs => match cs with
      | [] => []
      | c :: cs => [.mk (.glob g its vs) (cutI c ++ cutL cs)]
    | .block o c e body => [.mk (.block o c e fun k => dropL (body k)) (cutL cs)]
    | k => [.mk k (cutL cs)]
/-- `cutI` for a list. -/
def cutL : List Inst → List Inst
  | [] => []
  | i :: is => cutI i ++ cutL is
end

theorem cutL_append : ∀ (a b : List Inst), cutL (a ++ b) = cutL a ++ cutL b
  | [], _ => rfl
  | x :: a, b => by simp [cutL, cutL_append a b]

/-- An instance is cut to nothing, and it has nothing, or to one instance. -/
theorem cut_form (i : Inst) : (cutI i = [] ∧ i.key = none) ∨ ∃ i', cutI i = [i'] ∧ i'.key = i.key := by
  obtain ⟨k, cs⟩ := i
  cases k <;> cases cs <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, rfl, rfl⟩

theorem cutL_one {i j : Inst} (h : cutI i = [j]) : cutL [i] = [j] := by simp [cutL, h]

mutual
theorem cut_same1 : ∀ (i : Inst), shapeL (cutI i) = shape i ∧ segsL (cutI i) = segs i ∧ duesL (cutI i) = dues i
  | .mk k cs => by
    obtain ⟨h1, h2, h3⟩ := cut_same cs
    cases k <;> first
      | (cases cs with
        | nil => simp [cutI, shapeL, shape, segsL, segs, duesL, dues, Kind.wrap, Kind.sgs]
        | cons c cs =>
          simp only [cutL] at h1 h2 h3
          simp [cutI, shapeL, shape, segsL, segs, duesL, dues, h2, h3, Kind.wrap, Kind.sgs]; done)
      | simp [cutI, shapeL, shape, segsL, segs, duesL, dues, h1, h2, h3, Kind.wrap, Kind.sgs]
/-- The nodes, the head content and the title effects do not change. -/
theorem cut_same : ∀ (is : List Inst), shapeL (cutL is) = shapeL is ∧ segsL (cutL is) = segsL is ∧ duesL (cutL is) = duesL is
  | [] => ⟨rfl, rfl, rfl⟩
  | i :: is => by
    obtain ⟨h1, h2, h3⟩ := cut_same1 i
    obtain ⟨g1, g2, g3⟩ := cut_same is
    have d : ∀ a b : List Inst, duesL (a ++ b) = duesL a ++ duesL b := fun a b => by
      induction a with
      | nil => rfl
      | cons x a ih => simp [duesL, ih]
    simp [cutL, shapeL_append, segsL_append, d, shapeL, segsL, duesL, h1, h2, h3, g1, g2, g3]
end

/-! ## Creation -/

theorem titles_drop (E : Env) : ∀ ns, mkTitles E (dropL ns) = mkTitles E ns
  | [] => rfl
  | n :: ns => by cases n <;> simp [dropL, dropN, mkTitles, titles_drop E ns]

theorem titles_cut (E : Env) : ∀ ns, cutL (mkTitles E ns) = mkTitles E ns
  | [] => rfl
  | n :: ns => by cases n <;> simp [mkTitles, cutL, cutI, titles_cut E ns]

/-- The same creation, cut. -/
def cut2 (r : List Inst × Nat) : List Inst × Nat := (cutL r.1, r.2)

theorem mkKeys_cut {f g : Nat → Nat → List Inst × Nat} (h : ∀ k n, g k n = cut2 (f k n)) : ∀ ks n, mkKeys g ks n = cut2 (mkKeys f ks n)
  | [], _ => rfl
  | k :: ks, n => by simp [mkKeys, h, cut2, mkKeys_cut h ks, cutL, cutI]

mutual
theorem mkN_drop (E : Env) : ∀ (x : Node) (ys : List Node) (n : Nat), mkL E (dropN x ++ ys) n =
    (cutL (mkN E x n).1 ++ (mkL E ys (mkN E x n).2).1, (mkL E ys (mkN E x n).2).2)
  | .text _, ys, n => rfl
  | .el tag ats cs, ys, n => by simp [dropN, mkL, mkN, mkL_drop E cs, cut2, cutL, cutI]
  | .html _, ys, n => rfl
  | .title _, ys, n => rfl
  | .block e body, ys, n => by
    have := fun k n => mkL_drop E (body k) n
    simp only [dropN, List.cons_append, List.nil_append, mkL, mkN]
    rw [mkKeys_cut (f := fun k m => ((mkL E (body k) m).1 ++ mkTitles E (body k), (mkL E (body k) m).2))
      fun k n => by simp [this, cut2, titles_drop, cutL_append, titles_cut]]
    simp [cut2, cutL, cutI]
  | .comp h body, ys, n => by
    simp [dropN, mkL, mkN, mkH_drop E h body, mkL_drop E body, cut2, cutL, cutI, cutL_append]
  | .head _, ys, n => rfl
  | .glob _ _, ys, n => rfl
/-- **Creation without these elements** gives the same nodes, with the same identities. -/
theorem mkL_drop (E : Env) : ∀ (xs : List Node) (n : Nat), mkL E (dropL xs) n = cut2 (mkL E xs n)
  | [], _ => rfl
  | x :: xs, n => by rw [dropL, mkN_drop E x, mkL_drop E xs]; simp [mkL, cut2, cutL_append]
theorem mkH_drop (E : Env) (h : Str) : ∀ (xs : List Node) (n : Nat), mkH E h (dropL xs) n = cut2 (mkH E h xs n)
  | [], _ => rfl
  | .head content :: xs, n => by
    simp [dropL, dropN, mkH, mkL_drop E content, mkH_drop E h xs, cut2, cutL, cutI, cutL_append, titles_drop, titles_cut]
  | .text _ :: xs, n | .el .. :: xs, n | .html _ :: xs, n | .title _ :: xs, n | .block .. :: xs, n | .comp .. :: xs, n
  | .glob .. :: xs, n => by simp only [dropL, dropN, List.cons_append, List.nil_append, mkH, mkH_drop E h xs n]
end

/-! ## Hydration -/

/-- The same claim, cut. -/
def Cl.cut (r : Cl) : Cl := { r with is := cutL r.is }

theorem claimKeys_cut {f g : Nat → List DN → List DN → Nat → Option Cl} (h : ∀ k c d n, g k c d n = (f k c d n).map Cl.cut) :
    ∀ ks c d n, claimKeys g ks c d n = (claimKeys f ks c d n).map Cl.cut
  | [], _, _, _ => rfl
  | k :: ks, c, d, n => by
    cases c with
    | nil => rfl
    | cons x c =>
      cases x with
      | com a s =>
        simp only [claimKeys]
        split
        · rw [h]
          cases f k c d n with
          | none => rfl
          | some r =>
            simp only [Option.map_some, Option.bind_some, Cl.cut, claimKeys_cut h ks]
            cases claimKeys f ks r.cur r.hd r.n <;> simp [Cl.cut, cutL, cutI]
        · rfl
      | _ => rfl

theorem newKeys_cut {f g : Nat → List DN → Nat → Option Cl} (h : ∀ k d n, g k d n = (f k d n).map Cl.cut) :
    ∀ ks d n, newKeys g ks d n = (newKeys f ks d n).map Cl.cut
  | [], _, _ => rfl
  | k :: ks, d, n => by
    simp only [newKeys, h]
    cases f k d (n + 1) with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some, Cl.cut, newKeys_cut h ks]
      cases newKeys f ks r.hd r.n <;> simp [Cl.cut, cutL, cutI]

theorem endsWith_cut {m : Str} {r : Cl} {f g : Nat → List DN → Cl} (h : ∀ c d, g c d = (f c d).cut) :
    endsWith m r.cut g = (endsWith m r f).map Cl.cut := by
  obtain ⟨is, cur, ops, hd, n⟩ := r
  cases cur with
  | nil => rfl
  | cons x cur =>
    cases x with
    | com c s => simp only [endsWith, Cl.cut, h]; split <;> rfl
    | _ => rfl

/-- One claim, then others. -/
def two (a : Option Cl) (g : Cl → Option Cl) : Option Cl := a.bind fun a => (g a).map fun b => ⟨a.is ++ b.is, b.cur, a.ops ++ b.ops, b.hd, b.n⟩

theorem two_nil (g : List DN → List DN → Nat → Option Cl) (c d : List DN) (n : Nat) (is : List Inst) :
    two (some ⟨is, c, [], d, n⟩) (fun a => g a.cur a.hd a.n) = (g c d n).map fun b => { b with is := is ++ b.is } := by
  simp [two]

theorem claimL_cons (E : Env) (x : Node) (xs : List Node) (c d : List DN) (n : Nat) :
    claimL E (x :: xs) c d n = two (claimN E x c d n) fun a => claimL E xs a.cur a.hd a.n := rfl

theorem two_cut {a b : Option Cl} {f g : Cl → Option Cl} (h : b = a.map Cl.cut) (h2 : ∀ r, g r.cut = (f r).map Cl.cut) : two b g = (two a f).map Cl.cut := by
  subst h
  cases a with
  | none => rfl
  | some r =>
    simp only [two, Option.map_some, Option.bind_some, h2]
    cases f r <;> simp [Cl.cut, cutL_append]

mutual
theorem claimN_drop (E : Env) : ∀ (x : Node) (c d : List DN) (n : Nat), claimL E (dropN x) c d n = (claimN E x c d n).map Cl.cut
  | .text p, c, d, n => by
    have : cutL [Inst.mk (.text 0 0 p []) []] = [Inst.mk (.text 0 0 p []) []] := rfl
    simp only [dropN, claimL]
    cases e : claimN E (.text p) c d n with
    | none => rfl
    | some r =>
      have : ∃ o i s, r.is = [.mk (.text o i p s) []] := by
        simp only [claimN] at e
        split at e
        · split at e
          · split at e <;> cases e <;> exact ⟨_, _, _, rfl⟩
          · cases e
        · cases e
      obtain ⟨o, i, s, h⟩ := this
      simp [Cl.cut, h, cutL, cutI]
  | .el tag ats cs, c, d, n => by
    simp only [dropN, claimL, claimN]
    cases c with
    | nil => rfl
    | cons x c =>
      cases x with
      | el i t as ks =>
        simp only
        split
        · rw [claimL_drop E cs]
          cases claimL E cs ks d n with
          | none => rfl
          | some r => obtain ⟨is, cur, ops, hd, m⟩ := r; cases cur <;> simp [Cl.cut, cutL, cutI]
        · rfl
      | _ => rfl
  | .html e, c, d, n => by
    simp only [dropN, claimL, claimN]
    cases c with
    | nil => rfl
    | cons x c =>
      cases x with
      | com i t =>
        simp only
        split
        · cases findM hC c <;> simp [Cl.cut, cutL, cutI]
        · rfl
      | _ => rfl
  | .title _, c, d, n => by simp [dropN, claimL, claimN, Cl.cut, cutL]
  | .block e body, c, d, n => by
    simp only [dropN, claimL, claimN]
    cases c with
    | nil => rfl
    | cons x c =>
      cases x with
      | com i t =>
        simp only
        split
        · rw [claimKeys_cut (f := fun k cur hd n => (claimL E (body k) cur hd n).map fun r => { r with is := r.is ++ mkTitles E (body k) })
            fun k c d n => by
              rw [claimL_drop E (body k)]
              cases claimL E (body k) c d n <;> simp [Cl.cut, titles_drop, cutL_append, titles_cut]]
          cases claimKeys (fun k cur hd n => (claimL E (body k) cur hd n).map fun r => { r with is := r.is ++ mkTitles E (body k) }) (keys E e) c d n with
          | none => rfl
          | some r =>
            simp only [Option.map_some, Option.bind_some]
            rw [endsWith_cut (f := fun c cur => { r with is := [.mk (.block i c e body) r.is], cur := cur }) fun c d => by simp [Cl.cut, cutL, cutI]]
            cases endsWith bC r fun c cur => { r with is := [.mk (.block i c e body) r.is], cur := cur } <;> simp [Cl.cut]
        · rfl
      | _ => rfl
  | .comp h body, c, d, n => by
    simp only [dropN, claimL, claimN]
    cases c with
    | nil => rfl
    | cons x c =>
      cases x with
      | com i t =>
        simp only
        split
        · rw [claimH_drop E h body]
          cases claimH E h body d n with
          | none => rfl
          | some a =>
            simp only [Option.map_some, Option.bind_some, Cl.cut]
            rw [claimL_drop E body]
            cases claimL E body c a.hd a.n with
            | none => rfl
            | some r =>
              simp only [Option.map_some, Option.bind_some]
              rw [endsWith_cut (f := fun c cur => ⟨[.mk (.comp i c) (a.is ++ r.is)], cur, a.ops ++ r.ops, r.hd, r.n⟩)
                fun c d => by simp [Cl.cut, cutL, cutI, cutL_append]]
              cases endsWith cC r fun c cur => ⟨[.mk (.comp i c) (a.is ++ r.is)], cur, a.ops ++ r.ops, r.hd, r.n⟩ <;> simp [Cl.cut]
        · rfl
      | _ => rfl
  | .head _, c, d, n => by simp [dropN, claimL, claimN, Cl.cut, cutL]
  | .glob _ _, c, d, n => by simp [dropN, claimL, claimN, Cl.cut, cutL, cutI]
/-- **Hydration without these elements** claims the same nodes and performs the same operations. -/
theorem claimL_drop (E : Env) : ∀ (xs : List Node) (c d : List DN) (n : Nat), claimL E (dropL xs) c d n = (claimL E xs c d n).map Cl.cut
  | [], _, _, _ => rfl
  | x :: xs, c, d, n => by
    have ap : ∀ (as bs : List Node) c d n, claimL E (as ++ bs) c d n = two (claimL E as c d n) fun a => claimL E bs a.cur a.hd a.n := by
      intro as bs
      induction as with
      | nil => intro c d n; simp [claimL, two]
      | cons y as ih =>
        intro c d n
        rw [List.cons_append, claimL_cons, claimL_cons]
        simp only [two, ih]
        cases claimN E y c d n with
        | none => rfl
        | some r =>
          simp only [Option.bind_some]
          cases claimL E as r.cur r.hd r.n with
          | none => rfl
          | some s => simp only [Option.map_some, Option.bind_some]; cases claimL E bs s.cur s.hd s.n <;> simp
    rw [dropL, ap, claimL_cons]
    exact two_cut (claimN_drop E x c d n) fun r => claimL_drop E xs r.cur r.hd r.n
theorem newN_drop (E : Env) : ∀ (x : Node) (d : List DN) (n : Nat), newL E (dropN x) d n = (newN E x d n).map Cl.cut
  | .text p, d, n => by simp [dropN, newL, newN, Cl.cut, cutL, cutI]
  | .el tag ats cs, d, n => by
    simp only [dropN, newL, newN]
    rw [newL_drop E cs]
    cases newL E cs d (n + 1) <;> simp [Cl.cut, cutL, cutI]
  | .html e, d, n => by simp [dropN, newL, newN, Cl.cut, cutL, cutI]
  | .title _, d, n => by simp [dropN, newL, newN, Cl.cut, cutL]
  | .block e body, d, n => by
    simp only [dropN, newL, newN]
    rw [newKeys_cut (f := fun k hd n => (newL E (body k) hd n).map fun r => { r with is := r.is ++ mkTitles E (body k) })
      fun k d n => by
        rw [newL_drop E (body k)]
        cases newL E (body k) d n <;> simp [Cl.cut, titles_drop, cutL_append, titles_cut]]
    cases newKeys (fun k hd n => (newL E (body k) hd n).map fun r => { r with is := r.is ++ mkTitles E (body k) }) (keys E e) d (n + 2) <;>
      simp [Cl.cut, cutL, cutI]
  | .comp h body, d, n => by
    simp only [dropN, newL, newN]
    rw [claimH_drop E h body]
    cases claimH E h body d (n + 2) with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.bind_some, Cl.cut]
      rw [newL_drop E body]
      cases newL E body a.hd a.n <;> simp [Cl.cut, cutL, cutI, cutL_append]
  | .head _, d, n => by simp [dropN, newL, newN, Cl.cut, cutL]
  | .glob _ _, d, n => by simp [dropN, newL, newN, Cl.cut, cutL, cutI]
theorem newL_drop (E : Env) : ∀ (xs : List Node) (d : List DN) (n : Nat), newL E (dropL xs) d n = (newL E xs d n).map Cl.cut
  | [], _, _ => rfl
  | x :: xs, d, n => by
    have ap : ∀ (as bs : List Node) d n, newL E (as ++ bs) d n =
        (newL E as d n).bind fun a => (newL E bs a.hd a.n).map fun b => ⟨a.is ++ b.is, [], a.ops ++ b.ops, b.hd, b.n⟩ := by
      intro as bs
      have cur : ∀ (bs : List Node) d n r, newL E bs d n = some r → r.cur = [] := by
        intro bs d n r e
        cases bs with
        | nil => cases e; rfl
        | cons b bs =>
          simp only [newL] at e
          cases h1 : newN E b d n with
          | none => rw [h1] at e; cases e
          | some s =>
            rw [h1] at e
            simp only [Option.bind_some] at e
            cases h2 : newL E bs s.hd s.n with
            | none => rw [h2] at e; cases e
            | some t => rw [h2] at e; cases e; rfl
      induction as with
      | nil =>
        intro d n
        simp only [List.nil_append, newL, Option.bind_some]
        cases h : newL E bs d n with
        | none => rfl
        | some r => have := cur bs d n r h; obtain ⟨_, _, _, _, _⟩ := r; simp at this ⊢; exact this
      | cons y as ih =>
        intro d n
        simp only [List.cons_append, newL, ih]
        cases newN E y d n with
        | none => rfl
        | some r =>
          simp only [Option.bind_some]
          cases newL E as r.hd r.n with
          | none => rfl
          | some s => simp only [Option.map_some, Option.bind_some]; cases newL E bs s.hd s.n <;> simp
    rw [dropL, ap, newN_drop E x, newL]
    cases newN E x d n with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some, Cl.cut, newL_drop E xs]
      cases newL E xs r.hd r.n <;> simp [Cl.cut, cutL_append]
theorem claimH_drop (E : Env) (h : Str) : ∀ (xs : List Node) (d : List DN) (n : Nat), claimH E h (dropL xs) d n = (claimH E h xs d n).map Cl.cut
  | [], _, _ => rfl
  | .head content :: xs, d, n => by
    simp only [dropL, dropN, List.cons_append, List.nil_append, claimH]
    split
    · rename_i x m y _
      rw [claimL_drop E content]
      cases claimL E content y (x ++ y) n with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.bind_some]
        rw [endsWith_cut (f := fun c _ => { r with is := [.mk (.seg h c) (r.is ++ mkTitles E content)], ops := .del [m] :: r.ops })
          fun c d => by simp [Cl.cut, cutL, cutI, cutL_append, titles_drop, titles_cut]]
        cases endsWith sC r fun c _ => { r with is := [.mk (.seg h c) (r.is ++ mkTitles E content)], ops := .del [m] :: r.ops } with
        | none => rfl
        | some a =>
          simp only [Option.map_some, Option.bind_some, Cl.cut, claimH_drop E h xs]
          cases claimH E h xs a.hd a.n <;> simp [Cl.cut, cutL_append]
    · rw [newL_drop E content]
      cases newL E content d (n + 1) with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.bind_some, Cl.cut, claimH_drop E h xs]
        cases claimH E h xs r.hd r.n <;> simp [Cl.cut, cutL, cutI, cutL_append, titles_drop, titles_cut, (cut_same r.is).1]
  | .text _ :: xs, d, n | .el .. :: xs, d, n | .html _ :: xs, d, n | .title _ :: xs, d, n | .block .. :: xs, d, n | .comp .. :: xs, d, n
  | .glob .. :: xs, d, n => by simp only [dropL, dropN, List.cons_append, List.nil_append, claimH, claimH_drop E h xs d n]
end

/-! ## Updates -/

theorem cutL_mem {b : Inst} : ∀ {is : List Inst}, b ∈ cutL is ↔ ∃ i ∈ is, b ∈ cutI i
  | [] => by simp [cutL]
  | i :: is => by simp [cutL, cutL_mem (is := is)]

theorem keysOf_cut : ∀ (is : List Inst), keysOf (cutL is) = keysOf is
  | [] => rfl
  | i :: is => by
    have ih := keysOf_cut is
    simp only [cutL, keysOf, List.filterMap_append, List.filterMap_cons] at ih ⊢
    rw [ih]
    rcases cut_form i with ⟨h1, h2⟩ | ⟨i', h1, h2⟩
    · simp [h1, h2]
    · simp only [h1, List.filterMap_cons, h2, List.filterMap_nil]; cases i.key <;> rfl

theorem find_cut (k : Nat) : ∀ (is : List Inst), ((cutL is).find? fun b => b.key = some k).toList = cutL (is.find? fun b => b.key = some k).toList
  | [] => rfl
  | i :: is => by
    have ih := find_cut k is
    rw [cutL, List.find?_append, List.find?_cons]
    rcases cut_form i with ⟨h1, h2⟩ | ⟨i', h1, h2⟩
    · simp only [h1, h2, List.find?_nil, Option.none_or, ih]; simp
    · by_cases hk : i.key = some k
      · simp [h1, h2, hk, cutL]
      · simp only [h1, h2, hk, List.find?_cons, decide_false, List.find?_nil, Option.none_or, ih]

theorem pick_cut (bs : List Inst) : ∀ (ks : List Nat), pick ks (cutL bs) = cutL (pick ks bs)
  | [] => rfl
  | k :: ks => by
    have ih := pick_cut bs ks
    simp only [pick, List.flatMap_cons] at ih ⊢
    rw [ih, find_cut, cutL_append]

theorem filter_cut {p : Option Nat → Bool} (hp : p none = true ∨ p none = false) : ∀ (is : List Inst),
    (cutL is).filter (fun b => p b.key) = cutL (is.filter fun b => p b.key)
  | [] => rfl
  | i :: is => by
    rw [cutL, List.filter_append, filter_cut hp is, List.filter_cons]
    rcases cut_form i with ⟨h1, h2⟩ | ⟨i', h1, h2⟩
    · rw [h1, h2]; rcases hp with h | h <;> simp [h, cutL, h1]
    · rw [h1, List.filter_cons, h2]; split <;> simp [cutL, h1]

/-- The same update, cut. -/
def cut3 (r : List Inst × List Op × Nat) : List Inst × List Op × Nat := (cutL r.1, r.2)

theorem place_cut (E : Env) (c : Nat) (body : Nat → List Node) (ks : List Nat) (bs : List Inst) (n : Nat) :
    place E c (fun k => dropL (body k)) ks (cutL bs) n = cut3 (place E c body ks bs n) := by
  have h : ∀ k n, mkF E (dropL (body k)) n = cut2 (mkF E (body k) n) := fun k n => by
    simp [mkF, mkL_drop, cut2, titles_drop, cutL_append, titles_cut]
  have hf := filter_cut (p := fun o => !decide (o ∈ ks.map some)) (.inl (by simp)) bs
  simp only [place, keysOf_cut, mkKeys_cut (f := fun k => mkF E (body k)) h, cut2, ← cutL_append, pick_cut, hf, (cut_same _).1, (cut_same _).2.1, cut3]

theorem updI_cut_nil {E : Env} {i : Inst} {n : Nat} (h : cutI i = []) : (updI E i n).2 = ([], n) ∧ cutI (updI E i n).1 = [] := by
  obtain ⟨k, cs⟩ := i
  cases k <;> cases cs <;> first | exact ⟨rfl, rfl⟩ | (simp [cutI] at h)

mutual
theorem updI_drop (E : Env) : ∀ (i : Inst) (n : Nat), updL E (cutI i) n = cut3 ([(updI E i n).1], (updI E i n).2)
  | .mk k cs, n => by
    by_cases hb : ∃ o c e body, k = .block o c e body
    · obtain ⟨o, c, e, body, rfl⟩ := hb
      simp only [cutI, updL, updI, updK_drop E (keys E e) cs n, keysOf_cut, cut3]
      split
      · simp [cutL, cutI]
      · simp [place_cut, cut3, cutL, cutI]
    · by_cases hg : ∃ g its vs, k = .glob g its vs
      · obtain ⟨g, its, vs, rfl⟩ := hg
        cases cs with
        | nil => rfl
        | cons c cs =>
          have := updL_drop E (c :: cs) n
          simp only [cutL] at this
          simp only [cutI, updL, updI, this]
          simp [cut3, Kind.upd, Kind.now, cutL, cutI]
      · have := updL_drop E cs n
        cases k <;> first
          | exact absurd ⟨_, _, _, _, rfl⟩ hb
          | exact absurd ⟨_, _, _, rfl⟩ hg
          | (simp only [cutI, updL, updI, this, cut3, Kind.upd, Kind.now]; split <;> simp [cutL, cutI]; done)
          | simp [cutI, updL, updI, this, cut3, Kind.upd, Kind.now, cutL]
/-- **An update without these elements** performs the same operations. -/
theorem updL_drop (E : Env) : ∀ (is : List Inst) (n : Nat), updL E (cutL is) n = cut3 (updL E is n)
  | [], _ => rfl
  | i :: is, n => by
    have ih := updL_drop E is
    rcases cut_form i with ⟨h1, -⟩ | ⟨i', h1, -⟩
    · obtain ⟨h2, h3⟩ := updI_cut_nil (E := E) (n := n) h1
      simp [cutL, h1, updL, h2, h3, ih, cut3]
    · have := updI_drop E i n
      rw [h1] at this
      simp only [updL, cut3, cutL, List.append_nil, Prod.mk.injEq] at this
      simp only [cutL, h1, List.cons_append, List.nil_append, updL, ih, cut3, ← this.1, ← this.2]
theorem updK_drop (E : Env) (ks : List Nat) : ∀ (is : List Inst) (n : Nat), updK E ks (cutL is) n = cut3 (updK E ks is n)
  | [], _ => rfl
  | i :: is, n => by
    have ih := updK_drop E ks is
    rcases cut_form i with ⟨h1, h2⟩ | ⟨i', h1, h2⟩
    · simp [cutL, h1, updK, h2, ih, cut3]
    · have := updI_drop E i n
      rw [h1] at this
      simp only [updL, cut3, cutL, List.append_nil, Prod.mk.injEq] at this
      simp only [cutL, h1, List.cons_append, List.nil_append, updK, h2, ih]
      split
      · simp only [cut3, cutL, ← this.1, ← this.2]; rfl
      · simp [cut3, cutL, h1]
end

/-! ## The page -/

/-- A page, cut. -/
def World.cut (W : World) : World := { W with inst := cutL W.inst }

theorem runTitles_cut (W : World) : W.cut.runTitles = W.runTitles.cut := by
  have h : ∀ (ts : List Str) (W : World), ts.foldl World.setTitle W.cut = (ts.foldl World.setTitle W).cut := by
    intro ts
    induction ts with
    | nil => intro W; rfl
    | cons t ts ih =>
      intro W
      simp only [List.foldl_cons]
      rw [show W.cut.setTitle t = (W.setTitle t).cut by
        simp only [World.setTitle, World.cut]; split <;> simp_all, ih]
  have e : duesL W.cut.inst = duesL W.inst := (cut_same W.inst).2.2
  simp only [World.runTitles, e, h]

theorem comp_drop (E : Env) (h : Str) (body : List Node) (n : Nat) : mkN E (.comp h (dropL body)) n = cut2 (mkN E (.comp h body) n) := by
  simp [mkN, mkH_drop, mkL_drop, cut2, cutL, cutI, cutL_append]

theorem mount_drop (E : Env) (h : Str) (body : List Node) (P : Doc) (n : Nat) : mount E h (dropL body) P n = (mount E h body P n).cut := by
  simp only [mount, comp_drop, cut2, ← runTitles_cut, (cut_same _).1, (cut_same _).2.1]; rfl

theorem hydrate_drop (E : Env) (h : Str) (body : List Node) (P : Doc) (n : Nat) : hydrate E h (dropL body) P n = (hydrate E h body P n).cut := by
  have hc : ∀ c d n, claimN E (.comp h (dropL body)) c d n = (claimN E (.comp h body) c d n).map Cl.cut := fun c d n => by
    rw [← claimN_drop]
    simp only [dropN, claimL]
    cases e : claimN E (.comp h (dropL body)) c d n <;> simp
  simp only [hydrate, hc]
  cases findM cO P.target with
  | none => simp only [Option.bind_none, mount_drop]; rfl
  | some r =>
    simp only [Option.bind_some]
    cases claimN E (.comp h body) (.com r.2.1 cO :: r.2.2) P.head n with
    | none => simp only [Option.map_none, mount_drop]; rfl
    | some q => simp only [Option.map_some, Cl.cut, ← runTitles_cut]; rfl

theorem update_drop (E : Env) (W : World) : W.cut.update E = (W.update E).cut := by
  have : updL E W.cut.inst W.cut.next = cut3 (updL E W.inst W.next) := updL_drop E W.inst W.next
  simp only [World.update, this, cut3, ← runTitles_cut]; rfl

/-- The flushes for the environments `Es`, in order. -/
def World.updates (Es : List Env) (W : World) : World := Es.foldl (fun W E => W.update E) W

theorem updates_drop : ∀ (Es : List Env) (W : World), W.cut.updates Es = (W.updates Es).cut
  | [], _ => rfl
  | E :: Es, W => by
    have := updates_drop Es (W.update E)
    simp only [World.updates, List.foldl_cons, update_drop] at this ⊢; exact this

end SvelteSSR.Pkg16SpecialElements07
