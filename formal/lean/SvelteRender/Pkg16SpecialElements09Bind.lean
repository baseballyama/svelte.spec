/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: the variable of a `bind:this` directive.

  `boundL x t is` lists the numbers of the elements of a fragment that have the directive `bind:this={x}`.
  `turn_stepL`: when at most one element of the template has it, the acts of a step that speak about `x` are
  none, if the element is the same after the step, and else the unbinding of the element before followed by the
  binding of the element after it. `turn_refs`: the variable then holds the element after the step, or null when
  there is none.
-/
import SvelteRender.Pkg16SpecialElements09Places

namespace SvelteRender.Pkg16SpecialElements09

open SvelteCore

variable {V : Type} {W : World V}

/-- The element `id`, once for every `bind:this={x}` among the items of its start tag. -/
def boundI (x : String) (id : Nat) : List Item → List Nat
  | [] => []
  | .bindThis y :: is => (if y = x then [id] else []) ++ boundI x id is
  | _ :: is => boundI x id is

mutual
/-- The elements of an instance that have `bind:this={x}`. -/
def boundN (x : String) : Node → Inst V → List Nat
  | .el _ _ items kids, .el e ks => boundL x kids ks ++ boundI x e.id items
  | .dyn _ _ items kids, .on _ e ks => boundI x e.id items ++ boundL x kids ks
  | .ifb _ body, .ifb true ks => boundL x body ks
  | .bound kids _, .bound none ks => boundL x kids ks
  | .bound _ (some (_, fs)), .bound (some _) ks => boundL x fs ks
  | _, _ => []
/-- The elements of a fragment that have `bind:this={x}`. -/
def boundL (x : String) : List Node → List (Inst V) → List Nat
  | n :: ns, i :: is => boundN x n i ++ boundL x ns is
  | _, _ => []
end

mutual
/-- How many directives `bind:this={x}` a node has. -/
def cntN (x : String) : Node → Nat
  | .el _ _ items kids | .dyn _ _ items kids => (boundI x 0 items).length + cntL x kids
  | .ifb _ body => cntL x body
  | .bound kids none => cntL x kids
  | .bound kids (some (_, fs)) => cntL x kids + cntL x fs
  | .text _ | .blank => 0
/-- How many directives `bind:this={x}` a template has. -/
def cntL (x : String) : List Node → Nat
  | [] => 0
  | n :: ns => cntN x n + cntL x ns
end

/-- The elements with the directive of a node that may have no instance. -/
def boundO (x : String) (n : Node) : Option (Inst V) → List Nat
  | some i => boundN x n i
  | none => []

theorem boundL_split (x : String) (n : Node) (ns : List Node) (is : List (Inst V)) :
    boundL x (n :: ns) is = boundO x n is.head? ++ boundL x ns is.tail := by
  cases is with
  | nil => rw [boundL.eq_def, List.tail_nil, boundL.eq_def]; cases ns <;> rfl
  | cons i is => rw [boundL]; rfl

theorem boundL_nil (x : String) (t : List Node) : boundL x t ([] : List (Inst V)) = [] := by
  rw [boundL.eq_def]; cases t <;> rfl

theorem boundI_length (x : String) (i j : Nat) : ∀ items : List Item, (boundI x i items).length = (boundI x j items).length
  | [] => rfl
  | .bindThis y :: is => by
    simp only [boundI, List.length_append, boundI_length x i j is]
    split <;> rfl
  | .tag _ :: is | .use .. :: is | .attach _ :: is | .intro .. :: is => by
    simp only [boundI]; exact boundI_length x i j is

mutual
/-- There are at most as many elements with the directive as the template has directives. -/
theorem boundN_len (x : String) : ∀ (n : Node) (i : Inst V), (boundN x n i).length ≤ cntN x n
  | .el _ _ items kids, i => by
    cases i with
    | el e ks =>
      simp only [boundN, cntN, List.length_append, boundI_length x e.id 0]
      have := boundL_len x kids ks; omega
    | _ => simp [boundN]
  | .dyn _ _ items kids, i => by
    cases i with
    | on t e ks =>
      simp only [boundN, cntN, List.length_append, boundI_length x e.id 0]
      have := boundL_len x kids ks; omega
    | _ => simp [boundN]
  | .ifb _ body, i => by
    cases i with
    | ifb b ks => cases b with
      | true => rw [boundN, cntN]; exact boundL_len x body ks
      | false => simp [boundN]
    | _ => simp [boundN]
  | .bound kids none, i => by
    cases i with
    | bound f ks => cases f with
      | none => rw [boundN, cntN]; exact boundL_len x kids ks
      | some e => simp [boundN]
    | _ => simp [boundN]
  | .bound kids (some (_, fs)), i => by
    cases i with
    | bound f ks => cases f with
      | none => rw [boundN, cntN]; have := boundL_len x kids ks; omega
      | some e => rw [boundN, cntN]; have := boundL_len x fs ks; omega
    | _ => simp [boundN]
  | .text _, i | .blank, i => by simp [boundN]
/-- The same for a fragment. -/
theorem boundL_len (x : String) : ∀ (t : List Node) (is : List (Inst V)), (boundL x t is).length ≤ cntL x t
  | [], is => by simp [boundL]
  | n :: ns, [] => by simp [boundL]
  | n :: ns, i :: is => by
    simp only [boundL, cntL, List.length_append]
    have := boundN_len x n i; have := boundL_len x ns is; omega
end

theorem boundO_len (x : String) (n : Node) (o : Option (Inst V)) : (boundO x n o).length ≤ cntN x n := by
  cases o with
  | none => exact Nat.zero_le _
  | some i => exact boundN_len x n i

/-! ## The acts about a variable -/

/-- Whether an act binds or unbinds the variable `x`. -/
def Act.about (x : String) : Act V → Bool
  | .bind _ y | .unbind _ y => y == x
  | _ => false

/-- The acts that bind or unbind the variable `x`. -/
def about (x : String) (l : List (Act V)) : List (Act V) := l.filter (Act.about x)

@[simp] theorem about_nil (x : String) : about x ([] : List (Act V)) = [] := rfl
@[simp] theorem about_append (x : String) (l l' : List (Act V)) : about x (l ++ l') = about x l ++ about x l' :=
  List.filter_append ..

theorem about_none {x : String} {l : List (Act V)} (h : ∀ a ∈ l, a.about x = false) : about x l = [] :=
  List.filter_eq_nil_iff.mpr fun a ha => by rw [h a ha]; simp

/-- What a step says about `x` when the elements with the directive are `B` before and `B'` after it. -/
def Turn (x : String) (B B' : List Nat) (l : List (Act V)) : Prop :=
  (B' = B ∧ about x l = []) ∨ about x l = B.map (Act.unbind · x) ++ B'.map (Act.bind · x)

theorem Turn.fresh {x : String} {B : List Nat} {l : List (Act V)} (h : Turn x [] B l) : about x l = B.map (Act.bind · x) := by
  rcases h with ⟨rfl, h⟩ | h
  · exact h
  · simpa using h

theorem Turn.app {x : String} {B1 B1' B2 B2' : List Nat} {l1 l2 : List (Act V)} (h1 : Turn x B1 B1' l1)
    (h2 : Turn x B2 B2' l2) (h : (B1 = [] ∧ B1' = []) ∨ (B2 = [] ∧ B2' = [])) :
    Turn x (B1 ++ B2) (B1' ++ B2') (l1 ++ l2) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := h1.fresh
    unfold Turn at *
    simp only [about_append, this, List.map_nil, List.nil_append]; exact h2
  · have := h2.fresh
    unfold Turn at *
    simp only [about_append, this, List.map_nil, List.append_nil]; exact h1

/-- The same when the acts of the second part come first. -/
theorem Turn.app' {x : String} {B1 B1' B2 B2' : List Nat} {l1 l2 : List (Act V)} (h1 : Turn x B1 B1' l1)
    (h2 : Turn x B2 B2' l2) (h : (B1 = [] ∧ B1' = []) ∨ (B2 = [] ∧ B2' = [])) :
    Turn x (B1 ++ B2) (B1' ++ B2') (l2 ++ l1) := by
  have := Turn.app h2 h1 h.symm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using this

/-- Destroying before creating. -/
theorem Turn.replace {x : String} {B B' : List Nat} {l1 l2 : List (Act V)}
    (h1 : about x l1 = B.map (Act.unbind · x)) (h2 : Turn x [] B' l2) : Turn x B B' (l1 ++ l2) :=
  .inr (by rw [about_append, h1, h2.fresh])

theorem dirNew_about {x : String} {cx : Cx} {sc : Scope V} {id : Nat} : ∀ {items : List Item}
    {r : List (Eff V) × List (Act V)}, dirNew W cx sc id items = .ok r → about x r.2 = (boundI x id items).map (Act.bind · x)
  | [], r, h => by cases h; rfl
  | i :: is, r, h => by
    unfold dirNew at h
    replace h := R.bind_ok h
    obtain ⟨a, h1, h⟩ := h
    replace h := R.bind_ok h
    obtain ⟨as, h2, h⟩ := h
    cases h
    have ih := dirNew_about (x := x) h2
    simp only [about_append, ih]
    cases i with
    | bindThis y =>
      cases h1
      simp only [boundI, List.map_append, about, List.filter_cons, List.filter_nil, Act.about, beq_iff_eq]
      split
      · rename_i h; subst h; rfl
      · rfl
    | tag _ => cases h1; rfl
    | use f e =>
      unfold dirNew1 at h1
      replace h1 := R.bind_ok h1
      obtain ⟨_, _, h1⟩ := h1
      replace h1 := R.bind_ok h1
      obtain ⟨_, _, h1⟩ := h1
      cases h1
      simp only [boundI]; split <;> rfl
    | attach e =>
      unfold dirNew1 at h1
      replace h1 := R.bind_ok h1
      obtain ⟨_, _, h1⟩ := h1
      cases h1
      simp only [boundI]; split <;> rfl
    | intro f g =>
      unfold dirNew1 at h1
      replace h1 := R.bind_ok h1
      obtain ⟨_, _, h1⟩ := h1
      cases h1
      simp only [boundI]; split <;> rfl

theorem dirUpd_about {x : String} {sc : Scope V} {id : Nat} {items : List Item} {es : List (Eff V)}
    {r : List (Eff V) × List (Act V)} (h : dirUpd W sc id items es = .ok r) : about x r.2 = [] :=
  about_none (dirUpd_acts (P := fun a => a.about x = false) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) h)

theorem dirEnd_about {x : String} {id : Nat} : ∀ {items : List Item} {es : List (Eff V)},
    about x (dirEnd W id items es) = (boundI x id items).map (Act.unbind · x)
  | [], _ => rfl
  | i :: is, es => by
    simp only [dirEnd, about_append, dirEnd_about (items := is)]
    cases i with
    | bindThis y =>
      simp only [dirEnd1, boundI, List.map_append, about, List.filter_cons, List.filter_nil, Act.about, beq_iff_eq]
      split
      · rename_i h; subst h; rfl
      · rfl
    | tag _ | intro _ _ => rfl
    | use f e =>
      simp only [boundI]
      rw [about_none (l := dirEnd1 W id (.use f e) es.head?)]; · rfl
      intro a ha
      unfold dirEnd1 at ha
      split at ha
      · split at ha
        · cases ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
      · rename_i h _; cases h
      · rename_i h; cases h
      · cases ha
    | attach e =>
      simp only [boundI]
      rw [about_none (l := dirEnd1 W id (.attach e) es.head?)]; · rfl
      intro a ha
      unfold dirEnd1 at ha
      split at ha
      · rename_i h _; cases h
      · split at ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
        · cases ha
      · rename_i h; cases h
      · cases ha

mutual
/-- Destroying an instance unbinds the elements that have the directive. -/
theorem endN_about (x : String) : ∀ (n : Node) (i : Inst V), about x (endN W n i) = (boundN x n i).map (Act.unbind · x)
  | .el _ _ items kids, i => by
    cases i with
    | el e ks =>
      simp only [boundN, endN, about_append, dirEnd_about, endL_about x kids ks, List.map_append]
    | _ => simp [boundN, endN]
  | .dyn _ _ items kids, i => by
    cases i with
    | on t e ks => simp only [boundN, endN, about_append, dirEnd_about, endL_about x kids ks, List.map_append]
    | _ => simp [boundN, endN]
  | .ifb _ body, i => by
    cases i with
    | ifb b ks => cases b with
      | true => rw [boundN, endN]; exact endL_about x body ks
      | false => simp [boundN, endN]
    | _ => simp [boundN, endN]
  | .bound kids none, i => by
    cases i with
    | bound f ks => cases f with
      | none => rw [boundN, endN]; exact endL_about x kids ks
      | some e => simp [boundN, endN]
    | _ => simp [boundN, endN]
  | .bound kids (some (_, fs)), i => by
    cases i with
    | bound f ks => cases f with
      | none => rw [boundN, endN]; exact endL_about x kids ks
      | some e => rw [boundN, endN]; exact endL_about x fs ks
    | _ => simp [boundN, endN]
  | .text _, i | .blank, i => by simp [boundN, endN]
/-- The same for a fragment. -/
theorem endL_about (x : String) : ∀ (t : List Node) (is : List (Inst V)),
    about x (endL W t is) = (boundL x t is).map (Act.unbind · x)
  | [], is => by simp [boundL, endL]
  | n :: ns, [] => by simp [boundL, endL]
  | n :: ns, i :: is => by
    simp only [boundL, endL, about_append, endN_about x n i, endL_about x ns is, List.map_append]
end

theorem endO_about (x : String) (n : Node) (o : Option (Inst V)) :
    about x (endO W n o) = (boundO x n o).map (Act.unbind · x) := by
  cases o with
  | none => rfl
  | some i => exact endN_about x n i

theorem warns_about {x : String} {l : List (Act V)} (h : ∀ a ∈ l, a.isWarn = true) : about x l = [] :=
  about_none fun a ha => by have := h a ha; cases a <;> first | rfl | cases this

theorem nil_of_len {l : List Nat} {n : Nat} (h : l.length ≤ n) (hn : n = 0) : l = [] :=
  List.eq_nil_of_length_eq_zero (by omega)

/-- Of two parts of a template with one directive together, one has none. -/
theorem one_part {a b : Nat} {B1 B1' B2 B2' : List Nat} (h : a + b ≤ 1) (h1 : B1.length ≤ a) (h1' : B1'.length ≤ a)
    (h2 : B2.length ≤ b) (h2' : B2'.length ≤ b) : (B1 = [] ∧ B1' = []) ∨ (B2 = [] ∧ B2' = []) := by
  by_cases ha : a = 0
  · exact .inl ⟨nil_of_len h1 ha, nil_of_len h1' ha⟩
  · exact .inr ⟨nil_of_len h2 (by omega), nil_of_len h2' (by omega)⟩

theorem boundO_content (x : String) {kids : List Node} {failed : Option (String × List Node)} {old : Option (Inst V)}
    {ks : List (Inst V)} (h : oldBound old = (none, ks)) : boundO x (.bound kids failed) old = boundL x kids ks := by
  cases old with
  | none => cases h; rw [boundL_nil]; rfl
  | some j =>
    cases j with
    | bound f ks' => cases h; rw [boundO, boundN]
    | _ => cases h; rw [boundL_nil]; simp [boundO, boundN]

mutual
/-- **What a step does to the variable of `bind:this`**: nothing when the element with the directive is the same
    after it; else it unbinds the element before and then binds the element after it. -/
theorem turn_stepN (x : String) : ∀ (a : Node) {cx : Cx} {sc : Scope V} {old : Option (Inst V)} {n m : Nat}
    {i : Inst V} {l : List (Act V)}, cntN x a ≤ 1 → stepN W cx sc a old n = ⟨.ok i, m, l⟩ →
    Turn x (boundO x a old) (boundN x a i) l
  | .text ps, _, _, old, _, _, _, _, _, h => by
    obtain ⟨s, _, rfl, _, rfl⟩ := text_ok h
    exact .inl ⟨by cases old <;> simp [boundO, boundN], rfl⟩
  | .blank, _, _, old, _, _, _, _, _, h => by
    obtain ⟨rfl, _, rfl⟩ := blank_ok h
    exact .inl ⟨by cases old <;> simp [boundO, boundN], rfl⟩
  | .el ns tag items kids, _, _, old, n, m, _, _, hc, h => by
    replace h := el_ok h
    obtain ⟨r, ks', lk, m1, rfl, rfl, h⟩ := h
    rw [cntN] at hc
    have hk1 := boundL_len x kids ks'
    have hr1 := boundI_length x r.1.id 0 items
    rcases h with ⟨e, ks, rfl, rfl, hu, hk⟩ | ⟨ho, rfl, hu, hk⟩
    · obtain ⟨_, _, hid, _, _, _, hd⟩ := updElem_ok hu
      have hk2 := boundL_len x kids ks
      have hr2 := boundI_length x e.id 0 items
      rw [boundO, boundN, boundN]
      exact .app (turn_stepL x kids (by omega) hk) (.inl ⟨by rw [hid], dirUpd_about hd⟩)
        (one_part (a := cntL x kids) (b := (boundI x 0 items).length) (by omega) hk2 hk1 (by omega) (by omega))
    · obtain ⟨_, _, hid, _, _, _, hd⟩ := mkElem_ok hu
      have h0 : boundO x (.el ns tag items kids) old = [] ++ [] := by
        cases old with
        | none => rfl
        | some j => cases j with
          | el e ks => cases ho
          | _ => simp [boundO, boundN]
      have := turn_stepL x kids (by omega) hk
      rw [boundL_nil] at this
      rw [h0, boundN]
      exact .app this (.inr (by rw [dirNew_about hd, hid]; rfl))
        (one_part (a := cntL x kids) (b := (boundI x 0 items).length) (by omega) (Nat.zero_le _) hk1 (Nat.zero_le _) (by omega))
  | .dyn ns te items kids, _, _, old, n, m, _, _, hc, h => by
    replace h := dyn_cases h
    obtain ⟨v, _, h⟩ := h
    rw [cntN] at hc
    rcases h with ⟨_, rfl, _, rfl⟩ | ⟨t, _, _, h⟩
    · exact .inr (by rw [endO_about]; simp [boundN])
    · rcases h with ⟨e, ks, r, ks', lk, hold, rfl, hu, hk, rfl⟩ | ⟨r, ks', lk, _, _, rfl, hu, hk, rfl⟩
      · cases sameTag_some hold
        have hk1 := boundL_len x kids ks'
        have hr1 := boundI_length x r.1.id 0 items
        obtain ⟨_, _, hid, _, _, _, hd⟩ := updElem_ok hu
        have hk2 := boundL_len x kids ks
        have hr2 := boundI_length x e.id 0 items
        rw [boundO, boundN, boundN]
        exact .app (.inl ⟨by rw [hid], dirUpd_about hd⟩) (turn_stepL x kids (by omega) hk)
          (one_part (b := cntL x kids) (a := (boundI x 0 items).length) (by omega) (by omega) (by omega) hk2 hk1)
      · have hk1 := boundL_len x kids ks'
        have hr1 := boundI_length x r.1.id 0 items
        obtain ⟨_, _, hid, _, _, _, hd⟩ := mkElem_ok hu
        have := turn_stepL x kids (by omega) hk
        rw [boundL_nil] at this
        rw [boundN]
        refine .replace ?_ (.app (B1 := []) (B2 := []) (.inr (by rw [dirNew_about hd, hid]; rfl)) this
          (one_part (b := cntL x kids) (a := (boundI x 0 items).length) (by omega) (Nat.zero_le _) (by omega)
            (Nat.zero_le _) hk1))
        rw [about_append, warns_about voidActs_isWarn, endO_about]; rfl
  | .ifb test body, _, _, old, _, _, _, _, hc, h => by
    replace h := ifb_ok h
    obtain ⟨w, _, h⟩ := h
    rw [cntN] at hc
    rcases h with ⟨_, rfl, _, rfl⟩ | ⟨_, ks', rfl, ⟨ks, rfl, hk⟩ | ⟨ho, _, hk⟩⟩
    · exact .inr (by rw [endO_about]; simp [boundN])
    · rw [boundO, boundN, boundN]; exact turn_stepL x body hc hk
    · have h0 : boundO x (.ifb test body) old = [] := by
        cases old with
        | none => rfl
        | some j => cases j with
          | ifb b ks => cases b with
            | true => exact absurd rfl (ho ks)
            | false => simp [boundO, boundN]
          | _ => simp [boundO, boundN]
      have := turn_stepL x body hc hk
      rw [boundL_nil] at this
      rw [h0, boundN]; exact this
  | .bound kids none, _, _, old, _, _, _, _, hc, h => by
    rw [cntN] at hc
    rcases bound_ok h with ⟨ks, ks', hold, rfl, hk⟩ | ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, hf, _⟩
    · rw [boundO_content x hold, boundN]; exact turn_stepL x kids hc hk
    · cases hf
    · cases hf
  | .bound kids (some (y, fs)), _, _, old, _, _, _, _, hc, h => by
    rw [cntN] at hc
    rcases bound_ok h with ⟨ks, ks', hold, rfl, hk⟩ | ⟨ks, ks', _, _, e, m1, l1, l2, hold, hf, rfl, h1, hk, rfl⟩ |
      ⟨ks, ks', _, _, e, rfl, hf, rfl, hk⟩
    · rw [boundO_content x hold, boundN]; exact turn_stepL x kids (by omega) hk
    · cases hf
      have := turn_stepL x fs (by omega) hk
      rw [boundL_nil] at this
      rw [boundO_content x hold, boundN]
      refine .replace ?_ this
      rw [about_append, warns_about fun a ha => (List.mem_filter.mp ha).2, endL_about]; rfl
    · cases hf
      rw [boundO, boundN, boundN]; exact turn_stepL x fs (by omega) hk
/-- The same for a fragment. -/
theorem turn_stepL (x : String) : ∀ (t : List Node) {cx : Cx} {sc : Scope V} {is js : List (Inst V)} {n m : Nat}
    {l : List (Act V)}, cntL x t ≤ 1 → stepL W cx sc t is n = ⟨.ok js, m, l⟩ →
    Turn x (boundL x t is) (boundL x t js) l
  | [], _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, _, rfl⟩ := nil_ok h; exact .inl ⟨by simp [boundL], rfl⟩
  | a :: ns, _, _, is, _, _, _, _, hc, h => by
    obtain ⟨i, rest, m1, l1, l2, rfl, rfl, h1, h2⟩ := cons_ok h
    rw [cntL] at hc
    rw [boundL_split x a ns is, boundL]
    exact .app (turn_stepN x a (by omega) h1) (turn_stepL x ns (by omega) h2)
      (one_part hc (boundO_len x a _) (boundN_len x a i) (boundL_len x ns _) (boundL_len x ns _))
end

/-! ## The variable -/

/-- What a variable refers to after an act, from what it referred to before. -/
def Ref.after (x : String) (r : Ref) : Act V → Ref
  | .bind id y => if y = x then .node id else r
  | .unbind id y => if y = x ∧ r = .node id then .null else r
  | _ => r

theorem run_at (x : String) (refs : String → Ref) (a : Act V) : a.run refs x = Ref.after x (refs x) a := by
  cases a with
  | bind id y =>
    unfold Act.run Ref.after
    by_cases h : y = x
    · subst h; simp only [ite_true]; split
      · assumption
      · simp [setRef]
    · simp only [h, ite_false]; split
      · rfl
      · simp [setRef, Ne.symm h]
  | unbind id y =>
    unfold Act.run Ref.after
    by_cases h : y = x
    · subst h; simp only [true_and]; split
      · simp [setRef]
      · rfl
    · simp only [h, false_and, ite_false]; split
      · simp [setRef, Ne.symm h]
      · rfl
  | _ => rfl

theorem after_other {x : String} {r : Ref} {a : Act V} (h : a.about x = false) : Ref.after x r a = r := by
  cases a <;> simp_all [Ref.after, Act.about]

/-- Only the acts about a variable change it. -/
theorem runs_at (x : String) : ∀ (l : List (Act V)) (refs : String → Ref),
    l.foldl Act.run refs x = (about x l).foldl (Ref.after x) (refs x)
  | [], _ => rfl
  | a :: l, refs => by
    rw [List.foldl_cons, runs_at x l, run_at, about, about, List.filter_cons]
    split
    · rfl
    · rename_i h; rw [after_other (by simpa using h)]

theorem inOrder_about (x : String) (l : List (Act V)) : about x (inOrder l) = inOrder (about x l) := by
  have hf : ∀ (p : Act V → Bool), about x (l.filter p) = (about x l).filter p := fun p => by
    simp only [about, List.filter_filter, Bool.and_comm]
  simp only [inOrder, about_append, hf]

/-- What the variable refers to when `B` are the elements with the directive. -/
def RefIs : List Nat → Ref → Prop
  | [], r => r = .undef ∨ r = .null
  | [a], r => r = .node a
  | _, _ => False

theorem inOrder_turn (x : String) (B B' : List Nat) :
    inOrder (B.map (Act.unbind · x) ++ B'.map (Act.bind · x) : List (Act V)) =
      B.map (Act.unbind · x) ++ B'.map (Act.bind · x) := by
  have ht : ∀ l : List Nat, l.filter (fun _ => true) = l := fun l => List.filter_eq_self.mpr fun _ _ => rfl
  have hf : ∀ l : List Nat, l.filter (fun _ => false) = [] := fun l => List.filter_eq_nil_iff.mpr fun _ _ => by simp
  simp [inOrder, List.filter_append, List.filter_map, Function.comp_def, Act.phase, ht, hf]

/-- **The variable after the acts of a step** (svelte-element.bind-this-null, svelte-element.tag-change): it holds
    the element with the directive after the step, and it is null when there is none but there was one. -/
theorem turn_refs {x : String} {B B' : List Nat} {l : List (Act V)} (h : Turn x B B' l) {refs : String → Ref}
    (hB : RefIs B (refs x)) (hB' : B'.length ≤ 1) :
    RefIs B' ((inOrder l).foldl Act.run refs x) ∧ (B ≠ [] → B' = [] → (inOrder l).foldl Act.run refs x = .null) := by
  rw [runs_at, inOrder_about]
  rcases h with ⟨rfl, h⟩ | h
  · rw [h]; exact ⟨hB, fun h1 h2 => absurd h2 h1⟩
  · rw [h, inOrder_turn]
    match B, B', hB, hB' with
    | [], [], hB, _ => exact ⟨hB, fun h _ => absurd rfl h⟩
    | [], [b], hB, _ => exact ⟨by simp [RefIs, Ref.after], fun h _ => absurd rfl h⟩
    | [a], [], hB, _ => simp [RefIs, Ref.after] at hB ⊢; simp [hB]
    | [a], [b], hB, _ => exact ⟨by simp [RefIs, Ref.after], fun _ h => by cases h⟩

/-! ## The element of a place -/

/-- The elements with the directive are those of the place, when the node there has the directive. -/
theorem Live.turn {x : String} {sc sc' : Scope V} {t : List Node} {is : List (Inst V)} {a : Node} {i : Inst V}
    (h : Live sc t is sc' a i) : cntL x t ≤ 1 → 0 < cntN x a → boundL x t is = boundN x a i ∧ cntN x a ≤ cntL x t := by
  induction h with
  | head =>
    intro hc h0
    rw [cntL] at hc
    rw [boundL, nil_of_len (boundL_len x _ _) (by omega), List.append_nil, cntL]
    exact ⟨rfl, by omega⟩
  | @tail _ _ _ b ns _ j is _ ih =>
    intro hc h0
    rw [cntL] at hc
    have := ih (by omega) h0
    rw [boundL, nil_of_len (boundN_len x b j) (by omega), List.nil_append, cntL]
    exact ⟨this.1, by omega⟩
  | @el _ _ ns tag items kids rest e ks is _ _ _ ih =>
    intro hc h0
    rw [cntL, cntN] at hc
    have := ih (by omega) h0
    have hr := boundI_length x e.id 0 items
    rw [boundL, boundN, nil_of_len (boundL_len x rest is) (by omega), nil_of_len (Nat.le_of_eq hr) (by omega),
      List.append_nil, List.append_nil, cntL, cntN]
    exact ⟨this.1, by omega⟩
  | @dyn _ _ ns te items kids rest t e ks is _ _ _ ih =>
    intro hc h0
    rw [cntL, cntN] at hc
    have := ih (by omega) h0
    have hr := boundI_length x e.id 0 items
    rw [boundL, boundN, nil_of_len (boundL_len x rest is) (by omega), nil_of_len (Nat.le_of_eq hr) (by omega),
      List.append_nil, List.nil_append, cntL, cntN]
    exact ⟨this.1, by omega⟩
  | @ifb _ _ test body rest ks is _ _ _ ih =>
    intro hc h0
    rw [cntL, cntN] at hc
    have := ih (by omega) h0
    rw [boundL, boundN, nil_of_len (boundL_len x rest is) (by omega), List.append_nil, cntL, cntN]
    exact ⟨this.1, by omega⟩
  | @bound _ _ kids rest failed ks is _ _ _ ih =>
    intro hc h0
    have hk : cntL x kids ≤ cntN x (.bound kids failed) := by
      cases failed with
      | none => rw [cntN]; exact Nat.le_refl _
      | some p => rw [cntN]; omega
    rw [cntL] at hc
    have := ih (by omega) h0
    rw [boundL, boundN, nil_of_len (boundL_len x rest is) (by omega), List.append_nil, cntL]
    exact ⟨this.1, by omega⟩
  | @failed _ _ kids rest fs y err ks is _ _ _ ih =>
    intro hc h0
    rw [cntL, cntN] at hc
    have := ih (by omega) h0
    rw [boundL, boundN, nil_of_len (boundL_len x rest is) (by omega), List.append_nil, cntL, cntN]
    exact ⟨this.1, by omega⟩

theorem mem_boundI {x : String} (id : Nat) : ∀ {items : List Item}, .bindThis x ∈ items → id ∈ boundI x id items
  | [], h => by cases h
  | i :: is, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [boundI]
    · have := mem_boundI id h
      cases i <;> simp only [boundI, List.mem_append] <;> first | exact this | exact .inr this

end SvelteRender.Pkg16SpecialElements09
