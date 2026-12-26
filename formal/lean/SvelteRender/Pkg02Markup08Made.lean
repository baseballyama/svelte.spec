/-
  Annex D.6 (SvelteRender), package 02-markup-08: what an instance is, after an instantiation or an
  update, for the node of the core language that it belongs to (`Made`), and what the lowering does to one
  node and to one list of nodes, as facts about its successful runs.

  Clause references: sec-instantiatefragment, sec-evaluatetextrun, sec-instantiateregularelement.
-/
import SvelteRender.Pkg02Markup08
import SvelteRender.Fresh

namespace SvelteRender.Pkg02Markup08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

variable {V : Type}

/-! ## Instances and nodes -/

section
variable (P : Prog) (C : RCtx V)

/-- `x` is the instance of the node `n` after an instantiation or an update of `n` in the scope `sc`
    (sec-instantiatefragment step 2.a, sec-effects), at some place and with some bound. The scope has the
    current values of the names: an instance that an update left as it was is not `Made` in the new scope. -/
def Made (sc : Scope V) (n : RNode) (x : Inst V) : Prop :=
  (∃ g f p, mNode P C g (mount P C g f) p sc n = .ok x) ∨
    ∃ g f p y, uNode P C g (mount P C g f) (update P C g f) p sc n y = .ok x

/-- The instances of a list of nodes in one scope, one for each node, in order (markup.fragment.order). -/
inductive MadeL (sc : Scope V) : List RNode → List (Inst V) → Prop
  | nil : MadeL sc [] []
  | cons {n : RNode} {ns : List RNode} {x : Inst V} {xs : List (Inst V)} :
      Made P C sc n x → MadeL sc ns xs → MadeL sc (n :: ns) (x :: xs)

variable {P C}

theorem mList_made {g f : Nat} : ∀ (ns : List RNode) {p : List Nat} {i : Nat} {sc : Scope V}
    {is : List (Inst V)}, mList P C g (mount P C g f) p i sc ns = .ok is → MadeL P C sc ns is
  | [], _, _, _, _, h => by simp only [mList] at h; cases E.pure_ok h; exact .nil
  | n :: ns, _, _, _, _, h => by
    simp only [mList] at h
    obtain ⟨a, ha, h⟩ := E.bind_ok h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact .cons (.inl ⟨_, _, _, ha⟩) (mList_made ns hb)

theorem uList_made {g f : Nat} : ∀ (ns : List RNode) {p : List Nat} {i : Nat} {sc : Scope V}
    {xs is : List (Inst V)}, uList P C g (mount P C g f) (update P C g f) p i sc ns xs = .ok is →
      MadeL P C sc ns is
  | [], _, _, _, xs, _, h => by
    cases xs with
    | nil => simp only [uList] at h; cases E.pure_ok h; exact .nil
    | cons => simp only [uList] at h; cases h
  | n :: ns, _, _, _, xs, _, h => by
    cases xs with
    | nil => simp only [uList] at h; cases h
    | cons x xs =>
      simp only [uList] at h
      obtain ⟨a, ha, h⟩ := E.bind_ok h
      obtain ⟨b, hb, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact .cons (.inr ⟨_, _, _, _, ha⟩) (uList_made ns hb)

/-- The instances after `mount` in the scope `sc` are made from the nodes, one for each, in order, in the
    scope of the fragment (markup.fragment.order): `sc` with its const tags and snippets. -/
theorem mount_made {g n : Nat} {p : List Nat} {sc : Scope V} {ns : List RNode} {is : List (Inst V)}
    (h : mount P C g n p sc ns = .ok is) :
    ∃ s, fragScope C sc ns = .ok s ∧ MadeL P C s ns is := by
  cases n with
  | zero => simp only [mount] at h; cases h
  | succ n => simp only [mount] at h; obtain ⟨s, hs, h⟩ := E.bind_ok h; exact ⟨s, hs, mList_made ns h⟩

/-- So are those after `update`, in the scope that the update gets (sec-effects). -/
theorem update_made {g n : Nat} {p : List Nat} {sc : Scope V} {ns : List RNode} {xs is : List (Inst V)}
    (h : update P C g n p sc ns xs = .ok is) :
    ∃ s, fragScope C sc ns = .ok s ∧ MadeL P C s ns is := by
  cases n with
  | zero => simp only [update] at h; cases h
  | succ n => simp only [update] at h; obtain ⟨s, hs, h⟩ := E.bind_ok h; exact ⟨s, hs, uList_made ns h⟩

theorem madeL_append {sc : Scope V} : ∀ {a b : List RNode} {is : List (Inst V)}, MadeL P C sc (a ++ b) is →
    ∃ xs ys, is = xs ++ ys ∧ MadeL P C sc a xs ∧ MadeL P C sc b ys
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, h => by
    cases h with
    | cons hx hr =>
      obtain ⟨xs, ys, rfl, h1, h2⟩ := madeL_append hr
      exact ⟨_ :: xs, ys, rfl, .cons hx h1, h2⟩

/-- The instance of a text run is one text node, and its data is EvaluateTextRun of the run in the scope
    of the instantiation or update
    (markup.expression-tag.stringify, text.runtime.node). -/
theorem made_text {sc : Scope V} {ps : List TPart} {x : Inst V} (h : Made P C sc (.text ps) x) :
    ∃ id s, x = .text id s ∧ textRun C sc ps = .ok s := by
  rcases h with ⟨g, f, p, h⟩ | ⟨g, f, p, y, h⟩
  · simp only [mNode] at h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact ⟨_, s, rfl, hs⟩
  · cases y <;> simp only [uNode] at h
    case text id s0 =>
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      cases E.pure_ok h; exact ⟨id, s, rfl, hs⟩
    all_goals cases h

/-- The instance of a regular element is one element with the namespace and the tag of the node, the state
    of its start tag, and the instances of its content (markup.element.create). -/
theorem made_element {sc : Scope V} {ns : Ns} {t : String} {as : List RAttr} {cs : List RNode} {x : Inst V}
    (h : Made P C sc (.element ns t as cs) x) :
    ∃ id d ks s, x = .elem id ns t d ks ∧ attrsOf C false sc as = .ok d ∧ fragScope C sc cs = .ok s ∧
      MadeL P C s cs ks := by
  rcases h with ⟨g, f, p, h⟩ | ⟨g, f, p, y, h⟩
  · simp only [mNode] at h
    obtain ⟨d, hd, h⟩ := E.bind_ok h
    obtain ⟨s, hs, h⟩ := E.bind_ok h
    obtain ⟨ks, hk, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact ⟨_, d, ks, s, rfl, hd, hs, mList_made cs hk⟩
  · cases y <;> simp only [uNode] at h
    case elem id ns0 t0 d0 k0 =>
      obtain ⟨d, hd, h⟩ := E.bind_ok h
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨ks, hk, h⟩ := E.bind_ok h
      cases E.pure_ok h; exact ⟨id, d, ks, s, rfl, hd, hs, uList_made cs hk⟩
    all_goals cases h

/-- Const tags and snippet blocks own no DOM node (sec-const-tag, sec-snippet-block). -/
theorem made_decl {sc : Scope V} {n : RNode} {x : Inst V} (hn : (∃ a b, n = .constTag a b) ∨ ∃ a b, n = .snippet a b)
    (h : Made P C sc n x) : x = .none := by
  rcases hn with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;> rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, y, h⟩
  · simp only [mNode] at h; exact (E.pure_ok h).symm
  · cases y <;> simp only [uNode] at h
    case none => exact (E.pure_ok h).symm
    all_goals cases h
  · simp only [mNode] at h; exact (E.pure_ok h).symm
  · cases y <;> simp only [uNode] at h
    case none => exact (E.pure_ok h).symm
    all_goals cases h

end

theorem domL_append (a b : List (Inst V)) : domL (a ++ b) = domL a ++ domL b := by
  induction a with
  | nil => simp [domL]
  | cons x xs ih => simp [domL, ih, List.append_assoc]

/-! ## Tags -/

theorem toList_inj {a b : String} (h : a.toList = b.toList) : a = b := String.toList_inj.mp h

theorem dec_comment (data : String) : decTag (encComment data) = .comment data := by
  simp [decTag, encComment, String.ofList_toList]

theorem dropWhile_none {l : List Char} (h : ' ' ∉ l) : l.dropWhile (· != ' ') = [] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : c ≠ ' ' := fun e => h (e ▸ List.mem_cons_self ..)
    simp [hc, ih (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem split_space {l r : List Char} (h : ' ' ∉ l) :
    (l ++ ' ' :: r).dropWhile (· != ' ') = ' ' :: r ∧ (l ++ ' ' :: r).takeWhile (· != ' ') = l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : c ≠ ' ' := fun e => h (e ▸ List.mem_cons_self ..)
    have := ih (fun hm => h (List.mem_cons_of_mem _ hm))
    simp [hc, this]

/-- **The tag of an element gives back its local name and its `is` value** (markup.element.create,
    markup.element.is-static), for every name that the lowering admits. -/
theorem dec_tag {t : String} (ht : tagOk t = true) (is : Option String) : decTag (encTag t is) = .elem t is := by
  simp only [tagOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at ht
  obtain ⟨h1, h2⟩ := ht
  have hs : ' ' ∉ t.toList := by simpa using h1
  cases is with
  | none =>
    unfold decTag encTag; dsimp only
    split
    · rename_i ds he; exact absurd (by simp [he]) h2
    · rw [dropWhile_none hs]
  | some v =>
    unfold decTag encTag; dsimp only
    rw [String.toList_ofList]
    split
    · rename_i ds he
      cases ht : t.toList with
      | nil => rw [ht] at he; simp at he
      | cons c l => rw [ht] at he h2; simp at he h2; exact absurd he.1 h2
    · rw [(split_space hs).1, (split_space hs).2]
      simp [String.ofList_toList]

/-! ## The monad of the lowering -/

theorem lm_bind {α β : Type} {m : LM α} {k : α → LM β} {s : LState} {b : β} {s' : LState}
    (h : (m >>= k) s = .ok (b, s')) : ∃ a s1, m s = .ok (a, s1) ∧ k a s1 = .ok (b, s') := by
  change (StateT.bind m k) s = _ at h
  simp only [StateT.bind] at h
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem lm_pure {α : Type} {a b : α} {s s' : LState} (h : (pure a : LM α) s = .ok (b, s')) :
    a = b ∧ s = s' := by cases h; exact ⟨rfl, rfl⟩

theorem lm_lift {α : Type} {x : Except String α} {b : α} {s s' : LState}
    (h : (liftM x : LM α) s = .ok (b, s')) : x = .ok b ∧ s = s' := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨rfl, rfl⟩

theorem lm_throw {α : Type} {e : String} {b : α} {s s' : LState}
    (h : (throw e : LM α) s = .ok (b, s')) : False := by cases h

end SvelteRender.Pkg02Markup08
