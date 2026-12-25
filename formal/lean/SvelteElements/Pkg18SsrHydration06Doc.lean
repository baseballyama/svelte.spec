/-
  Annex D.12 (SvelteElements), package 18-ssr-hydration-06: node documents
  (api.mount.other-document).

  The other models have no node documents. Here every node of the array store of
  `RendererBlocksArray.lean` has one, and the operations of the DOM renderer change it as the DOM
  standard says:

  * a creation call gives the new node a document `mk n` that has nothing to do with the target.
    `mk` is a parameter: an implementation creates nodes with the methods of the global document,
    or by cloning a template, whose content belongs to a third document;
  * `insert` adopts: the inserted node and every descendant of it get the node document of the new
    parent (`adopt`). No other operation changes a node document.

  `docX mk` is the DOM renderer with these documents. The programs of `mount` and of the updates are
  those that `RendererBlocks*.lean` derives from the client model (`runProg`), so what is proved
  holds for every template, every state and every sequence of updates of the client model.

  Theorems:

  * `exec_docInv`: along every program (with any calls), every node has the document of its parent.
  * `exec_ref`: a program that inserts only nodes it created leaves the documents of the nodes
    that existed before as they were, and has the tree and the listeners of `execRefX`.
  * `exec_forget`: for every program, the run in one document and the run in another (any
    assignment of documents, any `mk`) have the same tree, the same listeners, the same nodes and
    the same outcome.
  * `mount_other_document`: the requirement, for `mount` followed by any updates.
  * `dispatch_path`: an event at a node below the target runs the handlers of the node and of its
    ancestors up to the target, whatever the documents.
-/
import SvelteElements.RendererBlocksRun
import SvelteElements.RendererBlocksArray

namespace SvelteElements.Pkg18SsrHydration06Doc

open SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## The state: nodes, listeners, node documents -/

/-- A state of the DOM (api.mount.other-document): the nodes, the next node to create, the
    registered listeners, and the node document of each node. -/
structure DSt where
  st : AStore
  next : Nat
  regs : List (Reg Nat)
  docs : Nat → Nat

/-- The parent of a node. -/
def parentOf (st : Store Nat String) (m : Nat) : Option Nat := (st m).bind (·.parent)

/-- Whether `c` is reached from `m` by at most `k` steps to the parent: whether `m` is `c` or a
    descendant of `c`, for a `k` that is at least the number of nodes. -/
def climb (st : Store Nat String) : Nat → Nat → Nat → Bool
  | 0, c, m => decide (m = c)
  | k + 1, c, m => decide (m = c) || match parentOf st m with
    | some q => climb st k c q
    | none => false

/-- "Adopt" of the DOM standard (api.mount.other-document): the node `c` and its descendants get
    the document `d`. -/
def adopt (s : DSt) (c d : Nat) : Nat → Nat :=
  fun m => if climb s.st.toStore (s.next + 1) c m then d else s.docs m

/-- `insertBefore(c, a)` on `p` for a node that is not a fragment: `c` is adopted into the node
    document of `p` and inserted. -/
def ins (s : DSt) (p c : Nat) (a : Option Nat) : DSt :=
  { s with st := s.st.insert p c a, docs := adopt s c (s.docs p) }

/-- `insertBefore` on `p`: a fragment inserts its children in order; a node before itself stays
    (its parent, and so its document, do not change). A call whose parent is not a node changes
    nothing (it is not a valid call). -/
def insX (s : DSt) (p c : Nat) (a : Option Nat) : DSt :=
  if s.next ≤ p then s else
  match s.st.get c with
  | some r =>
    match r.kind with
    | .fragment => r.children.foldl (fun t ch => ins t p ch a) s
    | _ => if a = some c then s else ins s p c a
  | none => s

/-- A creation: the new node has the document `mk n`, not the document of the target. -/
def newNode (mk : Nat → Nat) (k : Kind String) (s : DSt) : Nat × DSt :=
  (s.next, { st := s.st.alloc s.next k, next := s.next + 1, regs := s.regs,
             docs := fun m => if m = s.next then mk m else s.docs m })

/-- Change of one record: no document changes. -/
def onSt (f : AStore → AStore) (s : DSt) : DSt := { s with st := f s.st }

/-- The DOM as an extended renderer, with node documents (api.mount.other-document). -/
def docX {E : Type} (mk : Nat → Nat) : XRenderer String DSt Nat E where
  createFragment := newNode mk .fragment
  createElement name := newNode mk (.element name [])
  createText t := newNode mk (.text t)
  createComment d := newNode mk (.comment d)
  getNodeType s n := domRenderer.getNodeType (s.st.toStore, s.next) n
  getText s n := domRenderer.getText (s.st.toStore, s.next) n
  setText n t := onSt (·.upd n fun r => { r with kind := r.kind.withText t })
  getAttribute s n k := domRenderer.getAttribute (s.st.toStore, s.next) n k
  setAttribute n k v := onSt (·.upd n fun r => { r with kind := r.kind.withAttr k v })
  removeAttribute n k := onSt (·.upd n fun r => { r with kind := r.kind.withoutAttr k })
  hasAttribute s n k := domRenderer.hasAttribute (s.st.toStore, s.next) n k
  getFirstChild s n := domRenderer.getFirstChild (s.st.toStore, s.next) n
  getLastChild s n := domRenderer.getLastChild (s.st.toStore, s.next) n
  getNextSibling s n := domRenderer.getNextSibling (s.st.toStore, s.next) n
  getParent s n := domRenderer.getParent (s.st.toStore, s.next) n
  insert p c a s := insX s p c a
  remove n := onSt (·.detach n)
  addEventListener n t c l s := .ok { s with regs := s.regs ++ [(n, t, c, l)] }
  removeEventListener n t c l s := .ok { s with regs := eraseReg (n, t, c, l) s.regs }
  connect _ _ s := .ok (none, s)

theorem docX_create {E : Type} (mk : Nat → Nat) (k : NewKind) (s : DSt) :
    (docX (E := E) mk).toRenderer.create k s = newNode mk k.kind s := by
  cases k <;> rfl

/-- The kind of the node of a connection: `docX` has no connection with a node. -/
def ko : DSt → Nat → Kind String := fun _ _ => .fragment

/-! ## Invariants of every program -/

/-- An invariant of the states of `docX` that each call preserves holds after every program. -/
theorem exec_inv {E : Type} (mk : Nat → Nat) (I : DSt → Prop)
    (hnew : ∀ s k, I s → I (newNode mk k s).2)
    (hupd : ∀ s n f, (∀ r, (f r).parent = r.parent) → I s → I (onSt (·.upd n f) s))
    (hrem : ∀ s n, I s → I (onSt (·.detach n) s))
    (hins : ∀ s p c a, I s → I (insX s p c a))
    (hreg : ∀ s rs, I s → I { s with regs := rs }) :
    ∀ (p : XProg String E) (s : DSt) (env : List Nat), I s →
      I (execX (docX mk) ko p s env).st := by
  intro p
  induction p with
  | done => intro s env h; exact h
  | create k next ih =>
    intro s env h
    simp only [execX, docX_create]
    exact ih _ _ (hnew s _ h)
  | setText x t next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hupd s _ _ (fun _ => rfl) h)
    · exact h
  | setAttribute x k v next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hupd s _ _ (fun _ => rfl) h)
    · exact h
  | removeAttribute x k next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hupd s _ _ (fun _ => rfl) h)
    · exact h
  | insert q x a next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hins s _ _ _ h)
    · exact h
  | remove x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hrem s _ h)
    · exact h
  | getNodeType x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | getText x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | getAttribute x k next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | hasAttribute x k next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | getFirstChild x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | getLastChild x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | getNextSibling x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | getParent x next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | addListener x t c l next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hreg s _ h)
    · exact h
  | removeListener x t c l next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ (hreg s _ h)
    · exact h
  | connect pa a next ih =>
    intro s env h; simp only [execX]; split
    · exact ih _ _ _ h
    · exact h
  | raise e => intro s env h; exact h
  | boundary body hd next ihb ihh ihn =>
    intro s env h
    have h1 := ihb s env h
    simp only [execX]
    split
    · exact ihn _ _ h1
    · exact h1
    · have h2 := fun a b => ihh a b _ (execX (docX mk) ko body s env).env h1
      split
      · exact ihn _ _ (h2 _ _)
      · exact h2 _ _

/-! ## Parents -/

theorem parentOf_upd (st : Store Nat String) (n : Nat) (f : Rec Nat String → Rec Nat String)
    (hf : ∀ r, (f r).parent = r.parent) (m : Nat) : parentOf (st.upd n f) m = parentOf st m := by
  unfold parentOf Store.upd
  by_cases h : m = n
  · subst h; cases hm : st m <;> simp [hf]
  · simp [h]

theorem parentOf_detach (st : Store Nat String) (c m : Nat) :
    parentOf (st.detach c) m = if m = c then none else parentOf st m := by
  unfold Store.detach
  cases hc : st c with
  | none =>
    simp only
    by_cases h : m = c
    · subst h; simp [parentOf, hc]
    · simp [h]
  | some r =>
    obtain ⟨k, ch, par⟩ := r
    cases par with
    | none =>
      simp only
      by_cases h : m = c
      · subst h; simp [parentOf, hc]
      · simp [h]
    | some p =>
      simp only
      by_cases h : m = c
      · subst h
        simp only [ite_true, parentOf, Store.upd]
        split <;> cases st m <;> simp
      · simp only [h, ite_false]
        have : parentOf ((st.upd p fun r => { r with children := eraseN c r.children }).upd c
            fun r => { r with parent := none }) m =
            parentOf (st.upd p fun r => { r with children := eraseN c r.children }) m := by
          simp [parentOf, Store.upd, h]
        rw [this]; exact parentOf_upd _ _ _ (by simp) _

theorem parentOf_insert_ne (st : Store Nat String) (p c : Nat) (a : Option Nat) (m : Nat) (h : m ≠ c) :
    parentOf (st.insert p c a) m = parentOf st m := by
  unfold Store.insert
  have : parentOf (((st.detach c).upd p fun r => { r with children := insBefore c a r.children }).upd c
      fun r => { r with parent := some p }) m =
      parentOf ((st.detach c).upd p fun r => { r with children := insBefore c a r.children }) m := by
    simp [parentOf, Store.upd, h]
  rw [this, parentOf_upd _ _ _ (by simp), parentOf_detach]
  simp [h]

theorem parentOf_insert_self (st : Store Nat String) (p c q : Nat) (a : Option Nat)
    (h : parentOf (st.insert p c a) c = some q) : q = p := by
  unfold Store.insert parentOf at h
  simp only [Store.upd, ite_true] at h
  revert h
  split
  · rename_i e; subst e; cases st.detach c c <;> simp; intro h; exact h.symm
  · cases st.detach c c <;> simp; intro h; exact h.symm

/-! ## Climbing to an ancestor with as many steps as there are nodes is enough -/

/-- The ancestor `i` steps above `m`. -/
def up (st : Store Nat String) : Nat → Nat → Option Nat
  | 0, m => some m
  | i + 1, m => (parentOf st m).bind (up st i)

theorem climb_iff (st : Store Nat String) (c : Nat) : ∀ (k m : Nat),
    climb st k c m = true ↔ ∃ i, i ≤ k ∧ up st i m = some c
  | 0, m => by
    simp only [climb, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨0, Nat.le_refl _, by simp [up, h]⟩
    · rintro ⟨i, hi, h⟩
      obtain rfl : i = 0 := by omega
      simpa [up] using h
  | k + 1, m => by
    simp only [climb, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact ⟨0, by omega, by simp [up, h]⟩
      · cases hp : parentOf st m with
        | none => rw [hp] at h; simp at h
        | some q =>
          rw [hp] at h
          obtain ⟨i, hi, hu⟩ := (climb_iff st c k q).mp h
          exact ⟨i + 1, by omega, by simp [up, hp, hu]⟩
    · rintro ⟨i, hi, hu⟩
      cases i with
      | zero => left; simpa [up] using hu
      | succ i =>
        right
        cases hp : parentOf st m with
        | none => simp [up, hp] at hu
        | some q => exact (climb_iff st c k q).mpr ⟨i, by omega, by simpa [up, hp] using hu⟩

theorem up_add (st : Store Nat String) : ∀ (i j m : Nat), up st (i + j) m = (up st i m).bind (up st j)
  | 0, j, m => by simp [up]
  | i + 1, j, m => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [up]
    cases parentOf st m with
    | none => rfl
    | some q => simpa using up_add st i j q

/-- Among `n + 1` numbers below `n`, two are equal. -/
theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) → ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl _)) (by omega)
  | n + 1, f, h => by
    by_cases hx : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, he⟩ := hx
      exact ⟨i, n + 1, by omega, Nat.le_refl _, he⟩
    · have hne : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi he => hx ⟨i, hi, he⟩
      obtain ⟨i, j, h1, h2, h3⟩ := pigeon n (fun i => if f i = n then f (n + 1) else f i) (by
        intro i hi
        have a := h i (by omega)
        have b := h (n + 1) (Nat.le_refl _)
        have c := hne i hi
        split <;> omega)
      refine ⟨i, j, h1, by omega, ?_⟩
      have a := hne i (by omega)
      have b := hne j (by omega)
      split at h3 <;> split at h3 <;> omega

/-- Every node at or above `n` is free. -/
def Bound (st : Store Nat String) (n : Nat) : Prop := ∀ m, n ≤ m → st m = none

theorem bound_parent {st : Store Nat String} {n m q : Nat} (hb : Bound st n) (h : parentOf st m = some q) :
    m < n := by
  apply Classical.byContradiction
  intro hc
  simp [parentOf, hb m (by omega)] at h

/-- An ancestor that is reached at all is reached in at most `n` steps, `n` the number of nodes. -/
theorem up_short {st : Store Nat String} {n : Nat} (hb : Bound st n) (c : Nat) :
    ∀ (L m : Nat), up st L m = some c → ∃ i, i ≤ n ∧ up st i m = some c := by
  intro L
  induction L using Nat.strongRecOn with
  | _ L ih =>
    intro m h
    by_cases hL : L ≤ n
    · exact ⟨L, hL, h⟩
    · -- the nodes 0 … n steps above `m` have a parent, so they are below `n`
      have hex : ∀ i, i ≤ n → ∃ x, up st i m = some x ∧ x < n := by
        intro i hi
        have hs := up_add st i (L - i) m
        rw [show i + (L - i) = L by omega, h] at hs
        cases hx : up st i m with
        | none => rw [hx] at hs; simp at hs
        | some x =>
          rw [hx] at hs
          refine ⟨x, rfl, ?_⟩
          have hs' : up st (L - i) x = some c := by simpa using hs.symm
          rw [show L - i = (L - i - 1) + 1 by omega] at hs'
          cases hp : parentOf st x with
          | none => simp [up, hp] at hs'
          | some q => exact bound_parent hb hp
      obtain ⟨i, j, h1, h2, h3⟩ := pigeon n (fun i => (up st i m).getD 0) (by
        intro i hi; obtain ⟨x, hx, hlt⟩ := hex i hi; simp [hx, hlt])
      obtain ⟨x, hx, _⟩ := hex i (by omega)
      obtain ⟨y, hy, _⟩ := hex j h2
      simp only [hx, hy, Option.getD_some] at h3
      subst h3
      have hs := up_add st j (L - j) m
      rw [show j + (L - j) = L by omega, h, hy] at hs
      have hs' : up st (L - j) x = some c := by simpa using hs.symm
      have hnew : up st (i + (L - j)) m = some c := by rw [up_add, hx]; simpa using hs'
      exact ih (i + (L - j)) (by omega) m hnew

/-- A node other than `c` is below `c` exactly when its parent is. -/
theorem climb_step {st : Store Nat String} {n : Nat} (hb : Bound st n) {c m q : Nat} (hm : m ≠ c)
    (hp : parentOf st m = some q) : climb st (n + 1) c m = climb st (n + 1) c q := by
  rw [Bool.eq_iff_iff, climb_iff, climb_iff]
  constructor
  · rintro ⟨i, _, h⟩
    cases i with
    | zero => simp [up] at h; exact absurd h hm
    | succ i =>
      obtain ⟨j, hj, h'⟩ := up_short hb c i q (by simpa [up, hp] using h)
      exact ⟨j, by omega, h'⟩
  · rintro ⟨i, _, h⟩
    obtain ⟨j, hj, h'⟩ := up_short hb c i q h
    exact ⟨j + 1, by omega, by simp [up, hp, h']⟩

theorem climb_self (st : Store Nat String) (k c : Nat) : climb st k c c = true := by
  cases k <;> simp [climb]

/-! ## Every node has the document of its parent -/

/-- The nodes are those below `next`, and every node has the node document of its parent
    (the DOM standard: the nodes of a tree have the same node document). -/
structure DocInv (s : DSt) : Prop where
  bound : Bound s.st.toStore s.next
  par : ∀ m q, parentOf s.st.toStore m = some q → q < s.next
  same : ∀ m q, parentOf s.st.toStore m = some q → s.docs m = s.docs q

theorem bound_upd {st : Store Nat String} {n : Nat} (hb : Bound st n) (x : Nat)
    (f : Rec Nat String → Rec Nat String) : Bound (st.upd x f) n :=
  fun m hm => upd_none (hb m hm)

theorem ins_docInv (s : DSt) (p c : Nat) (a : Option Nat) (hpn : p < s.next) (h : DocInv s) :
    DocInv (ins s p c a) := by
  constructor
  · intro m hm
    simp only [ins, toStore_insert]
    exact insert_none (h.bound m hm)
  · intro m q hp
    simp only [ins, toStore_insert] at hp ⊢
    by_cases hm : m = c
    · subst hm; rw [parentOf_insert_self _ _ _ _ _ hp]; exact hpn
    · rw [parentOf_insert_ne _ _ _ _ _ hm] at hp; exact h.par m q hp
  · intro m q hp
    simp only [ins, toStore_insert] at hp
    simp only [ins, adopt]
    by_cases hm : m = c
    · subst hm
      have := parentOf_insert_self _ _ _ _ _ hp
      subst this
      simp [climb_self]
    · rw [parentOf_insert_ne _ _ _ _ _ hm] at hp
      rw [climb_step h.bound hm hp, h.same m q hp]

theorem insX_ind (I : DSt → Prop) (p : Nat) (a : Option Nat)
    (hins : ∀ s c, p < s.next → I s → I (ins s p c a))
    (s : DSt) (c : Nat) (h : I s) : I (insX s p c a) := by
  have hf : ∀ (l : List Nat) (t : DSt), p < t.next → I t → I (l.foldl (fun t ch => ins t p ch a) t) := by
    intro l
    induction l with
    | nil => intro t _ ht; exact ht
    | cons x l ih => intro t hp ht; exact ih _ hp (hins t x hp ht)
  unfold insX
  split
  · exact h
  · have hp : p < s.next := by omega
    split
    · split
      · exact hf _ _ hp h
      · split
        · exact h
        · exact hins s c hp h
    · exact h

/-- **Every node has the document of its parent, along every program** (api.mount.other-document):
    whatever document the implementation creates its nodes in (`mk`), and whatever calls it
    makes. -/
theorem exec_docInv {E : Type} (mk : Nat → Nat) (p : XProg String E) (s : DSt) (env : List Nat)
    (h : DocInv s) : DocInv (execX (docX mk) ko p s env).st := by
  refine exec_inv mk DocInv ?_ ?_ ?_ ?_ ?_ p s env h
  · intro s k h
    constructor
    · intro m hm
      simp only [newNode] at hm ⊢
      rw [toStore_alloc]
      simp [Store.alloc, show m ≠ s.next by omega, h.bound m (by omega)]
    · intro m q hp
      simp only [newNode] at hp ⊢
      rw [toStore_alloc] at hp
      by_cases hm : m = s.next
      · subst hm; simp [parentOf, Store.alloc] at hp
      · have := h.par m q (by simpa [parentOf, Store.alloc, hm] using hp)
        omega
    · intro m q hp
      simp only [newNode] at hp ⊢
      rw [toStore_alloc] at hp
      by_cases hm : m = s.next
      · subst hm; simp [parentOf, Store.alloc] at hp
      · have hp' : parentOf s.st.toStore m = some q := by simpa [parentOf, Store.alloc, hm] using hp
        have hq : q ≠ s.next := by have := h.par m q hp'; omega
        simp only [hm, hq, ite_false]
        exact h.same m q hp'
  · intro s n f hf h
    constructor
    · simp only [onSt, toStore_upd]; exact bound_upd h.bound _ _
    · intro m q hp
      simp only [onSt, toStore_upd, parentOf_upd _ _ _ hf] at hp ⊢
      exact h.par m q hp
    · intro m q hp
      simp only [onSt, toStore_upd, parentOf_upd _ _ _ hf] at hp ⊢
      exact h.same m q hp
  · intro s n h
    constructor
    · intro m hm; simp only [onSt, toStore_detach]; exact detach_none (h.bound m hm)
    · intro m q hp
      simp only [onSt, toStore_detach, parentOf_detach] at hp ⊢
      split at hp
      · cases hp
      · exact h.par m q hp
    · intro m q hp
      simp only [onSt, toStore_detach, parentOf_detach] at hp ⊢
      split at hp
      · cases hp
      · exact h.same m q hp
  · intro s p c a h; exact insX_ind DocInv p a (fun s c hp h => ins_docInv s p c a hp h) s c h
  · intro s rs h; exact ⟨h.bound, h.par, h.same⟩

/-- The nodes from `n` to the ancestor `c` have one document. -/
theorem docs_up {s : DSt} (h : DocInv s) (c : Nat) : ∀ (i n : Nat), up s.st.toStore i n = some c →
    s.docs n = s.docs c
  | 0, n, hu => by simp [up] at hu; rw [hu]
  | i + 1, n, hu => by
    cases hp : parentOf s.st.toStore n with
    | none => simp [up, hp] at hu
    | some q =>
      rw [h.same n q hp]
      exact docs_up h c i q (by simpa [up, hp] using hu)

/-! ## The programs of mount and updates -/

/-- The programs of `mount` and of the updates: they create elements and texts, change them, insert
    only nodes from `b` on (nodes they created), remove nodes and add listeners. -/
def Upd {E : Type} (b : Nat) : XProg String E → Prop
  | .done => True
  | .create k next => (k.kind (V := String)).type ≠ .fragment ∧ Upd b next
  | .setText _ _ next => Upd b next
  | .setAttribute _ _ _ next => Upd b next
  | .removeAttribute _ _ next => Upd b next
  | .insert _ x a next => b ≤ x ∧ a = none ∧ Upd b next
  | .remove _ next => Upd b next
  | .addListener _ _ _ _ next => Upd b next
  | _ => False

section progs
variable {E : Type} {b : Nat}

theorem upd_attrs (x : Nat) : ∀ (as : List (String × String)) (next : XProg String E), Upd b next →
    Upd b (attrsProg x as next)
  | [], _, h => h
  | _ :: as, next, h => upd_attrs x as next h

theorem upd_evs (x : Nat) : ∀ (evs : List (String × Bool × Nat)) (next : XProg String E), Upd b next →
    Upd b (evsProg x evs next)
  | [], _, h => h
  | _ :: evs, next, h => upd_evs x evs next h

theorem upd_attrPatch (x : Nat) (old new : List (String × String)) (next : XProg String E)
    (h : Upd b next) : Upd b (attrPatch x old new next) := by
  unfold attrPatch
  apply upd_attrs
  generalize old.filter _ = l
  induction l with
  | nil => exact h
  | cons a l ih => exact ih

mutual
theorem upd_mountNode (p : Nat) : ∀ (t : TNode String) (len : Nat) (k : Nat → XProg String E), b ≤ len →
    (∀ l, b ≤ l → Upd b (k l)) → Upd b (mountNode p t len k)
  | .text s, len, k, hb, hk => by
    simp only [mountNode, Upd]
    exact ⟨by simp [NewKind.kind, Kind.type], hb, trivial, hk _ (by omega)⟩
  | .elem name as evs cs, len, k, hb, hk => by
    simp only [mountNode, Upd]
    refine ⟨by simp [NewKind.kind, Kind.type], upd_attrs _ _ _ (upd_evs _ _ _ ?_)⟩
    exact upd_mountList len cs (len + 1) _ (by omega) (fun l hl => ⟨hb, rfl, hk l hl⟩)
theorem upd_mountList (p : Nat) : ∀ (ts : List (TNode String)) (len : Nat) (k : Nat → XProg String E),
    b ≤ len → (∀ l, b ≤ l → Upd b (k l)) → Upd b (mountList p ts len k)
  | [], len, k, hb, hk => by simpa [mountList] using hk len hb
  | t :: ts, len, k, hb, hk => by
    simp only [mountList]
    exact upd_mountNode p t len _ hb (fun l hl => upd_mountList p ts l k hl hk)
end

theorem pos_mem_posT : ∀ (o : PN), o.pos ∈ posT o
  | .text _ _ _ => by simp [posT, PN.pos]
  | .elem _ _ _ _ _ _ => by simp [posT, PN.pos]

theorem posL_append : ∀ (a c : List PN), posL (a ++ c) = posL a ++ posL c
  | [], _ => rfl
  | t :: a, c => by simp [posL, posL_append a c]

theorem upd_removeAll : ∀ (xs : List Nat) (k : XProg String E), Upd b k → Upd b (removeAll xs k)
  | [], _, h => h
  | _ :: xs, k, h => upd_removeAll xs k h

theorem pick_ge {t : INode} {avail : List PN} {o : PN} {rest : List PN} (h : pick t avail = some (o, rest))
    (ha : ∀ y ∈ posL avail, b ≤ y) : (∀ y ∈ posT o, b ≤ y) ∧ ∀ y ∈ posL rest, b ≤ y := by
  obtain ⟨x, z, rfl, rfl, _⟩ := pick_some t avail o rest h
  simp only [posL_append, posL, List.mem_append] at ha ⊢
  exact ⟨fun y hy => ha y (.inr (.inl hy)), fun y hy => ha y (hy.imp id .inr)⟩

mutual
theorem upd_patchP : ∀ (t : INode) (o : PN) (len : Nat) (k : Nat → XProg String E), b ≤ len →
    (∀ y ∈ posT o, b ≤ y) → (∀ l, b ≤ l → Upd b (k l)) → Upd b (patchP o t len k)
  | .text _ s, .text _ x _, len, k, hb, _, hk => by simpa [patchP, Upd] using hk len hb
  | .elem _ _ as' _ cs', .elem _ x _ as _ cs, len, k, hb, ho, hk => by
    simp only [patchP]
    exact upd_attrPatch _ _ _ _ (upd_updL cs' x cs len k hb (fun y hy => ho y (by simp [posT, hy])) hk)
  | .text _ _, .elem _ _ _ _ _ _, len, k, hb, _, hk => by simpa [patchP] using hk len hb
  | .elem _ _ _ _ _, .text _ _ _, len, k, hb, _, hk => by simpa [patchP] using hk len hb
theorem upd_updL : ∀ (news : List INode) (p : Nat) (avail : List PN) (len : Nat)
    (k : Nat → XProg String E), b ≤ len → (∀ y ∈ posL avail, b ≤ y) → (∀ l, b ≤ l → Upd b (k l)) →
    Upd b (updL p avail news len k)
  | [], p, avail, len, k, hb, _, hk => by simp only [updL]; exact upd_removeAll _ _ (hk len hb)
  | t :: ts, p, avail, len, k, hb, ha, hk => by
    simp only [updL]
    split
    · rename_i o rest hp
      obtain ⟨h1, h2⟩ := pick_ge hp ha
      exact upd_patchP t o len _ hb h1 (fun l hl =>
        ⟨h1 _ (pos_mem_posT o), rfl, upd_updL ts p rest l k hl h2 hk⟩)
    · exact upd_mountNode p (strip t) len _ hb (fun l hl => upd_updL ts p avail l k hl ha hk)
end

mutual
theorem resP_ge : ∀ (t : INode) (o : PN) (len : Nat), b ≤ len → (∀ y ∈ posT o, b ≤ y) →
    (∀ y ∈ posT (resP o t len).1, b ≤ y) ∧ b ≤ (resP o t len).2
  | .text _ s, .text _ x _, len, hb, ho => by simpa [resP, posT, hb] using ho
  | .elem _ _ as' _ cs', .elem _ x _ as _ cs, len, hb, ho => by
    have h := resL_ge cs' cs len hb (fun y hy => ho y (by simp [posT, hy]))
    refine ⟨fun y hy => ?_, h.2⟩
    simp only [resP, posT, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ho _ (by simp [posT])
    · exact h.1 y hy
  | .text _ _, .elem _ _ _ _ _ _, len, hb, ho => by simpa [resP, hb] using ho
  | .elem _ _ _ _ _, .text _ _ _, len, hb, ho => by simpa [resP, hb] using ho
theorem resL_ge : ∀ (news : List INode) (avail : List PN) (len : Nat), b ≤ len →
    (∀ y ∈ posL avail, b ≤ y) →
    (∀ y ∈ posL (resL avail news len).1, b ≤ y) ∧ b ≤ (resL avail news len).2
  | [], avail, len, hb, _ => by simp [resL, posL, hb]
  | t :: ts, avail, len, hb, ha => by
    simp only [resL]
    split
    · rename_i o rest hp
      obtain ⟨h1, h2⟩ := pick_ge hp ha
      have g1 := resP_ge t o len hb h1
      have g2 := resL_ge ts rest _ g1.2 h2
      refine ⟨fun y hy => ?_, g2.2⟩
      simp only [posL, List.mem_append] at hy
      exact hy.elim (g1.1 y) (g2.1 y)
    · have g2 := resL_ge ts avail (len + sizeT (strip t)) (by omega) ha
      refine ⟨fun y hy => ?_, g2.2⟩
      simp only [posL, List.mem_append] at hy
      rcases hy with hy | hy
      · have := (posT_pnOf t len y hy).1; omega
      · exact g2.1 y hy
end

theorem upd_chain (p : Nat) : ∀ (rest : List (List INode)) (pns : List PN) (len : Nat)
    (k : Nat → XProg String E), b ≤ len → (∀ y ∈ posL pns, b ≤ y) → (∀ l, b ≤ l → Upd b (k l)) →
    Upd b (updChain p pns rest len k)
  | [], _, len, k, hb, _, hk => by simpa [updChain] using hk len hb
  | news :: rest, pns, len, k, hb, ha, hk => by
    simp only [updChain]
    exact upd_updL news p pns len _ hb ha (fun l hl =>
      upd_chain p rest _ l k hl (resL_ge news pns len hb ha).1 hk)

/-- The program of a mount followed by any updates inserts only nodes that it created. -/
theorem upd_runProg (p : Nat) (first : List INode) (rest : List (List INode)) (k : Nat → XProg String E)
    (hk : ∀ l, b ≤ l → Upd b (k l)) : Upd b (runProg p first rest b k) := by
  unfold runProg
  exact upd_mountList p _ b _ (Nat.le_refl _) (fun l hl =>
    upd_chain p rest _ l k hl (fun y hy => (posL_pnOfL first b y hy).1) hk)

end progs

/-! ## The nodes of the host keep their documents -/

/-- The host: the nodes below `b` have their parents below `b`, and the nodes from `b` on are not
    fragments. -/
structure Host (b : Nat) (s : DSt) : Prop where
  closed : ∀ m q, m < b → parentOf s.st.toStore m = some q → q < b
  noFrag : ∀ m r, b ≤ m → s.st.toStore m = some r → r.kind.type ≠ .fragment

theorem climb_host {b : Nat} {s : DSt} (h : Host b s) {c : Nat} (hc : b ≤ c) :
    ∀ (k m : Nat), m < b → climb s.st.toStore k c m = false
  | 0, m, hm => by simp [climb]; omega
  | k + 1, m, hm => by
    simp only [climb, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨by omega, ?_⟩
    cases hp : parentOf s.st.toStore m with
    | none => rfl
    | some q => exact climb_host h hc k q (h.closed m q hm hp)

theorem kind_upd {st : Store Nat String} (n : Nat) (f : Rec Nat String → Rec Nat String)
    (hf : ∀ r, (f r).kind.type = r.kind.type) (T : NodeType) (m : Nat)
    (h : ∀ r, st m = some r → r.kind.type ≠ T) : ∀ r, st.upd n f m = some r → r.kind.type ≠ T := by
  intro r hr
  unfold Store.upd at hr
  split at hr
  · rename_i e; subst e
    cases hm : st m with
    | none => simp [hm] at hr
    | some r0 => rw [hm] at hr; simp at hr; subst hr; rw [hf]; exact h r0 hm
  · exact h r hr

theorem kind_detach {st : Store Nat String} (n : Nat) (T : NodeType) (m : Nat)
    (h : ∀ r, st m = some r → r.kind.type ≠ T) : ∀ r, st.detach n m = some r → r.kind.type ≠ T := by
  unfold Store.detach
  cases st n with
  | none => exact h
  | some r =>
    obtain ⟨k, ch, par⟩ := r
    cases par with
    | none => exact h
    | some p => exact kind_upd _ _ (by simp) T m (kind_upd _ _ (by simp) T m h)

theorem withText_type (t : String) (k : Kind String) : (k.withText t).type = k.type := by cases k <;> rfl
theorem withAttr_type (a v : String) (k : Kind String) : (k.withAttr a v).type = k.type := by cases k <;> rfl
theorem withoutAttr_type (a : String) (k : Kind String) : (k.withoutAttr a).type = k.type := by
  cases k <;> rfl

theorem host_upd {b : Nat} {s : DSt} (h : Host b s) (n : Nat) (f : Rec Nat String → Rec Nat String)
    (hf : ∀ r, (f r).parent = r.parent) (hk : ∀ r, (f r).kind.type = r.kind.type) :
    Host b (onSt (·.upd n f) s) := by
  constructor
  · intro m q hm hp
    simp only [onSt, toStore_upd, parentOf_upd _ _ _ hf] at hp
    exact h.closed m q hm hp
  · intro m r hm hr
    simp only [onSt, toStore_upd] at hr
    exact kind_upd n f hk _ m (fun r => h.noFrag m r hm) r hr

theorem host_ins {b : Nat} {s : DSt} (h : Host b s) (p c : Nat) (a : Option Nat) (hc : b ≤ c) :
    Host b (ins s p c a) ∧ ∀ m, m < b → (ins s p c a).docs m = s.docs m := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m q hm hp
    simp only [ins, toStore_insert] at hp
    rw [parentOf_insert_ne _ _ _ _ _ (by omega)] at hp
    exact h.closed m q hm hp
  · intro m r hm hr
    simp only [ins, toStore_insert, Store.insert] at hr
    exact kind_upd _ _ (by simp) _ m (kind_upd _ _ (by simp) _ m
      (kind_detach _ _ m (fun r => h.noFrag m r hm))) r hr
  · intro m hm
    simp [ins, adopt, climb_host h hc _ m hm]

theorem insX_eq {b : Nat} {s : DSt} (h : Host b s) (p c : Nat) (a : Option Nat) (hc : b ≤ c)
    (hp : p < s.next) :
    (insX s p c a).st.toStore = s.st.toStore.insertX p c a ∧ (insX s p c a).next = s.next ∧
      (insX s p c a).regs = s.regs ∧ Host b (insX s p c a) ∧
      ∀ m, m < b → (insX s p c a).docs m = s.docs m := by
  have hg : s.st.get c = s.st.toStore c := rfl
  unfold insX Store.insertX
  rw [ite_eq_right (by omega), hg]
  cases hr : s.st.toStore c with
  | none => exact ⟨rfl, rfl, rfl, h, fun _ _ => rfl⟩
  | some r =>
    have hn := h.noFrag c r hc hr
    have key : ∀ (q : Prop) [Decidable q],
        (if q then s else ins s p c a).st.toStore = (if q then s.st.toStore else s.st.toStore.insert p c a) ∧
          (if q then s else ins s p c a).next = s.next ∧ (if q then s else ins s p c a).regs = s.regs ∧
          Host b (if q then s else ins s p c a) ∧
          ∀ m, m < b → (if q then s else ins s p c a).docs m = s.docs m := by
      intro q _
      split
      · exact ⟨rfl, rfl, rfl, h, fun _ _ => rfl⟩
      · have := host_ins h p c a hc
        exact ⟨by simp [ins, toStore_insert], rfl, rfl, this.1, this.2⟩
    cases hk : r.kind with
    | fragment => rw [hk] at hn; exact absurd rfl hn
    | element _ _ => simp only [hk]; exact key _
    | text _ => simp only [hk]; exact key _
    | comment _ => simp only [hk]; exact key _

/-! ## The run with documents is the run of the other models -/

theorem range_get {n x : Nat} (h : x < n) : (List.range n)[x]? = some x := by simp [h]

theorem hasType_lt {st : Store Nat String} {n x : Nat} {ts : List NodeType} (hb : Bound st n)
    (h : st.hasType x ts = true) : x < n := by
  apply Classical.byContradiction
  intro hc
  exact hasType_some h (hb x (by omega))

/-- **The run with documents does what the reference run does** (api.mount.other-document,
    sec-annex-d-elements-rblocks): for a program of `mount` and updates that the reference store
    runs to its end, `docX` runs it to its end, with the same nodes and listeners, and the nodes
    of the host keep their documents. -/
theorem exec_ref {E : Type} (mk : Nat → Nat) (b : Nat) : ∀ (p : XProg String E) (s : DSt)
    (τ : List (Out String E)) (B' : XRef String) (len' : Nat) (e : Option E) (τ' : List (Out String E)),
    Upd b p → DocInv s → Host b s → b ≤ s.next → (∀ o ∈ τ, o = .ok) →
    execRefX p (s.st.toStore, s.regs) s.next τ = some (B', len', e, τ') →
    let r := execX (docX mk) ko p s (List.range s.next)
    r.stop = none ∧ r.st.st.toStore = B'.1 ∧ r.st.regs = B'.2 ∧ r.st.next = len' ∧
      r.env = List.range len' ∧ ∀ m, m < b → r.st.docs m = s.docs m := by
  intro p
  induction p with
  | done =>
    intro s τ B' len' e τ' _ _ _ _ _ h
    simp only [execRefX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _, _⟩ := h
    simp [execX]
  | create k next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [Upd] at hu
    simp only [execRefX] at h
    have hd' : DocInv (newNode mk k.kind s).2 := by
      have := exec_docInv (E := E) mk (.create k .done) s [] hd
      simpa [execX, docX_create] using this
    have hh' : Host b (newNode mk k.kind s).2 := by
      constructor
      · intro m q hm hp
        simp only [newNode, toStore_alloc] at hp
        exact hh.closed m q hm (by simpa [parentOf, Store.alloc, show m ≠ s.next by omega] using hp)
      · intro m r hm hr
        simp only [newNode, toStore_alloc, Store.alloc] at hr
        split at hr
        · simp at hr; subst hr; exact hu.1
        · exact hh.noFrag m r hm hr
    have := ih (newNode mk k.kind s).2 τ B' len' e τ' hu.2 hd' hh' (by simp [newNode]; omega) hτ
      (by simpa [newNode, toStore_alloc] using h)
    simp only [execX, docX_create]
    rw [show List.range s.next ++ [(newNode mk k.kind s).1] = List.range (newNode mk k.kind s).2.next by
      simp [newNode, List.range_succ]]
    refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, fun m hm => ?_⟩
    rw [this.2.2.2.2.2 m hm]
    simp [newNode, show m ≠ s.next by omega]
  | setText x t next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      have hx := range_get (hasType_lt hd.bound ht)
      have hd' := exec_docInv (E := E) mk (.setText x t .done) s (List.range s.next) hd
      simp only [execX, hx] at hd' ⊢
      exact ih _ τ B' len' e τ' hu hd' (host_upd hh x _ (by simp) (by simp [withText_type])) hb hτ
        (by simpa [docX, onSt, toStore_upd, Store.setText] using h)
    · cases h
  | setAttribute x k v next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      have hx := range_get (hasType_lt hd.bound ht)
      have hd' := exec_docInv (E := E) mk (.setAttribute x k v .done) s (List.range s.next) hd
      simp only [execX, hx] at hd' ⊢
      exact ih _ τ B' len' e τ' hu hd' (host_upd hh x _ (by simp) (by simp [withAttr_type])) hb hτ
        (by simpa [docX, onSt, toStore_upd, Store.setAttribute] using h)
    · cases h
  | removeAttribute x k next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      have hx := range_get (hasType_lt hd.bound ht)
      have hd' := exec_docInv (E := E) mk (.removeAttribute x k .done) s (List.range s.next) hd
      simp only [execX, hx] at hd' ⊢
      exact ih _ τ B' len' e τ' hu hd' (host_upd hh x _ (by simp) (by simp [withoutAttr_type])) hb hτ
        (by simpa [docX, onSt, toStore_upd, Store.removeAttribute] using h)
    · cases h
  | insert q x a next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [Upd] at hu
    simp only [execRefX] at h
    split at h
    · rename_i hok
      have hok' := hok
      simp only [Store.okInsertX, Bool.and_eq_true] at hok'
      have hq := hasType_lt hd.bound hok'.1.1.1.1
      have hx := hasType_lt hd.bound hok'.1.1.1.2
      have ha : optNode (List.range s.next) a = some a := by rw [hu.2.1]; rfl
      have hd' := exec_docInv (E := E) mk (.insert q x a .done) s (List.range s.next) hd
      simp only [execX, range_get hq, range_get hx, ha] at hd' ⊢
      obtain ⟨g1, g2, g3, g4, g5⟩ := insX_eq hh q x a hu.1 hq
      have := ih (insX s q x a) τ B' len' e τ' hu.2.2 hd' g4 (by omega) hτ (by rw [g1, g2, g3]; exact h)
      rw [g2] at this
      refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, fun m hm => ?_⟩
      rw [← g5 m hm]; exact this.2.2.2.2.2 m hm
    · cases h
  | remove x next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      have hx := range_get (hasType_lt hd.bound ht)
      have hd' := exec_docInv (E := E) mk (.remove x .done) s (List.range s.next) hd
      simp only [execX, hx] at hd' ⊢
      refine ih _ τ B' len' e τ' hu hd' ?_ hb hτ
        (by simpa [docX, onSt, toStore_detach, Store.remove] using h)
      constructor
      · intro m q hm hp
        simp only [docX, onSt, toStore_detach, parentOf_detach] at hp
        split at hp
        · cases hp
        · exact hh.closed m q hm hp
      · intro m r hm hr
        simp only [docX, onSt, toStore_detach] at hr
        exact kind_detach _ _ m (fun r => hh.noFrag m r hm) r hr
    · cases h
  | addListener x t c l next ih =>
    intro s τ B' len' e τ' hu hd hh hb hτ h
    simp only [execRefX] at h
    split at h
    · rename_i ht
      have hx := range_get (hasType_lt hd.bound ht)
      split at h
      · rename_i τ1
        have := ih { s with regs := s.regs ++ [(x, t, c, l)] } τ1 B' len' e τ' hu ⟨hd.bound, hd.par, hd.same⟩
          ⟨hh.closed, hh.noFrag⟩ hb (fun o ho => hτ o (List.mem_cons_of_mem _ ho)) h
        simp only [execX, hx]
        exact this
      · exact absurd (hτ _ (List.mem_cons_self ..)) (by simp)
      · cases h
    · cases h
  | _ => intro s τ B' len' e τ' hu; exact hu.elim

/-! ## The document does not matter -/

/-- Two states that differ only in the node documents. -/
def SameDom (s s' : DSt) : Prop := s.st = s'.st ∧ s.next = s'.next ∧ s.regs = s'.regs

theorem insX_same {s s' : DSt} (h : SameDom s s') (p c : Nat) (a : Option Nat) :
    SameDom (insX s p c a) (insX s' p c a) := by
  have hi : ∀ (t t' : DSt) (c : Nat), SameDom t t' → SameDom (ins t p c a) (ins t' p c a) := by
    intro t t' c ht; exact ⟨by simp [ins, ht.1], ht.2.1, ht.2.2⟩
  have hf : ∀ (l : List Nat) (t t' : DSt), SameDom t t' →
      SameDom (l.foldl (fun t ch => ins t p ch a) t) (l.foldl (fun t ch => ins t p ch a) t') := by
    intro l
    induction l with
    | nil => intro t t' ht; exact ht
    | cons x l ih => intro t t' ht; exact ih _ _ (hi t t' x ht)
  unfold insX
  rw [← h.1, ← h.2.1]
  split
  · exact h
  · split
    · split
      · exact hf _ _ _ h
      · split
        · exact h
        · exact hi _ _ _ h
    · exact h

/-- **The run does not depend on the documents** (api.mount.other-document: "the instance MUST
    behave as in the global document"): for every program, two runs from states that differ only
    in the node documents (for example, a target in the global document and a target in the
    document of an `iframe`), with any documents for the created nodes, give the same nodes,
    listeners and next node, the same variables, and stop for the same reason. -/
theorem exec_forget {E : Type} (mk mk' : Nat → Nat) : ∀ (p : XProg String E) (s s' : DSt) (env : List Nat),
    SameDom s s' →
    let r := execX (docX mk) ko p s env
    let r' := execX (docX mk') ko p s' env
    SameDom r.st r'.st ∧ r.env = r'.env ∧ r.stop = r'.stop := by
  intro p
  induction p with
  | done => intro s s' env h; exact ⟨h, rfl, rfl⟩
  | create k next ih =>
    intro s s' env h
    simp only [execX, docX_create]
    have e : (newNode mk k.kind s).1 = (newNode mk' k.kind s').1 := h.2.1
    rw [e]
    exact ih _ _ _ ⟨by simp [newNode, h.1, h.2.1], by simp [newNode, h.2.1], h.2.2⟩
  | setText x t next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ ⟨by simp [docX, onSt, h.1], h.2.1, h.2.2⟩
    · exact ⟨h, rfl, rfl⟩
  | setAttribute x k v next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ ⟨by simp [docX, onSt, h.1], h.2.1, h.2.2⟩
    · exact ⟨h, rfl, rfl⟩
  | removeAttribute x k next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ ⟨by simp [docX, onSt, h.1], h.2.1, h.2.2⟩
    · exact ⟨h, rfl, rfl⟩
  | insert q x a next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ (insX_same h _ _ _)
    · exact ⟨h, rfl, rfl⟩
  | remove x next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ ⟨by simp [docX, onSt, h.1], h.2.1, h.2.2⟩
    · exact ⟨h, rfl, rfl⟩
  | getNodeType x next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | getText x next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | getAttribute x k next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | hasAttribute x k next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | getFirstChild x next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | getLastChild x next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | getNextSibling x next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | getParent x next ih =>
    intro s s' env h; simp only [execX, docX, h.1, h.2.1]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | addListener x t c l next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ ⟨h.1, h.2.1, by simp [h.2.2]⟩
    · exact ⟨h, rfl, rfl⟩
  | removeListener x t c l next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ ⟨h.1, h.2.1, by simp [h.2.2]⟩
    · exact ⟨h, rfl, rfl⟩
  | connect pa a next ih =>
    intro s s' env h; simp only [execX]; split
    · exact ih _ _ _ _ h
    · exact ⟨h, rfl, rfl⟩
  | raise e => intro s s' env h; exact ⟨h, rfl, rfl⟩
  | boundary body hd next ihb ihh ihn =>
    intro s s' env h
    have hb := ihb s s' env h
    simp only [execX]
    generalize execX (docX mk) ko body s env = r at hb ⊢
    generalize execX (docX mk') ko body s' env = r' at hb ⊢
    obtain ⟨st, en, sp, tr⟩ := r
    obtain ⟨st', en', sp', tr'⟩ := r'
    obtain ⟨h1, h2, h3⟩ := hb
    simp only at h1 h2 h3
    subst h2 h3
    match sp with
    | none => exact ihn _ _ _ h1
    | some .stuck => exact ⟨h1, rfl, rfl⟩
    | some (.thrown e) =>
      have hg := ihh e en.length st st' en h1
      simp only
      generalize execX (docX mk) ko (hd e en.length) st en = r at hg ⊢
      generalize execX (docX mk') ko (hd e en.length) st' en = r' at hg ⊢
      obtain ⟨u, eu, su, tu⟩ := r
      obtain ⟨u', eu', su', tu'⟩ := r'
      obtain ⟨g1, g2, g3⟩ := hg
      simp only at g1 g2 g3
      subst g2 g3
      match su with
      | none => exact ihn _ _ _ g1
      | some _ => exact ⟨g1, rfl, rfl⟩

/-! ## Events -/

/-- The handlers of node `n` for events of type `t`, in the order of their registration. -/
def handlersAt (regs : List (Reg Nat)) (n : Nat) (t : String) : List Nat :=
  (regs.filter (fun r => decide (r.1 = n ∧ r.2.1 = t))).map (fun r => r.2.2.2)

/-- The nodes from `n` up to the target `root`, or none when `n` is not in the target. -/
def pathTo (st : Store Nat String) (root : Nat) : Nat → Nat → Option (List Nat)
  | 0, n => if n = root then some [n] else none
  | k + 1, n => if n = root then some [n] else
    match parentOf st n with
    | some q => (pathTo st root k q).map (n :: ·)
    | none => none

/-- The handlers that run for a bubbling event of type `t` at `n`, in order, with the node of each
    (sec-delegation-roots: `mount` listens on the target, and calls the handlers of the nodes of
    the path from the inside to the outside). The event reaches the target through the parents of
    `n`; nothing here reads a document. -/
def dispatch (s : DSt) (root n : Nat) (t : String) : List (Nat × Nat) :=
  match pathTo s.st.toStore root (s.next + 1) n with
  | some ns => ns.flatMap (fun x => (handlersAt s.regs x t).map (x, ·))
  | none => []

theorem pathTo_up (st : Store Nat String) (root : Nat) : ∀ (k n : Nat), climb st k root n = true →
    ∃ ns, pathTo st root k n = some ns ∧ n ∈ ns
  | 0, n, h => by simp only [climb, decide_eq_true_eq] at h; exact ⟨[n], by simp [pathTo, h], by simp⟩
  | k + 1, n, h => by
    by_cases e : n = root
    · exact ⟨[n], by simp [pathTo, e], by simp⟩
    · simp only [climb, e, decide_false, Bool.false_or] at h
      cases hp : parentOf st n with
      | none => rw [hp] at h; cases h
      | some q =>
        rw [hp] at h
        obtain ⟨ns, h1, _⟩ := pathTo_up st root k q h
        exact ⟨n :: ns, by simp [pathTo, e, hp, h1], by simp⟩

/-- **The handlers of an event run** (api.mount.other-document: "its event handlers run"): every
    handler registered for type `t` on a node below the target runs for an event of that type at
    the node. -/
theorem dispatch_path {s : DSt} (h : DocInv s) {root n l i : Nat} {t : String} {c : Bool}
    (hu : up s.st.toStore i n = some root) (hr : (n, t, c, l) ∈ s.regs) : (n, l) ∈ dispatch s root n t := by
  obtain ⟨j, hj, hu'⟩ := up_short h.bound root i n hu
  obtain ⟨ns, h1, h2⟩ := pathTo_up s.st.toStore root (s.next + 1) n ((climb_iff _ _ _ _).mpr ⟨j, by omega, hu'⟩)
  simp only [dispatch, h1, List.mem_flatMap]
  refine ⟨n, h2, ?_⟩
  simp only [handlersAt, List.map_map, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨(n, t, c, l), ⟨hr, rfl, rfl⟩, rfl⟩

/-! ## The requirement -/

/-- The run of `mount` into the target `p` followed by updates, on the DOM with node documents: the
    program that `RendererBlocks*.lean` derives from the instances of the client model. The
    executable runs it (`Pkg18SsrHydration06DocCommand.lean`). -/
def docRun (mk : Nat → Nat) (s : DSt) (p : Nat) (first : List INode) (ups : List (List INode)) :
    XRes DSt Nat String Empty :=
  execX (docX mk) ko (runProg p first ups s.next (fun _ => .done)) s (List.range s.next)

/-- **Mounting into a node of another document** (api.mount.other-document). Let the client model
    mount a component and update it any number of times (`CRun`: `first` is the instance created
    by the mount, `ups` those of the updates, `cur` the last), and let the target `p` be an element
    or a fragment of a document with any nodes and any node documents (`s`, where each node has the
    document of its parent). Then the run on the DOM

    * completes, and the target shows, after its former children `pre`, the DOM of `cur`, that is,
      every change of the state is applied;
    * every node of the target, at any depth, is in the node document of the target, whatever
      document the implementation creates nodes in (`mk`), and no other node of the host changes its
      document;
    * for a target in any other document (`s'`, such as the global document) and any other `mk'`,
      the nodes and the listeners are the same, and so are the handlers that run for an event of any
      type at any node, and their order. -/
theorem mount_other_document {W : Type} (P : SvelteRender.Prog) (C : SvelteRender.RCtx W) (n : Nat)
    (path : List Nat) (ns : List SvelteRender.RNode) (g : Nat) (first cur : List (SvelteRender.Inst W))
    (ups : List (List (SvelteRender.Inst W))) (hr : CRun P C n path ns g first ups cur)
    (mk : Nat → Nat) (s : DSt) (p : Nat) (rp : Rec Nat String) (pre : List Nat)
    (hs : DocInv s) (hp : s.st.toStore p = some { rp with children := pre })
    (hk : rp.kind.type = .element ∨ rp.kind.type = .fragment) (hpre : pre.Nodup)
    (hprel : ∀ c ∈ pre, c < s.next) :
    let r := docRun mk s p (iOfInstL first) (ups.map iOfInstL)
    r.stop = none ∧
      (∃ pns : List PN, r.st.st.toStore p = some { rp with children := pre ++ pns.map PN.pos } ∧
        ∃ d, ∀ f, d ≤ f → ∃ ts, (pns.map PN.pos).mapM (r.st.st.toStore.view f) = some ts ∧
          AEqL ts (aOfTreeL (SvelteRender.Inst.viewL cur))) ∧
      (∀ i m, up r.st.st.toStore i m = some p → r.st.docs m = s.docs p) ∧
      (∀ m, m < s.next → r.st.docs m = s.docs m) ∧
      ∀ (mk' : Nat → Nat) (s' : DSt), SameDom s s' →
        let r' := docRun mk' s' p (iOfInstL first) (ups.map iOfInstL)
        r'.stop = none ∧ SameDom r.st r'.st ∧ ∀ m t, dispatch r.st p m t = dispatch r'.st p m t := by
  have hpl : p < s.next := by
    apply Classical.byContradiction
    intro hc; rw [hs.bound p (by omega)] at hp; cases hp
  obtain ⟨B', len', pns, h1, _, h3, _, h5⟩ := run_client_store (E := Empty) P C n path ns g first cur ups hr p
    s.next (fun _ => .done) (s.st.toStore, s.regs) [] rp pre hp hk hpl hpre hprel hs.bound
  simp only [List.append_nil, execRefX] at h1
  have hU : Upd s.next (runProg p (iOfInstL first) (ups.map iOfInstL) s.next (fun _ => .done) : XProg String Empty) :=
    upd_runProg p _ _ _ (fun _ _ => trivial)
  have hH : Host s.next s := ⟨fun m q _ hq => hs.par m q hq, fun m r hm hr => by
    rw [hs.bound m hm] at hr; cases hr⟩
  have hx := exec_ref mk s.next _ s _ B' len' none [] hU hs hH (Nat.le_refl _)
    (fun o ho => (List.mem_replicate.mp ho).2) h1
  have hinv := exec_docInv mk (runProg p (iOfInstL first) (ups.map iOfInstL) s.next (fun _ => .done)
    : XProg String Empty) s (List.range s.next) hs
  obtain ⟨x1, x2, _, _, _, x6⟩ := hx
  refine ⟨x1, ⟨pns, by rw [docRun, x2]; exact h3, by rw [docRun, x2]; exact h5⟩, ?_, x6, ?_⟩
  · intro i m hu
    rw [show (docRun mk s p (iOfInstL first) (ups.map iOfInstL)).st.docs m = _ from docs_up hinv p i m hu]
    exact x6 p hpl
  · intro mk' s' hss
    have hf := exec_forget mk mk' (runProg p (iOfInstL first) (ups.map iOfInstL) s.next (fun _ => .done)
      : XProg String Empty) s s' (List.range s.next) hss
    have e : docRun mk' s' p (iOfInstL first) (ups.map iOfInstL) =
        execX (docX mk') ko (runProg p (iOfInstL first) (ups.map iOfInstL) s.next (fun _ => .done)) s'
          (List.range s.next) := by unfold docRun; rw [← hss.2.1]
    simp only
    rw [e]
    refine ⟨hf.2.2 ▸ x1, hf.1, fun m t => ?_⟩
    unfold dispatch docRun
    rw [hf.1.1, hf.1.2.1, hf.1.2.2]

/-! ## A host that satisfies the hypotheses -/

/-- A host: node 0 is the root of a document `d` (a fragment), node 1 the target, an element in it,
    node 2 an existing child of the target. -/
def host (d : Nat) : DSt :=
  { st := ⟨#[some ⟨.fragment, [1], none⟩, some ⟨.element "main" [], [2], some 0⟩,
             some ⟨.element "pre" [], [], some 1⟩]⟩,
    next := 3, regs := [], docs := fun _ => d }

/-- The hypotheses of `mount_other_document` hold for `host d`, for every document `d`. -/
example (d : Nat) : DocInv (host d) ∧
    (host d).st.toStore 1 = some { (⟨.element "main" [], [], some 0⟩ : Rec Nat String) with children := [2] } ∧
    [2].Nodup ∧ SameDom (host d) (host 0) := by
  refine ⟨⟨?_, ?_, fun _ _ _ => rfl⟩, rfl, by simp, rfl, rfl, rfl⟩
  · intro m hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by simp [host] at hm; omega⟩
    simp [host, AStore.toStore, AStore.get]
  · intro m q hq
    match m with
    | 0 => simp [host, AStore.toStore, AStore.get, parentOf] at hq
    | 1 => simp [host, AStore.toStore, AStore.get, parentOf] at hq; simp [host]; omega
    | 2 => simp [host, AStore.toStore, AStore.get, parentOf] at hq; simp [host]; omega
    | m + 3 => simp [host, AStore.toStore, AStore.get, parentOf] at hq

end SvelteElements.Pkg18SsrHydration06Doc
