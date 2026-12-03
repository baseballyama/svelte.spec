/-
  Annex D.12 (SvelteElements): renderer independence.

  The DOM renderer satisfies the contract (`domLawful`). For every renderer that satisfies it,
  running a program gives an abstract store that corresponds, variable by variable, to the
  reference store of the same program (`exec_corr`): the renderer makes the same calls, its reads
  return the same nodes and values, and every node shows the same abstract tree
  (`renderer_independence`). In particular any two lawful renderers show the same tree at every
  node of the program (`same_tree_two`), the model's DOM renderer among them
  (`same_tree_as_domRenderer`); the implementation's own DOM path is not a program over
  `domRenderer`, so this says nothing about it (sec-annex-d-elements-not-proved).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-theorems).
-/
import SvelteElements.Renderer

namespace SvelteElements

set_option linter.unusedSectionVars false

variable {N V : Type} [DecidableEq N]

/-! ## Relations between lists and options -/

/-- Two lists related element by element (sec-annex-d-elements-theorems). -/
def LRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ LRel R as bs
  | _, _ => False

/-- Two options related (sec-annex-d-elements-theorems). -/
def ORel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- Node `n` is the node of variable `j` (sec-annex-d-elements-renderers). -/
def Hd (env : List N) (n : N) (j : Nat) : Prop := env[j]? = some n

/-- A record of a renderer's abstract store and a record of the reference store correspond: same
    kind, and children and parent related through the variables (sec-annex-d-elements-theorems). -/
def RecRel (env : List N) (rA : Rec N V) (rB : Rec Nat V) : Prop :=
  rA.kind = rB.kind ∧ LRel (Hd env) rA.children rB.children ∧ ORel (Hd env) rA.parent rB.parent

/-- The correspondence between the abstract store `A` of a renderer, with the nodes `env` of the
    variables, and the reference store `B` (sec-annex-d-elements-theorems): the nodes of the
    variables are distinct, the reference store has exactly the variables, and the record of the
    node of each variable corresponds to the record of the variable. -/
structure Corr (env : List N) (A : Store N V) (B : Store Nat V) : Prop where
  nodup : env.Nodup
  dom : ∀ j, B j ≠ none ↔ j < env.length
  rel : ∀ j n, env[j]? = some n → ORel (RecRel env) (A n) (B j)

/-! ## Basic lemmas -/

theorem hd_inj {env : List N} (hn : env.Nodup) {n n' : N} {j j' : Nat} (h : Hd env n j)
    (h' : Hd env n' j') : n = n' ↔ j = j' := by
  unfold Hd at h h'
  constructor
  · intro e
    subst e
    have hj : j < env.length := by
      rcases List.getElem?_eq_some_iff.mp h with ⟨hj, _⟩
      exact hj
    exact (List.Nodup.getElem?_inj hj hn).mp (h.trans h'.symm)
  · intro e
    subst e
    rw [h] at h'
    exact Option.some.inj h'

theorem hd_mono {env : List N} {x : N} {n : N} {j : Nat} (h : Hd env n j) :
    Hd (env ++ [x]) n j := by
  unfold Hd at *
  have hj : j < env.length := by
    rcases List.getElem?_eq_some_iff.mp h with ⟨hj, _⟩
    exact hj
  rw [List.getElem?_append_left hj]
  exact h

theorem lrel_mono {env : List N} {x : N} :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 → LRel (Hd (env ++ [x])) l1 l2
  | [], [], _ => trivial
  | _ :: as, _ :: bs, ⟨h1, h2⟩ => ⟨hd_mono h1, lrel_mono as bs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem orel_mono {env : List N} {x : N} :
    ∀ (o1 : Option N) (o2 : Option Nat), ORel (Hd env) o1 o2 → ORel (Hd (env ++ [x])) o1 o2
  | none, none, _ => trivial
  | some _, some _, h => hd_mono h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem recRel_mono {env : List N} {x : N} {rA : Rec N V} {rB : Rec Nat V}
    (h : RecRel env rA rB) : RecRel (env ++ [x]) rA rB :=
  ⟨h.1, lrel_mono _ _ h.2.1, orel_mono _ _ h.2.2⟩

theorem orel_map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {f : α → α'}
    {g : β → β'} (hf : ∀ a b, R a b → R' (f a) (g b)) :
    ∀ (o1 : Option α) (o2 : Option β), ORel R o1 o2 → ORel R' (o1.map f) (o2.map g)
  | none, none, _ => trivial
  | some a, some b, h => hf a b h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem hd_lt {env : List N} {n : N} {j : Nat} (h : Hd env n j) : j < env.length := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hj, _⟩
  exact hj

theorem corr_hd {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {j : Nat}
    (hj : B j ≠ none) : ∃ n, Hd env n j := by
  have hl := (hc.dom j).mp hj
  exact ⟨env[j], List.getElem?_eq_getElem hl⟩

theorem upd_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {n : N}
    {x : Nat} (hx : Hd env n x) (f : Rec N V → Rec N V) (g : Rec Nat V → Rec Nat V)
    (hfg : ∀ rA rB, RecRel env rA rB → RecRel env (f rA) (g rB)) :
    Corr env (A.upd n f) (B.upd x g) := by
  refine ⟨hc.nodup, ?_, ?_⟩
  · intro j
    rw [← hc.dom j]
    unfold Store.upd
    by_cases h : j = x
    · subst h
      simp only [ite_true]
      cases B j <;> simp
    · simp [h]
  · intro j m hm
    unfold Store.upd
    by_cases h : j = x
    · subst h
      have : m = n := (hd_inj hc.nodup hm hx).mpr rfl
      subst this
      simp only [ite_true]
      exact orel_map hfg _ _ (hc.rel j m hm)
    · have : m ≠ n := fun e => h ((hd_inj hc.nodup hm hx).mp e)
      simp only [this, h, ite_false]
      exact hc.rel j m hm

theorem lrel_erase {env : List N} (hn : env.Nodup) {nc : N} {c : Nat} (hcc : Hd env nc c) :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 →
      LRel (Hd env) (eraseN nc l1) (eraseN c l2)
  | [], [], _ => trivial
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    have e := hd_inj hn h1 hcc
    unfold eraseN
    by_cases ha : a = nc
    · have hb : b = c := e.mp ha
      simp only [ha, hb, ite_true]
      exact h2
    · have hb : ¬ b = c := fun hb => ha (e.mpr hb)
      simp only [ha, hb, ite_false]
      exact ⟨h1, lrel_erase hn hcc as bs h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lrel_ins {env : List N} (hn : env.Nodup) {nc : N} {c : Nat} (hcc : Hd env nc c)
    {na : Option N} {a : Option Nat} (ha : ORel (Hd env) na a) :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 →
      LRel (Hd env) (insBefore nc na l1) (insBefore c a l2)
  | [], [], _ => ⟨hcc, trivial⟩
  | x :: xs, y :: ys, ⟨h1, h2⟩ => by
    have e : some x = na ↔ some y = a := by
      cases na with
      | none => cases a with
        | none => simp
        | some _ => exact ha.elim
      | some na' => cases a with
        | none => exact ha.elim
        | some a' =>
          simp only [Option.some.injEq]
          exact hd_inj hn h1 ha
    unfold insBefore
    by_cases hx : some x = na
    · have hy : some y = a := e.mp hx
      simp only [hx, hy, ite_true]
      exact ⟨hcc, h1, h2⟩
    · have hy : ¬ some y = a := fun hy => hx (e.mpr hy)
      simp only [hx, hy, ite_false]
      exact ⟨h1, lrel_ins hn hcc ha xs ys h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lrel_mem {env : List N} (hn : env.Nodup) {nx : N} {x : Nat} (hx : Hd env nx x) :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 → (nx ∈ l1 ↔ x ∈ l2)
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    have e := hd_inj hn hx h1
    simp only [List.mem_cons]
    rw [e, lrel_mem hn hx as bs h2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lrel_head {env : List N} :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 → ORel (Hd env) l1.head? l2.head?
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => h.1
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lrel_last {env : List N} :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 → ORel (Hd env) l1.getLast? l2.getLast?
  | [], [], _ => trivial
  | [_], [_], h => h.1
  | a :: a' :: as, b :: b' :: bs, ⟨_, h2⟩ => by
    have := lrel_last (a' :: as) (b' :: bs) h2
    simpa [List.getLast?_cons_cons] using this
  | [_], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [_], h => h.2.elim
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lrel_next {env : List N} (hn : env.Nodup) {nn : N} {n : Nat} (hh : Hd env nn n) :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 →
      ORel (Hd env) (nextAfter nn l1) (nextAfter n l2)
  | [], [], _ => trivial
  | [_], [_], _ => trivial
  | a :: a' :: as, b :: b' :: bs, ⟨h1, h2⟩ => by
    have e := hd_inj hn h1 hh
    unfold nextAfter
    by_cases ha : a = nn
    · have hb : b = n := e.mp ha
      simp only [ha, hb, ite_true]
      exact h2.1
    · have hb : ¬ b = n := fun hb => ha (e.mpr hb)
      simp only [ha, hb, ite_false]
      exact lrel_next hn hh (a' :: as) (b' :: bs) h2
  | [_], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [_], h => h.2.elim
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem indexIn_hd {env : List N} (hn : env.Nodup) {n : N} {j : Nat} (h : Hd env n j) :
    indexIn n env = some j := by
  induction env generalizing j with
  | nil => simp [Hd] at h
  | cons x xs ih =>
    unfold Hd at h
    rw [List.nodup_cons] at hn
    unfold indexIn
    cases j with
    | zero =>
      simp at h
      simp [h]
    | succ j =>
      simp at h
      have hx : x ≠ n := fun e => hn.1 (e ▸ List.mem_of_getElem? h)
      simp only [hx, ite_false]
      rw [ih hn.2 h]
      rfl

theorem orel_indexIn {env : List N} (hn : env.Nodup) :
    ∀ (o1 : Option N) (o2 : Option Nat), ORel (Hd env) o1 o2 → o1.bind (indexIn · env) = o2
  | none, none, _ => rfl
  | some _, some _, h => indexIn_hd hn h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem lrel_mem_right {env : List N} {a' : Nat} :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 → a' ∈ l2 → ∃ na, Hd env na a'
  | [], [], _, hm => by simp at hm
  | y :: ys, z :: zs, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.mp hm with e | e
    · exact ⟨y, e ▸ h1⟩
    · exact lrel_mem_right ys zs h2 e
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- Corresponding records give corresponding `hasType` (sec-annex-d-elements-theorems). -/
theorem hasType_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {n : N}
    {x : Nat} (hx : Hd env n x) (ts : List NodeType) : A.hasType n ts = B.hasType x ts := by
  have h := hc.rel x n hx
  unfold Store.hasType
  revert h
  cases A n <;> cases B x <;> intro h
  · rfl
  · exact h.elim
  · exact h.elim
  · exact congrArg (fun k => ts.contains (Kind.type k)) h.1

theorem hasType_some {B : Store Nat V} {x : Nat} {ts : List NodeType} (h : B.hasType x ts = true) :
    B x ≠ none := by
  unfold Store.hasType at h
  intro e
  rw [e] at h
  exact Bool.false_ne_true h

theorem hasType_of {B : Store Nat V} {x : Nat} {r : Rec Nat V} {ts : List NodeType}
    (hB : B x = some r) (h : B.hasType x ts = true) : ts.contains r.kind.type = true := by
  unfold Store.hasType at h
  rw [hB] at h
  exact h

theorem detach_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {nc : N}
    {c : Nat} (hcc : Hd env nc c) : Corr env (A.detach nc) (B.detach c) := by
  have h := hc.rel c nc hcc
  unfold Store.detach
  revert h
  cases hA : A nc with
  | none => cases hB : B c with
    | none => intro _; exact hc
    | some _ => intro h; exact h.elim
  | some rA => cases hB : B c with
    | none => intro h; exact h.elim
    | some rB =>
      intro h
      rcases rA with ⟨kA, chA, pA⟩
      rcases rB with ⟨kB, chB, pB⟩
      rcases h with ⟨_, _, hp⟩
      cases pA with
      | none => cases pB with
        | none => exact hc
        | some _ => exact hp.elim
      | some np => cases pB with
        | none => exact hp.elim
        | some p =>
          simp only
          have h1 := upd_corr hc hp (fun r => { r with children := eraseN nc r.children })
            (fun r => { r with children := eraseN c r.children })
            (fun rA rB hr => ⟨hr.1, lrel_erase hc.nodup hcc _ _ hr.2.1, hr.2.2⟩)
          exact upd_corr h1 hcc (fun r => { r with parent := none }) (fun r => { r with parent := none })
            (fun rA rB hr => ⟨hr.1, hr.2.1, trivial⟩)

theorem insert_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {np nc : N} {p c : Nat} (hp : Hd env np p) (hcc : Hd env nc c) {na : Option N}
    {a : Option Nat} (ha : ORel (Hd env) na a) :
    Corr env (A.insert np nc na) (B.insert p c a) := by
  unfold Store.insert
  have h0 := detach_corr hc hcc
  have h1 := upd_corr h0 hp (fun r => { r with children := insBefore nc na r.children })
    (fun r => { r with children := insBefore c a r.children })
    (fun rA rB hr => ⟨hr.1, lrel_ins hc.nodup hcc ha _ _ hr.2.1, hr.2.2⟩)
  exact upd_corr h1 hcc (fun r => { r with parent := some np }) (fun r => { r with parent := some p })
    (fun rA rB hr => ⟨hr.1, hr.2.1, hp⟩)

theorem okInsert_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {np nc : N} {p c : Nat} (hp : Hd env np p) (hcc : Hd env nc c) {na : Option N}
    {a : Option Nat} (ha : ORel (Hd env) na a) :
    A.okInsert np nc na = B.okInsert p c a := by
  unfold Store.okInsert
  rw [hasType_corr hc hp, hasType_corr hc hcc]
  have e1 : decide (nc = np) = decide (c = p) := by
    have := hd_inj hc.nodup hcc hp
    by_cases h : c = p
    · simp [h, this.mpr h]
    · have h2 : ¬ nc = np := fun e => h (this.mp e)
      simp [h, h2]
  have e2 : decide (na = some nc) = decide (a = some c) := by
    cases na with
    | none => cases a with
      | none => simp
      | some _ => exact ha.elim
    | some nx => cases a with
      | none => exact ha.elim
      | some x =>
        have := hd_inj hc.nodup ha hcc
        by_cases h : x = c
        · simp [h, this.mpr h]
        · have h2 : ¬ nx = nc := fun e => h (this.mp e)
          simp [h, h2]
  rw [e1, e2]
  congr 1
  cases na with
  | none => cases a with
    | none => rfl
    | some _ => exact ha.elim
  | some nx => cases a with
    | none => exact ha.elim
    | some x =>
      simp only
      have hr := hc.rel p np hp
      revert hr
      cases A np <;> cases B p <;> intro hr
      · rfl
      · exact hr.elim
      · exact hr.elim
      · rename_i rA rB
        simp only [decide_eq_decide]
        exact lrel_mem hc.nodup ha _ _ hr.2.1

theorem nextSibling_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B)
    {nn : N} {n : Nat} (hh : Hd env nn n) :
    ORel (Hd env) (A.nextSibling nn) (B.nextSibling n) := by
  have h := hc.rel n nn hh
  unfold Store.nextSibling
  revert h
  cases A nn <;> cases B n <;> intro h
  · trivial
  · exact h.elim
  · exact h.elim
  · rename_i rA rB
    simp only [Option.bind_some]
    have hp := h.2.2
    revert hp
    cases rA.parent <;> cases rB.parent <;> intro hp
    · trivial
    · exact hp.elim
    · exact hp.elim
    · rename_i np p
      have h2 := hc.rel p np hp
      show ORel (Hd env) ((A np).bind fun r => nextAfter nn r.children)
        ((B p).bind fun r => nextAfter n r.children)
      revert h2
      cases A np <;> cases B p <;> intro h2
      · trivial
      · exact h2.elim
      · exact h2.elim
      · exact lrel_next hc.nodup hh _ _ h2.2.1

theorem alloc_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) {n : N}
    (hn : A n = none) (k : Kind V) :
    Corr (env ++ [n]) (A.alloc n k) (B.alloc env.length k) := by
  have nmem : n ∉ env := by
    intro hm
    rcases List.mem_iff_getElem?.mp hm with ⟨j, hj⟩
    have h := hc.rel j n hj
    rw [hn] at h
    have hl := hd_lt hj
    have hb := (hc.dom j).mpr hl
    revert h
    cases hBj : B j with
    | none => exact absurd hBj hb
    | some _ => intro h; exact h.elim
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hc.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    simp at hb
    subst hb
    subst e
    exact nmem ha
  · intro j
    unfold Store.alloc
    simp only [List.length_append, List.length_singleton]
    by_cases h : j = env.length
    · simp [h]
    · simp only [h, ite_false]
      rw [hc.dom j]
      omega
  · intro j m hm
    unfold Store.alloc
    by_cases h : j = env.length
    · subst h
      simp at hm
      subst hm
      simp only [ite_true]
      exact ⟨rfl, trivial, trivial⟩
    · have hl : j < env.length := by
        have := hd_lt (env := env ++ [n]) hm
        simp at this
        omega
      rw [List.getElem?_append_left hl] at hm
      have hmn : m ≠ n := fun e => nmem (e ▸ List.mem_of_getElem? hm)
      simp only [hmn, h, ite_false]
      have := hc.rel j m hm
      revert this
      cases A m <;> cases B j <;> intro hr
      · trivial
      · exact hr.elim
      · exact hr.elim
      · exact recRel_mono hr

/-! ## The DOM renderer satisfies the contract -/

theorem upd_none {st : Store Nat V} {m n : Nat} {f : Rec Nat V → Rec Nat V} (h : st m = none) :
    st.upd n f m = none := by
  unfold Store.upd
  by_cases e : m = n
  · subst e; simp [h]
  · simp [e, h]

theorem detach_none {st : Store Nat V} {m c : Nat} (h : st m = none) : st.detach c m = none := by
  unfold Store.detach
  cases st c with
  | none => exact h
  | some r =>
    rcases r with ⟨k, ch, p⟩
    cases p with
    | none => exact h
    | some p => exact upd_none (upd_none h)

theorem insert_none {st : Store Nat V} {m p c : Nat} {a : Option Nat} (h : st m = none) :
    st.insert p c a m = none :=
  upd_none (upd_none (detach_none h))

/-- The DOM renderer satisfies the contract of sec-renderer-objects (sec-annex-d-elements-renderers). -/
def domLawful : Lawful (domRenderer (V := V)) where
  abs s := s.1
  inv := domInv
  create s k hs := by
    have hfresh : s.1 s.2 = none := hs s.2 (Nat.le_refl _)
    have hinv : ∀ kk : Kind V, domInv (s.1.alloc s.2 kk, s.2 + 1) := by
      intro kk m hm
      show s.1.alloc s.2 kk m = none
      unfold Store.alloc
      have : m ≠ s.2 := by simp at hm; omega
      simp only [this, ite_false]
      exact hs m (by simp at hm; omega)
    cases k <;> exact ⟨hfresh, rfl, hinv _⟩
  setText s n t hs _ := ⟨rfl, fun m hm => upd_none (hs m hm)⟩
  setAttribute s n k v hs _ := ⟨rfl, fun m hm => upd_none (hs m hm)⟩
  removeAttribute s n k hs _ := ⟨rfl, fun m hm => upd_none (hs m hm)⟩
  insert s p c a hs _ := ⟨rfl, fun m hm => insert_none (hs m hm)⟩
  remove s n hs _ := ⟨rfl, fun m hm => detach_none (hs m hm)⟩
  getNodeType s n r _ h := by simp [domRenderer, h]
  getText s n r _ h _ := by simp [domRenderer, h]
  getAttribute s n r k _ h _ := by simp [domRenderer, h]
  hasAttribute s n r k _ h _ := by simp [domRenderer, h]
  getFirstChild s n r _ h _ := by simp [domRenderer, h]
  getLastChild s n r _ h _ := by simp [domRenderer, h]
  getNextSibling s n r _ _ := rfl
  getParent s n r _ h := by simp [domRenderer, h]

/-! ## Simulation -/

section
variable {S : Type}

/-- **Renderer genericity** (sec-renderer-objects, renderer.interface.operations): for every
    renderer that satisfies the contract and every program that makes only valid calls on the
    reference store, the renderer runs the program to the end, its abstract store corresponds to
    the reference store variable by variable, and it binds as many variables. Reads return the
    same results, so the renderer follows the same branch of the program. -/
theorem exec_corr (R : Renderer V S N) (L : Lawful R) :
    ∀ (p : Prog V) (s : S) (env : List N) (B B' : Store Nat V) (len' : Nat),
      L.inv s → Corr env (L.abs s) B → execRef p B env.length = some (B', len') →
      ∃ s' env', exec R p s env = some (s', env') ∧ L.inv s' ∧ Corr env' (L.abs s') B' ∧
        env'.length = len' := by
  intro p
  induction p with
  | done =>
    intro s env B B' len' hs hc h
    simp only [execRef, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, env, rfl, hs, hc, rfl⟩
  | create k next ih =>
    intro s env B B' len' hs hc h
    obtain ⟨hfresh, habs, hinv⟩ := L.create s k hs
    have hc' := alloc_corr hc hfresh k.kind
    rw [← habs] at hc'
    simp only [execRef] at h
    have hl : (env ++ [(R.create k s).1]).length = env.length + 1 := by simp
    rw [← hl] at h
    obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ hinv hc' h
    exact ⟨s', env', by simp only [exec]; exact he, hs', hc'', hlen⟩
  | setText x t next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc (hasType_some ht)
      have ht' : (L.abs s).hasType n [.text] = true := by rw [hasType_corr hc hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.setText s n t hs ht'
      have hc' := upd_corr hc hn (fun r => { r with kind := r.kind.withText t })
        (fun r => { r with kind := r.kind.withText t }) (fun rA rB hr => ⟨by simp [hr.1], hr.2⟩)
      rw [← Store.setText, ← Store.setText, ← habs] at hc'
      obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ hinv hc' h
      refine ⟨s', env', ?_, hs', hc'', hlen⟩
      simp only [exec]
      rw [show env[x]? = some n from hn]
      exact he
    · exact absurd h (by simp)
  | setAttribute x k v next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc (hasType_some ht)
      have ht' : (L.abs s).hasType n [.element] = true := by rw [hasType_corr hc hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.setAttribute s n k v hs ht'
      have hc' := upd_corr hc hn (fun r => { r with kind := r.kind.withAttr k v })
        (fun r => { r with kind := r.kind.withAttr k v }) (fun rA rB hr => ⟨by simp [hr.1], hr.2⟩)
      rw [← Store.setAttribute, ← Store.setAttribute, ← habs] at hc'
      obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ hinv hc' h
      refine ⟨s', env', ?_, hs', hc'', hlen⟩
      simp only [exec]
      rw [show env[x]? = some n from hn]
      exact he
    · exact absurd h (by simp)
  | removeAttribute x k next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc (hasType_some ht)
      have ht' : (L.abs s).hasType n [.element] = true := by rw [hasType_corr hc hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.removeAttribute s n k hs ht'
      have hc' := upd_corr hc hn (fun r => { r with kind := r.kind.withoutAttr k })
        (fun r => { r with kind := r.kind.withoutAttr k }) (fun rA rB hr => ⟨by simp [hr.1], hr.2⟩)
      rw [← Store.removeAttribute, ← Store.removeAttribute, ← habs] at hc'
      obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ hinv hc' h
      refine ⟨s', env', ?_, hs', hc'', hlen⟩
      simp only [exec]
      rw [show env[x]? = some n from hn]
      exact he
    · exact absurd h (by simp)
  | insert p x a next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i hok
      have hpt : B.hasType p [.element, .fragment] = true := by
        unfold Store.okInsert at hok; simp only [Bool.and_eq_true] at hok; exact hok.1.1.1.1
      have hxt : B.hasType x [.element, .text, .comment] = true := by
        unfold Store.okInsert at hok; simp only [Bool.and_eq_true] at hok; exact hok.1.1.1.2
      obtain ⟨np, hnp⟩ := corr_hd hc (hasType_some hpt)
      obtain ⟨nx, hnx⟩ := corr_hd hc (hasType_some hxt)
      -- the anchor
      have hanc : ∃ na : Option N, ORel (Hd env) na a ∧ (∀ a', a = some a' → env[a']? = na) := by
        cases a with
        | none => exact ⟨none, trivial, fun _ h => by cases h⟩
        | some a' =>
          have hm : ∃ rB, B p = some rB ∧ a' ∈ rB.children := by
            unfold Store.okInsert at hok
            simp only [Bool.and_eq_true] at hok
            have h2 := hok.2
            revert h2
            cases B p with
            | none => simp
            | some rB => intro h2; exact ⟨rB, rfl, by simpa using h2⟩
          obtain ⟨rB, hBp, hm⟩ := hm
          have hrel := hc.rel p np hnp
          rw [hBp] at hrel
          revert hrel
          cases L.abs s np with
          | none => intro hrel; exact hrel.elim
          | some rA =>
            intro hrel
            obtain ⟨na, hna⟩ := lrel_mem_right _ _ hrel.2.1 hm
            exact ⟨some na, hna, fun b hb => by cases hb; exact hna⟩
      obtain ⟨na, hna, hna'⟩ := hanc
      have hok' : (L.abs s).okInsert np nx na = true := by
        rw [okInsert_corr hc hnp hnx hna]; exact hok
      obtain ⟨habs, hinv⟩ := L.insert s np nx na hs hok'
      have hc' := insert_corr hc hnp hnx hna
      rw [← habs] at hc'
      obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ hinv hc' h
      refine ⟨s', env', ?_, hs', hc'', hlen⟩
      simp only [exec]
      rw [show env[p]? = some np from hnp, show env[x]? = some nx from hnx]
      cases a with
      | none =>
        cases na with
        | none => exact he
        | some _ => exact hna.elim
      | some a' =>
        have e := hna' a' rfl
        cases na with
        | none => exact hna.elim
        | some _ => simp only [e]; exact he
    · exact absurd h (by simp)
  | remove x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      obtain ⟨n, hn⟩ := corr_hd hc (hasType_some ht)
      have ht' : (L.abs s).hasType n [.fragment, .element, .text, .comment] = true := by
        rw [hasType_corr hc hn]; exact ht
      obtain ⟨habs, hinv⟩ := L.remove s n hs ht'
      have hc' := detach_corr hc hn
      rw [← Store.remove, ← Store.remove, ← habs] at hc'
      obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ hinv hc' h
      refine ⟨s', env', ?_, hs', hc'', hlen⟩
      simp only [exec]
      rw [show env[x]? = some n from hn]
      exact he
    · exact absurd h (by simp)
  | getNodeType x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i rB hB
      obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
      have hr := hc.rel x n hn
      rw [hB] at hr
      revert hr
      cases hA : L.abs s n with
      | none => intro hr; exact hr.elim
      | some rA =>
        intro hr
        have hv : R.getNodeType s n = rB.kind.type := by
          rw [L.getNodeType s n rA hs hA, hr.1]
        obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
        refine ⟨s', env', ?_, hs', hc'', hlen⟩
        simp only [exec]
        simp only [show env[x]? = some n from hn, hv]
        exact he
    · exact absurd h (by simp)
  | getText x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
        have hr := hc.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .text ∨ rA.kind.type = .comment := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : R.getText s n = rB.kind.text? := by
            rw [L.getText s n rA hs hA htype, hr.1]
          obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
          refine ⟨s', env', ?_, hs', hc'', hlen⟩
          simp only [exec]
          simp only [show env[x]? = some n from hn, hv]
          exact he
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getAttribute x k next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
        have hr := hc.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : R.getAttribute s n k = rB.kind.attrs?.bind (getAttr k) := by
            rw [L.getAttribute s n rA k hs hA htype, hr.1]
          obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
          refine ⟨s', env', ?_, hs', hc'', hlen⟩
          simp only [exec]
          simp only [show env[x]? = some n from hn, hv]
          exact he
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | hasAttribute x k next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
        have hr := hc.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : R.hasAttribute s n k = (rB.kind.attrs?.bind (getAttr k)).isSome := by
            rw [L.hasAttribute s n rA k hs hA htype, hr.1]
          obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
          refine ⟨s', env', ?_, hs', hc'', hlen⟩
          simp only [exec]
          simp only [show env[x]? = some n from hn, hv]
          exact he
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getFirstChild x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
        have hr := hc.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element ∨ rA.kind.type = .fragment := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : (R.getFirstChild s n).bind (indexIn · env) = rB.children.head? := by
            rw [L.getFirstChild s n rA hs hA htype]
            exact orel_indexIn hc.nodup _ _ (lrel_head _ _ hr.2.1)
          obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
          refine ⟨s', env', ?_, hs', hc'', hlen⟩
          simp only [exec]
          simp only [show env[x]? = some n from hn, hv]
          exact he
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getLastChild x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i ht
      split at h
      · rename_i rB hB
        obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
        have hr := hc.rel x n hn
        rw [hB] at hr
        revert hr
        cases hA : L.abs s n with
        | none => intro hr; exact hr.elim
        | some rA =>
          intro hr
          have htype : rA.kind.type = .element ∨ rA.kind.type = .fragment := by
            have ht2 := hasType_of hB ht
            rw [hr.1]
            revert ht2
            cases rB.kind.type <;> decide
          have hv : (R.getLastChild s n).bind (indexIn · env) = rB.children.getLast? := by
            rw [L.getLastChild s n rA hs hA htype]
            exact orel_indexIn hc.nodup _ _ (lrel_last _ _ hr.2.1)
          obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
          refine ⟨s', env', ?_, hs', hc'', hlen⟩
          simp only [exec]
          simp only [show env[x]? = some n from hn, hv]
          exact he
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | getNextSibling x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i rB hB
      obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
      have hr := hc.rel x n hn
      rw [hB] at hr
      revert hr
      cases hA : L.abs s n with
      | none => intro hr; exact hr.elim
      | some rA =>
        intro _
        have hv : (R.getNextSibling s n).bind (indexIn · env) = B.nextSibling x := by
          rw [L.getNextSibling s n rA hs hA]
          exact orel_indexIn hc.nodup _ _ (nextSibling_corr hc hn)
        obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
        refine ⟨s', env', ?_, hs', hc'', hlen⟩
        simp only [exec]
        simp only [show env[x]? = some n from hn, hv]
        exact he
    · exact absurd h (by simp)
  | getParent x next ih =>
    intro s env B B' len' hs hc h
    simp only [execRef] at h
    split at h
    · rename_i rB hB
      obtain ⟨n, hn⟩ := corr_hd hc (by rw [hB]; simp)
      have hr := hc.rel x n hn
      rw [hB] at hr
      revert hr
      cases hA : L.abs s n with
      | none => intro hr; exact hr.elim
      | some rA =>
        intro hr
        have hv : (R.getParent s n).bind (indexIn · env) = rB.parent := by
          rw [L.getParent s n rA hs hA]
          exact orel_indexIn hc.nodup _ _ hr.2.2
        obtain ⟨s', env', he, hs', hc'', hlen⟩ := ih _ _ _ _ _ _ hs hc h
        refine ⟨s', env', ?_, hs', hc'', hlen⟩
        simp only [exec]
        simp only [show env[x]? = some n from hn, hv]
        exact he
    · exact absurd h (by simp)

end

/-! ## Trees -/

theorem mapM_lrel {env : List N} {α : Type} {f : N → Option α} {g : Nat → Option α}
    (hfg : ∀ n j, Hd env n j → f n = g j) :
    ∀ (l1 : List N) (l2 : List Nat), LRel (Hd env) l1 l2 → l1.mapM f = l2.mapM g
  | [], [], _ => rfl
  | a :: as, b :: bs, ⟨h1, h2⟩ => by
    simp only [List.mapM_cons]
    rw [hfg a b h1, mapM_lrel hfg as bs h2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Corresponding stores show the same abstract tree at corresponding nodes
    (sec-annex-d-elements-theorems). -/
theorem view_corr {env : List N} {A : Store N V} {B : Store Nat V} (hc : Corr env A B) :
    ∀ (k : Nat) (n : N) (j : Nat), Hd env n j → A.view k n = B.view k j := by
  intro k
  induction k with
  | zero => intro n j _; rfl
  | succ k ih =>
    intro n j hn
    have hr := hc.rel j n hn
    unfold Store.view
    revert hr
    cases A n <;> cases B j <;> intro hr
    · rfl
    · exact hr.elim
    · exact hr.elim
    · rename_i rA rB
      simp only
      rw [hr.1, mapM_lrel ih _ _ hr.2.1]

/-- **Renderer independence** (sec-renderer-objects, renderer.interface.operations,
    sec-custom-renderer-nodes): for every renderer that satisfies the contract, started in a state
    that satisfies its invariant, a program whose calls are valid runs to the end, binds the same
    number of variables, and the node of each variable shows the abstract tree that the variable
    shows in the reference store. -/
theorem renderer_independence {S : Type} (R : Renderer V S N) (L : Lawful R) (p : Prog V) (s : S)
    (hs : L.inv s) (B : Store Nat V) (len : Nat) (h : execRef p Store.empty 0 = some (B, len)) :
    ∃ s' env, exec R p s [] = some (s', env) ∧ L.inv s' ∧ env.length = len ∧
      ∀ j n, env[j]? = some n → ∀ k, (L.abs s').view k n = B.view k j := by
  have hc0 : Corr ([] : List N) (L.abs s) Store.empty :=
    ⟨List.nodup_nil, fun j => by simp [Store.empty], fun j n hj => by simp at hj⟩
  obtain ⟨s', env, he, hs', hc, hlen⟩ := exec_corr R L p s [] Store.empty B len hs hc0 h
  exact ⟨s', env, he, hs', hlen, fun j n hj k => view_corr hc k n j hj⟩

/-- **Two renderers agree** (sec-renderer-objects, renderer.interface.operations,
    sec-custom-renderer-nodes, renderer.attr.value-as-is): a program whose calls are valid, run
    with two renderers that satisfy the contract, each from a state that satisfies its invariant,
    binds as many variables with both and shows at the node of each variable the same abstract
    tree in both, attribute values included as the program passed them. -/
theorem same_tree_two {S₁ S₂ N₁ N₂ : Type} [DecidableEq N₁] [DecidableEq N₂]
    (R₁ : Renderer V S₁ N₁) (L₁ : Lawful R₁) (R₂ : Renderer V S₂ N₂) (L₂ : Lawful R₂)
    (p : Prog V) (s₁ : S₁) (s₂ : S₂) (hs₁ : L₁.inv s₁) (hs₂ : L₂.inv s₂) (B : Store Nat V) (len : Nat)
    (h : execRef p Store.empty 0 = some (B, len)) :
    ∃ s₁' env₁ s₂' env₂, exec R₁ p s₁ [] = some (s₁', env₁) ∧ exec R₂ p s₂ [] = some (s₂', env₂) ∧
      env₁.length = env₂.length ∧
      ∀ (j : Nat) (n₁ : N₁) (n₂ : N₂), env₁[j]? = some n₁ → env₂[j]? = some n₂ →
        ∀ k, (L₁.abs s₁').view k n₁ = (L₂.abs s₂').view k n₂ := by
  obtain ⟨s₁', env₁, he₁, _, hl₁, hv₁⟩ := renderer_independence R₁ L₁ p s₁ hs₁ B len h
  obtain ⟨s₂', env₂, he₂, _, hl₂, hv₂⟩ := renderer_independence R₂ L₂ p s₂ hs₂ B len h
  refine ⟨s₁', env₁, s₂', env₂, he₁, he₂, by rw [hl₁, hl₂], ?_⟩
  intro j n₁ n₂ h₁ h₂ k
  rw [hv₁ j n₁ h₁ k]
  exact (hv₂ j n₂ h₂ k).symm

/-- **Same tree as the model's DOM renderer** (sec-custom-renderer-nodes, renderer.tree.elements,
    renderer.tree.text): `same_tree_two` with `domRenderer`, the node store with a counter. This
    is the DOM idealized as a renderer of the model: the implementation's own DOM path clones
    templates, sets some values as properties and stringifies attribute values, and is not a
    program over `domRenderer` (sec-annex-d-elements-not-proved). -/
theorem same_tree_as_domRenderer {S : Type} (R : Renderer V S N) (L : Lawful R) (p : Prog V) (s : S)
    (hs : L.inv s) (d : Store Nat V × Nat) (hd : domInv d) (B : Store Nat V) (len : Nat)
    (h : execRef p Store.empty 0 = some (B, len)) :
    ∃ s' env d' envD, exec R p s [] = some (s', env) ∧ exec domRenderer p d [] = some (d', envD) ∧
      env.length = envD.length ∧
      ∀ (j : Nat) (n : N) (m : Nat), env[j]? = some n → envD[j]? = some m → ∀ k, (L.abs s').view k n = d'.1.view k m :=
  same_tree_two R L domRenderer domLawful p s d hs hd B len h

end SvelteElements
