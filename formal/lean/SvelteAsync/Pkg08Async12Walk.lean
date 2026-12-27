/-
  Annex D.9 (SvelteAsync), work package 08-async-12: the content that a template selects. `heads` are the instances of
  the expressions of the outermost node of a template and `kids` the parts of its content that exist; `walk_eq` proves
  that `walk`, which the machine runs, is made of them. The other theorems of the file follow from facts about one node.
-/
import SvelteAsync.Pkg08Async12

namespace SvelteAsync.Pkg08Async12

open SvelteReactivity (Sig)

set_option linter.unusedSimpArgs false

variable {V : Type}

/-- The number of nodes of a template. (sec-async-template-instantiation) -/
def T.size : T V → Nat
  | .nil | .text _ | .html _ => 1
  | .seq a b => a.size + b.size + 1
  | .el _ _ t | .keyb _ t | .gate _ t | .konst _ t | .bnd _ _ t => t.size + 1
  | .dyn _ _ t => t.size + 2
  | .ifb _ t f | .each _ _ t f => t.size + f.size + 1
  | .awb _ _ a b c => a.size + b.size + c.size + 1

section
variable [Inhabited V]

/-- The instances of the expressions of the outermost node: they exist as soon as the node does
  (async.expr.concurrent). -/
def heads (c : Ctx V) : T V → List (Inst V)
  | .nil | .seq _ _ => []
  | .text e => insE c 0 .text e
  | .html e => insE c 0 .html e
  | .el _ ats _ => insL c 0 ats
  | .dyn e _ _ => insE c 0 .this e
  | .ifb e _ _ => insE c 0 .ifTest e
  | .each e _ _ _ => insE c 0 .each e
  | .keyb e _ => insE c 0 .key e
  | .awb us p _ _ _ => [c.inst 0 .await .op us p]
  | .gate es _ => insL c 0 es
  | .konst e _ => insE c 0 .const e
  | .bnd s ats _ => insL c 0 ats ++ (if s then [c.unitInst] else [])

variable [DecidableEq V]

/-- The parts of the content of the outermost node that exist, with their surroundings
  (sec-async-template-instantiation, async.expr.untaken-branch). -/
def kids (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) (c : Ctx V) : T V → List (T V × Ctx V)
  | .nil | .text _ | .html _ => []
  | .seq a b => [(a, c.push .l), (b, c.push .r)]
  | .el _ _ t => [(t, c.push .inn)]
  | .dyn e ats t =>
    match entE σ ch c 0 .this e with
    | some (.ok v) => if A.truthy v then [(.el "" ats t, c.push (.key v))] else []
    | _ => []
  | .ifb e t f =>
    match entE σ ch c 0 .ifTest e with
    | some (.ok v) => if A.truthy v then [(t, c.push .tt)] else [(f, c.push .ff)]
    | _ => []
  | .each e k t f =>
    match entE σ ch c 0 .each e with
    | some (.ok v) =>
      match A.items v with
      | [] => [(f, c.push .els)]
      | x :: xs => (occs (x :: xs)).map (fun y => (t, c.bind (itemStep k y) [some (.ok y.1)]))
    | _ => []
  | .keyb e t =>
    match entE σ ch c 0 .key e with
    | some (.ok v) => [(t, c.push (.key v))]
    | _ => []
  | .awb us p t0 t1 t2 =>
    match ch (c.inst 0 .await .op us p) with
    | .wait _ => [(t0, c.push .aw0)]
    | .done (.ok v) => [(t1, c.bind .aw1 [some (.ok v)])]
    | .done (.err e) => [(t2, c.bind .aw2 [some (.ok e)])]
    | .stuck => []
  | .gate es t =>
    match allOk (entL σ ch c 0 es) with
    | some vs => [(t, c.bind .inn (vs.map (fun v => some (.ok v))))]
    | none => []
  | .konst e t => [(t, c.bind .inn [entE σ ch c 0 .const e])]
  | .bnd s _ t => [(t, c.bnd s)]

/-- The instances of a template are those of its outermost node and those of the parts of its content that exist.
  (sec-async-template-instantiation) -/
theorem walk_eq (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) (t : T V) (c : Ctx V) :
    walk A σ ch t c = heads c t ++ (kids A σ ch c t).flatMap (fun k => walk A σ ch k.1 k.2) := by
  cases t with
  | nil => rfl
  | seq a b => simp [walk, heads, kids]
  | text e => simp [walk, heads, kids]
  | html e => simp [walk, heads, kids]
  | el k ats t => simp [walk, heads, kids]
  | dyn e ats t =>
    simp only [walk, heads, kids]
    rcases entE σ ch c 0 .this e with _ | v | r
    · simp
    · cases h : A.truthy v <;> simp [walk, h]
    · simp
  | ifb e t f =>
    simp only [walk, heads, kids]
    rcases entE σ ch c 0 .ifTest e with _ | v | r
    · simp
    · cases h : A.truthy v <;> simp [h]
    · simp
  | each e k t f =>
    simp only [walk, heads, kids]
    rcases entE σ ch c 0 .each e with _ | v | r
    · simp
    · cases h : A.items v <;> simp [List.flatMap_map, h]
    · simp
  | keyb e t =>
    simp only [walk, heads, kids]
    rcases entE σ ch c 0 .key e with _ | v | r <;> simp
  | awb us p t0 t1 t2 =>
    simp only [walk, heads, kids]
    rcases ch (c.inst 0 .await .op us p) with (v | r) | v | _ <;> simp
  | gate es t =>
    simp only [walk, heads, kids]
    cases allOk (entL σ ch c 0 es) <;> simp
  | konst e t => simp [walk, heads, kids]
  | bnd s ats t => simp [walk, heads, kids]

theorem mem_walk {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} {i : Inst V} :
    i ∈ walk A σ ch t c ↔ i ∈ heads c t ∨ ∃ k ∈ kids A σ ch c t, i ∈ walk A σ ch k.1 k.2 := by
  rw [walk_eq, List.mem_append, List.mem_flatMap]

omit [Inhabited V] [DecidableEq V] in
theorem mem_insE {c : Ctx V} {n : Nat} {pos : Pos} {e : Ex V} {i : Inst V} (h : i ∈ insE c n pos e) :
    ∃ us p, e = .asy us p ∧ i = c.inst n pos .expr us p := by
  cases e with
  | sync p => cases h
  | asy us p => exact ⟨us, p, rfl, List.mem_singleton.1 h⟩

omit [Inhabited V] [DecidableEq V] in
theorem mem_insL {c : Ctx V} {es : List (Pos × Ex V)} : ∀ {n : Nat} {i : Inst V}, i ∈ insL c n es →
    ∃ m us p x, es[m]? = some x ∧ x.2 = .asy us p ∧ i = c.inst (n + m) x.1 .expr us p := by
  induction es with
  | nil => intro n i h; cases h
  | cons x xs ih =>
    intro n i h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨us, p, e1, e2⟩ := mem_insE h
      exact ⟨0, us, p, x, rfl, e1, e2⟩
    · obtain ⟨m, us, p, y, h1, h2, h3⟩ := ih h
      exact ⟨m + 1, us, p, y, by simpa using h1, h2, by rw [h3]; congr 1; omega⟩

/-- `Kid A σ ch c t t' c'`: `t'` is a part of the content of the outermost node of `t` that exists, with the surroundings
  `c'` (async.expr.untaken-branch): the branch that the condition selects, the content for an item of the collection, the
  branch for the state of the promise of an await block, and so on. The content of a node that has expressions exists
  only when all of them have a value. -/
inductive Kid (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) (c : Ctx V) : T V → T V → Ctx V → Prop where
  | seqL {a b} : Kid A σ ch c (.seq a b) a (c.push .l)
  | seqR {a b} : Kid A σ ch c (.seq a b) b (c.push .r)
  | el {k ats t} : Kid A σ ch c (.el k ats t) t (c.push .inn)
  | dyn {e ats t v} : entE σ ch c 0 .this e = some (.ok v) → A.truthy v = true →
      Kid A σ ch c (.dyn e ats t) (.el "" ats t) (c.push (.key v))
  | ifT {e t f v} : entE σ ch c 0 .ifTest e = some (.ok v) → A.truthy v = true → Kid A σ ch c (.ifb e t f) t (c.push .tt)
  | ifF {e t f v} : entE σ ch c 0 .ifTest e = some (.ok v) → A.truthy v = false → Kid A σ ch c (.ifb e t f) f (c.push .ff)
  | item {e k t f v y} : entE σ ch c 0 .each e = some (.ok v) → y ∈ occs (A.items v) →
      Kid A σ ch c (.each e k t f) t (c.bind (itemStep k y) [some (.ok y.1)])
  | els {e k t f v} : entE σ ch c 0 .each e = some (.ok v) → A.items v = [] → Kid A σ ch c (.each e k t f) f (c.push .els)
  | key {e t v} : entE σ ch c 0 .key e = some (.ok v) → Kid A σ ch c (.keyb e t) t (c.push (.key v))
  | aw0 {us p t0 t1 t2 v} : ch (c.inst 0 .await .op us p) = .wait v → Kid A σ ch c (.awb us p t0 t1 t2) t0 (c.push .aw0)
  | aw1 {us p t0 t1 t2 v} : ch (c.inst 0 .await .op us p) = .done (.ok v) →
      Kid A σ ch c (.awb us p t0 t1 t2) t1 (c.bind .aw1 [some (.ok v)])
  | aw2 {us p t0 t1 t2 e} : ch (c.inst 0 .await .op us p) = .done (.err e) →
      Kid A σ ch c (.awb us p t0 t1 t2) t2 (c.bind .aw2 [some (.ok e)])
  | gate {es t vs} : allOk (entL σ ch c 0 es) = some vs →
      Kid A σ ch c (.gate es t) t (c.bind .inn (vs.map (fun v => some (.ok v))))
  | konst {e t} : Kid A σ ch c (.konst e t) t (c.bind .inn [entE σ ch c 0 .const e])
  | bnd {s ats t} : Kid A σ ch c (.bnd s ats t) t (c.bnd s)

theorem mem_kids {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} {k : T V × Ctx V} :
    k ∈ kids A σ ch c t ↔ Kid A σ ch c t k.1 k.2 := by
  obtain ⟨t', c'⟩ := k
  constructor
  · intro h
    cases t <;> simp only [kids] at h
    case nil => cases h
    case text => cases h
    case html => cases h
    case seq =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .seqL
      · exact .seqR
    case el => cases List.mem_singleton.1 h; exact .el
    case konst => cases List.mem_singleton.1 h; exact .konst
    case bnd => cases List.mem_singleton.1 h; exact .bnd
    case dyn e ats t =>
      rcases he : entE σ ch c 0 .this e with _ | v | r <;> rw [he] at h
      · cases h
      · cases ht : A.truthy v <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · cases List.mem_singleton.1 h; exact .dyn he ht
      · cases h
    case ifb e t f =>
      rcases he : entE σ ch c 0 .ifTest e with _ | v | r <;> rw [he] at h
      · cases h
      · cases ht : A.truthy v <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h <;> cases List.mem_singleton.1 h
        · exact .ifF he ht
        · exact .ifT he ht
      · cases h
    case each e k t f =>
      rcases he : entE σ ch c 0 .each e with _ | v | r <;> rw [he] at h
      · cases h
      · cases hi : A.items v with
        | nil => simp only [hi] at h; cases List.mem_singleton.1 h; exact .els he hi
        | cons x xs =>
          simp only [hi] at h
          obtain ⟨y, hy, e⟩ := List.mem_map.1 h
          cases e; exact .item he (hi ▸ hy)
      · cases h
    case keyb e t =>
      rcases he : entE σ ch c 0 .key e with _ | v | r <;> rw [he] at h
      · cases h
      · cases List.mem_singleton.1 h; exact .key he
      · cases h
    case awb us p t0 t1 t2 =>
      rcases he : ch (c.inst 0 .await .op us p) with (v | r) | v | _ <;> rw [he] at h
      · cases List.mem_singleton.1 h; exact .aw1 he
      · cases List.mem_singleton.1 h; exact .aw2 he
      · cases List.mem_singleton.1 h; exact .aw0 he
      · cases h
    case gate es t =>
      cases he : allOk (entL σ ch c 0 es) <;> rw [he] at h
      · cases h
      · cases List.mem_singleton.1 h; exact .gate he
  · intro h
    cases h
    case item v y he hy =>
      simp only [kids, he]
      cases hi : A.items v with
      | nil => rw [hi] at hy; cases hy
      | cons x xs => exact List.mem_map.2 ⟨y, hi ▸ hy, rfl⟩
    case seqL => exact List.mem_cons_self
    case seqR => exact List.mem_cons_of_mem _ List.mem_cons_self
    case ifF he ht => simp only [kids, he, ht]; exact List.mem_singleton.2 rfl
    all_goals simp only [kids, *, ↓reduceIte]; exact List.mem_singleton.2 rfl

/-- Every size decreases in the content. -/
theorem kids_size {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} {k : T V × Ctx V}
    (h : k ∈ kids A σ ch c t) : k.1.size < t.size := by
  obtain ⟨t', c'⟩ := k
  cases mem_kids.1 h <;> simp only [T.size] <;> omega

/-- The steps to the expressions of a node, and to its boundary. (sec-async-template-instantiation) -/
def Step.isHead : Step V → Bool
  | .at _ | .unit => true
  | _ => false

omit [DecidableEq V] in
/-- Where the instances of the outermost node are, and what surrounds them. (sec-async-template-instantiation) -/
theorem heads_ctx {t : T V} {c : Ctx V} {i : Inst V} (h : i ∈ heads c t) :
    (∃ s, s.isHead = true ∧ i.path = s :: c.path) ∧ i.units = c.units ∧ (i.isAsync = true → i.loc = c.loc) := by
  have hE : ∀ {n pos e}, i ∈ insE c n pos e →
      (∃ s, s.isHead = true ∧ i.path = s :: c.path) ∧ i.units = c.units ∧ (i.isAsync = true → i.loc = c.loc) := by
    intro n pos e h
    obtain ⟨us, p, -, rfl⟩ := mem_insE h
    exact ⟨⟨_, rfl, rfl⟩, rfl, fun _ => rfl⟩
  have hL : ∀ {n es}, i ∈ insL c n es →
      (∃ s, s.isHead = true ∧ i.path = s :: c.path) ∧ i.units = c.units ∧ (i.isAsync = true → i.loc = c.loc) := by
    intro n es h
    obtain ⟨m, us, p, x, -, -, rfl⟩ := mem_insL h
    exact ⟨⟨_, rfl, rfl⟩, rfl, fun _ => rfl⟩
  cases t <;> simp only [heads] at h
  case nil => cases h
  case seq => cases h
  case awb => rw [List.mem_singleton.1 h]; exact ⟨⟨_, rfl, rfl⟩, rfl, fun _ => rfl⟩
  case bnd s ats t =>
    rcases List.mem_append.1 h with h | h
    · exact hL h
    · split at h
      · rw [List.mem_singleton.1 h]; exact ⟨⟨_, rfl, rfl⟩, rfl, fun h => by cases h⟩
      · cases h
  all_goals first | exact hE h | exact hL h

/-- What surrounds the content of the outermost node. (sec-async-template-instantiation) -/
theorem kids_ctx {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} {k : T V × Ctx V}
    (h : k ∈ kids A σ ch c t) :
    (∃ s, s.isHead = false ∧ k.2.path = s :: c.path) ∧ ∃ l, k.2.units = l ++ c.units := by
  obtain ⟨t', c'⟩ := k
  cases mem_kids.1 h
  case item k _ _ y _ _ =>
    refine ⟨⟨itemStep k y, ?_, rfl⟩, [], rfl⟩
    unfold itemStep; split <;> rfl
  case bnd s ats =>
    refine ⟨⟨_, rfl, rfl⟩, ?_⟩
    cases s
    · exact ⟨[], rfl⟩
    · exact ⟨[_], rfl⟩
  all_goals exact ⟨⟨_, rfl, rfl⟩, [], rfl⟩

/-- The induction over the content that exists. -/
theorem walk_induct {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {P : T V → Ctx V → Prop}
    (h : ∀ t c, (∀ k ∈ kids A σ ch c t, P k.1 k.2) → P t c) (t : T V) (c : Ctx V) : P t c := by
  suffices ∀ n (t : T V) c, t.size < n → P t c from this _ t c (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro t c h; omega
  | succ n ih => intro t c hn; exact h t c (fun k hk => ih _ _ (by have := kids_size hk; omega))

/-- The surroundings of an instance are around it. (sec-async-template-instantiation) -/
theorem walk_ctx {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} (t : T V) (c : Ctx V) :
    ∀ i ∈ walk A σ ch t c, (∃ l, l ≠ [] ∧ i.path = l ++ c.path) ∧ ∃ l, i.units = l ++ c.units := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => ∀ i ∈ walk A σ ch t c,
    (∃ l, l ≠ [] ∧ i.path = l ++ c.path) ∧ ∃ l, i.units = l ++ c.units) ?_ t c
  intro t c ih i hi
  rcases mem_walk.1 hi with h | ⟨k, hk, h⟩
  · obtain ⟨⟨s, -, h1⟩, h2, -⟩ := heads_ctx h
    exact ⟨⟨[s], by simp, by simpa using h1⟩, [], by simpa using h2⟩
  · obtain ⟨⟨l, hl, h1⟩, l', h2⟩ := ih k hk i h
    obtain ⟨⟨s, -, h3⟩, l'', h4⟩ := kids_ctx hk
    exact ⟨⟨l ++ [s], by simp, by rw [h1, h3]; simp⟩, l' ++ l'', by rw [h2, h4]; simp⟩

omit [Inhabited V] [DecidableEq V] in
/-- The first step on a way is determined by the way. -/
theorem step_inj {l l' : Path V} {s s' : Step V} {p : Path V} (h : l ++ s :: p = l' ++ s' :: p) : s = s' := by
  have h' : (l ++ [s]) ++ p = (l' ++ [s']) ++ p := by simpa using h
  have := congrArg List.getLast? (List.append_cancel_right h')
  simpa using this

/-! ## An instance is determined by its place -/

omit [Inhabited V] in
/-- Two items of a collection have different steps. (sec-each-block) -/
theorem occs_inj {l : List V} {k : Bool} {x y : V × Nat × Nat} (hx : x ∈ occs l) (hy : y ∈ occs l)
    (h : itemStep k x = itemStep k y) : x = y := by
  simp only [occs, List.mem_map, List.mem_zipIdx_iff_getElem?] at hx hy
  obtain ⟨⟨v, n⟩, hv, rfl⟩ := hx
  obtain ⟨⟨w, m⟩, hw, rfl⟩ := hy
  simp only at hv hw
  have lt : ∀ {n m : Nat} {v : V}, l[n]? = some v → n < m → (l.take n).count v < (l.take m).count v := by
    intro n m v hv hn
    have h1 : l.take (n + 1) = l.take n ++ [v] := by rw [List.take_add_one, hv]; rfl
    have h2 : (l.take (n + 1)).count v ≤ (l.take m).count v :=
      List.Sublist.count_le _ (List.IsPrefix.sublist (List.take_prefix_take_left (by omega)))
    rw [h1, List.count_append] at h2
    simp at h2
    omega
  cases k with
  | false =>
    simp only [itemStep, Bool.false_eq_true, ↓reduceIte, Step.idx.injEq] at h
    subst h; rw [hv] at hw; cases hw; rfl
  | true =>
    simp only [itemStep, ↓reduceIte, Step.item.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases Nat.lt_trichotomy n m with hn | rfl | hn
    · have := lt hv hn; omega
    · rfl
    · have := lt hw hn; omega

omit [Inhabited V] [DecidableEq V] in
theorem insL_inj {c : Ctx V} {es : List (Pos × Ex V)} {n : Nat} {i j : Inst V} (hi : i ∈ insL c n es)
    (hj : j ∈ insL c n es) (h : i.path = j.path) : i = j := by
  obtain ⟨m, us, p, x, h1, h2, rfl⟩ := mem_insL hi
  obtain ⟨m', us', p', x', h1', h2', rfl⟩ := mem_insL hj
  simp only [Ctx.inst, List.cons.injEq, Step.at.injEq, and_true] at h
  obtain rfl : m = m' := by omega
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rfl

omit [DecidableEq V] in
theorem heads_inj {t : T V} {c : Ctx V} {i j : Inst V} (hi : i ∈ heads c t) (hj : j ∈ heads c t)
    (h : i.path = j.path) : i = j := by
  have hE : ∀ {n pos e}, i ∈ insE c n pos e → j ∈ insE c n pos e → i = j := by
    intro n pos e hi hj
    cases e with
    | sync => cases hi
    | asy => rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj]
  cases t <;> simp only [heads] at hi hj
  case nil => cases hi
  case seq => cases hi
  case awb => rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj]
  case bnd s ats t =>
    have hu : ∀ {a b : Inst V}, a ∈ insL c 0 ats → b ∈ (if s then [c.unitInst] else []) → a.path ≠ b.path := by
      intro a b ha hb
      obtain ⟨m, us, p, x, -, -, rfl⟩ := mem_insL ha
      split at hb
      · rw [List.mem_singleton.1 hb]; simp [Ctx.inst, Ctx.unitInst]
      · cases hb
    rcases List.mem_append.1 hi with h1 | h1 <;> rcases List.mem_append.1 hj with h2 | h2
    · exact insL_inj h1 h2 h
    · exact absurd h (hu h1 h2)
    · exact absurd h.symm (hu h2 h1)
    · split at h1
      · rename_i hs; rw [ite_eq_left hs] at h2; rw [List.mem_singleton.1 h1, List.mem_singleton.1 h2]
      · cases h1
  all_goals first | exact hE hi hj | exact insL_inj hi hj h

theorem kids_inj {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} {k k' : T V × Ctx V}
    (h : k ∈ kids A σ ch c t) (h' : k' ∈ kids A σ ch c t) (hp : k.2.path = k'.2.path) : k = k' := by
  obtain ⟨t1, c1⟩ := k
  obtain ⟨t2, c2⟩ := k'
  have nels : ∀ (kd : Bool) (y : V × Nat × Nat), itemStep kd y ≠ .els := by intro kd y; unfold itemStep; split <;> simp
  cases mem_kids.1 h <;> cases mem_kids.1 h'
  case item.item =>
    rename_i he hy _ z hz he'
    rw [he] at he'; cases he'
    rw [occs_inj hy hz (List.cons.inj hp).1]
  case item.els => exact absurd (List.cons.inj hp).1 (nels _ _)
  case els.item => exact absurd (List.cons.inj hp).1.symm (nels _ _)
  all_goals
    first
    | rfl
    | (cases hp; done)
    | simp_all [Ctx.push, Ctx.bind]

/-- **Two instances at the same place are the same.** (sec-async-template-instantiation) -/
theorem walk_inj {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} (t : T V) (c : Ctx V) :
    ∀ i ∈ walk A σ ch t c, ∀ j ∈ walk A σ ch t c, i.path = j.path → i = j := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => ∀ i ∈ walk A σ ch t c, ∀ j ∈ walk A σ ch t c,
    i.path = j.path → i = j) ?_ t c
  intro t c ih i hi j hj h
  have hk : ∀ {a b : Inst V}, a ∈ heads c t → (∃ k ∈ kids A σ ch c t, b ∈ walk A σ ch k.1 k.2) → a.path ≠ b.path := by
    rintro a b ha ⟨k, hk, hb⟩ e
    obtain ⟨⟨s, -, h1⟩, -⟩ := heads_ctx ha
    obtain ⟨⟨s', -, h2⟩, -⟩ := kids_ctx hk
    obtain ⟨⟨l, hl, h3⟩, -⟩ := walk_ctx _ _ _ hb
    rw [h1, h3, h2] at e
    have := congrArg List.length e
    simp at this
    exact hl this
  rcases mem_walk.1 hi with h1 | ⟨k, hk1, h1⟩ <;> rcases mem_walk.1 hj with h2 | ⟨k', hk2, h2⟩
  · exact heads_inj h1 h2 h
  · exact absurd h (hk h1 ⟨k', hk2, h2⟩)
  · exact absurd h.symm (hk h2 ⟨k, hk1, h1⟩)
  · obtain ⟨⟨s, -, e1⟩, -⟩ := kids_ctx hk1
    obtain ⟨⟨s', -, e2⟩, -⟩ := kids_ctx hk2
    obtain ⟨⟨l, -, e3⟩, -⟩ := walk_ctx _ _ _ h1
    obtain ⟨⟨l', -, e4⟩, -⟩ := walk_ctx _ _ _ h2
    have hs := step_inj (by rw [← e1, ← e3, h, e4, e2] : l ++ s :: c.path = l' ++ s' :: c.path)
    subst hs
    have := kids_inj hk1 hk2 (e1.trans e2.symm)
    subst this
    exact ih k hk1 i h1 j h2 h

/-- The two instances are of the same expression of the source. (sec-createasyncexpression) -/
def SameE (i j : Inst V) : Prop := i.pos = j.pos ∧ i.kind = j.kind ∧ i.uses = j.uses ∧ i.p = j.p

omit [DecidableEq V] in
theorem heads_same {t : T V} {c c' : Ctx V} {i j : Inst V} (hi : i ∈ heads c t)
    (hj : j ∈ heads c' t) (h : i.path = j.path) : SameE i j := by
  have hE : ∀ {n pos e}, i ∈ insE c n pos e → j ∈ insE c' n pos e → SameE i j := by
    intro n pos e hi hj
    cases e with
    | sync => cases hi
    | asy => rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hL : ∀ {es}, i ∈ insL c 0 es → j ∈ insL c' 0 es → SameE i j := by
    intro es hi hj
    obtain ⟨m, us, p, x, h1, h2, rfl⟩ := mem_insL hi
    obtain ⟨m', us', p', x', h1', h2', rfl⟩ := mem_insL hj
    simp only [Ctx.inst, List.cons.injEq, Step.at.injEq] at h
    obtain rfl : m = m' := by omega
    rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; exact ⟨rfl, rfl, rfl, rfl⟩
  cases t <;> simp only [heads] at hi hj
  case nil => cases hi
  case seq => cases hi
  case awb => rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj]; exact ⟨rfl, rfl, rfl, rfl⟩
  case bnd s ats t =>
    have hu : ∀ {c c' : Ctx V} {a b : Inst V}, a ∈ insL c 0 ats → b ∈ (if s then [c'.unitInst] else []) →
        a.path ≠ b.path := by
      intro c c' a b ha hb
      obtain ⟨m, us, p, x, -, -, rfl⟩ := mem_insL ha
      split at hb
      · rw [List.mem_singleton.1 hb]; simp [Ctx.inst, Ctx.unitInst]
      · cases hb
    rcases List.mem_append.1 hi with h1 | h1 <;> rcases List.mem_append.1 hj with h2 | h2
    · exact hL h1 h2
    · exact absurd h (hu h1 h2)
    · exact absurd h.symm (hu h2 h1)
    · split at h1
      · rename_i hs; rw [ite_eq_left hs] at h2; rw [List.mem_singleton.1 h1, List.mem_singleton.1 h2]; exact ⟨rfl, rfl, rfl, rfl⟩
      · cases h1
  all_goals first | exact hE hi hj | exact hL hi hj

theorem kids_same {A : App V} {σ σ' : Sig → V} {ch ch' : Inst V → PSt V} {t : T V} {c c' : Ctx V}
    {k k' : T V × Ctx V} {s : Step V} (h : k ∈ kids A σ ch c t) (h' : k' ∈ kids A σ' ch' c' t)
    (hp : k.2.path = s :: c.path) (hp' : k'.2.path = s :: c'.path) : k.1 = k'.1 := by
  obtain ⟨t1, c1⟩ := k
  obtain ⟨t2, c2⟩ := k'
  have nels : ∀ (kd : Bool) (y : V × Nat × Nat), itemStep kd y ≠ .els := by intro kd y; unfold itemStep; split <;> simp
  cases mem_kids.1 h <;> cases mem_kids.1 h' <;> first
    | rfl
    | (simp only [Ctx.push, Ctx.bind, List.cons.injEq, and_true] at hp hp'
       first
       | exact absurd (hp.trans hp'.symm) (nels _ _)
       | exact absurd (hp'.trans hp.symm) (nels _ _)
       | (subst hp; cases hp'))

/-- **A place is the place of one expression of the source**, whatever the values are.
  (sec-async-template-instantiation) -/
theorem walk_same {A : App V} {σ σ' : Sig → V} {ch ch' : Inst V → PSt V} (t : T V) (c c' : Ctx V)
    (hc : c.path = c'.path) :
    ∀ i ∈ walk A σ ch t c, ∀ j ∈ walk A σ' ch' t c', i.path = j.path → SameE i j := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => ∀ c', c.path = c'.path → ∀ i ∈ walk A σ ch t c,
    ∀ j ∈ walk A σ' ch' t c', i.path = j.path → SameE i j) ?_ t c c' hc
  intro t c ih c' hc i hi j hj h
  have hk : ∀ {σ ch} {c c' : Ctx V} {a b : Inst V}, c.path = c'.path → a ∈ heads c t →
      (∃ k ∈ kids A σ ch c' t, b ∈ walk A σ ch k.1 k.2) → a.path ≠ b.path := by
    rintro σ ch c c' a b hc ha ⟨k, hk, hb⟩ e
    obtain ⟨⟨s, -, h1⟩, -⟩ := heads_ctx ha
    obtain ⟨⟨s', -, h2⟩, -⟩ := kids_ctx hk
    obtain ⟨⟨l, hl, h3⟩, -⟩ := walk_ctx _ _ _ hb
    rw [h1, h3, h2, hc] at e
    have := congrArg List.length e
    simp at this
    exact hl this
  rcases mem_walk.1 hi with h1 | ⟨k, hk1, h1⟩ <;> rcases mem_walk.1 hj with h2 | ⟨k', hk2, h2⟩
  · exact heads_same h1 h2 h
  · exact absurd h (hk hc h1 ⟨k', hk2, h2⟩)
  · exact absurd h.symm (hk hc.symm h2 ⟨k, hk1, h1⟩)
  · obtain ⟨⟨s, -, e1⟩, -⟩ := kids_ctx hk1
    obtain ⟨⟨s', -, e2⟩, -⟩ := kids_ctx hk2
    obtain ⟨⟨l, -, e3⟩, -⟩ := walk_ctx _ _ _ h1
    obtain ⟨⟨l', -, e4⟩, -⟩ := walk_ctx _ _ _ h2
    have hs := step_inj (by rw [← e1, ← e3, h, e4, e2, hc] : l ++ s :: c.path = l' ++ s' :: c.path)
    subst hs
    have e := kids_same hk1 hk2 e1 e2
    exact ih k hk1 k'.2 (by rw [e1, e2, hc]) i h1 j (by rw [e]; exact h2) h

/-! ## What the content depends on -/

omit [DecidableEq V] in
theorem entE_congr {σ : Sig → V} {ch ch' : Inst V → PSt V} {c : Ctx V} {n : Nat} {pos : Pos} {e : Ex V}
    (h : ∀ i ∈ insE c n pos e, ch' i = ch i) : entE σ ch' c n pos e = entE σ ch c n pos e := by
  cases e with
  | sync => rfl
  | asy us p => simp only [entE]; rw [h _ (List.mem_singleton.2 rfl)]

omit [DecidableEq V] in
theorem entL_congr {σ : Sig → V} {ch ch' : Inst V → PSt V} {c : Ctx V} {es : List (Pos × Ex V)} :
    ∀ {n : Nat}, (∀ i ∈ insL c n es, ch' i = ch i) → entL σ ch' c n es = entL σ ch c n es := by
  induction es with
  | nil => intros; rfl
  | cons x xs ih =>
    intro n h
    simp only [entL]
    rw [entE_congr (fun i hi => h i (List.mem_append_left _ hi)), ih (fun i hi => h i (List.mem_append_right _ hi))]

theorem kids_congr {A : App V} {σ : Sig → V} {ch ch' : Inst V → PSt V} {t : T V} {c : Ctx V}
    (h : ∀ i ∈ heads c t, i.isAsync = true → ch' i = ch i) : kids A σ ch' c t = kids A σ ch c t := by
  have hE : ∀ {n pos e}, heads c t = insE c n pos e → entE σ ch' c n pos e = entE σ ch c n pos e := by
    intro n pos e he
    refine entE_congr (fun i hi => h i (he ▸ hi) ?_)
    obtain ⟨_, _, _, rfl⟩ := mem_insE hi; rfl
  cases t
  case dyn => simp only [kids, hE (n := 0) (pos := .this) rfl]
  case ifb => simp only [kids, hE (n := 0) (pos := .ifTest) rfl]
  case each => simp only [kids, hE (n := 0) (pos := .each) rfl]
  case keyb => simp only [kids, hE (n := 0) (pos := .key) rfl]
  case konst => simp only [kids, hE (n := 0) (pos := .const) rfl]
  case awb us p t0 t1 t2 => simp only [kids, h _ (List.mem_singleton.2 rfl) rfl]
  case gate es t =>
    have : entL σ ch' c 0 es = entL σ ch c 0 es := entL_congr (fun i hi => h i hi (by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_insL hi; rfl))
    simp only [kids, this]
  all_goals rfl

omit [Inhabited V] [DecidableEq V] in
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The content depends only on the states of the async expressions in it. (sec-async-template-instantiation) -/
theorem walk_congr {A : App V} {σ : Sig → V} {ch ch' : Inst V → PSt V} (t : T V) (c : Ctx V) :
    (∀ i ∈ walk A σ ch t c, i.isAsync = true → ch' i = ch i) → walk A σ ch' t c = walk A σ ch t c := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => (∀ i ∈ walk A σ ch t c, i.isAsync = true →
    ch' i = ch i) → walk A σ ch' t c = walk A σ ch t c) ?_ t c
  intro t c ih h
  rw [walk_eq, walk_eq A σ ch t c, kids_congr (fun i hi => h i (mem_walk.2 (.inl hi)))]
  congr 1
  exact flatMap_congr' (fun k hk => ih k hk (fun i hi => h i (mem_walk.2 (.inr ⟨k, hk, hi⟩))))

omit [Inhabited V] in
theorem vis_iff {rev : List (Path V)} {i : Inst V} : i.vis rev = true ↔ ∀ u ∈ i.units, u ∈ rev := by
  simp [Inst.vis]

/-- **What shows depends only on what shows**: if the async expressions in content that shows have the same states, the
  instances in content that shows are the same. (sec-createboundarycontent) -/
theorem walk_agree {A : App V} {σ : Sig → V} {ch ch' : Inst V → PSt V} {rev : List (Path V)} (t : T V) (c : Ctx V) :
    (∀ i ∈ walk A σ ch t c, i.isAsync = true → i.vis rev = true → ch' i = ch i) →
    ∀ i ∈ walk A σ ch' t c, i.vis rev = true → i ∈ walk A σ ch t c := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => (∀ i ∈ walk A σ ch t c, i.isAsync = true →
    i.vis rev = true → ch' i = ch i) → ∀ i ∈ walk A σ ch' t c, i.vis rev = true → i ∈ walk A σ ch t c) ?_ t c
  intro t c ih h i hi hv
  have hc : ∀ u ∈ c.units, u ∈ rev := by
    obtain ⟨-, l, hl⟩ := walk_ctx t c i hi
    intro u hu
    exact vis_iff.1 hv u (by rw [hl]; exact List.mem_append_right _ hu)
  have hk : kids A σ ch' c t = kids A σ ch c t := kids_congr (fun j hj ha =>
    h j (mem_walk.2 (.inl hj)) ha (vis_iff.2 (by rw [(heads_ctx hj).2.1]; exact hc)))
  rcases mem_walk.1 hi with h1 | ⟨k, hk1, h1⟩
  · exact mem_walk.2 (.inl h1)
  · rw [hk] at hk1
    exact mem_walk.2 (.inr ⟨k, hk1, ih k hk1 (fun j hj => h j (mem_walk.2 (.inr ⟨k, hk1, hj⟩))) i h1 hv⟩)

/-! ## Values that are there -/

/-- Every local has a value or a reason. (sec-async-template-instantiation) -/
def Full (l : List (Ent V)) : Prop := ∀ e ∈ l, e.isSome = true

omit [DecidableEq V] in
theorem env_some {σ : Sig → V} {l : List (Ent V)} (h : Full l) (k : Rd) : (env σ l k).isSome = true := by
  cases k with
  | sig s => rfl
  | loc n =>
    simp only [env]
    cases hn : l[n]? with
    | none => rfl
    | some e => exact h e (List.mem_of_getElem? hn)

omit [Inhabited V] [DecidableEq V] in
theorem evalS_some {o : Rd → Ent V} (h : ∀ k, (o k).isSome = true) : ∀ p : SPrg V, (evalS o p).isSome = true
  | .pure v => rfl
  | .read k c => by
    simp only [evalS]
    have := h k
    split
    · exact evalS_some h _
    · exact this

omit [Inhabited V] [DecidableEq V] in
theorem go_not_stuck {imm : V → Bool} {o : Rd → Ent V} (h : ∀ k, (o k).isSome = true) :
    ∀ (p : Prg V) (ans : List (Out V)), (go imm o p ans).st ≠ .stuck
  | .pure v, _ => by simp [go]
  | .throw e, _ => by simp [go]
  | .read k c, ans => by
    simp only [go]
    have := h k
    split
    · rename_i e; rw [e] at this; cases this
    · simp
    · exact go_not_stuck h _ _
  | .awt v c, ans => by
    unfold go
    split
    · exact go_not_stuck h _ _
    · split
      · simp
      · simp
      · exact go_not_stuck h _ _

omit [Inhabited V] [DecidableEq V] in
theorem eval_not_stuck {imm : V → Bool} {o : Rd → Ent V} (h : ∀ k, (o k).isSome = true) (us : List Nat) (p : Prg V)
    (ans : List (Out V)) : (eval imm o us p ans).st ≠ .stuck := by
  simp only [eval]
  rw [ite_eq_left (List.all_eq_true.2 (fun u _ => h _))]
  exact go_not_stuck h p ans

omit [Inhabited V] [DecidableEq V] in
theorem allOk_spec : ∀ {l : List (Ent V)} {vs : List V}, allOk l = some vs → l = vs.map (fun v => some (.ok v))
  | [], vs, h => by cases h; rfl
  | none :: _, _, h => by cases h
  | some (.err _) :: _, _, h => by cases h
  | some (.ok v) :: l, vs, h => by
    simp only [allOk, Option.map_eq_some_iff] at h
    obtain ⟨ws, h1, rfl⟩ := h
    rw [allOk_spec h1]; rfl

/-- If the async expressions of a node have settled, the locals of its content have values. (sec-async-template-instantiation) -/
theorem kids_full {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} (hc : Full c.loc)
    (h : ∀ i ∈ heads c t, i.kind = .expr → (ch i).isDone = true) {k : T V × Ctx V} (hk : k ∈ kids A σ ch c t) :
    Full k.2.loc := by
  have cons : ∀ {e : Ent V}, e.isSome = true → Full ([e] ++ c.loc) := by
    intro e he x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.mem_singleton.1 hx]; exact he
    · exact hc x hx
  obtain ⟨t', c'⟩ := k
  cases mem_kids.1 hk
  case gate es vs _ =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; rfl
    · exact hc x hx
  case konst e =>
    refine cons ?_
    cases e with
    | sync p => exact evalS_some (env_some hc) p
    | asy us p => exact h _ (List.mem_singleton.2 rfl) rfl
  all_goals first | exact hc | exact cons rfl

/-- **Nothing waits without a pending promise**: if no async expression in content that shows awaits an operand, every
  one of them has settled. (sec-settlerun, step 5) -/
theorem walk_done {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {rev : List (Path V)}
    (hs : ∀ i : Inst V, Full i.loc → ch i ≠ .stuck) (t : T V) (c : Ctx V) :
    Full c.loc → (∀ i ∈ walk A σ ch t c, i.kind = .expr → i.vis rev = true → ∀ v, ch i ≠ .wait v) →
    ∀ i ∈ walk A σ ch t c, i.isAsync = true → i.vis rev = true → Full i.loc ∧ (i.kind = .expr → (ch i).isDone = true) := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => Full c.loc → (∀ i ∈ walk A σ ch t c, i.kind = .expr →
    i.vis rev = true → ∀ v, ch i ≠ .wait v) → ∀ i ∈ walk A σ ch t c, i.isAsync = true → i.vis rev = true →
    Full i.loc ∧ (i.kind = .expr → (ch i).isDone = true)) ?_ t c
  intro t c ih hc h i hi ha hv
  have hu : ∀ u ∈ c.units, u ∈ rev := by
    obtain ⟨-, l, hl⟩ := walk_ctx t c i hi
    intro u hu
    exact vis_iff.1 hv u (by rw [hl]; exact List.mem_append_right _ hu)
  have hh : ∀ j ∈ heads c t, j.isAsync = true → Full j.loc ∧ (j.kind = .expr → (ch j).isDone = true) := by
    intro j hj ja
    obtain ⟨-, h2, h3⟩ := heads_ctx hj
    have hf : Full j.loc := by rw [h3 ja]; exact hc
    refine ⟨hf, fun hk => ?_⟩
    have h1 := h j (mem_walk.2 (.inl hj)) hk (vis_iff.2 (by rw [h2]; exact hu))
    cases hst : ch j with
    | done o => rfl
    | wait v => exact absurd hst (h1 v)
    | stuck => exact absurd hst (hs j hf)
  rcases mem_walk.1 hi with h1 | ⟨k, hk, h1⟩
  · exact hh i h1 ha
  · exact ih k hk (kids_full hc (fun j hj e => (hh j hj (by simp [Inst.isAsync, e])).2 e) hk)
      (fun j hj => h j (mem_walk.2 (.inr ⟨k, hk, hj⟩))) i h1 ha hv

end

end SvelteAsync.Pkg08Async12
