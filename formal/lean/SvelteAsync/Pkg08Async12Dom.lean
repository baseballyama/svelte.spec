/-
  Annex D.9 (SvelteAsync), work package 08-async-12: the DOM of the content that the blocks select. `exprs` are the
  expressions of one node of a template with their positions, `Sel` is the content that exists and `Shown` the part of it
  that shows. `mem_render` proves that the DOM that the machine renders is made of the tokens of the nodes that show, and
  `render_agree` that it depends only on the evaluations in content that shows.
-/
import SvelteAsync.Pkg08Async12Inv

namespace SvelteAsync.Pkg08Async12

open SvelteReactivity (Sig)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type}

/-- The expressions of the outermost node of a template, with their positions; the operand of an await block is not
  among them, it has special semantics. (async.suspending.positions, async.expr.await-block) -/
def exprs : T V → List (Pos × Ex V)
  | .nil | .seq _ _ | .awb _ _ _ _ _ => []
  | .text e => [(.text, e)]
  | .html e => [(.html, e)]
  | .el _ ats _ => ats
  | .dyn e _ _ => [(.this, e)]
  | .ifb e _ _ => [(.ifTest, e)]
  | .each e _ _ _ => [(.each, e)]
  | .keyb e _ => [(.key, e)]
  | .gate es _ => es
  | .konst e _ => [(.const, e)]
  | .bnd _ ats _ => ats

section
variable [Inhabited V]

omit [Inhabited V] in
theorem insL_of {c : Ctx V} {pos : Pos} {us : List Nat} {p : Prg V} : ∀ {es : List (Pos × Ex V)} {n m : Nat},
    es[m]? = some (pos, .asy us p) → c.inst (n + m) pos .expr us p ∈ insL c n es
  | [], _, _, h => by cases h
  | x :: xs, n, 0, h => by
    cases h; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  | x :: xs, n, m + 1, h => by
    refine List.mem_append_right _ ?_
    have := insL_of (c := c) (n := n + 1) (m := m) (by simpa using h)
    rwa [show n + 1 + m = n + (m + 1) by omega] at this

/-- The async expressions of a node are evaluated from the moment that the node exists. (async.expr.concurrent) -/
theorem heads_of {t : T V} {c : Ctx V} {n : Nat} {pos : Pos} {us : List Nat} {p : Prg V}
    (h : (exprs t)[n]? = some (pos, .asy us p)) : c.inst n pos .expr us p ∈ heads c t := by
  have one : ∀ {q : Pos} {e : Ex V}, [(q, e)][n]? = some (pos, .asy us p) → c.inst n pos .expr us p ∈ insE c 0 q e := by
    intro q e h
    cases n with
    | zero => cases h; exact List.mem_singleton.2 rfl
    | succ n => simp at h
  have many : ∀ {es : List (Pos × Ex V)}, es[n]? = some (pos, .asy us p) → c.inst n pos .expr us p ∈ insL c 0 es := by
    intro es h
    have := insL_of (c := c) (n := 0) h
    rwa [Nat.zero_add] at this
  cases t <;> simp only [exprs] at h <;> simp only [heads]
  case nil => cases h
  case seq => cases h
  case awb => cases h
  case bnd => exact List.mem_append_left _ (many h)
  all_goals first | exact one h | exact many h

/-- The async expressions of a node are the instances that it adds. (sec-createasyncexpression) -/
theorem exprs_of {t : T V} {c : Ctx V} {i : Inst V} (h : i ∈ heads c t) (hk : i.kind = .expr) :
    ∃ n pos us p, (exprs t)[n]? = some (pos, .asy us p) ∧ i = c.inst n pos .expr us p := by
  have one : ∀ {q : Pos} {e : Ex V}, i ∈ insE c 0 q e →
      ∃ n pos us p, [(q, e)][n]? = some (pos, .asy us p) ∧ i = c.inst n pos .expr us p := by
    intro q e h
    obtain ⟨us, p, rfl, h'⟩ := mem_insE h
    exact ⟨0, q, us, p, rfl, h'⟩
  have many : ∀ {es : List (Pos × Ex V)}, i ∈ insL c 0 es →
      ∃ n pos us p, es[n]? = some (pos, .asy us p) ∧ i = c.inst n pos .expr us p := by
    intro es h
    obtain ⟨m, us, p, ⟨q, e⟩, h1, h2, h3⟩ := mem_insL h
    simp only at h2 h3
    exact ⟨m, q, us, p, by rw [h1, h2], by rw [h3, Nat.zero_add]⟩
  cases t <;> simp only [heads] at h <;> simp only [exprs]
  case nil => cases h
  case seq => cases h
  case awb => rw [List.mem_singleton.1 h] at hk; cases hk
  case bnd s ats t =>
    rcases List.mem_append.1 h with h | h
    · exact many h
    · split at h
      · rw [List.mem_singleton.1 h] at hk; cases hk
      · cases h
  all_goals first | exact one h | exact many h

variable [DecidableEq V]

/-- `Sel A σ ch t c t' c'`: the node `t'` with the surroundings `c'` is in the content that the blocks of `t` select for the
  signal values `σ` and the outcomes `ch`: the way to it takes, at every block, only the branch that the value of the
  block's expression chooses. (async.expr.untaken-branch, sec-async-template-instantiation) -/
inductive Sel (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) : T V → Ctx V → T V → Ctx V → Prop where
  | here {t c} : Sel A σ ch t c t c
  | step {t c t1 c1 t2 c2} : Kid A σ ch c t t1 c1 → Sel A σ ch t1 c1 t2 c2 → Sel A σ ch t c t2 c2

/-- The instances that the machine evaluates are those of the nodes in the content that the blocks select, and no other
  ones. (async.expr.untaken-branch) -/
theorem mem_walk_sel {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {t : T V} {c : Ctx V} {i : Inst V} :
    i ∈ walk A σ ch t c ↔ ∃ t' c', Sel A σ ch t c t' c' ∧ i ∈ heads c' t' := by
  constructor
  · revert i
    refine walk_induct (A := A) (σ := σ) (ch := ch)
      (P := fun t c => ∀ {i}, i ∈ walk A σ ch t c → ∃ t' c', Sel A σ ch t c t' c' ∧ i ∈ heads c' t') ?_ t c
    intro t c ih i hi
    rcases mem_walk.1 hi with h | ⟨k, hk, h⟩
    · exact ⟨t, c, .here, h⟩
    · obtain ⟨t', c', h1, h2⟩ := ih k hk h
      exact ⟨t', c', .step (mem_kids.1 hk) h1, h2⟩
  · rintro ⟨t', c', h, hi⟩
    induction h with
    | here => exact mem_walk.2 (.inl hi)
    | step hk _ ih => exact mem_walk.2 (.inr ⟨(_, _), mem_kids.2 hk, ih hi⟩)

/-! ## The content that shows -/

/-- What shows at a node in place of its content: the `pending` snippet of a boundary, or, at an await block, the branch
  for an evaluation in an open batch. (sec-async-pending-snippet, async.expr.await-block-latest) -/
def cover (rev : List (Path V)) (alt : Path V → Option (PSt V)) (c : Ctx V) : T V → Option (DTok V)
  | .awb _ _ _ _ _ => (alt (.at 0 :: c.path)).map (.other (.at 0 :: c.path))
  | .bnd s _ _ => if s && !decide ((.unit :: c.path) ∈ rev) then some (.snippet (.unit :: c.path)) else none
  | _ => none

/-- `Shown ... t c t' c'`: the node `t'` is in the content that shows: nothing on the way to it shows something else in place
  of its content. (sec-createboundarycontent) -/
inductive Shown (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) (rev : List (Path V)) (alt : Path V → Option (PSt V)) :
    T V → Ctx V → T V → Ctx V → Prop where
  | here {t c} : Shown A σ ch rev alt t c t c
  | step {t c t1 c1 t2 c2} : cover rev alt c t = none → Kid A σ ch c t t1 c1 → Shown A σ ch rev alt t1 c1 t2 c2 →
      Shown A σ ch rev alt t c t2 c2

theorem Shown.sel {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {rev : List (Path V)} {alt : Path V → Option (PSt V)}
    {t t' : T V} {c c' : Ctx V} (h : Shown A σ ch rev alt t c t' c') : Sel A σ ch t c t' c' := by
  induction h with
  | here => exact .here
  | step _ hk _ ih => exact .step hk ih

/-- The boundaries around a node that shows, show their content. (sec-createboundarycontent) -/
theorem Shown.vis {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {rev : List (Path V)} {alt : Path V → Option (PSt V)}
    {t t' : T V} {c c' : Ctx V} (h : Shown A σ ch rev alt t c t' c') (hc : ∀ u ∈ c.units, u ∈ rev) :
    ∀ u ∈ c'.units, u ∈ rev := by
  induction h with
  | here => exact hc
  | step hcov hk _ ih =>
    refine ih ?_
    cases hk
    case bnd s ats t =>
      cases s with
      | false => exact hc
      | true =>
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · simpa [cover] using hcov
        · exact hc u hu
    all_goals exact hc

/-- The tokens of the outermost node itself. (sec-async-template-instantiation) -/
def own (σ : Sig → V) (ch : Inst V → PSt V) (rev : List (Path V)) (alt : Path V → Option (PSt V)) (c : Ctx V)
    (t : T V) : List (DTok V) :=
  tokL σ ch c 0 (exprs t) ++ (cover rev alt c t).toList ++
  match t with
  | .el k _ _ => [.open_ k, .close]
  | .awb us p _ _ _ =>
    if (alt (.at 0 :: c.path)).isSome then [] else [.promise (.at 0 :: c.path) (ch (c.inst 0 .await .op us p))]
  | _ => []

theorem mem_render1 {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {rev : List (Path V)}
    {alt : Path V → Option (PSt V)} {t : T V} {c : Ctx V} {x : DTok V} :
    x ∈ render A σ ch rev alt t c ↔ x ∈ own σ ch rev alt c t ∨
      cover rev alt c t = none ∧ ∃ k ∈ kids A σ ch c t, x ∈ render A σ ch rev alt k.1 k.2 := by
  cases t with
  | nil => simp [render, own, exprs, tokL, cover, kids]
  | seq a b => simp [render, own, exprs, tokL, cover, kids]
  | text e => simp [render, own, exprs, tokL, cover, kids]
  | html e => simp [render, own, exprs, tokL, cover, kids]
  | el k ats t =>
    simp only [render, own, exprs, cover, kids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Option.toList_none, exists_eq_left, true_and, List.append_nil, List.cons_append]
    grind
  | dyn e ats t =>
    simp only [render, own, exprs, tokL, cover, kids]
    rcases entE σ ch c 0 .this e with _ | v | r
    · simp
    · cases h : A.truthy v <;> simp [render, h]
    · simp
  | ifb e t f =>
    simp only [render, own, exprs, tokL, cover, kids]
    rcases entE σ ch c 0 .ifTest e with _ | v | r
    · simp
    · cases h : A.truthy v <;> simp [h]
    · simp
  | each e k t f =>
    simp only [render, own, exprs, tokL, cover, kids]
    rcases entE σ ch c 0 .each e with _ | v | r
    · simp
    · cases h : A.items v with
      | nil => simp [h]
      | cons y ys =>
        simp only [h, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
          Option.toList_none, true_and]
        constructor
        · rintro (h | ⟨a, ha, h⟩)
          · exact .inl h
          · exact .inr ⟨_, ⟨a, ha, rfl⟩, h⟩
        · rintro (h | ⟨_, ⟨a, ha, rfl⟩, h⟩)
          · exact .inl h
          · exact .inr ⟨a, ha, h⟩
    · simp
  | keyb e t =>
    simp only [render, own, exprs, tokL, cover, kids]
    rcases entE σ ch c 0 .key e with _ | v | r <;> simp
  | awb us p t0 t1 t2 =>
    simp only [render, own, exprs, tokL, cover, kids]
    cases alt (.at 0 :: c.path) with
    | some s => simp
    | none => rcases ch (c.inst 0 .await .op us p) with (v | r) | v | _ <;> simp
  | gate es t =>
    simp only [render, own, exprs, cover, kids]
    cases allOk (entL σ ch c 0 es) <;> simp
  | konst e t => simp [render, own, exprs, tokL, cover, kids]
  | bnd s ats t =>
    simp only [render, own, exprs, cover, kids, List.mem_append]
    split <;> simp

/-- **The DOM consists of the tokens of the nodes that show.** (sec-async-template-instantiation) -/
theorem mem_render {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {rev : List (Path V)}
    {alt : Path V → Option (PSt V)} {t : T V} {c : Ctx V} {x : DTok V} :
    x ∈ render A σ ch rev alt t c ↔ ∃ t' c', Shown A σ ch rev alt t c t' c' ∧ x ∈ own σ ch rev alt c' t' := by
  constructor
  · refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => x ∈ render A σ ch rev alt t c →
      ∃ t' c', Shown A σ ch rev alt t c t' c' ∧ x ∈ own σ ch rev alt c' t') ?_ t c
    intro t c ih h
    rcases mem_render1.1 h with h | ⟨h1, k, hk, h⟩
    · exact ⟨t, c, .here, h⟩
    · obtain ⟨t', c', h2, h3⟩ := ih k hk h
      exact ⟨t', c', .step h1 (mem_kids.1 hk) h2, h3⟩
  · rintro ⟨t', c', h, hx⟩
    induction h with
    | here => exact mem_render1.2 (.inl hx)
    | step hc hk _ ih => exact mem_render1.2 (.inr ⟨hc, (_, _), mem_kids.2 hk, ih hx⟩)

omit [DecidableEq V] in
theorem tokL_mem {σ : Sig → V} {ch : Inst V → PSt V} {c : Ctx V} : ∀ {es : List (Pos × Ex V)} {n : Nat} {x : DTok V},
    x ∈ tokL σ ch c n es ↔ ∃ m pos e, es[m]? = some (pos, e) ∧ x = tokOf pos (.at (n + m) :: c.path) (entE σ ch c (n + m) pos e)
  | [], n, x => by simp [tokL]
  | y :: ys, n, x => by
    simp only [tokL, List.mem_cons, tokL_mem (es := ys)]
    constructor
    · rintro (h | ⟨m, pos, e, h1, h2⟩)
      · exact ⟨0, y.1, y.2, rfl, h⟩
      · exact ⟨m + 1, pos, e, by simpa using h1, by rw [h2, show n + 1 + m = n + (m + 1) by omega]⟩
    · rintro ⟨m, pos, e, h1, h2⟩
      cases m with
      | zero => cases h1; exact .inl h2
      | succ m => exact .inr ⟨m, pos, e, by simpa using h1, by rw [h2, show n + (m + 1) = n + 1 + m by omega]⟩

omit [DecidableEq V] in
theorem tokL_congr {σ : Sig → V} {ch ch' : Inst V → PSt V} {c : Ctx V} {es : List (Pos × Ex V)} :
    ∀ {n : Nat}, (∀ i ∈ insL c n es, ch' i = ch i) → tokL σ ch' c n es = tokL σ ch c n es := by
  induction es with
  | nil => intros; rfl
  | cons x xs ih =>
    intro n h
    simp only [tokL]
    rw [entE_congr (fun i hi => h i (List.mem_append_left _ hi)), ih (fun i hi => h i (List.mem_append_right _ hi))]

/-- **The DOM depends only on the evaluations in content that shows.** (sec-createboundarycontent) -/
theorem render_agree {A : App V} {σ : Sig → V} {ch ch' : Inst V → PSt V} {rev : List (Path V)}
    {alt : Path V → Option (PSt V)} (t : T V) (c : Ctx V) :
    (∀ u ∈ c.units, u ∈ rev) → (∀ i ∈ walk A σ ch t c, i.isAsync = true → i.vis rev = true → ch' i = ch i) →
      render A σ ch' rev alt t c = render A σ ch rev alt t c := by
  refine walk_induct (A := A) (σ := σ) (ch := ch) (P := fun t c => (∀ u ∈ c.units, u ∈ rev) →
    (∀ i ∈ walk A σ ch t c, i.isAsync = true → i.vis rev = true → ch' i = ch i) →
      render A σ ch' rev alt t c = render A σ ch rev alt t c) ?_ t c
  intro t c ih hc h
  have hh : ∀ i ∈ heads c t, i.isAsync = true → ch' i = ch i := fun i hi ha =>
    h i (mem_walk.2 (.inl hi)) ha (vis_iff.2 (by rw [(heads_ctx hi).2.1]; exact hc))
  have hE : ∀ {pos e}, heads c t = insE c 0 pos e → entE σ ch' c 0 pos e = entE σ ch c 0 pos e := by
    intro pos e he
    refine entE_congr (fun i hi => hh i (he ▸ hi) ?_)
    obtain ⟨_, _, _, rfl⟩ := mem_insE hi; rfl
  have hL : ∀ {es}, (∀ i ∈ insL c 0 es, i ∈ heads c t) → ∀ i ∈ insL c 0 es, ch' i = ch i := by
    intro es he i hi
    exact hh i (he i hi) (by obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_insL hi; rfl)
  have hk : ∀ k ∈ kids A σ ch c t, (∀ u ∈ k.2.units, u ∈ rev) →
      render A σ ch' rev alt k.1 k.2 = render A σ ch rev alt k.1 k.2 := fun k hk hu =>
    ih k hk hu (fun i hi => h i (mem_walk.2 (.inr ⟨k, hk, hi⟩)))
  cases t with
  | nil => rfl
  | seq a b =>
    simp only [render]
    rw [hk (a, c.push .l) (by simp [kids]) hc, hk (b, c.push .r) (by simp [kids]) hc]
  | text e => simp only [render, hE rfl]
  | html e => simp only [render, hE rfl]
  | el k ats t =>
    simp only [render, tokL_congr (hL (es := ats) (fun i hi => hi))]
    rw [hk (t, c.push .inn) (by simp [kids]) hc]
  | dyn e ats t =>
    simp only [render, hE (pos := .this) rfl]
    simp only [kids] at hk
    rcases he : entE σ ch c 0 .this e with _ | v | r
    · rfl
    · simp only [he] at hk ⊢
      cases ht : A.truthy v with
      | false => rfl
      | true =>
        have := hk (.el "" ats t, c.push (.key v)) (by simp [ht]) hc
        simp only [render] at this
        simp only [↓reduceIte, this]
    · rfl
  | ifb e t f =>
    simp only [render, hE (pos := .ifTest) rfl]
    simp only [kids] at hk
    rcases he : entE σ ch c 0 .ifTest e with _ | v | r
    · rfl
    · simp only [he] at hk ⊢
      cases ht : A.truthy v with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hk (f, c.push .ff) (by simp [ht]) hc]
      | true => simp only [↓reduceIte]; rw [hk (t, c.push .tt) (by simp [ht]) hc]
    · rfl
  | each e k t f =>
    simp only [render, hE (pos := .each) rfl]
    simp only [kids] at hk
    rcases he : entE σ ch c 0 .each e with _ | v | r
    · rfl
    · simp only [he] at hk ⊢
      cases hi : A.items v with
      | nil => simp only [hi] at hk ⊢; rw [hk (f, c.push .els) (by simp) hc]
      | cons x xs =>
        simp only [hi] at hk ⊢
        congr 1
        exact flatMap_congr' (fun y hy => hk (t, _) (List.mem_map.2 ⟨y, hy, rfl⟩) hc)
    · rfl
  | keyb e t =>
    simp only [render, hE (pos := .key) rfl]
    simp only [kids] at hk
    rcases he : entE σ ch c 0 .key e with _ | v | r
    · rfl
    · simp only [he] at hk ⊢; rw [hk (t, c.push (.key v)) (by simp) hc]
    · rfl
  | awb us p t0 t1 t2 =>
    simp only [render, hh _ (List.mem_singleton.2 rfl) rfl]
    simp only [kids] at hk
    cases alt (.at 0 :: c.path) with
    | some s => rfl
    | none =>
      rcases he : ch (c.inst 0 .await .op us p) with (v | r) | v | _ <;> simp only [he] at hk ⊢
      · rw [hk _ (List.mem_singleton.2 rfl) hc]
      · rw [hk _ (List.mem_singleton.2 rfl) hc]
      · rw [hk _ (List.mem_singleton.2 rfl) hc]
  | gate es t =>
    simp only [render, tokL_congr (hL (fun i hi => hi)), entL_congr (hL (fun i hi => hi))]
    simp only [kids] at hk
    cases he : allOk (entL σ ch c 0 es) with
    | none => rfl
    | some vs => simp only [he] at hk ⊢; rw [hk _ (List.mem_singleton.2 rfl) hc]
  | konst e t =>
    simp only [render, hE (pos := .const) rfl]
    rw [hk (t, c.bind .inn [entE σ ch c 0 .const e]) (by simp [kids]) hc]
  | bnd s ats t =>
    simp only [render, tokL_congr (hL (fun i hi => List.mem_append_left _ hi))]
    split
    · rfl
    · rename_i hs
      rw [hk (t, c.bnd s) (by simp [kids]) (by
        cases s with
        | false => exact hc
        | true =>
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · simpa using hs
          · exact hc u hu)]

/-- The locals of the content that shows have values, if everything that shows has settled. (sec-createboundarycontent) -/
theorem shown_full {A : App V} {σ : Sig → V} {ch : Inst V → PSt V} {rev : List (Path V)} {alt : Path V → Option (PSt V)}
    {t t' : T V} {c c' : Ctx V} (h : Shown A σ ch rev alt t c t' c') (hu : ∀ u ∈ c.units, u ∈ rev) (hc : Full c.loc)
    (hd : ∀ i ∈ walk A σ ch t c, i.kind = .expr → i.vis rev = true → (ch i).isDone = true) :
    Full c'.loc := by
  induction h with
  | here => exact hc
  | step hcov hk h ih =>
    have hs : Shown A σ ch rev alt _ _ _ _ := .step hcov hk .here
    refine ih (hs.vis hu) (kids_full hc (fun i hi he => ?_) (mem_kids.2 hk : (_, _) ∈ _))
      (fun i hi => hd i (mem_walk.2 (.inr ⟨(_, _), mem_kids.2 hk, hi⟩)))
    exact hd i (mem_walk.2 (.inl hi)) he (vis_iff.2 (by rw [(heads_ctx hi).2.1]; exact hu))

end

end SvelteAsync.Pkg08Async12
