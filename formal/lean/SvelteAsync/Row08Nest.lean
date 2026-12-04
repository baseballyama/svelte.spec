/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-nest): the failed
  boundaries of Row08Fail.lean taken from the nesting of the template.

  `Row08Fail.lean` takes as parameters which boundary handles the errors of an expression (`eb`)
  and which expressions a failed boundary destroys (`inB`). Here both come from the template: the
  boundary that handles the errors of `j` is its innermost enclosing boundary that handles errors
  (async.error.boundary, svelte-boundary.nested), and a failed boundary `B` other than
  the root destroys the expressions whose nearest boundary it encloses (sec-svelte-boundary: the
  content of a failed boundary is destroyed). The enclosing relation is that of the template: the
  parent `bpar B` of a boundary is the nearest boundary at the position of its `<svelte:boundary>`
  (`TmplNest`, checked on the template token by token, as `App.TmplOK` checks `pb`, `nb` and `rpar`).

  A boundary handles errors when it has a truthy `onerror` or `failed` (`hnd`, svelte-boundary.able);
  the boundary that handles the errors of `j` is the innermost boundary that handles errors and
  encloses `j` (`heb`, svelte-boundary.nested, svelte-boundary.no-handler), and the root `0` when
  there is none: the error is then thrown out of the flush (async.error.no-boundary), which the model
  records as the failure of `0`, which destroys nothing (`row08_nest_failed`, `row08_nest_commit`).

  Theorems (sec-annex-d-async-row08-nest): these parameters respect the scope of the content
  (`FP.Scoped`, so the strong part of `row08_fail_shown` holds), and in every reachable state of
  the machine with failed boundaries, the DOM `domZ` shows an await expression exactly when it is
  not destroyed and its unit shows its content, with its committed value, and shows the `failed`
  snippet of exactly the failed boundaries that are not inside another failed boundary or inside
  content that shows its `pending` snippet; the order is that of the template.
-/
import SvelteAsync.Row08Fail

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Boundaries in the template -/

/-- `B` is the boundary `C` or encloses it, through the parents `bpar` (sec-svelte-boundary,
  async.pending.nearest; sec-annex-d-async-row08-nest). The root boundary `0` has no parent. -/
inductive BAnc (bpar : Nat → Nat) : Nat → Nat → Prop where
  | refl (B : Nat) : BAnc bpar B B
  | up {B C : Nat} : C ≠ 0 → BAnc bpar B (bpar C) → BAnc bpar B C

/-- `BAnc` decided with fuel `n` (sec-annex-d-async-row08-nest; the function `encl` of the
  executable). -/
def bencl (bpar : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, B, C => C == B
  | n + 1, B, C => C == B || (C != 0 && bencl bpar n B (bpar C))

/-- The template places every boundary under its parent (sec-svelte-boundary,
  sec-annex-d-async-row08-nest), for the stack of frames of `App.TmplOK`: at `<svelte:boundary>` `B`,
  its parent `bpar B` is the nearest boundary of the position and `A.rpar B` the unit of the
  position (sec-async-pending: the nearest boundary with a `pending` snippet that encloses it). -/
def TmplNest (A : App V) (bpar : Nat → Nat) : List (Nat × Nat) → List (Tok V) → Bool
  | _, [] => true
  | stk, .tag _ :: ts => TmplNest A bpar stk ts
  | stk, .aexp _ :: ts => TmplNest A bpar stk ts
  | stk, .openE _ :: ts => TmplNest A bpar ((curU stk, curB stk) :: stk) ts
  | stk, .closeE :: ts => TmplNest A bpar stk.tail ts
  | stk, .openB B :: ts =>
    decide (bpar B = curB stk) && decide (A.rpar B = curU stk) &&
      TmplNest A bpar ((if A.snip B then B else curU stk, B) :: stk) ts
  | stk, .closeB :: ts => TmplNest A bpar stk.tail ts

/-- The nesting of the boundaries of a component (sec-svelte-boundary, sec-async-derived-runtime;
  sec-annex-d-async-row08-nest): parents are earlier boundaries, the template places every
  boundary under its parent, and an expression reads only async signals of expressions whose
  nearest boundary encloses its own (the async deriveds of its component and of the enclosing
  content; the await expressions of the template are read by no expression). -/
structure NestWF (A : App V) (bpar : Nat → Nat) : Prop where
  bpar_lt : ∀ B, B ≠ 0 → bpar B < B
  tmpl : TmplNest A bpar [] A.tmpl = true
  reads : ∀ j, (A.req j).Reads (fun key => ∀ k, key = .asy k → BAnc bpar (A.nb k) (A.nb j))

/-- Boundary `C` is inside a failed boundary other than the root (async.error.boundary;
  sec-annex-d-async-row08-nest). -/
def hidB (bpar : Nat → Nat) (F : List Nat) (C : Nat) : Bool := F.any (fun B => B != 0 && bencl bpar C B C)

/-- The boundary that handles the errors of content whose nearest boundary is `C`, with fuel `n`
  (svelte-boundary.nested, svelte-boundary.no-handler, svelte-boundary.able, async.error.boundary,
  async.error.no-boundary; sec-annex-d-async-row08-nest): `C` if it handles errors (`hnd C`: its
  `onerror` or its `failed` is truthy), otherwise that of its parent; the root `0` when no boundary
  handles them, the error being then thrown out of the flush. -/
def hb (bpar : Nat → Nat) (hnd : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, C => if C = 0 then 0 else if hnd C = true then C else hb bpar hnd n (bpar C)

/-- `hb` with enough fuel (sec-annex-d-async-row08-nest; `heb_spec`). -/
def heb (bpar : Nat → Nat) (hnd : Nat → Bool) (C : Nat) : Nat := hb bpar hnd (C + 1) C

/-- The parameters of Row08Fail.lean taken from the template (async.error.boundary,
  svelte-boundary.nested, sec-svelte-boundary; sec-annex-d-async-row08-nest): the innermost
  enclosing boundary that handles errors handles them (the root `0` if none does), and a failed
  boundary other than the root destroys the expressions whose nearest boundary it encloses
  (svelte-boundary.remove-content). -/
def nestFP (A : App V) (isRej : V → Bool) (bpar : Nat → Nat) (hnd : Nat → Bool) : FP V :=
  { isRej := isRej, eb := fun j => heb bpar hnd (A.nb j), inB := fun B j => B != 0 && bencl bpar (A.nb j) B (A.nb j) }

/-! ## Lemmas on the nesting -/

theorem banc_trans {bpar : Nat → Nat} {B C D : Nat} (h1 : BAnc bpar B C) (h2 : BAnc bpar C D) : BAnc bpar B D := by
  induction h2 with
  | refl => exact h1
  | up hD _ ih => exact .up hD ih

theorem banc_root {bpar : Nat → Nat} (hlt : ∀ B, B ≠ 0 → bpar B < B) : ∀ C, BAnc bpar 0 C := by
  intro C
  refine Nat.strongRecOn C (fun C ih => ?_)
  by_cases hC : C = 0
  · subst hC; exact .refl 0
  · exact .up hC (ih _ (hlt C hC))

theorem banc_zero {bpar : Nat → Nat} {B : Nat} (h : BAnc bpar B 0) : B = 0 := by
  cases h with
  | refl => rfl
  | up h0 _ => exact absurd rfl h0

theorem bencl_sound {bpar : Nat → Nat} : ∀ (n B C : Nat), bencl bpar n B C = true → BAnc bpar B C
  | 0, B, C, h => by
    simp only [bencl, beq_iff_eq] at h; subst h; exact .refl _
  | n + 1, B, C, h => by
    simp only [bencl, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h0, h⟩
    · subst h; exact .refl _
    · exact .up h0 (bencl_sound n B _ h)

theorem bencl_complete {bpar : Nat → Nat} (hlt : ∀ B, B ≠ 0 → bpar B < B) {B C : Nat} (h : BAnc bpar B C) :
    ∀ n, C ≤ n → bencl bpar n B C = true := by
  induction h with
  | refl => intro n _; cases n <;> simp [bencl]
  | up hC _ ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have := hlt _ hC
      simp [bencl, hC, ih n (by omega)]

theorem bencl_iff {bpar : Nat → Nat} (hlt : ∀ B, B ≠ 0 → bpar B < B) {n B C : Nat} (hn : C ≤ n) :
    bencl bpar n B C = true ↔ BAnc bpar B C :=
  ⟨bencl_sound n B C, fun h => bencl_complete hlt h n hn⟩

theorem hidB_iff {bpar : Nat → Nat} (hlt : ∀ B, B ≠ 0 → bpar B < B) {F : List Nat} {C : Nat} :
    hidB bpar F C = true ↔ ∃ B ∈ F, B ≠ 0 ∧ BAnc bpar B C := by
  unfold hidB
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨B, hB, h0, h⟩; exact ⟨B, hB, h0, (bencl_iff hlt (Nat.le_refl C)).1 h⟩
  · rintro ⟨B, hB, h0, h⟩; exact ⟨B, hB, h0, (bencl_iff hlt (Nat.le_refl C)).2 h⟩

theorem hb_spec {bpar : Nat → Nat} {hnd : Nat → Bool} (hlt : ∀ B, B ≠ 0 → bpar B < B) :
    ∀ (n C : Nat), C < n → BAnc bpar (hb bpar hnd n C) C ∧ (hb bpar hnd n C = 0 ∨ hnd (hb bpar hnd n C) = true) ∧
      ∀ D, D ≠ 0 → hnd D = true → BAnc bpar D C → BAnc bpar D (hb bpar hnd n C)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, C, h => by
    by_cases h0 : C = 0
    · subst h0
      have he : hb bpar hnd (n + 1) 0 = 0 := by simp [hb]
      rw [he]
      exact ⟨.refl 0, .inl rfl, fun D hD _ hDC => absurd (banc_zero hDC) hD⟩
    · by_cases hc : hnd C = true
      · have he : hb bpar hnd (n + 1) C = C := by
          show (if C = 0 then 0 else if hnd C = true then C else hb bpar hnd n (bpar C)) = C
          simp [h0, hc]
        rw [he]
        exact ⟨.refl C, .inr hc, fun _ _ _ h => h⟩
      · have hl := hlt C h0
        obtain ⟨i1, i2, i3⟩ := hb_spec (hnd := hnd) hlt n (bpar C) (by omega)
        have he : hb bpar hnd (n + 1) C = hb bpar hnd n (bpar C) := by
          show (if C = 0 then 0 else if hnd C = true then C else hb bpar hnd n (bpar C)) = _
          simp [h0, hc]
        rw [he]
        refine ⟨.up h0 i1, i2, fun D hD hDh hDC => ?_⟩
        cases hDC with
        | refl => exact absurd hDh hc
        | up _ h' => exact i3 D hD hDh h'

/-- **The boundary that handles an error is the innermost one able to** (svelte-boundary.nested,
  svelte-boundary.no-handler, async.error.no-boundary; sec-annex-d-async-row08-nest): `heb C`
  encloses `C`, handles errors unless it is the root, and is enclosed by every boundary other than
  the root that handles errors and encloses `C`; so it is the root exactly when no such boundary
  exists. -/
theorem heb_spec {bpar : Nat → Nat} {hnd : Nat → Bool} (hlt : ∀ B, B ≠ 0 → bpar B < B) (C : Nat) :
    BAnc bpar (heb bpar hnd C) C ∧ (heb bpar hnd C = 0 ∨ hnd (heb bpar hnd C) = true) ∧
      (∀ D, D ≠ 0 → hnd D = true → BAnc bpar D C → BAnc bpar D (heb bpar hnd C)) ∧
      (heb bpar hnd C = 0 ↔ ∀ D, D ≠ 0 → hnd D = true → ¬ BAnc bpar D C) := by
  obtain ⟨i1, i2, i3⟩ := hb_spec (hnd := hnd) hlt (C + 1) C (Nat.lt_succ_self C)
  unfold heb
  generalize hb bpar hnd (C + 1) C = R at *
  refine ⟨i1, i2, i3, ⟨fun h0 D hD hDh hDC => hD (banc_zero (h0 ▸ i3 D hD hDh hDC)), fun hn => ?_⟩⟩
  rcases i2 with h | h
  · exact h
  · exact Classical.byContradiction (fun h0 => hn _ h0 h i1)

/-- With every boundary able to handle errors, the boundary that handles them is the nearest one
  (sec-annex-d-async-row08-nest; `fparams_nest`). -/
theorem heb_all (bpar : Nat → Nat) (C : Nat) : heb bpar (fun _ => true) C = C := by
  unfold heb
  by_cases h0 : C = 0
  · subst h0; simp [hb]
  · simp [hb, h0]

theorem ancU_trans {A : App V} {U M B : Nat} (h1 : AncU A U M) (h2 : AncU A M B) : AncU A U B := by
  induction h2 with
  | refl => exact h1
  | up hB _ ih => exact .up hB ih

/-- **The parameters of the template respect the scope of the content** (sec-async-derived-runtime,
  sec-svelte-boundary; sec-annex-d-async-row08-nest): an expression that can read the async signal
  of an expression destroyed by `B` is itself destroyed by `B`. -/
theorem nest_scoped {A : App V} {bpar : Nat → Nat} (hN : NestWF A bpar) (isRej : V → Bool) (hnd : Nat → Bool) :
    (nestFP A isRej bpar hnd).Scoped A := by
  intro j B
  refine KProg.reads_mono (fun key hk k hkey hB => ?_) (hN.reads j)
  simp only [nestFP, Bool.and_eq_true, bne_iff_ne, ne_eq] at hB ⊢
  refine ⟨hB.1, ?_⟩
  have h1 := bencl_sound _ _ _ hB.2
  exact bencl_complete hN.bpar_lt (banc_trans h1 (hk k hkey)) _ (Nat.le_refl _)

/-! ## The DOM, with the expressions and boundaries it shows -/

/-- A token of the DOM of `domZ` that names what it shows (sec-annex-d-async-row08-nest): a token of
  `domZ`, or the value `v` of the await expression `j`. -/
inductive NTok (V : Type) where
  | z (t : ZTok V)
  | aw (j : Nat) (v : Option V)

/-- The token of `domZ` (sec-annex-d-async-row08-nest). -/
def NTok.erase : NTok V → ZTok V
  | .z t => t
  | .aw _ v => .d (.val v)

/-- What a template token can show by itself (sec-annex-d-async-row08-nest): the value of an await
  expression, or the `failed` snippet of a boundary. -/
inductive Mark where
  | aw (j : Nat)
  | fl (b : Nat)
  deriving DecidableEq, Repr

/-- The mark of a token of the DOM (sec-annex-d-async-row08-nest). -/
def NTok.mark : NTok V → Option Mark
  | .aw j _ => some (.aw j)
  | .z (.failed B) => some (.fl B)
  | .z _ => none

/-- The await expressions and the boundaries of a template, in order (sec-annex-d-async-row08-nest). -/
def tMarks : List (Tok V) → List Mark
  | [] => []
  | .aexp j :: ts => .aw j :: tMarks ts
  | .openB B :: ts => .fl B :: tMarks ts
  | _ :: ts => tMarks ts

/-- `renderZ` with the await expressions named (sec-annex-d-async-row08-nest). -/
def renderN (snip fl : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (revd : Nat → Bool) :
    List (Tok V) → Nat → List (NTok V)
  | [], _ => []
  | t :: ts, d + 1 =>
    match t with
    | .openE _ | .openB _ => renderN snip fl ko aval revd ts (d + 2)
    | .closeE | .closeB => renderN snip fl ko aval revd ts d
    | _ => renderN snip fl ko aval revd ts (d + 1)
  | t :: ts, 0 =>
    match t with
    | .tag p => .z (.d (.val (some (p.eval ko)))) :: renderN snip fl ko aval revd ts 0
    | .aexp j => .aw j (aval j) :: renderN snip fl ko aval revd ts 0
    | .openE n => .z (.d (.openE n)) :: renderN snip fl ko aval revd ts 0
    | .closeE => .z (.d .closeE) :: renderN snip fl ko aval revd ts 0
    | .openB B =>
      if fl B then .z (.failed B) :: renderN snip fl ko aval revd ts 1
      else if snip B && !revd B then .z (.d (.pend B)) :: renderN snip fl ko aval revd ts 1
      else renderN snip fl ko aval revd ts 0
    | .closeB => renderN snip fl ko aval revd ts 0

theorem renderN_erase (snip fl : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (revd : Nat → Bool) :
    ∀ (ts : List (Tok V)) (d : Nat),
      (renderN snip fl ko aval revd ts d).map NTok.erase = renderZ snip fl ko aval revd ts d
  | [], _ => rfl
  | t :: ts, d + 1 => by
    cases t <;> simp only [renderN, renderZ] <;> exact renderN_erase snip fl ko aval revd ts _
  | t :: ts, 0 => by
    cases t with
    | openB B =>
      simp only [renderN, renderZ]
      split
      · simp [NTok.erase, renderN_erase snip fl ko aval revd ts]
      · split <;> simp [NTok.erase, renderN_erase snip fl ko aval revd ts]
    | _ => simp [renderN, renderZ, NTok.erase, renderN_erase snip fl ko aval revd ts]

theorem renderN_aw_val (snip fl : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (revd : Nat → Bool) :
    ∀ (ts : List (Tok V)) (d : Nat) (j : Nat) (v : Option V), NTok.aw j v ∈ renderN snip fl ko aval revd ts d → v = aval j
  | [], _, _, _, h => by cases h
  | t :: ts, d + 1, j, v, h => by
    cases t <;> simp only [renderN] at h <;> exact renderN_aw_val snip fl ko aval revd ts _ j v h
  | t :: ts, 0, j, v, h => by
    cases t with
    | aexp k =>
      simp only [renderN, List.mem_cons, NTok.aw.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · rfl
      · exact renderN_aw_val snip fl ko aval revd ts 0 j v h
    | openB B =>
      simp only [renderN] at h
      split at h
      · simp only [List.mem_cons, reduceCtorEq, false_or] at h; exact renderN_aw_val snip fl ko aval revd ts _ j v h
      · split at h
        · simp only [List.mem_cons, reduceCtorEq, false_or] at h; exact renderN_aw_val snip fl ko aval revd ts _ j v h
        · exact renderN_aw_val snip fl ko aval revd ts _ j v h
    | _ =>
      simp only [renderN, List.mem_cons, reduceCtorEq, false_or] at h
      exact renderN_aw_val snip fl ko aval revd ts 0 j v h

/-! ## The frames of the open tokens -/

section Frames

variable (A : App V) (bpar : Nat → Nat) (F : List Nat) (rev : List Nat)

/-- The frames of the open tokens are nested (sec-annex-d-async-row08-nest): the unit of each frame
  is enclosed by the unit of the frame below, and its boundary is that of the frame below or a child
  of it. -/
def Chain : List (Nat × Nat) → Prop
  | [] => True
  | fr :: rest => AncU A (curU rest) fr.1 ∧ (fr.2 = curB rest ∨ (fr.2 ≠ 0 ∧ bpar fr.2 = curB rest)) ∧ Chain rest

/-- A frame whose content is not shown (sec-annex-d-async-row08-nest): inside a failed boundary other
  than the root, or in a unit that does not show its content. -/
def HidF (fr : Nat × Nat) : Prop := (fr.2 ≠ 0 ∧ fr.2 ∈ F) ∨ fr.1 ∉ rev

/-- The invariant of the rendering (sec-annex-d-async-row08-nest): the frames are nested; when the
  renderer shows content (`d = 0`), no frame is hidden; when it skips content (`d > 0`), the frame
  of the token where it started skipping is hidden, the frames below it are not, and the `d - 1`
  frames above it are the open tokens of the skipped content. -/
structure RInv (stk : List (Nat × Nat)) (d : Nat) : Prop where
  chain : Chain A bpar stk
  vis0 : d = 0 → ∀ fr ∈ stk, ¬ HidF F rev fr
  visS : 0 < d → ∃ top fr rest, stk = top ++ fr :: rest ∧ top.length + 1 = d ∧ HidF F rev fr ∧
    ∀ g ∈ rest, ¬ HidF F rev g

end Frames

theorem chain_tail {A : App V} {bpar : Nat → Nat} {stk : List (Nat × Nat)} (h : Chain A bpar stk) :
    Chain A bpar stk.tail := by
  cases stk with
  | nil => trivial
  | cons fr rest => exact h.2.2

theorem chain_ancU {A : App V} {bpar : Nat → Nat} : ∀ {stk : List (Nat × Nat)}, Chain A bpar stk →
    ∀ fr ∈ stk, AncU A fr.1 (curU stk)
  | [], _, fr, h => by cases h
  | g :: rest, hc, fr, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .refl _
    · exact ancU_trans (chain_ancU hc.2.2 fr h) hc.1

theorem chain_banc {A : App V} {bpar : Nat → Nat} : ∀ {stk : List (Nat × Nat)}, Chain A bpar stk →
    ∀ fr ∈ stk, BAnc bpar fr.2 (curB stk)
  | [], _, fr, h => by cases h
  | g :: rest, hc, fr, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .refl _
    · have ih := chain_banc hc.2.2 fr h
      simp only [curB]
      rcases hc.2.1 with he | ⟨h0, hp⟩
      · rw [he]; exact ih
      · exact .up h0 (hp ▸ ih)

theorem chain_banc_inv {A : App V} {bpar : Nat → Nat} : ∀ {stk : List (Nat × Nat)}, Chain A bpar stk →
    ∀ B, BAnc bpar B (curB stk) → B = 0 ∨ ∃ fr ∈ stk, fr.2 = B
  | [], _, B, h => .inl (banc_zero h)
  | g :: rest, hc, B, h => by
    simp only [curB] at h
    have up : BAnc bpar B (curB rest) → B = 0 ∨ ∃ fr ∈ g :: rest, fr.2 = B := by
      intro h'
      rcases chain_banc_inv hc.2.2 B h' with h0 | ⟨fr, hfr, he⟩
      · exact .inl h0
      · exact .inr ⟨fr, List.mem_cons_of_mem _ hfr, he⟩
    rcases hc.2.1 with he | ⟨h0, hp⟩
    · rw [he] at h; exact up h
    · cases h with
      | refl => exact .inr ⟨g, List.mem_cons_self .., rfl⟩
      | up _ h' => rw [hp] at h'; exact up h'

/-- The visibility of a mark (sec-annex-d-async-row08-nest): an await expression is shown when it is
  not destroyed and its unit shows its content; the `failed` snippet of a boundary when it has
  failed, no failed boundary other than the root encloses its parent, and the unit of its position
  shows its content. -/
def visM (A : App V) (bpar : Nat → Nat) (F rev : List Nat) : Mark → Bool
  | .aw j => !hidB bpar F (A.nb j) && decide (A.pb j ∈ rev)
  | .fl B => decide (B ∈ F) && !hidB bpar F (bpar B) && decide (A.rpar B ∈ rev)

section Render

variable {A : App V} {bpar : Nat → Nat} {F rev : List Nat}

theorem hid_curB_false (hlt : ∀ B, B ≠ 0 → bpar B < B) {stk : List (Nat × Nat)} (hc : Chain A bpar stk)
    (hv : ∀ fr ∈ stk, ¬ HidF F rev fr) : hidB bpar F (curB stk) = false := by
  cases hh : hidB bpar F (curB stk)
  · rfl
  · obtain ⟨B, hB, h0, ha⟩ := (hidB_iff hlt).1 hh
    rcases chain_banc_inv hc B ha with h | ⟨fr, hfr, rfl⟩
    · exact absurd h h0
    · exact absurd (.inl ⟨h0, hB⟩) (hv fr hfr)

theorem curU_rev (h0 : 0 ∈ rev) {stk : List (Nat × Nat)} (hv : ∀ fr ∈ stk, ¬ HidF F rev fr) : curU stk ∈ rev := by
  cases stk with
  | nil => exact h0
  | cons fr rest =>
    simp only [curU]
    by_cases hn : fr.1 ∈ rev
    · exact hn
    · exact absurd (.inr hn) (hv fr (List.mem_cons_self ..))

theorem anc_in_rev' {rev : List Nat} (hT : ∀ B ∈ rev, B = 0 ∨ A.rpar B ∈ rev)
    {U B : Nat} (hU : AncU A U B) : B ∈ rev → U ∈ rev := by
  induction hU with
  | refl => exact id
  | up hB _ ih =>
    intro h
    rcases hT _ h with h0 | hp
    · exact absurd h0 hB
    · exact ih hp

/-- In skipped content, the position is hidden (sec-annex-d-async-row08-nest). -/
theorem hidden_pos (hlt : ∀ B, B ≠ 0 → bpar B < B) (hT : ∀ B ∈ rev, B = 0 ∨ A.rpar B ∈ rev)
    {stk : List (Nat × Nat)} (hc : Chain A bpar stk) {fr : Nat × Nat} (hfr : fr ∈ stk) (hh : HidF F rev fr) :
    hidB bpar F (curB stk) = true ∨ curU stk ∉ rev := by
  rcases hh with ⟨h0, hF⟩ | hu
  · exact .inl ((hidB_iff hlt).2 ⟨fr.2, hF, h0, chain_banc hc fr hfr⟩)
  · exact .inr (fun h => hu (anc_in_rev' hT (chain_ancU hc fr hfr) h))

theorem RInv.hidden (hlt : ∀ B, B ≠ 0 → bpar B < B) (hT : ∀ B ∈ rev, B = 0 ∨ A.rpar B ∈ rev)
    {stk : List (Nat × Nat)} {d : Nat} (I : RInv A bpar F rev stk (d + 1)) :
    hidB bpar F (curB stk) = true ∨ curU stk ∉ rev := by
  obtain ⟨top, fr, rest, he, _, hh, _⟩ := I.visS (Nat.succ_pos d)
  exact hidden_pos hlt hT I.chain (he ▸ List.mem_append_right _ (List.mem_cons_self ..)) hh

theorem RInv.push_skip {stk : List (Nat × Nat)} {d : Nat} (I : RInv A bpar F rev stk (d + 1)) (nf : Nat × Nat)
    (hc : Chain A bpar (nf :: stk)) : RInv A bpar F rev (nf :: stk) (d + 2) := by
  obtain ⟨top, fr, rest, he, hl, hh, hr⟩ := I.visS (Nat.succ_pos d)
  exact ⟨hc, fun h => by omega, fun _ => ⟨nf :: top, fr, rest, by rw [he]; rfl, by simp [hl], hh, hr⟩⟩

theorem RInv.pop_skip {stk : List (Nat × Nat)} {d : Nat} (I : RInv A bpar F rev stk (d + 1)) :
    RInv A bpar F rev stk.tail d := by
  obtain ⟨top, fr, rest, he, hl, hh, hr⟩ := I.visS (Nat.succ_pos d)
  refine ⟨chain_tail I.chain, fun hd => ?_, fun hd => ?_⟩
  · subst hd
    have : top = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; rw [he]; exact hr
  · cases top with
    | nil => simp at hl; omega
    | cons t top' =>
      exact ⟨top', fr, rest, by rw [he]; rfl, by simp at hl; omega, hh, hr⟩

theorem RInv.pop0 {stk : List (Nat × Nat)} (I : RInv A bpar F rev stk 0) : RInv A bpar F rev stk.tail 0 :=
  ⟨chain_tail I.chain, fun _ fr hfr => I.vis0 rfl fr (List.mem_of_mem_tail hfr), fun h => absurd h (Nat.lt_irrefl 0)⟩

/-- **The rendering shows exactly the visible marks** (sec-annex-d-async-row08-nest): from frames that
  satisfy the invariant, the await expressions and `failed` snippets that `renderN` shows are the
  marks of the template that are visible, in order. -/
theorem renderN_marks (hlt : ∀ B, B ≠ 0 → bpar B < B) (hT : ∀ B ∈ rev, B = 0 ∨ A.rpar B ∈ rev) (h0 : 0 ∈ rev)
    (ko : Key → V) (aval : Nat → Option V) :
    ∀ (ts : List (Tok V)) (stk : List (Nat × Nat)) (d : Nat), A.TmplOK stk ts → TmplNest A bpar stk ts = true →
      RInv A bpar F rev stk d →
      (renderN A.snip (fun B => decide (B ∈ F)) ko aval (fun B => decide (B ∈ rev)) ts d).filterMap NTok.mark =
        (tMarks ts).filter (visM A bpar F rev)
  | [], _, _, _, _, _ => rfl
  | t :: ts, stk, d + 1, hO, hN, I => by
    cases t with
    | tag p =>
      simp only [renderN, tMarks]
      exact renderN_marks hlt hT h0 ko aval ts stk (d + 1) hO.2 hN I
    | aexp j =>
      obtain ⟨_, hpb, hnb, hO'⟩ := hO
      simp only [renderN, tMarks]
      have hv : visM A bpar F rev (.aw j) = false := by
        simp only [visM, hpb, hnb, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not]
        exact I.hidden hlt hT
      rw [List.filter_cons_of_neg (by simp [hv])]
      exact renderN_marks hlt hT h0 ko aval ts stk (d + 1) hO' hN I
    | openE n =>
      simp only [renderN, tMarks]
      exact renderN_marks hlt hT h0 ko aval ts _ (d + 2) hO hN
        (I.push_skip _ ⟨.refl _, .inl rfl, I.chain⟩)
    | closeE =>
      simp only [renderN, tMarks]
      exact renderN_marks hlt hT h0 ko aval ts _ d hO hN I.pop_skip
    | openB B =>
      obtain ⟨hB0, _, hsnip, hO'⟩ := hO
      simp only [TmplNest, Bool.and_eq_true, decide_eq_true_eq] at hN
      obtain ⟨⟨hbp, hrp⟩, hN'⟩ := hN
      simp only [renderN, tMarks]
      have hv : visM A bpar F rev (.fl B) = false := by
        simp only [visM, hbp, hrp, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not]
        rcases I.hidden hlt hT with h | h
        · exact .inl (.inr h)
        · exact .inr h
      rw [List.filter_cons_of_neg (by simp [hv])]
      refine renderN_marks hlt hT h0 ko aval ts _ (d + 2) hO' hN' (I.push_skip _ ⟨?_, ?_, I.chain⟩)
      · by_cases hs : A.snip B = true
        · simp only [hs, ↓reduceIte]; exact .up hB0 (hsnip hs ▸ .refl _)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact .refl _
      · exact .inr ⟨hB0, hbp⟩
    | closeB =>
      simp only [renderN, tMarks]
      exact renderN_marks hlt hT h0 ko aval ts _ d hO hN I.pop_skip
  | t :: ts, stk, 0, hO, hN, I => by
    have hv0 := I.vis0 rfl
    have hhid := hid_curB_false hlt I.chain hv0
    have hcu := curU_rev h0 hv0
    cases t with
    | tag p =>
      simp only [renderN, tMarks, List.filterMap_cons, NTok.mark]
      exact renderN_marks hlt hT h0 ko aval ts stk 0 hO.2 hN I
    | aexp j =>
      obtain ⟨_, hpb, hnb, hO'⟩ := hO
      simp only [renderN, tMarks, List.filterMap_cons, NTok.mark]
      have hv : visM A bpar F rev (.aw j) = true := by simp [visM, hpb, hnb, hhid, hcu]
      rw [List.filter_cons_of_pos hv]
      exact congrArg _ (renderN_marks hlt hT h0 ko aval ts stk 0 hO' hN I)
    | openE n =>
      simp only [renderN, tMarks, List.filterMap_cons, NTok.mark]
      refine renderN_marks hlt hT h0 ko aval ts _ 0 hO hN ⟨⟨.refl _, .inl rfl, I.chain⟩, fun _ fr hfr => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
      rcases List.mem_cons.1 hfr with rfl | hfr
      · rintro (⟨h1, h2⟩ | h)
        · exact absurd ((hidB_iff hlt).2 ⟨_, h2, h1, .refl _⟩) (by simp [hhid])
        · exact h hcu
      · exact hv0 fr hfr
    | closeE =>
      simp only [renderN, tMarks, List.filterMap_cons, NTok.mark]
      exact renderN_marks hlt hT h0 ko aval ts _ 0 hO hN I.pop0
    | openB B =>
      obtain ⟨hB0, _, hsnip, hO'⟩ := hO
      simp only [TmplNest, Bool.and_eq_true, decide_eq_true_eq] at hN
      obtain ⟨⟨hbp, hrp⟩, hN'⟩ := hN
      have hch : Chain A bpar ((if A.snip B then B else curU stk, B) :: stk) := by
        refine ⟨?_, .inr ⟨hB0, hbp⟩, I.chain⟩
        by_cases hs : A.snip B = true
        · simp only [hs, ↓reduceIte]; exact .up hB0 (hsnip hs ▸ .refl _)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact .refl _
      simp only [tMarks]
      by_cases hF : B ∈ F
      · -- the `failed` snippet is shown, and the content skipped
        have hv : visM A bpar F rev (.fl B) = true := by simp [visM, hF, hbp, hrp, hhid, hcu]
        simp only [renderN, decide_eq_true hF, ↓reduceIte, List.filterMap_cons, NTok.mark]
        rw [List.filter_cons_of_pos hv]
        refine congrArg _ (renderN_marks hlt hT h0 ko aval ts _ 1 hO' hN' ⟨hch, fun h => absurd h (by omega), fun _ => ?_⟩)
        exact ⟨[], _, stk, rfl, rfl, .inl ⟨hB0, hF⟩, hv0⟩
      · have hv : visM A bpar F rev (.fl B) = false := by simp [visM, hF]
        rw [List.filter_cons_of_neg (by simp [hv])]
        simp only [renderN, decide_eq_false hF, Bool.false_eq_true, ↓reduceIte]
        by_cases hp : (A.snip B && !decide (B ∈ rev)) = true
        · -- the `pending` snippet is shown, and the content skipped
          simp only [hp, ↓reduceIte, List.filterMap_cons, NTok.mark]
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hp
          refine renderN_marks hlt hT h0 ko aval ts _ 1 hO' hN' ⟨hch, fun h => absurd h (by omega), fun _ => ?_⟩
          exact ⟨[], _, stk, rfl, rfl, .inr (by simp only [hp.1, ↓reduceIte]; exact hp.2), hv0⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          refine renderN_marks hlt hT h0 ko aval ts _ 0 hO' hN' ⟨hch, fun _ fr hfr => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
          rcases List.mem_cons.1 hfr with rfl | hfr
          · rintro (⟨_, h2⟩ | h)
            · exact hF h2
            · by_cases hs : A.snip B = true
              · simp only [hs, ↓reduceIte] at h
                simp [hs, h] at hp
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h; exact h hcu
          · exact hv0 fr hfr
    | closeB =>
      simp only [renderN, tMarks]
      exact renderN_marks hlt hT h0 ko aval ts _ 0 hO hN I.pop0

end Render

/-! ## In the reachable states -/

/-- The DOM with the expressions named (sec-annex-d-async-row08-nest): `domZ` rendered by `renderN`. -/
def domN (A : App V) (f : ZSt V) : List (NTok V) :=
  renderN A.snip (fun B => decide (B ∈ f.failed)) (K A f.st) (fun j => (f.st.shown j).map (·.val))
    (fun B => decide (B ∈ f.st.rev)) A.tmpl 0

/-- Every await expression of a template consistent with the program is an async expression of it
  (sec-async-template-instantiation; sec-annex-d-async-row08-nest). -/
theorem tMarks_aw_lt {A : App V} : ∀ (stk : List (Nat × Nat)) (ts : List (Tok V)), A.TmplOK stk ts →
    ∀ j, Mark.aw j ∈ tMarks ts → j < A.nA
  | _, [], _, _, h => by cases h
  | stk, t :: ts, hO, j, h => by
    cases t with
    | tag p => simp only [tMarks] at h; exact tMarks_aw_lt stk ts hO.2 j h
    | aexp k =>
      simp only [tMarks, List.mem_cons, Mark.aw.injEq] at h
      rcases h with rfl | h
      · exact hO.1
      · exact tMarks_aw_lt stk ts hO.2.2.2 j h
    | openE n => simp only [tMarks] at h; exact tMarks_aw_lt _ ts hO j h
    | closeE => simp only [tMarks] at h; exact tMarks_aw_lt _ ts hO j h
    | openB B =>
      simp only [tMarks, List.mem_cons, reduceCtorEq, false_or] at h
      exact tMarks_aw_lt _ ts hO.2.2.2 j h
    | closeB => simp only [tMarks] at h; exact tMarks_aw_lt _ ts hO j h

/-- **The `failed` snippets and the await expressions shown follow the nesting of the template**
  (async.error.boundary, svelte-boundary.remove-content, svelte-boundary.failed, sec-svelte-boundary,
  sec-createboundarycontent; sec-annex-d-async-row08-nest):
  in every reachable state of the machine with failed boundaries whose parameters come from the
  template, once the root content is shown, `domZ` is the DOM of `domN`, which shows, in the order of
  the template, the value of exactly the await expressions that are not destroyed and whose unit
  shows its content, and the `failed` snippet (or, for a boundary with `onerror` only, nothing) of
  exactly the failed boundaries that are not inside another failed boundary or inside content that
  shows a `pending` snippet; every await expression shown is an async expression of the program and
  has the value `shownX`, its committed value, which is not the outcome of a withdrawn run, and read
  no async value of a destroyed expression. The model departs from the specification once the root
  `0` has failed (an error thrown out of the flush, `row08_nest_failed`), which the executable
  reports and the tests never reach. -/
theorem row08_nest_dom {A : App V} (hA : A.WF) {bpar : Nat → Nat} (hN : NestWF A bpar) {isRej : V → Bool}
    {hnd : Nat → Bool} {f : ZSt V} (h : ZReach A (nestFP A isRej bpar hnd) f) (h0 : 0 ∈ f.st.rev) :
    domZ A f = some ((domN A f).map NTok.erase) ∧
    (domN A f).filterMap NTok.mark = (tMarks A.tmpl).filter (visM A bpar f.failed f.st.rev) ∧
    ∀ j v, NTok.aw j v ∈ domN A f → j < A.nA ∧ ∃ c, v = some c.val ∧
      shownX A (nestFP A isRej bpar hnd) f j = some c.val ∧ f.st.shown j = some c ∧ c.rid ∉ f.wd ∧
      ∀ k u, (Key.asy k, u) ∈ c.deps → dz (nestFP A isRej bpar hnd).inB f.failed k = false ∧
        ∃ c', f.st.shown k = some c' ∧ c'.val = u ∧ c'.rid ∉ f.wd := by
  have I := zreach_inv hA h
  have hB := (reach_inv hA I.reach).base
  have hm := renderN_marks (F := f.failed) hN.bpar_lt hB.revTop h0 (K A f.st) (fun j => (f.st.shown j).map (·.val))
    A.tmpl [] 0 hA.tmpl hN.tmpl ⟨trivial, fun _ fr hfr => (by cases hfr), fun h => absurd h (Nat.lt_irrefl 0)⟩
  refine ⟨by simp [domZ, domN, h0, renderN_erase], hm, fun j v hj => ?_⟩
  -- the expression is shown, so it is a visible mark of the template
  have hmem : Mark.aw j ∈ (tMarks A.tmpl).filter (visM A bpar f.failed f.st.rev) := by
    have : Mark.aw j ∈ (domN A f).filterMap NTok.mark := List.mem_filterMap.2 ⟨_, hj, rfl⟩
    unfold domN at this
    rwa [hm] at this
  have hjA := tMarks_aw_lt [] A.tmpl hA.tmpl j (List.mem_filter.1 hmem).1
  have hvis := (List.mem_filter.1 hmem).2
  simp only [visM, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hvis
  have hd : dz (nestFP A isRej bpar hnd).inB f.failed j = false := hvis.1
  obtain ⟨_, hS⟩ := row08_fail_shown hA h j hjA
  obtain ⟨c, hx, hc, _, _, hw, hdeps⟩ := hS hd hvis.2
  have hv := renderN_aw_val _ _ _ _ _ _ _ j v hj
  exact ⟨hjA, c, by rw [hv, hc]; rfl, hx, hc, hw, hdeps (nest_scoped hN isRej hnd)⟩

/-! ## Which boundary fails -/

/-- Every failed boundary handles an expression whose committed outcome was a rejection in a
  reachable state of the machine (async.error.boundary; sec-annex-d-async-row08-nest). -/
theorem zreach_failed_eb {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) {B : Nat}
    (hB : B ∈ f.failed) : ∃ j < A.nA, P.eb j = B ∧ ∃ s, Reach A s ∧ ∃ c, s.shown j = some c ∧ P.isRej c.val = true := by
  induction h with
  | init =>
    obtain ⟨s, hs, _, _, j, hj, he, _, c, hc, hr⟩ :=
      (post_spec hA P ⟨init A, [], []⟩ (st := init A) .init).cause B hB (by simp)
    exact ⟨j, hj, he, s, hs, c, hc, hr⟩
  | step e hr ih =>
    rename_i f0
    by_cases h0 : B ∈ f0.failed
    · exact ih h0
    · obtain ⟨s, hs, _, _, j, hj, he, _, c, hc, hr⟩ :=
        (post_spec hA P f0 (.step e (zreach_reach hA hr))).cause B hB h0
      exact ⟨j, hj, he, s, hs, c, hc, hr⟩

/-- **A failed boundary is the innermost handler of a rejected expression** (async.error.boundary,
  svelte-boundary.nested, svelte-boundary.no-handler, svelte-boundary.able, async.error.no-boundary;
  sec-annex-d-async-row08-nest): in every reachable state, every failed boundary `B` is, for some
  expression `j` whose committed outcome was a rejection in a reachable state, a boundary that
  encloses `j` and handles errors, enclosed by every boundary other than the root that handles errors
  and encloses `j`; when `B` is the root, no boundary other than the root that handles errors encloses
  `j`, and the rejection was thrown out of the flush. -/
theorem row08_nest_failed {A : App V} (hA : A.WF) {bpar : Nat → Nat} (hN : NestWF A bpar) {isRej : V → Bool}
    {hnd : Nat → Bool} {f : ZSt V} (h : ZReach A (nestFP A isRej bpar hnd) f) {B : Nat} (hB : B ∈ f.failed) :
    ∃ j < A.nA, BAnc bpar B (A.nb j) ∧ (B ≠ 0 → hnd B = true) ∧
      (∀ D, D ≠ 0 → hnd D = true → BAnc bpar D (A.nb j) → BAnc bpar D B) ∧
      (B = 0 → ∀ D, D ≠ 0 → hnd D = true → ¬ BAnc bpar D (A.nb j)) ∧
      ∃ s, Reach A s ∧ ∃ c, s.shown j = some c ∧ isRej c.val = true := by
  obtain ⟨j, hj, he, s, hs, c, hc, hr⟩ := zreach_failed_eb hA h hB
  have he' : heb bpar hnd (A.nb j) = B := he
  obtain ⟨i1, i2, i3, i4⟩ := heb_spec (hnd := hnd) hN.bpar_lt (A.nb j)
  rw [he'] at i1 i2 i3 i4
  refine ⟨j, hj, i1, fun h0 => i2.resolve_left h0, i3, i4.1, s, hs, c, hc, hr⟩

/-- **A committed rejection fails its innermost handler** (async.error.boundary,
  svelte-boundary.nested, async.error.no-boundary; sec-annex-d-async-row08-nest): in every reachable
  state, for an expression that is not destroyed and whose committed outcome is a rejection, the
  innermost boundary that encloses it and handles errors has failed, or, if there is none, the root
  has (the rejection was thrown out of the flush). -/
theorem row08_nest_commit {A : App V} (hA : A.WF) {bpar : Nat → Nat} (hN : NestWF A bpar) {isRej : V → Bool}
    {hnd : Nat → Bool} {f : ZSt V} (h : ZReach A (nestFP A isRej bpar hnd) f) {j : Nat} (hj : j < A.nA)
    (hd : dz (nestFP A isRej bpar hnd).inB f.failed j = false) {c : Shown V} (hc : f.st.shown j = some c)
    (hr : isRej c.val = true) :
    ∃ B ∈ f.failed, BAnc bpar B (A.nb j) ∧ (B ≠ 0 → hnd B = true) ∧
      (∀ D, D ≠ 0 → hnd D = true → BAnc bpar D (A.nb j) → BAnc bpar D B) ∧
      (B = 0 ↔ ∀ D, D ≠ 0 → hnd D = true → ¬ BAnc bpar D (A.nb j)) := by
  have hf := row08_fail_commit hA h hj hd hc hr
  obtain ⟨i1, i2, i3, i4⟩ := heb_spec (hnd := hnd) hN.bpar_lt (A.nb j)
  exact ⟨_, hf, i1, fun h0 => i2.resolve_left h0, i3, i4⟩

end SvelteAsync.Full.Row08
