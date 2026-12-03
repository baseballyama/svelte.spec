/-
  Annex D.12 (SvelteElements): a boundary that catches an error of the renderer removes its
  content, the nodes of its crossings among them, and then renders its `failed` snippet
  (sec-annex-d-elements-rext).

  `XProg.boundary body handler next` catches what `body` throws and runs `handler`; which calls
  the handler makes is left to the program. `svBoundary start body failed next` is the handler
  of sec-svelte-boundary with a renderer (renderer.construct.boundary): it removes, with the
  renderer, every node that the content created (the variables from `start`, which include the
  node of each crossing, renderer.cross.boundary: "the crossing is destroyed with the content of
  the boundary"), then renders `failed` with the error. The theorems prove that the content is
  detached before `failed` runs, on the reference store and for every renderer that satisfies
  the contract.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-rext).
-/
import SvelteElements.RendererExtStore

namespace SvelteElements.Ext

open SvelteElements

set_option linter.unusedSectionVars false

variable {V E : Type}

/-! ## Nodes are never deleted -/

section keep

theorem upd_keep {st : Store Nat V} {j n : Nat} (f : Rec Nat V → Rec Nat V) (h : st j ≠ none) :
    st.upd n f j ≠ none := by
  by_cases e : j = n
  · subst e; rw [upd_at]; cases hj : st j with
    | none => exact absurd hj h
    | some _ => simp
  · rw [upd_ne _ _ _ _ e]; exact h

theorem detach_keep {st : Store Nat V} {j c : Nat} (h : st j ≠ none) : st.detach c j ≠ none := by
  unfold Store.detach
  cases hc : st c with
  | none => exact h
  | some r =>
    obtain ⟨k, cs, p⟩ := r
    cases p with
    | none => exact h
    | some p => exact upd_keep _ (upd_keep _ h)

theorem insert_keep {st : Store Nat V} {j p c : Nat} {a : Option Nat} (h : st j ≠ none) :
    st.insert p c a j ≠ none := by
  unfold Store.insert
  exact upd_keep _ (upd_keep _ (detach_keep h))

theorem foldl_insert_keep {j p : Nat} {a : Option Nat} :
    ∀ (cs : List Nat) (st : Store Nat V), st j ≠ none →
      cs.foldl (fun t ch => t.insert p ch a) st j ≠ none
  | [], _, h => h
  | x :: xs, st, h => foldl_insert_keep xs (st.insert p x a) (insert_keep h)

theorem insertX_keep {st : Store Nat V} {j p c : Nat} {a : Option Nat} (h : st j ≠ none) :
    st.insertX p c a j ≠ none := by
  unfold Store.insertX
  cases hc : st c with
  | none => exact h
  | some r =>
    dsimp only
    cases hk : r.kind with
    | fragment => exact foldl_insert_keep _ _ h
    | _ => dsimp only; split; exact h; exact insert_keep h

theorem alloc_keep {st : Store Nat V} {j n : Nat} (k : Kind V) (h : j < n + 1)
    (hd : ∀ i < n, st i ≠ none) : st.alloc n k j ≠ none := by
  by_cases e : j = n
  · subst e; simp [Store.alloc]
  · rw [alloc_ne _ _ _ _ e]; exact hd j (by omega)

/-- **A run never deletes a node** (sec-renderer-objects: `remove` detaches a node, nothing
    deletes one; sec-annex-d-elements-rext): when every variable before `len` is a node, every
    variable before the number of variables at the end of a run is a node, and no variable is
    unbound. -/
theorem execRefX_dom : ∀ (p : XProg V E) (B : XRef V) (len : Nat) (τ : List (Out V E))
    (B' : XRef V) (len' : Nat) (e : Option E) (τ' : List (Out V E)),
    execRefX p B len τ = some (B', len', e, τ') → (∀ j < len, B.1 j ≠ none) →
    (∀ j < len', B'.1 j ≠ none) ∧ len ≤ len'
  | .done, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, -⟩ := h; exact ⟨hd, Nat.le_refl _⟩
  | .create k next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h
    obtain ⟨h1, h2⟩ := execRefX_dom next _ _ τ B' len' e τ' h (fun j hj => alloc_keep _ hj hd)
    exact ⟨h1, by omega⟩
  | .setText x t next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom next _ _ τ B' len' e τ' h (fun j hj => upd_keep _ (hd j hj))
    · cases h
  | .setAttribute x k v next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom next _ _ τ B' len' e τ' h (fun j hj => upd_keep _ (hd j hj))
    · cases h
  | .removeAttribute x k next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom next _ _ τ B' len' e τ' h (fun j hj => upd_keep _ (hd j hj))
    · cases h
  | .insert p x a next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom next _ _ τ B' len' e τ' h (fun j hj => insertX_keep (hd j hj))
    · cases h
  | .remove x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom next _ _ τ B' len' e τ' h (fun j hj => detach_keep (hd j hj))
    · cases h
  | .getNodeType x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
    · cases h
  | .getText x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
      · cases h
    · cases h
  | .getAttribute x k next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
      · cases h
    · cases h
  | .hasAttribute x k next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
      · cases h
    · cases h
  | .getFirstChild x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
      · cases h
    · cases h
  | .getLastChild x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
      · cases h
    · cases h
  | .getNextSibling x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
    · cases h
  | .getParent x next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · exact execRefX_dom _ _ _ τ B' len' e τ' h hd
    · cases h
  | .addListener x t c l next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom next _ _ _ B' len' e τ' h hd
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -, -⟩ := h; exact ⟨hd, Nat.le_refl _⟩
      · cases h
    · cases h
  | .removeListener x t c l next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom next _ _ _ B' len' e τ' h hd
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -, -⟩ := h; exact ⟨hd, Nat.le_refl _⟩
      · cases h
    · cases h
  | .connect pa a next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h; split at h
    · split at h
      · exact execRefX_dom _ _ _ _ B' len' e τ' h hd
      · obtain ⟨h1, h2⟩ := execRefX_dom _ _ _ _ B' len' e τ' h (fun j hj => alloc_keep _ hj hd)
        exact ⟨h1, by omega⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -, -⟩ := h; exact ⟨hd, Nat.le_refl _⟩
      · cases h
    · cases h
  | .raise e0, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, -⟩ := h; exact ⟨hd, Nat.le_refl _⟩
  | .boundary body hdl next, B, len, τ, B', len', e, τ', h, hd => by
    simp only [execRefX] at h
    split at h
    · rename_i B1 len1 τ1 hb
      obtain ⟨d1, l1⟩ := execRefX_dom body B len τ _ _ _ _ hb hd
      obtain ⟨d2, l2⟩ := execRefX_dom next _ _ _ B' len' e τ' h d1
      exact ⟨d2, by omega⟩
    · rename_i B1 len1 e1 τ1 hb
      obtain ⟨d1, l1⟩ := execRefX_dom body B len τ _ _ _ _ hb hd
      split at h
      · rename_i B2 len2 τ2 hh
        obtain ⟨d2, l2⟩ := execRefX_dom _ _ _ _ _ _ _ _ hh d1
        obtain ⟨d3, l3⟩ := execRefX_dom next _ _ _ B' len' e τ' h d2
        exact ⟨d3, by omega⟩
      · rename_i B2 len2 e2 τ2 hh
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -, -⟩ := h
        obtain ⟨d2, l2⟩ := execRefX_dom _ _ _ _ _ _ _ _ hh d1
        exact ⟨d2, by omega⟩
      · cases h
    · cases h

end keep

/-! ## Removing the content -/

/-- `remove` for each node of `js`, then `k` (sec-renderer-objects, sec-annex-d-elements-rext). -/
def removeVars (k : XProg V E) : List Nat → XProg V E
  | [] => k
  | j :: js => .remove j (removeVars k js)

/-- A `svelte:boundary` with a renderer (sec-svelte-boundary, renderer.construct.boundary,
    renderer.cross.boundary; sec-annex-d-elements-rext): its content `body` runs with `start`
    variables bound; when it throws, every node that the content created (the variables from
    `start` to the number bound when it threw, among them the node of each crossing) is removed,
    then the `failed` snippet renders with the error; then `next` runs. -/
def svBoundary (start : Nat) (body : XProg V E) (failed : E → XProg V E) (next : XProg V E) :
    XProg V E :=
  .boundary body (fun e len1 => removeVars (failed e) (List.range' start (len1 - start))) next

theorem remove_detached {st : Store Nat V} {x y : Nat} {r : Rec Nat V} (hx : st x = some r)
    (hp : r.parent = none ∨ x = y) : ∃ r', st.remove y x = some r' ∧ r'.parent = none := by
  unfold Store.remove Store.detach
  cases hc : st y with
  | none =>
    rcases hp with hp | rfl
    · exact ⟨r, hx, hp⟩
    · rw [hx] at hc; cases hc
  | some ry =>
    obtain ⟨k, cs, py⟩ := ry
    cases py with
    | none =>
      rcases hp with hp | rfl
      · exact ⟨r, hx, hp⟩
      · rw [hx] at hc; cases hc; exact ⟨_, hx, rfl⟩
    | some p =>
      dsimp only
      by_cases e : x = y
      · subst e
        rw [upd_at]
        cases h2 : (st.upd p fun r => { r with children := eraseN x r.children }) x with
        | none => exact absurd h2 (upd_keep _ (by rw [hx]; simp))
        | some r2 => exact ⟨_, rfl, rfl⟩
      · rw [upd_ne _ _ _ _ e]
        rcases hp with hp | hp
        · by_cases e2 : x = p
          · subst e2; rw [upd_at, hx]; exact ⟨_, rfl, hp⟩
          · rw [upd_ne _ _ _ _ e2]; exact ⟨r, hx, hp⟩
        · exact absurd hp e

/-- Removing the nodes `js` (sec-renderer-objects; sec-annex-d-elements-rext): when they are
    nodes, the run goes on with `k` from a store in which each of them is detached and every node
    is still a node. -/
theorem removeVars_spec (k : XProg V E) (lis : List (Reg Nat)) (len : Nat) (τ : List (Out V E)) :
    ∀ (js : List Nat) (st : Store Nat V), (∀ j ∈ js, st j ≠ none) →
    ∃ st', execRefX (removeVars k js) (st, lis) len τ = execRefX k (st', lis) len τ ∧
      (∀ j ∈ js, ∃ r, st' j = some r ∧ r.parent = none) ∧
      (∀ j, st j ≠ none → st' j ≠ none) ∧
      ∀ j r, st j = some r → r.parent = none → ∃ r', st' j = some r' ∧ r'.parent = none
  | [], st, _ => ⟨st, rfl, by simp, fun _ h => h, fun _ r h hp => ⟨r, h, hp⟩⟩
  | j :: js, st, hj => by
    have hjs := hj j (List.mem_cons_self ..)
    obtain ⟨rj, hrj⟩ : ∃ r, st j = some r := by
      cases h : st j with
      | none => exact absurd h hjs
      | some r => exact ⟨r, rfl⟩
    obtain ⟨st', e1, e2, e3, e4⟩ := removeVars_spec k lis len τ js (st.remove j)
      (fun i hi => detach_keep (hj i (List.mem_cons_of_mem _ hi)))
    refine ⟨st', ?_, ?_, fun i hi => e3 i (detach_keep hi), fun i r hi hp => ?_⟩
    · simp only [removeVars, execRefX, hasType_all hrj, ite_true]
      exact e1
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨r1, h1, p1⟩ := remove_detached (y := i) hrj (Or.inr rfl)
        exact e4 i r1 h1 p1
      · exact e2 i hi
    · obtain ⟨r1, h1, p1⟩ := remove_detached (y := j) hi (Or.inl hp)
      exact e4 i r1 h1 p1

/-- **A boundary that catches an error removes its content, then renders `failed`**
    (renderer.construct.boundary, renderer.cross.boundary, renderer.cross.connection-error;
    sec-annex-d-elements-rext): when the content of `svBoundary` throws `e` (for example because
    `embed` or `host` threw, or `renderer_cannot_cross`), the run of the boundary is the run of
    `failed e`, then of `next`, from a store in which every node that the content created is
    detached (the node of each crossing of the content among them: the crossing is destroyed with
    the content) and every variable is still a node. -/
theorem svBoundary_failed (start : Nat) (body : XProg V E) (failed : E → XProg V E)
    (next : XProg V E) (B : XRef V) (τ : List (Out V E)) (B1 : XRef V) (len1 : Nat) (e : E)
    (τ1 : List (Out V E)) (hd : ∀ j < start, B.1 j ≠ none)
    (hb : execRefX body B start τ = some (B1, len1, some e, τ1)) :
    ∃ st2, (∀ j, start ≤ j → j < len1 → ∃ r, st2 j = some r ∧ r.parent = none) ∧
      (∀ j < len1, st2 j ≠ none) ∧
      execRefX (svBoundary start body failed next) B start τ =
        match execRefX (failed e) (st2, B1.2) len1 τ1 with
        | some (B2, len2, none, τ2) => execRefX next B2 len2 τ2
        | some (B2, len2, some e2, τ2) => some (B2, len2, some e2, τ2)
        | none => none := by
  obtain ⟨d1, -⟩ := execRefX_dom body B start τ B1 len1 (some e) τ1 hb hd
  obtain ⟨st2, e1, e2, e3, -⟩ := removeVars_spec (failed e) B1.2 len1 τ1
    (List.range' start (len1 - start)) B1.1
    (fun j hj => d1 j (by have := List.mem_range'_1.mp hj; omega))
  refine ⟨st2, fun j h1 h2 => e2 j (List.mem_range'_1.mpr ⟨h1, by omega⟩),
    fun j hj => e3 j (d1 j hj), ?_⟩
  simp only [svBoundary, execRefX, hb]
  rw [show B1 = (B1.1, B1.2) from rfl, e1]
  rfl

section lift
variable {S N : Type} [DecidableEq N]

theorem removeVars_done_tr (R : XRenderer V S N E) (ko : S → N → Kind V) :
    ∀ (js : List Nat) (s : S) (env : List N),
      (execX R ko (removeVars .done js) s env).tr = [] ∧ (execX R ko (removeVars .done js) s env).env = env
  | [], s, env => ⟨rfl, rfl⟩
  | j :: js, s, env => by
    simp only [removeVars, execX]
    cases env[j]? with
    | none => exact ⟨rfl, rfl⟩
    | some n => exact removeVars_done_tr R ko js _ env

/-- **The content of a failed boundary is detached with any renderer** (renderer.construct.boundary,
    renderer.cross.boundary, renderer.interface.operations; sec-annex-d-elements-rext): for every
    renderer that satisfies the contract, in a state that corresponds to the reference when the
    content threw, the removal that `svBoundary` makes before `failed` detaches the node of every
    variable that the content created, and makes no call that may throw. -/
theorem svBoundary_removal_any (R : XRenderer V S N E) (L : XLawful R) (start : Nat) (s : S)
    (env : List N) (B1 : XRef V) (hs : L.inv s) (hc : XCorr env (L.abs s) (L.labs s) B1) :
    (execX R (koOf L) (removeVars .done (List.range' start (env.length - start))) s env).tr = [] ∧
      ∀ j, start ≤ j → j < env.length → ∃ n rA,
        env[j]? = some n ∧
        L.abs (execX R (koOf L) (removeVars .done (List.range' start (env.length - start))) s env).st n =
          some rA ∧ rA.parent = none := by
  obtain ⟨htr, henv⟩ := removeVars_done_tr R (koOf L) (List.range' start (env.length - start)) s env
  have hd : ∀ j < env.length, B1.1 j ≠ none := fun j hj => (hc.corr.dom j).mpr hj
  obtain ⟨st2, e1, e2, -, -⟩ := removeVars_spec (V := V) (E := E) .done B1.2 env.length []
    (List.range' start (env.length - start)) B1.1
    (fun j hj => hd j (by have := List.mem_range'_1.mp hj; omega))
  have hr : execRefX (removeVars .done (List.range' start (env.length - start))) B1 env.length
      ((execX R (koOf L) (removeVars .done (List.range' start (env.length - start))) s env).tr ++ []) =
        some ((st2, B1.2), env.length, none, []) := by
    rw [htr, List.append_nil, show B1 = (B1.1, B1.2) from rfl, e1]; rfl
  obtain ⟨-, -, -, h4, -⟩ := x_exec_corr R L _ s env B1 [] _ _ none [] hs hc hr
  refine ⟨htr, fun j h1 h2 => ?_⟩
  obtain ⟨r, hr', hp⟩ := e2 j (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  rw [henv] at h4
  exact corr_detached h4.corr hr' hp

end lift

end SvelteElements.Ext
