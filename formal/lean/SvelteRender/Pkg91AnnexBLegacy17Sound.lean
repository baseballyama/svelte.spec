/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-17: the flush of the implementation gives what an evaluation
  of every expression gives.

  * `Good`: how the values of the state cells at two flushes are related;
  * `bnd_keep`, `env_keep`, `ex_keep`: what has not changed has the same value: a derived that its equality, that of
    the mode of its component, takes as unchanged, and an expression that read nothing that changed;
  * `resolve_keep`, `partsOf_eq`: a node whose effects are not dirty is what it was;
  * `flush_same`: `cL` and `uL` give the same instances and the same state, or the same exception;
  * `runs_reach`: every state of the implementation is one that `Reach` has.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy17

namespace SvelteRender.Pkg91AnnexBLegacy17

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env Res eval lift envLook bndVal envCells bndCells)
open Pkg91AnnexBLegacy12

section
variable {V : Type} {O : Ops V} {E : Eqs V}

/-! ## Values that did not change -/

theorem safe_eq (hE : E.Lawful) {a b : V} (h : E.safe a b = true) : a = b := by
  unfold Eqs.safe at h
  split at h
  · rename_i hn; exact hE.nan a b hn h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact hE.prim a b h.1 h.2

/-- `σ0` are the values of the state cells at the last flush, and `σ1` present values: there may be new state
    cells, and those that were not written have the same value. -/
structure Good (σ0 σ1 : List V) (W : List Nat) : Prop where
  le : σ0.length ≤ σ1.length
  kept : ∀ c, c < σ0.length → c ∉ W → σ0[c]? = σ1[c]?

/-- New state cells change nothing. -/
theorem Good.append {σ0 σ1 : List V} {W : List Nat} (h : Good σ0 σ1 W) (vs : List V) :
    Good σ0 (σ1 ++ vs) W := by
  have hle := h.le
  refine ⟨by rw [List.length_append]; omega, fun c hc hw => ?_⟩
  rw [h.kept c hc hw, List.getElem?_append_left (by omega)]

mutual
theorem bndOk_append {σ0 σ1 : List V} (vs : List V) (hl : σ0.length ≤ σ1.length) (g : Bool) : ∀ b : Bnd V,
    (∀ c ∈ bndCells b, c < σ0.length) → bndOk O E σ0 σ1 g b → bndOk O E σ0 (σ1 ++ vs) g b
  | .cell _, _, _ => by simp only [bndOk]
  | .snip _, _, _ => by simp only [bndOk]
  | .thunk memo e env, hb, h => by
    simp only [bndOk] at h ⊢
    have hb' : ∀ c ∈ envCells env, c < σ0.length := by simpa [bndCells] using hb
    refine ⟨envOk_append vs hl env hb' h.1, fun h1 h2 h3 a b h0 hv => h.2 h1 h2 h3 a b h0 ?_⟩
    rw [← hv, Pkg10TemplateTags06.eval_congr O.toOps fun c hc => ?_]
    rw [List.getElem?_append_left (by have := hb' c hc; omega)]
theorem envOk_append {σ0 σ1 : List V} (vs : List V) (hl : σ0.length ≤ σ1.length) :
    ∀ env : List (String × Bnd V), (∀ c ∈ envCells env, c < σ0.length) → envOk O E σ0 σ1 env →
    envOk O E σ0 (σ1 ++ vs) env
  | [], _, _ => by simp only [envOk]
  | (y, b) :: env, hb, h => by
    simp only [envOk] at h ⊢
    exact ⟨bndOk_append vs hl _ b (fun c hc => hb c (by simp [envCells, hc])) h.1,
      envOk_append vs hl env (fun c hc => hb c (by simp [envCells, hc])) h.2⟩
end

theorem rd_keep {α : Type} {ρ0 ρ1 : String → Res V V} {ch : String → Bool}
    (h : ∀ x, ch x = false → (ρ0 x).2 = (ρ1 x).2) : ∀ e : Rd V α, rdCh ρ0 ch e = false →
    (e.run ρ0).2 = (e.run ρ1).2
  | .ret _, _ => rfl
  | .err _, _ => rfl
  | .read x k, he => by
    simp only [rdCh, Bool.or_eq_false_iff] at he
    have h1 := h x he.1
    have h2 := he.2
    simp only [Rd.run]
    rcases e0 : ρ0 x with ⟨t, v | v⟩ <;> rcases e1 : ρ1 x with ⟨t', w | w⟩ <;> rw [e0, e1] at h1 <;> cases h1
    · rfl
    · rw [e0] at h2; exact rd_keep h (k v) h2

variable {σ0 σ1 : List V} {W : List Nat}

mutual
/-- A binding that has not changed has the same value. -/
theorem bnd_keep (hE : E.Lawful) (hG : Good σ0 σ1 W) (g : Bool) : ∀ b : Bnd V,
    (∀ c ∈ bndCells b, c < σ0.length) → bndOk O E σ0 σ1 g b → bndCh O E σ0 σ1 W g b = false →
    (bndVal O.toOps σ0 b).2 = (bndVal O.toOps σ1 b).2
  | .cell n, hb, _, h => by
    simp only [bndCh, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.contains_eq_mem] at h
    simp only [bndVal, hG.kept n (hb n (by simp [bndCells])) h.1]
  | .snip _, _, _, _ => rfl
  | .thunk memo e env, hb, hi, h => by
    simp only [bndOk] at hi
    have two : ∀ σ, (bndVal O.toOps σ (.thunk memo e env)).2 = (eval O.toOps σ env e).2 := fun σ => by
      simp only [bndVal, eval]; split <;> rfl
    rw [two, two]
    have hb' : ∀ c ∈ envCells env, c < σ0.length := by simpa [bndCells] using hb
    simp only [bndCh, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact rd_keep (env_keep hE hG env hb' hi.1) e h
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      have h2 := h.2
      unfold differs at h2
      split at h2
      · rename_i a b e0 e1
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h2
        rw [e0, e1]
        congr 1
        cases hr : runesScope env with
        | true =>
          rw [hr] at h2
          exact hi.2 h.1.1 h.1.2 hr a b e0 e1 (by simpa [Eqs.equals] using h2.1) h2.2
        | false => rw [hr] at h2; exact safe_eq hE (by simpa [Eqs.equals] using h2.1)
      · cases h2
/-- A name that has not changed has the same value. -/
theorem env_keep (hE : E.Lawful) (hG : Good σ0 σ1 W) : ∀ env : List (String × Bnd V),
    (∀ c ∈ envCells env, c < σ0.length) → envOk O E σ0 σ1 env → ∀ x, envCh O E σ0 σ1 W env x = false →
    (envLook O.toOps σ0 env x).2 = (envLook O.toOps σ1 env x).2
  | [], _, _, _, _ => rfl
  | (y, b) :: env, hb, hi, x, h => by
    simp only [envOk] at hi
    simp only [envCh] at h
    simp only [envLook]
    split
    · rename_i hy
      rw [ite_eq_left hy] at h
      exact bnd_keep hE hG _ b (fun c hc => hb c (by simp [envCells, hc])) hi.1 h
    · rename_i hy
      rw [ite_eq_right hy] at h
      exact env_keep hE hG env (fun c hc => hb c (by simp [envCells, hc])) hi.2 x h
end

/-- An expression that read nothing that has changed has the same value, or throws the same exception. -/
theorem ex_keep (hE : E.Lawful) (hG : Good σ0 σ1 W) {α : Type} {env : Env V} {e : Rd V α}
    (hb : ∀ c ∈ envCells env, c < σ0.length) (hi : envOk O E σ0 σ1 env) (h : exCh O E σ0 σ1 W env e = false) :
    (eval O.toOps σ0 env e).2 = (eval O.toOps σ1 env e).2 := rd_keep (env_keep hE hG env hb hi) e h

theorem lift_two {α : Type} {r r' : Res V α} (h : r.2 = r'.2) : lift r = lift r' := by
  unfold lift; rw [h]

theorem attrs_keep (hE : E.Lawful) (hG : Good σ0 σ1 W) {env : Env V}
    (hb : ∀ c ∈ envCells env, c < σ0.length) (hi : envOk O E σ0 σ1 env) : ∀ attrs : List (Attr V),
    attrs.any (attrCh O E σ0 σ1 W env) = false → evAttrs O σ0 env attrs = evAttrs O σ1 env attrs
  | [], _ => rfl
  | .named n v :: r, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, attrCh] at h
    simp only [evAttrs]
    rw [lift_two (ex_keep hE hG hb hi h.1), attrs_keep hE hG hb hi r h.2]
  | .spread _ :: _, _ => rfl

variable {P : List (Comp V)}

/-- A node whose effects are not dirty consists of what it consisted of at the last flush. -/
theorem resolve_keep (hE : E.Lawful) (hG : Good σ0 σ1 W) {own : Own} {sc : Sc V} {nd : Nd V}
    (hb : ∀ c ∈ scCells sc, c < σ0.length) (hi : envOk O E σ0 σ1 (vals sc.env))
    (he : ∀ tag attrs lets acts kids, nd = .el tag attrs lets acts kids →
      envOk O E σ0 σ1 (vals (sc.enter O lets).env)) (h : nodeCh O E σ0 σ1 W sc nd = false) :
    resolve O P σ0 own sc nd = resolve O P σ1 own sc nd := by
  have h0 : ∀ c ∈ envCells (vals sc.env), c < σ0.length := fun c hc =>
    hb c (List.mem_append_left _ (vals_cells hc))
  cases nd with
  | el tag attrs lets acts kids =>
    simp only [nodeCh] at h
    simp only [resolve]
    rw [attrs_keep hE hG (fun c hc => hb c (enter_cells O (List.mem_append_left _ (vals_cells hc))))
      (he _ _ _ _ _ rfl) _ h]
  | expr e | ifb e _ _ | each e _ _ =>
    simp only [nodeCh] at h
    simp only [resolve]
    rw [lift_two (ex_keep hE hG h0 hi h)]
  | render x opt args =>
    simp only [nodeCh] at h
    simp only [resolve]
    split
    · rfl
    · rfl
    · rename_i h1 h2
      split at h
      · rename_i e; exact absurd e (h1 _ _ _ _)
      · rename_i e; exact absurd e h2
      · rw [lift_two (ex_keep hE hG h0 hi h)]
  | _ => rfl

/-- The fragments below a node, without an evaluation. -/
theorem partsOf_eq {σ : List V} {own : Own} {sc : Sc V} {nd : Nd V} {hd : Hd V}
    {parts : List (Sc V × List (Nd V))} (h : resolve O P σ own sc nd = .ok (hd, parts)) :
    partsOf O P own sc hd parts.length nd = parts := by
  cases nd with
  | text s | snippet _ _ _ | frag _ _ _ => simp only [resolve] at h; cases h; rfl
  | expr e =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h; rfl
  | el tag attrs lets acts kids =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h; rfl
  | ifb t a b =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    simp only [partsOf, Hd.key]; cases O.truthy v <;> simp
  | each coll ctx body =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    simp only [partsOf, List.length_map, List.length_range]
  | comp k attrs lets kids =>
    simp only [resolve] at h
    simp only [partsOf]
    split at h
    · rename_i e; rw [e]
      split at h <;> cases h; rfl
    · cases h
  | slot attrs lets kids =>
    simp only [resolve] at h
    simp only [partsOf]
    split at h <;> cases h <;> rename_i e <;> rw [e]
  | render x opt args =>
    simp only [resolve] at h
    simp only [partsOf]
    split at h
    · rename_i e; cases h; rw [e]
    · cases h
    · rename_i h1 h2
      obtain ⟨v, -, h⟩ := E.bind_ok h
      split at h
      · cases E.pure_ok h
        split
        · rename_i e; exact absurd e (h1 _ _ _ _)
        · rfl
      · cases h

/-! ## The flush -/

theorem bind_same {α β : Type} {m : R V α} {f g : α → R V β} (h : ∀ a, m = .ok a → f a = g a) :
    (m >>= f) = (m >>= g) := by
  cases m with
  | error e => rfl
  | ok a => exact h a rfl

/-- The instances at the positions of `ps` show the values `σ` of the state cells. -/
def ShownAt (O : Ops V) (P : List (Comp V)) (σ : List V) (ps : List (Sc V × List (Nd V))) (xs : List (In V)) :
    Prop := ∀ (j : Nat) (p : Sc V × List (Nd V)) (ks : List (In V)), ps[j]? = some p → xs[j]? = some (.fr ks) →
  shL O P σ p.1 p.2 ks

theorem shPs_at {σ : List V} : ∀ {ps : List (Sc V × List (Nd V))} {xs : List (In V)},
    shPs O P σ ps xs → ShownAt O P σ ps xs
  | [], _, _ => fun _ _ _ h => by simp at h
  | _ :: _, [], _ => fun _ _ _ _ h => by simp at h
  | _ :: _, .node _ _ _ _ :: _, h => by simp only [shPs] at h
  | (sc, ns) :: ps, .fr ks :: xs, h => by
    simp only [shPs] at h
    intro j p ks' h1 h2
    cases j with
    | zero => simp at h1 h2; subst h1; subst h2; exact h.1
    | succ j => simp at h1 h2; exact shPs_at h.2 j p ks' h1 h2

/-- In the instances `xs` of the fragment `ns` in the scope `sc`, no scope has a derived with an object that was
    mutated in place (`Intact`, for any fragment). -/
def Ok (O : Ops V) (P : List (Comp V)) (E : Eqs V) (σ0 σ1 : List V) (sc : Sc V) (ns : List (Nd V))
    (xs : List (In V)) : Prop :=
  ∀ (path : List (Nat × Nat)) (sc' : Sc V) (ns' : List (Nd V)) (ys : List (In V)),
    At O P σ0 anywhere path sc ns xs sc' ns' ys → envOk O E σ0 σ1 (vals sc'.env)

theorem Ok.sub {sc : Sc V} {ns ns' : List (Nd V)} {xs xs' : List (In V)} (h : Ok O P E σ0 σ1 sc ns xs)
    (hs : ∀ (i : Nat) (nd : Nd V) (x : In V), ns'[i]? = some nd → xs'[i]? = some x →
      ∃ j : Nat, ns[j]? = some nd ∧ xs[j]? = some x) : Ok O P E σ0 σ1 sc ns' xs' := by
  intro path sc' ns1 ys ha
  cases ha with
  | here => exact h _ _ _ _ .here
  | step h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨j, e1, e2⟩ := hs _ _ _ h1 h2
    exact h _ _ _ _ (.step e1 e2 h3 h4 h5 h6 h7)

theorem Ok.head {sc : Sc V} {nd : Nd V} {ns : List (Nd V)} {x : In V} {xs : List (In V)}
    (h : Ok O P E σ0 σ1 sc (nd :: ns) (x :: xs)) : Ok O P E σ0 σ1 sc [nd] [x] :=
  h.sub fun i nd' x' h1 h2 => by
    cases i with
    | zero => exact ⟨0, by simpa using h1, by simpa using h2⟩
    | succ i => simp at h1

theorem Ok.tail {sc : Sc V} {nd : Nd V} {ns : List (Nd V)} {x : In V} {xs : List (In V)}
    (h : Ok O P E σ0 σ1 sc (nd :: ns) (x :: xs)) : Ok O P E σ0 σ1 sc ns xs :=
  h.sub fun i nd' x' h1 h2 => ⟨i + 1, by simpa using h1, by simpa using h2⟩

theorem Ok.part {sc : Sc V} {nd : Nd V} {id : Nat} {hd : Hd V} {own : Own} {ps ks : List (In V)}
    {parts : List (Sc V × List (Nd V))} {j : Nat} {p : Sc V × List (Nd V)}
    (h : Ok O P E σ0 σ1 sc [nd] [.node id hd own ps]) (hr : resolve O P σ0 own sc nd = .ok (hd, parts))
    (h1 : parts[j]? = some p) (h2 : ps[j]? = some (.fr ks)) : Ok O P E σ0 σ1 p.1 p.2 ks :=
  fun _ _ _ _ ha => h _ _ _ _ (.step (i := 0) rfl rfl hr h1 h2 rfl ha)

/-- The state cells `σ` during a flush that started with the values `σ1`. -/
structure Now (σ0 σ1 σ : List V) (W : List Nat) : Prop where
  good : Good σ0 σ W
  more : ∃ vs, σ = σ1 ++ vs
  le : σ0.length ≤ σ1.length

theorem Now.append {σ0 σ1 σ : List V} {W : List Nat} (h : Now σ0 σ1 σ W) (vs : List V) :
    Now σ0 σ1 (σ ++ vs) W := by
  obtain ⟨us, e⟩ := h.more
  exact ⟨h.good.append vs, ⟨us ++ vs, by rw [e, List.append_assoc]⟩, h.le⟩

theorem Now.ok {σ0 σ1 σ : List V} {W : List Nat} (h : Now σ0 σ1 σ W) {env : Env V}
    (hb : ∀ c ∈ envCells env, c < σ0.length) (hi : envOk O E σ0 σ1 env) : envOk O E σ0 σ env := by
  obtain ⟨us, rfl⟩ := h.more
  exact envOk_append us h.le env hb hi

/-- **The flush of the implementation.** Instances show the values of the last flush, the state cells that are not
    in `W` were not changed, and no object was mutated in place: then the flush that runs only the effects whose
    dependencies have changed (and any others, `again`) gives the same instances and the same state as one that
    evaluates every expression, or throws the same exception; whatever the modes of the components are. -/
theorem flush_same (hE : E.Lawful) (again : Nat → Bool) (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (xs : List (In V)) (st : St V), Now σ0 σ1 st.cells W →
      (∀ c ∈ scCells sc, c < σ0.length) → (∀ c ∈ ownedL xs, c < σ0.length) → shL O P σ0 sc ns xs →
      Ok O P E σ0 σ1 sc ns xs → cL O P E σ0 W again n sc ns xs st = uL O P n sc ns xs st) ∧
    (∀ (sc : Sc V) (nd : Nd V) (x : In V) (st : St V), Now σ0 σ1 st.cells W →
      (∀ c ∈ scCells sc, c < σ0.length) → (∀ c ∈ owned x, c < σ0.length) → shN O P σ0 sc nd x →
      Ok O P E σ0 σ1 sc [nd] [x] → cN O P E σ0 W again n sc nd x st = uN O P n sc nd x st) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (xs : List (In V)) (st : St V), Now σ0 σ1 st.cells W →
      (∀ p ∈ ps, ∀ c ∈ scCells p.1, c < σ0.length) → (∀ c ∈ ownedL xs, c < σ0.length) → ShownAt O P σ0 ps xs →
      (∀ (j : Nat) (p : Sc V × List (Nd V)) (ks : List (In V)), ps[j]? = some p → xs[j]? = some (.fr ks) →
        Ok O P E σ0 σ1 p.1 p.2 ks) → cPs O P E σ0 W again n ps xs st = uPs O P n ps xs st) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [cL, cN, cPs, uL, uN, uPs]
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns xs st hG hb ho hs hi => ?_, fun sc nd x st hG hb ho hs hi => ?_,
      fun ps xs st hG hb ho hs hi => ?_⟩
    · cases ns with
      | nil => cases xs with
        | nil => simp only [cL, uL]
        | cons x xs => simp only [cL, uL]
      | cons nd ns => cases xs with
        | nil => simp only [cL, uL]
        | cons x xs =>
          simp only [shL] at hs
          simp only [ownedL] at ho
          have o1 := fun c hc => ho c (List.mem_append_left _ hc)
          simp only [cL, uL]
          rw [i2 sc nd x st hG hb o1 hs.1 hi.head]
          refine bind_same fun a ha => ?_
          have hle := hG.good.le
          obtain ⟨vs, hw⟩ := ((flush_spec n).2.1 _ _ _ _ _ _ (fun c hc => Nat.lt_of_lt_of_le (hb c hc) hle)
            (fun c hc => Nat.lt_of_lt_of_le (o1 c hc) hle) ⟨σ0, hs.1⟩ ha).2.cells
          have hG' : Now σ0 σ1 a.2.cells W := by rw [hw]; exact hG.append vs
          simp only [i1 sc ns xs a.2 hG' hb (fun c hc => ho c (List.mem_append_right _ hc)) hs.2 hi.tail]
    · cases x with
      | fr ks => simp only [cN, uN]
      | node id hd own ps =>
        simp only [shN] at hs
        obtain ⟨⟨parts0, s1, s2⟩, -⟩ := hs
        have ip : ∀ (j : Nat) (p : Sc V × List (Nd V)) (ks : List (In V)), parts0[j]? = some p →
            ps[j]? = some (.fr ks) → Ok O P E σ0 σ1 p.1 p.2 ks := fun j p ks h1 h2 => hi.part s1 h1 h2
        simp only [owned] at ho
        have o2 := fun c hc => ho c (List.mem_append_right _ hc)
        have hlen := shPs_length s2
        simp only [cN, uN]
        split
        · refine bind_same fun a ha => ?_
          obtain ⟨hd', parts⟩ := a
          by_cases hk : hd'.key = hd.key
          · simp only [hk, ↓reduceIte]
            have al : ∀ (j : Nat) (p : Sc V × List (Nd V)) (ks : List (In V)), parts[j]? = some p →
                ps[j]? = some (.fr ks) → parts0[j]? = some p := fun j p ks e1 e2 => ?_
            · rw [i3 parts ps st hG (fun p hp c hc => (resolve_cells ha p hp c hc).elim (hb c)
                fun h => ho c (List.mem_append_left _ h)) o2
                (fun j p ks e1 e2 => shPs_at s2 j p ks (al j p ks e1 e2) e2)
                (fun j p ks e1 e2 => ip j p ks (al j p ks e1 e2) e2)]
            have hl : ∃ p0, parts0[j]? = some p0 := by
              rw [List.getElem?_eq_some_iff] at e2
              exact ⟨_, List.getElem?_eq_getElem (hlen ▸ e2.1)⟩
            obtain ⟨p0, e0⟩ := hl
            rw [← parts_stable s1 ha hk j p0 p e0 e1]
            exact e0
          · simp only [hk, ↓reduceIte]
        · rename_i hc
          have hc : nodeCh O E σ0 st.cells W sc nd = false := by
            cases h : nodeCh O E σ0 st.cells W sc nd with
            | false => rfl
            | true => exact absurd (by simp [h]) hc
          have hk0 : envOk O E σ0 st.cells (vals sc.env) :=
            hG.ok (fun c hc => hb c (List.mem_append_left _ (vals_cells hc))) (hi _ _ _ _ .here)
          have hk1 : ∀ tag attrs lets acts kids, nd = .el tag attrs lets acts kids →
              envOk O E σ0 st.cells (vals (sc.enter O lets).env) := by
            rintro tag attrs lets acts kids rfl
            refine hG.ok (fun c hc => hb c (enter_cells O (List.mem_append_left _ (vals_cells hc)))) ?_
            have s1' := s1
            simp only [resolve] at s1'
            obtain ⟨as, -, s1'⟩ := SvelteRender.E.bind_ok s1'
            cases SvelteRender.E.pure_ok s1'
            obtain ⟨ks, rfl, -⟩ := one_part s2
            exact ip 0 _ ks rfl rfl _ _ _ _ .here
          rw [← resolve_keep hE hG.good hb hk0 hk1 hc, s1, hlen, partsOf_eq s1,
            i3 parts0 ps st hG (fun p hp c hc => (resolve_cells s1 p hp c hc).elim (hb c)
              fun h => ho c (List.mem_append_left _ h)) o2 (shPs_at s2) ip]
          simp only [bind, Except.bind, ↓reduceIte]
    · cases ps with
      | nil => simp only [cPs, uPs]
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        cases xs with
        | nil => simp only [cPs, uPs]
        | cons x xs => cases x with
          | node _ _ _ _ => simp only [cPs, uPs]
          | fr ks =>
            simp only [ownedL, owned] at ho
            have o1 := fun c hc => ho c (List.mem_append_left _ hc)
            have s1 : shL O P σ0 sc ns ks := hs 0 _ _ rfl rfl
            have b1 := hb _ (.head _)
            simp only [cPs, uPs]
            rw [i1 sc ns ks st hG b1 o1 s1 (hi 0 _ _ rfl rfl)]
            refine bind_same fun a ha => ?_
            have hle := hG.good.le
            obtain ⟨vs, hw⟩ := ((flush_spec n).1 _ _ _ _ _ _ (fun c hc => Nat.lt_of_lt_of_le (b1 c hc) hle)
              (fun c hc => Nat.lt_of_lt_of_le (o1 c hc) hle) ⟨σ0, s1⟩ ha).2.cells
            have hG' : Now σ0 σ1 a.2.cells W := by rw [hw]; exact hG.append vs
            simp only [i3 ps xs a.2 hG' (fun p hp => hb p (.tail _ hp))
              (fun c hc => ho c (List.mem_append_right _ hc))
              (fun j p ks e1 e2 => hs (j + 1) p ks (by simpa using e1) (by simpa using e2))
              (fun j p ks e1 e2 => hi (j + 1) p ks (by simpa using e1) (by simpa using e2))]

/-! ## Reachable states -/

variable {attrs : List (Attr V)} {xs xs' : List (In V)} {st st' : St V}

/-- Assignments: what is not in `written` has the same value. -/
theorem good_write (hE : E.Lawful) (st : St V) (ws : List (Nat × V)) :
    Good st.cells (st.write ws).cells (written E st.cells (st.write ws).cells ws) := by
  refine ⟨by rw [write_length]; exact Nat.le_refl _, fun c hc hw => ?_⟩
  by_cases hm : c ∈ ws.map (·.1)
  · simp only [written, List.mem_filter, hm, true_and] at hw
    split at hw
    · rename_i a b e0 e1
      have hs : E.safe a b = true := by simpa using hw
      rw [e0, e1, safe_eq hE hs]
    · simp at hw
  · exact (write_other st ws hm).symm

/-- One step of the implementation, from a reachable state: the result is that of evaluating everything again. -/
theorem step_same (hE : E.Lawful) (hr : Reach O P attrs xs st) (ws : List (Nat × V)) (again : Nat → Bool)
    (h : Intact O P E attrs xs st.cells (st.write ws).cells) (n : Nat) :
    step O P E n again Sc.top (root attrs) xs st ws = uL O P n Sc.top (root attrs) xs (st.write ws) :=
  (flush_same hE again n).1 _ _ _ _ ⟨good_write hE st ws, ⟨[], by simp⟩, by rw [write_length]; exact Nat.le_refl _⟩ (by simp [top_cells])
    (reach_good hr).2 (reach_good hr).1 h

/-- Every state that the implementation reaches is one of the model without signals. -/
theorem runs_reach (hE : E.Lawful) (h : Runs O P E attrs xs st) : Reach O P attrs xs st := by
  induction h with
  | mount h => exact .mount h
  | flush ws again _ hi h ih => rw [step_same hE ih ws again hi] at h; exact .flush ws ih h

end

end SvelteRender.Pkg91AnnexBLegacy17
