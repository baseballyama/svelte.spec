/-
  Annex D.9 (SvelteAsync), work package 08-async-07: which instances the blocks of a template select
  (async.expr.untaken-branch). `Sel` states it as a relation, from the outside in, and `mem_walk` proves that `walk`,
  which the machine runs, computes it. `walk_same`: a place is the place of one part of the template.
-/
import SvelteAsync.Pkg08Async07

namespace SvelteAsync.Full.Pkg08Async07

open SvelteReactivity (Sig)

variable {V : Type} [Inhabited V]

/-- `i` is an instance of a part of the template whose enclosing branches are all selected for the signal values `σ`: the
  condition of every enclosing `{#if}` block selects the branch that contains it, and every enclosing `{#each}` block has
  the item for which it is an instance, or no item if it is in the `{:else}` branch (async.expr.untaken-branch). -/
inductive Sel (A : App V) (σ : Sig → V) : T V → Ctx V → Inst V → Prop where
  | seqL {a b c i} : Sel A σ a (c.push .l) i → Sel A σ (.seq a b) c i
  | seqR {a b c i} : Sel A σ b (c.push .r) i → Sel A σ (.seq a b) c i
  | el {t c i} : Sel A σ t (c.push .inn) i → Sel A σ (.el t) c i
  | aexp {id p s c} : Sel A σ (.aexp id p s) c (c.inst .expr id p s)
  | ifT {p t e c i} : A.truthy (p.eval (env σ c.loc)) = true → Sel A σ t (c.push .tt) i → Sel A σ (.ifb p t e) c i
  | ifF {p t e c i} : A.truthy (p.eval (env σ c.loc)) = false → Sel A σ e (c.push .ff) i → Sel A σ (.ifb p t e) c i
  | item {p k t e c i} (n : Nat) (v : V) : (A.items (p.eval (env σ c.loc)))[n]? = some v →
      Sel A σ t (c.item k v n) i → Sel A σ (.each p k t e) c i
  | eachElse {p k t e c i} : A.items (p.eval (env σ c.loc)) = [] → Sel A σ e (c.push .els) i → Sel A σ (.each p k t e) c i
  | awb {id p s c} : Sel A σ (.awb id p s) c (c.inst .op id p s)
  | unit {t c} : Sel A σ (.bnd true t) c (c.inst .unit 0 (.pure default) false)
  | bnd {s t c i} : Sel A σ t (c.bnd s) i → Sel A σ (.bnd s t) c i
  | eff {id p c} : Sel A σ (.eff id p) c (c.inst .eff id p false)

/-- The machine creates exactly the instances whose enclosing branches are selected (async.expr.untaken-branch). -/
theorem mem_walk {A : App V} {σ : Sig → V} {t : T V} : ∀ {c : Ctx V} {i : Inst V}, i ∈ walk A σ t c ↔ Sel A σ t c i := by
  induction t with
  | nil => intro c i; simp only [walk, List.not_mem_nil, false_iff]; intro h; cases h
  | tag p => intro c i; simp only [walk, List.not_mem_nil, false_iff]; intro h; cases h
  | cnt => intro c i; simp only [walk, List.not_mem_nil, false_iff]; intro h; cases h
  | seq a b iha ihb =>
    intro c i
    simp only [walk, List.mem_append, iha, ihb]
    constructor
    · rintro (h | h)
      · exact .seqL h
      · exact .seqR h
    · intro h; cases h with
      | seqL h => exact .inl h
      | seqR h => exact .inr h
  | el t ih =>
    intro c i
    simp only [walk, ih]
    exact ⟨.el, fun h => by cases h; assumption⟩
  | aexp id p s =>
    intro c i
    simp only [walk, List.mem_singleton]
    exact ⟨fun h => h ▸ .aexp, fun h => by cases h; rfl⟩
  | awb id p s =>
    intro c i
    simp only [walk, List.mem_singleton]
    exact ⟨fun h => h ▸ .awb, fun h => by cases h; rfl⟩
  | eff id p =>
    intro c i
    simp only [walk, List.mem_singleton]
    exact ⟨fun h => h ▸ .eff, fun h => by cases h; rfl⟩
  | ifb p t e iht ihe =>
    intro c i
    simp only [walk]
    split
    · rename_i hc
      rw [iht]
      exact ⟨.ifT hc, fun h => by cases h with
        | ifT _ h => exact h
        | ifF hf _ => rw [hc] at hf; cases hf⟩
    · rename_i hc
      have hc := Bool.eq_false_iff.2 hc
      rw [ihe]
      exact ⟨.ifF hc, fun h => by cases h with
        | ifF _ h => exact h
        | ifT hf _ => rw [hc] at hf; cases hf⟩
  | each p k t e iht ihe =>
    intro c i
    simp only [walk]
    split
    · rename_i hc
      rw [ihe]
      exact ⟨.eachElse hc, fun h => by cases h with
        | eachElse _ h => exact h
        | item n v hv _ => rw [hc] at hv; simp at hv⟩
    · rename_i v0 vs hc
      simp only [List.mem_flatMap, iht]
      constructor
      · rintro ⟨⟨v, n⟩, hm, h⟩
        rw [List.mem_zipIdx_iff_getElem?] at hm
        exact .item n v (by rw [hc]; exact hm) h
      · intro h; cases h with
        | eachElse hf _ => rw [hc] at hf; cases hf
        | item n v hv h => exact ⟨(v, n), by rw [List.mem_zipIdx_iff_getElem?, ← hc]; exact hv, h⟩
  | bnd s t ih =>
    intro c i
    simp only [walk, List.mem_append, ih]
    constructor
    · rintro (h | h)
      · cases s
        · cases h
        · simp only [ite_true, List.mem_singleton] at h; exact h ▸ .unit
      · exact .bnd h
    · intro h; cases h with
      | unit => exact .inl (by simp)
      | bnd h => exact .inr h

/-- The place of an instance is inside the part of the template that has it. (sec-async-template-instantiation) -/
theorem sel_path {A : App V} {σ : Sig → V} {t : T V} {c : Ctx V} {i : Inst V} (h : Sel A σ t c i) :
    ∃ q, i.path = q ++ c.path := by
  have out : ∀ {p P : Path V} {s : Step V}, (∃ q, p = q ++ s :: P) → ∃ q, p = q ++ P :=
    fun {_ _ s} ⟨q, hq⟩ => ⟨q ++ [s], by rw [hq, List.append_assoc]; rfl⟩
  induction h with
  | aexp | awb | unit | eff => exact ⟨[], rfl⟩
  | seqL _ ih | seqR _ ih | el _ ih | ifT _ _ ih | ifF _ _ ih | eachElse _ _ ih | item _ _ _ _ ih | bnd _ ih =>
    exact out ih

omit [Inhabited V] in
/-- Two places inside different steps from the same place differ. (sec-async-template-instantiation) -/
theorem step_inj {q q' P : Path V} {s s' : Step V} (h : q ++ s :: P = q' ++ s' :: P) : s = s' := by
  have hl : (s :: P).length = (s' :: P).length := rfl
  exact (List.cons.inj (List.append_inj_right' h hl)).1

omit [Inhabited V] in
/-- A place is not inside itself. (sec-async-template-instantiation) -/
theorem self_ne {q P : Path V} {s : Step V} : P ≠ q ++ s :: P := by
  intro h
  have := congrArg List.length h
  simp only [List.length_append, List.length_cons] at this
  omega

/-- The two instances are the same part of the template: they differ at most in the items of the enclosing `{#each}`
  blocks. (sec-async-template-instantiation) -/
def Same (i j : Inst V) : Prop :=
  i.kind = j.kind ∧ i.id = j.id ∧ i.p = j.p ∧ i.sig = j.sig ∧ i.unit = j.unit ∧ i.nb = j.nb

/-- A place is the place of one part of the template, whatever the values of the signals, and of one instance for given
  values. (sec-async-template-instantiation) -/
theorem sel_same {A : App V} {σ σ' : Sig → V} {t : T V} : ∀ {c c' : Ctx V} {i j : Inst V},
    c.path = c'.path → c.unit = c'.unit → c.nb = c'.nb → Sel A σ t c i → Sel A σ' t c' j → i.path = j.path →
    Same i j ∧ (σ = σ' → c.loc = c'.loc → i = j) := by
  have clash : ∀ {t t' : T V} {c c' : Ctx V} {i j : Inst V} {s s' : Step V} {P : Path V}, c.path = s :: P → c'.path = s' :: P →
      Sel A σ t c i → Sel A σ' t' c' j → i.path = j.path → s = s' := by
    intro t t' c c' i j s s' P h1 h2 hi hj hp
    obtain ⟨q, hq⟩ := sel_path hi
    obtain ⟨q', hq'⟩ := sel_path hj
    rw [hq, hq', h1, h2] at hp
    exact step_inj hp
  have leaf : ∀ {c c' : Ctx V} (k : Kind) (id : Nat) (p : Prg V) (s : Bool), c.path = c'.path → c.unit = c'.unit → c.nb = c'.nb →
      Same (c.inst k id p s) (c'.inst k id p s) ∧ (σ = σ' → c.loc = c'.loc → c.inst k id p s = c'.inst k id p s) := by
    intro c c' k id p s h1 h2 h3
    refine ⟨⟨rfl, rfl, rfl, rfl, h2, h3⟩, fun _ h4 => ?_⟩
    simp only [Ctx.inst, h1, h2, h3, h4]
  induction t with
  | nil | tag _ | cnt => intro c c' i j _ _ _ hi; cases hi
  | aexp id p s | awb id p s | eff id p =>
    intro c c' i j h1 h2 h3 hi hj _
    cases hi; cases hj; exact leaf _ _ _ _ h1 h2 h3
  | el t ih =>
    intro c c' i j h1 h2 h3 hi hj hp
    cases hi with | el hi => cases hj with | el hj =>
    have := ih (c := c.push .inn) (c' := c'.push .inn) (by simp [Ctx.push, h1]) h2 h3 hi hj hp
    exact ⟨this.1, fun a b => this.2 a b⟩
  | seq a b iha ihb =>
    intro c c' i j h1 h2 h3 hi hj hp
    cases hi with
    | seqL hi => cases hj with
      | seqL hj =>
        have := iha (c := c.push .l) (c' := c'.push .l) (by simp [Ctx.push, h1]) h2 h3 hi hj hp
        exact ⟨this.1, fun a b => this.2 a b⟩
      | seqR hj => cases clash (s := .l) (s' := .r) rfl (by simp only [Ctx.push, h1]) hi hj hp
    | seqR hi => cases hj with
      | seqR hj =>
        have := ihb (c := c.push .r) (c' := c'.push .r) (by simp [Ctx.push, h1]) h2 h3 hi hj hp
        exact ⟨this.1, fun a b => this.2 a b⟩
      | seqL hj => cases clash (s := .r) (s' := .l) rfl (by simp only [Ctx.push, h1]) hi hj hp
  | ifb p t e iht ihe =>
    intro c c' i j h1 h2 h3 hi hj hp
    cases hi with
    | ifT _ hi => cases hj with
      | ifT _ hj =>
        have := iht (c := c.push .tt) (c' := c'.push .tt) (by simp [Ctx.push, h1]) h2 h3 hi hj hp
        exact ⟨this.1, fun a b => this.2 a b⟩
      | ifF _ hj => cases clash (s := .tt) (s' := .ff) rfl (by simp only [Ctx.push, h1]) hi hj hp
    | ifF _ hi => cases hj with
      | ifF _ hj =>
        have := ihe (c := c.push .ff) (c' := c'.push .ff) (by simp [Ctx.push, h1]) h2 h3 hi hj hp
        exact ⟨this.1, fun a b => this.2 a b⟩
      | ifT _ hj => cases clash (s := .ff) (s' := .tt) rfl (by simp only [Ctx.push, h1]) hi hj hp
  | each p k t e iht ihe =>
    intro c c' i j h1 h2 h3 hi hj hp
    cases hi with
    | eachElse _ hi => cases hj with
      | eachElse _ hj =>
        have := ihe (c := c.push .els) (c' := c'.push .els) (by simp [Ctx.push, h1]) h2 h3 hi hj hp
        exact ⟨this.1, fun a b => this.2 a b⟩
      | item n v _ hj =>
        have := clash (s := .els) (s' := if k then .item v else .idx n) rfl (by simp only [Ctx.item, h1]) hi hj hp
        cases k <;> cases this
    | item n v hv hi => cases hj with
      | eachElse _ hj =>
        have := clash (s := if k then .item v else .idx n) (s' := .els) rfl (by simp only [Ctx.push, h1]) hi hj hp
        cases k <;> cases this
      | item n' v' hv' hj =>
        have hs := clash (s := if k then .item v else .idx n) (s' := if k then .item v' else .idx n') rfl
          (by simp only [Ctx.item, h1]) hi hj hp
        have := iht (c := c.item k v n) (c' := c'.item k v' n') (by simp [Ctx.item, h1, hs]) h2 h3 hi hj hp
        refine ⟨this.1, fun hσ hl => this.2 hσ ?_⟩
        have hv0 : v = v' := by
          cases k with
          | true => exact Step.item.inj hs
          | false =>
            have hn : n = n' := Step.idx.inj hs
            rw [hσ, hl, hn, hv'] at hv
            exact (Option.some.inj hv).symm
        simp only [Ctx.item, hv0, hl]
  | bnd s t ih =>
    intro c c' i j h1 h2 h3 hi hj hp
    cases hi with
    | unit => cases hj with
      | unit => exact leaf _ _ _ _ h1 h2 h3
      | bnd hj =>
        obtain ⟨q, hq⟩ := sel_path hj
        rw [hq] at hp
        simp only [Ctx.inst, Ctx.bnd, h1] at hp
        exact absurd hp self_ne
    | bnd hi => cases hj with
      | unit =>
        obtain ⟨q, hq⟩ := sel_path hi
        rw [hq] at hp
        simp only [Ctx.inst, Ctx.bnd, ← h1] at hp
        exact absurd hp.symm self_ne
      | bnd hj =>
        have := ih (c := c.bnd s) (c' := c'.bnd s) (by simp [Ctx.bnd, h1]) (by simp [Ctx.bnd, h1, h2]) (by simp [Ctx.bnd, h1]) hi hj hp
        exact ⟨this.1, fun a b => this.2 a b⟩

/-- An instance of the component whose enclosing branches are selected for `σ` (async.expr.untaken-branch). -/
def Selected (A : App V) (σ : Sig → V) (i : Inst V) : Prop := Sel A σ A.tmpl Ctx.root i

theorem mem_insts {A : App V} {σ : Sig → V} {i : Inst V} : i ∈ insts A σ ↔ Selected A σ i := mem_walk

theorem mem_asyncs {A : App V} {σ : Sig → V} {i : Inst V} : i ∈ asyncs A σ ↔ Selected A σ i ∧ i.isAsync = true := by
  simp only [asyncs, List.mem_filter, mem_insts]

theorem mem_units {A : App V} {σ : Sig → V} {i : Inst V} : i ∈ units A σ ↔ Selected A σ i ∧ i.kind = .unit := by
  simp only [units, List.mem_filter, mem_insts, beq_iff_eq]

theorem mem_effects {A : App V} {σ : Sig → V} {i : Inst V} : i ∈ effects A σ ↔ Selected A σ i ∧ i.kind = .eff := by
  simp only [effects, List.mem_filter, mem_insts, beq_iff_eq]

/-- Two instances at the same place, for any two values of the signals, are the same part of the template.
  (sec-async-template-instantiation) -/
theorem selected_same {A : App V} {σ σ' : Sig → V} {i j : Inst V} (hi : Selected A σ i) (hj : Selected A σ' j)
    (h : i.path = j.path) : Same i j := (sel_same rfl rfl rfl hi hj h).1

theorem selected_eq {A : App V} {σ : Sig → V} {i j : Inst V} (hi : Selected A σ i) (hj : Selected A σ j)
    (h : i.path = j.path) : i = j := (sel_same rfl rfl rfl hi hj h).2 rfl rfl

/-- No instance has the place of the root boundary. (async.effect-pending.root) -/
theorem selected_ne_root {A : App V} {σ : Sig → V} {i : Inst V} (hi : Selected A σ i) : i.path ≠ [] := by
  obtain ⟨q, hq⟩ := sel_path hi
  rw [hq]; simp [Ctx.root]

/-- The nearest boundary with a `pending` snippet of an instance is the root or an instance itself, whose place comes
  before (sec-addpendingwork, step 4). -/
theorem sel_unit {A : App V} {σ : Sig → V} {t : T V} {c : Ctx V} {i : Inst V} (h : Sel A σ t c i) :
    i.unit = c.unit ∨ ∃ u, Sel A σ t c u ∧ u.kind = .unit ∧ u.path = i.unit := by
  induction h with
  | aexp | awb | unit | eff => exact .inl rfl
  | seqL _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .seqL h, h'⟩
  | seqR _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .seqR h, h'⟩
  | el _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .el h, h'⟩
  | ifT hc _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .ifT hc h, h'⟩
  | ifF hc _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .ifF hc h, h'⟩
  | item n v hv _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .item n v hv h, h'⟩
  | eachElse hc _ ih => exact ih.imp id fun ⟨u, h, h'⟩ => ⟨u, .eachElse hc h, h'⟩
  | @bnd s t c i _ ih =>
    rcases ih with h | ⟨u, h, h'⟩
    · cases s with
      | false => exact .inl h
      | true => exact .inr ⟨_, .unit, rfl, h.symm⟩
    · exact .inr ⟨u, .bnd h, h'⟩

theorem selected_unit {A : App V} {σ : Sig → V} {i : Inst V} (hi : Selected A σ i) :
    i.unit = [] ∨ ∃ u ∈ units A σ, u.path = i.unit := by
  rcases sel_unit hi with h | ⟨u, h, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨u, mem_units.2 ⟨h, h1⟩, h2⟩

end SvelteAsync.Full.Pkg08Async07
