/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: what the instances of a run show.

  `shL O P σ sc ns xs`: the instances `xs` are those of the nodes `ns` in the scope `sc` when the state
  cells have the values `σ`: each has the head and the fragments that `resolve` gives now.

  * `sh_congr`: this depends only on the state cells that are visible in the scope or owned;
  * `mount_spec`: an instantiation gives such instances, with new identities and new state cells;
  * `flush_spec`: so does a flush, whatever the state cells were before;
  * `idle`: a flush of instances that already show the present values changes nothing;
  * `reach_shows`: so every reachable state shows the present values, and identities and state cells are
    not shared.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy11

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells bndCells)

/-! ## Visible state cells -/

section cells
variable {V : Type}

/-- The state cells that the slot props of a scope can read. -/
def spCells : Option (List (Attr V) × Env V) → List Nat
  | none => []
  | some (_, env) => envCells env

/-- The state cells that received content can read. -/
def upCells : Up V → List Nat
  | .none => []
  | .some _ _ env up => envCells env ++ upCells up

/-- The state cells that are visible in a scope: through its bindings, its slot props, or the content that
    its component instance has received. -/
def scCells (sc : Sc V) : List Nat := envCells sc.env ++ (spCells sc.sp ++ upCells sc.up)

variable (O : Ops V)

theorem bindLets_cells {sp : Option (List (Attr V) × Env V)} {c : Nat} : ∀ {lets : List Let},
    c ∈ envCells (bindLets O sp lets) → c ∈ spCells sp
  | [], h => by simp [bindLets, envCells] at h
  | (p, x) :: r, h => by
    simp only [bindLets, List.map_cons, envCells, List.mem_append] at h
    rcases h with h | h
    · cases sp with
      | none => simp [bndCells, envCells] at h
      | some s => simpa [bndCells, spCells] using h
    · exact bindLets_cells (lets := r) h

theorem enter_cells {sc : Sc V} {lets : List Let} {c : Nat} (h : c ∈ scCells (sc.enter O lets)) :
    c ∈ scCells sc := by
  simp only [Sc.enter, scCells, spCells, Pkg10TemplateTags06.envCells_append, List.mem_append,
    List.not_mem_nil, false_or] at h ⊢
  rcases h with (h | h) | h
  · exact .inr (.inl (bindLets_cells O h))
  · exact .inl h
  · exact .inr (.inr h)

theorem item_cells {sc : Sc V} {coll : Rd V V} {ctx : String} {i c : Nat}
    (h : c ∈ scCells (itemSc O sc coll ctx i)) : c ∈ scCells sc := by
  simp only [itemSc, scCells, spCells, envCells, bndCells, List.mem_append, List.not_mem_nil, false_or,
    or_self] at h ⊢
  exact h.imp id .inr

theorem propEnv_cells {attrs : List (Attr V)} {env : Env V} {c : Nat} : ∀ {ps : List String},
    c ∈ envCells (propEnv O ps attrs env) → c ∈ envCells env
  | [], h => by simp [propEnv, envCells] at h
  | p :: ps, h => by
    simp only [propEnv, List.map_cons, envCells, bndCells, List.mem_append] at h
    exact h.elim id (propEnv_cells (ps := ps))

theorem stateEnv_cells {c : Nat} : ∀ {l : List (String × Rd V V)} {own : List Nat} {env : Env V},
    c ∈ envCells (stateEnv env l own) → c ∈ envCells env ∨ c ∈ own
  | [], _, _, h => by simp only [stateEnv] at h; exact .inl h
  | _ :: _, [], _, h => by simp only [stateEnv] at h; exact .inl h
  | (x, e) :: r, d :: cs, env, h => by
    simp only [stateEnv] at h
    rcases stateEnv_cells h with h | h
    · simp only [envCells, bndCells, List.cons_append, List.nil_append, List.mem_cons] at h
      exact h.elim (fun h => .inr (h ▸ .head _)) .inl
    · exact .inr (.tail _ h)

theorem compSc_cells {sc : Sc V} {attrs : List (Attr V)} {lets : List Let} {c : Nat}
    (h : c ∈ envCells (compSc O sc attrs lets).1.env) : c ∈ scCells sc := by
  unfold compSc at h
  split at h
  · exact enter_cells O (List.mem_append_left _ h)
  · exact enter_cells O (List.mem_append_left _ h)

theorem child_cells {C : Comp V} {own : List Nat} {sc : Sc V} {attrs : List (Attr V)} {lets : List Let}
    {kids : List (Nd V)} {c : Nat} (h : c ∈ scCells (childSc O C own sc attrs lets kids)) :
    c ∈ scCells sc ∨ c ∈ own := by
  simp only [childSc, scCells, spCells, upCells, List.mem_append, List.not_mem_nil, false_or] at h
  rcases h with h | h | h
  · exact (stateEnv_cells h).imp (fun h => compSc_cells O (propEnv_cells O h)) id
  · exact .inl (compSc_cells O h)
  · exact .inl (by simp [scCells, h])

/-- What the slot map gives for a slot: the content of the slot among the children, with the bindings of the
    parent and what the parent has received. -/
theorem fill_some {n : String} {up : Up V} {l : List Let} {ns : List (Nd V)} {env : Env V} {up' : Up V}
    (h : up.fill n = some (l, ns, env, up')) : ∃ lets kids, up = .some lets kids env up' ∧
      l = (if n = "default" then lets else []) ∧ ns = content n kids ∧ present n kids = true := by
  cases up with
  | none => simp [Up.fill] at h
  | some lets kids e u =>
    simp only [Up.fill] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl, by assumption⟩
    · cases h

theorem content_cells {sc : Sc V} {n : String} {l lets : List Let} {ns : List (Nd V)} {env : Env V}
    {up : Up V} {attrs : List (Attr V)} {c : Nat} (hf : sc.up.fill n = some (l, ns, env, up))
    (h : c ∈ scCells (contentSc O l env up attrs (sc.enter O lets).env)) : c ∈ scCells sc := by
  obtain ⟨lets', kids, hu, -⟩ := fill_some hf
  have he : ∀ c ∈ envCells (sc.enter O lets).env, c ∈ scCells sc := fun c h =>
    enter_cells O (List.mem_append_left _ h)
  simp only [contentSc, scCells, spCells, Pkg10TemplateTags06.envCells_append, List.mem_append] at h
  rcases h with (h | h) | h | h
  · exact he c (bindLets_cells O h)
  · simp [scCells, hu, upCells, h]
  · exact he c h
  · simp [scCells, hu, upCells, h]

end cells

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-- `σ` and `σ'` agree on the state cells `l`. -/
def Agree (σ σ' : List V) (l : List Nat) : Prop := ∀ c ∈ l, σ[c]? = σ'[c]?

variable {O} {P}

theorem Agree.mono {σ σ' : List V} {l l' : List Nat} (h : Agree σ σ' l) (hs : ∀ c ∈ l', c ∈ l) :
    Agree σ σ' l' := fun c hc => h c (hs c hc)

theorem Agree.append {σ : List V} {l : List Nat} (h : ∀ c ∈ l, c < σ.length) (vs : List V) :
    Agree σ (σ ++ vs) l := fun c hc => (List.getElem?_append_left (h c hc)).symm

theorem evAttrs_congr {σ σ' : List V} {env : Env V} (h : Agree σ σ' (envCells env)) :
    ∀ attrs : List (Attr V), evAttrs O σ env attrs = evAttrs O σ' env attrs
  | [] => rfl
  | .named n v :: r => by
    simp only [evAttrs, Pkg10TemplateTags06.eval_congr O.toOps h, evAttrs_congr h r]
  | .spread _ :: _ => rfl

/-- What a node consists of depends only on the visible state cells. -/
theorem resolve_congr {σ σ' : List V} {own : List Nat} {sc : Sc V} (h : Agree σ σ' (scCells sc))
    (nd : Nd V) : resolve O P σ own sc nd = resolve O P σ' own sc nd := by
  have h0 : Agree σ σ' (envCells sc.env) := h.mono fun c hc => List.mem_append_left _ hc
  cases nd with
  | el tag attrs lets acts kids =>
    simp only [resolve]
    rw [evAttrs_congr (h.mono fun c hc => enter_cells O (List.mem_append_left _ hc))]
  | expr e | ifb e _ _ | each e _ _ =>
    simp only [resolve, Pkg10TemplateTags06.eval_congr O.toOps h0]
  | _ => rfl

/-- The fragments below a node see the state cells that the node sees, and those of its own script. -/
theorem resolve_cells {σ : List V} {own : List Nat} {sc : Sc V} {nd : Nd V} {hd : Hd V}
    {parts : List (Sc V × List (Nd V))} (h : resolve O P σ own sc nd = .ok (hd, parts)) :
    ∀ p ∈ parts, ∀ c ∈ scCells p.1, c ∈ scCells sc ∨ c ∈ own := by
  intro p hp c hc
  cases nd with
  | text s => simp only [resolve] at h; cases h; cases hp
  | comment s => simp only [resolve] at h; cases h; cases hp
  | expr e =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h; cases hp
  | el tag attrs lets acts kids =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    cases List.mem_singleton.1 hp; exact .inl (enter_cells O hc)
  | ifb t a b =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    cases List.mem_singleton.1 hp; exact .inl (enter_cells O hc)
  | each coll ctx body =>
    simp only [resolve] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact .inl (item_cells O hc)
  | comp k attrs lets kids =>
    simp only [resolve] at h
    split at h
    · split at h
      · cases h; cases List.mem_singleton.1 hp; exact child_cells O hc
      · cases h
    · cases h
  | slot attrs lets kids =>
    simp only [resolve] at h
    split at h
    · rename_i hf; cases h; cases List.mem_singleton.1 hp; exact .inl (content_cells O hf hc)
    · cases h; cases List.mem_singleton.1 hp; exact .inl (enter_cells O hc)
  | frag attrs lets kids =>
    simp only [resolve] at h; cases h; cases List.mem_singleton.1 hp; exact .inl (enter_cells O hc)

theorem script_cells {sc : Sc V} {nd : Nd V} : ∀ c ∈ envCells (scriptOf O P sc nd).1, c ∈ scCells sc := by
  intro c hc
  unfold scriptOf at hc
  split at hc
  · split at hc
    · exact compSc_cells O (propEnv_cells O hc)
    · simp [envCells] at hc
  · simp [envCells] at hc

/-! ## What an instance shows -/

variable (O P)

mutual
/-- `x` is an instance of the node `nd` in the scope `sc` that shows the values `σ` of the state cells. -/
def shN (σ : List V) : Sc V → Nd V → In V → Prop
  | sc, nd, .node _ hd own ps => ∃ parts, resolve O P σ own sc nd = .ok (hd, parts) ∧ shPs σ parts ps
  | _, _, .fr _ => False
/-- The same for the nodes of a fragment, in order. -/
def shL (σ : List V) : Sc V → List (Nd V) → List (In V) → Prop
  | _, [], [] => True
  | sc, nd :: ns, x :: xs => shN σ sc nd x ∧ shL σ sc ns xs
  | _, _, _ => False
/-- The same for fragments, each in its scope. -/
def shPs (σ : List V) : List (Sc V × List (Nd V)) → List (In V) → Prop
  | [], [] => True
  | (sc, ns) :: ps, .fr ks :: xs => shL σ sc ns ks ∧ shPs σ ps xs
  | _, _ => False
end

variable {O P}

mutual
theorem shN_congr {σ σ' : List V} : ∀ (x : In V) (sc : Sc V) (nd : Nd V), Agree σ σ' (scCells sc) →
    Agree σ σ' (owned x) → shN O P σ sc nd x → shN O P σ' sc nd x
  | .node id hd own ps, sc, nd, h1, h2, h => by
    simp only [shN] at h ⊢
    obtain ⟨parts, h3, h4⟩ := h
    simp only [owned] at h2
    refine ⟨parts, (resolve_congr h1 nd).symm.trans h3, shPs_congr ps parts (fun p hp c hc => ?_)
      (h2.mono fun c hc => List.mem_append_right _ hc) h4⟩
    exact (resolve_cells h3 p hp c hc).elim (h1 c) (fun h => h2 c (List.mem_append_left _ h))
  | .fr _, _, _, _, _, h => by simp only [shN] at h
/-- What instances show depends only on the state cells that are visible in the scope or owned. -/
theorem shL_congr {σ σ' : List V} : ∀ (xs : List (In V)) (sc : Sc V) (ns : List (Nd V)),
    Agree σ σ' (scCells sc) → Agree σ σ' (ownedL xs) → shL O P σ sc ns xs → shL O P σ' sc ns xs
  | [], _, [], _, _, _ => by simp only [shL]
  | [], _, _ :: _, _, _, h => by simp only [shL] at h
  | _ :: _, _, [], _, _, h => by simp only [shL] at h
  | x :: xs, sc, nd :: ns, h1, h2, h => by
    simp only [shL] at h ⊢
    simp only [ownedL] at h2
    exact ⟨shN_congr x sc nd h1 (h2.mono fun c hc => List.mem_append_left _ hc) h.1,
      shL_congr xs sc ns h1 (h2.mono fun c hc => List.mem_append_right _ hc) h.2⟩
theorem shPs_congr {σ σ' : List V} : ∀ (xs : List (In V)) (ps : List (Sc V × List (Nd V))),
    (∀ p ∈ ps, Agree σ σ' (scCells p.1)) → Agree σ σ' (ownedL xs) → shPs O P σ ps xs → shPs O P σ' ps xs
  | [], [], _, _, _ => by simp only [shPs]
  | [], _ :: _, _, _, h => by simp only [shPs] at h
  | _ :: _, [], _, _, h => by simp only [shPs] at h
  | .node _ _ _ _ :: _, _ :: _, _, _, h => by simp only [shPs] at h
  | .fr ks :: xs, (sc, ns) :: ps, h1, h2, h => by
    simp only [shPs] at h ⊢
    simp only [ownedL, owned] at h2
    exact ⟨shL_congr ks sc ns (h1 _ (.head _)) (h2.mono fun c hc => List.mem_append_left _ hc) h.1,
      shPs_congr xs ps (fun p hp => h1 p (.tail _ hp)) (h2.mono fun c hc => List.mem_append_right _ hc) h.2⟩
end

/-! ## Instantiation -/

/-- What an instantiation adds: new state cells after the ones that exist, which are `own`, and new
    identities, which are `is`. -/
structure Grew (st st' : St V) (own is : List Nat) : Prop where
  cells : ∃ vs, st'.cells = st.cells ++ vs ∧ own = List.range' st.cells.length vs.length
  next : ∃ k, st'.next = st.next + k ∧ is = List.range' st.next k

theorem Grew.nil (st : St V) : Grew st st [] [] := ⟨⟨[], by simp, rfl⟩, ⟨0, rfl, rfl⟩⟩

theorem Grew.trans {a b c : St V} {o1 o2 i1 i2 : List Nat} (h1 : Grew a b o1 i1) (h2 : Grew b c o2 i2) :
    Grew a c (o1 ++ o2) (i1 ++ i2) := by
  obtain ⟨⟨v1, e1, rfl⟩, k1, e2, rfl⟩ := h1
  obtain ⟨⟨v2, e3, rfl⟩, k2, e4, rfl⟩ := h2
  refine ⟨⟨v1 ++ v2, by rw [e3, e1, List.append_assoc], ?_⟩, k1 + k2, by omega, ?_⟩
  · rw [e1, List.length_append, List.length_append, List.range'_append_1]
  · rw [e2, List.range'_append_1]

theorem Grew.le {a b : St V} {o i : List Nat} (h : Grew a b o i) : a.cells.length ≤ b.cells.length := by
  obtain ⟨⟨v, e, -⟩, -⟩ := h; rw [e, List.length_append]; omega

theorem Grew.agree {a b : St V} {o i l : List Nat} (h : Grew a b o i) (hl : ∀ c ∈ l, c < a.cells.length) :
    Agree a.cells b.cells l := by
  obtain ⟨⟨v, e, -⟩, -⟩ := h; rw [e]; exact .append hl v

theorem Grew.own_lt {a b : St V} {o i : List Nat} (h : Grew a b o i) :
    ∀ c ∈ o, a.cells.length ≤ c ∧ c < b.cells.length := by
  obtain ⟨⟨v, e, rfl⟩, -⟩ := h
  intro c hc
  rw [List.mem_range'_1] at hc
  rw [e, List.length_append]; exact hc

theorem initState_spec : ∀ (l : List (String × Rd V V)) (env : Env V) (σ σ' : List V),
    initState O env l σ = .ok σ' → ∃ vs, σ' = σ ++ vs ∧ vs.length = l.length
  | [], _, σ, _, h => by simp only [initState] at h; cases h; exact ⟨[], by simp, rfl⟩
  | (x, e) :: r, env, σ, σ', h => by
    simp only [initState] at h
    obtain ⟨v, -, h⟩ := E.bind_ok h
    obtain ⟨vs, h1, h2⟩ := initState_spec r _ _ _ h
    exact ⟨v :: vs, by simp [h1], by simp [h2]⟩

/-- An instantiation gives instances that show the values of the state cells, with new identities and new
    state cells. -/
theorem mount_spec (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      (∀ c ∈ scCells sc, c < st.cells.length) → mL O P n sc ns st = .ok (xs, st') →
      shL O P st'.cells sc ns xs ∧ Grew st st' (ownedL xs) (idsL xs)) ∧
    (∀ (sc : Sc V) (nd : Nd V) (st st' : St V) (x : In V),
      (∀ c ∈ scCells sc, c < st.cells.length) → mN O P n sc nd st = .ok (x, st') →
      shN O P st'.cells sc nd x ∧ Grew st st' (owned x) (ids x)) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (st st' : St V) (xs : List (In V)),
      (∀ p ∈ ps, ∀ c ∈ scCells p.1, c < st.cells.length) → mPs O P n ps st = .ok (xs, st') →
      shPs O P st'.cells ps xs ∧ Grew st st' (ownedL xs) (idsL xs)) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mPs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns st st' xs hb h => ?_, fun sc nd st st' x hb h => ?_, fun ps st st' xs hb h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; exact ⟨by simp only [shL], .nil _⟩
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2⟩ := i2 _ _ _ _ _ hb h1
        have hb' := fun c hc => Nat.lt_of_lt_of_le (hb c hc) a2.le
        obtain ⟨b1, b2⟩ := i1 _ _ _ _ _ hb' h2
        simp only [shL, ownedL, idsL]
        exact ⟨⟨shN_congr x sc nd (b2.agree hb') (b2.agree fun c hc => (a2.own_lt c hc).2) a1, b1⟩,
          a2.trans b2⟩
    · simp only [mN] at h
      obtain ⟨σ, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨hd, parts⟩, h2, h⟩ := E.bind_ok h
      obtain ⟨⟨ps, st1⟩, h3, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨vs, rfl, hv⟩ := initState_spec _ _ _ _ h1
      have g0 : Grew st ⟨st.cells ++ vs, st.next + 1⟩
          (List.range' st.cells.length (scriptOf O P sc nd).2.length) [st.next] :=
        ⟨⟨vs, rfl, by rw [hv]⟩, 1, rfl, rfl⟩
      have hb1 := fun c hc => Nat.lt_of_lt_of_le (hb c hc) g0.le
      have hb2 : ∀ p ∈ parts, ∀ c ∈ scCells p.1, c < (st.cells ++ vs).length := fun p hp c hc =>
        (resolve_cells h2 p hp c hc).elim (hb1 c) (fun h => (g0.own_lt c h).2)
      obtain ⟨b1, b2⟩ := i3 _ _ _ _ hb2 h3
      simp only [shN, owned, ids]
      exact ⟨⟨parts, (resolve_congr (b2.agree hb1) nd).symm.trans h2, b1⟩, g0.trans b2⟩
    · cases ps with
      | nil => simp only [mPs] at h; cases h; exact ⟨by simp only [shPs], .nil _⟩
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        simp only [mPs] at h
        obtain ⟨⟨ks, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2⟩ := i1 _ _ _ _ _ (hb _ (.head _)) h1
        have hb' := fun p hp c hc => Nat.lt_of_lt_of_le (hb p hp c hc) a2.le
        obtain ⟨b1, b2⟩ := i3 _ _ _ _ (fun p hp => hb' p (.tail _ hp)) h2
        simp only [shPs, ownedL, idsL, owned, ids]
        exact ⟨⟨shL_congr ks sc ns (b2.agree (hb' _ (.head _))) (b2.agree fun c hc => (a2.own_lt c hc).2) a1,
          b1⟩, a2.trans b2⟩

/-! ## Flushes -/

/-- How a flush changes the state cells or the identities `old` of instances: it keeps some of them, and the
    others are new. -/
structure Upd (old new : List Nat) (a b : Nat) : Prop where
  le : a ≤ b
  mem : ∀ c ∈ new, c ∈ old ∨ (a ≤ c ∧ c < b)
  nodup : (∀ c ∈ old, c < a) → old.Nodup → new.Nodup

theorem Upd.refl (l : List Nat) (a : Nat) : Upd l l a a := ⟨Nat.le_refl _, fun _ h => .inl h, fun _ h => h⟩

theorem Upd.append {o1 o2 n1 n2 : List Nat} {a b c : Nat} (h1 : Upd o1 n1 a b) (h2 : Upd o2 n2 b c) :
    Upd (o1 ++ o2) (n1 ++ n2) a c := by
  refine ⟨Nat.le_trans h1.le h2.le, fun x hx => ?_, fun hl hn => ?_⟩
  · rcases List.mem_append.1 hx with h | h
    · exact (h1.mem x h).imp (List.mem_append_left _) (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 h2.le⟩)
    · exact (h2.mem x h).imp (List.mem_append_right _) (fun h => ⟨Nat.le_trans h1.le h.1, h.2⟩)
  · rw [List.nodup_append] at hn ⊢
    have l1 := fun c hc => hl c (List.mem_append_left _ hc)
    have l2 := fun c hc => hl c (List.mem_append_right _ hc)
    refine ⟨h1.nodup l1 hn.1, h2.nodup (fun c hc => Nat.lt_of_lt_of_le (l2 c hc) h1.le) hn.2.1,
      fun x hx y hy he => ?_⟩
    subst he
    rcases h1.mem x hx with h | h <;> rcases h2.mem x hy with h' | h'
    · exact hn.2.2 x h x h' rfl
    · have := l1 x h; have := h1.le; omega
    · have := l2 x h'; omega
    · omega

theorem Upd.fresh (old : List Nat) (a k : Nat) : Upd old (List.range' a k) a (a + k) :=
  ⟨by omega, fun c hc => .inr (List.mem_range'_1.1 hc), fun _ _ => List.nodup_range' ..⟩

theorem Upd.drop (old : List Nat) (a : Nat) : Upd old [] a a :=
  ⟨Nat.le_refl _, fun _ h => (List.not_mem_nil h).elim, fun _ _ => List.nodup_nil⟩

/-- What a flush does to the state: it adds state cells and identities. -/
structure Went (st st' : St V) (own own' is is' : List Nat) : Prop where
  cells : ∃ vs, st'.cells = st.cells ++ vs
  own : Upd own own' st.cells.length st'.cells.length
  ids : Upd is is' st.next st'.next

theorem Grew.went {st st' : St V} {own is : List Nat} (h : Grew st st' own is) (o i : List Nat) :
    Went st st' o own i is := by
  obtain ⟨⟨vs, e1, rfl⟩, k, e2, rfl⟩ := h
  exact ⟨⟨vs, e1⟩, by rw [e1, List.length_append]; exact .fresh .., by rw [e2]; exact .fresh ..⟩

theorem Went.trans {a b c : St V} {o1 o1' o2 o2' i1 i1' i2 i2' : List Nat} (h1 : Went a b o1 o1' i1 i1')
    (h2 : Went b c o2 o2' i2 i2') : Went a c (o1 ++ o2) (o1' ++ o2') (i1 ++ i2) (i1' ++ i2') := by
  obtain ⟨v1, e1⟩ := h1.cells
  obtain ⟨v2, e2⟩ := h2.cells
  exact ⟨⟨v1 ++ v2, by rw [e2, e1, List.append_assoc]⟩, h1.own.append h2.own, h1.ids.append h2.ids⟩

theorem Went.agree {a b : St V} {o o' i i' l : List Nat} (h : Went a b o o' i i')
    (hl : ∀ c ∈ l, c < a.cells.length) : Agree a.cells b.cells l := by
  obtain ⟨v, e⟩ := h.cells; rw [e]; exact .append hl v

theorem Went.lt {a b : St V} {o o' i i' : List Nat} (h : Went a b o o' i i')
    (hl : ∀ c ∈ o, c < a.cells.length) : ∀ c ∈ o', c < b.cells.length := fun c hc =>
  (h.own.mem c hc).elim (fun h' => Nat.lt_of_lt_of_le (hl c h') h.own.le) (·.2)

theorem Went.keep (st : St V) (o i : List Nat) : Went st st o o i i := ⟨⟨[], by simp⟩, .refl .., .refl ..⟩

/-- A flush gives instances that show the present values of the state cells, whatever they were before. -/
theorem flush_spec (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      (∀ c ∈ scCells sc, c < st.cells.length) → (∀ c ∈ ownedL xs, c < st.cells.length) →
      uL O P n sc ns xs st = .ok (xs', st') →
      shL O P st'.cells sc ns xs' ∧ Went st st' (ownedL xs) (ownedL xs') (idsL xs) (idsL xs')) ∧
    (∀ (sc : Sc V) (nd : Nd V) (x x' : In V) (st st' : St V),
      (∀ c ∈ scCells sc, c < st.cells.length) → (∀ c ∈ owned x, c < st.cells.length) →
      uN O P n sc nd x st = .ok (x', st') →
      shN O P st'.cells sc nd x' ∧ Went st st' (owned x) (owned x') (ids x) (ids x')) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (xs xs' : List (In V)) (st st' : St V),
      (∀ p ∈ ps, ∀ c ∈ scCells p.1, c < st.cells.length) → (∀ c ∈ ownedL xs, c < st.cells.length) →
      uPs O P n ps xs st = .ok (xs', st') →
      shPs O P st'.cells ps xs' ∧ Went st st' (ownedL xs) (ownedL xs') (idsL xs) (idsL xs')) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [uL, uN, uPs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns xs xs' st st' hb ho h => ?_, fun sc nd x x' st st' hb ho h => ?_,
      fun ps xs xs' st st' hb ho h => ?_⟩
    · cases ns with
      | nil =>
        cases xs with
        | nil => simp only [uL] at h; cases h; exact ⟨by simp only [shL], .keep ..⟩
        | cons x xs => simp only [uL] at h; cases h
      | cons nd ns =>
        cases xs with
        | nil => simp only [uL] at h; cases h
        | cons x xs =>
          simp only [uL] at h
          obtain ⟨⟨x1, st1⟩, h1, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          simp only [ownedL] at ho
          have o1 := fun c hc => ho c (List.mem_append_left _ hc)
          obtain ⟨a1, a2⟩ := i2 _ _ _ _ _ _ hb o1 h1
          have hb' := fun c hc => Nat.lt_of_lt_of_le (hb c hc) a2.own.le
          obtain ⟨b1, b2⟩ := i1 _ _ _ _ _ _ hb'
            (fun c hc => Nat.lt_of_lt_of_le (ho c (List.mem_append_right _ hc)) a2.own.le) h2
          simp only [shL, ownedL, idsL]
          exact ⟨⟨shN_congr x1 sc nd (b2.agree hb') (b2.agree (a2.lt o1)) a1, b1⟩, a2.trans b2⟩
    · cases x with
      | fr ks => simp only [uN] at h; cases h
      | node id hd own ps =>
        simp only [uN] at h
        obtain ⟨⟨hd', parts⟩, h1, h⟩ := E.bind_ok h
        simp only [owned] at ho
        have hb2 : ∀ p ∈ parts, ∀ c ∈ scCells p.1, c < st.cells.length := fun p hp c hc =>
          (resolve_cells h1 p hp c hc).elim (hb c) (fun h => ho c (List.mem_append_left _ h))
        have key : ∃ ps', x' = .node id hd' own ps' ∧ shPs O P st'.cells parts ps' ∧
            Went st st' (ownedL ps) (ownedL ps') (idsL ps) (idsL ps') := by
          split at h
          · obtain ⟨⟨ps', st1⟩, h2, h⟩ := E.bind_ok h
            cases E.pure_ok h
            exact ⟨_, rfl, i3 _ _ _ _ _ hb2 (fun c hc => ho c (List.mem_append_right _ hc)) h2⟩
          · obtain ⟨⟨ps', st1⟩, h2, h⟩ := E.bind_ok h
            cases E.pure_ok h
            obtain ⟨b1, b2⟩ := (mount_spec n).2.2 _ _ _ _ hb2 h2
            exact ⟨_, rfl, b1, b2.went _ _⟩
        obtain ⟨ps', rfl, b1, b2⟩ := key
        simp only [shN, owned, ids]
        exact ⟨⟨parts, (resolve_congr (b2.agree hb) nd).symm.trans h1, b1⟩,
          (Went.keep st own [id]).trans b2⟩
    · cases ps with
      | nil =>
        simp only [uPs] at h; cases h
        exact ⟨by simp only [shPs], ⟨⟨[], by simp⟩, .drop .., .drop ..⟩⟩
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        cases xs with
        | nil =>
          simp only [uPs] at h
          obtain ⟨b1, b2⟩ := (mount_spec n).2.2 _ _ _ _ hb h
          exact ⟨b1, b2.went _ _⟩
        | cons x xs =>
          cases x with
          | node _ _ _ _ => simp only [uPs] at h; cases h
          | fr ks =>
            simp only [uPs] at h
            obtain ⟨⟨ks1, st1⟩, h1, h⟩ := E.bind_ok h
            obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
            cases E.pure_ok h
            simp only [ownedL, owned] at ho
            have o1 := fun c hc => ho c (List.mem_append_left _ hc)
            obtain ⟨a1, a2⟩ := i1 _ _ _ _ _ _ (hb _ (.head _)) o1 h1
            have hb' := fun p hp c hc => Nat.lt_of_lt_of_le (hb p hp c hc) a2.own.le
            obtain ⟨b1, b2⟩ := i3 _ _ _ _ _ (fun p hp => hb' p (.tail _ hp))
              (fun c hc => Nat.lt_of_lt_of_le (ho c (List.mem_append_right _ hc)) a2.own.le) h2
            simp only [shPs, ownedL, idsL, owned, ids]
            exact ⟨⟨shL_congr ks1 sc ns (b2.agree (hb' _ (.head _))) (b2.agree (a2.lt o1)) a1, b1⟩,
              a2.trans b2⟩

/-- A flush of instances that already show the present values keeps them as they are, and creates
    nothing. -/
theorem idle (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      shL O P st.cells sc ns xs → uL O P n sc ns xs st = .ok (xs', st') → xs' = xs ∧ st' = st) ∧
    (∀ (sc : Sc V) (nd : Nd V) (x x' : In V) (st st' : St V),
      shN O P st.cells sc nd x → uN O P n sc nd x st = .ok (x', st') → x' = x ∧ st' = st) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (xs xs' : List (In V)) (st st' : St V),
      shPs O P st.cells ps xs → uPs O P n ps xs st = .ok (xs', st') → xs' = xs ∧ st' = st) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [uL, uN, uPs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns xs xs' st st' hs h => ?_, fun sc nd x x' st st' hs h => ?_,
      fun ps xs xs' st st' hs h => ?_⟩
    · cases ns <;> cases xs <;> simp only [shL] at hs
      · simp only [uL] at h; cases h; exact ⟨rfl, rfl⟩
      · simp only [uL] at h
        obtain ⟨⟨x1, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨rfl, rfl⟩ := i2 _ _ _ _ _ _ hs.1 h1
        obtain ⟨rfl, rfl⟩ := i1 _ _ _ _ _ _ hs.2 h2
        exact ⟨rfl, rfl⟩
    · cases x with
      | fr ks => simp only [shN] at hs
      | node id hd own ps =>
        simp only [shN] at hs
        obtain ⟨parts, h0, hs⟩ := hs
        simp only [uN] at h
        obtain ⟨⟨hd', parts'⟩, h1, h⟩ := E.bind_ok h
        rw [h0] at h1; cases h1
        simp only [↓reduceIte] at h
        obtain ⟨⟨ps', st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨rfl, rfl⟩ := i3 _ _ _ _ _ hs h2
        exact ⟨rfl, rfl⟩
    · cases ps with
      | nil =>
        cases xs with
        | nil => simp only [uPs] at h; cases h; exact ⟨rfl, rfl⟩
        | cons x xs => simp only [shPs] at hs
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        cases xs with
        | nil => simp only [shPs] at hs
        | cons x xs =>
          cases x with
          | node _ _ _ _ => simp only [shPs] at hs
          | fr ks =>
            simp only [shPs] at hs
            simp only [uPs] at h
            obtain ⟨⟨ks1, st1⟩, h1, h⟩ := E.bind_ok h
            obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
            cases E.pure_ok h
            obtain ⟨rfl, rfl⟩ := i1 _ _ _ _ _ _ hs.1 h1
            obtain ⟨rfl, rfl⟩ := i3 _ _ _ _ _ hs.2 h2
            exact ⟨rfl, rfl⟩

/-! ## Reachable states -/

theorem write_length (st : St V) (ws : List (Nat × V)) : (st.write ws).cells.length = st.cells.length := by
  simp only [St.write]
  generalize st.cells = σ
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, List.length_set]

/-- An assignment changes no state cell but those it assigns. -/
theorem write_other (st : St V) (ws : List (Nat × V)) {c : Nat} (h : c ∉ ws.map (·.1)) :
    (st.write ws).cells[c]? = st.cells[c]? := by
  simp only [St.write]
  generalize st.cells = σ
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2, List.getElem?_set_ne (fun e => h.1 e.symm)]

/-- What holds in every reachable state: the instances show the present values of the state cells, and no
    identity and no state cell belongs to two instances. -/
structure Good (O : Ops V) (P : List (Comp V)) (attrs : List (Attr V)) (xs : List (In V)) (st : St V) :
    Prop where
  shows : shL O P st.cells Sc.top (root attrs) xs
  own_lt : ∀ c ∈ ownedL xs, c < st.cells.length
  own_nodup : (ownedL xs).Nodup
  ids_lt : ∀ i ∈ idsL xs, i < st.next
  ids_nodup : (idsL xs).Nodup

theorem top_cells : scCells (Sc.top : Sc V) = [] := rfl

theorem reach_good {attrs : List (Attr V)} {xs : List (In V)} {st : St V} (h : Reach O P attrs xs st) :
    Good O P attrs xs st := by
  induction h with
  | mount h =>
    obtain ⟨a, b⟩ := (mount_spec _).1 _ _ _ _ _ (by simp [top_cells]) h
    refine ⟨a, fun c hc => (b.own_lt c hc).2, ?_, ?_, ?_⟩
    · obtain ⟨⟨vs, -, e⟩, -⟩ := b; rw [e]; exact List.nodup_range' ..
    · obtain ⟨-, k, e1, e2⟩ := b; intro i hi; rw [e2, List.mem_range'_1] at hi; omega
    · obtain ⟨-, k, e1, e2⟩ := b; rw [e2]; exact List.nodup_range' ..
  | flush ws _ h ih =>
    obtain ⟨a, b⟩ := (flush_spec _).1 _ _ _ _ _ _ (by simp [top_cells])
      (by rw [write_length]; exact ih.own_lt) h
    refine ⟨a, b.lt (by rw [write_length]; exact ih.own_lt),
      b.own.nodup (by rw [write_length]; exact ih.own_lt) ih.own_nodup, fun i hi => ?_,
      b.ids.nodup ih.ids_lt ih.ids_nodup⟩
    exact (b.ids.mem i hi).elim (fun h => Nat.lt_of_lt_of_le (ih.ids_lt i h) b.ids.le) (·.2)

end

end SvelteRender.Pkg91AnnexBLegacy11
