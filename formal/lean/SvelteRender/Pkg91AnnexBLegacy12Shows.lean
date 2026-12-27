/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: what the instances of a run show.

  `shL O P σ sc ns xs`: the instances `xs` are those of the nodes `ns` in the scope `sc` when the state
  cells have the values `σ`: each has the head and the fragments that `resolve` gives now.

  * `shL_congr`: this depends only on the state cells that are visible in the scope or owned;
  * `mount_spec`: an instantiation gives such instances, with new state cells;
  * `flush_spec`: so does a flush, whatever the state cells were before;
  * `reach_shows`: so every reachable state shows the present values.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12

namespace SvelteRender.Pkg91AnnexBLegacy12

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells bndCells)

/-! ## Visible state cells -/

section cells
variable {V : Type}

mutual
/-- The state cells that a binding can read. -/
def bdCells : Bd V → List Nat
  | .val b => bndCells b
  | .snip _ _ env up => scoCells env ++ upCells up
  | .invalid => []
/-- The state cells that the bindings of a scope can read. -/
def scoCells : List (String × Bd V) → List Nat
  | [] => []
  | (_, b) :: r => bdCells b ++ scoCells r
/-- The state cells that received content can read. -/
def upCells : Up V → List Nat
  | .none => []
  | .some _ _ env up => scoCells env ++ upCells up
end

/-- The state cells that the slot props of a scope can read. -/
def spCells : Option (List (Attr V) × Env V) → List Nat
  | none => []
  | some (_, env) => envCells env

/-- The state cells that are visible in a scope: through its bindings, its slot props, or the content that
    its component instance has received. -/
def scCells (sc : Sc V) : List Nat := scoCells sc.env ++ (spCells sc.sp ++ upCells sc.up)

variable (O : Ops V)

theorem scoCells_append : ∀ a b : Sco V, scoCells (a ++ b) = scoCells a ++ scoCells b
  | [], _ => by simp [scoCells]
  | (_, x) :: a, b => by simp [scoCells, scoCells_append a b]

theorem value_cells {c : Nat} : ∀ {b : Bd V}, c ∈ bndCells b.value → c ∈ bdCells b
  | .val b, h => by simpa only [bdCells, Bd.value] using h
  | .snip _ _ _ _, h => by simp [Bd.value, bndCells] at h
  | .invalid, h => by simp [Bd.value, bndCells] at h

theorem vals_cells {c : Nat} : ∀ {env : Sco V}, c ∈ envCells (vals env) → c ∈ scoCells env
  | [], h => by simp [vals, envCells] at h
  | (_, b) :: r, h => by
    simp only [vals, List.map_cons, envCells, List.mem_append] at h
    simp only [scoCells, List.mem_append]
    exact h.imp value_cells (vals_cells (env := r))

theorem ofVals_cells : ∀ env : Env V, scoCells (ofVals env) = envCells env
  | [] => by simp [ofVals, scoCells, envCells]
  | (_, b) :: r => by
    have := ofVals_cells r
    simp only [ofVals] at this
    simp only [ofVals, List.map_cons, scoCells, bdCells, envCells, this]

theorem binds_cells {p : Pat V} {src : Rd V V} {senv env : Env V} {c : Nat}
    (h : c ∈ envCells (binds O p src senv env)) : c ∈ envCells senv ∨ c ∈ envCells env := by
  unfold binds at h
  generalize p.names = l at h
  induction l with
  | nil => simp [envCells] at h
  | cons x l ih =>
    simp only [List.map_cons, envCells, bndCells, List.mem_append] at h
    exact h.elim id ih

theorem bindLets_cells {sp : Option (List (Attr V) × Env V)} {env : Env V} {c : Nat} : ∀ {lets : List (Let V)},
    c ∈ envCells (bindLets O sp env lets) → c ∈ spCells sp ∨ c ∈ envCells env
  | [], h => by simp [bindLets, envCells] at h
  | (n, p) :: r, h => by
    simp only [bindLets, Pkg10TemplateTags06.envCells_append, List.mem_append] at h
    rcases h with h | h
    · cases sp with
      | none => exact (binds_cells O h).imp (fun h => by simp [envCells] at h) id
      | some s => exact binds_cells O h
    · exact bindLets_cells (lets := r) h

theorem bindParams_cells {tag env : Env V} {c : Nat} : ∀ {ps : List (Pat V)} {args : List (Rd V V)},
    c ∈ envCells (bindParams O tag env ps args) → c ∈ envCells tag ∨ c ∈ envCells env
  | [], _, h => by simp [bindParams, envCells] at h
  | p :: ps, args, h => by
    simp only [bindParams, Pkg10TemplateTags06.envCells_append, List.mem_append] at h
    exact h.elim (binds_cells O) bindParams_cells

theorem enter_cells {sc : Sc V} {lets : List (Let V)} {c : Nat} (h : c ∈ scCells (sc.enter O lets)) :
    c ∈ scCells sc := by
  simp only [Sc.enter, scCells, spCells, scoCells_append, ofVals_cells, List.mem_append,
    List.not_mem_nil, false_or] at h ⊢
  rcases h with (h | h) | h
  · exact (bindLets_cells O h).elim (fun h => .inr (.inl h)) (fun h => .inl (vals_cells h))
  · exact .inl h
  · exact .inr (.inr h)

theorem item_cells {sc : Sc V} {coll : Rd V V} {ctx : String} {i c : Nat}
    (h : c ∈ scCells (itemSc O sc coll ctx i)) : c ∈ scCells sc := by
  simp only [itemSc, scCells, spCells, scoCells, bdCells, bndCells, List.mem_append, List.not_mem_nil,
    false_or] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (vals_cells h)
  · exact .inl h
  · exact .inr (.inr h)

theorem lookup_cells {x : String} {b : Bd V} {c : Nat} (hc : c ∈ bdCells b) : ∀ {env : Sco V},
    List.lookup x env = some b → c ∈ scoCells env
  | [], h => by simp at h
  | (y, b') :: r, h => by
    rw [List.lookup_cons] at h
    simp only [scoCells, List.mem_append]
    split at h
    · cases h; exact .inl hc
    · exact .inr (lookup_cells hc h)

theorem attrBd_cells {attrs : List (Attr V)} {env : Sco V} {p : String} {c : Nat}
    (h : c ∈ bdCells (attrBd O attrs env p)) : c ∈ scoCells env := by
  unfold attrBd at h
  split at h
  · rename_i e
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact lookup_cells h e
  · simp [bdCells] at h
  · simp only [bdCells, bndCells] at h; exact vals_cells h

theorem propBd_cells {attrs : List (Attr V)} {lets : List (Let V)} {kids : List (Nd V)} {env : Sco V}
    {up : Up V} {p : String} {c : Nat} (h : c ∈ bdCells (propBd O attrs lets kids env up p)) :
    c ∈ scoCells env ∨ c ∈ upCells up := by
  unfold propBd at h
  split at h
  · simpa only [bdCells, List.mem_append] using h
  · split at h
    · split at h
      · simp [bdCells] at h
      · simpa only [bdCells, List.mem_append] using h
    · exact .inl (attrBd_cells O h)

theorem compSc_cells {sc : Sc V} {attrs : List (Attr V)} {lets : List (Let V)} {c : Nat}
    (h : c ∈ scoCells (compSc O sc attrs lets).1.env) : c ∈ scCells sc := by
  unfold compSc at h
  split at h <;> exact enter_cells O (List.mem_append_left _ h)

theorem received_cells {sc : Sc V} {attrs : List (Attr V)} {lets : List (Let V)} {kids : List (Nd V)}
    {c : Nat} (h : c ∈ upCells (received O sc attrs lets kids)) : c ∈ scCells sc := by
  simp only [received, upCells, List.mem_append] at h
  exact h.elim (compSc_cells O) fun h => by simp [scCells, h]

theorem baseEnv_cells {C : Comp V} {kid : Bool} {sc : Sc V} {attrs : List (Attr V)} {lets : List (Let V)}
    {kids : List (Nd V)} {c : Nat} (h : c ∈ scoCells (baseEnv O C kid sc attrs lets kids)) :
    c ∈ scCells sc := by
  unfold baseEnv at h
  rw [scoCells_append, List.mem_append] at h
  rcases h with h | h
  · generalize C.props = l at h
    induction l with
    | nil => simp [scoCells] at h
    | cons p l ih =>
      simp only [List.map_cons, scoCells, List.mem_append] at h
      rcases h with h | h
      · exact (propBd_cells O h).elim (compSc_cells O) fun h => by simp [scCells, h]
      · exact ih h
  · simp [scoCells, bdCells, bndCells, envCells] at h

theorem stateEnv_cells {c : Nat} : ∀ {l : List (String × Rd V V)} {own : List Nat} {env : Sco V},
    c ∈ scoCells (stateEnv env l own) → c ∈ scoCells env ∨ c ∈ own
  | [], _, _, h => by simp only [stateEnv] at h; exact .inl h
  | _ :: _, [], _, h => by simp only [stateEnv] at h; exact .inl h
  | (x, e) :: r, d :: cs, env, h => by
    simp only [stateEnv] at h
    rcases stateEnv_cells h with h | h
    · simp only [scoCells, bdCells, bndCells, List.cons_append, List.nil_append, List.mem_cons] at h
      exact h.elim (fun h => .inr (h ▸ .head _)) .inl
    · exact .inr (.tail _ h)

theorem snipBds_cells {env : Sco V} {up : Up V} {c : Nat} : ∀ {ns : List (Nd V)},
    c ∈ scoCells (snipBds env up ns) → c ∈ scoCells env ∨ c ∈ upCells up
  | [], h => by simp [snipBds, scoCells] at h
  | nd :: r, h => by
    cases nd with
    | snippet x ps b =>
      simp only [snipBds, scoCells, bdCells, List.mem_append] at h
      exact h.elim id snipBds_cells
    | _ => simp only [snipBds] at h; exact snipBds_cells h

theorem child_cells {C : Comp V} {own : Own} {sc : Sc V} {attrs : List (Attr V)} {lets : List (Let V)}
    {kids : List (Nd V)} {c : Nat} (h : c ∈ scCells (childSc O C own sc attrs lets kids)) :
    c ∈ scCells sc ∨ c ∈ own.cells := by
  have h1 : c ∈ scoCells (scriptEnv O C own sc attrs lets kids) → c ∈ scCells sc ∨ c ∈ own.cells :=
    fun h => (stateEnv_cells h).imp (baseEnv_cells O) id
  simp only [childSc, scCells, spCells, scoCells_append, List.mem_append, List.not_mem_nil, false_or] at h
  rcases h with (h | h) | h
  · exact (snipBds_cells h).elim h1 fun h => .inl (received_cells O h)
  · exact h1 h
  · exact .inl (received_cells O h)

/-- The state cells that what fills a slot can read. -/
def fillCells : Fill V → List Nat
  | .content _ _ env up | .snip _ _ env up => scoCells env ++ upCells up

theorem fill_cells {n : String} {up : Up V} {f : Fill V} (h : up.fill n = some f) {c : Nat}
    (hc : c ∈ fillCells f) : c ∈ upCells up := by
  cases up with
  | none => simp [Up.fill] at h
  | some lets kids env up =>
    simp only [Up.fill] at h
    split at h
    · cases h; simpa only [upCells, fillCells] using hc
    · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa only [upCells, fillCells] using hc

theorem content_cells {lets : List (Let V)} {env : Sco V} {up : Up V} {attrs : List (Attr V)} {senv : Env V}
    {c : Nat} (h : c ∈ scCells (contentSc O lets env up attrs senv)) :
    c ∈ envCells senv ∨ c ∈ scoCells env ∨ c ∈ upCells up := by
  simp only [contentSc, scCells, spCells, scoCells_append, ofVals_cells, List.mem_append] at h
  rcases h with (h | h) | h | h
  · exact (bindLets_cells O h).imp id fun h => .inl (vals_cells h)
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

theorem snipSc_cells {ps : List (Pat V)} {env : Sco V} {up : Up V} {args : List (Rd V V)} {tag : Env V}
    {c : Nat} (h : c ∈ scCells (snipSc O ps env up args tag)) :
    c ∈ envCells tag ∨ c ∈ scoCells env ∨ c ∈ upCells up := by
  simp only [snipSc, scCells, spCells, scoCells_append, ofVals_cells, List.mem_append, List.not_mem_nil,
    false_or] at h
  rcases h with (h | h) | h
  · exact (bindParams_cells O h).imp id fun h => .inl (vals_cells h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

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
theorem resolve_congr {σ σ' : List V} {own : Own} {sc : Sc V} (h : Agree σ σ' (scCells sc))
    (nd : Nd V) : resolve O P σ own sc nd = resolve O P σ' own sc nd := by
  have h0 : Agree σ σ' (envCells (vals sc.env)) := h.mono fun c hc => List.mem_append_left _ (vals_cells hc)
  cases nd with
  | el tag attrs lets acts kids =>
    simp only [resolve]
    rw [evAttrs_congr (h.mono fun c hc => enter_cells O (List.mem_append_left _ (vals_cells hc)))]
  | expr e | ifb e _ _ | each e _ _ =>
    simp only [resolve, Pkg10TemplateTags06.eval_congr O.toOps h0]
  | render x opt args => simp only [resolve, Pkg10TemplateTags06.eval_congr O.toOps h0]
  | _ => rfl

/-- The fragments below a node see the state cells that the node sees, and those of its own script. -/
theorem resolve_cells {σ : List V} {own : Own} {sc : Sc V} {nd : Nd V} {hd : Hd V}
    {parts : List (Sc V × List (Nd V))} (h : resolve O P σ own sc nd = .ok (hd, parts)) :
    ∀ p ∈ parts, ∀ c ∈ scCells p.1, c ∈ scCells sc ∨ c ∈ own.cells := by
  intro p hp c hc
  cases nd with
  | text s => simp only [resolve] at h; cases h; cases hp
  | snippet _ _ _ => simp only [resolve] at h; cases h; cases hp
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
    have key : ∀ (f : Fill V), sc.up.fill (slotName attrs) = some f →
        (c ∈ envCells (vals (sc.enter O lets).env) ∨ c ∈ fillCells f) → c ∈ scCells sc := by
      intro f hf h
      rcases h with h | h
      · exact enter_cells O (List.mem_append_left _ (vals_cells h))
      · simp [scCells, fill_cells hf h]
    split at h
    · rename_i hf; cases h; cases List.mem_singleton.1 hp
      exact .inl (key _ hf ((content_cells O hc).imp id fun h => List.mem_append.2 h))
    · rename_i hf; cases h; cases List.mem_singleton.1 hp
      exact .inl (key _ hf ((snipSc_cells O hc).imp id fun h => List.mem_append.2 h))
    · cases h; cases List.mem_singleton.1 hp; exact .inl (enter_cells O hc)
  | frag attrs lets kids =>
    simp only [resolve] at h; cases h; cases List.mem_singleton.1 hp; exact .inl (enter_cells O hc)
  | render x opt args =>
    simp only [resolve] at h
    split at h
    · rename_i hl; cases h; cases List.mem_singleton.1 hp
      refine .inl (List.mem_append_left _ ?_)
      rcases snipSc_cells O hc with h | h
      · exact vals_cells h
      · exact lookup_cells (by simpa only [bdCells, List.mem_append] using h) hl
    · cases h
    · obtain ⟨v, -, h⟩ := E.bind_ok h
      split at h
      · cases E.pure_ok h; cases hp
      · cases h

/-! ## What an instance shows -/

variable (O P)

mutual
/-- `x` is an instance of the node `nd` in the scope `sc` that shows the values `σ` of the state cells. Its
    `kid` was computed from some values `σ0`, those at its creation (see `created_kid`). -/
def shN (σ : List V) : Sc V → Nd V → In V → Prop
  | sc, nd, .node _ hd own ps => (∃ parts, resolve O P σ own sc nd = .ok (hd, parts) ∧ shPs σ parts ps) ∧
    ∃ σ0, own.kid = kidOf O σ0 sc nd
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
    obtain ⟨⟨parts, h3, h4⟩, h5⟩ := h
    simp only [owned] at h2
    refine ⟨⟨parts, (resolve_congr h1 nd).symm.trans h3, shPs_congr ps parts (fun p hp c hc => ?_)
      (h2.mono fun c hc => List.mem_append_right _ hc) h4⟩, h5⟩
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

/-- What an instantiation adds: new state cells after the ones that exist, which are `own`. -/
structure Grew (st st' : St V) (own : List Nat) : Prop where
  cells : ∃ vs, st'.cells = st.cells ++ vs ∧ own = List.range' st.cells.length vs.length

theorem Grew.nil (st : St V) : Grew st st [] := ⟨⟨[], by simp, rfl⟩⟩

theorem Grew.trans {a b c : St V} {o1 o2 : List Nat} (h1 : Grew a b o1) (h2 : Grew b c o2) :
    Grew a c (o1 ++ o2) := by
  obtain ⟨⟨v1, e1, rfl⟩⟩ := h1
  obtain ⟨⟨v2, e3, rfl⟩⟩ := h2
  refine ⟨⟨v1 ++ v2, by rw [e3, e1, List.append_assoc], ?_⟩⟩
  rw [e1, List.length_append, List.length_append, List.range'_append_1]

theorem Grew.le {a b : St V} {o : List Nat} (h : Grew a b o) : a.cells.length ≤ b.cells.length := by
  obtain ⟨⟨v, e, -⟩⟩ := h; rw [e, List.length_append]; omega

theorem Grew.agree {a b : St V} {o l : List Nat} (h : Grew a b o) (hl : ∀ c ∈ l, c < a.cells.length) :
    Agree a.cells b.cells l := by
  obtain ⟨⟨v, e, -⟩⟩ := h; rw [e]; exact .append hl v

theorem Grew.own_lt {a b : St V} {o : List Nat} (h : Grew a b o) :
    ∀ c ∈ o, a.cells.length ≤ c ∧ c < b.cells.length := by
  obtain ⟨⟨v, e, rfl⟩⟩ := h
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

/-- An instantiation gives instances that show the values of the state cells, with new state
    cells. -/
theorem mount_spec (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)),
      (∀ c ∈ scCells sc, c < st.cells.length) → mL O P n sc ns st = .ok (xs, st') →
      shL O P st'.cells sc ns xs ∧ Grew st st' (ownedL xs)) ∧
    (∀ (sc : Sc V) (nd : Nd V) (st st' : St V) (x : In V),
      (∀ c ∈ scCells sc, c < st.cells.length) → mN O P n sc nd st = .ok (x, st') →
      shN O P st'.cells sc nd x ∧ Grew st st' (owned x)) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (st st' : St V) (xs : List (In V)),
      (∀ p ∈ ps, ∀ c ∈ scCells p.1, c < st.cells.length) → mPs O P n ps st = .ok (xs, st') →
      shPs O P st'.cells ps xs ∧ Grew st st' (ownedL xs)) := by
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
        simp only [shL, ownedL]
        exact ⟨⟨shN_congr x sc nd (b2.agree hb') (b2.agree fun c hc => (a2.own_lt c hc).2) a1, b1⟩,
          a2.trans b2⟩
    · simp only [mN] at h
      obtain ⟨σ, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨hd, parts⟩, h2, h⟩ := E.bind_ok h
      obtain ⟨⟨ps, st1⟩, h3, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨vs, rfl, hv⟩ := initState_spec _ _ _ _ h1
      have g0 : Grew st ⟨st.cells ++ vs, st.next + 1⟩ (ownOf O P st.cells sc nd).cells :=
        ⟨⟨vs, rfl, by rw [hv]; rfl⟩⟩
      have hb1 := fun c hc => Nat.lt_of_lt_of_le (hb c hc) g0.le
      have hb2 : ∀ p ∈ parts, ∀ c ∈ scCells p.1, c < (st.cells ++ vs).length := fun p hp c hc =>
        (resolve_cells h2 p hp c hc).elim (hb1 c) (fun h => (g0.own_lt c h).2)
      obtain ⟨b1, b2⟩ := i3 _ _ _ _ hb2 h3
      simp only [shN, owned]
      exact ⟨⟨⟨parts, (resolve_congr (b2.agree hb1) nd).symm.trans h2, b1⟩, _, rfl⟩, g0.trans b2⟩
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
        simp only [shPs, ownedL, owned]
        exact ⟨⟨shL_congr ks sc ns (b2.agree (hb' _ (.head _))) (b2.agree fun c hc => (a2.own_lt c hc).2) a1,
          b1⟩, a2.trans b2⟩

/-! ## Flushes -/

/-- How a flush changes the state cells `old` of instances: it keeps some of them, and the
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

/-- What a flush does to the state: it adds state cells. -/
structure Went (st st' : St V) (own own' : List Nat) : Prop where
  cells : ∃ vs, st'.cells = st.cells ++ vs
  own : Upd own own' st.cells.length st'.cells.length

theorem Grew.went {st st' : St V} {own : List Nat} (h : Grew st st' own) (o : List Nat) :
    Went st st' o own := by
  obtain ⟨⟨vs, e1, rfl⟩⟩ := h
  exact ⟨⟨vs, e1⟩, by rw [e1, List.length_append]; exact .fresh ..⟩

theorem Went.trans {a b c : St V} {o1 o1' o2 o2' : List Nat} (h1 : Went a b o1 o1')
    (h2 : Went b c o2 o2') : Went a c (o1 ++ o2) (o1' ++ o2') := by
  obtain ⟨v1, e1⟩ := h1.cells
  obtain ⟨v2, e2⟩ := h2.cells
  exact ⟨⟨v1 ++ v2, by rw [e2, e1, List.append_assoc]⟩, h1.own.append h2.own⟩

theorem Went.agree {a b : St V} {o o' l : List Nat} (h : Went a b o o')
    (hl : ∀ c ∈ l, c < a.cells.length) : Agree a.cells b.cells l := by
  obtain ⟨v, e⟩ := h.cells; rw [e]; exact .append hl v

theorem Went.lt {a b : St V} {o o' : List Nat} (h : Went a b o o')
    (hl : ∀ c ∈ o, c < a.cells.length) : ∀ c ∈ o', c < b.cells.length := fun c hc =>
  (h.own.mem c hc).elim (fun h' => Nat.lt_of_lt_of_le (hl c h') h.own.le) (·.2)

theorem Went.keep (st : St V) (o : List Nat) : Went st st o o := ⟨⟨[], by simp⟩, .refl ..⟩

/-- The fragments below a node that is not a block whose branch changes are the same, position by position. -/
theorem parts_stable {σ σ' : List V} {own : Own} {sc : Sc V} {nd : Nd V} {hd hd' : Hd V}
    {ps ps' : List (Sc V × List (Nd V))} (h : resolve O P σ own sc nd = .ok (hd, ps))
    (h' : resolve O P σ' own sc nd = .ok (hd', ps')) (hk : hd'.key = hd.key) :
    ∀ (j : Nat) (p p' : Sc V × List (Nd V)), ps[j]? = some p → ps'[j]? = some p' → p = p' := by
  have same : ∀ {l : List (Sc V × List (Nd V))}, ps = l → ps' = l → ∀ (j : Nat) (p p' : Sc V × List (Nd V)),
      ps[j]? = some p → ps'[j]? = some p' → p = p' := by
    rintro l rfl rfl j p p' h1 h2; rw [h1] at h2; exact Option.some.inj h2
  cases nd with
  | text s | snippet _ _ _ | frag _ _ _ =>
    simp only [resolve] at h h'; cases h; cases h'; exact same rfl rfl
  | expr e =>
    simp only [resolve] at h h'
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨v, -, h'⟩ := E.bind_ok h'; cases E.pure_ok h'; exact same rfl rfl
  | el tag attrs lets acts kids =>
    simp only [resolve] at h h'
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨v, -, h'⟩ := E.bind_ok h'; cases E.pure_ok h'; exact same rfl rfl
  | ifb t a b =>
    simp only [resolve] at h h'
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨w, -, h'⟩ := E.bind_ok h'; cases E.pure_ok h'
    have : O.truthy v = O.truthy w := by
      simp only [Hd.key, Option.some.injEq] at hk
      cases a1 : O.truthy v <;> cases a2 : O.truthy w <;> simp [a1, a2] at hk ⊢
    exact same rfl (by rw [this])
  | each coll ctx body =>
    simp only [resolve] at h h'
    obtain ⟨v, -, h⟩ := E.bind_ok h; cases E.pure_ok h
    obtain ⟨w, -, h'⟩ := E.bind_ok h'; cases E.pure_ok h'
    intro j p p' h1 h2
    rw [List.getElem?_map] at h1 h2
    obtain ⟨i, e1, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨i', e2, rfl⟩ := Option.map_eq_some_iff.1 h2
    rw [List.getElem?_eq_some_iff] at e1 e2
    obtain ⟨_, e1⟩ := e1; obtain ⟨_, e2⟩ := e2
    rw [List.getElem_range] at e1 e2
    rw [← e1, ← e2]
  | comp k attrs lets kids =>
    simp only [resolve] at h h'
    split at h
    · split at h
      · split at h'
        · rename_i _ _ e1 _ _ _ e2
          rw [e1] at e2; cases e2; cases h; split at h' <;> cases h' <;> exact same rfl rfl
        · cases h'
      · cases h
    · cases h
  | slot attrs lets kids =>
    simp only [resolve] at h h'
    split at h <;> cases h <;> rename_i e <;> rw [e] at h' <;> cases h' <;> exact same rfl rfl
  | render x opt args =>
    simp only [resolve] at h h'
    split at h
    · rename_i e; cases h; rw [e] at h'; cases h'; exact same rfl rfl
    · cases h
    · obtain ⟨v, -, h⟩ := E.bind_ok h
      split at h
      · cases E.pure_ok h; intro j p p' h1; simp at h1
      · cases h

/-- The instances `xs` are those of the fragments at the same positions of `ps`, for some values of the state
    cells. -/
def Aligned (O : Ops V) (P : List (Comp V)) (ps : List (Sc V × List (Nd V))) (xs : List (In V)) : Prop :=
  ∀ (j : Nat) (p : Sc V × List (Nd V)) (ks : List (In V)), ps[j]? = some p → xs[j]? = some (.fr ks) →
    ∃ σ0, shL O P σ0 p.1 p.2 ks

theorem shPs_length {σ : List V} : ∀ {ps : List (Sc V × List (Nd V))} {xs : List (In V)},
    shPs O P σ ps xs → xs.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [shPs] at h
  | _ :: _, [], h => by simp only [shPs] at h
  | _ :: _, .node _ _ _ _ :: _, h => by simp only [shPs] at h
  | _ :: ps, .fr _ :: xs, h => by simp only [shPs] at h; simp [shPs_length h.2]

theorem shPs_aligned {σ : List V} : ∀ {ps : List (Sc V × List (Nd V))} {xs : List (In V)},
    shPs O P σ ps xs → Aligned O P ps xs
  | [], _, _ => fun _ _ _ h => by simp at h
  | _ :: _, [], _ => fun _ _ _ _ h => by simp at h
  | _ :: _, .node _ _ _ _ :: _, h => by simp only [shPs] at h
  | (sc, ns) :: ps, .fr ks :: xs, h => by
    simp only [shPs] at h
    intro j p ks' h1 h2
    cases j with
    | zero => simp at h1 h2; subst h1; subst h2; exact ⟨σ, h.1⟩
    | succ j => simp at h1 h2; exact shPs_aligned h.2 j p ks' h1 h2

/-- A flush gives instances that show the present values of the state cells, whatever they were before. -/
theorem flush_spec (n : Nat) :
    (∀ (sc : Sc V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      (∀ c ∈ scCells sc, c < st.cells.length) → (∀ c ∈ ownedL xs, c < st.cells.length) →
      (∃ σ0, shL O P σ0 sc ns xs) → uL O P n sc ns xs st = .ok (xs', st') →
      shL O P st'.cells sc ns xs' ∧ Went st st' (ownedL xs) (ownedL xs')) ∧
    (∀ (sc : Sc V) (nd : Nd V) (x x' : In V) (st st' : St V),
      (∀ c ∈ scCells sc, c < st.cells.length) → (∀ c ∈ owned x, c < st.cells.length) →
      (∃ σ0, shN O P σ0 sc nd x) → uN O P n sc nd x st = .ok (x', st') →
      shN O P st'.cells sc nd x' ∧ Went st st' (owned x) (owned x')) ∧
    (∀ (ps : List (Sc V × List (Nd V))) (xs xs' : List (In V)) (st st' : St V),
      (∀ p ∈ ps, ∀ c ∈ scCells p.1, c < st.cells.length) → (∀ c ∈ ownedL xs, c < st.cells.length) →
      Aligned O P ps xs → uPs O P n ps xs st = .ok (xs', st') →
      shPs O P st'.cells ps xs' ∧ Went st st' (ownedL xs) (ownedL xs')) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [uL, uN, uPs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun sc ns xs xs' st st' hb ho hs h => ?_, fun sc nd x x' st st' hb ho hs h => ?_,
      fun ps xs xs' st st' hb ho hs h => ?_⟩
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
          obtain ⟨σ0, hs⟩ := hs
          simp only [shL] at hs
          have o1 := fun c hc => ho c (List.mem_append_left _ hc)
          obtain ⟨a1, a2⟩ := i2 _ _ _ _ _ _ hb o1 ⟨σ0, hs.1⟩ h1
          have hb' := fun c hc => Nat.lt_of_lt_of_le (hb c hc) a2.own.le
          obtain ⟨b1, b2⟩ := i1 _ _ _ _ _ _ hb'
            (fun c hc => Nat.lt_of_lt_of_le (ho c (List.mem_append_right _ hc)) a2.own.le) ⟨σ0, hs.2⟩ h2
          simp only [shL, ownedL]
          exact ⟨⟨shN_congr x1 sc nd (b2.agree hb') (b2.agree (a2.lt o1)) a1, b1⟩, a2.trans b2⟩
    · cases x with
      | fr ks => simp only [uN] at h; cases h
      | node id hd own ps =>
        simp only [uN] at h
        obtain ⟨⟨hd', parts⟩, h1, h⟩ := E.bind_ok h
        simp only [owned] at ho
        obtain ⟨σ0, hs⟩ := hs
        simp only [shN] at hs
        obtain ⟨⟨parts0, s1, s2⟩, s3⟩ := hs
        have hb2 : ∀ p ∈ parts, ∀ c ∈ scCells p.1, c < st.cells.length := fun p hp c hc =>
          (resolve_cells h1 p hp c hc).elim (hb c) (fun h => ho c (List.mem_append_left _ h))
        have key : ∃ ps', x' = .node id hd' own ps' ∧ shPs O P st'.cells parts ps' ∧
            Went st st' (ownedL ps) (ownedL ps') := by
          split at h
          · rename_i hk
            obtain ⟨⟨ps', st1⟩, h2, h⟩ := E.bind_ok h
            cases E.pure_ok h
            have al : Aligned O P parts ps := fun j p ks e1 e2 => by
              have hl : ∃ p0, parts0[j]? = some p0 := by
                have := shPs_length s2
                rw [List.getElem?_eq_some_iff] at e2
                exact ⟨_, List.getElem?_eq_getElem (this ▸ e2.1)⟩
              obtain ⟨p0, e0⟩ := hl
              rw [← parts_stable s1 h1 hk j p0 p e0 e1]
              exact shPs_aligned s2 j p0 ks e0 e2
            exact ⟨_, rfl, i3 _ _ _ _ _ hb2 (fun c hc => ho c (List.mem_append_right _ hc)) al h2⟩
          · obtain ⟨⟨ps', st1⟩, h2, h⟩ := E.bind_ok h
            cases E.pure_ok h
            obtain ⟨b1, b2⟩ := (mount_spec n).2.2 _ _ _ _ hb2 h2
            exact ⟨_, rfl, b1, b2.went _⟩
        obtain ⟨ps', rfl, b1, b2⟩ := key
        simp only [shN, owned]
        exact ⟨⟨⟨parts, (resolve_congr (b2.agree hb) nd).symm.trans h1, b1⟩, s3⟩,
          (Went.keep st own.cells).trans b2⟩
    · cases ps with
      | nil =>
        simp only [uPs] at h; cases h
        exact ⟨by simp only [shPs], ⟨⟨[], by simp⟩, .drop ..⟩⟩
      | cons p ps =>
        obtain ⟨sc, ns⟩ := p
        cases xs with
        | nil =>
          simp only [uPs] at h
          obtain ⟨b1, b2⟩ := (mount_spec n).2.2 _ _ _ _ hb h
          exact ⟨b1, b2.went _⟩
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
            obtain ⟨a1, a2⟩ := i1 _ _ _ _ _ _ (hb _ (.head _)) o1 (hs 0 _ _ rfl rfl) h1
            have hb' := fun p hp c hc => Nat.lt_of_lt_of_le (hb p hp c hc) a2.own.le
            obtain ⟨b1, b2⟩ := i3 _ _ _ _ _ (fun p hp => hb' p (.tail _ hp))
              (fun c hc => Nat.lt_of_lt_of_le (ho c (List.mem_append_right _ hc)) a2.own.le)
              (fun j p ks e1 e2 => hs (j + 1) p ks (by simpa using e1) (by simpa using e2)) h2
            simp only [shPs, ownedL, owned]
            exact ⟨⟨shL_congr ks1 sc ns (b2.agree (hb' _ (.head _))) (b2.agree (a2.lt o1)) a1, b1⟩,
              a2.trans b2⟩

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

theorem top_cells : scCells (Sc.top : Sc V) = [] := by simp [Sc.top, scCells, scoCells, spCells, upCells]

theorem reach_good {attrs : List (Attr V)} {xs : List (In V)} {st : St V} (h : Reach O P attrs xs st) :
    shL O P st.cells Sc.top (root attrs) xs ∧ ∀ c ∈ ownedL xs, c < st.cells.length := by
  induction h with
  | mount h =>
    obtain ⟨a, b⟩ := (mount_spec _).1 _ _ _ _ _ (by simp [top_cells]) h
    exact ⟨a, fun c hc => (b.own_lt c hc).2⟩
  | flush ws _ h ih =>
    obtain ⟨a, b⟩ := (flush_spec _).1 _ _ _ _ _ _ (by simp [top_cells])
      (by rw [write_length]; exact ih.2) ⟨_, ih.1⟩ h
    exact ⟨a, b.lt (by rw [write_length]; exact ih.2)⟩

/-- In every reachable state the instances show the present values of the state cells. -/
theorem reach_shows {attrs : List (Attr V)} {xs : List (In V)} {st : St V} (h : Reach O P attrs xs st) :
    shL O P st.cells Sc.top (root attrs) xs := (reach_good h).1

end

end SvelteRender.Pkg91AnnexBLegacy12
