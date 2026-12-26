/-
  Annex D.6 (SvelteRender), work package 11-bindings-07: the binding groups of a page whose members come and go.

  * `Grp`: a binding group: its key, its members, and whether a sort is due at the next microtask.
  * `St`: the group bindings of the page in document order, the groups, the checked property of each element, and the bound places.
  * `render`: a flush after which the document has the given group bindings: the ones that are gone are removed from their
    groups (step 6 of sec-bindgroup), the new ones are appended (step 2).
  * `micro`: the microtask that sorts the groups that got a member (step 2).
  * `toggle`: the user clicks an element (step 3). `flush`: the binding effects (step 5).
  * `Inv`: what holds in every state that a run reaches (`run_inv`).

  The command `bindings-groups` (`Pkg11Bindings07Command.lean`) runs `run`.
-/
import SvelteRender.Pkg11Bindings07

namespace SvelteRender.Pkg11Bindings07

open SvelteRender.Pkg11Bindings05

variable {V : Type}

/-! ## The machine -/

/-- A binding group (sec-bind-group-identity): `members` are elements in the order of the Array of step 2 of sec-bindgroup;
    `pending` holds from the addition of a member to the next microtask. -/
structure Grp where
  key : Key
  members : List Nat
  pending : Bool
  deriving DecidableEq, Repr

/-- The state of a page (see the header). -/
structure St (V : Type) where
  doc : List (Occ V)
  groups : List Grp
  checked : Nat → Bool
  vars : Nat → V

/-- Appends an element to the group with the key `k`, which is created if there is none (step 2 of sec-bindgroup). -/
def insert (k : Key) (u : Nat) : List Grp → List Grp
  | [] => [⟨k, [u], true⟩]
  | g :: gs => if g.key = k then ⟨g.key, g.members ++ [u], true⟩ :: gs else g :: insert k u gs

/-- The members of the group with the key `k`. -/
def look (gs : List Grp) (k : Key) : List Nat := ((gs.find? (fun g => decide (g.key = k))).map (·.members)).getD []

/-- Whether a sort of the group with the key `k` is due. -/
def pend (gs : List Grp) (k : Key) : Bool := ((gs.find? (fun g => decide (g.key = k))).map (·.pending)).getD false

/-- Whether `o` is a group binding of the document `doc`. A group binding never changes its group: an element with another key is
    another group binding. -/
def isIn (doc : List (Occ V)) (o : Occ V) : Bool := doc.any (fun p => p.uid == o.uid && decide (p.key = o.key))

/-- The group bindings that are set up when the document changes from `doc` to `doc'`. -/
def added (doc doc' : List (Occ V)) : List (Occ V) := doc'.filter (fun o => !isIn doc o)

/-- Whether the group binding of the element `u` is not destroyed when the document changes. -/
def stays (doc doc' : List (Occ V)) (u : Nat) : Bool := doc'.any (fun o => o.uid == u && isIn doc o)

/-- A document in which no element occurs twice. -/
def Uniq (doc : List (Occ V)) : Prop := (doc.map (·.uid)).Nodup

instance (doc : List (Occ V)) : Decidable (Uniq doc) := inferInstanceAs (Decidable (List.Nodup _))

/-- A flush that changes the document (bind.group.member-removal, step 2 and step 6 of sec-bindgroup). A list in which an element
    occurs twice is no document and is ignored. -/
def render (doc' : List (Occ V)) (s : St V) : St V :=
  if Uniq doc' then
    { s with
      doc := doc'
      groups := (added s.doc doc').foldl (fun gs o => insert o.key o.uid gs)
        (s.groups.map (fun g => { g with members := g.members.filter (stays s.doc doc') })) }
  else s

/-- The position of an element in the document. -/
def pos (doc : List (Occ V)) (u : Nat) : Nat := doc.findIdx (fun o => o.uid == u)

/-- The microtask of step 2 of sec-bindgroup (bind.group.order): sorts the members of the groups that got one. -/
def micro (s : St V) : St V :=
  { s with groups := s.groups.map (fun g =>
      if g.pending then ⟨g.key, g.members.mergeSort (fun a b => decide (pos s.doc a ≤ pos s.doc b)), false⟩ else g) }

/-- The group value of an element. -/
def gvOf (J : JsOps V) (doc : List (Occ V)) (u : Nat) : V := ((doc.find? (fun o => o.uid == u)).map (·.gv)).getD J.undef

/-- The elements of the Array that a `change` event of the checkbox `o` assigns (step 3.b of sec-bindgroup, bind.group.checkbox): the
    group values of the checked members in member order, without duplicates, and without the group value of `o` if it is not
    checked. -/
def vals (J : JsOps V) (s : St V) (o : Occ V) : List V :=
  let vs := dedup J (((look s.groups o.key).filter s.checked).map (gvOf J s.doc))
  if s.checked o.uid then vs else vs.filter (fun v => !J.sameValueZero o.gv v)

/-- The value that a `change` event of `o` assigns (step 3 of sec-bindgroup). -/
def changeValue (J : JsOps V) (s : St V) (o : Occ V) : V := if o.box then J.arr (vals J s o) else o.gv

/-- The user clicks the element `u`: a checkbox changes its checked property, a radio button gets checked, and if the property
    changed, the `change` event assigns to the bound place. -/
def toggle (J : JsOps V) (u : Nat) (s : St V) : St V :=
  match s.doc.find? (fun o => o.uid == u) with
  | none => s
  | some o =>
    if !o.box && s.checked u then s else
      let s' := { s with checked := upd s.checked u (!s.checked u) }
      { s' with vars := upd s'.vars o.loc (changeValue J s' o) }

/-- The binding effects (step 5 of sec-bindgroup). -/
def flush (J : JsOps V) (s : St V) : St V :=
  { s with checked := fun u => match s.doc.find? (fun o => o.uid == u) with
      | some o => if o.box then J.toBool (s.vars o.loc) && J.includes (s.vars o.loc) o.gv else J.same o.gv (s.vars o.loc)
      | none => s.checked u }

/-- A step of a program with its user. -/
inductive Step (V : Type) where
  | render (doc : List (Occ V))
  | micro
  | flush
  | toggle (u : Nat)
  | assign (loc : Nat) (v : V)

/-- One step. -/
def step (J : JsOps V) (s : St V) : Step V → St V
  | .render doc => render doc s
  | .micro => micro s
  | .flush => flush J s
  | .toggle u => toggle J u s
  | .assign l v => { s with vars := upd s.vars l v }

/-- A run. -/
def run (J : JsOps V) (s : St V) (sts : List (Step V)) : St V := sts.foldl (step J) s

/-- The page before it is mounted. -/
def start (vars : Nat → V) : St V := ⟨[], [], fun _ => false, vars⟩

/-! ## Lemmas on groups -/

theorem look_insert (k : Key) (u : Nat) (k' : Key) : ∀ gs : List Grp,
    look (insert k u gs) k' = (if k = k' then look gs k' ++ [u] else look gs k')
  | [] => by by_cases h : k = k' <;> simp [insert, look, h]
  | g :: gs => by
    unfold insert
    have ih := look_insert k u k' gs
    unfold look at ih ⊢
    by_cases h : g.key = k
    · subst h
      by_cases h' : g.key = k' <;> simp [h']
    · rw [ite_eq_right h]
      by_cases h' : g.key = k'
      · have : ¬ k = k' := fun e => h (h'.trans e.symm)
        simp [h', this]
      · simp only [List.find?_cons, h', decide_false]
        exact ih

theorem pend_insert (k : Key) (u : Nat) (k' : Key) : ∀ gs : List Grp,
    pend (insert k u gs) k' = (decide (k = k') || pend gs k')
  | [] => by by_cases h : k = k' <;> simp [insert, pend, h]
  | g :: gs => by
    unfold insert
    have ih := pend_insert k u k' gs
    unfold pend at ih ⊢
    by_cases h : g.key = k
    · subst h
      by_cases h' : g.key = k' <;> simp [h']
    · rw [ite_eq_right h]
      by_cases h' : g.key = k'
      · have : ¬ k = k' := fun e => h (h'.trans e.symm)
        simp [h', this]
      · simp only [List.find?_cons, h', decide_false]
        exact ih

theorem keys_insert (k : Key) (u : Nat) : ∀ gs : List Grp, (gs.map (·.key)).Nodup →
    ((insert k u gs).map (·.key)).Nodup ∧ ∀ x ∈ (insert k u gs).map (·.key), x = k ∨ x ∈ gs.map (·.key)
  | [], _ => by simp [insert]
  | g :: gs, h => by
    unfold insert
    rw [List.map_cons, List.nodup_cons] at h
    split
    · exact ⟨List.nodup_cons.mpr h, fun x hx => .inr hx⟩
    · rename_i hk
      obtain ⟨h1, h2⟩ := keys_insert k u gs h.2
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, fun x hx => ?_⟩
      · rcases h2 _ hm with e | e
        · exact hk e
        · exact h.1 e
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr List.mem_cons_self
        · rcases h2 _ hx with e | e
          · exact .inl e
          · exact .inr (List.mem_cons_of_mem _ e)

/-- A map on the groups that keeps the keys. -/
theorem find_map (f : Grp → Grp) (hf : ∀ g, (f g).key = g.key) (k : Key) : ∀ gs : List Grp,
    (gs.map f).find? (fun g => decide (g.key = k)) = (gs.find? (fun g => decide (g.key = k))).map f
  | [] => rfl
  | g :: gs => by
    rw [List.map_cons, List.find?_cons, List.find?_cons, hf g]
    split
    · rfl
    · exact find_map f hf k gs

theorem look_filter (p : Nat → Bool) (gs : List Grp) (k : Key) :
    look (gs.map (fun g => { g with members := g.members.filter p })) k = (look gs k).filter p := by
  unfold look
  rw [find_map (fun g => { g with members := g.members.filter p }) (fun _ => rfl)]
  cases gs.find? (fun g => decide (g.key = k)) <;> rfl

theorem pend_filter (p : Nat → Bool) (gs : List Grp) (k : Key) :
    pend (gs.map (fun g => { g with members := g.members.filter p })) k = pend gs k := by
  unfold pend
  rw [find_map (fun g => { g with members := g.members.filter p }) (fun _ => rfl)]
  cases gs.find? (fun g => decide (g.key = k)) <;> rfl

theorem look_inserts (k : Key) : ∀ (new : List (Occ V)) (gs : List Grp),
    look (new.foldl (fun gs o => insert o.key o.uid gs) gs) k =
      look gs k ++ (new.filter (fun o => decide (o.key = k))).map (·.uid)
  | [], gs => by simp
  | o :: new, gs => by
    rw [List.foldl_cons, look_inserts k new, look_insert]
    by_cases h : o.key = k <;> simp [h]

theorem pend_inserts (k : Key) : ∀ (new : List (Occ V)) (gs : List Grp),
    pend (new.foldl (fun gs o => insert o.key o.uid gs) gs) k = (new.any (fun o => decide (o.key = k)) || pend gs k)
  | [], gs => by simp
  | o :: new, gs => by
    rw [List.foldl_cons, pend_inserts k new, pend_insert, List.any_cons]
    cases decide (o.key = k) <;> simp

theorem keys_inserts : ∀ (new : List (Occ V)) (gs : List Grp), (gs.map (·.key)).Nodup →
    ((new.foldl (fun gs o => insert o.key o.uid gs) gs).map (·.key)).Nodup
  | [], _, h => h
  | o :: new, gs, h => keys_inserts new _ (keys_insert o.key o.uid gs h).1

theorem look_of_mem {gs : List Grp} (h : (gs.map (·.key)).Nodup) {g : Grp} (hg : g ∈ gs) : look gs g.key = g.members := by
  induction gs with
  | nil => cases hg
  | cons g' gs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    unfold look
    rw [List.find?_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · have : ¬ g'.key = g.key := fun e => h.1 (e ▸ List.mem_map_of_mem hg)
      simp only [this, decide_false]
      exact ih h.2 hg

theorem mem_of_look {gs : List Grp} {k : Key} {u : Nat} (h : u ∈ look gs k) : ∃ g ∈ gs, g.key = k ∧ u ∈ g.members := by
  unfold look at h
  cases hf : gs.find? (fun g => decide (g.key = k)) with
  | none => simp [hf] at h
  | some g =>
    have := List.find?_some hf
    exact ⟨g, List.mem_of_find?_eq_some hf, of_decide_eq_true this, by simpa [hf] using h⟩

/-! ## Lemmas on documents -/

theorem uniq_eq {doc : List (Occ V)} (h : Uniq doc) {a b : Occ V} (ha : a ∈ doc) (hb : b ∈ doc) (e : a.uid = b.uid) : a = b := by
  induction doc with
  | nil => cases ha
  | cons o doc ih =>
    unfold Uniq at h ih
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with e1 | h1 <;> rcases List.mem_cons.mp hb with e2 | h2
    · rw [e1, e2]
    · exact absurd (List.mem_map_of_mem (f := (·.uid)) h2) (by rw [← e, e1]; exact h.1)
    · exact absurd (List.mem_map_of_mem (f := (·.uid)) h1) (by rw [e, e2]; exact h.1)
    · exact ih h.2 h1 h2

theorem find_uid {doc : List (Occ V)} (h : Uniq doc) {o : Occ V} (ho : o ∈ doc) :
    doc.find? (fun p => p.uid == o.uid) = some o := by
  cases hf : doc.find? (fun p => p.uid == o.uid) with
  | none => exact absurd (List.find?_eq_none.mp hf o ho) (by simp)
  | some p =>
    have := List.find?_some hf
    rw [uniq_eq h (List.mem_of_find?_eq_some hf) ho (by simpa using this)]

/-- The members that the group with the key `k` has in the document, in document order. -/
def docOrder (doc : List (Occ V)) (k : Key) : List Nat := (doc.filter (fun o => decide (o.key = k))).map (·.uid)

theorem mem_docOrder {doc : List (Occ V)} {k : Key} {u : Nat} : u ∈ docOrder doc k ↔ ∃ o ∈ doc, o.uid = u ∧ o.key = k := by
  simp only [docOrder, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨o, h, e⟩ => ⟨o, h.1, e, h.2⟩, fun ⟨o, h, e, e'⟩ => ⟨o, ⟨h, e'⟩, e⟩⟩

theorem docOrder_nodup {doc : List (Occ V)} (h : Uniq doc) (k : Key) : (docOrder doc k).Nodup :=
  List.Nodup.sublist (List.filter_sublist.map _) h

theorem isIn_iff {doc : List (Occ V)} {o : Occ V} : isIn doc o = true ↔ ∃ p ∈ doc, p.uid = o.uid ∧ p.key = o.key := by
  simp [isIn]

theorem stays_iff {doc doc' : List (Occ V)} (h : Uniq doc) {p : Occ V} (hp : p ∈ doc) :
    stays doc doc' p.uid = true ↔ ∃ o ∈ doc', o.uid = p.uid ∧ o.key = p.key := by
  unfold stays
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, h'⟩
    rw [Bool.and_eq_true, isIn_iff, beq_iff_eq] at h'
    obtain ⟨e, q, hq, e1, e2⟩ := h'
    rw [uniq_eq h hq hp (e1.trans e)] at e2
    exact ⟨o, ho, e, e2.symm⟩
  · rintro ⟨o, ho, e, e'⟩
    exact ⟨o, ho, by rw [Bool.and_eq_true, isIn_iff, beq_iff_eq]; exact ⟨e, p, hp, e.symm, e'.symm⟩⟩

/-! ## The invariant -/

/-- What holds in every state of a run: no element is twice in the document, no two groups have one key, and the members of a group are the
    group bindings of the document with its key, each once. -/
structure Inv (s : St V) : Prop where
  uniq : Uniq s.doc
  keys : (s.groups.map (·.key)).Nodup
  nodup : ∀ k, (look s.groups k).Nodup
  mem : ∀ k u, u ∈ look s.groups k ↔ ∃ o ∈ s.doc, o.uid = u ∧ o.key = k

theorem inv_start (vars : Nat → V) : Inv (start vars) :=
  ⟨by simp [Uniq, start], by simp [start], fun k => by simp [start, look], fun k u => by simp [start, look]⟩

/-- The members of a group after the document has changed: those that stay, then the new ones. -/
theorem look_render {s : St V} {doc' : List (Occ V)} (h' : Uniq doc') (k : Key) :
    look (render doc' s).groups k = (look s.groups k).filter (stays s.doc doc') ++ docOrder (added s.doc doc') k := by
  rw [render, ite_eq_left h']
  show look (List.foldl _ _ _) k = _
  rw [look_inserts, look_filter]
  rfl

theorem inv_render {s : St V} (h : Inv s) (doc' : List (Occ V)) : Inv (render doc' s) := by
  by_cases h' : Uniq doc'
  case neg => rw [render, ite_eq_right h']; exact h
  have hd : (render doc' s).doc = doc' := by rw [render, ite_eq_left h']
  have hm : ∀ k u, u ∈ look (render doc' s).groups k ↔ ∃ o ∈ (render doc' s).doc, o.uid = u ∧ o.key = k := by
    intro k u
    rw [look_render h', hd, List.mem_append, List.mem_filter, h.mem, mem_docOrder]
    constructor
    · rintro (⟨⟨p, hp, rfl, rfl⟩, hs⟩ | ⟨o, ho, e⟩)
      · exact (stays_iff h.uniq hp).mp hs
      · exact ⟨o, (List.mem_filter.mp ho).1, e⟩
    · rintro ⟨o, ho, rfl, rfl⟩
      by_cases hi : isIn s.doc o = true
      · obtain ⟨p, hp, e1, e2⟩ := isIn_iff.mp hi
        exact .inl ⟨⟨p, hp, e1, e2⟩, e1 ▸ (stays_iff h.uniq hp).mpr ⟨o, ho, e1.symm, e2.symm⟩⟩
      · exact .inr ⟨o, List.mem_filter.mpr ⟨ho, by simpa using hi⟩, rfl, rfl⟩
  refine ⟨by rw [hd]; exact h', ?_, fun k => ?_, hm⟩
  · rw [render, ite_eq_left h']
    apply keys_inserts
    simpa [List.map_map, Function.comp_def] using h.keys
  · rw [look_render h', List.nodup_append]
    have ha : Uniq (added s.doc doc') := List.Nodup.sublist (List.filter_sublist.map _) h'
    refine ⟨(h.nodup k).sublist List.filter_sublist, docOrder_nodup ha k, ?_⟩
    rintro u hu v hv rfl
    obtain ⟨hu, hs⟩ := List.mem_filter.mp hu
    obtain ⟨p, hp, rfl, rfl⟩ := (h.mem k u).mp hu
    obtain ⟨o, ho, e1, e2⟩ := mem_docOrder.mp hv
    obtain ⟨_, hn⟩ := List.mem_filter.mp ho
    rw [isIn_iff.mpr ⟨p, hp, e1.symm, e2.symm⟩] at hn
    simp at hn

theorem look_micro (s : St V) (k : Key) :
    look (micro s).groups k =
      if pend s.groups k then (look s.groups k).mergeSort (fun a b => decide (pos s.doc a ≤ pos s.doc b))
      else look s.groups k := by
  unfold look pend micro
  dsimp only
  rw [find_map]
  · cases s.groups.find? (fun g => decide (g.key = k)) with
    | none => rfl
    | some g => cases hp : g.pending <;> simp [hp]
  · intro g; split <;> rfl

theorem look_micro_perm (s : St V) (k : Key) : (look (micro s).groups k).Perm (look s.groups k) := by
  rw [look_micro]
  split
  · exact List.mergeSort_perm _ _
  · exact .refl _

theorem inv_micro {s : St V} (h : Inv s) : Inv (micro s) := by
  refine ⟨h.uniq, ?_, fun k => (look_micro_perm s k).nodup_iff.mpr (h.nodup k), fun k u => ?_⟩
  · have : (micro s).groups.map (·.key) = s.groups.map (·.key) := by
      unfold micro
      dsimp only
      rw [List.map_map]
      apply List.map_congr_left
      intro g _
      simp only [Function.comp]
      split <;> rfl
    rw [this]; exact h.keys
  · rw [(look_micro_perm s k).mem_iff]; exact h.mem k u

theorem toggle_frame (J : JsOps V) (u : Nat) (s : St V) :
    (toggle J u s).doc = s.doc ∧ (toggle J u s).groups = s.groups := by
  unfold toggle
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem inv_of_frame {s t : St V} (h : Inv s) (h1 : t.doc = s.doc) (h2 : t.groups = s.groups) : Inv t :=
  ⟨h1 ▸ h.uniq, h2 ▸ h.keys, fun k => h2 ▸ h.nodup k, fun k u => by rw [h1, h2]; exact h.mem k u⟩

theorem inv_step (J : JsOps V) {s : St V} (h : Inv s) (st : Step V) : Inv (step J s st) := by
  cases st with
  | render doc => exact inv_render h doc
  | micro => exact inv_micro h
  | flush => exact inv_of_frame h rfl rfl
  | toggle u => exact inv_of_frame h (toggle_frame J u s).1 (toggle_frame J u s).2
  | assign l v => exact inv_of_frame h rfl rfl

theorem inv_run (J : JsOps V) : ∀ (sts : List (Step V)) {s : St V}, Inv s → Inv (run J s sts)
  | [], _, h => h
  | st :: sts, _, h => inv_run J sts (inv_step J h st)

/-- **The groups of every page that a run reaches** partition the group bindings of the document by their keys. -/
theorem run_inv (J : JsOps V) (vars : Nat → V) (sts : List (Step V)) : Inv (run J (start vars) sts) :=
  inv_run J sts (inv_start vars)

end SvelteRender.Pkg11Bindings07
