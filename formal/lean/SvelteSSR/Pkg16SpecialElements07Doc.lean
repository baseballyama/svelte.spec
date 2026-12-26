/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: how operations on the document act on the nodes of
  instances.

  An operation acts on each node of the document by itself (`homF`), so operations that name none of the nodes of a
  part of the document leave that part alone (`homs_frame`). `Upd v n v' ops n'` says that the operations `ops`
  turn what the instances `v` show, wherever it is, into what `v'` show, at the same places, with new identities from
  `n` to `n'`, and that the new head content is what they append. `Upd.trans`, `Upd.frame` and `Upd.wrap` compose it;
  `Layout` is the document of a page, and `Layout.step` its change by an update.
-/
import SvelteSSR.Pkg16SpecialElements07

namespace SvelteSSR.Pkg16SpecialElements07

/-! ## Lists of nodes -/

theorem erL_map (F : List DN) : erL F = F.map er := by
  induction F with
  | nil => rfl
  | cons x F ih => simp [erL, ih]

theorem erL_append (F G : List DN) : erL (F ++ G) = erL F ++ erL G := by simp [erL_map]

theorem idsF_append : ∀ (F G : List DN), idsF (F ++ G) = idsF F ++ idsF G
  | [], _ => rfl
  | x :: F, G => by simp [idsF, idsF_append F G]

theorem homF_append (op : Op) : ∀ (F G : List DN), homF op (F ++ G) = homF op F ++ homF op G
  | [], _ => rfl
  | x :: F, G => by simp [homF, homF_append op F G]

theorem shapeL_append : ∀ (a b : List Inst), shapeL (a ++ b) = shapeL a ++ shapeL b
  | [], _ => rfl
  | x :: F, G => by simp [shapeL, shapeL_append F G]

theorem segsL_append : ∀ (a b : List Inst), segsL (a ++ b) = segsL a ++ segsL b
  | [], _ => rfl
  | x :: F, G => by simp [segsL, segsL_append F G]

theorem idsL_append : ∀ (a b : List Inst), idsL (a ++ b) = idsL a ++ idsL b
  | [], _ => rfl
  | x :: F, G => by simp [idsL, idsL_append F G]

theorem duesL_append : ∀ (a b : List Inst), duesL (a ++ b) = duesL a ++ duesL b
  | [], _ => rfl
  | x :: F, G => by simp [duesL, duesL_append F G]

theorem pruneL_append : ∀ (a b : List D), pruneL (a ++ b) = pruneL a ++ pruneL b
  | [], _ => rfl
  | x :: F, G => by simp [pruneL, pruneL_append F G]

theorem Out.add_assoc (a b c : Out) : (a.add b).add c = a.add (b.add c) := by simp [Out.add]

theorem Out.add_nil (a : Out) : a.add {} = a := by simp [Out.add]

theorem Out.nil_add (a : Out) : Out.add {} a = a := by simp [Out.add]

/-! ## Operations -/

/-- What operations make of a part of the document. -/
def homs (l : List Op) (F : List DN) : List DN := l.foldl (fun F op => homF op F) F

/-- What operations append to `document.head`, after the operations that follow. -/
def tails : List Op → List DN
  | [] => []
  | op :: l => homs l op.tail ++ tails l

/-- The nodes that operations name. -/
def touches (l : List Op) : List Nat := l.flatMap Op.touch

theorem homs_nil_ops (F : List DN) : homs [] F = F := rfl

theorem homs_cons (op : Op) (l : List Op) (F : List DN) : homs (op :: l) F = homs l (homF op F) := rfl

theorem homs_append_ops (a b : List Op) (F : List DN) : homs (a ++ b) F = homs b (homs a F) := by
  simp [homs, List.foldl_append]

theorem homs_append : ∀ (l : List Op) (F G : List DN), homs l (F ++ G) = homs l F ++ homs l G
  | [], _, _ => rfl
  | op :: l, F, G => by simp only [homs_cons, homF_append, homs_append l]

theorem homs_nil : ∀ (l : List Op), homs l [] = []
  | [] => rfl
  | op :: l => by rw [homs_cons]; exact homs_nil l

theorem homs_flatMap {α : Type} (l : List Op) (f : α → List DN) : ∀ (xs : List α),
    homs l (xs.flatMap f) = xs.flatMap fun x => homs l (f x)
  | [] => homs_nil l
  | x :: xs => by simp only [List.flatMap_cons, homs_append, homs_flatMap l f xs]

theorem tails_append : ∀ (a b : List Op), tails (a ++ b) = homs b (tails a) ++ tails b
  | [], b => by simp [tails, homs_nil]
  | op :: a, b => by
    simp only [List.cons_append, tails, tails_append a b, homs_append, homs_append_ops, List.append_assoc]

theorem ops_eq : ∀ (l : List Op) (P : Doc), P.ops l = ⟨homs l P.head ++ tails l, homs l P.target, P.title⟩
  | [], P => by simp [Doc.ops, homs, tails]
  | op :: l, P => by
    have := ops_eq l (P.op op)
    simp only [Doc.ops, List.foldl_cons] at this ⊢
    rw [this]
    simp [Doc.op, homs_cons, homs_append, tails]

theorem at_frame (op : Op) (i : Nat) (x : DN) (h : i ∉ op.touch) : op.at_ i x = [x] := by
  cases op <;> simp_all [Op.at_, Op.touch]

mutual
theorem homT_frame (op : Op) : ∀ (x : DN), (∀ i ∈ op.touch, i ∉ idsT x) → homT op x = [x]
  | .text i s, h => by
    have hi : i ∉ op.touch := fun m => h i m (by simp [idsT])
    have : op.data i s = s := by cases op <;> simp_all [Op.data, Op.touch]
    simp only [homT, this]; exact at_frame op i _ hi
  | .com i s, h => by
    have hi : i ∉ op.touch := fun m => h i m (by simp [idsT])
    simp only [homT]; exact at_frame op i _ hi
  | .el i t as cs, h => by
    have hi : i ∉ op.touch := fun m => h i m (by simp [idsT])
    have : op.ats i as = as := by cases op <;> simp_all [Op.ats, Op.touch]
    simp only [homT, this, homF_frame op cs fun j m => fun hj => h j m (by simp [idsT, hj])]
    exact at_frame op i _ hi
theorem homF_frame (op : Op) : ∀ (F : List DN), (∀ i ∈ op.touch, i ∉ idsF F) → homF op F = F
  | [], _ => rfl
  | x :: F, h => by
    simp only [homF]
    rw [homT_frame op x fun i m hi => h i m (by simp [idsF, hi]), homF_frame op F fun i m hi => h i m (by simp [idsF, hi])]
    rfl
end

/-- **Operations leave alone what they do not name.** -/
theorem homs_frame : ∀ (l : List Op) (F : List DN), (∀ i ∈ touches l, i ∉ idsF F) → homs l F = F
  | [], _, _ => rfl
  | op :: l, F, h => by
    have h1 : ∀ i ∈ op.touch, i ∉ idsF F := fun i m => h i (by simp [touches, m])
    rw [homs_cons, homF_frame op F h1]
    exact homs_frame l F fun i m => h i (by
      simp only [touches, List.flatMap_cons, List.mem_append]; exact .inr m)

theorem homs_el : ∀ (l : List Op) (i : Nat) (t : Str) (as : List (Str × Str)) (cs : List DN), i ∉ touches l →
    homs l [.el i t as cs] = [.el i t as (homs l cs)]
  | [], _, _, _, _, _ => rfl
  | op :: l, i, t, as, cs, h => by
    have h1 : i ∉ op.touch := fun m => h (by simp [touches, m])
    have h2 : i ∉ touches l := fun m => h (by simp only [touches, List.flatMap_cons, List.mem_append]; exact .inr m)
    have : op.ats i as = as := by cases op <;> simp_all [Op.ats, Op.touch]
    have e : homF op [.el i t as cs] = [.el i t as (homF op cs)] := by
      simp only [homF, homT, this, at_frame op i _ h1, List.append_nil]
    rw [homs_cons, e, homs_el l i t as _ h2, homs_cons]

mutual
theorem homT_del (X : List Nat) : ∀ (x : DN), x.id ∈ X → homT (.del X) x = []
  | .text i s, h => by simp only [DN.id] at h; simp [homT, Op.at_, h]
  | .com i s, h => by simp only [DN.id] at h; simp [homT, Op.at_, h]
  | .el i _ _ _, h => by simp only [DN.id] at h; simp [homT, Op.at_, h]
end

theorem id_mem (x : DN) : x.id ∈ idsT x := by cases x <;> simp [DN.id, idsT]

theorem homF_del (X : List Nat) : ∀ (F : List DN), (∀ i ∈ idsF F, i ∈ X) → homF (.del X) F = []
  | [], _ => rfl
  | x :: F, h => by
    simp only [homF, homT_del X x (h _ (by simp [idsF, id_mem])), homF_del X F fun i m => h i (by simp [idsF, m])]
    rfl

/-! ## Views -/

/-- What instances have: their identities, the nodes at their position, and the contents of their `svelte:head` elements. -/
structure View where
  ids : List Nat
  shp : List DN
  sgs : List Seg

/-- Two parts side by side. -/
def View.add (a b : View) : View := ⟨a.ids ++ b.ids, a.shp ++ b.shp, a.sgs ++ b.sgs⟩

/-- The view of instances. -/
def view (is : List Inst) : View := ⟨idsL is, shapeL is, segsL is⟩

/-- The view of an instance of the kind `k` around `v`. -/
def Kind.on (k : Kind) (v : View) : View := ⟨k.ids ++ v.ids, k.wrap v.shp, k.sgs v.shp ++ v.sgs⟩

theorem view_append (a b : List Inst) : view (a ++ b) = (view a).add (view b) := by
  simp [view, View.add, idsL_append, shapeL_append, segsL_append]

theorem view_mk (k : Kind) (cs : List Inst) : view [.mk k cs] = k.on (view cs) := by
  simp [view, Kind.on, idsL, ids, shapeL, shape, segsL, segs]

theorem view_nil : view [] = ⟨[], [], []⟩ := rfl

/-- The identities of the nodes of head content. -/
def idsS (S : List Seg) : List Nat := S.flatMap fun g => idsF g.2

theorem idsS_append (S T : List Seg) : idsS (S ++ T) = idsS S ++ idsS T := by simp [idsS]

/-- A view is well formed: its identities are different, each node is there once, and the content of a `svelte:head`
    element has its closing comment. -/
structure View.OK (v : View) : Prop where
  nd : v.ids.Nodup
  cnt : ∀ x, (idsF v.shp ++ idsS v.sgs).count x ≤ v.ids.count x
  key : ∀ g ∈ v.sgs, g.1 ∈ idsF g.2

theorem cnt_mem {l m : List Nat} (h : ∀ x, l.count x ≤ m.count x) {x : Nat} (hx : x ∈ l) : x ∈ m := by
  have := List.count_pos_iff.2 hx
  exact List.count_pos_iff.1 (Nat.lt_of_lt_of_le this (h x))

theorem cnt_nodup {l m : List Nat} (h : ∀ x, l.count x ≤ m.count x) (hm : m.Nodup) : l.Nodup := by
  rw [List.nodup_iff_count] at hm ⊢
  exact fun x => Nat.le_trans (h x) (hm x)

theorem View.OK.shp {v : View} (h : v.OK) {x : Nat} (hx : x ∈ idsF v.shp) : x ∈ v.ids :=
  cnt_mem h.cnt (List.mem_append_left _ hx)

theorem View.OK.sgm {v : View} (h : v.OK) {g : Seg} (hg : g ∈ v.sgs) {x : Nat} (hx : x ∈ idsF g.2) : x ∈ v.ids :=
  cnt_mem h.cnt (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hx⟩))

theorem View.OK.sgk {v : View} (h : v.OK) {g : Seg} (hg : g ∈ v.sgs) : g.1 ∈ v.ids := h.sgm hg (h.key g hg)

theorem View.OK.sep {v : View} (h : v.OK) {g : Seg} (hg : g ∈ v.sgs) {x : Nat} (hx : x ∈ idsF g.2) : x ∉ idsF v.shp := by
  have := cnt_nodup h.cnt h.nd
  rw [List.nodup_append] at this
  exact fun m => this.2.2 x m x (List.mem_flatMap.2 ⟨g, hg, hx⟩) rfl

/-- The content of the `svelte:head` element whose closing comment is `a`; nothing if there is none. -/
def look (S : List Seg) (a : Nat) : List DN := S.flatMap fun g => if g.1 = a then g.2 else []

theorem look_append (S T : List Seg) (a : Nat) : look (S ++ T) a = look S a ++ look T a := by simp [look]

theorem look_none {S : List Seg} {a : Nat} (h : a ∉ S.map (·.1)) : look S a = [] := by
  simp only [look, List.flatMap_eq_nil_iff]
  intro g hg
  exact ite_eq_right fun (e : g.1 = a) => h (e ▸ List.mem_map_of_mem hg)

theorem nodup_seg {S : List Seg} (hk : ∀ g ∈ S, g.1 ∈ idsF g.2) (h : (idsS S).Nodup) {g : Seg} (hg : g ∈ S) : look S g.1 = g.2 := by
  induction S with
  | nil => cases hg
  | cons f S ih =>
    simp only [idsS, List.flatMap_cons] at h
    rw [List.nodup_append] at h
    have e : look (f :: S) g.1 = (if f.1 = g.1 then f.2 else []) ++ look S g.1 := by simp [look]
    rcases List.mem_cons.1 hg with rfl | hg'
    · rw [e, ite_eq_left rfl, look_none, List.append_nil]
      intro m
      obtain ⟨f', hf', e'⟩ := List.mem_map.1 m
      exact h.2.2 g.1 (hk g hg) g.1 (List.mem_flatMap.2 ⟨f', hf', e' ▸ hk f' (.tail _ hf')⟩) rfl
    · rw [e, ite_eq_right, List.nil_append]
      · exact ih (fun f hf => hk f (.tail _ hf)) h.2.1 hg'
      · intro e'
        exact h.2.2 g.1 (e' ▸ hk f (.head _)) g.1 (List.mem_flatMap.2 ⟨g, hg', hk g hg⟩) rfl

theorem View.OK.look {v : View} (h : v.OK) {g : Seg} (hg : g ∈ v.sgs) : look v.sgs g.1 = g.2 :=
  nodup_seg h.key (List.nodup_append.1 (cnt_nodup h.cnt h.nd)).2.1 hg

theorem ok_add {a b : View} (ha : a.OK) (hb : b.OK) (h : ∀ x ∈ a.ids, x ∉ b.ids) : (a.add b).OK where
  nd := by
    simp only [View.add]; rw [List.nodup_append]
    exact ⟨ha.nd, hb.nd, fun x hx y hy e => h x hx (e ▸ hy)⟩
  cnt x := by
    have h1 := ha.cnt x; have h2 := hb.cnt x
    simp only [View.add, idsF_append, idsS_append, List.count_append] at h1 h2 ⊢; omega
  key g hg := by
    rcases List.mem_append.1 hg with hg | hg
    · exact ha.key g hg
    · exact hb.key g hg

theorem wrap_cnt (k : Kind) (ds : List DN) (x : Nat) :
    (idsF (k.wrap ds)).count x + (idsS (k.sgs ds)).count x ≤ k.ids.count x + (idsF ds).count x := by
  cases k <;> simp only [Kind.wrap, Kind.sgs, Kind.ids, idsF, idsT, idsF_append, idsS, List.flatMap_cons, List.flatMap_nil, List.count_append,
    List.count_cons, List.count_nil, List.append_nil, List.cons_append, List.nil_append] <;> omega

theorem ok_on {k : Kind} {v : View} (hv : v.OK) (h : (k.ids ++ v.ids).Nodup) : (k.on v).OK where
  nd := h
  cnt x := by
    have h1 := hv.cnt x; have h2 := wrap_cnt k v.shp x
    simp only [Kind.on, idsS_append, List.count_append] at h1 h2 ⊢; omega
  key g hg := by
    rcases List.mem_append.1 hg with hg | hg
    · cases k <;> simp [Kind.sgs] at hg
      subst hg; simp [idsF_append, idsF, idsT]
    · exact hv.key g hg

mutual
theorem view_ok1 : ∀ (i : Inst), (ids i).Nodup → (view [i]).OK
  | .mk k cs, h => by
    rw [view_mk]
    simp only [ids] at h
    exact ok_on (view_ok cs (List.nodup_append.1 h).2.1) h
/-- The view of instances is well formed if their identities are different. -/
theorem view_ok : ∀ (is : List Inst), (idsL is).Nodup → (view is).OK
  | [], _ => ⟨List.nodup_nil, fun _ => Nat.le_refl _, fun _ h => by cases h⟩
  | i :: is, h => by
    simp only [idsL] at h
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 h
    have : view (i :: is) = (view [i]).add (view is) := view_append [i] is
    rw [this]
    exact ok_add (view_ok1 i h1) (view_ok is h2) fun x hx m => h3 x (by simpa [view, idsL] using hx) x m rfl
end

/-! ## Updates of views -/

/-- The operations `ops` turn the view `v` into `v'`: `shp` and `sg` say it for the nodes at the position and for each
    content of a `svelte:head` element, `new` for the new ones, which are appended. The operations name only nodes of `v` and new ones, whose
    identities are from `n` to `n'`. -/
structure Upd (v : View) (n : Nat) (v' : View) (ops : List Op) (n' : Nat) : Prop where
  le : n ≤ n'
  ok : v'.OK
  own : ∀ x ∈ v'.ids, x ∈ v.ids ∨ (n ≤ x ∧ x < n')
  tch : ∀ x ∈ touches ops, x ∈ v.ids ∨ (n ≤ x ∧ x < n')
  shp : homs ops v.shp = v'.shp
  sg : ∀ g ∈ v.sgs, homs ops g.2 = look v'.sgs g.1
  new : ∃ ns : List Nat, ns.Nodup ∧ (∀ a ∈ ns, n ≤ a ∧ a < n') ∧ tails ops = ns.flatMap (look v'.sgs) ∧
    ∀ g ∈ v'.sgs, g.1 ∈ ns ∨ g.1 ∈ v.sgs.map (·.1)

theorem Upd.refl {v : View} {n : Nat} (h : v.OK) : Upd v n v [] n where
  le := Nat.le_refl _
  ok := h
  own _ h := .inl h
  tch _ h := by simp [touches] at h
  shp := rfl
  sg g hg := (h.look hg).symm
  new := ⟨[], List.nodup_nil, by simp, rfl, fun g hg => .inr (List.mem_map_of_mem hg)⟩

theorem touches_append (a b : List Op) : touches (a ++ b) = touches a ++ touches b := by simp [touches]

/-- The operations of `u2` act on the contents that `u1` leaves. -/
theorem Upd.after {v1 v2 : View} {n1 n2 : Nat} {o2 : List Op} (h1 : v1.OK) (h : Upd v1 n1 v2 o2 n2)
    {a : Nat} (ha : a < n1) : homs o2 (look v1.sgs a) = look v2.sgs a := by
  by_cases hm : a ∈ v1.sgs.map (·.1)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
    rw [h1.look hg]; exact h.sg g hg
  · rw [look_none hm, homs_nil, look_none]
    intro m
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 m
    obtain ⟨ns, _, h3, _, h4⟩ := h.new
    rcases h4 g hg with h5 | h5
    · exact absurd (h3 _ h5).1 (Nat.not_le.2 ha)
    · exact hm h5

theorem Upd.trans {v v1 v2 : View} {n n1 n2 : Nat} {o1 o2 : List Op} (lt : ∀ x ∈ v.ids, x < n) (hv : v.OK)
    (h1 : Upd v n v1 o1 n1) (h2 : Upd v1 n1 v2 o2 n2) : Upd v n v2 (o1 ++ o2) n2 := by
  have l1 := h1.le; have l2 := h2.le
  refine ⟨Nat.le_trans l1 l2, h2.ok, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases h2.own x hx with h | h
    · rcases h1.own x h with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    · exact .inr ⟨by omega, h.2⟩
  · intro x hx
    rw [touches_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h1.tch x hx with h | h
      · exact .inl h
      · exact .inr ⟨h.1, by omega⟩
    · rcases h2.tch x hx with h | h
      · rcases h1.own x h with h | h
        · exact .inl h
        · exact .inr ⟨h.1, by omega⟩
      · exact .inr ⟨by omega, h.2⟩
  · rw [homs_append_ops, h1.shp, h2.shp]
  · intro g hg
    rw [homs_append_ops, h1.sg g hg]
    exact h2.after h1.ok (Nat.lt_of_lt_of_le (lt _ (hv.sgk hg)) l1)
  · obtain ⟨ns1, d1, r1, t1, c1⟩ := h1.new
    obtain ⟨ns2, d2, r2, t2, c2⟩ := h2.new
    refine ⟨ns1 ++ ns2, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨d1, d2, fun a ha b hb e => by have := r1 a ha; have := r2 b hb; omega⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · have := r1 a ha; omega
      · have := r2 a ha; omega
    · rw [tails_append, t1, t2, List.flatMap_append, homs_flatMap]
      congr 1
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      exact List.map_congr_left fun a ha => h2.after h1.ok (r1 a ha).2
    · intro g hg
      rcases c2 g hg with h | h
      · exact .inl (List.mem_append_right _ h)
      · obtain ⟨g1, hg1, e⟩ := List.mem_map.1 h
        rcases c1 g1 hg1 with h | h
        · exact .inl (List.mem_append_left _ (e ▸ h))
        · exact .inr (e ▸ h)

theorem tch_out {v : View} {n n' : Nat} {ops : List Op} (h : ∀ x ∈ touches ops, x ∈ v.ids ∨ (n ≤ x ∧ x < n')) {l : List Nat}
    (h1 : ∀ x ∈ l, x ∉ v.ids) (h2 : ∀ x ∈ l, x < n) : ∀ i ∈ touches ops, i ∉ l := by
  intro i hi hl
  rcases h i hi with h | h
  · exact h1 i hl h
  · have := h2 i hl; omega

/-- An update of a part is one of the whole. -/
theorem Upd.frame {A v B v' : View} {n n' : Nat} {ops : List Op} (h : Upd v n v' ops n') (hA : A.OK) (hB : B.OK) (hv : v.OK)
    (nd : (A.ids ++ v.ids ++ B.ids).Nodup) (lt : ∀ x ∈ A.ids ++ v.ids ++ B.ids, x < n) :
    Upd ((A.add v).add B) n ((A.add v').add B) ops n' := by
  rw [List.nodup_append, List.nodup_append] at nd
  obtain ⟨⟨-, -, dAv⟩, -, dB⟩ := nd
  have lA : ∀ x ∈ A.ids, x < n := fun x hx => lt x (by simp [hx])
  have lB : ∀ x ∈ B.ids, x < n := fun x hx => lt x (by simp [hx])
  have oA : ∀ x ∈ A.ids, x ∉ v.ids := fun x hx m => dAv x hx x m rfl
  have oB : ∀ x ∈ B.ids, x ∉ v.ids := fun x hx m => dB x (List.mem_append_right _ m) x hx rfl
  have oAB : ∀ x ∈ A.ids, x ∉ B.ids := fun x hx m => dB x (List.mem_append_left _ hx) x m rfl
  have oA' : ∀ x ∈ A.ids, x ∉ v'.ids := fun x hx m => by
    rcases h.own x m with h | h
    · exact oA x hx h
    · have := lA x hx; omega
  have oB' : ∀ x ∈ B.ids, x ∉ v'.ids := fun x hx m => by
    rcases h.own x m with h | h
    · exact oB x hx h
    · have := lB x hx; omega
  have fr : ∀ {C : View} {F : List DN}, (∀ x ∈ C.ids, x ∉ v.ids) → (∀ x ∈ C.ids, x < n) → (∀ x ∈ idsF F, x ∈ C.ids) → homs ops F = F :=
    fun h1 h2 h3 => homs_frame _ _ (tch_out h.tch (fun x hx => h1 x (h3 x hx)) fun x hx => h2 x (h3 x hx))
  have noK : ∀ {C : View} {a : Nat}, C.OK → a ∉ C.ids → look C.sgs a = [] := fun hC ha =>
    look_none fun m => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 m; exact ha (hC.sgk hg)
  have okA := ok_add hA h.ok oA'
  have ok' : ((A.add v').add B).OK := ok_add okA hB fun x hx m => by
    rcases List.mem_append.1 hx with hx | hx
    · exact oAB x hx m
    · exact oB' x m hx
  refine ⟨h.le, ok', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [View.add, List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inl (.inl (.inl hx))
    · rcases h.own x hx with h | h
      · exact .inl (.inl (.inr h))
      · exact .inr h
    · exact .inl (.inr hx)
  · intro x hx
    simp only [View.add, List.mem_append]
    rcases h.tch x hx with h | h
    · exact .inl (.inl (.inr h))
    · exact .inr h
  · simp only [View.add, homs_append, h.shp, fr oA lA fun x => hA.shp, fr oB lB fun x => hB.shp]
  · intro g hg
    simp only [View.add, look_append]
    simp only [View.add, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · have hk := hA.sgk hg
      rw [fr oA lA fun x => hA.sgm hg, hA.look hg, noK h.ok (oA' _ hk), noK hB (oAB _ hk)]; simp
    · have hk := hv.sgk hg
      rw [h.sg g hg, noK hA fun m => oA _ m hk, noK hB fun m => oB _ m hk]; simp
    · have hk := hB.sgk hg
      rw [fr oB lB fun x => hB.sgm hg, hB.look hg, noK h.ok (oB' _ hk), noK hA fun m => oAB _ m hk]; simp
  · obtain ⟨ns, d, r, t, c⟩ := h.new
    refine ⟨ns, d, r, ?_, ?_⟩
    · rw [t, List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      have := (r a ha).1
      simp only [View.add, look_append]
      rw [noK hA fun m => Nat.not_le.2 (lA _ m) this, noK hB fun m => Nat.not_le.2 (lB _ m) this]; simp
    · intro g hg
      simp only [View.add, List.mem_append, List.map_append] at hg ⊢
      rcases hg with (hg | hg) | hg
      · exact .inr (.inl (.inl (List.mem_map_of_mem hg)))
      · rcases c g hg with h | h
        · exact .inl h
        · exact .inr (.inl (.inr h))
      · exact .inr (.inr (List.mem_map_of_mem hg))

theorem homs_com (l : List Op) (i : Nat) (s : Str) (h : i ∉ touches l) : homs l [.com i s] = [.com i s] :=
  homs_frame l _ fun j hj m => by simp only [idsF, idsT, List.append_nil, List.mem_singleton] at m; exact h (m ▸ hj)

theorem homs_sing (l : List Op) (x : DN) (F : List DN) : homs l (x :: F) = homs l [x] ++ homs l F := homs_append l [x] F

/-- Operations that do not name the nodes of a kind act on the nodes inside. -/
theorem homs_wrap (l : List Op) (k : Kind) (ds : List DN) (h : ∀ i ∈ touches l, i ∉ k.ids) :
    homs l (k.wrap ds) = k.wrap (homs l ds) := by
  cases k with
  | text o i p s => exact homs_frame _ _ fun j hj => by simpa [Kind.ids, Kind.wrap, idsF, idsT] using h j hj
  | el i tag ats as => exact homs_el _ _ _ _ _ fun m => h i m (by simp [Kind.ids])
  | html o c e f =>
    refine homs_frame _ _ fun j hj => ?_
    have := h j hj
    simp only [Kind.ids, List.mem_cons, not_or] at this
    simp [Kind.wrap, idsF, idsT, idsF_append, this]
  | title => exact homs_nil _
  | glob => exact homs_nil _
  | block o c e body | comp o c =>
    have h1 : o ∉ touches l := fun m => h o m (by simp [Kind.ids])
    have h2 : c ∉ touches l := fun m => h c m (by simp [Kind.ids])
    simp only [Kind.wrap, List.cons_append]
    rw [homs_sing, homs_append, homs_com _ _ _ h1, homs_com _ _ _ h2]; rfl
  | branch a k =>
    simp only [Kind.wrap]
    rw [homs_sing, homs_com _ _ _ fun m => h a m (by simp [Kind.ids])]; rfl
  | seg => exact homs_nil _

theorem look_seg (h : Str) (c : Nat) (ds : List DN) : look ((Kind.seg h c).sgs ds) c = ds ++ [.com c sC] := by simp [look, Kind.sgs]

theorem sgs_key (k : Kind) (ds : List DN) (g : Seg) (hg : g ∈ k.sgs ds) :
    g.1 ∈ k.ids ∧ g.2 = ds ++ [.com g.1 sC] ∧ ∀ e, k.sgs e = [(g.1, e ++ [.com g.1 sC])] := by
  cases k <;> simp only [Kind.sgs, List.not_mem_nil, List.mem_singleton] at hg
  subst hg; simp [Kind.ids, Kind.sgs]

/-- An update inside an instance is one of the instance. -/
theorem Upd.wrap {k : Kind} {v v' : View} {n n' : Nat} {ops : List Op} (h : Upd v n v' ops n') (hv : v.OK)
    (nd : (k.ids ++ v.ids).Nodup) (lt : ∀ x ∈ k.ids ++ v.ids, x < n) : Upd (k.on v) n (k.on v') ops n' := by
  obtain ⟨n1, -, d⟩ := List.nodup_append.1 nd
  have lk : ∀ x ∈ k.ids, x < n := fun x hx => lt x (by simp [hx])
  have ok : ∀ x ∈ k.ids, x ∉ v.ids := fun x hx m => d x hx x m rfl
  have ok' : ∀ x ∈ k.ids, x ∉ v'.ids := fun x hx m => by
    rcases h.own x m with h | h
    · exact ok x hx h
    · have := lk x hx; omega
  have tk := tch_out h.tch ok lk
  have sg0 : ∀ g ∈ v.sgs, look (k.on v').sgs g.1 = look v'.sgs g.1 := fun g hg => by
    simp only [Kind.on, look_append]
    rw [look_none, List.nil_append]
    intro m
    obtain ⟨f, hf, e⟩ := List.mem_map.1 m
    exact ok _ (e ▸ (sgs_key _ _ f hf).1) (hv.sgk hg)
  refine ⟨h.le, ok_on h.ok ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]; exact ⟨n1, h.ok.nd, fun x hx y hy e => ok' x hx (e ▸ hy)⟩
  · intro x hx
    simp only [Kind.on, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · rcases h.own x hx with h | h
      · exact .inl (.inr h)
      · exact .inr h
  · intro x hx
    simp only [Kind.on, List.mem_append]
    rcases h.tch x hx with h | h
    · exact .inl (.inr h)
    · exact .inr h
  · simp only [Kind.on, homs_wrap _ _ _ tk, h.shp]
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g1, g2, g3⟩ := sgs_key _ _ g hg
      rw [g2, homs_append, h.shp, homs_com _ _ _ fun m => tk _ m g1]
      simp only [Kind.on, look_append, g3]
      rw [look_none (S := v'.sgs)]
      · simp [look]
      · intro m
        obtain ⟨f, hf, e⟩ := List.mem_map.1 m
        exact ok' _ g1 (e ▸ h.ok.sgk hf)
    · rw [h.sg g hg, sg0 g hg]
  · obtain ⟨ns, d, r, t, c⟩ := h.new
    refine ⟨ns, d, r, ?_, ?_⟩
    · rw [t, List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      simp only [Kind.on, look_append]
      rw [look_none (S := k.sgs _), List.nil_append]
      intro m
      obtain ⟨f, hf, e⟩ := List.mem_map.1 m
      have h1 := lk _ (e ▸ (sgs_key _ _ f hf).1)
      have h2 := (r a ha).1
      omega
    · intro g hg
      simp only [Kind.on, List.mem_append, List.map_append] at hg ⊢
      rcases hg with hg | hg
      · refine .inr (.inl ?_)
        rw [(sgs_key _ _ g hg).2.2 v.shp]; simp
      · rcases c g hg with h | h
        · exact .inl h
        · exact .inr (.inr h)

/-! ## The document of a page -/

/-- What is in `document.head`: a node that is not of the instances, or the content of the `svelte:head` element whose
    closing comment is `a`. -/
inductive Slot where
  | host (x : DN)
  | seg (a : Nat)

/-- The nodes of a slot. -/
def Slot.nodes (S : List Seg) : Slot → List DN
  | .host x => [x]
  | .seg a => look S a

/-- The number of a slot of head content. -/
def Slot.num : Slot → List Nat
  | .host _ => []
  | .seg a => [a]

/-- The nodes that are not of the instances. -/
def hosts (lay : List Slot) : List DN := lay.flatMap fun
  | .host x => [x]
  | .seg _ => []

/-- `document.head` is the sequence of the slots `lay`, each content of a `svelte:head` element of the instances is in one of them, and the nodes
    of the instances are together in the target, between `a` and `b`. The identities are different. -/
structure Layout (lay : List Slot) (a b : List DN) (P : Doc) (v : View) (n : Nat) : Prop where
  ok : v.OK
  lt : ∀ x ∈ v.ids, x < n
  head : P.head = lay.flatMap (Slot.nodes v.sgs)
  target : P.target = a ++ v.shp ++ b
  out : ∀ x ∈ idsF (hosts lay) ++ idsF a ++ idsF b, x ∉ v.ids ∧ x < n
  once : (lay.flatMap Slot.num).Nodup
  num : ∀ x ∈ lay.flatMap Slot.num, x < n
  all : ∀ g ∈ v.sgs, g.1 ∈ lay.flatMap Slot.num

theorem Layout.mono {lay : List Slot} {a b : List DN} {P : Doc} {v : View} {n n' : Nat} (h : Layout lay a b P v n) (l : n ≤ n')
    {t : Option (Nat × Str)} : Layout lay a b { P with title := t } v n' :=
  ⟨h.ok, fun x hx => Nat.lt_of_lt_of_le (h.lt x hx) l, h.head, h.target,
    fun x hx => ⟨(h.out x hx).1, Nat.lt_of_lt_of_le (h.out x hx).2 l⟩, h.once, fun x hx => Nat.lt_of_lt_of_le (h.num x hx) l, h.all⟩

/-- **An update changes each content of a `svelte:head` element at its place** and appends the new ones (`ns`). -/
theorem Layout.step {lay : List Slot} {a b : List DN} {P : Doc} {v v' : View} {n n' : Nat} {ops : List Op} (h : Layout lay a b P v n)
    (u : Upd v n v' ops n') : ∃ ns : List Nat, (∀ x ∈ ns, n ≤ x) ∧ tails ops = ns.flatMap (look v'.sgs) ∧
      Layout (lay ++ ns.map .seg) a b (P.ops ops) v' n' := by
  obtain ⟨ns, d, r, t, c⟩ := u.new
  have l := u.le
  have fr : ∀ F : List DN, (∀ x ∈ idsF F, x ∈ idsF (hosts lay) ++ idsF a ++ idsF b) → homs ops F = F := fun F hF =>
    homs_frame _ _ (tch_out u.tch (fun x hx => (h.out x (hF x hx)).1) fun x hx => (h.out x (hF x hx)).2)
  have num : (ns.map Slot.seg).flatMap Slot.num = ns := by
    clear d r t c
    induction ns with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
  have hst : hosts (lay ++ ns.map .seg) = hosts lay := by
    have : hosts (ns.map .seg) = [] := by simp [hosts]
    simp only [hosts, List.flatMap_append] at this ⊢; rw [this, List.append_nil]
  have key : ∀ (L : List Slot), (∀ x ∈ idsF (hosts L), x ∈ idsF (hosts lay)) → (∀ x ∈ L.flatMap Slot.num, x < n) →
      homs ops (L.flatMap (Slot.nodes v.sgs)) = L.flatMap (Slot.nodes v'.sgs) := by
    intro L h1 h2
    induction L with
    | nil => exact homs_nil _
    | cons s L ih =>
      simp only [List.flatMap_cons, homs_append]
      rw [ih (fun x hx => h1 x (by simp only [hosts, List.flatMap_cons, idsF_append, List.mem_append]; exact .inr hx))
        fun x hx => h2 x (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hx)]
      congr 1
      cases s with
      | host x =>
        exact fr _ fun y hy => by
          have := h1 y (by simp only [hosts, List.flatMap_cons, idsF_append, List.mem_append]; exact .inl hy)
          simp [this]
      | seg c => exact u.after h.ok (h2 c (by simp [Slot.num]))
  refine ⟨ns, fun x hx => (r x hx).1, t, ?_⟩
  rw [ops_eq]
  refine ⟨u.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases u.own x hx with h' | h'
    · have := h.lt x h'; omega
    · exact h'.2
  · show homs ops P.head ++ tails ops = _
    rw [h.head, key lay (fun _ h => h) h.num, t, List.flatMap_append, List.flatMap_map]; rfl
  · show homs ops P.target = _
    rw [h.target, homs_append, homs_append, u.shp, fr a fun x hx => by simp [hx], fr b fun x hx => by simp [hx]]
  · intro x hx
    rw [hst] at hx
    obtain ⟨h1, h2⟩ := h.out x hx
    refine ⟨fun m => ?_, by omega⟩
    rcases u.own x m with h' | h'
    · exact h1 h'
    · omega
  · rw [List.flatMap_append, num, List.nodup_append]
    exact ⟨h.once, d, fun x hx y hy e => by have := h.num x hx; have := (r y hy).1; omega⟩
  · intro x hx
    rw [List.flatMap_append, num, List.mem_append] at hx
    rcases hx with hx | hx
    · have := h.num x hx; omega
    · exact (r x hx).2
  · intro g hg
    rw [List.flatMap_append, num, List.mem_append]
    rcases c g hg with h' | h'
    · exact .inr h'
    · obtain ⟨f, hf, e⟩ := List.mem_map.1 h'
      exact .inl (e ▸ h.all f hf)

/-! ## The nodes that hydration keeps -/

mutual
/-- A node without the nodes for which `q` holds. -/
def leaveT (q : Nat → Bool) : DN → List DN
  | .text i s => if q i then [] else [.text i s]
  | .com i s => if q i then [] else [.com i s]
  | .el i t as cs => if q i then [] else [.el i t as (leaveF q cs)]
/-- `leaveT` for a list. -/
def leaveF (q : Nat → Bool) : List DN → List DN
  | [] => []
  | x :: xs => leaveT q x ++ leaveF q xs
end

theorem leaveF_append (q : Nat → Bool) : ∀ (F G : List DN), leaveF q (F ++ G) = leaveF q F ++ leaveF q G
  | [], _ => rfl
  | x :: F, G => by simp [leaveF, leaveF_append q F G]

mutual
theorem leaveT_all {q : Nat → Bool} : ∀ (x : DN), (∀ i ∈ idsT x, q i = true) → leaveT q x = []
  | .text i s, h => by simp [leaveT, h i (by simp [idsT])]
  | .com i s, h => by simp [leaveT, h i (by simp [idsT])]
  | .el i t as cs, h => by simp [leaveT, h i (by simp [idsT])]
end

theorem leaveF_all {q : Nat → Bool} : ∀ (F : List DN), (∀ i ∈ idsF F, q i = true) → leaveF q F = []
  | [], _ => rfl
  | x :: F, h => by
    simp only [leaveF, leaveT_all x fun i m => h i (by simp [idsF, m]), leaveF_all F fun i m => h i (by simp [idsF, m])]; rfl

/-- An operation that does no more than remove nodes for which `q` holds and insert or append such nodes. -/
def Gentle (q : Nat → Bool) : Op → Prop
  | .del X => ∀ x ∈ X, q x = true
  | .after _ F => ∀ x ∈ idsF F, q x = true
  | .append F => ∀ x ∈ idsF F, q x = true
  | _ => False

theorem at_gentle {q : Nat → Bool} {op : Op} (h : Gentle q op) (i : Nat) (x : DN) (hx : q i = true → leaveT q x = []) :
    leaveF q (op.at_ i x) = leaveT q x := by
  cases op with
  | del X =>
    simp only [Op.at_]; split
    · rename_i m; rw [hx (h i m)]; rfl
    · simp [leaveF]
  | after j F =>
    simp only [Op.at_]; split
    · simp [leaveF, leaveF_all F h]
    · simp [leaveF]
  | append F => simp [Op.at_, leaveF]
  | _ => exact absurd h (by simp [Gentle])

mutual
theorem homT_gentle {q : Nat → Bool} {op : Op} (h : Gentle q op) : ∀ (x : DN), leaveF q (homT op x) = leaveT q x
  | .text i s => by
    have : op.data i s = s := by cases op <;> first | rfl | exact absurd h (by simp [Gentle])
    simp only [homT, this]; exact at_gentle h i _ fun e => by simp [leaveT, e]
  | .com i s => by simp only [homT]; exact at_gentle h i _ fun e => by simp [leaveT, e]
  | .el i t as cs => by
    have : op.ats i as = as := by cases op <;> first | rfl | exact absurd h (by simp [Gentle])
    simp only [homT, this]
    rw [at_gentle h i _ fun e => by simp [leaveT, e]]
    simp only [leaveT, homF_gentle h cs]
theorem homF_gentle {q : Nat → Bool} {op : Op} (h : Gentle q op) : ∀ (F : List DN), leaveF q (homF op F) = leaveF q F
  | [] => rfl
  | x :: F => by simp only [homF, leaveF_append, leaveF, homT_gentle h x, homF_gentle h F]
end

/-- **Gentle operations leave every other node as it was**, with its data, its attributes and its place. -/
theorem ops_gentle {q : Nat → Bool} : ∀ (l : List Op) (P : Doc), (∀ op ∈ l, Gentle q op) →
    leaveF q (P.ops l).head = leaveF q P.head ∧ leaveF q (P.ops l).target = leaveF q P.target
  | [], _, _ => ⟨rfl, rfl⟩
  | op :: l, P, h => by
    have h1 := h op (.head _)
    obtain ⟨e1, e2⟩ := ops_gentle l (P.op op) fun o ho => h o (.tail _ ho)
    have ht : leaveF q op.tail = [] := by
      cases op with
      | append F => exact leaveF_all F h1
      | _ => rfl
    simp only [Doc.ops, List.foldl_cons] at e1 e2 ⊢
    rw [e1, e2]
    simp only [Doc.op, leaveF_append, homF_gentle h1, ht, List.append_nil, and_self]

end SvelteSSR.Pkg16SpecialElements07
