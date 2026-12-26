/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": content at any depth.

  * `Kept`, `cross_stays`, `item_moved`: which crossings an update keeps, also those in if blocks, each blocks and boundaries
    (`fixed` of `Shows.lean` has only those outside blocks);
  * `Part`, `part_shown`, `boundaries_drawn`: every boundary, at any depth and in the content of any crossing, shows its content, its
    `pending` or its `failed` snippet at its position in the store of its renderer;
  * `pending_mount`, `pending_update`: the exceptions of a `pending` snippet.
-/
import SvelteElements.Pkg22CustomRenderers07Reqs

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

section
variable {w w1 : World} {r : Rd} {p a : Nat} {pre post : List Nat} {i j : Inst E}

/-! ## What an update keeps, in blocks too -/

/-- **The crossing `c` of an instance has no reason to end in an update to the scope**: the if blocks around it have the same branch, the
    each blocks around it have its key in the new collection, and the content of the boundaries around it is updated without an
    exception. -/
inductive Kept (P : Answers) : Rd → E → Inst E → Cr → Prop where
  | left (r : Rd) (σ : E) (a b : Inst E) (c : Cr) : Kept P r σ a c → Kept P r σ (.seq a b) c
  | right (r : Rd) (σ : E) (a b : Inst E) (c : Cr) : Kept P r σ b c → Kept P r σ (.seq a b) c
  | elem (r : Rd) (σ : E) (n m : Nat) (name : String) (k : Inst E) (c : Cr) : Kept P r σ k c → Kept P r σ (.elem n m name k) c
  | here (r : Rd) (σ : E) (props : E → E) (k : Inst E) (c : Cr) : Kept P r (props σ) k c → Kept P r σ (.here props k) c
  | self (r : Rd) (σ : E) (c : Cr) (props : E → E) (k : Inst E) : Kept P r σ (.cross c props k) c
  | cross (r : Rd) (σ : E) (d : Cr) (props : E → E) (k : Inst E) (c : Cr) : Kept P d.guest (props σ) k c → Kept P r σ (.cross d props k) c
  | cond (r : Rd) (σ : E) (m : Nat) (b : Bool) (f : E → Except Err Bool) (x y : Tm E) (k : Inst E) (c : Cr) : f σ = .ok b →
      Kept P r σ k c → Kept P r σ (.cond m b f x y k) c
  | each (r : Rd) (σ : E) (m : Nat) (items : E → Except Err (List (String × E))) (t : Tm E) (its : Inst E) (l : List (String × E)) (key : String)
      (a : Inst E) (σ' : E) (c : Cr) : items σ = .ok l → (key, a) ∈ toL its → l.lookup key = some σ' → Kept P r σ' a c → Kept P r σ (.each m items t its) c
  | bnd (r : Rd) (σ : E) (m : Nat) (h : Props) (arg : Err → E → E) (f pe t : Tm E) (s : Shown) (k q : Inst E) (c : Cr) :
      (∀ w, (upd P k r (shownScope arg σ s) w).err = none) → Kept P r (shownScope arg σ s) k c → Kept P r σ (.bnd m h arg f pe t s k q) c

/-- An item whose key is in the new collection is updated to the scope of its key: it is not rendered again. -/
theorem updIts_item (P : Answers) (r : Rd) (l : List (String × E)) (key : String) (a : Inst E) (σ : E) (hl : l.lookup key = some σ) :
    ∀ (i : Inst E) (w : World), (updIts P i r l w).err = none → (key, a) ∈ toL i →
      ∃ w', (upd P a r σ w').err = none ∧ (key, (upd P a r σ w').i) ∈ (updIts P i r l w).l := by
  intro i
  induction i with
  | item k b rest _ ihr =>
    intro w he hm
    unfold updIts at he ⊢
    cases h1 : l.lookup k with
    | none =>
      simp only [h1] at he ⊢
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; rw [hl] at h1; cases h1
      · exact ihr _ he hm
    | some σ1 =>
      simp only [h1] at he ⊢
      cases h2 : (upd P b r σ1 w).err with
      | some e => simp only [h2] at he; cases he
      | none =>
        simp only [h2] at he ⊢
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; rw [hl] at h1; cases h1; exact ⟨w, h2, List.mem_cons_self⟩
        · obtain ⟨w', h3, h4⟩ := ihr _ he hm
          exact ⟨w', h3, List.mem_cons_of_mem _ h4⟩
  | _ => intro w he hm; simp [toL] at hm

/-- **An item that stays is updated in place** and then moved: the new block has the instance that `upd` gives for it. -/
theorem each_item (P : Answers) {m : Nat} {items : E → Except Err (List (String × E))} {t : Tm E} {its : Inst E} {σ : E} {l : List (String × E)}
    (hi : items σ = .ok l) (he : (upd P (.each m items t its) r σ w).err = none) :
    ∃ its', (upd P (.each m items t its) r σ w).i = .each m items t (ofL its') ∧ ∀ key a σ', (key, a) ∈ toL its → l.lookup key = some σ' →
      ∃ w', (upd P a r σ' w').err = none ∧ (key, (upd P a r σ' w').i) ∈ its' := by
  by_cases hn : (l.map (·.1)).Nodup
  · cases h5 : (updIts P its r l w).err with
    | some e => unfold upd at he; simp only [hi, hn, ite_true, h5] at he; cases he
    | none =>
      refine ⟨(arr (fun σ w => mk P t r σ m w) r m l (updIts P its r l w).l [] (updIts P its r l w).w).l, by unfold upd; simp only [hi, hn, ite_true, h5], fun key a σ' hm hl => ?_⟩
      obtain ⟨w', k1, k2⟩ := updIts_item P r l key a σ' hl its w h5 hm
      exact ⟨w', k1, arr_keeps l _ _ _ _ (by simpa using k2)⟩
  · unfold upd at he; simp only [hi, hn, ite_false] at he; cases he

/-- An update without an exception keeps these crossings: they are in the content after it. -/
theorem upd_kept (P : Answers) {σ : E} {c : Cr} (hK : Kept P r σ i c) : ∀ w, (upd P i r σ w).err = none → c ∈ crs (upd P i r σ w).i := by
  induction hK with
  | left r σ a b c _ ih =>
    intro w he
    unfold upd at he ⊢
    cases h : (upd P a r σ w).err with
    | some e => simp only [h] at he; cases he
    | none => simp only [h, crs]; exact List.mem_append_left _ (ih w h)
  | right r σ a b c _ ih =>
    intro w he
    unfold upd at he ⊢
    cases h : (upd P a r σ w).err with
    | some e => simp only [h] at he; cases he
    | none => simp only [h, crs] at he ⊢; exact List.mem_append_right _ (ih _ he)
  | elem r σ n m name k c _ ih => intro w he; exact ih w he
  | here r σ props k c _ ih => intro w he; exact ih w he
  | self r σ c props k => intro w _; simp [upd, crs]
  | cross r σ d props k c _ ih => intro w he; exact List.mem_append_right _ (ih w he)
  | cond r σ m b f x y k c hf _ ih =>
    intro w he
    unfold upd at he ⊢
    simp only [hf, ite_true] at he ⊢
    exact ih w he
  | each r σ m items t its l key a σ' c hi hm hl _ ih =>
    intro w he
    obtain ⟨its', h1, h2⟩ := each_item P hi he
    obtain ⟨w', h3, h4⟩ := h2 key a σ' hm hl
    rw [h1]
    exact (crs_ofL its' c).mpr ⟨_, h4, ih w' h3⟩
  | bnd r σ m h arg f pe t s k q c hE _ ih =>
    intro w he
    have hc := ih w (hE w)
    unfold upd
    simp only [hE w]
    cases s with
    | ok => exact List.mem_append_left _ hc
    | failed e => exact List.mem_append_left _ hc
    | wait v =>
      by_cases hb : busy (upd P k r (shownScope arg σ (.wait v)) w).i = true
      · simp only [hb, ite_true]; exact List.mem_append_left _ hc
      · simp only [hb]; exact List.mem_append_left _ hc

/-- **A crossing is not made again and not ended without a reason** (renderer.cross.node, renderer.cross.reactivity): after an update without an exception,
    the same crossing, with its node, container and markers, is in the content when nothing around it changed (`Kept`), and it
    did not end. -/
theorem cross_stays (P : Answers) {σ : E} {c : Cr} (g : Reg w r p pre post i) (hK : Kept P r σ i c) (he : (upd P i r σ w).err = none) :
    c ∈ crs (upd P i r σ w).i ∧ ∃ es, (upd P i r σ w).w.log = w.log ++ es ∧ c ∉ closed es := by
  have hc := upd_kept P hK w he
  obtain ⟨es, h1, _, h3, _⟩ := (upd_step P σ g).ends g
  exact ⟨hc, es, h1, fun h => h3 c h hc⟩

/-- **The whole content of an item moves with it** (renderer.cross.node): an item whose key stays has, after the update of the block, the instance
    that updating it to its new scope gives; the crossings that this update keeps, also those in blocks in the item, are in it
    and do not end. With `node_moved`, the nodes of this instance are at the place of the key in the new collection. -/
theorem item_moved (P : Answers) {m : Nat} {items : E → Except Err (List (String × E))} {t : Tm E} {its : List (String × Inst E)} {σ : E}
    {l : List (String × E)} (g : Reg w r p pre post (.each m items t (ofL its))) (hi : items σ = .ok l)
    (he : (upd P (.each m items t (ofL its)) r σ w).err = none) :
    let o := upd P (.each m items t (ofL its)) r σ w
    ∃ its' es, o.i = .each m items t (ofL its') ∧ o.w.log = w.log ++ es ∧
      ∀ key a σ', (key, a) ∈ its → l.lookup key = some σ' → ∃ w', (upd P a r σ' w').err = none ∧ (key, (upd P a r σ' w').i) ∈ its' ∧
        ∀ c, Kept P r σ' a c → c ∈ crs (upd P a r σ' w').i ∧ c ∉ closed es := by
  obtain ⟨its', h1, h2⟩ := each_item P hi he
  obtain ⟨es, e1, _, e3, _⟩ := (upd_step P σ g).ends g
  refine ⟨its', es, h1, e1, fun key a σ' hm hl => ?_⟩
  obtain ⟨w', h3, h4⟩ := h2 key a σ' (by rw [toL_ofL]; exact hm) hl
  refine ⟨w', h3, h4, fun c hK => ?_⟩
  have hc := upd_kept P hK w' h3
  refine ⟨hc, fun h => e3 c h ?_⟩
  rw [h1]
  exact (crs_ofL its' c).mpr ⟨_, h4, hc⟩

/-! ## Boundaries at any depth -/

/-- **A part of the content**: `Part r' t' σ' p' j r t σ p i` says that in the instance `i` of the template `t` in the scope `σ`, rendered by `r` in the
    parent `p`, the instance `j` is that of the part `t'` of the template in the scope `σ'`, rendered by `r'` in the parent
    `p'`. In a crossing the renderer is the guest and the parent is the container; in a boundary that waits the parent is
    the fragment. -/
inductive Part (r' : Rd) (t' : Tm E) (σ' : E) (p' : Nat) (j : Inst E) : Rd → Tm E → E → Nat → Inst E → Prop where
  | self : Part r' t' σ' p' j r' t' σ' p' j
  | left (r : Rd) (x y : Tm E) (σ : E) (p : Nat) (a b : Inst E) : Part r' t' σ' p' j r x σ p a → Part r' t' σ' p' j r (.seq x y) σ p (.seq a b)
  | right (r : Rd) (x y : Tm E) (σ : E) (p : Nat) (a b : Inst E) : Part r' t' σ' p' j r y σ p b → Part r' t' σ' p' j r (.seq x y) σ p (.seq a b)
  | elem (r : Rd) (name : String) (k : Tm E) (σ : E) (p n m : Nat) (i : Inst E) : Part r' t' σ' p' j r k σ n i →
      Part r' t' σ' p' j r (.elem name k) σ p (.elem n m name i)
  | here (r : Rd) (props : E → E) (k : Tm E) (σ : E) (p : Nat) (i : Inst E) : Part r' t' σ' p' j r k (props σ) p i →
      Part r' t' σ' p' j r (.place r props k) σ p (.here props i)
  | cross (c : Cr) (props : E → E) (k : Tm E) (σ : E) (p : Nat) (i : Inst E) : Part r' t' σ' p' j c.guest k (props σ) c.box i →
      Part r' t' σ' p' j c.host (.place c.guest props k) σ p (.cross c props i)
  | cond (r : Rd) (b : Bool) (c : E → Except Err Bool) (x y : Tm E) (σ : E) (p m : Nat) (i : Inst E) : c σ = .ok b →
      Part r' t' σ' p' j r (if b then x else y) σ p i → Part r' t' σ' p' j r (.cond c x y) σ p (.cond m b c x y i)
  | each (r : Rd) (items : E → Except Err (List (String × E))) (k : Tm E) (σ : E) (p m : Nat) (l : List (String × E)) (its : List (String × Inst E))
      (x : (String × E) × (String × Inst E)) : items σ = .ok l → x ∈ l.zip its → Part r' t' σ' p' j r k x.1.2 p x.2.2 →
      Part r' t' σ' p' j r (.each items k) σ p (.each m items k (ofL its))
  | ok (r : Rd) (h : Props) (arg : Err → E → E) (f pe k : Tm E) (σ : E) (p m : Nat) (i : Inst E) : Part r' t' σ' p' j r k σ p i →
      Part r' t' σ' p' j r (.bnd h arg f pe k) σ p (.bnd m h arg f pe k .ok i .nil)
  | hidden (r : Rd) (h : Props) (arg : Err → E → E) (f pe k : Tm E) (σ : E) (p m v : Nat) (i q : Inst E) : Part r' t' σ' p' j r k σ v i →
      Part r' t' σ' p' j r (.bnd h arg f pe k) σ p (.bnd m h arg f pe k (.wait v) i q)
  | pending (r : Rd) (h : Props) (arg : Err → E → E) (f pe k : Tm E) (σ : E) (p m v : Nat) (i q : Inst E) : Part r' t' σ' p' j r pe σ p q →
      Part r' t' σ' p' j r (.bnd h arg f pe k) σ p (.bnd m h arg f pe k (.wait v) i q)
  | failed (r : Rd) (h : Props) (arg : Err → E → E) (f pe k : Tm E) (σ : E) (p m : Nat) (e : Err) (i : Inst E) : h.failed = true →
      Part r' t' σ' p' j r f (arg e σ) p i → Part r' t' σ' p' j r (.bnd h arg f pe k) σ p (.bnd m h arg f pe k (.failed e) i .nil)

/-- The nodes of `i` are children of `p`, next to each other and in order. -/
def In (st : Rd → S) (r : Rd) (p : Nat) (i : Inst E) : Prop := ∃ K pre post o, st r p = some ⟨K, pre ++ (tops i ++ post), o⟩

theorem In.sub {st : Rd → S} (h : In st r p i) {u v : List Nat} (e : tops i = u ++ (tops j ++ v)) : In st r p j := by
  obtain ⟨K, pre, post, o, h⟩ := h
  exact ⟨K, pre ++ u, v ++ post, o, by rw [h, e]; simp⟩

theorem good_item {st : Rd → S} {o : Option Nat} : ∀ {its : List (String × Inst E)}, Good st r o (ofL its) → ∀ x ∈ its,
    Good st r o x.2 ∧ ∃ u v, tops (ofL its) = u ++ (tops x.2 ++ v)
  | (_, a) :: its, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1, [], tops (ofL its), rfl⟩
    · obtain ⟨h1, u, v, h2⟩ := good_item h.2 x hx
      exact ⟨h1, tops a ++ u, v, by simp [ofL, tops, h2]⟩

/-- **A part of shown content is shown** by its renderer in its parent. -/
theorem part_shown {st : Rd → S} {r' : Rd} {t t' : Tm E} {σ σ' : E} {p' : Nat} (hP : Part r' t' σ' p' j r t σ p i) :
    Of r t σ i → Good st r (some p) i → In st r p i → Of r' t' σ' j ∧ Good st r' (some p') j ∧ In st r' p' j := by
  induction hP with
  | self => exact fun a b c => ⟨a, b, c⟩
  | left r x y σ p a b _ ih => intro hO hG hI; cases hO with | seq _ _ _ _ _ _ h1 h2 => exact ih h1 hG.1 (hI.sub (u := []) (v := tops b) rfl)
  | right r x y σ p a b _ ih => intro hO hG hI; cases hO with | seq _ _ _ _ _ _ h1 h2 => exact ih h2 hG.2 (hI.sub (u := tops a) (v := []) (by simp [tops]))
  | elem r name k σ p n m i _ ih => intro hO hG hI; cases hO with | elem _ _ _ _ _ _ _ h => exact ih h hG.2.2 ⟨_, [], [m], _, hG.1⟩
  | here r props k σ p i _ ih =>
    intro hO hG hI
    generalize ht : Tm.place r props k = t at hO
    cases hO with
    | here _ _ _ _ _ h => cases ht; exact ih h hG hI
    | _ => cases ht
  | cross c props k σ p i _ ih =>
    intro hO hG hI
    refine ih (of_crossing hO rfl rfl) hG.2.2.2.2.2.2.2 ⟨c.boxKind.kind, c.old ++ [c.start], [c.stop], none, ?_⟩
    rw [hG.2.2.2.1]; simp
  | cond r b c x y σ p m i _ _ ih =>
    intro hO hG hI
    cases hO with | cond _ _ _ _ _ _ _ _ _ h => exact ih h hG.2 (hI.sub (u := []) (v := [m]) rfl)
  | each r items k σ p m l its x hi hx _ ih =>
    intro hO hG hI
    generalize hj : Inst.each m items k (ofL its) = i at hO
    cases hO with
    | each _ _ _ _ m' l' its' e1 _ _ e4 =>
      obtain ⟨rfl, _, _, k1⟩ := Inst.each.inj hj
      have : its = its' := by rw [← toL_ofL its, k1, toL_ofL]
      subst this
      rw [hi] at e1; cases e1
      obtain ⟨h1, u, v, h2⟩ := good_item hG.2.2 x.2 (List.of_mem_zip hx).2
      exact ih (e4 x hx) h1 (hI.sub (u := u) (v := v ++ [m]) (by simp [tops, h2]))
    | _ => cases hj
  | ok r h arg f pe k σ p m i _ ih => intro hO hG hI; cases hO with | ok _ _ _ _ _ _ _ _ _ h => exact ih h hG.2.1 (hI.sub (u := []) (v := [m]) rfl)
  | hidden r h arg f pe k σ p m v i q _ ih =>
    intro hO hG hI; cases hO with | wait _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => exact ih h hG.2.2.1 ⟨.fragment, [], [], none, by rw [hG.2.1]; simp⟩
  | pending r h arg f pe k σ p m v i q _ ih =>
    intro hO hG hI; cases hO with | wait _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact ih h hG.2.2.2 (hI.sub (u := []) (v := [m]) rfl)
  | failed r h arg f pe k σ p m e i hf _ ih =>
    intro hO hG hI
    cases hO with
    | failed _ _ _ _ _ _ _ _ _ _ _ h => exact ih h hG.2.1 (hI.sub (u := []) (v := [m]) rfl)
    | quiet _ _ _ _ _ _ _ _ _ h1 _ => rw [hf] at h1; cases h1

/-- The boundaries of an instance, at any depth: also in the content of other boundaries that waits, in `pending` and `failed` snippets, and in
    the content of crossings. -/
def bnds : Inst E → List (Inst E)
  | .seq a b => bnds a ++ bnds b
  | .elem _ _ _ k => bnds k
  | .here _ k => bnds k
  | .cross _ _ k => bnds k
  | .cond _ _ _ _ _ k => bnds k
  | .each _ _ _ its => bnds its
  | .item _ a rest => bnds a ++ bnds rest
  | .bnd m h arg f p t s k q => .bnd m h arg f p t s k q :: (bnds k ++ bnds q)
  | _ => []

theorem bnds_ofL (l : List (String × Inst E)) (b : Inst E) (h : b ∈ bnds (ofL l)) : ∃ x ∈ l, b ∈ bnds x.2 := by
  induction l with
  | nil => simp [ofL, bnds] at h
  | cons x l ih =>
    rcases List.mem_append.mp h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩

theorem zip_right {A B : Type} : ∀ {l : List A} {l' : List B}, l'.length = l.length → ∀ y ∈ l', ∃ x, (x, y) ∈ l.zip l'
  | [], [], _, _, h => by simp at h
  | a :: l, b :: l', e, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, by simp⟩
    · obtain ⟨x, hx⟩ := zip_right (l := l) (l' := l') (by simpa using e) y h; exact ⟨x, by simp [hx]⟩

/-- Every boundary of shown content is a part of it. -/
theorem bnds_part {t : Tm E} {σ : E} (hO : Of r t σ i) : ∀ b ∈ bnds i, ∀ p, ∃ r' t' σ' p', Part r' t' σ' p' b r t σ p i := by
  induction hO with
  | seq r x y σ a b _ _ ih1 ih2 =>
    intro c hc p
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨r', t', σ', p', h⟩ := ih1 c hc p; exact ⟨r', t', σ', p', .left _ _ _ _ _ _ _ h⟩
    · obtain ⟨r', t', σ', p', h⟩ := ih2 c hc p; exact ⟨r', t', σ', p', .right _ _ _ _ _ _ _ h⟩
  | elem r name k σ n m i _ ih => intro c hc p; obtain ⟨r', t', σ', p', h⟩ := ih c hc n; exact ⟨r', t', σ', p', .elem _ _ _ _ _ _ _ _ h⟩
  | here r props k σ i _ ih => intro c hc p; obtain ⟨r', t', σ', p', h⟩ := ih c hc p; exact ⟨r', t', σ', p', .here _ _ _ _ _ _ h⟩
  | cross d props k σ i _ _ ih => intro c hc p; obtain ⟨r', t', σ', p', h⟩ := ih c hc d.box; exact ⟨r', t', σ', p', .cross _ _ _ _ _ _ h⟩
  | cond r b f x y σ m i hf _ ih => intro c hc p; obtain ⟨r', t', σ', p', h⟩ := ih c hc p; exact ⟨r', t', σ', p', .cond _ _ _ _ _ _ _ _ _ hf h⟩
  | each r items k σ m l its hi _ hk _ ih =>
    intro c hc p
    obtain ⟨y, hy, hc⟩ := bnds_ofL its c hc
    obtain ⟨x, hx⟩ := zip_right (l := l) (l' := its) (by simpa using congrArg List.length hk) y hy
    obtain ⟨r', t', σ', p', h⟩ := ih (x, y) hx c hc p
    exact ⟨r', t', σ', p', .each _ _ _ _ _ _ _ _ _ hi hx h⟩
  | ok r h arg f pe k σ m i _ ih =>
    intro c hc p
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, _, .self⟩
    · obtain ⟨r', t', σ', p', h⟩ := ih c (by simpa [bnds] using hc) p; exact ⟨r', t', σ', p', .ok _ _ _ _ _ _ _ _ _ _ h⟩
  | wait r h arg f pe k σ m v i q _ _ _ _ ih1 ih2 =>
    intro c hc p
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, _, .self⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨r', t', σ', p', h⟩ := ih1 c hc v; exact ⟨r', t', σ', p', .hidden _ _ _ _ _ _ _ _ _ _ _ _ h⟩
    · obtain ⟨r', t', σ', p', h⟩ := ih2 c hc p; exact ⟨r', t', σ', p', .pending _ _ _ _ _ _ _ _ _ _ _ _ h⟩
  | failed r h arg f pe k σ m e i hf _ ih =>
    intro c hc p
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, _, .self⟩
    · obtain ⟨r', t', σ', p', h⟩ := ih c (by simpa [bnds] using hc) p; exact ⟨r', t', σ', p', .failed _ _ _ _ _ _ _ _ _ _ _ hf h⟩
  | quiet r h arg f pe k σ m e _ _ =>
    intro c hc p
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, _, _, _, .self⟩
    · simp [bnds] at hc
  | _ => intro c hc; simp [bnds] at hc

/-- **Every boundary renders through its renderer** (renderer.construct.boundary): after a mount and any updates without an exception that leaves the
    content, each boundary at any depth is the instance of a boundary of the template, in the scope that the components and blocks around it
    give in the last scope (`Part`); at its position in its parent, in the store of the renderer `r'` that it belongs to, are the nodes of its
    content, or of `pending` while the content waits in a fragment, or of `failed` for the exception that it handled (`Drawn`), and then its
    marker. -/
theorem boundaries_drawn (P : Answers) (t : Tm E) (σ : E) (l : List E) {anchor : Option Nat} (h : At w r p pre anchor post)
    (he : (life P t r σ p anchor l w).err = none) :
    let o := life P t r σ p anchor l w
    ∀ b ∈ bnds o.i, ∃ r' σ' p' m h arg f pe t' s k q kids K pre' post' x, b = .bnd m h arg f pe t' s k q ∧
      Part r' (.bnd h arg f pe t') σ' p' b r t (last σ l) p o.i ∧ Drawn o.w.st r' p' h arg f pe t' σ' kids s k q ∧
      o.w.st r' p' = some ⟨K, pre' ++ (kids ++ m :: post'), x⟩ ∧ o.w.st r' m = some ⟨cm.kind, [], some p'⟩ := by
  intro o b hb
  obtain ⟨h1, h2⟩ := updates_reactive P t σ l h he
  obtain ⟨g, _⟩ := h.reg (E := E)
  obtain ⟨K, x, hp⟩ := ((life_step P t σ l h).reg g).ex
  obtain ⟨r', t', σ', p', hP⟩ := bnds_part h1 b hb p
  obtain ⟨a1, a2, K', pre', post', x', a3⟩ := part_shown hP h1 h2 ⟨K, _, _, x, hp⟩
  have hB : ∃ m h arg f pe t s k q, b = .bnd m h arg f pe t s k q := by
    have : ∀ i : Inst E, ∀ b ∈ bnds i, ∃ m h arg f pe t s k q, b = .bnd m h arg f pe t s k q := by
      intro i
      induction i with
      | seq _ _ iha ihb => exact fun b hb => (List.mem_append.mp hb).elim (iha b) (ihb b)
      | item _ _ _ iha ihb => exact fun b hb => (List.mem_append.mp hb).elim (iha b) (ihb b)
      | bnd m h arg f p t s k q iha ihb =>
        exact fun b hb => (List.mem_cons.mp hb).elim (fun e => ⟨m, h, arg, f, p, t, s, k, q, e⟩) fun hb => (List.mem_append.mp hb).elim (iha b) (ihb b)
      | elem _ _ _ _ ih => exact ih
      | here _ _ ih => exact ih
      | cross _ _ _ ih => exact ih
      | cond _ _ _ _ _ _ ih => exact ih
      | each _ _ _ _ ih => exact ih
      | _ => intro b hb; simp [bnds] at hb
    exact this _ b hb
  obtain ⟨m, h, arg, f, pe, t1, s, k, q, rfl⟩ := hB
  have ht : t' = .bnd h arg f pe t1 := by cases a1 <;> rfl
  subst ht
  obtain ⟨m', s', k', q', kids, e, b1, b2, b3⟩ := boundary_states a1 a2 a3
  cases e
  exact ⟨r', σ', p', m, h, arg, f, pe, t1, s, k, q, kids, K', pre', post', x', rfl, hP, b1, b2, b3⟩

/-! ## Exceptions of a `pending` snippet -/

section bnd
variable {m : Nat} {h : Props} {arg : Err → E → E} {f pe t : Tm E}

/-- The content is in the fragment and the `pending` snippet, or the part of it that was rendered, is in its place. -/
theorem pending_step (P : Answers) (σ : E) {k : Inst E} (g : Reg w r p pre post (.bnd m h arg f pe t .ok k .nil)) :
    let u := mk P pe r σ m ((w.new r .fragment).apps r w.next (tops k))
    Step w r p pre post (.bnd m h arg f pe t .ok k .nil) u.w (.bnd m h arg f pe t (.wait w.next) k u.i) := by
  have s3 := hide_step g
  have g3 := s3.reg g
  obtain ⟨a1, a2, a3, _⟩ := g3.good
  exact s3.trans g (Step.ctx (j := .nil) (u := []) (v := [m]) (R := [m] ++ ([w.next] ++ ids k)) (X := crs k) g3
    (mk_step P pe r p (pre ++ []) post m σ _ (g3.ctx (j := .nil) (u := []) (R := [m] ++ ([w.next] ++ ids k)) (v := [m]) trivial (by simp [tops])
      (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [List.count_append, List.count_nil]; omega)) ⟨_, _, a1⟩)
    (fun st' h1 h2 => ⟨by rw [h2 r m (by simp)]; exact a1, by rw [h2 r w.next (by simp)]; exact a2,
      a3.frame _ _ _ fun q n hn => h2 q n (by simp [hn]), h1⟩) (by simp [tops])
    (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [ids, Shown.frag, List.count_append]; omega)
    (by simp [crs]) (fun n => by simp only [crs, List.count_append]; omega))

/-- **An exception while the `pending` snippet is rendered** (renderer.construct.boundary, renderer.cross.boundary; sec-createboundary step 3): the content rendered and
    waits, in the fragment `v`. The boundary itself handles the exception when it is able to: the crossings of the content that waits and of
    the part of the snippet all end; otherwise the exception goes on. -/
theorem pending_mount (P : Answers) (σ : E) (hr : Ready w r p (pre ++ a :: post)) (hk : (mk P t r σ w.next (w.add r cm a)).err = none)
    (hp : h.pending = true) (hb : busy (mk P t r σ w.next (w.add r cm a)).i = true) {e : Err}
    (he : let k := mk P t r σ w.next (w.add r cm a)
      (mk P pe r σ w.next ((k.w.new r .fragment).apps r k.w.next (tops k.i))).err = some e) :
    let k := mk P t r σ w.next (w.add r cm a)
    let q := mk P pe r σ w.next ((k.w.new r .fragment).apps r k.w.next (tops k.i))
    let o := mk P (.bnd h arg f pe t) r σ a w
    (h.able = true → Handled (fun σ w' => mk P f r σ w.next w') r p pre (a :: post) σ w.next h arg f pe t (.wait k.w.next) k.i q.i e q.w o) ∧
      (h.able = false → o = ⟨q.w, .bnd w.next h arg f pe t (.wait k.w.next) k.i q.i, some e⟩) := by
  have g : Reg w r p pre (a :: post) (.nil : Inst E) := hr.reg
  have hE : mk P (.bnd h arg f pe t) r σ a w = caught (fun σ w' => mk P f r σ w.next w') r σ w.next h arg f pe t (.wait (mk P t r σ w.next (w.add r cm a)).w.next)
      (mk P t r σ w.next (w.add r cm a)).i (mk P pe r σ w.next (((mk P t r σ w.next (w.add r cm a)).w.new r .fragment).apps r (mk P t r σ w.next (w.add r cm a)).w.next
        (tops (mk P t r σ w.next (w.add r cm a)).i))).i e (mk P pe r σ w.next (((mk P t r σ w.next (w.add r cm a)).w.new r .fragment).apps r
          (mk P t r σ w.next (w.add r cm a)).w.next (tops (mk P t r σ w.next (w.add r cm a)).i))).w := by
    dsimp only at he
    simp only [mk, hk, hp, hb, he, Bool.and_self, ite_true]
  have s1 := leaf_step (j := .bnd w.next h arg f pe t .ok .nil .nil) cm g hr.anc (fun _ h => ⟨h, trivial, rfl⟩) rfl rfl rfl
  have s2 := s1.trans g (block_step (fun i => .bnd w.next h arg f pe t .ok i .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag])
    (by simp [crs]) (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) (s1.reg g) trivial fun g a => mk_step P t r p pre _ w.next σ _ g a)
  have g2 := s2.reg g
  have g3 := (pending_step P σ g2).reg g2
  dsimp only
  rw [hE]
  exact ⟨fun hA => caught_handled σ e g3 hA, fun hA => caught_passed σ e hA⟩

/-- **An exception while the `pending` snippet is updated** (renderer.cross.boundary): this snippet is not in the content of its boundary
    (async.effect-pending.count), so the exception leaves the boundary, which goes on to wait, for the next one around it; `boundary_update` of that
    boundary says what it does. -/
theorem pending_update (P : Answers) {v : Nat} {k q : Inst E} (σ : E) (hk : (upd P k r σ w).err = none) (hb : busy (upd P k r σ w).i = true) {e : Err}
    (he : (upd P q r σ (upd P k r σ w).w).err = some e) :
    let u := upd P q r σ (upd P k r σ w).w
    upd P (.bnd m h arg f pe t (.wait v) k q) r σ w = ⟨u.w, .bnd m h arg f pe t (.wait v) (upd P k r σ w).i u.i, some e⟩ := by
  simp only [upd, shownScope, hk, hb, ite_true, he]

end bnd

end

end SvelteElements.Pkg22CustomRenderers07
