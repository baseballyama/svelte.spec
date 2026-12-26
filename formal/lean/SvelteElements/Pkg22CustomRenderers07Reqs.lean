/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": the requirements on mounts before an anchor and on
  crossings, for every template, scope, sequence of updates, renderers and answers of the renderers. The theorems are about
  `mount`, `mk`, `upd` and `kill`, which the command runs.
-/
import SvelteElements.Pkg22CustomRenderers07InPlace
import SvelteElements.Pkg22CustomRenderers07Uses

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-! ## The position of a mount -/

/-- The node `p` of `r` has the children `kids`, all different and with the parent `p`, and new nodes get other numbers. -/
structure Ready (w : World) (r : Rd) (p : Nat) (kids : List Nat) : Prop where
  ex : ∃ K o, w.st r p = some ⟨K, kids, o⟩
  par : ∀ n ∈ kids, ∃ K L, w.st r n = some ⟨K, L, some p⟩
  diff : (p :: kids).Nodup
  lt : ∀ n ∈ p :: kids, n < w.next

section
variable {w w1 w2 : World} {r : Rd} {p a : Nat} {pre post : List Nat} {i j : Inst E}

theorem Ready.reg (h : Ready w r p (pre ++ post)) : Reg w r p pre post (.nil : Inst E) where
  ex := by obtain ⟨K, o, e⟩ := h.ex; exact ⟨K, o, by rw [e]; simp [tops]⟩
  good := trivial
  cnt n := by
    have := List.nodup_iff_count.mp h.diff n
    rw [show p :: (pre ++ post) = [p] ++ (pre ++ post) from rfl] at this
    simp only [List.count_append] at this
    simp only [ids, List.count_nil]; omega
  lt n hn := h.lt n (by simp only [ids, List.not_mem_nil, or_false, List.mem_cons, List.mem_append] at hn ⊢; exact hn)

theorem Ready.anc (h : Ready w r p (pre ++ a :: post)) : Anc w r p a := h.par a (by simp)

/-- **Where `mount` puts the content**: before the anchor `a`, which is a child of the target, or without an anchor after
    all children. -/
def At (w : World) (r : Rd) (p : Nat) (pre : List Nat) (anchor : Option Nat) (post : List Nat) : Prop :=
  match anchor with
  | some a => Ready w r p (pre ++ a :: post)
  | none => Ready w r p pre ∧ post = []

/-- The position in the world with the marker that a mount without anchor adds. -/
theorem At.reg {anchor : Option Nat} (h : At w r p pre anchor post) :
    Reg (anchored r p anchor w).2 r p pre ((anchored r p anchor w).1 :: post) (.nil : Inst E) ∧
      Anc (anchored r p anchor w).2 r p (anchored r p anchor w).1 := by
  cases anchor with
  | some a => exact ⟨Ready.reg h, Ready.anc h⟩
  | none =>
    obtain ⟨h, rfl⟩ := h
    obtain ⟨K, o, e⟩ := h.ex
    have hp := h.lt p (by simp)
    have h1 := app_at (w := w.new r cm) (r := r) (p := p) (c := w.next) (L := pre) (K := K) (o := o) (Kc := cm.kind) (Lc := [])
      (by rw [new_at]; simp) (by rw [new_at]; simp [ne_next hp, e]) (Ne.symm (ne_next hp))
    have hr : Ready ((w.new r cm).app r p w.next) r p (pre ++ [w.next]) := {
      ex := ⟨K, o, by rw [h1]; simp [ne_next hp]⟩
      par := fun n hn => by
        rcases List.mem_append.mp hn with hn | hn
        · obtain ⟨Kn, Ln, en⟩ := h.par n hn
          have h2 : n ≠ p := fun e => (List.nodup_cons.mp h.diff).1 (e ▸ hn)
          exact ⟨Kn, Ln, by rw [h1, new_at]; simp [ne_next (h.lt n (by simp [hn])), h2, en]⟩
        · obtain rfl := List.mem_singleton.mp hn
          exact ⟨cm.kind, [], by rw [h1]; simp⟩
      diff := by
        rw [← List.cons_append]
        exact List.nodup_append.mpr ⟨h.diff, by simp, fun x hx y hy => by
          obtain rfl := List.mem_singleton.mp hy; exact ne_next (h.lt x hx)⟩
      lt := fun n hn => by
        show n < w.next + 1
        rw [← List.cons_append] at hn
        rcases List.mem_append.mp hn with hn | hn
        · exact Nat.lt_succ_of_lt (h.lt n hn)
        · obtain rfl := List.mem_singleton.mp hn; omega }
    exact ⟨hr.reg, hr.anc⟩

theorem anchored_old (r : Rd) (p : Nat) (anchor : Option Nat) (w : World) :
    (anchored r p anchor w).2.log = w.log ∧ w.next ≤ (anchored r p anchor w).2.next := by
  cases anchor with
  | some a => exact ⟨rfl, Nat.le_refl _⟩
  | none => exact ⟨rfl, Nat.le_succ _⟩

/-! ## A mount and updates are a step -/

theorem ups_step (P : Answers) : ∀ (l : List E) (i : Inst E) (w : World), Reg w r p pre post i →
    Step w r p pre post i (ups P r l i w).w (ups P r l i w).i
  | [], _, _, g => Step.refl g
  | σ :: l, i, w, g => by
    unfold ups
    dsimp only
    have s := upd_step P σ g
    cases (upd P i r σ w).err with
    | some e => exact s
    | none => exact s.trans g (ups_step P l _ _ (s.reg g))

theorem life_step (P : Answers) (t : Tm E) (σ : E) (l : List E) {anchor : Option Nat} (h : At w r p pre anchor post) :
    Step (anchored r p anchor w).2 r p pre ((anchored r p anchor w).1 :: post) .nil (life P t r σ p anchor l w).w (life P t r σ p anchor l w).i := by
  obtain ⟨g, ha⟩ := h.reg (E := E)
  unfold life
  rw [mount_eq]
  generalize (anchored r p anchor w).1 = a at g ha ⊢
  generalize (anchored r p anchor w).2 = w1 at g ha ⊢
  have s := mk_step P t r p pre post a σ w1 g ha
  cases e : (mk P t r σ a w1).err with
  | some e' => exact s.trans g (kill_step (s.reg g))
  | none =>
    dsimp only
    rw [e]
    exact s.trans g (ups_step P l _ _ (s.reg g))

theorem life_of (P : Answers) (t : Tm E) (σ : E) (l : List E) (anchor : Option Nat) (w : World) (he : (life P t r σ p anchor l w).err = none) :
    Of r t (last σ l) (life P t r σ p anchor l w).i := by
  unfold life at he ⊢
  rw [mount_eq] at he ⊢
  generalize (anchored r p anchor w).1 = a at he ⊢
  generalize (anchored r p anchor w).2 = w1 at he ⊢
  cases e : (mk P t r σ a w1).err with
  | some e' => simp only [e] at he; cases he
  | none =>
    simp only [e] at he ⊢
    exact ups_of P l σ _ _ (mk_of P t r a σ w1 e) he

/-- The nodes of new content are new. -/
theorem Step.fresh_ids (h : Step w r p pre post (.nil : Inst E) w1 j) : ∀ n ∈ ids j, w.next ≤ n := fun n hn => by
  obtain ⟨D, es, _, h2, _⟩ := h.led
  have := h2 n
  rw [mem_iff] at hn
  simp only [ids, List.count_nil] at this
  unfold fresh at this
  split at this <;> omega

/-! ## renderer.mount.anchor -/

/-- **The content is inserted before the anchor** (renderer.mount.anchor). When the target has the children `pre`, the anchor and
    `post`, then after `mount` with this anchor and any updates it has `pre`, the nodes of the content, the anchor and `post`;
    without an exception these nodes are the content of the template in the last scope, in the store of the renderer; no other
    node of before has changed, in any store; and after an unmount the target and all these nodes are as they were before the
    mount. The same holds when rendering throws, where the content is empty, and when an update throws. -/
theorem mount_anchor (P : Answers) (t : Tm E) (σ : E) (l : List E) (h : Ready w r p (pre ++ a :: post)) :
    let o := life P t r σ p (some a) l w
    let u := kill o.i r o.w
    (∃ K x, w.st r p = some ⟨K, pre ++ a :: post, x⟩ ∧ o.w.st r p = some ⟨K, pre ++ (tops o.i ++ a :: post), x⟩ ∧ u.st r p = w.st r p) ∧
      (∀ n ∈ tops o.i, w.next ≤ n) ∧ (o.err = none → Of r t (last σ l) o.i ∧ Good o.w.st r (some p) o.i) ∧
      (∀ q n, n < w.next → ¬(q = r ∧ n = p) → o.w.st q n = w.st q n ∧ u.st q n = w.st q n) := by
  have hA : At w r p pre (some a) post := h
  have g : Reg w r p pre (a :: post) (.nil : Inst E) := h.reg
  have s : Step w r p pre (a :: post) .nil _ _ := life_step P t σ l hA
  have s2 := s.trans g (kill_step (s.reg g))
  obtain ⟨K, x, e⟩ := h.ex
  refine ⟨⟨K, x, e, by rw [s.par, e]; rfl, by rw [s2.par, e]; rfl⟩, fun n hn => s.fresh_ids n (mem_ids hn), fun he => ⟨life_of P t σ l _ w he, s.good⟩,
    fun q n h1 h2 => ⟨s.frame q n h1 (by simp [ids]) h2, s2.frame q n h1 (by simp [ids]) h2⟩⟩

/-! ## renderer.cross.container -/

/-- The crossings of an instance, each with its content. -/
def conts : Inst E → List (Cr × Inst E)
  | .seq a b => conts a ++ conts b
  | .elem _ _ _ k => conts k
  | .here _ k => conts k
  | .cross c _ k => (c, k) :: conts k
  | .cond _ _ _ _ _ k => conts k
  | .each _ _ _ its => conts its
  | .item _ a rest => conts a ++ conts rest
  | .bnd _ _ _ _ _ _ _ k q => conts k ++ conts q
  | _ => []

theorem conts_crs (i : Inst E) : (conts i).map (·.1) = crs i := by
  induction i <;> simp_all [conts, crs]

/-- What the stores have for a crossing `c` with the content `k`. -/
structure Held (st : Rd → S) (c : Cr) (k : Inst E) : Prop where
  other : c.guest ≠ c.host
  node : ∃ o, st c.host c.node = some ⟨c.nodeKind.kind, [], o⟩
  box : st c.guest c.box = some ⟨c.boxKind.kind, c.old ++ c.start :: (tops k ++ [c.stop]), none⟩
  old : ∀ x ∈ c.old, ∃ K : NewKind, st c.guest x = some ⟨K.kind, [], some c.box⟩
  good : Good st c.guest (some c.box) k

theorem good_conts {st : Rd → S} : ∀ (i : Inst E) (r : Rd) (o : Option Nat), Good st r o i → ∀ x ∈ conts i, Held st x.1 x.2
  | .nil, _, _, _, _, hx | .text _ _ _, _, _, _, _, hx | .wait _ _ _ _, _, _, _, _, hx => by simp [conts] at hx
  | .seq a b, r, o, h, x, hx => (List.mem_append.mp hx).elim (good_conts a r o h.1 x) (good_conts b r o h.2 x)
  | .elem n _ _ k, r, _, h, x, hx => good_conts k r (some n) h.2.2 x hx
  | .here _ k, r, o, h, x, hx => good_conts k r o h x hx
  | .cross c _ k, r, o, h, x, hx => by
    obtain ⟨e1, e2, e3, e4, e5, _, _, e8⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by rw [e1]; exact e2, ⟨o, by rw [e1]; exact e3⟩, e4, e5, e8⟩
    · exact good_conts k c.guest (some c.box) e8 x hx
  | .cond _ _ _ _ _ k, r, o, h, x, hx => good_conts k r o h.2 x hx
  | .each _ _ _ k, r, o, h, x, hx => good_conts k r o h.2.2 x hx
  | .item _ a b, r, o, h, x, hx => (List.mem_append.mp hx).elim (good_conts a r o h.1 x) (good_conts b r o h.2 x)
  | .bnd _ _ _ _ _ _ (.wait v) k q, r, o, h, x, hx => (List.mem_append.mp hx).elim (good_conts k r (some v) h.2.2.1 x) (good_conts q r o h.2.2.2 x)
  | .bnd _ _ _ _ _ _ .ok k q, r, o, h, x, hx => (List.mem_append.mp hx).elim (good_conts k r o h.2.1 x) fun hx => by
    rw [h.2.2] at hx; simp [conts] at hx
  | .bnd _ _ _ _ _ _ (.failed _) k q, r, o, h, x, hx => (List.mem_append.mp hx).elim (good_conts k r o h.2.1 x) fun hx => by
    rw [h.2.2] at hx; simp [conts] at hx

/-- **The guest content is in the container, after the nodes that it already had** (renderer.cross.container), at every time: for
    every crossing, at any depth, after a mount and any updates, also when one throws. The children of the container are the nodes that
    it had before the crossing (`Cr.old`, unchanged), the start marker, the nodes of the guest content, and the end marker,
    all in the store of the guest. -/
theorem container_content (P : Answers) (t : Tm E) (σ : E) (l : List E) {anchor : Option Nat} (h : At w r p pre anchor post) :
    ∀ x ∈ conts (life P t r σ p anchor l w).i, Held (life P t r σ p anchor l w).w.st x.1 x.2 :=
  good_conts _ r _ (life_step P t σ l h).good

/-- **The content is appended to any container** (renderer.cross.container, step 10 of CrossRenderers): `World.marks`, by which
    `World.cross` appends the markers, and rendering before the end marker, for a container `b` that is any node of the guest `g`
    with any children `L`, also when it has content of other crossings. The children `L` stay first, and unchanged, and
    after the teardown nothing but the two markers is added. -/
theorem container_appended (P : Answers) (t : Tm E) (σ : E) {g : Rd} {b : Nat} {L : List Nat} (h : Ready w g b L) :
    let o := mk P t g σ (w.next + 1) (w.marks g b)
    (∃ K x, w.st g b = some ⟨K, L, x⟩ ∧ o.w.st g b = some ⟨K, L ++ w.next :: (tops o.i ++ [w.next + 1]), x⟩ ∧
        (kill o.i g o.w).st g b = some ⟨K, L ++ [w.next, w.next + 1], x⟩) ∧
      Good o.w.st g (some b) o.i ∧ ∀ q n, n < w.next → ¬(q = g ∧ n = b) → o.w.st q n = w.st q n := by
  obtain ⟨K, o, e⟩ := h.ex
  have hb := h.lt b (by simp)
  have m0 : ∀ q n, ((w.new g (markerKind g)).new g (markerKind g)).st q n = if q = g ∧ n = w.next + 1 then some ⟨(markerKind g).kind, [], none⟩
      else if q = g ∧ n = w.next then some ⟨(markerKind g).kind, [], none⟩ else w.st q n := fun q n => by
    rw [new_at, new_at]; rfl
  have m1 := app_at (w := (w.new g (markerKind g)).new g (markerKind g)) (r := g) (p := b) (c := w.next) (L := L) (K := K) (o := o)
    (Kc := (markerKind g).kind) (Lc := []) (by rw [m0]; simp) (by rw [m0]; simp [e, ne_next hb, show b ≠ w.next + 1 by omega]) (by omega)
  have m2 := app_at (w := ((w.new g (markerKind g)).new g (markerKind g)).app g b w.next) (r := g) (p := b) (c := w.next + 1) (L := L ++ [w.next]) (K := K) (o := o)
    (Kc := (markerKind g).kind) (Lc := []) (by rw [m1, m0]; simp [show w.next + 1 ≠ b by omega]) (by rw [m1]; simp [ne_next hb]) (by omega)
  have hM : ∀ q n, (w.marks g b).st q n = if q = g ∧ n = w.next + 1 then some ⟨(markerKind g).kind, [], some b⟩
      else if q = g ∧ n = b then some ⟨K, L ++ [w.next] ++ [w.next + 1], o⟩
      else (((w.new g (markerKind g)).new g (markerKind g)).app g b w.next).st q n := m2
  have hO : ∀ q n, n < w.next → ¬(q = g ∧ n = b) → (w.marks g b).st q n = w.st q n := fun q n h1 h2 => by
    rw [hM, m1, m0]; simp [h2, ne_next h1, show n ≠ w.next + 1 by omega]
  have hN : (w.marks g b).next = w.next + 2 := rfl
  have hr : Ready (w.marks g b) g b ((L ++ [w.next]) ++ [w.next + 1]) := {
    ex := ⟨K, o, by rw [hM]; simp [show b ≠ w.next + 1 by omega]⟩
    par := fun n hn => by
      simp only [List.mem_append, List.mem_singleton] at hn
      rcases hn with (hn | rfl) | rfl
      · obtain ⟨Kn, Ln, en⟩ := h.par n hn
        exact ⟨Kn, Ln, by rw [hO g n (h.lt n (by simp [hn])) fun e => (List.nodup_cons.mp h.diff).1 (e.2 ▸ hn)]; exact en⟩
      · exact ⟨(markerKind g).kind, [], by rw [hM, m1]; simp [show w.next ≠ b by omega]⟩
      · exact ⟨(markerKind g).kind, [], by rw [hM]; simp⟩
    diff := by
      rw [List.append_assoc, ← List.cons_append]
      exact List.nodup_append.mpr ⟨h.diff, by simp, fun x hx y hy => by
        have := h.lt x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy; omega⟩
    lt := fun n hn => by
      rw [hN]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | (hn | rfl) | rfl
      · omega
      · have := h.lt n (by simp [hn]); omega
      · omega
      · omega }
  have g1 : Reg (w.marks g b) g b (L ++ [w.next]) [w.next + 1] (.nil : Inst E) := hr.reg
  have s := mk_step P t g b _ _ (w.next + 1) σ _ g1 hr.anc
  have s2 := s.trans g1 (kill_step (s.reg g1))
  have e1 : (w.marks g b).st g b = some ⟨K, L ++ [w.next] ++ [w.next + 1], o⟩ := by rw [hM]; simp [show b ≠ w.next + 1 by omega]
  exact ⟨⟨K, o, e, by rw [s.par, e1]; simp [withKids], by rw [s2.par, e1]; simp [withKids, tops]⟩, s.good, fun q n h1 h2 =>
    (s.frame q n (by rw [hN]; omega) (by simp [ids]) h2).trans (hO q n h1 h2)⟩

/-! ## renderer.cross.node -/

/-- The renderers connect: `embed` or `host` is called. -/
theorem mk_crosses (P : Answers) {g : Rd} (props : E → E) (k : Tm E) (σ : E) (c : Conn) (hg : g ≠ r) (hl : place r g ≠ .cannotCross) (hc : P w.calls = .ok c) :
    mk P (.place g props k) r σ a w =
      let o := mk P k g (props σ) (crOf w r g c).stop (w.cross r g c a)
      ⟨o.w, .cross (crOf w r g c) props o.i, o.err⟩ := by
  rw [mk]
  cases h : place r g with
  | inPlace => exact absurd ((place_inPlace_iff r g).mp h) hg
  | cannotCross => exact absurd h hl
  | embed => simp only [hc]
  | host => simp only [hc]

/-- **The node of the connection is inserted at the position of the content** (renderer.cross.node): when a component or a snippet of
    another renderer is rendered before `a`, the children of the parent in the host tree are `pre`, the node, `a` and `post`; the
    node has the kind of the `node` of the connection; no other node of the host tree that existed changes. The content is
    not in the host tree, whose only new node at this position is this one. -/
theorem node_inserted (P : Answers) {g : Rd} (props : E → E) (k : Tm E) (σ : E) (c : Conn) (hg : g ≠ r) (hl : place r g ≠ .cannotCross)
    (hc : P w.calls = .ok c) (h : Ready w r p (pre ++ a :: post)) :
    let o := mk P (.place g props k) r σ a w
    (∃ K x, w.st r p = some ⟨K, pre ++ a :: post, x⟩ ∧ o.w.st r p = some ⟨K, pre ++ w.next :: a :: post, x⟩) ∧
      o.w.st r w.next = some ⟨(c.node.getD (markerKind r)).kind, [], some p⟩ ∧ ∀ n, n < w.next → n ≠ p → o.w.st r n = w.st r n := by
  have s := mk_step P (.place g props k) r p pre post a σ w h.reg h.anc
  rw [mk_crosses P props k σ c hg hl hc] at s ⊢
  obtain ⟨K, x, e⟩ := h.ex
  exact ⟨⟨K, x, e, by rw [s.par, e]; rfl⟩, s.good.2.2.1, fun n h1 h2 => s.frame r n h1 (by simp [ids]) fun e => h2 e.2⟩

/-- The crossings whose node is one of the top nodes of an instance outside its blocks. -/
def direct : Inst E → List Cr
  | .seq a b => direct a ++ direct b
  | .here _ k => direct k
  | .cross c _ _ => [c]
  | _ => []

theorem direct_tops (c : Cr) (i : Inst E) (h : c ∈ direct i) : c.node ∈ tops i ∧ c ∈ fixed i := by
  induction i with
  | seq a b iha ihb =>
    rcases List.mem_append.mp h with h | h
    · simp [tops, fixed, iha h]
    · simp [tops, fixed, ihb h]
  | here _ k ih => exact ih h
  | cross d _ k => obtain rfl := List.mem_singleton.mp h; simp [tops, fixed]
  | _ => simp [direct] at h

theorem upd_direct (P : Answers) (i : Inst E) : ∀ (r : Rd) (σ : E) (w : World), direct (upd P i r σ w).i = direct i := by
  induction i with
  | seq a b iha ihb =>
    intro r σ w
    unfold upd
    cases h : (upd P a r σ w).err <;> simp only [h, direct, iha, ihb]
  | text n s e => intro r σ w; unfold upd; cases h : e σ <;> rfl
  | wait n s b e =>
    intro r σ w
    unfold upd
    cases h : e σ with
    | none => rfl
    | some x => cases x <;> rfl
  | here props k ih => intro r σ w; exact ih _ _ _
  | cond m b c x y k ih =>
    intro r σ w
    unfold upd
    cases h : c σ with
    | error e => rfl
    | ok b' => by_cases hb : b' = b <;> simp [hb, direct]
  | each m items t its ih =>
    intro r σ w
    unfold upd
    cases h : items σ with
    | error e => rfl
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]; cases h2 : (updIts P its r l w).err <;> rfl
      · simp only [hn]; rfl
  | bnd m h arg f pe t s k q ihk ihq =>
    intro r σ w
    have hc : ∀ (go : E → World → Out E) k e w, direct (caught go r σ m h arg f pe t s k q e w).i = [] := fun go k e w => by
      unfold caught
      by_cases hA : h.able = true
      · by_cases hF : h.failed = true <;> simp [hA, hF, direct]
      · simp [hA, direct]
    unfold upd
    dsimp only
    cases h1 : (upd P k r (shownScope arg σ s) w).err with
    | some e => simp only [hc]; rfl
    | none =>
      cases s with
      | wait v => dsimp only; by_cases hb : busy (upd P k r (shownScope arg σ (.wait v)) w).i = true <;> simp [hb, direct]
      | ok => rfl
      | failed e => rfl
  | _ => intro r σ w; rfl

theorem updIts_direct (P : Answers) (r : Rd) (l : List (String × E)) : ∀ (i : Inst E) (w : World), (updIts P i r l w).err = none →
    ∀ key a, (key, a) ∈ toL i → key ∈ l.map (·.1) →
      ∃ a', (key, a') ∈ (updIts P i r l w).l ∧ fixed a' = fixed a ∧ direct a' = direct a := by
  intro i
  induction i with
  | item k b rest _ ihr =>
    intro w he key a hm hk
    unfold updIts at he ⊢
    have hl : ∀ k, l.lookup k = none → k ∉ l.map (·.1) := fun k h hm => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      have := List.lookup_eq_none_iff.mp h x hx
      simp at this
    cases h1 : l.lookup k with
    | none =>
      simp only [h1] at he ⊢
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact absurd hk (hl _ h1)
      · exact ihr _ he key a hm hk
    | some σ =>
      simp only [h1] at he ⊢
      cases h2 : (upd P b r σ w).err with
      | some e => simp only [h2] at he; cases he
      | none =>
        simp only [h2] at he ⊢
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact ⟨_, List.mem_cons_self, upd_fixed P b r σ w, upd_direct P b r σ w⟩
        · obtain ⟨a', h3, h4⟩ := ihr _ he key a hm hk
          exact ⟨a', List.mem_cons_of_mem _ h3, h4⟩
  | _ => intro w he key a hm; simp [toL] at hm

theorem fixed_crs (c : Cr) (i : Inst E) (h : c ∈ fixed i) : c ∈ crs i := by
  induction i with
  | seq a b iha ihb => exact List.mem_append.mpr ((List.mem_append.mp h).imp iha ihb)
  | elem _ _ _ k ih => exact ih h
  | here _ k ih => exact ih h
  | cross d _ k ih => exact (List.mem_cons.mp h).elim (fun h => by simp [crs, h]) fun h => by simp [crs, ih h]
  | _ => simp [fixed] at h

theorem tops_ofL : ∀ l : List (String × Inst E), tops (ofL l) = l.flatMap fun x => tops x.2
  | [] => rfl
  | (k, a) :: l => by simp only [ofL, tops, tops_ofL l, List.flatMap_cons]

theorem crs_ofL (l : List (String × Inst E)) (c : Cr) : c ∈ crs (ofL l) ↔ ∃ x ∈ l, c ∈ crs x.2 := by
  induction l with
  | nil => simp [ofL, crs]
  | cons x l ih => simp [ofL, crs, ih]

/-- What a step does with the crossings: one that is in the instance before and after it does not end; one that is not in the
    instance any more ends exactly once, and one that ends is not in it; a new one is in the instance or ended; and every one that ends is
    removed before (`Gone`). The nodes `D` on the way up from its node are of the content that the step destroyed: none is in the
    instance after the step, and none is the parent of the region. So this way does not end in a tree, a fragment or a container of content that
    is still there. -/
theorem Step.ends (g : Reg w r p pre post i) (s : Step w r p pre post i w1 j) :
    ∃ es, w1.log = w.log ++ es ∧ (∀ c, c ∈ crs i ∨ c ∈ opened es → c ∈ crs j ∨ (closed es).count c = 1) ∧ (∀ c ∈ closed es, c ∉ crs j) ∧ (closed es).Nodup ∧
      ∃ D, (∀ n ∈ D, (n ∈ ids i ∨ w.next ≤ n) ∧ n ∉ ids j ∧ n ≠ p) ∧ ∀ c st, .gone c st ∈ es → Gone (closed es) D c st := by
  obtain ⟨D, es, e1, e2, e3, e4, e5⟩ := s.led
  have hb : ∀ c : Cr, (ids j).count c.box + D.count c.box ≤ 1 := fun c => by
    have := e2 c.box; have := g.cnt c.box; have := g.lt c.box
    simp only [mem_iff] at this
    unfold fresh at *; split at * <;> omega
  refine ⟨es, e1, fun c hc => ?_, fun c hc hj => ?_, List.nodup_iff_count.mpr fun c => ?_, D, fun n hn => ⟨?_, fun hj => ?_, ?_⟩, e5⟩
  · have := e3 c; have := hb c; have := e4 c
    rw [← List.count_pos_iff, ← List.count_pos_iff] at hc; rw [← List.count_pos_iff]; omega
  · have := hb c; have := e4 c; have := box_count c j
    rw [← List.count_pos_iff] at hc hj; omega
  · have := hb c; have := e4 c; omega
  · have := e2 n
    rw [mem_iff] at hn ⊢
    unfold fresh at this; split at this <;> omega
  · have := e2 n; have := g.cnt n; have := g.lt n
    rw [mem_iff] at hn hj
    simp only [mem_iff] at this
    unfold fresh at *; split at * <;> omega
  · rintro rfl
    have := e2 n; have := g.cnt n; have := g.lt n (.inl (by simp))
    rw [mem_iff] at hn
    simp only [List.count_singleton_self] at *
    unfold fresh at *; split at * <;> omega

/-- **The node is moved with its content** (renderer.cross.node). When a keyed each block is updated, the children of its parent are
    `pre`, the nodes of the items in the order of the new collection, the marker of the block and `post`. An item whose key stays has the
    same crossings as before (`fixed`), with the same nodes and containers, and none of them ends; the nodes of those that are at the
    top of the item (`direct`) are among the nodes at the position of the item. -/
theorem node_moved (P : Answers) {m : Nat} {items : E → Except Err (List (String × E))} {t : Tm E} {its : List (String × Inst E)} {σ σ' : E}
    (g : Reg w r p pre post (.each m items t (ofL its))) (hO : Of r (.each items t) σ (.each m items t (ofL its)))
    (he : (upd P (.each m items t (ofL its)) r σ' w).err = none) :
    let o := upd P (.each m items t (ofL its)) r σ' w
    ∃ l its' es, items σ' = .ok l ∧ o.i = .each m items t (ofL its') ∧ its'.map (·.1) = l.map (·.1) ∧
      o.w.st r p = withKids (pre ++ ((its'.flatMap fun x => tops x.2) ++ m :: post)) (w.st r p) ∧ o.w.log = w.log ++ es ∧
      ∀ key a, (key, a) ∈ its → key ∈ l.map (·.1) → ∃ a', (key, a') ∈ its' ∧ fixed a' = fixed a ∧ direct a' = direct a ∧
        (∀ c ∈ direct a, c.node ∈ tops a') ∧ ∀ c ∈ fixed a, c ∉ closed es := by
  have s := upd_step P σ' g
  have hO' := upd_of P hO he
  obtain ⟨es, h1, _, h3, _⟩ := s.ends g
  have hK : ∀ l, items σ' = .ok l → ∃ its', (upd P (.each m items t (ofL its)) r σ' w).i = .each m items t (ofL its') ∧
      ∀ key a, (key, a) ∈ its → key ∈ l.map (·.1) → ∃ a', (key, a') ∈ its' ∧ fixed a' = fixed a ∧ direct a' = direct a := by
    intro l hl
    unfold upd at he ⊢
    simp only [hl] at he ⊢
    by_cases hn : (l.map (·.1)).Nodup
    · simp only [hn, ite_true] at he ⊢
      cases h5 : (updIts P (ofL its) r l w).err with
      | some e => simp only [h5] at he; cases he
      | none =>
        refine ⟨_, rfl, fun key a hm hk => ?_⟩
        obtain ⟨a', k1, k2, k3⟩ := updIts_direct P r l (ofL its) w h5 key a (by rw [toL_ofL]; exact hm) hk
        exact ⟨a', arr_keeps l _ _ _ _ (by simpa using k1), k2, k3⟩
    · simp only [hn, ite_false] at he; cases he
  dsimp only
  generalize (upd P (.each m items t (ofL its)) r σ' w).i = oi at hO' hK s h3 ⊢
  generalize (upd P (.each m items t (ofL its)) r σ' w).w = w' at s h1 ⊢
  cases hO' with
  | each _ _ _ _ m' l its' e1 _ e3 _ =>
    obtain ⟨its2, k1, hK⟩ := hK l e1
    obtain ⟨rfl, _, _, k1⟩ := Inst.each.inj k1
    have : its' = its2 := by rw [← toL_ofL its', k1, toL_ofL]
    subst this
    refine ⟨l, its', es, e1, rfl, e3, by rw [s.par]; simp [tops, tops_ofL], h1, fun key a hm hk => ?_⟩
    obtain ⟨a', k2, k3, k4⟩ := hK key a hm hk
    refine ⟨a', k2, k3, k4, fun c hc => (direct_tops c a' (by rw [k4]; exact hc)).1, fun c hc hc' => h3 c hc' ?_⟩
    exact (crs_ofL its' c).mpr ⟨_, k2, fixed_crs c a' (by rw [k3]; exact hc)⟩

/-! ## renderer.cross.teardown -/

/-- **The end of a crossing in an update** (renderer.cross.teardown, renderer.cross.node): for any update of any rendered content, also when it
    throws. A crossing that is not in the content any more ends exactly once, and one that is still there does not end. At
    the call of its `destroy` (`Gone`), the container has only the nodes that it had before the crossing, and the way
    up from the node of the crossing ends at a removed node, through nodes that are all of the content before or new, and none of which is in
    the content after the update, or the parent of the content. -/
theorem update_ends (P : Answers) (σ : E) (g : Reg w r p pre post i) :
    ∃ es, (upd P i r σ w).w.log = w.log ++ es ∧ (∀ c, c ∈ crs i ∨ c ∈ opened es → c ∈ crs (upd P i r σ w).i ∨ (closed es).count c = 1) ∧
      (∀ c ∈ closed es, c ∉ crs (upd P i r σ w).i) ∧ (closed es).Nodup ∧
      ∃ D, (∀ n ∈ D, (n ∈ ids i ∨ w.next ≤ n) ∧ n ∉ ids (upd P i r σ w).i ∧ n ≠ p) ∧ ∀ c st, .gone c st ∈ es → Gone (closed es) D c st :=
  (upd_step P σ g).ends g

/-- **The end of a crossing when its content is destroyed** (renderer.cross.teardown, renderer.cross.node): each crossing ends exactly
    once, removed before its `destroy` (`Gone`), and the nodes of the content, with those of its crossings, are not in the tree
    of the parent any more. -/
theorem kill_ends (g : Reg w r p pre post i) :
    (kill i r w).st r p = withKids (pre ++ post) (w.st r p) ∧
      ∃ es, (kill i r w).log = w.log ++ es ∧ (∀ c ∈ crs i, (closed es).count c = 1) ∧
        ∃ D, (∀ n ∈ D, (n ∈ ids i ∨ w.next ≤ n) ∧ n ≠ p) ∧ ∀ c st, .gone c st ∈ es → Gone (closed es) D c st := by
  have s := kill_step g
  obtain ⟨es, h1, h2, _, _, D, h4, h5⟩ := s.ends g
  exact ⟨s.par, es, h1, fun c hc => (h2 c (.inl hc)).resolve_left (by simp [crs]), D, fun n hn => ⟨(h4 n hn).1, (h4 n hn).2.2⟩, h5⟩

/-- **Every crossing of a root ends once, after its content and its node are removed** (renderer.cross.teardown): over a mount, with or
    without an anchor, any updates and the unmount, also when rendering or an update throws. The crossings that end are
    those that were made, each ends once, and at every end `Gone` holds: the container has only the nodes that it had
    before the crossing, and the way up from the node of the crossing, through the containers of the crossings around it that
    end too, ends at a removed node and has only nodes that are newer than the mount, so not the target. -/
theorem root_ends (P : Answers) (t : Tm E) (σ : E) (l : List E) {anchor : Option Nat} (h : At w r p pre anchor post) :
    let o := life P t r σ p anchor l w
    ∃ es, (kill o.i r o.w).log = w.log ++ es ∧ (∀ c, (opened es).count c = (closed es).count c) ∧ (closed es).Nodup ∧
      ∃ D, (∀ n ∈ D, w.next ≤ n) ∧ p ∉ D ∧ ∀ c st, .gone c st ∈ es → Gone (closed es) D c st := by
  have g := (h.reg (E := E)).1
  have s := life_step P t σ l h
  have s2 := s.trans g (kill_step (s.reg g))
  obtain ⟨a1, a2⟩ := anchored_old r p anchor w
  obtain ⟨es, e1, _, e3, e4, D, e5, e6⟩ := s2.ends g
  obtain ⟨D', es', f1, _, f3, _⟩ := s2.led
  obtain rfl : es = es' := List.append_cancel_left (e1.symm.trans f1)
  have hp : p < w.next := by
    cases anchor with
    | some a => exact h.lt p (by simp)
    | none => exact h.1.lt p (by simp)
  have hD : ∀ n ∈ D, w.next ≤ n := fun n hn => Nat.le_trans a2 ((e5 n hn).1.resolve_left (by simp [ids]))
  exact ⟨es, by rw [← a1]; exact e1, fun c => by have := f3 c; simpa [crs] using this, e4, D, hD, fun h => by have := hD p h; omega, e6⟩

/-! ## renderer.cross.reactivity -/

theorem of_crossing {t : Tm E} {σ : E} (h : Of r t σ i) {g : Rd} {c : Cr} {props props' : E → E} {k : Tm E} {i' : Inst E} (ht : t = .place g props k)
    (hi : i = .cross c props' i') : Of g k (props σ) i' := by
  cases h with
  | cross c' _ _ _ _ _ h => cases ht; cases hi; exact h
  | _ => first | cases ht; done | cases hi

/-- **Props stay reactive across a crossing, and updates use the renderer of the content** (renderer.cross.reactivity). A crossing
    shows the content of `k` for the props in `σ`. After an update to `σ'` it is the same crossing, and it shows the content of `k`
    for the props in `σ'`, in the container, in the store of the guest. A renderer to which no part of the content belongs is
    not used: its store is the same, so that of the host when the content is all of the guest. -/
theorem cross_reactive (P : Answers) {c : Cr} {props : E → E} {k : Tm E} {σ σ' : E} (g : Reg w c.host p pre post (.cross c props i))
    (hO : Of c.host (.place c.guest props k) σ (.cross c props i)) :
    let o := upd P (.cross c props i) c.host σ' w
    (∃ i', o.i = .cross c props i' ∧ Held o.w.st c i' ∧ (o.err = none → Of c.guest k (props σ') i')) ∧
      ∀ q, q ≠ c.guest → WithoutI q i → o.w.st q = w.st q := by
  have s := upd_step P σ' g
  refine ⟨⟨(upd P i c.guest (props σ') w).i, rfl, good_conts _ _ _ s.good (c, _) (by simp [conts, upd]), fun he => ?_⟩, fun q h1 h2 =>
    upd_unused P i (props σ') w h1 h2⟩
  exact of_crossing (upd_of P hO he) rfl rfl

/-- **After any updates every part shows the last scope** (renderer.cross.reactivity): on both sides of every crossing, at any depth, the
    content is that of the template in the last scope, where the scope of a component is given by its props, and the stores of the
    renderers have the nodes of this content. -/
theorem updates_reactive (P : Answers) (t : Tm E) (σ : E) (l : List E) {anchor : Option Nat} (h : At w r p pre anchor post)
    (he : (life P t r σ p anchor l w).err = none) :
    Of r t (last σ l) (life P t r σ p anchor l w).i ∧ Good (life P t r σ p anchor l w).w.st r (some p) (life P t r σ p anchor l w).i :=
  ⟨life_of P t σ l anchor w he, (life_step P t σ l h).good⟩

/-! ## renderer.cross.boundary -/

section bnd
variable {m : Nat} {h : Props} {arg : Err → E → E} {f pe t : Tm E}

/-- **What a boundary that is able to handle an exception does** (renderer.cross.boundary, sec-svelte-boundary): `w` is the world when
    the exception `e` reaches the boundary, with the rendered part `k` of the content and `q` of `pending`. All crossings in
    them end, removed before (`Gone`, where `s` says in which fragment a content that waits was, and the nodes on the way up are of
    `k`, `q` and this fragment, or newer than the exception, and not the parent `p`); `onerror` is called; and then the `failed` snippet is rendered before the
    marker with the renderer of the boundary, or nothing. The exception goes no further. -/
def Handled (go : E → World → Out E) (r : Rd) (p : Nat) (pre post : List Nat) (σ : E) (m : Nat) (h : Props) (arg : Err → E → E) (f pe t : Tm E)
    (s : Shown) (k q : Inst E) (e : Err) (w : World) (o : Out E) : Prop :=
  ∃ w1 es, w1.log = w.log ++ es ∧ (∀ c, c ∈ crs k ∨ c ∈ crs q → (closed es).count c = 1) ∧
    (∃ D, (∀ n ∈ D, (n ∈ s.frag ∨ n ∈ ids k ∨ n ∈ ids q ∨ w.next ≤ n) ∧ n ≠ p) ∧ ∀ c st, .gone c st ∈ es → Gone (closed es) D c st) ∧ w1.st r p = withKids (pre ++ m :: post) (w.st r p) ∧
    let w2 := if h.on then w1.say (.onerror e) else w1
    o = if h.failed then ⟨(go (arg e σ) w2).w, .bnd m h arg f pe t (.failed e) (go (arg e σ) w2).i .nil, (go (arg e σ) w2).err⟩
      else ⟨w2, .bnd m h arg f pe t (.failed e) .nil .nil, none⟩

theorem caught_handled {go : E → World → Out E} {s : Shown} {k q : Inst E} (σ : E) (e : Err) (g : Reg w r p pre post (.bnd m h arg f pe t s k q))
    (hA : h.able = true) : Handled go r p pre post σ m h arg f pe t s k q e w (caught go r σ m h arg f pe t s k q e w) := by
  have s1 := clear_step e g
  obtain ⟨es, h1, h2, _, _, D, h4, h5⟩ := s1.ends g
  refine ⟨kill q r (kill k r w), es, h1, fun c hc => (h2 c (.inl (List.mem_append.mpr hc))).resolve_left (by simp [crs]), ⟨D, fun n hn => ?_, h5⟩, by rw [s1.par]; simp [tops], ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h4 n hn
    simp only [ids, Shown.frag, List.mem_append, List.mem_singleton, List.append_nil] at a1 a2
    refine ⟨?_, a3⟩
    rcases a1 with (h | h | h | h) | h
    · exact absurd h a2
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · unfold caught
    simp only [hA, ite_true]

theorem caught_passed {go : E → World → Out E} {s : Shown} {k q : Inst E} (σ : E) (e : Err) (hA : h.able = false) :
    caught go r σ m h arg f pe t s k q e w = ⟨w, .bnd m h arg f pe t s k q, some e⟩ := by
  unfold caught; simp [hA]

/-- **An exception while the content of a boundary is rendered** (renderer.cross.boundary), anywhere in the content, on either side of a crossing
    and also of `embed` and `host`: the boundary handles it when it is able to, whichever renderer `r` it belongs to and
    whatever renderers the content has; otherwise the exception goes on to the boundaries around it. -/
theorem boundary_mount (P : Answers) (σ : E) (hr : Ready w r p (pre ++ a :: post)) {e : Err} (he : (mk P t r σ w.next (w.add r cm a)).err = some e) :
    let k := mk P t r σ w.next (w.add r cm a)
    let o := mk P (.bnd h arg f pe t) r σ a w
    (h.able = true → Handled (fun σ w' => mk P f r σ w.next w') r p pre (a :: post) σ w.next h arg f pe t .ok k.i .nil e k.w o) ∧
      (h.able = false → o = ⟨k.w, .bnd w.next h arg f pe t .ok k.i .nil, some e⟩) := by
  have g : Reg w r p pre (a :: post) (.nil : Inst E) := hr.reg
  have s1 := leaf_step (j := .bnd w.next h arg f pe t .ok .nil .nil) cm g hr.anc (fun _ h => ⟨h, trivial, rfl⟩) rfl rfl rfl
  have s2 := s1.trans g (block_step (fun i => .bnd w.next h arg f pe t .ok i .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag])
    (by simp [crs]) (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) (s1.reg g) trivial fun g a => mk_step P t r p pre _ w.next σ _ g a)
  have hE : mk P (.bnd h arg f pe t) r σ a w = caught (fun σ w' => mk P f r σ w.next w') r σ w.next h arg f pe t .ok
      (mk P t r σ w.next (w.add r cm a)).i .nil e (mk P t r σ w.next (w.add r cm a)).w := by
    simp only [mk, he]
  dsimp only
  rw [hE]
  exact ⟨fun hA => caught_handled σ e (s2.reg g) hA, fun hA => caught_passed σ e hA⟩

/-- **An exception while the content of a boundary is updated** (renderer.cross.boundary): the same, whatever the boundary shows, also when
    the content is in the fragment of a boundary that waits. -/
theorem boundary_update (P : Answers) {s : Shown} {k q : Inst E} (σ : E) (g : Reg w r p pre post (.bnd m h arg f pe t s k q)) {e : Err}
    (he : (upd P k r (shownScope arg σ s) w).err = some e) :
    let k' := upd P k r (shownScope arg σ s) w
    let o := upd P (.bnd m h arg f pe t s k q) r σ w
    (h.able = true → Handled (fun σ w' => mk P f r σ m w') r p pre post σ m h arg f pe t s k'.i q e k'.w o) ∧
      (h.able = false → o = ⟨k'.w, .bnd m h arg f pe t s k'.i q, some e⟩) := by
  have s1 := bnd_inner g fun _ _ _ g => upd_step P (shownScope arg σ s) g
  have hE : upd P (.bnd m h arg f pe t s k q) r σ w = caught (fun σ w' => mk P f r σ m w') r σ m h arg f pe t s
      (upd P k r (shownScope arg σ s) w).i q e (upd P k r (shownScope arg σ s) w).w := by
    simp only [upd, he]
  dsimp only
  rw [hE]
  exact ⟨fun hA => caught_handled σ e (s1.reg g) hA, fun hA => caught_passed σ e hA⟩

/-! ## renderer.construct.boundary -/

/-- **The three states of a boundary in the store of its renderer** (renderer.construct.boundary): the content, at the position of the
    boundary; the `pending` snippet there, while something in the content waits and its nodes are in a fragment; or the `failed`
    snippet there, in the scope with the exception, or nothing when there is none. -/
def Drawn (st : Rd → S) (r : Rd) (p : Nat) (h : Props) (arg : Err → E → E) (f pe t : Tm E) (σ : E) (kids : List Nat) : Shown → Inst E → Inst E → Prop
  | .ok, k, _ => Of r t σ k ∧ Good st r (some p) k ∧ kids = tops k
  | .wait v, k, q => h.pending = true ∧ busy k = true ∧ Of r pe σ q ∧ Good st r (some p) q ∧ kids = tops q ∧ Of r t σ k ∧ Good st r (some v) k ∧
      st r v = some ⟨.fragment, tops k, none⟩
  | .failed e, k, _ => (h.failed = true ∧ Of r f (arg e σ) k ∨ h.failed = false ∧ k = .nil) ∧ Good st r (some p) k ∧ kids = tops k

/-- **A boundary renders its content, its `pending` and its `failed` snippet through the renderer** (renderer.construct.boundary): whenever a boundary
    shows its template in a scope, and so after every rendering and update without an exception that leaves it (`mk_of`, `upd_of`,
    `mk_step`, `upd_step`), its position in the parent has the nodes of what it shows and then its marker (`Drawn`). -/
theorem boundary_states {st : Rd → S} {σ : E} {K : Kind Unit} {o : Option Nat} (hO : Of r (.bnd h arg f pe t) σ i) (hG : Good st r (some p) i)
    (hp : st r p = some ⟨K, pre ++ (tops i ++ post), o⟩) :
    ∃ m s k q kids, i = .bnd m h arg f pe t s k q ∧ Drawn st r p h arg f pe t σ kids s k q ∧ st r p = some ⟨K, pre ++ (kids ++ m :: post), o⟩ ∧
      st r m = some ⟨cm.kind, [], some p⟩ := by
  cases hO with
  | ok _ _ _ _ _ _ _ m k h1 => exact ⟨m, _, k, _, tops k, rfl, ⟨h1, hG.2.1, rfl⟩, by rw [hp]; simp [tops], hG.1⟩
  | wait _ _ _ _ _ _ _ m v k q h1 h2 h3 h4 =>
    exact ⟨m, _, k, q, tops q, rfl, ⟨h1, h2, h4, hG.2.2.2, rfl, h3, hG.2.2.1, hG.2.1⟩, by rw [hp]; simp [tops], hG.1⟩
  | failed _ _ _ _ _ _ _ m e k h1 h2 => exact ⟨m, _, k, _, tops k, rfl, ⟨.inl ⟨h1, h2⟩, hG.2.1, rfl⟩, by rw [hp]; simp [tops], hG.1⟩
  | quiet _ _ _ _ _ _ _ m e h1 _ => exact ⟨m, _, _, _, [], rfl, ⟨.inr ⟨h1, rfl⟩, trivial, rfl⟩, by rw [hp]; simp [tops], hG.1⟩

/-- **Which state a new boundary has** (renderer.construct.boundary): when its content renders without an exception, and its `pending`
    snippet too, it shows `pending` exactly when it has this snippet and something in the content waits, and otherwise the content. -/
theorem boundary_new (P : Answers) (σ : E) (he : (mk P t r σ w.next (w.add r cm a)).err = none)
    (hq : ∀ w', (mk P pe r σ w.next w').err = none) :
    let k := (mk P t r σ w.next (w.add r cm a)).i
    let o := mk P (.bnd h arg f pe t) r σ a w
    o.err = none ∧ if h.pending = true ∧ busy k = true then ∃ v q, o.i = .bnd w.next h arg f pe t (.wait v) k q ∧ Of r pe σ q
      else o.i = .bnd w.next h arg f pe t .ok k .nil := by
  simp only [mk]
  generalize mk P t r σ w.next (w.add r cm a) = o at he ⊢
  simp only [he]
  by_cases hw : h.pending = true ∧ busy o.i = true
  · have hw' : (h.pending && busy o.i) = true := by simp [hw]
    simp only [hw', ite_true, hq, ite_eq_left hw]
    exact ⟨trivial, _, _, rfl, mk_of P pe r _ σ _ (hq _)⟩
  · have hw' : ¬(h.pending && busy o.i) = true := by simpa using hw
    simp only [hw', ite_eq_right hw]
    exact ⟨rfl, rfl⟩

/-- **When a boundary stops waiting** (renderer.construct.boundary): after an update of the content of a boundary that shows `pending`, it still shows
    it, updated, while something in the content waits; otherwise it shows the content, with the nodes that it has, and the
    `pending` snippet is destroyed. -/
theorem boundary_settles (P : Answers) {v : Nat} {k q : Inst E} (σ : E) (he : (upd P k r σ w).err = none) :
    let k' := (upd P k r σ w).i
    let o := upd P (.bnd m h arg f pe t (.wait v) k q) r σ w
    if busy k' = true then o.i = .bnd m h arg f pe t (.wait v) k' (upd P q r σ (upd P k r σ w).w).i ∧ o.err = (upd P q r σ (upd P k r σ w).w).err
    else o = ⟨(kill q r (upd P k r σ w).w).befs r m (tops k'), .bnd m h arg f pe t .ok k' .nil, none⟩ := by
  simp only [upd, shownScope, he]
  by_cases hb : busy (upd P k r σ w).i = true
  · simp only [hb, ite_true, and_self]
  · rw [ite_eq_right hb]; exact ite_eq_right hb

end bnd

end

end SvelteElements.Pkg22CustomRenderers07
