/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": new nodes are steps of a region: a leaf, an element
  with its marker, and the two sides of a crossing. `cross_step` is the insertion of the node of the connection in the
  host tree and of the two markers at the end of the container.
-/
import SvelteElements.Pkg22CustomRenderers07Ops

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-- The anchor `a` is a child of `p` in the store of `r`. -/
def Anc (w : World) (r : Rd) (p a : Nat) : Prop := ∃ K L, w.st r a = some ⟨K, L, some p⟩

section
variable {w w1 : World} {r : Rd} {p : Nat} {pre post : List Nat} {i j : Inst E}

theorem Step.anc {a : Nat} (g : Reg w r p pre post i) (h : Step w r p pre post i w1 j) (ha : Anc w r p a) (hm : a ∈ post) :
    Anc w1 r p a := by
  obtain ⟨K, L, e⟩ := ha
  have h1 := g.cnt a
  have h2 := g.lt a (.inr (.inr (.inl hm)))
  rw [mem_iff] at hm
  have h3 : a ≠ p := by
    rintro rfl
    simp only [List.count_singleton_self] at h1
    omega
  exact ⟨K, L, (h.frame r a h2 (by rw [mem_iff]; omega) fun e => h3 e.2).trans e⟩

theorem Reg.ne {a : Nat} (g : Reg w r p pre (a :: post) i) : a ≠ p ∧ a ∉ pre ∧ a < w.next ∧ p < w.next ∧ a ∉ post := by
  have h1 := g.cnt a
  have h0 : (a :: post).count a = post.count a + 1 := List.count_cons_self
  refine ⟨?_, ?_, g.lt a (by simp), g.lt p (by simp), ?_⟩
  · rintro rfl; simp only [List.count_singleton_self] at h1; omega
  · rw [mem_iff]; omega
  · rw [mem_iff]; omega

theorem count_one (a n : Nat) : [a].count n = fresh a (a + 1) n := by
  unfold fresh
  by_cases h : a = n
  · subst h; simp
  · rw [List.count_eq_zero.mpr (by simpa using Ne.symm h)]; split <;> omega

theorem count_range' (s k n : Nat) : (List.range' s k).count n = fresh s (s + k) n := by
  rw [(List.nodup_range' (step := 1)).count]
  unfold fresh
  simp [List.mem_range'_1]

theorem ne_next {n : Nat} (h : n < w.next) : n ≠ w.next := Nat.ne_of_lt h

/-! ## New nodes -/

/-- A new node before the anchor. -/
theorem leaf_step {a : Nat} (k : NewKind) (g : Reg w r p pre (a :: post) (.nil : Inst E)) (ha : Anc w r p a)
    (hG : ∀ st', st' r w.next = some ⟨k.kind, [], some p⟩ → Good st' r (some p) j)
    (hT : tops j = [w.next]) (hI : ids j = [w.next]) (hX : crs j = []) : Step w r p pre (a :: post) .nil (w.add r k a) j := by
  obtain ⟨K, o, e⟩ := g.ex
  obtain ⟨n1, n2, n3, n4, _⟩ := g.ne
  obtain ⟨Ka, La, ea⟩ := ha
  simp only [tops, List.nil_append] at e
  have h : ∀ q n, (w.add r k a).st q n = if q = r ∧ n = w.next then some ⟨k.kind, [], some p⟩
      else if q = r ∧ n = p then some ⟨K, pre ++ w.next :: a :: post, o⟩ else (w.new r k).st q n := fun q n =>
    bef_at (w := w.new r k) (by rw [new_at]; simp) (by rw [new_at]; simp [ne_next n4, e]) ⟨Ka, La, by rw [new_at]; simp [ne_next n3, ea]⟩
      (Ne.symm (ne_next n4)) n2 q n
  exact {
    frame := fun q n h1 _ h3 => by rw [h, new_at]; simp [ne_next h1, h3]
    par := by rw [h, e, hT]; simp [ne_next n4, withKids]
    good := hG _ (by rw [h]; simp)
    le := Nat.le_succ _
    led := ⟨[], [], by simp [World.add, World.new, World.bef, World.on], fun n => by
        rw [hI, count_one]; simp [ids]; rfl,
      fun c => by simp [hX, crs, opened, closed], by simp [closed], by simp⟩ }

/-- A new element with its marker before the anchor. -/
theorem elem_step {a : Nat} (name : String) (g : Reg w r p pre (a :: post) (.nil : Inst E)) (ha : Anc w r p a) :
    Step w r p pre (a :: post) (.nil : Inst E) (w.openElem r name a) (.elem w.next (w.next + 1) name .nil) := by
  obtain ⟨K, o, e⟩ := g.ex
  obtain ⟨n1, n2, n3, n4, _⟩ := g.ne
  obtain ⟨Ka, La, ea⟩ := ha
  simp only [tops, List.nil_append] at e
  have h1 : ∀ q n, ((w.new r (.element name)).new r cm).st q n = if q = r ∧ n = w.next + 1 then some ⟨cm.kind, [], none⟩
      else if q = r ∧ n = w.next then some ⟨.element name [], [], none⟩ else w.st q n := fun q n => by
    rw [new_at, new_at]; rfl
  have h2 := app_at (w := (w.new r (.element name)).new r cm) (r := r) (p := w.next) (c := w.next + 1) (Kc := cm.kind) (Lc := []) (L := [])
    (K := .element name []) (o := none) (by rw [h1]; simp)
    (by rw [h1]; simp) (by omega)
  have h3 := bef_at (w := ((w.new r (.element name)).new r cm).app r w.next (w.next + 1)) (r := r) (c := w.next) (a := a) (p := p)
    (pre := pre) (post := post) (K := K) (o := o) (Kc := .element name []) (Lc := [w.next + 1]) (by rw [h2]; simp) (by rw [h2, h1]; simp [ne_next n4, e, show p ≠ w.next + 1 by omega])
    ⟨Ka, La, by rw [h2, h1]; simp [ne_next n3, ea, show a ≠ w.next + 1 by omega]⟩ (Ne.symm (ne_next n4)) n2
  have h : ∀ q n, (w.openElem r name a).st q n = _ := h3
  exact {
    frame := fun q n hn _ hq => by rw [h, h2, h1]; simp [ne_next hn, hq, show n ≠ w.next + 1 by omega]
    par := by rw [h, e]; simp [ne_next n4, withKids, tops]
    good := by
      refine ⟨by rw [h]; simp [tops], ?_, trivial⟩
      rw [h, h2]; simp [show ¬w.next + 1 = p by omega]
    le := show w.next ≤ w.next + 1 + 1 by omega
    led := ⟨[], [], by simp [World.openElem, World.new, World.bef, World.app, World.on], fun n => by
        have := count_one w.next n; have := count_one (w.next + 1) n
        have := fresh_add (show w.next ≤ w.next + 1 by omega) (show w.next + 1 ≤ w.next + 1 + 1 by omega) n
        simp only [ids, List.append_nil, List.count_nil]
        show 0 + fresh w.next (w.next + 1 + 1) n = _
        rw [show ([w.next, w.next + 1] : List Nat) = [w.next] ++ [w.next + 1] from rfl, List.count_append]; omega,
      fun c => by simp [crs, opened, closed], by simp [closed], by simp⟩ }

/-- **The two sides of a new crossing** (sec-crossrenderers steps 6 to 10): one node before the anchor in the store of
    the host; and in the store of the guest a container with the nodes that it had and two markers after them. -/
theorem cross_step {a : Nat} {gu : Rd} (c : Conn) (props : E → E) (g : Reg w r p pre (a :: post) (.nil : Inst E)) (ha : Anc w r p a)
    (hg : gu ≠ r) : Step w r p pre (a :: post) (.nil : Inst E) (w.cross r gu c a) (.cross (crOf w r gu c) props .nil) := by
  obtain ⟨K, o, e⟩ := g.ex
  obtain ⟨n1, n2, n3, n4, _⟩ := g.ne
  simp only [tops, List.nil_append] at e
  generalize hw0 : ({ w with calls := w.calls + 1, log := w.log ++ [Ev.opened (crOf w r gu c)] } : World) = w0
  have a1 : w0.st = w.st := by rw [← hw0]
  have a2 : w0.next = w.next := by rw [← hw0]
  have a3 : w0.log = w.log ++ [Ev.opened (crOf w r gu c)] := by rw [← hw0]
  obtain ⟨Ka, La, ea⟩ := ha
  generalize hk : c.node.getD (markerKind r) = nk
  have h : ∀ q n, (w0.add r nk a).st q n = if q = r ∧ n = w.next then some ⟨nk.kind, [], some p⟩
      else if q = r ∧ n = p then some ⟨K, pre ++ w.next :: a :: post, o⟩ else w.st q n := fun q n => by
    have := bef_at (w := w0.new r nk) (c := w0.next) (r := r) (p := p) (a := a) (pre := pre) (post := post) (K := K) (o := o) (Kc := nk.kind) (Lc := [])
      (by rw [new_at]; simp) (by rw [new_at, a1, a2]; simp [ne_next n4, e])
      ⟨Ka, La, by rw [new_at, a1, a2]; simp [ne_next n3, ea]⟩ (by rw [a2]; exact Ne.symm (ne_next n4)) n2 q n
    unfold World.add
    rw [this, new_at, a1, a2]
    by_cases h : q = r ∧ n = w.next <;> simp [h]
  generalize hw1 : w0.add r nk a = w1 at h
  have b1 : w1.next = w.next + 1 := by rw [← hw1, ← a2]; rfl
  have b2 : w1.log = w0.log := by rw [← hw1]; rfl
  have h' : ∀ q n, (w1.give gu c.box c.old).st q n = if q = gu then (if n = w1.next then some ⟨c.box.kind, List.range' (w1.next + 1) c.old.length, none⟩
      else if w1.next < n ∧ n < w1.next + 1 + c.old.length then some ⟨((c.old[n - w1.next - 1]?).getD cm).kind, [], some w1.next⟩ else w1.st gu n)
      else w1.st q n := fun q n => by
    show (w1.on gu fun s n => if n = w1.next then some ⟨c.box.kind, List.range' (w1.next + 1) c.old.length, none⟩
      else if w1.next < n ∧ n < w1.next + 1 + c.old.length then some ⟨((c.old[n - w1.next - 1]?).getD cm).kind, [], some w1.next⟩ else s n).st q n = _
    rw [on_at]
  generalize hw2 : w1.give gu c.box c.old = w2 at h'
  have c1 : w2.next = w.next + 2 + c.old.length := by rw [← hw2]; show w1.next + 1 + _ = _; omega
  have c2 : w2.log = w1.log := by rw [← hw2]; rfl
  have m1 : ∀ q n, ((w2.new gu (markerKind gu)).new gu (markerKind gu)).st q n = if q = gu ∧ n = w2.next + 1 then some ⟨(markerKind gu).kind, [], none⟩
      else if q = gu ∧ n = w2.next then some ⟨(markerKind gu).kind, [], none⟩ else w2.st q n := fun q n => by
    rw [new_at, new_at]; rfl
  have m2 := app_at (w := (w2.new gu (markerKind gu)).new gu (markerKind gu)) (r := gu) (p := w.next + 1) (c := w2.next) (by rw [m1]; simp)
    (L := List.range' (w1.next + 1) c.old.length) (K := c.box.kind) (o := none) (Kc := (markerKind gu).kind) (Lc := [])
    (by rw [m1, h']; simp [b1, show w.next ≠ w2.next by omega, show w.next + 1 ≠ w2.next by omega]) (by omega)
  have m3 := app_at (w := ((w2.new gu (markerKind gu)).new gu (markerKind gu)).app gu (w.next + 1) w2.next) (r := gu) (p := w.next + 1) (c := w2.next + 1)
    (L := List.range' (w1.next + 1) c.old.length ++ [w2.next]) (K := c.box.kind) (o := none) (Kc := (markerKind gu).kind) (Lc := [])
    (by rw [m2, m1]; simp [show ¬w2.next = w.next by omega])
    (by rw [m2]; simp [show ¬w.next + 1 = w2.next by omega]) (by omega)
  have hF : w.cross r gu c a = (w2.marks gu (w.next + 1)) := by
    unfold World.cross
    simp only [hw0, hk, hw1, hw2]
  have hS : ∀ q n, (w.cross r gu c a).st q n = if q = gu ∧ n = w2.next + 1 then some ⟨(markerKind gu).kind, [], some (w.next + 1)⟩
      else if q = gu ∧ n = w.next + 1 then some ⟨c.box.kind, List.range' (w1.next + 1) c.old.length ++ [w2.next] ++ [w2.next + 1], none⟩
      else if q = gu ∧ n = w2.next then some ⟨(markerKind gu).kind, [], some (w.next + 1)⟩ else w2.st q n := fun q n => by
    rw [hF]
    refine (m3 q n).trans ?_
    rw [m2, m1]
    by_cases e1 : q = gu ∧ n = w2.next + 1
    · simp [e1]
    · by_cases e2 : q = gu ∧ n = w.next + 1
      · simp [e2]
      · by_cases e3 : q = gu ∧ n = w2.next <;> simp [e1, e2, e3]
  have hN : (w.cross r gu c a).next = w.next + 4 + c.old.length := by rw [hF]; show w2.next + 1 + 1 = _; omega
  have hL : (w.cross r gu c a).log = w.log ++ [Ev.opened (crOf w r gu c)] := by rw [hF]; show w2.log = _; rw [c2, b2, a3]
  have hR : ∀ n, ¬(n = w.next + 1) → ¬(n = w2.next) → ¬(n = w2.next + 1) → (w.cross r gu c a).st r n = w1.st r n := fun n h1 h2 h3 => by
    rw [hS, h']; simp [h1, h2, h3, Ne.symm hg]
  refine {
    frame := fun q n hn _ hq => ?_
    par := ?_
    good := ⟨rfl, hg, ?_, ?_, fun x hx => ?_, ?_, ?_, trivial⟩
    le := by omega
    led := ⟨[], [.opened (crOf w r gu c)], hL, fun n => ?_, fun d => by simp [crs, opened, closed], by simp [closed], by simp⟩ }
  · have : ¬(w.next + 1 < n ∧ n < w.next + 1 + 1 + c.old.length) := by omega
    rw [hS, h', b1, h, h]
    by_cases e1 : q = gu
    · subst e1
      simp [ne_next hn, hq, show n ≠ w.next + 1 by omega, show n ≠ w2.next by omega, show n ≠ w2.next + 1 by omega, this]
    · simp [e1, ne_next hn, hq]
  · rw [hR p (by omega) (by omega) (by omega), h, e]; simp [ne_next n4, withKids, tops, crOf]
  · show (w.cross r gu c a).st r w.next = _
    rw [hR _ (by omega) (by omega) (by omega), h]; simp [crOf, hk]
  · show (w.cross r gu c a).st gu (w.next + 1) = _
    rw [hS, c1, b1]; simp [show ¬w.next + 1 = w.next + 3 + c.old.length by omega, show w.next + 2 + c.old.length + 1 = w.next + 3 + c.old.length by omega, crOf, tops]
  · simp only [crOf, List.mem_range'_1] at hx
    show ∃ K : NewKind, (w.cross r gu c a).st gu x = _
    rw [hS, h', b1]
    simp [show ¬x = w2.next + 1 by omega, show ¬x = w2.next by omega, show ¬x = w.next + 1 by omega, crOf]
    exact ⟨(c.old[x - (w.next + 1) - 1]?).getD cm, by rw [ite_eq_left (by omega)]⟩
  · show (w.cross r gu c a).st gu (w.next + 2 + c.old.length) = _
    rw [← c1, hS]; simp [show ¬w2.next = w.next + 1 by omega, crOf]
  · show (w.cross r gu c a).st gu (w.next + 3 + c.old.length) = _
    rw [show w.next + 3 + c.old.length = w2.next + 1 by omega, hS]; simp [crOf]
  · have k1 := count_one w.next n
    have k2 := count_one (w.next + 1) n
    have k3 := count_range' (w.next + 2) c.old.length n
    have k4 := count_one (w.next + 2 + c.old.length) n
    have k5 := count_one (w.next + 3 + c.old.length) n
    rw [hN]
    simp only [ids, List.count_nil, crOf, List.append_nil]
    rw [show ([w.next, w.next + 1, w.next + 2 + c.old.length, w.next + 3 + c.old.length] : List Nat) =
      [w.next] ++ ([w.next + 1] ++ ([w.next + 2 + c.old.length] ++ [w.next + 3 + c.old.length])) from rfl]
    simp only [List.count_append]
    rw [k1, k2, k3, k4, k5]
    have j1 := fresh_add (show w.next ≤ w.next + 1 by omega) (show w.next + 1 ≤ w.next + 2 by omega) n
    have j2 := fresh_add (show w.next ≤ w.next + 2 by omega) (show w.next + 2 ≤ w.next + 2 + c.old.length by omega) n
    have j3 := fresh_add (show w.next ≤ w.next + 2 + c.old.length by omega) (show w.next + 2 + c.old.length ≤ w.next + 2 + c.old.length + 1 by omega) n
    have j4 := fresh_add (show w.next ≤ w.next + 2 + c.old.length + 1 by omega) (show w.next + 2 + c.old.length + 1 ≤ w.next + 4 + c.old.length by omega) n
    rw [show w.next + 3 + c.old.length = w.next + 2 + c.old.length + 1 by omega, show w.next + 2 + c.old.length + 1 + 1 = w.next + 4 + c.old.length by omega]
    rw [show w.next + 1 + 1 = w.next + 2 from rfl]
    omega

end

end SvelteElements.Pkg22CustomRenderers07
