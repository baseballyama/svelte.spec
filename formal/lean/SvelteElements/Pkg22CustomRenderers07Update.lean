/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": rendering and updating are steps of a region
  (`mk_step`, `upd_step`): for every template, instance, scope, renderer and answers of the renderers, also when an
  exception is thrown, the region of the content changes from what it was to the nodes of the resulting instance, at
  the same position of the parent, and nothing else changes in any store.
-/
import SvelteElements.Pkg22CustomRenderers07Run

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements

set_option autoImplicit false

variable {E : Type}

/-! ## Lists of items -/

theorem ofL_append (A B : List (String × Inst E)) : tops (ofL (A ++ B)) = tops (ofL A) ++ tops (ofL B) ∧
    ids (ofL (A ++ B)) = ids (ofL A) ++ ids (ofL B) ∧ crs (ofL (A ++ B)) = crs (ofL A) ++ crs (ofL B) := by
  induction A with
  | nil => simp [ofL, tops, ids, crs]
  | cons a A ih => obtain ⟨h1, h2, h3⟩ := ih; simp [ofL, tops, ids, crs, h1, h2, h3]

theorem good_append {st : Rd → S} {r : Rd} {o : Option Nat} (A B : List (String × Inst E)) :
    Good st r o (ofL (A ++ B)) ↔ Good st r o (ofL A) ∧ Good st r o (ofL B) := by
  induction A with
  | nil => simp [ofL, Good]
  | cons a A ih => simp only [List.cons_append, ofL, Good, ih]; exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem items_ofL : ∀ l : List (String × Inst E), Items (ofL l)
  | [] => trivial
  | _ :: l => items_ofL l

theorem ofL_toL : ∀ i : Inst E, Items i → ofL (toL i) = i
  | .nil, _ => rfl
  | .item k a rest, h => by simp only [toL, ofL]; rw [ofL_toL rest h]

theorem pull_eq (key : String) : ∀ (l : List (String × Inst E)) (a : Inst E) (l' : List (String × Inst E)), pull key l = some (a, l') →
    ∃ A B, l = A ++ (key, a) :: B ∧ l' = A ++ B
  | [], _, _, h => by simp [pull] at h
  | (k, b) :: l, a, l', h => by
    unfold pull at h
    by_cases e : k = key
    · simp only [e, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], l, by simp [e, h.1], h.2.symm⟩
    · simp only [e, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', l1⟩, h1, h2⟩ := h
      obtain ⟨A, B, rfl, e2⟩ := pull_eq key l b' l1 h1
      simp only [Prod.mk.injEq] at h2
      exact ⟨(k, b) :: A, B, by simp [h2.1], by simp [← h2.2, e2]⟩

section
variable {w w1 : World} {r : Rd} {p : Nat} {pre post : List Nat} {i j : Inst E}

theorem Reg.sep (g : Reg w r p pre post i) : Sep i := fun n => by have := g.cnt n; omega

theorem Reg.p_not (g : Reg w r p pre post i) : p ∉ ids i := fun h => by
  have := g.cnt p; rw [mem_iff] at h; simp only [List.count_singleton_self] at this; omega

/-- The nodes of the region have the numbers of nodes that exist, all different. -/
theorem Reg.tops_nodup (g : Reg w r p pre post i) : (tops i).Nodup :=
  List.nodup_iff_count.mpr fun x => by have := g.cnt x; have := tops_ids i x; omega

/-- **A move** of an item to the end of an each block: only the children of the parent change. -/
theorem move_step {m : Nat} (A B D : List (String × Inst E)) (key : String) (a : Inst E)
    (g : Reg w r p pre (m :: post) (ofL (A ++ (key, a) :: B ++ D))) (hm : Anc w r p m) :
    Step w r p pre (m :: post) (ofL (A ++ (key, a) :: B ++ D)) (w.befs r m (tops a)) (ofL (A ++ B ++ (D ++ [(key, a)]))) := by
  obtain ⟨K, o, e⟩ := g.ex
  obtain ⟨n1, n2, _, _, _⟩ := g.ne
  have hT : tops (ofL (A ++ (key, a) :: B ++ D)) = tops (ofL A) ++ (tops a ++ (tops (ofL B) ++ tops (ofL D))) := by
    simp [(ofL_append _ _).1, ofL, tops]
  have hI : ∀ n, (ids (ofL (A ++ (key, a) :: B ++ D))).count n =
      (ids (ofL A)).count n + (ids a).count n + (ids (ofL B)).count n + (ids (ofL D)).count n := fun n => by
    simp only [(ofL_append _ _).2.1, ofL, ids, List.count_append]; omega
  have hX : ∀ n, (crs (ofL (A ++ (key, a) :: B ++ D))).count n =
      (crs (ofL A)).count n + (crs a).count n + (crs (ofL B)).count n + (crs (ofL D)).count n := fun n => by
    simp only [(ofL_append _ _).2.2, ofL, crs, List.count_append]; omega
  have hc := g.cnt
  simp only [hI] at hc
  have tA := tops_ids (ofL A); have tB := tops_ids (ofL B); have tD := tops_ids (ofL D); have ta := tops_ids a
  have hG := g.good
  rw [good_append, good_append] at hG
  have hz : ∀ n, n ∈ pre ++ tops (ofL A) → 0 < pre.count n + (tops (ofL A)).count n := fun n h => by
    rw [mem_iff, List.count_append] at h; exact h
  have hm1 : (m :: post).count m = post.count m + 1 := List.count_cons_self
  obtain ⟨d1, d2, _, d4, d5⟩ := befs_same r p m (pre ++ tops (ofL A)) post K o (tops a) (tops (ofL B) ++ tops (ofL D)) w
    (by rw [e, hT]; simp) (hG.1.2.1.tops a r _) hm
    (fun h => by have := ta p; have := hc p; rw [mem_iff] at h; simp only [List.count_singleton_self] at this; omega) (Ne.symm n1)
    (fun x hx h => by have := hc x; have := ta x; have := tA x; have := hz x h; rw [mem_iff] at hx; omega)
    (fun h => by
      have := hc m; have := ta m; have := tA m; have := tB m; have := tD m
      rw [mem_iff] at h; simp only [List.count_append] at h; omega)
  have hF : ∀ q n, n ≠ p → (w.befs r m (tops a)).st q n = w.st q n := fun q n h => d5 q n fun e => h e.2
  have hF' : ∀ (x : Inst E), (∀ n, (ids x).count n ≤ (ids (ofL (A ++ (key, a) :: B ++ D))).count n) → Good w.st r (some p) x →
      Good (w.befs r m (tops a)).st r (some p) x := fun x hx h => h.frame x r _ fun q n hn => hF q n fun h => g.p_not (by
        rw [mem_iff] at hn ⊢; rw [← h]; exact Nat.lt_of_lt_of_le hn (hx n))
  exact {
    frame := fun q n _ _ h => d5 q n h
    par := by rw [d4, e]; simp [withKids, (ofL_append _ _).1, ofL, tops]
    good := by
      rw [good_append, good_append, good_append]
      exact ⟨⟨hF' _ (fun n => by have := hI n; omega) hG.1.1, hF' _ (fun n => by have := hI n; omega) hG.1.2.2⟩,
        hF' _ (fun n => by have := hI n; omega) hG.2, hF' _ (fun n => by have := hI n; omega) hG.1.2.1, trivial⟩
    le := Nat.le_of_eq d1.symm
    led := ⟨[], [], by simp [d2], fun n => by
        rw [d1, fresh_self, hI]; simp only [(ofL_append _ _).2.1, ofL, ids, List.count_append, List.count_nil]; omega,
      fun c => by rw [hX]; simp only [(ofL_append _ _).2.2, ofL, crs, List.count_append, opened, closed, List.filterMap_nil, List.count_nil]; omega,
      by simp [closed], by simp⟩ }

/-- What a function that renders content before the marker `m` of a block guarantees. -/
def Goes (go : E → World → Out E) (r : Rd) (p m : Nat) (post : List Nat) : Prop :=
  ∀ σ w pre, Reg w r p pre (m :: post) (.nil : Inst E) → Anc w r p m → Step w r p pre (m :: post) .nil (go σ w).w (go σ w).i

theorem arr_step {go : E → World → Out E} {m : Nat} (hgo : Goes go r p m post) : ∀ (l : List (String × E))
    (rem done : List (String × Inst E)) (w : World), Reg w r p pre (m :: post) (ofL (rem ++ done)) → Anc w r p m →
    Step w r p pre (m :: post) (ofL (rem ++ done)) (arr go r m l rem done w).w (ofL (arr go r m l rem done w).l)
  | [], rem, done, w, g, _ => Step.refl g
  | (key, σ) :: l, rem, done, w, g, hm => by
    unfold arr
    cases h : pull key rem with
    | some x =>
      obtain ⟨a, rem'⟩ := x
      obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem a rem' h
      have s := move_step A B done key a g hm
      exact s.trans g (arr_step hgo l (A ++ B) (done ++ [(key, a)]) _ (s.reg g) (s.anc g hm (by simp)))
    | none =>
      have g1 : Reg w r p (pre ++ tops (ofL (rem ++ done))) ([] ++ m :: post) (.nil : Inst E) :=
        g.ctx (R := ids (ofL (rem ++ done))) trivial (by simp [tops]) (by simp [ids]) (fun n => by have := tops_ids (ofL (rem ++ done)) n; simp; omega)
      have s1 := hgo σ w _ g1 hm
      have hT := (ofL_append (rem ++ done) [(key, (go σ w).i)]).1
      have hI := (ofL_append (rem ++ done) [(key, (go σ w).i)]).2.1
      have hX := (ofL_append (rem ++ done) [(key, (go σ w).i)]).2.2
      have s : Step w r p pre (m :: post) (ofL (rem ++ done)) (go σ w).w (ofL (rem ++ (done ++ [(key, (go σ w).i)]))) := by
        rw [← List.append_assoc]
        refine Step.ctx (j := .nil) (j' := (go σ w).i) (u := tops (ofL (rem ++ done))) (v := []) (h := s1) (R := ids (ofL (rem ++ done))) (X := crs (ofL (rem ++ done))) g (fun st' h1 h2 => ?_) (by rw [hT]; simp [ofL, tops])
          (by simp [ids]) (fun n => by rw [hI]; simp only [ofL, ids, List.count_append, List.count_nil]; omega) (by simp [crs])
          (fun n => by rw [hX]; simp only [ofL, crs, List.count_append, List.count_nil]; omega)
        rw [good_append]
        exact ⟨g.good.frame _ _ _ h2, h1, trivial⟩
      cases h2 : (go σ w).err with
      | some e => simpa only [h, h2] using s
      | none =>
        simp only [h2]
        exact s.trans g (arr_step hgo l rem (done ++ [(key, (go σ w).i)]) _ (s.reg g) (s.anc g hm (by simp)))

/-! ## Blocks -/

/-- A step of the content of a block, before its marker `m`, is a step of the block. -/
theorem block_step (C : Inst E → Inst E) (Ok : Inst E → Prop) {m : Nat} (hT : ∀ k, tops (C k) = tops k ++ [m]) (hI : ∀ k, ids (C k) = [m] ++ ids k)
    (hX : ∀ k, crs (C k) = crs k) (hG : ∀ st k, Ok k → st r m = some ⟨cm.kind, [], some p⟩ → Good st r (some p) k → Good st r (some p) (C k))
    (hG' : ∀ st k, Good st r (some p) (C k) → st r m = some ⟨cm.kind, [], some p⟩ ∧ Good st r (some p) k) (g : Reg w r p pre post (C i))
    (hok : Ok j) (hs : Reg w r p pre (m :: post) i → Anc w r p m → Step w r p pre (m :: post) i w1 j) :
    Step w r p pre post (C i) w1 (C j) := by
  obtain ⟨h1, h2⟩ := hG' _ _ g.good
  have g1 : Reg w r p (pre ++ []) ([m] ++ post) i := g.ctx (R := [m]) h2 (by rw [hT]; simp) (fun n => by rw [hI, List.count_append]; omega) (by simp)
  rw [List.append_nil] at g1
  refine Step.ctx (j := i) (j' := j) (u := []) (v := [m]) (R := [m]) (X := []) g (by rw [List.append_nil]; exact hs g1 ⟨_, _, h1⟩)
    (fun st' h3 h4 => hG _ _ hok (by rw [h4 r m (by simp)]; exact h1) h3) (by rw [hT]; simp)
    (fun n => by rw [hI, List.count_append]; omega) (fun n => by rw [hI, List.count_append]; omega) (by simp [hX]) (by simp [hX])

section bnd
variable {m : Nat} {h : Props} {arg : Err → E → E} {f pe t : Tm E}

theorem bnd_marker {st : Rd → S} {o : Option Nat} {s : Shown} {k q : Inst E} (hG : Good st r o (.bnd m h arg f pe t s k q)) :
    st r m = some ⟨cm.kind, [], o⟩ := by cases s <;> exact hG.1

/-- The marker, the fragment and the nodes of the parts of a boundary are different. -/
theorem bnd_count {s : Shown} {k q : Inst E} (g : Reg w r p pre post (.bnd m h arg f pe t s k q)) (n : Nat) :
    [p].count n + pre.count n + post.count n + [m].count n + s.frag.count n + (ids k).count n + (ids q).count n ≤ 1 := by
  have := g.cnt n; simp only [ids, List.count_append] at *; omega

/-- Destroying both parts of a boundary. -/
theorem clear_step {s : Shown} {k q : Inst E} (e : Err) (g : Reg w r p pre post (.bnd m h arg f pe t s k q)) :
    Step w r p pre post (.bnd m h arg f pe t s k q) (kill q r (kill k r w)) (.bnd m h arg f pe t (.failed e) .nil .nil) := by
  have h0 := bnd_marker g.good
  have hc := bnd_count g
  have s1 : Step w r p pre post (.bnd m h arg f pe t s k q) (kill k r w) (.bnd m h arg f pe t s .nil q) := by
    cases s with
    | wait v =>
      obtain ⟨g1, g2, g3, g4⟩ := g.good
      have hv := hc v
      simp only [Shown.frag, List.count_singleton_self] at hv
      have g' : Reg w r v [] [] k := g.deep (R := [v] ++ ([m] ++ ids q)) g3 ⟨.fragment, none, by rw [g2]; simp⟩
        (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [List.count_append, List.count_nil]; omega)
      refine Step.deep (j := k) (j' := .nil) (R := [v] ++ ([m] ++ ids q)) (X := crs q) g (kill_step g') (by simp) (fun st' _ h2 h3 => ?_) (by simp [tops])
        (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [ids, Shown.frag, List.count_append]; omega)
        (fun n => by simp only [crs, List.count_append]) (fun n => by simp only [crs, List.count_append])
      have hmv : m ≠ v := by rintro rfl; simp only [List.count_singleton_self] at hv; omega
      exact ⟨by rw [h2 r m (by simp) fun e => hmv e.2]; exact g1, by rw [h3, g2]; simp [withKids, tops], trivial, g4.frame q _ _ fun q' n hn =>
        h2 q' n (by simp [hn]) fun e => by rw [e.2, mem_iff] at hn; omega⟩
    | ok =>
      obtain ⟨g1, g2, rfl⟩ := g.good
      exact block_step (fun k => .bnd m h arg f pe t .ok k .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag]) (by simp [crs])
        (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) g trivial fun g _ => kill_step g
    | failed e =>
      obtain ⟨g1, g2, rfl⟩ := g.good
      exact block_step (fun k => .bnd m h arg f pe t (.failed e) k .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag]) (by simp [crs])
        (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) g trivial fun g _ => kill_step g
  have g1 := s1.reg g
  have h1 := bnd_marker g1.good
  have s2 : Step (kill k r w) r p pre post (.bnd m h arg f pe t s .nil q) (kill q r (kill k r w)) (.bnd m h arg f pe t s .nil .nil) := by
    cases s with
    | wait v =>
      obtain ⟨a1, a2, _, a4⟩ := g1.good
      have g' : Reg (kill k r w) r p (pre ++ []) ([m] ++ post) q := g1.ctx (R := [m] ++ [v]) a4 (by simp [tops])
        (fun n => by simp only [ids, Shown.frag, List.count_append, List.count_nil]; omega) (fun n => by simp only [List.count_append, List.count_nil]; omega)
      exact Step.ctx (j := q) (j' := .nil) (u := []) (v := [m]) (R := [m] ++ [v]) (X := []) g1 (kill_step g')
        (fun st' _ h2 => ⟨by rw [h2 r m (by simp)]; exact a1, by rw [h2 r v (by simp)]; exact a2, trivial, trivial⟩) (by simp [tops])
        (fun n => by simp only [ids, Shown.frag, List.count_append, List.count_nil]; omega)
        (fun n => by simp only [ids, Shown.frag, List.count_append, List.count_nil]; omega) (by simp [crs]) (by simp [crs])
    | ok => obtain ⟨_, _, rfl⟩ := g1.good; exact Step.refl g1
    | failed e => obtain ⟨_, _, rfl⟩ := g1.good; exact Step.refl g1
  have s3 := s1.trans g s2
  have g3 := s3.reg g
  exact s3.trans g (Step.forget g3 rfl rfl rfl ⟨bnd_marker g3.good, trivial, rfl⟩ (by cases s <;> simp [tops]) s.frag
    (fun n => by simp only [ids, List.count_append, List.count_nil, Shown.frag]; omega) (by simp [crs]))

/-- **What a boundary does with an exception** is a step of the boundary. -/
theorem caught_step {go : E → World → Out E} {s : Shown} {k q : Inst E} (σ : E) (e : Err) (hgo : Goes go r p m post)
    (g : Reg w r p pre post (.bnd m h arg f pe t s k q)) :
    Step w r p pre post (.bnd m h arg f pe t s k q) (caught go r σ m h arg f pe t s k q e w).w (caught go r σ m h arg f pe t s k q e w).i := by
  unfold caught
  by_cases hA : h.able = true
  · simp only [hA, ite_true]
    have s1 := clear_step e g
    have g1 := s1.reg g
    have s2 : Step w r p pre post (.bnd m h arg f pe t s k q) (if h.on = true then (kill q r (kill k r w)).say (.onerror e) else kill q r (kill k r w))
        (.bnd m h arg f pe t (.failed e) .nil .nil) := by
      by_cases hO : h.on = true
      · simp only [hO, ite_true]; exact s1.trans g (Step.said g1 e)
      · simp only [hO]; exact s1
    generalize (if h.on = true then (kill q r (kill k r w)).say (.onerror e) else kill q r (kill k r w)) = w2 at s2
    by_cases hF : h.failed = true
    · simp only [hF, ite_true]
      exact s2.trans g (block_step (fun k => .bnd m h arg f pe t (.failed e) k .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag])
        (by simp [crs]) (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) (s2.reg g) trivial fun g a => hgo _ _ _ g a)
    · simp only [hF]; exact s2
  · simp only [hA]; exact Step.refl g

/-- The content of a boundary that waits is moved into a new fragment. -/
theorem hide_step {k : Inst E} (g : Reg w r p pre post (.bnd m h arg f pe t .ok k .nil)) :
    Step w r p pre post (.bnd m h arg f pe t .ok k .nil) ((w.new r .fragment).apps r w.next (tops k)) (.bnd m h arg f pe t (.wait w.next) k .nil) := by
  obtain ⟨K, o, e⟩ := g.ex
  obtain ⟨g1, g2, _⟩ := g.good
  have hc := bnd_count g
  have tk := tops_ids k
  have hp := g.lt p (by simp)
  have hk : ∀ x ∈ ids k, x < w.next := fun x hx => g.lt x (by simp [ids, hx])
  have hm := g.lt m (by simp [ids])
  have hpk : p ∉ ids k := fun h => by have := hc p; rw [mem_iff] at h; simp only [List.count_singleton_self] at this; omega
  have hN : ∀ q n, n < w.next → (w.new r .fragment).st q n = w.st q n := fun q n h => by rw [new_at]; simp [ne_next h]
  obtain ⟨d1, d2, _, d4, d5, d6, d7⟩ := apps_ok r p w.next pre ([m] ++ post) K .fragment o none (by omega) (tops k) [] (w.new r .fragment)
    (by rw [hN r p hp, e]; simp [tops]) (by rw [new_at]; simp [NewKind.kind])
    (fun x hx => by rw [hN r x (hk x (mem_ids hx))]; exact g2.tops k r _ x hx) (fun h => hpk (mem_ids h))
    (fun h => by have := hk _ (mem_ids h); omega) (fun x hx h => by have := hc x; have := tk x; rw [mem_iff] at hx h; omega)
    (List.nodup_iff_count.mpr fun x => by have := hc x; have := tk x; omega)
  have hF : ∀ q n, n < w.next → ¬(q = r ∧ (n = p ∨ n ∈ tops k)) → ((w.new r .fragment).apps r w.next (tops k)).st q n = w.st q n := fun q n h1 h2 => by
    rw [d7 q n fun e => h2 ⟨e.1, e.2.elim .inl fun h => .inr (h.resolve_left (ne_next h1))⟩, hN q n h1]
  exact {
    frame := fun q n h1 h2 h3 => hF q n h1 fun e => e.2.elim (fun h => h3 ⟨e.1, h⟩) fun h => h2 (by simp [ids, mem_ids h])
    par := by rw [d4, e]; simp [withKids, tops]
    good := by
      refine ⟨(hF r m hm fun e => ?_).trans g1, by rw [d5]; simp, g2.move k r _ (fun n => by have := hc n; omega) (fun x hx => by rw [d6 x hx, hN r x (hk x (mem_ids hx))]; rfl)
        (fun q n hn hq => hF q n (hk n hn) fun e => e.2.elim (fun h => hpk (h ▸ hn)) fun h => hq ⟨e.1, h⟩), trivial⟩
      have := hc m
      have h0 : [m].count m = 1 := List.count_singleton_self
      rcases e.2 with h | h
      · have : [p].count m = 1 := by rw [h]; exact List.count_singleton_self
        omega
      · have := tk m; rw [mem_iff] at h; omega
    le := by rw [d1]; exact Nat.le_succ _
    led := ⟨[], [], by rw [d2]; simp [World.new, World.on], fun n => by
        have := count_one w.next n
        rw [d1]; show _ + fresh w.next (w.next + 1) n = _
        simp only [ids, Shown.frag, List.count_append, List.count_nil]; omega,
      fun c => by simp [crs, opened, closed], by simp [closed], by simp⟩ }

/-- The content of a boundary that waited is moved from the fragment before the marker of the boundary. -/
theorem reveal_step {v : Nat} {k : Inst E} (g : Reg w r p pre post (.bnd m h arg f pe t (.wait v) k .nil)) :
    Step w r p pre post (.bnd m h arg f pe t (.wait v) k .nil) (w.befs r m (tops k)) (.bnd m h arg f pe t .ok k .nil) := by
  obtain ⟨K, o, e⟩ := g.ex
  obtain ⟨g1, g2, g3, _⟩ := g.good
  have hc := bnd_count g
  simp only [Shown.frag] at hc
  have tk := tops_ids k
  have hpk : p ∉ ids k := fun h => by have := hc p; rw [mem_iff] at h; simp only [List.count_singleton_self] at this; omega
  have hvk : v ∉ ids k := fun h => by have := hc v; rw [mem_iff] at h; simp only [List.count_singleton_self] at this; omega
  have hvp : v ≠ p := by rintro rfl; have := hc v; simp only [List.count_singleton_self] at this; omega
  have hmp : m ≠ p := by rintro rfl; have := hc m; simp only [List.count_singleton_self] at this; omega
  have hmv : m ≠ v := by rintro rfl; have := hc m; simp only [List.count_singleton_self] at this; omega
  have hmk : m ∉ pre ++ tops k := fun h => by
    have := tk m; have := hc m; rw [mem_iff, List.count_append] at h; simp only [List.count_singleton_self] at this; omega
  obtain ⟨d1, d2, _, d4, d5, d6⟩ := befs_from r p v m post K .fragment o none hvp (tops k) pre w (by rw [e]; simp [tops]) g2
    (g3.tops k r _) ⟨_, _, g1⟩ (fun h => hpk (mem_ids h)) (fun h => hvk (mem_ids h)) hmk hmp hmv
    (List.nodup_iff_count.mpr fun x => by have := hc x; have := tk x; omega)
  have hm6 := d6 r m fun e => e.2.elim hmp fun h => h.elim hmv fun h => hmk (List.mem_append_right _ h)
  exact {
    frame := fun q n _ h2 h3 => d6 q n fun e => by
      simp only [ids, Shown.frag, List.mem_append, List.mem_singleton, not_or] at h2
      rcases e.2 with h | h | h
      · exact h3 ⟨e.1, h⟩
      · exact h2.2.1 h
      · exact h2.2.2.1 (mem_ids h)
    par := by rw [d4, e]; simp [withKids, tops]
    good := ⟨hm6.trans g1, g3.move k r _ (fun n => by have := hc n; omega) d5 fun q n hn hq => d6 q n fun e =>
        e.2.elim (fun h => hpk (h ▸ hn)) fun h => h.elim (fun h => hvk (h ▸ hn)) fun h => hq ⟨e.1, h⟩, rfl⟩
    le := Nat.le_of_eq d1.symm
    led := ⟨[v], [], by simp [d2], fun n => by
        rw [d1, fresh_self]; simp only [ids, Shown.frag, List.count_append, List.count_nil]; omega,
      fun c => by simp [crs, opened, closed], by simp [closed], by simp⟩ }

end bnd

/-! ## Content in another parent -/

/-- A step of the content of an element is a step of the element. -/
theorem elem_inner {n m : Nat} {name : String} (g : Reg w r p pre post (.elem n m name i))
    (h : Reg w r n [] [m] i → Anc w r n m → Step w r n [] [m] i w1 j) : Step w r p pre post (.elem n m name i) w1 (.elem n m name j) := by
  obtain ⟨e1, e2, e3⟩ := g.good
  have hs := g.sep n
  have hI : ∀ (k : Inst E) x, (ids (Inst.elem n m name k)).count x = (ids k).count x + ([n] ++ [m]).count x := fun k x => by
    simp only [ids, show ([n, m] : List Nat) = [n] ++ [m] from rfl, List.count_append]; omega
  have hnm : ¬(r = r ∧ m = n) := fun e => by
    have h1 : [m].count n = 1 := by rw [e.2]; exact List.count_singleton_self
    have h2 : [n].count n = 1 := List.count_singleton_self
    rw [hI i n, List.count_append] at hs; omega
  exact Step.deep (R := [n] ++ [m]) (X := []) g
    (h (g.deep (R := [n] ++ [m]) e3 ⟨_, _, e1⟩ (hI i) (fun x => by simp only [List.count_append, List.count_nil]; omega)) ⟨_, _, e2⟩)
    (by simp) (fun st' h1 h2 h3 => ⟨by rw [h3, e1]; rfl, by rw [h2 r m (by simp) hnm]; exact e2, h1⟩) rfl (hI i) (hI j) (by simp [crs]) (by simp [crs])

/-- A step of the content of a crossing, in the container and with the guest renderer, is a step of the crossing. -/
theorem cross_inner {c : Cr} {props : E → E} (g : Reg w r p pre post (.cross c props i))
    (h : Reg w c.guest c.box (c.old ++ [c.start]) [c.stop] i → Anc w c.guest c.box c.stop →
      Step w c.guest c.box (c.old ++ [c.start]) [c.stop] i w1 j) : Step w r p pre post (.cross c props i) w1 (.cross c props j) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := g.good
  have hI : ∀ (k : Inst E) x, (ids (Inst.cross c props k)).count x = (ids k).count x + ([c.node] ++ ([c.box] ++ ([c.start] ++ ([c.stop] ++ c.old)))).count x :=
    fun k x => by simp only [ids, show ([c.node, c.box, c.start, c.stop] : List Nat) = [c.node] ++ ([c.box] ++ ([c.start] ++ [c.stop])) from rfl, List.count_append]; omega
  have hd := g.sep c.box
  rw [hI] at hd
  simp only [List.count_append, List.count_singleton_self] at hd
  have hn : ∀ x, x ∈ [c.start] ∨ x ∈ [c.stop] ∨ x ∈ c.old → ¬(c.guest = c.guest ∧ x = c.box) := fun x hx e => by
    rw [e.2] at hx; simp only [mem_iff] at hx; omega
  exact Step.deep (R := [c.node] ++ ([c.box] ++ ([c.start] ++ ([c.stop] ++ c.old)))) (X := [c]) g
    (h (g.deep (R := [c.node] ++ ([c.box] ++ ([c.start] ++ ([c.stop] ++ c.old)))) e8 ⟨c.boxKind.kind, none, by rw [e4]; simp⟩ (hI i)
      (fun x => by simp only [List.count_append]; omega)) ⟨_, _, e7⟩)
    (by simp) (fun st' h1 h2 h3 => ⟨e1, e2, by rw [h2 r _ (by simp) fun e => e2 e.1.symm]; exact e3, by rw [h3, e4]; simp [withKids],
      fun x hx => by rw [h2 _ x (by simp [hx]) (hn x (.inr (.inr hx)))]; exact e5 x hx,
      by rw [h2 _ _ (by simp) (hn _ (.inl (by simp)))]; exact e6, by rw [h2 _ _ (by simp) (hn _ (.inr (.inl (by simp))))]; exact e7, h1⟩) rfl (hI i) (hI j)
    (fun x => by simp only [crs, List.count_append]; omega) (fun x => by simp only [crs, List.count_append]; omega)

/-! ## Rendering -/

/-- **Rendering is a step of a region** (renderer.mount.anchor, renderer.cross.container, renderer.cross.node): for every
    template, scope, renderer, anchor and answers of the renderers, also when it throws. -/
theorem mk_step (P : Answers) (t : Tm E) : ∀ (r : Rd) (p : Nat) (pre post : List Nat) (a : Nat) (σ : E) (w : World),
    Reg w r p pre (a :: post) (.nil : Inst E) → Anc w r p a →
    Step w r p pre (a :: post) .nil (mk P t r σ a w).w (mk P t r σ a w).i := by
  induction t with
  | nil => intro r p pre post a σ w g _; exact Step.refl g
  | seq x y ihx ihy =>
    intro r p pre post a σ w g ha
    unfold mk
    have s1 := ihx r p pre post a σ w g ha
    have s1' : Step w r p pre (a :: post) .nil (mk P x r σ a w).w (.seq (mk P x r σ a w).i .nil) :=
      s1.trans g (Step.forget (s1.reg g) rfl rfl rfl ⟨s1.good, trivial⟩ (by simp [tops]) [] (by simp [ids]) (by simp [crs]))
    cases h : (mk P x r σ a w).err with
    | some e => simpa only [h] using s1'
    | none =>
      simp only [h]
      have g1 := s1'.reg g
      refine s1'.trans g (Step.ctx (j := .nil) (u := tops (mk P x r σ a w).i) (v := []) (R := ids (mk P x r σ a w).i) (X := crs (mk P x r σ a w).i) g1
        (ihy r p _ _ a σ _ (g1.ctx (j := .nil) (u := tops (mk P x r σ a w).i) (v := []) (R := ids (mk P x r σ a w).i) trivial (by simp [tops]) (by simp [ids]) (fun n => by have := tops_ids (mk P x r σ a w).i n; simp; omega))
          (s1'.anc g ha (by simp)))
        (fun st' h1 h2 => ⟨s1.good.frame _ _ _ h2, h1⟩) (by simp [tops]) (by simp [ids]) (fun n => by simp only [ids, List.count_append]; omega)
        (by simp [crs]) (fun n => by simp only [crs, List.count_append]; omega))
  | text e =>
    intro r p pre post a σ w g ha
    unfold mk
    cases h : e σ with
    | error x => exact Step.refl g
    | ok s => exact leaf_step (.text s) g ha (fun _ h => h) rfl rfl rfl
  | wait e =>
    intro r p pre post a σ w g ha
    unfold mk
    cases h : e σ with
    | none => exact leaf_step (.text "") g ha (fun _ h => h) rfl rfl rfl
    | some x => cases x with
      | error x => exact Step.refl g
      | ok s => exact leaf_step (.text s) g ha (fun _ h => h) rfl rfl rfl
  | elem name k ih =>
    intro r p pre post a σ w g ha
    unfold mk
    have s1 := elem_step name g ha
    exact s1.trans g (elem_inner (s1.reg g) fun g a => ih _ _ _ _ _ _ _ g a)
  | place gu props k ih =>
    intro r p pre post a σ w g ha
    unfold mk
    have hcr : ∀ (_ : gu ≠ r), Step w r p pre (a :: post) .nil
        (match P w.calls with
          | .error m => (⟨{ w with calls := w.calls + 1 }, .nil, some (.user m)⟩ : Out E)
          | .ok c =>
            let o := mk P k gu (props σ) (crOf w r gu c).stop (w.cross r gu c a)
            ⟨o.w, .cross (crOf w r gu c) props o.i, o.err⟩).w
        (match P w.calls with
          | .error m => (⟨{ w with calls := w.calls + 1 }, .nil, some (.user m)⟩ : Out E)
          | .ok c =>
            let o := mk P k gu (props σ) (crOf w r gu c).stop (w.cross r gu c a)
            ⟨o.w, .cross (crOf w r gu c) props o.i, o.err⟩).i := by
      intro hg
      cases h : P w.calls with
      | error m => exact Step.forget g rfl rfl rfl trivial rfl [] (by simp) (by simp)
      | ok c =>
        have s1 := cross_step c props g ha hg
        have g1 := s1.reg g
        exact s1.trans g (cross_inner g1 fun g a => ih _ _ _ _ _ _ _ g a)
    cases h : place r gu with
    | inPlace =>
      obtain rfl := (place_inPlace_iff r gu).mp h
      have s1 := ih gu p pre post a (props σ) w g ha
      exact s1.trans g (Step.forget (s1.reg g) rfl rfl rfl s1.good rfl [] (by simp [ids]) (by simp [crs]))
    | cannotCross => exact Step.refl g
    | embed => exact hcr fun e => by rw [(place_inPlace_iff r gu).mpr e] at h; cases h
    | host => exact hcr fun e => by rw [(place_inPlace_iff r gu).mpr e] at h; cases h
  | cond c x y ihx ihy =>
    intro r p pre post a σ w g ha
    unfold mk
    cases h : c σ with
    | error e => exact Step.refl g
    | ok b =>
      have s1 := leaf_step (j := .cond w.next b c x y .nil) cm g ha (fun _ h => ⟨h, trivial⟩) rfl rfl rfl
      cases b with
      | true => exact s1.trans g (block_step (.cond w.next true c x y) (fun _ => True) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ a b => ⟨a, b⟩) (fun _ _ h => h) (s1.reg g) trivial fun g a => ihx _ _ _ _ _ _ _ g a)
      | false => exact s1.trans g (block_step (.cond w.next false c x y) (fun _ => True) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ a b => ⟨a, b⟩) (fun _ _ h => h) (s1.reg g) trivial fun g a => ihy _ _ _ _ _ _ _ g a)
  | each items k ih =>
    intro r p pre post a σ w g ha
    unfold mk
    cases h : items σ with
    | error e => exact Step.refl g
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        have s1 := leaf_step (j := .each w.next items k .nil) cm g ha (fun _ h => ⟨h, trivial, trivial⟩) rfl rfl rfl
        exact s1.trans g (block_step (.each w.next items k) Items (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ i a b => ⟨a, i, b⟩) (fun _ _ h => ⟨h.1, h.2.2⟩) (s1.reg g) (items_ofL _) fun g a =>
            arr_step (fun σ w pre g a => ih _ _ _ _ _ _ _ g a) l [] [] _ g a)
      · simp only [hn]; exact Step.refl g
  | bnd h arg f pe k ihf ihp ihk =>
    intro r p pre post a σ w g ha
    unfold mk
    have s1 := leaf_step (j := .bnd w.next h arg f pe k .ok .nil .nil) cm g ha (fun _ h => ⟨h, trivial, rfl⟩) rfl rfl rfl
    have s2 := s1.trans g (block_step (fun i => .bnd w.next h arg f pe k .ok i .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag])
      (by simp [crs]) (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) (s1.reg g) trivial fun g a => ihk r p pre _ w.next σ _ g a)
    have hgo : Goes (fun σ w' => mk P f r σ w.next w') r p w.next (a :: post) := fun σ _ _ g a => ihf _ _ _ _ _ _ _ g a
    dsimp only
    generalize mk P k r σ w.next (w.add r cm a) = o at s2 ⊢
    have g2 := s2.reg g
    cases he : o.err with
    | some e => simpa only [he] using s2.trans g (caught_step σ e hgo g2)
    | none =>
      dsimp only
      by_cases hw : (h.pending && busy o.i) = true
      · simp only [hw, ite_true]
        have s3 := s2.trans g (hide_step g2)
        have g3 := s3.reg g
        obtain ⟨a1, a2, a3, _⟩ := g3.good
        have s4 := s3.trans g (Step.ctx (j := .nil) (i' := .bnd w.next h arg f pe k (.wait o.w.next) o.i
          (mk P pe r σ w.next ((o.w.new r .fragment).apps r o.w.next (tops o.i))).i) (u := []) (v := [w.next]) (R := [w.next] ++ ([o.w.next] ++ ids o.i)) (X := crs o.i) g3
          (ihp r p (pre ++ []) (a :: post) w.next σ _ (g3.ctx (j := .nil) (u := []) (R := [w.next] ++ ([o.w.next] ++ ids o.i)) (v := [w.next]) trivial (by simp [tops])
            (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [List.count_append, List.count_nil]; omega)) ⟨_, _, a1⟩)
          (fun st' h1 h2 => ⟨by rw [h2 r w.next (by simp)]; exact a1, by rw [h2 r o.w.next (by simp)]; exact a2,
            a3.frame _ _ _ fun q n hn => h2 q n (by simp [hn]), h1⟩) (by simp [tops])
          (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [ids, Shown.frag, List.count_append]; omega)
          (by simp [crs]) (fun n => by simp only [crs, List.count_append]; omega))
        generalize mk P pe r σ w.next ((o.w.new r .fragment).apps r o.w.next (tops o.i)) = u at s4 ⊢
        cases hu : u.err with
        | some e => simpa only [hu] using s4.trans g (caught_step σ e hgo (s4.reg g))
        | none => simpa only [hu] using s4
      · simp only [hw]; exact s2

/-! ## Updates -/

theorem set_step {n : Nat} {s : String} (s' : String) (g : Reg w r p pre post i) (hi : w.st r n = some ⟨.text s, [], some p⟩)
    (hT : tops i = [n]) (hT' : tops j = [n]) (hI : ids i = [n]) (hI' : ids j = [n]) (hX : crs i = []) (hX' : crs j = [])
    (hG : ∀ st', st' r n = some ⟨.text s', [], some p⟩ → Good st' r (some p) j) : Step w r p pre post i (w.on r (·.setText n s')) j := by
  obtain ⟨K, o, e⟩ := g.ex
  have h : ∀ q x, (w.on r (·.setText n s')).st q x = if q = r ∧ x = n then some ⟨.text s', [], some p⟩ else w.st q x := fun q x => by
    rw [on_at]
    by_cases h : q = r
    · subst h
      by_cases h : x = n
      · subst h; simp [Store.setText, Store.upd, hi, Kind.withText]
      · simp [Store.setText, Store.upd, h]
    · simp [h]
  have hp : p ≠ n := fun h => g.p_not (by rw [hI]; simp [h])
  exact {
    frame := fun q x _ h2 _ => by rw [h]; simp [show x ≠ n by simpa [hI] using h2]
    par := by rw [h, e, hT, hT']; simp [hp, withKids]
    good := hG _ (by rw [h]; simp)
    le := Nat.le_refl _
    led := ⟨[], [], by simp [World.on], fun x => by show _ + fresh w.next w.next x = _; rw [fresh_self, hI, hI']; simp,
      fun c => by simp [hX, hX', opened, closed], by simp [closed], by simp⟩ }

/-- A step of the content of a boundary, in the parent of the boundary or in the fragment, is a step of the boundary. -/
theorem bnd_inner {m : Nat} {h : Props} {arg : Err → E → E} {f pe t : Tm E} {s : Shown} {k k' q : Inst E}
    (g : Reg w r p pre post (.bnd m h arg f pe t s k q)) (hk : ∀ p pre post, Reg w r p pre post k → Step w r p pre post k w1 k') :
    Step w r p pre post (.bnd m h arg f pe t s k q) w1 (.bnd m h arg f pe t s k' q) := by
  cases s with
  | wait v =>
    have hc := bnd_count g
    obtain ⟨g1, g2, g3, g4⟩ := g.good
    have hv := hc v
    simp only [Shown.frag, List.count_singleton_self] at hv
    have g' : Reg w r v [] [] k := g.deep (R := [v] ++ ([m] ++ ids q)) g3 ⟨.fragment, none, by rw [g2]; simp⟩
      (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [List.count_append, List.count_nil]; omega)
    have hmv : m ≠ v := by rintro rfl; simp only [List.count_singleton_self] at hv; omega
    exact Step.deep (j := k) (R := [v] ++ ([m] ++ ids q)) (X := crs q) g (hk _ _ _ g') (by simp) (fun st' h1 h2 h3 =>
        ⟨by rw [h2 r m (by simp) fun e => hmv e.2]; exact g1, by rw [h3, g2]; simp [withKids], h1, g4.frame q _ _ fun q' n hn =>
          h2 q' n (by simp [hn]) fun e => by rw [e.2, mem_iff] at hn; omega⟩) (by simp [tops])
      (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [ids, Shown.frag, List.count_append]; omega)
      (fun n => by simp only [crs, List.count_append]) (fun n => by simp only [crs, List.count_append])
  | ok =>
    obtain ⟨g1, g2, rfl⟩ := g.good
    exact block_step (fun k => .bnd m h arg f pe t .ok k .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag]) (by simp [crs])
      (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) g trivial fun g _ => hk _ _ _ g
  | failed e =>
    obtain ⟨g1, g2, rfl⟩ := g.good
    exact block_step (fun k => .bnd m h arg f pe t (.failed e) k .nil) (fun _ => True) (by simp [tops]) (by simp [ids, Shown.frag]) (by simp [crs])
      (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ a => ⟨a.1, a.2.1⟩) g trivial fun g _ => hk _ _ _ g

/-- **Updating is a step of a region** (renderer.cross.reactivity, renderer.cross.node, renderer.cross.boundary): for every
    instance, scope, renderer and answers of the renderers, also when it throws. The second part is about the items
    of an each block. -/
theorem upd_both (P : Answers) (i : Inst E) : ∀ (r : Rd) (p : Nat) (pre post : List Nat) (w : World), Reg w r p pre post i →
    (∀ σ, Step w r p pre post i (upd P i r σ w).w (upd P i r σ w).i) ∧
      (Items i → ∀ l, Step w r p pre post i (updIts P i r l w).w (ofL (updIts P i r l w).l)) := by
  induction i with
  | nil => intro r p pre post w g; exact ⟨fun _ => Step.refl g, fun _ _ => Step.refl g⟩
  | seq a b iha ihb =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    unfold upd
    have s1 := Step.ctx (j := a) (j' := (upd P a r σ w).i) (u := []) (v := tops b) (R := ids b) (X := crs b) (i' := .seq (upd P a r σ w).i b) g
      ((iha r p _ _ w (g.ctx (j := a) (u := []) (v := tops b) (R := ids b) g.good.1 (by simp [tops]) (by simp [ids]) (fun n => by simpa using tops_ids b n))).1 σ)
      (fun st' h1 h2 => ⟨h1, g.good.2.frame _ _ _ h2⟩) (by simp [tops]) (by simp [ids]) (by simp [ids]) (by simp [crs]) (by simp [crs])
    cases h : (upd P a r σ w).err with
    | some e => simpa only [h] using s1
    | none =>
      simp only [h]
      have g1 := s1.reg g
      generalize upd P a r σ w = o at s1 g1 ⊢
      exact s1.trans g (Step.ctx (j := b) (j' := (upd P b r σ o.w).i) (u := tops o.i) (v := []) (R := ids o.i) (X := crs o.i) g1
        ((ihb r p _ _ _ (g1.ctx (j := b) (u := tops o.i) (v := []) (R := ids o.i) g1.good.2 (by simp [tops])
          (fun n => by simp only [ids, List.count_append]; omega) (fun n => by simpa using tops_ids o.i n))).1 σ)
        (fun st' h1 h2 => ⟨g1.good.1.frame _ _ _ h2, h1⟩) (by simp [tops]) (fun n => by simp only [ids, List.count_append]; omega)
        (fun n => by simp only [ids, List.count_append]; omega) (fun n => by simp only [crs, List.count_append]; omega)
        (fun n => by simp only [crs, List.count_append]; omega))
  | text n s e =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    unfold upd
    cases h : e σ with
    | error x => exact Step.refl g
    | ok s' => exact set_step s' g g.good rfl rfl rfl rfl rfl rfl fun _ h => h
  | wait n s b e =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    unfold upd
    cases h : e σ with
    | none => exact Step.forget g rfl rfl rfl g.good rfl [] (by simp [ids]) (by simp [crs])
    | some x => cases x with
      | error x => exact Step.refl g
      | ok s' => exact set_step s' g g.good rfl rfl rfl rfl rfl rfl fun _ h => h
  | elem n m name k ih =>
    intro r p pre post w g
    exact ⟨fun σ => elem_inner g fun g _ => (ih _ _ _ _ _ g).1 σ, nofun⟩
  | here props k ih =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    have g' : Reg w r p pre post k := ⟨g.ex, g.good, g.cnt, g.lt⟩
    have s := (ih r p pre post w g').1 (props σ)
    exact ⟨s.frame, s.par, s.good, s.le, s.led⟩
  | cross c props k ih =>
    intro r p pre post w g
    exact ⟨fun σ => cross_inner g fun g _ => (ih _ _ _ _ _ g).1 (props σ), nofun⟩
  | cond m b c x y k ih =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    unfold upd
    have hB : ∀ (b' : Bool) {w w1 : World} {i j : Inst E}, Reg w r p pre post (.cond m b' c x y i) →
        (Reg w r p pre (m :: post) i → Anc w r p m → Step w r p pre (m :: post) i w1 j) →
        Step w r p pre post (.cond m b' c x y i) w1 (.cond m b' c x y j) := fun b' _ _ _ _ g h =>
      block_step (.cond m b' c x y) (fun _ => True) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ a b => ⟨a, b⟩) (fun _ _ h => h) g trivial h
    cases h : c σ with
    | error e => exact Step.refl g
    | ok b' =>
      by_cases hb : b' = b
      · simp only [hb, ite_true]; exact hB b g fun g _ => (ih _ _ _ _ _ g).1 σ
      · simp only [hb]
        have s1 := hB b g fun g _ => kill_step g
        have g1 := s1.reg g
        have s2 := s1.trans g (Step.forget (j := .cond m b' c x y .nil) g1 rfl rfl rfl g1.good rfl [] (by simp [ids]) (by simp [crs]))
        exact s2.trans g (hB b' (s2.reg g) fun g a => mk_step P _ _ _ _ _ _ _ _ g a)
  | each m items t its ih =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    unfold upd
    have hB : ∀ {w w1 : World} {i j : Inst E}, Items j → Reg w r p pre post (.each m items t i) →
        (Reg w r p pre (m :: post) i → Anc w r p m → Step w r p pre (m :: post) i w1 j) →
        Step w r p pre post (.each m items t i) w1 (.each m items t j) := fun hj g h =>
      block_step (.each m items t) Items (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ i a b => ⟨a, i, b⟩) (fun _ _ h => ⟨h.1, h.2.2⟩) g hj h
    cases h : items σ with
    | error e => exact Step.refl g
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        have s1 := hB (items_ofL _) g fun g' _ => (ih _ _ _ _ _ g').2 g.good.2.1 l
        cases h : (updIts P its r l w).err with
        | some e => exact s1
        | none =>
          have := (hB (items_ofL (arr (fun σ w => mk P t r σ m w) r m l (updIts P its r l w).l [] (updIts P its r l w).w).l) (s1.reg g) fun g a => by
            have := arr_step (go := fun σ w => mk P t r σ m w) (fun σ w pre g a => mk_step P t _ _ _ _ _ _ _ g a) l (updIts P its r l w).l [] _
              (by rw [List.append_nil]; exact g) a
            rw [List.append_nil] at this
            exact this)
          exact s1.trans g this
      · simp only [hn]; exact Step.refl g
  | item key a rest iha ihr =>
    intro r p pre post w g
    refine ⟨fun σ => Step.refl g, fun hi l => ?_⟩
    have ga : Reg w r p (pre ++ []) (tops rest ++ post) a := g.ctx (j := a) (u := []) (v := tops rest) (R := ids rest) g.good.1 (by simp [tops]) (by simp [ids])
      (fun n => by simpa using tops_ids rest n)
    have hC : ∀ {w1 : World} {a' : Inst E}, Step w r p (pre ++ []) (tops rest ++ post) a w1 a' → Step w r p pre post (.item key a rest) w1 (.item key a' rest) :=
      fun s => Step.ctx (u := []) (v := tops rest) (R := ids rest) (X := crs rest) g s (fun st' h1 h2 => ⟨h1, g.good.2.frame _ _ _ h2⟩)
        (by simp [tops]) (by simp [ids]) (by simp [ids]) (by simp [crs]) (by simp [crs])
    unfold updIts
    cases h : l.lookup key with
    | none =>
      have s1 := hC (kill_step ga)
      have g1 := s1.reg g
      have s2 := s1.trans g (Step.forget (j := rest) g1 rfl rfl rfl g1.good.2 (by simp [tops]) [] (by simp [ids]) (by simp [crs]))
      exact s2.trans g ((ihr r p pre post _ (s2.reg g)).2 hi l)
    | some σ =>
      have s1 := hC ((iha r p _ _ w ga).1 σ)
      simp only []
      cases h2 : (upd P a r σ w).err with
      | some e => simpa only [h2, ofL, ofL_toL rest hi] using s1
      | none =>
        dsimp only
        generalize upd P a r σ w = o at s1 ⊢
        have g1 := s1.reg g
        exact s1.trans g (Step.ctx (j := rest) (u := tops o.i) (v := []) (R := ids o.i) (X := crs o.i) g1
          ((ihr r p _ _ _ (g1.ctx (j := rest) (u := tops o.i) (v := []) (R := ids o.i) g1.good.2 (by simp [tops])
            (fun n => by simp only [ids, List.count_append]; omega) (fun n => by simpa using tops_ids o.i n))).2 hi l)
          (fun st' h1 h2 => ⟨g1.good.1.frame _ _ _ h2, h1⟩) (by simp [tops, ofL]) (fun n => by simp only [ids, List.count_append]; omega)
          (fun n => by simp only [ids, ofL, List.count_append]; omega) (fun n => by simp only [crs, List.count_append]; omega)
          (fun n => by simp only [crs, ofL, List.count_append]; omega))
  | bnd m h arg f pe t s k q ihk ihq =>
    intro r p pre post w g
    refine ⟨fun σ => ?_, nofun⟩
    unfold upd
    have hgo : Goes (fun σ w' => mk P f r σ m w') r p m post := fun σ _ _ g a => mk_step P f _ _ _ _ _ _ _ g a
    have s1 : Step w r p pre post (.bnd m h arg f pe t s k q) (upd P k r (shownScope arg σ s) w).w (.bnd m h arg f pe t s (upd P k r (shownScope arg σ s) w).i q) :=
      bnd_inner g fun _ _ _ g => (ihk _ _ _ _ _ g).1 _
    generalize upd P k r (shownScope arg σ s) w = o at s1 ⊢
    have g1 := s1.reg g
    cases he : o.err with
    | some e => simpa only [he] using s1.trans g (caught_step σ e hgo g1)
    | none =>
      simp only [he]
      cases s with
      | ok => exact s1
      | failed e => exact s1
      | wait v =>
        obtain ⟨a1, a2, a3, a4⟩ := g1.good
        have hv := bnd_count g1
        have gq : Reg o.w r p (pre ++ []) ([m] ++ post) q := g1.ctx (j := q) (u := []) (v := [m]) (R := [m] ++ ([v] ++ ids o.i)) a4 (by simp [tops])
          (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [List.count_append, List.count_nil]; omega)
        have hC : ∀ {w1 : World} {q' : Inst E}, Step o.w r p (pre ++ []) ([m] ++ post) q w1 q' →
            Step o.w r p pre post (.bnd m h arg f pe t (.wait v) o.i q) w1 (.bnd m h arg f pe t (.wait v) o.i q') := fun s =>
          Step.ctx (u := []) (v := [m]) (R := [m] ++ ([v] ++ ids o.i)) (X := crs o.i) g1 s
            (fun st' h1 h2 => ⟨by rw [h2 r m (by simp)]; exact a1, by rw [h2 r v (by simp)]; exact a2,
              a3.frame _ _ _ fun q n hn => h2 q n (by simp [hn]), h1⟩) (by simp [tops])
            (fun n => by simp only [ids, Shown.frag, List.count_append]; omega) (fun n => by simp only [ids, Shown.frag, List.count_append]; omega)
            (fun n => by simp only [crs, List.count_append]; omega) (fun n => by simp only [crs, List.count_append]; omega)
        by_cases hb : busy o.i = true
        · simp only [hb, ite_true]; exact s1.trans g (hC ((ihq _ _ _ _ _ gq).1 σ))
        · simp only [hb]
          have s2 := s1.trans g (hC (kill_step gq))
          exact s2.trans g (reveal_step (s2.reg g))

/-- **Updating is a step of a region.** -/
theorem upd_step (P : Answers) (σ : E) (g : Reg w r p pre post i) : Step w r p pre post i (upd P i r σ w).w (upd P i r σ w).i :=
  (upd_both P i r p pre post w g).1 σ

end

end SvelteElements.Pkg22CustomRenderers07
