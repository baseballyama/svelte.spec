/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: when the teardown of a BindThis assigns null
  (sec-bindthis step 2.b, sec-destroyeffect, bind.this.destroy-timing).

  `Under` says which branch effects are around a BindThis in destroyed content, and `host` which of them performs its null:
  the walk of step 2.b, from the inside outwards, up to the effect of the component that contains the directive or to the
  outermost effect that is destroyed. `destroyTop_under` proves that `destroyTop` performs it there.
-/
import SvelteRender.Pkg11Bindings08Shape

namespace SvelteRender.Pkg11Bindings08

/-- A branch effect: its number and its content. -/
abbrev Branch := Nat × Live

/-- `Under l bs b`: the content `l` has the BindThis `b`, and `bs` are the branch effects of `l` around it, innermost first.
    (sec-destroyeffect) -/
inductive Under : Live → List Branch → BI → Prop where
  | here (b : BI) (r : Live) : Under (.bind b r) [] b
  | bindR (x : BI) {r bs b} : Under r bs b → Under (.bind x r) bs b
  | compK (i : Nat) (s : Script) (r : Live) {k bs b} : Under k bs b → Under (.comp i s k r) bs b
  | compR (i : Nat) (s : Script) (k : Live) {r bs b} : Under r bs b → Under (.comp i s k r) bs b
  | blockK (src : Src) (tm : Tm) (r : Live) {k bs b} : Under k bs b → Under (.block src tm k r) bs b
  | blockR (src : Src) (tm : Tm) (k : Live) {r bs b} : Under r bs b → Under (.block src tm k r) bs b
  | nodeK (key : Nat) (p : Option Part) (nid : Nat) (r : Live) {k bs b} : Under k bs b →
      Under (.node key p nid k r) (bs ++ [(nid, k)]) b
  | nodeR (key : Nat) (p : Option Part) (nid : Nat) (k : Live) {r bs b} : Under r bs b → Under (.node key p nid k r) bs b

theorem Under.mem {l : Live} {bs : List Branch} {b : BI} (h : Under l bs b) : .b b ∈ units l := by
  induction h <;> simp_all [units]

theorem Under.exists {l : Live} {b : BI} (h : .b b ∈ units l) : ∃ bs, Under l bs b := by
  induction l with
  | nil => cases h
  | bind x r ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨_, .here _ _⟩
    · exact (ih h).imp fun _ => .bindR _
  | comp i s k r ihk ihr =>
    rcases List.mem_cons.1 h with h | h
    · cases h
    · rcases List.mem_append.1 h with h | h
      · exact (ihk h).imp fun _ => .compK _ _ _
      · exact (ihr h).imp fun _ => .compR _ _ _
  | block src tm k r ihk ihr =>
    rcases List.mem_append.1 h with h | h
    · exact (ihk h).imp fun _ => .blockK _ _ _
    · exact (ihr h).imp fun _ => .blockR _ _ _
  | node key p nid k r ihk ihr =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨bs, h⟩ := ihk h
      exact ⟨_, .nodeK _ _ _ _ h⟩
    · exact (ihr h).imp fun _ => .nodeR _ _ _ _

/-- Whether the branch is the effect of the component that contains the directive of `b`. (sec-bindthis step 2.b) -/
def isCompEffect (b : BI) (x : Branch) : Bool := decide (b.owner ∈ comps x.2)

/-- The branch effect whose teardown performs the null of `b`, when `top` is destroyed and `bs` are the branches between them,
    innermost first: the first one that is the effect of the component containing the directive, and otherwise `top`.
    (bind.this.destroy-timing) -/
def host (b : BI) (bs : List Branch) (top : Branch) : Branch := (bs.find? (isCompEffect b)).getD top

/-- The teardown steps of the effects in the content other than those of BindThis, in the order of DestroyEffect: the
    children of an effect in creation order, each one after its own descendants. (sec-destroyeffect) -/
def teardowns : Live → List Op
  | .nil => []
  | .bind _ r => teardowns r
  | .comp i s k r => teardowns k ++ tears i s ++ teardowns r
  | .block _ _ k r => teardowns k ++ teardowns r
  | .node _ _ nid k r => teardowns k ++ [.own nid] ++ teardowns r

/-- Not a teardown of a BindThis. -/
def Op.notDrop : Op → Bool
  | .drop _ => false
  | _ => true

theorem filter_drops (l : List BI) : (l.map Op.drop).filter Op.notDrop = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [Op.notDrop]

theorem filter_tears (c : Nat) (s : Script) : (tears c s).filter Op.notDrop = tears c s := by
  rw [List.filter_eq_self]
  intro o ho
  obtain ⟨l, rfl⟩ := tears_passive ho
  rfl

/-- Destroying the children performs all their teardown steps, in order; the BindThis teardowns come in between.
    (sec-destroyeffect) -/
theorem destroyF_teardowns (l : Live) : (destroyF l).1.filter Op.notDrop = teardowns l := by
  induction l with
  | nil => rfl
  | bind _ _ ih => exact ih
  | comp i s k r ihk ihr => simp [destroyF, teardowns, ihk, ihr, filter_tears]
  | block src tm k r ihk ihr => simp [destroyF, teardowns, ihk, ihr]
  | node key p nid k r ihk ihr =>
    simp only [destroyF, teardowns, List.filter_append, ihk, ihr, filter_drops, List.append_nil]
    rfl

/-- The operations `ops` contain a teardown of the branch effect `h` that performs, after the teardowns of its descendants,
    BindThis teardowns, among them that of `b`, and then its other teardown steps. -/
def NullAt (b : BI) (h : Branch) (ops : List Op) : Prop :=
  ∃ X Y : List Op, ∃ G : List BI, b ∈ G ∧ ops = X ++ ((destroyF h.2).1 ++ G.map .drop ++ [.own h.1]) ++ Y

theorem NullAt.wrap {b : BI} {h : Branch} {ops : List Op} (hn : NullAt b h ops) (X Y : List Op) :
    NullAt b h (X ++ ops ++ Y) := by
  obtain ⟨X', Y', G, hG, rfl⟩ := hn
  exact ⟨X ++ X', Y' ++ Y, G, hG, by simp only [List.append_assoc]⟩

theorem destroyF_under {l : Live} {bs : List Branch} {b : BI} (h : Under l bs b) :
    (bs.find? (isCompEffect b) = none → b ∈ (destroyF l).2) ∧
      ∀ x, bs.find? (isCompEffect b) = some x → NullAt b x (destroyF l).1 := by
  induction h with
  | here b r => exact ⟨fun _ => by simp [destroyF], fun x hx => by simp at hx⟩
  | bindR x _ ih => exact ⟨fun h => by simp [destroyF, ih.1 h], ih.2⟩
  | compK i s r _ ih =>
    refine ⟨fun h => by simp [destroyF, ih.1 h], fun x hx => ?_⟩
    simpa [destroyF] using (ih.2 x hx).wrap [] (tears i s ++ (destroyF r).1)
  | compR i s k _ ih =>
    refine ⟨fun h => by simp [destroyF, ih.1 h], fun x hx => ?_⟩
    simpa [destroyF] using (ih.2 x hx).wrap ((destroyF k).1 ++ tears i s) []
  | blockK src tm r _ ih =>
    refine ⟨fun h => by simp [destroyF, ih.1 h], fun x hx => ?_⟩
    simpa [destroyF] using (ih.2 x hx).wrap [] (destroyF r).1
  | blockR src tm k _ ih =>
    refine ⟨fun h => by simp [destroyF, ih.1 h], fun x hx => ?_⟩
    simpa [destroyF] using (ih.2 x hx).wrap (destroyF k).1 []
  | nodeR key p nid k _ ih =>
    refine ⟨fun h => by simp [destroyF, ih.1 h], fun x hx => ?_⟩
    have h := (ih.2 x hx).wrap
      ((destroyF k).1 ++ ((destroyF k).2.filter (fun b => decide (b.owner ∈ comps k))).map .drop ++ [.own nid]) []
    simp only [destroyF, List.append_assoc, List.append_nil] at h ⊢
    exact h
  | @nodeK key p nid r k bs b _ ih =>
    rw [List.find?_append]
    cases hf : bs.find? (isCompEffect b) with
    | some y =>
      refine ⟨fun h => by simp at h, fun x hx => ?_⟩
      simp only [Option.some_or, Option.some.injEq] at hx
      subst hx
      have h := (ih.2 _ hf).wrap []
        (((destroyF k).2.filter (fun b => decide (b.owner ∈ comps k))).map .drop ++ [.own nid] ++ (destroyF r).1)
      simp only [destroyF, List.append_assoc, List.nil_append] at h ⊢
      exact h
    | none =>
      have hb := ih.1 hf
      by_cases ho : b.owner ∈ comps k
      · refine ⟨fun h => by simp [isCompEffect, ho] at h, fun x hx => ?_⟩
        simp only [Option.none_or, List.find?_cons, isCompEffect, ho, decide_true, Option.some.injEq] at hx
        subst hx
        exact ⟨[], (destroyF r).1, (destroyF k).2.filter (fun b => decide (b.owner ∈ comps k)),
          List.mem_filter.2 ⟨hb, by simpa using ho⟩, by simp [destroyF]⟩
      · refine ⟨fun _ => ?_, fun x hx => by simp [isCompEffect, ho] at hx⟩
        simp only [destroyF, List.mem_append, List.mem_filter]
        exact .inr ⟨hb, by simpa using ho⟩

/-- **Which teardown assigns null** (bind.this.destroy-timing): when the branch effect `nid` with the content `k` is
    destroyed, the null of a BindThis in it is performed in the teardown of `host`: of the outermost destroyed effect, or of
    the effect of the component that contains the directive if that one is further inside; after the teardowns of the
    descendants of that effect, and before its other teardown steps. -/
theorem destroyTop_under (nid : Nat) {k : Live} {bs : List Branch} {b : BI} (h : Under k bs b) :
    NullAt b (host b bs (nid, k)) (destroyTop nid k) := by
  obtain ⟨h1, h2⟩ := destroyF_under h
  rw [host]
  cases hf : bs.find? (isCompEffect b) with
  | some x =>
    simpa [destroyTop] using (h2 x hf).wrap [] ((destroyF k).2.map .drop ++ [.own nid])
  | none => exact ⟨[], [], (destroyF k).2, h1 hf, by simp [destroyTop]⟩

/-! ## The teardowns of the component that contains the directive -/

/-- `x` before `y` does not put the null of a BindThis before a teardown of the component that contains its directive. -/
def NullLast (x y : Op) : Prop := ∀ b l, x = .drop b → y ≠ .say .tear b.owner l

theorem mem_comps {l : Live} {i : Nat} (h : i ∈ comps l) : .c i ∈ units l := by
  induction l with
  | nil => cases h
  | bind _ _ ih => exact List.mem_cons_of_mem _ (ih h)
  | comp j s k r ihk ihr =>
    simp only [comps, List.mem_cons, List.mem_append] at h
    simp only [units, List.mem_cons, Un.c.injEq, List.mem_append]
    exact h.imp_right (·.imp ihk ihr)
  | block _ _ k r _ ihr => exact List.mem_append_right _ (ihr h)
  | node _ _ _ k r _ ihr => exact List.mem_append_right _ (ihr h)

/-- The nulls performed below the outermost effect are of directives in components created there. -/
theorem destroyF_owner (l : Live) :
    (∀ b, .drop b ∈ (destroyF l).1 → .c b.owner ∈ units l) ∧ ∀ c t, .say .tear c t ∈ (destroyF l).1 → .c c ∈ units l := by
  induction l with
  | nil => simp [destroyF]
  | bind _ _ ih =>
    exact ⟨fun b h => List.mem_cons_of_mem _ (ih.1 b h), fun c t h => List.mem_cons_of_mem _ (ih.2 c t h)⟩
  | comp i s k r ihk ihr =>
    simp only [destroyF, units, List.mem_append, List.mem_cons, Un.c.injEq]
    refine ⟨fun b h => ?_, fun c t h => ?_⟩
    · rcases h with (h | h) | h
      · exact .inr (.inl (ihk.1 b h))
      · obtain ⟨_, e⟩ := tears_passive h; cases e
      · exact .inr (.inr (ihr.1 b h))
    · rcases h with (h | h) | h
      · exact .inr (.inl (ihk.2 c t h))
      · obtain ⟨_, e⟩ := tears_passive h; cases e; exact .inl rfl
      · exact .inr (.inr (ihr.2 c t h))
  | block src tm k r ihk ihr =>
    simp only [destroyF, units, List.mem_append]
    exact ⟨fun b h => h.imp (ihk.1 b) (ihr.1 b), fun c t h => h.imp (ihk.2 c t) (ihr.2 c t)⟩
  | node key p nid k r ihk ihr =>
    simp only [destroyF, units, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton, Op.drop.injEq,
      reduceCtorEq, and_false, exists_false, or_false]
    refine ⟨fun b h => ?_, fun c t h => h.imp (ihk.2 c t) (ihr.2 c t)⟩
    rcases h with (h | ⟨b', h, rfl⟩) | h
    · exact .inl (ihk.1 b h)
    · exact .inl (mem_comps (by simpa using h.2))
    · exact .inr (ihr.1 b h)

theorem nullLast_of {X Y : List Op} (h : ∀ b, .drop b ∈ X → ∀ l, .say .tear b.owner l ∉ Y) :
    ∀ x ∈ X, ∀ y ∈ Y, NullLast x y := by
  rintro x hx y hy b l rfl rfl
  exact h b hx l hy

theorem nullLast_tears (c : Nat) (s : Script) : (tears c s).Pairwise NullLast := by
  rw [List.pairwise_iff_forall_sublist]
  rintro x y hs b l rfl
  obtain ⟨_, e⟩ := tears_passive (hs.subset List.mem_cons_self)
  cases e

theorem nullLast_drops (G : List BI) (nid : Nat) : (G.map Op.drop ++ [Op.own nid]).Pairwise NullLast := by
  rw [List.pairwise_iff_forall_sublist]
  rintro x y hs b l _ rfl
  have := hs.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp at this

theorem disjoint_ids {A B : List Un} (h : ((A ++ B).map Un.id).Nodup) {i : Nat} (ha : .c i ∈ A) (hb : .c i ∈ B) : False := by
  rw [List.map_append, List.nodup_append] at h
  exact h.2.2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) rfl

theorem destroyF_nullLast (l : Live) (h : ((units l).map Un.id).Nodup) : (destroyF l).1.Pairwise NullLast := by
  induction l with
  | nil => simp [destroyF]
  | bind _ _ ih =>
    rw [units, List.map_cons, List.nodup_cons] at h
    exact ih h.2
  | comp i s k r ihk ihr =>
    rw [units, List.map_cons, List.nodup_cons] at h
    have hk := (List.nodup_append.1 (List.map_append ▸ h.2)).1
    have hr := (List.nodup_append.1 (List.map_append ▸ h.2)).2.1
    have hi : .c i ∉ units k ++ units r := fun hm => h.1 (List.mem_map_of_mem (f := Un.id) hm)
    simp only [destroyF]
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨ihk hk, nullLast_tears i s, ?_⟩, ihr hr, ?_⟩
    · refine nullLast_of (fun b hb l hl => ?_)
      obtain ⟨_, e⟩ := tears_passive hl
      cases e
      exact hi (List.mem_append_left _ ((destroyF_owner k).1 b hb))
    · refine nullLast_of (fun b hb l hl => ?_)
      rcases List.mem_append.1 hb with hb | hb
      · exact disjoint_ids h.2 ((destroyF_owner k).1 b hb) ((destroyF_owner r).2 _ _ hl)
      · obtain ⟨_, e⟩ := tears_passive hb; cases e
  | block src tm k r ihk ihr =>
    rw [units] at h
    have h' := List.nodup_append.1 (List.map_append ▸ h)
    exact List.pairwise_append.2 ⟨ihk h'.1, ihr h'.2.1, nullLast_of (fun b hb l hl =>
      disjoint_ids h ((destroyF_owner k).1 b hb) ((destroyF_owner r).2 _ _ hl))⟩
  | node key p nid k r ihk ihr =>
    rw [units] at h
    have h' := List.nodup_append.1 (List.map_append ▸ h)
    simp only [destroyF, List.append_assoc]
    refine List.pairwise_append.2 ⟨ihk h'.1, ?_, ?_⟩
    · rw [← List.append_assoc]
      refine List.pairwise_append.2 ⟨nullLast_drops _ nid, ihr h'.2.1, nullLast_of (fun b hb l hl => ?_)⟩
      simp only [List.mem_append, List.mem_map, List.mem_filter, Op.drop.injEq, List.mem_singleton, reduceCtorEq,
        or_false] at hb
      obtain ⟨b', hb, rfl⟩ := hb
      exact disjoint_ids h (mem_comps (by simpa using hb.2)) ((destroyF_owner r).2 _ _ hl)
    · refine nullLast_of (fun b hb l hl => ?_)
      simp only [List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, and_false, exists_false, false_or] at hl
      exact disjoint_ids h ((destroyF_owner k).1 b hb) ((destroyF_owner r).2 _ _ hl)

/-- **The teardowns of the component come first** (bind.this.destroy-timing): when an effect is destroyed, no `onDestroy`
    callback and no `$effect` teardown of a component runs after the null of a directive that the component contains. -/
theorem destroyTop_nullLast (nid : Nat) (k : Live) (h : ((units k).map Un.id).Nodup) :
    (destroyTop nid k).Pairwise NullLast := by
  rw [destroyTop, List.append_assoc]
  refine List.pairwise_append.2 ⟨destroyF_nullLast k h, nullLast_drops _ nid, nullLast_of (fun b _ l hl => ?_)⟩
  simp at hl

end SvelteRender.Pkg11Bindings08
