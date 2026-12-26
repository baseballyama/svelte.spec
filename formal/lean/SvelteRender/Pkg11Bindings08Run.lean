/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: the pages of a run with any accessors, and what a flush destroys
  (sec-bindthis step 2.b, sec-destroyeffect, bind.this.function, bind.this.destroy-timing).

  `Run` makes no assumption about the accessors or about the program, so what is proved of it holds for all function
  bindings. `Gone` says, from the content before a flush and the new values of the blocks alone, which branch effects are the
  outermost destroyed ones. `Owned`: each directive is inside the component that contains it; with it, `update_nullLast` orders
  the nulls and the teardowns of the whole flush, not only those of one destroyed branch.
-/
import SvelteRender.Pkg11Bindings08Destroy

namespace SvelteRender.Pkg11Bindings08

/-! ## Pages of a run -/

/-- The operations of the first render. -/
def mountOut (s : Script) (tm : Tm) (c : Ctl) : Out := create c (.comp s tm .nil) [] [] 1

/-- The operations of the flush after the blocks' values became `c`. -/
def Page.out (p : Page) (c : Ctl) : Out := (update c p.live [] [] [] p.n).1

/-- The pages that a run reaches, with the current values of the blocks. The only assumption is that the lists of the blocks
    have different keys: the accessors are any functions, and the program assigns what it wants. (sec-bindthis) -/
inductive Run (raw : Cell → Bool) : Ctl → Page → Prop where
  | mount (s : Script) (tm : Tm) (c : Ctl) (rd : Reader) (hc : c.ok) : Run raw c (mount raw s tm c rd)
  | step {c : Ctl} {p : Page} (h : Run raw c p) (ws : List (Cell × Val)) (c' : Ctl) (hc : c'.ok) :
      Run raw c' (p.step raw ws c')

/-! ## The component that contains a directive -/

/-- Each BindThis is inside the component instance that contains its directive (0: none). (sec-bindthis) -/
def Owned : List Nat → Live → Prop
  | _, .nil => True
  | os, .bind b r => (b.owner = 0 ∨ b.owner ∈ os) ∧ Owned os r
  | os, .comp i _ k r => Owned (i :: os) k ∧ Owned os r
  | os, .block _ _ k r => Owned os k ∧ Owned os r
  | os, .node _ _ _ k r => Owned os k ∧ Owned os r

theorem forest_owned {os : List Nat} {its : List Item} (h : ∀ it ∈ its, Owned os it.out.live) : Owned os (forest its) := by
  induction its with
  | nil => trivial
  | cons it its ih => exact ⟨h it List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem create_owned {c : Ctl} (tm : Tm) : ∀ (os : List Nat) (env : List Part) (n : Nat), Owned os (create c tm os env n).live := by
  induction tm with
  | nil => intro _ _ _; trivial
  | bind d r ih => intro os _ _; exact ⟨getD_owner os d.up, ih _ _ _⟩
  | comp s k r ihk ihr => intro _ _ _; exact ⟨ihk _ _ _, ihr _ _ _⟩
  | block src k r ihk ihr =>
    intro os _ _
    exact ⟨forest_owned (assemble_mem _ (fun it => Owned os it.out.live) (by simp) (fun _ _ _ => ihk _ _ _) _ _), ihr _ _ _⟩

theorem update_owned {c : Ctl} (l : Live) : ∀ (ents : List Entry) (os : List Nat) (env : List Part) (n : Nat), Owned os l →
    Owned os (update c l ents os env n).1.live ∧ ∀ it ∈ (update c l ents os env n).2, Owned os it.out.live := by
  induction l with
  | nil => intro _ _ _ _ _; exact ⟨trivial, by simp [update]⟩
  | bind b r ih => intro _ _ _ _ h; exact ⟨⟨h.1, (ih _ _ _ _ h.2).1⟩, (ih _ _ _ _ h.2).2⟩
  | comp i s k r ihk ihr => intro _ _ _ _ h; exact ⟨⟨(ihk _ _ _ _ h.1).1, (ihr _ _ _ _ h.2).1⟩, (ihr _ _ _ _ h.2).2⟩
  | block src tm k r ihk ihr =>
    intro _ os _ _ h
    exact ⟨⟨forest_owned (assemble_mem _ (fun it => Owned os it.out.live) (ihk _ _ _ _ h.1).2
      (fun _ _ _ => create_owned tm _ _ _) _ _), (ihr _ _ _ _ h.2).1⟩, (ihr _ _ _ _ h.2).2⟩
  | node key p nid k r ihk ihr =>
    intro ents _ _ _ h
    simp only [update]
    split
    · refine ⟨(ihr _ _ _ _ h.2).1, fun it hit => ?_⟩
      rcases List.mem_cons.1 hit with rfl | hit
      · exact (ihk _ _ _ _ h.1).1
      · exact (ihr _ _ _ _ h.2).2 it hit
    · exact ihr _ _ _ _ h.2

theorem Owned.unit {l : Live} : ∀ {os : List Nat}, Owned os l → ∀ b, .b b ∈ units l →
    b.owner = 0 ∨ b.owner ∈ os ∨ .c b.owner ∈ units l := by
  induction l with
  | nil => intro _ _ _ h; cases h
  | bind x r ih =>
    intro os h b hb
    rcases List.mem_cons.1 hb with hb | hb
    · cases hb; exact h.1.imp_right .inl
    · exact (ih h.2 b hb).imp_right (·.imp_right (List.mem_cons_of_mem _))
  | comp i s k r ihk ihr =>
    intro os h b hb
    simp only [units, List.mem_cons, reduceCtorEq, false_or, List.mem_append, Un.c.injEq] at hb ⊢
    rcases hb with hb | hb
    · rcases ihk h.1 b hb with h | h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inl h)))
    · rcases ihr h.2 b hb with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr h)))
  | block src tm k r ihk ihr =>
    intro os h b hb
    simp only [units, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · exact (ihk h.1 b hb).imp_right (·.imp_right .inl)
    · exact (ihr h.2 b hb).imp_right (·.imp_right .inr)
  | node key p nid k r ihk ihr =>
    intro os h b hb
    simp only [units, List.mem_append] at hb ⊢
    rcases hb with hb | hb
    · exact (ihk h.1 b hb).imp_right (·.imp_right .inl)
    · exact (ihr h.2 b hb).imp_right (·.imp_right .inr)

/-! ## The nulls and the teardowns of a flush -/

/-- The teardowns among `ops` are of effects and components in `B`. -/
def Over (B : List Un) (ops : List Op) : Prop :=
  (∀ b, .drop b ∈ ops → .b b ∈ B) ∧ ∀ c l, .say .tear c l ∈ ops → .c c ∈ B

/-- No teardown at all. -/
def Quiet (ops : List Op) : Prop := (∀ b, .drop b ∉ ops) ∧ ∀ c l, .say .tear c l ∉ ops

theorem Over.mono {B B' : List Un} {ops : List Op} (h : Over B ops) (hB : ∀ u ∈ B, u ∈ B') : Over B' ops :=
  ⟨fun b hb => hB _ (h.1 b hb), fun c l hc => hB _ (h.2 c l hc)⟩

theorem Over.append {B : List Un} {X Y : List Op} (hX : Over B X) (hY : Over B Y) : Over B (X ++ Y) :=
  ⟨fun b hb => (List.mem_append.1 hb).elim (hX.1 b) (hY.1 b), fun c l hc => (List.mem_append.1 hc).elim (hX.2 c l) (hY.2 c l)⟩

theorem Quiet.over {ops : List Op} (h : Quiet ops) (B : List Un) : Over B ops :=
  ⟨fun b hb => absurd hb (h.1 b), fun c l hc => absurd hc (h.2 c l)⟩

theorem Over.flatMap {B : List Un} {its : List Item} (h : ∀ it ∈ its, Over B it.out.now) : Over B (its.flatMap (·.out.now)) := by
  refine ⟨fun b hb => ?_, fun c l hc => ?_⟩
  · obtain ⟨it, hit, hb⟩ := List.mem_flatMap.1 hb; exact (h it hit).1 b hb
  · obtain ⟨it, hit, hc⟩ := List.mem_flatMap.1 hc; exact (h it hit).2 c l hc

theorem destroyTop_over (nid : Nat) (k : Live) : Over (units k) (destroyTop nid k) := by
  refine ⟨fun b hb => (destroyTop_drop nid k b).1 hb, fun c l hc => ?_⟩
  simp only [destroyTop, List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, and_false, exists_false, or_false] at hc
  exact (destroyF_owner k).2 c l hc

theorem create_quiet {c : Ctl} (tm : Tm) : ∀ (os : List Nat) (env : List Part) (n : Nat), Quiet (create c tm os env n).now := by
  induction tm with
  | nil => intro _ _ _; constructor <;> simp [create]
  | bind d r ih => intro _ _ _; exact ih _ _ _
  | comp s k r ihk ihr =>
    intro os env n
    have h1 := ihk (n :: os) env (n + 1)
    have h2 := ihr os env (create c k (n :: os) env (n + 1)).n
    constructor
    · intro b hb
      simp only [create, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or] at hb
      exact hb.elim (h1.1 b) (h2.1 b)
    · intro d l hb
      simp only [create, List.mem_append, List.mem_map, Op.say.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at hb
      exact hb.elim (h1.2 d l) (h2.2 d l)
  | block src k r ihk ihr =>
    intro os env n
    have h2 := ihr os env (assemble (fun p m => create c k os (push p env) m) [] (src.entries c) n).2
    have h1 := assemble_mem (fun p m => create c k os (push p env) m) (fun it => Quiet it.out.now) (old := []) (by simp)
      (fun _ _ _ => ihk _ _ _) (src.entries c) n
    constructor
    · intro b hb
      simp only [create, nowOps, List.mem_append, List.mem_flatMap, List.mem_filter, List.append_nil] at hb
      rcases hb with (⟨it, hit, hb⟩ | ⟨it, hit, hb⟩) | hb
      · exact (h1 it hit.1).1 b hb
      · exact (h1 it hit.1).1 b hb
      · exact h2.1 b hb
    · intro d l hb
      simp only [create, nowOps, List.mem_append, List.mem_flatMap, List.mem_filter, List.append_nil] at hb
      rcases hb with (⟨it, hit, hb⟩ | ⟨it, hit, hb⟩) | hb
      · exact (h1 it hit.1).2 d l hb
      · exact (h1 it hit.1).2 d l hb
      · exact h2.2 d l hb

theorem nowOps_over {B : List Un} {gone : List Op} {its : List Item} (hg : Over B gone) (h : ∀ it ∈ its, Over B it.out.now) :
    Over B (nowOps gone its) :=
  ((Over.flatMap (fun it hit => h it (List.mem_filter.1 hit).1)).append hg).append
    (.flatMap (fun it hit => h it (List.mem_filter.1 hit).1))

theorem update_over {c : Ctl} (l : Live) : ∀ (ents : List Entry) (os : List Nat) (env : List Part) (n : Nat),
    Over (units l) (update c l ents os env n).1.now ∧ ∀ it ∈ (update c l ents os env n).2, Over (units l) it.out.now := by
  induction l with
  | nil => intro _ _ _ _; exact ⟨by constructor <;> simp [update], by simp [update]⟩
  | bind b r ih =>
    intro _ _ _ _
    have s : ∀ u ∈ units r, u ∈ units (.bind b r) := fun u h => List.mem_cons_of_mem _ h
    exact ⟨(ih _ _ _ _).1.mono s, fun it hit => ((ih _ _ _ _).2 it hit).mono s⟩
  | comp i s k r ihk ihr =>
    intro _ _ _ _
    have s1 : ∀ u ∈ units k, u ∈ units (.comp i s k r) := fun u h => by simp [units, h]
    have s2 : ∀ u ∈ units r, u ∈ units (.comp i s k r) := fun u h => by simp [units, h]
    exact ⟨((ihk _ _ _ _).1.mono s1).append ((ihr _ _ _ _).1.mono s2), fun it hit => ((ihr _ _ _ _).2 it hit).mono s2⟩
  | block src tm k r ihk ihr =>
    intro _ _ _ _
    have s1 : ∀ u ∈ units k, u ∈ units (.block src tm k r) := fun u h => by simp [units, h]
    have s2 : ∀ u ∈ units r, u ∈ units (.block src tm k r) := fun u h => by simp [units, h]
    exact ⟨(nowOps_over ((ihk _ _ _ _).1.mono s1) (assemble_mem _ (fun it => Over (units (.block src tm k r)) it.out.now)
      (fun it hit => ((ihk _ _ _ _).2 it hit).mono s1) (fun _ _ _ => (create_quiet tm _ _ _).over _) _ _)).append
      ((ihr _ _ _ _).1.mono s2), fun it hit => ((ihr _ _ _ _).2 it hit).mono s2⟩
  | node key p nid k r ihk ihr =>
    intro ents _ _ _
    have s1 : ∀ u ∈ units k, u ∈ units (.node key p nid k r) := fun u h => by simp [units, h]
    have s2 : ∀ u ∈ units r, u ∈ units (.node key p nid k r) := fun u h => by simp [units, h]
    simp only [update]
    split
    · refine ⟨(ihr _ _ _ _).1.mono s2, fun it hit => ?_⟩
      rcases List.mem_cons.1 hit with rfl | hit
      · exact (ihk _ _ _ _).1.mono s1
      · exact ((ihr _ _ _ _).2 it hit).mono s2
    · exact ⟨((destroyTop_over nid k).mono s1).append ((ihr _ _ _ _).1.mono s2), fun it hit => ((ihr _ _ _ _).2 it hit).mono s2⟩

/-- Two parts of the page: no null of the one is of a directive of a component of the other. -/
theorem Over.cross {k r : Live} {os : List Nat} {X Y : List Op} (hX : Over (units k) X) (hY : Over (units r) Y)
    (ho : Owned os k) (h0 : .c 0 ∉ units r) (hos : ∀ o ∈ os, .c o ∉ units r) (hd : ∀ i, .c i ∈ units k → .c i ∉ units r) : ∀ x ∈ X, ∀ y ∈ Y, NullLast x y := by
  refine nullLast_of (fun b hb l hl => ?_)
  have h := hY.2 _ _ hl
  rcases ho.unit b (hX.1 b hb) with e | e | e
  · exact h0 (e ▸ h)
  · exact hos _ e h
  · exact hd _ e h

/-- The teardowns of two branches do not concern each other. -/
def Aside (a b : Item) : Prop := ∀ x ∈ a.out.now, ∀ y ∈ b.out.now, NullLast x y ∧ NullLast y x

theorem Quiet.left {X : List Op} (h : Quiet X) (Y : List Op) : ∀ x ∈ X, ∀ y ∈ Y, NullLast x y := by
  rintro x hx y _ b l rfl; exact absurd hx (h.1 b)

theorem Quiet.right {Y : List Op} (h : Quiet Y) (X : List Op) : ∀ x ∈ X, ∀ y ∈ Y, NullLast x y := by
  rintro x _ y hy b l _ rfl; exact h.2 _ _ hy

theorem Quiet.pw {X : List Op} (h : Quiet X) : X.Pairwise NullLast :=
  List.pairwise_of_forall_mem_list (fun x hx y hy => h.left X x hx y hy)

/-- The traversal of a block: the new branches, the destroyed ones, the kept ones. -/
theorem nowOps_nullLast (f : Option Part → Nat → Out)
    (hf : ∀ p m, Upd [] (units (f p m).live) (f p m).now (f p m).mid (f p m).later m (f p m).n)
    (hq : ∀ p m, Quiet (f p m).now) (es : List Entry) {old : List Item} {gone : List Op} (m : Nat)
    (h1 : (old.map (·.key)).Nodup) (h2 : ∀ it ∈ old, it.key ∈ es.map (·.key)) (h3 : (es.map (·.key)).Nodup)
    (hk : ∀ it ∈ old, it.fresh = false) (hg : gone.Pairwise NullLast) (hi : ∀ it ∈ old, it.out.now.Pairwise NullLast) (hp : old.Pairwise Aside)
    (hc : ∀ it ∈ old, ∀ x ∈ gone, ∀ y ∈ it.out.now, NullLast x y) :
    (nowOps gone (assemble f old es m).1).Pairwise NullLast := by
  obtain ⟨new, a, b, _, _⟩ := assemble_spec f hf es old m h1 h2 h3
  have hnew : ∀ it ∈ new, Quiet it.out.now := by
    intro it hit
    obtain ⟨_, _, e, _⟩ := b it hit
    rw [e]; exact hq _ _
  have hall : ∀ it ∈ (assemble f old es m).1, it.out.now.Pairwise NullLast ∧ ∀ x ∈ gone, ∀ y ∈ it.out.now, NullLast x y := by
    intro it hit
    rcases List.mem_append.1 (a.mem_iff.1 hit) with hit | hit
    · exact ⟨hi it hit, hc it hit⟩
    · exact ⟨(hnew it hit).pw, (hnew it hit).right gone⟩
  have hpw : (assemble f old es m).1.Pairwise Aside := by
    refine (a.pairwise_iff (R := Aside) (fun h x hx y hy => ⟨(h y hy x hx).2, (h y hy x hx).1⟩)).2 ?_
    refine List.pairwise_append.2 ⟨hp, ?_, fun x _ y hy u hu v hv => ?_⟩
    · exact List.pairwise_of_forall_mem_list (fun x hx y hy u hu v hv =>
        ⟨(hnew x hx).left _ u hu v hv, (hnew y hy).left _ v hv u hu⟩)
    · exact ⟨(hnew y hy).right _ u hu v hv, (hnew y hy).left _ v hv u hu⟩
  have hsub : ∀ q : Item → Bool, (((assemble f old es m).1.filter q).flatMap (·.out.now)).Pairwise NullLast := by
    intro q
    rw [List.pairwise_flatMap]
    exact ⟨fun it hit => (hall it (List.mem_filter.1 hit).1).1,
      (hpw.sublist List.filter_sublist).imp (fun h x hx y hy => (h x hx y hy).1)⟩
  have hF : ∀ it ∈ (assemble f old es m).1.filter (·.fresh), Quiet it.out.now := by
    intro it hit
    obtain ⟨h, e⟩ := List.mem_filter.1 hit
    rcases List.mem_append.1 (a.mem_iff.1 h) with h | h
    · rw [hk it h] at e; cases e
    · exact hnew it h
  have hF' : Quiet (((assemble f old es m).1.filter (·.fresh)).flatMap (·.out.now)) := by
    constructor
    · intro b hb
      obtain ⟨it, hit, hb⟩ := List.mem_flatMap.1 hb
      exact (hF it hit).1 b hb
    · intro c l hb
      obtain ⟨it, hit, hb⟩ := List.mem_flatMap.1 hb
      exact (hF it hit).2 c l hb
  rw [nowOps]
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hF'.pw, hg, hF'.left _⟩, hsub _, fun x hx y hy => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact hF'.left _ x hx y hy
  · obtain ⟨it, hit, hy⟩ := List.mem_flatMap.1 hy
    exact (hall it (List.mem_filter.1 hit).1).2 x hx y hy

theorem update_kept {c : Ctl} (l : Live) : ∀ (ents : List Entry) (os : List Nat) (env : List Part) (n : Nat),
    ∀ it ∈ (update c l ents os env n).2, it.fresh = false := by
  induction l with
  | nil => simp [update]
  | bind _ _ ih => exact ih
  | comp _ _ _ _ _ ih => intro _ _ _ _; exact ih _ _ _ _
  | block _ _ _ _ _ ih => intro _ _ _ _; exact ih _ _ _ _
  | node key p nid k r _ ih =>
    intro ents _ _ _
    simp only [update]
    split
    · intro it hit
      rcases List.mem_cons.1 hit with rfl | hit
      · rfl
      · exact ih _ _ _ _ it hit
    · exact ih _ _ _ _

theorem not_c_mem {A B : List Un} {n : Nat} (h : Fresh (A ++ B) n) :
    (∀ i, .c i ∈ A → .c i ∉ B) ∧ ∀ i, .c i ∈ B → .c i ∉ A :=
  ⟨fun _ ha hb => h.append.2.2 _ ha _ hb rfl, fun _ hb ha => h.append.2.2 _ ha _ hb rfl⟩

/-- In the whole traversal of a flush, no `onDestroy` callback and no `$effect` teardown of a component runs after the null of a
    directive that the component contains. (bind.this.destroy-timing) -/
theorem update_nullLast {c : Ctl} (hc : c.ok) (l : Live) : ∀ (ents : List Entry) (os : List Nat) (env : List Part) (n : Nat),
    WF l → Fresh (units l) n → Owned os l → .c 0 ∉ units l → (∀ o ∈ os, .c o ∉ units l) →
    (noNodes l → (update c l ents os env n).1.now.Pairwise NullLast) ∧
    (allNodes l → (update c l ents os env n).1.now.Pairwise NullLast ∧
      (∀ it ∈ (update c l ents os env n).2, it.out.now.Pairwise NullLast ∧
        ∀ x ∈ (update c l ents os env n).1.now, ∀ y ∈ it.out.now, NullLast x y) ∧
      (update c l ents os env n).2.Pairwise Aside) := by
  induction l with
  | nil => intro _ _ _ _ _ _ _ _ _; exact ⟨fun _ => by simp [update], fun _ => by simp [update]⟩
  | bind b r ih =>
    intro ents os env n hw hf ho h0 hos
    have hf' : Fresh ([.b b] ++ units r) n := hf
    refine ⟨fun hn => (ih ents os env n hw hf'.append.2.1 ho.2 (fun h => h0 (List.mem_cons_of_mem _ h))
      (fun o h h' => hos o h (List.mem_cons_of_mem _ h'))).1 hn, fun h => h.elim⟩
  | comp i s k r ihk ihr =>
    intro ents os env n hw hf ho h0 hos
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have hf' : Fresh ([.c i] ++ (units k ++ units r)) n := hf
    have hf1 := hf'.append.2.1
    have hi := (not_c_mem hf').1 i (List.mem_singleton_self _)
    simp only [units, List.mem_cons, List.mem_append, not_or] at h0 hos
    simp only [List.mem_append, not_or] at hi
    have l1 := ((update_upd hc k [] (i :: os) env n hw.2.1 hf1.append.1).1 hw.1).2.le
    have h1 := (ihk [] (i :: os) env n hw.2.1 hf1.append.1 ho.1 h0.2.1 (fun o h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact hi.1
      · exact (hos o h).2.1)).1 hw.1
    have h2 := (ihr ents os env _ hw.2.2 (hf1.append.2.1.mono l1) ho.2 h0.2.2 (fun o h => (hos o h).2.2)).1 hn
    exact List.pairwise_append.2 ⟨h1, h2, (update_over k _ _ _ _).1.cross (update_over r _ _ _ _).1 ho.1 h0.2.2 (fun o h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact hi.2
      · exact (hos o h).2.2) (not_c_mem hf1).1⟩
  | block src tm k r ihk ihr =>
    intro ents os env n hw hf ho h0 hos
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have hf0 : Fresh (units k ++ units r) n := hf
    simp only [units, List.mem_append, not_or] at h0 hos
    obtain ⟨_, u1, u2, u3⟩ := (update_upd hc k (src.entries c) os env n hw.2.2.1 hf0.append.1).2 hw.1
    obtain ⟨a1, a2, a3⟩ := (ihk (src.entries c) os env n hw.2.2.1 hf0.append.1 ho.1 h0.1 (fun o h => (hos o h).1)).2 hw.1
    have l2 := (assemble_upd (fun p m => create c tm os (push p env) m) (fun p m => create_upd hc tm os (push p env) m)
      (src.entries c) hf0.append.1 u1 (u2.nodup hw.2.1) u3 (src.entries_nodup hc)).le
    have h1 := nowOps_nullLast (fun p m => create c tm os (push p env) m) (fun p m => create_upd hc tm os (push p env) m)
      (fun p m => create_quiet tm _ _ _) (src.entries c) (update c k (src.entries c) os env n).1.n (u2.nodup hw.2.1) u3
      (src.entries_nodup hc) (update_kept k _ _ _ _) a1 (fun it h => (a2 it h).1) a3 (fun it h => (a2 it h).2)
    have h2 := (ihr ents os env _ hw.2.2.2 (hf0.append.2.1.mono l2) ho.2 h0.2 (fun o h => (hos o h).2)).1 hn
    have o1 := nowOps_over (update_over (c := c) k (src.entries c) os env n).1 (assemble_mem
      (fun p m => create c tm os (push p env) m) (fun it => Over (units k) it.out.now)
      (update_over (c := c) k (src.entries c) os env n).2 (fun e nid m => (create_quiet (c := c) tm os (push e.part env) m).over _)
      (src.entries c) (update c k (src.entries c) os env n).1.n)
    exact List.pairwise_append.2 ⟨h1, h2, o1.cross (update_over r _ _ _ _).1 ho.1 h0.2 (fun o h => (hos o h).2) (not_c_mem hf0).1⟩
  | node key p nid k r ihk ihr =>
    intro ents os env n hw hf ho h0 hos
    refine ⟨fun h => h.elim, fun hn => ?_⟩
    have hf0 : Fresh (units k ++ units r) n := hf
    simp only [units, List.mem_append, not_or] at h0 hos
    have kr : ∀ {X Y : List Op}, Over (units k) X → Over (units r) Y → ∀ x ∈ X, ∀ y ∈ Y, NullLast x y := fun hX hY =>
      hX.cross hY ho.1 h0.2 (fun o h => (hos o h).2) (not_c_mem hf0).1
    have rk : ∀ {X Y : List Op}, Over (units r) X → Over (units k) Y → ∀ x ∈ X, ∀ y ∈ Y, NullLast x y := fun hX hY =>
      hX.cross hY ho.2 h0.1 (fun o h => (hos o h).1) (not_c_mem hf0).2
    simp only [update]
    split
    · rename_i e _
      have l1 := ((update_upd hc k [] os (push e.part env) n hw.2.1 hf0.append.1).1 hw.1).2.le
      have h1 := (ihk [] os (push e.part env) n hw.2.1 hf0.append.1 ho.1 h0.1 (fun o h => (hos o h).1)).1 hw.1
      obtain ⟨b1, b2, b3⟩ := (ihr ents os env _ hw.2.2 (hf0.append.2.1.mono l1) ho.2 h0.2 (fun o h => (hos o h).2)).2 hn
      have ok := (update_over (c := c) k [] os (push e.part env) n).1
      have or := update_over (c := c) r ents os env (update c k [] os (push e.part env) n).1.n
      refine ⟨b1, fun it hit => ?_, List.pairwise_cons.2 ⟨fun it hit x hx y hy => ?_, b3⟩⟩
      · rcases List.mem_cons.1 hit with rfl | hit
        · exact ⟨h1, rk or.1 ok⟩
        · exact b2 it hit
      · exact ⟨kr ok (or.2 it hit) x hx y hy, rk (or.2 it hit) ok y hy x hx⟩
    · obtain ⟨b1, b2, b3⟩ := (ihr ents os env n hw.2.2 hf0.append.2.1 ho.2 h0.2 (fun o h => (hos o h).2)).2 hn
      have or := update_over (c := c) r ents os env n
      refine ⟨List.pairwise_append.2 ⟨destroyTop_nullLast nid k hf0.append.1.1, b1, kr (destroyTop_over nid k) or.1⟩,
        fun it hit => ⟨(b2 it hit).1, fun x hx => ?_⟩, b3⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact kr (destroyTop_over nid k) (or.2 it hit) x hx
      · exact (b2 it hit).2 x hx

/-! ## Which branches are destroyed -/

/-- `Gone c l ents x`: when the values of the blocks become `c`, the branch effect `x` in the content `l` is destroyed, and it
    is an outermost one: its key is not among the entries of its block any more, and each branch effect of `l` around it is
    kept, because its key is among those of its own block. `ents` are the entries of the block that the branches at the level
    of `l` belong to. (sec-updatebranchslot, sec-destroyeffect, bind.this.destroy-timing) -/
inductive Gone (c : Ctl) : Live → List Entry → Branch → Prop where
  | bindR (b : BI) {r es x} : Gone c r es x → Gone c (.bind b r) es x
  | compK (i : Nat) (s : Script) (r : Live) (es : List Entry) {k x} : Gone c k [] x → Gone c (.comp i s k r) es x
  | compR (i : Nat) (s : Script) (k : Live) {r es x} : Gone c r es x → Gone c (.comp i s k r) es x
  | blockK (src : Src) (tm : Tm) (r : Live) (es : List Entry) {k x} : Gone c k (src.entries c) x → Gone c (.block src tm k r) es x
  | blockR (src : Src) (tm : Tm) (k : Live) {r es x} : Gone c r es x → Gone c (.block src tm k r) es x
  | out (key : Nat) (p : Option Part) (nid : Nat) (k r : Live) {es : List Entry} : key ∉ es.map (·.key) →
      Gone c (.node key p nid k r) es (nid, k)
  | nodeK (key : Nat) (p : Option Part) (nid : Nat) (r : Live) {k es x} : key ∈ es.map (·.key) → Gone c k [] x →
      Gone c (.node key p nid k r) es x
  | nodeR (key : Nat) (p : Option Part) (nid : Nat) (k : Live) {r es x} : Gone c r es x → Gone c (.node key p nid k r) es x

/-- Every null among `ops` is part of the destruction of a branch `(nid, k)` that satisfies `G`, in the teardown that `host`
    says. -/
def Placed (G : Branch → Prop) (ops : List Op) : Prop :=
  ∀ b, .drop b ∈ ops → ∃ nid k bs X Y, ops = X ++ destroyTop nid k ++ Y ∧ G (nid, k) ∧ Under k bs b ∧
    NullAt b (host b bs (nid, k)) (destroyTop nid k)

theorem Placed.mono {G G' : Branch → Prop} {X : List Op} (h : Placed G X) (hG : ∀ x, G x → G' x) : Placed G' X := fun b hb => by
  obtain ⟨nid, k, bs, X', Y', e, h1, h⟩ := h b hb
  exact ⟨nid, k, bs, X', Y', e, hG _ h1, h⟩

theorem Placed.append {G : Branch → Prop} {X Y : List Op} (hX : Placed G X) (hY : Placed G Y) : Placed G (X ++ Y) := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨nid, k, bs, X', Y', rfl, h⟩ := hX b hb
    exact ⟨nid, k, bs, X', Y' ++ Y, by simp only [List.append_assoc], h⟩
  · obtain ⟨nid, k, bs, X', Y', rfl, h⟩ := hY b hb
    exact ⟨nid, k, bs, X ++ X', Y', by simp only [List.append_assoc], h⟩

theorem Placed.quiet {G : Branch → Prop} {X : List Op} (h : ∀ b, .drop b ∉ X) : Placed G X := fun b hb => absurd hb (h b)

theorem Placed.flatMap {G : Branch → Prop} {its : List Item} (h : ∀ it ∈ its, Placed G it.out.now) :
    Placed G (its.flatMap (·.out.now)) := by
  induction its with
  | nil => exact .quiet (by simp)
  | cons it its ih =>
    exact (h it List.mem_cons_self).append (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem Placed.top {G : Branch → Prop} (nid : Nat) (k : Live) (h : G (nid, k)) : Placed G (destroyTop nid k) := by
  intro b hb
  obtain ⟨bs, hu⟩ := Under.exists ((destroyTop_drop nid k b).1 hb)
  exact ⟨nid, k, bs, [], [], by simp, h, hu, destroyTop_under nid hu⟩

theorem update_placed {c : Ctl} (l : Live) : ∀ (ents : List Entry) (owners : List Nat) (env : List Part) (n : Nat),
    Placed (Gone c l ents) (update c l ents owners env n).1.now ∧
      ∀ it ∈ (update c l ents owners env n).2, Placed (Gone c l ents) it.out.now := by
  induction l with
  | nil => intro _ _ _ _; exact ⟨.quiet (by simp [update]), by simp [update]⟩
  | bind b r ih =>
    intro _ _ _ _
    exact ⟨(ih _ _ _ _).1.mono (fun _ => .bindR b), fun it hit => ((ih _ _ _ _).2 it hit).mono (fun _ => .bindR b)⟩
  | comp i s k r ihk ihr =>
    intro ents _ _ _
    exact ⟨((ihk _ _ _ _).1.mono (fun _ => .compK i s r ents)).append ((ihr _ _ _ _).1.mono (fun _ => .compR i s k)),
      fun it hit => ((ihr _ _ _ _).2 it hit).mono (fun _ => .compR i s k)⟩
  | block src tm k r ihk ihr =>
    intro ents owners env n
    refine ⟨.append (.append (.append ?_ ((ihk _ _ _ _).1.mono (fun _ => .blockK src tm r ents))) ?_)
      ((ihr _ _ _ _).1.mono (fun _ => .blockR src tm k)), fun it hit => ((ihr _ _ _ _).2 it hit).mono (fun _ => .blockR src tm k)⟩
    all_goals
      refine .flatMap (fun it hit => ?_)
      exact assemble_mem _ (fun it => Placed (Gone c (.block src tm k r) ents) it.out.now)
        (fun it hit => ((ihk _ _ _ _).2 it hit).mono (fun _ => .blockK src tm r ents))
        (fun _ _ _ => .quiet (create_quiet tm _ _ _).1) _ _ it (List.mem_filter.1 hit).1
  | node key p nid k r ihk ihr =>
    intro ents _ _ _
    simp only [update]
    split
    · rename_i e he
      have hk := List.find?_some he
      simp only [beq_iff_eq] at hk
      have hm : key ∈ ents.map (·.key) := hk ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some he)
      refine ⟨(ihr _ _ _ _).1.mono (fun _ => .nodeR key p nid k), fun it hit => ?_⟩
      rcases List.mem_cons.1 hit with rfl | hit
      · exact (ihk _ _ _ _).1.mono (fun _ => .nodeK key p nid r hm)
      · exact ((ihr _ _ _ _).2 it hit).mono (fun _ => .nodeR key p nid k)
    · rename_i he
      rw [List.find?_eq_none] at he
      have hm : key ∉ ents.map (·.key) := by
        intro h
        obtain ⟨e, h1, h2⟩ := List.mem_map.1 h
        exact he e h1 (by simpa using h2)
      exact ⟨(Placed.top nid k (.out key p nid k r hm)).append ((ihr _ _ _ _).1.mono (fun _ => .nodeR key p nid k)),
        fun it hit => ((ihr _ _ _ _).2 it hit).mono (fun _ => .nodeR key p nid k)⟩

/-! ## What holds of every page of a run -/

/-- The structure of a page between flushes. -/
structure Page.Fit (c : Ctl) (p : Page) : Prop where
  pos : 0 < p.n
  top : noNodes p.live
  wf : WF p.live
  sync : Sync c [] p.live
  fresh : Fresh (units p.live) p.n
  owned : Owned [] p.live
  zero : .c 0 ∉ units p.live

theorem Upd.zero {B A : List Un} {now mid later : List Op} {n m : Nat} (h : Upd B A now mid later n m) (hn : 0 < n)
    (hB : .c 0 ∉ B) : .c 0 ∉ A := fun ha => by
  rcases h.org _ ha with h | h
  · have := h.1; simp only [Un.id] at this; omega
  · exact hB h

theorem mount_upd {c : Ctl} (hc : c.ok) (s : Script) (tm : Tm) :
    Upd [] (units (mountOut s tm c).live) (mountOut s tm c).now (mountOut s tm c).mid (mountOut s tm c).later 1 (mountOut s tm c).n :=
  create_upd hc (.comp s tm .nil) [] [] 1

theorem Page.Fit.upd {c : Ctl} {p : Page} (h : p.Fit c) {c' : Ctl} (hc : c'.ok) :
    Upd (units p.live) (units (p.out c').live) (p.out c').now (p.out c').mid (p.out c').later p.n (p.out c').n :=
  ((update_upd hc p.live [] [] [] p.n h.wf h.fresh).1 h.top).2

theorem Run.fit {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Run raw c p) : p.Fit c := by
  induction h with
  | mount s tm c rd hc =>
    have hu := mount_upd hc s tm
    have hs := create_shape hc (.comp s tm .nil) [] [] 1
    exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hu.le, hs.1, hs.2.1, hs.2.2, hu.fresh ⟨by simp, by simp⟩,
      create_owned (.comp s tm .nil) [] [] 1, hu.zero Nat.zero_lt_one (by simp)⟩
  | step h ws c' hc hp =>
    rename_i c p
    have hu := hp.upd hc
    have hs := (update_shape hc p.live [] [] [] p.n hp.wf).1 hp.top
    exact ⟨Nat.lt_of_lt_of_le hp.pos hu.le, hs.1, hs.2.1, hs.2.2, hu.fresh hp.fresh,
      (update_owned p.live [] [] [] p.n hp.owned).1, hu.zero hp.pos hp.zero⟩

/-- The order of the user effects of a flush. -/
theorem Page.Fit.ord {c : Ctl} {p : Page} (h : p.Fit c) {c' : Ctl} (hc : c'.ok) : (p.out c').later.Pairwise Before :=
  ((update_ord hc h.pos p.live [] [] [] p.n h.wf h.fresh (Nat.le_refl _) h.fresh.2 (by simp)).1 h.top).pw

/-- **The teardowns of the component come first, in the whole flush** (bind.this.destroy-timing), for any accessors: neither in
    a flush nor when the page is unmounted does an `onDestroy` callback or an `$effect` teardown of a component run after the
    null of a directive that the component contains, whichever branch effects these belong to. -/
theorem flush_nullLast {raw : Cell → Bool} {c : Ctl} {p : Page} (h : Run raw c p) {c' : Ctl} (hc : c'.ok) :
    (p.out c').now.Pairwise NullLast ∧ (destroyTop 0 p.live).Pairwise NullLast :=
  ⟨(update_nullLast hc p.live [] [] [] p.n h.fit.wf h.fit.fresh h.fit.owned h.fit.zero (by simp)).1 h.fit.top,
    destroyTop_nullLast 0 p.live h.fit.fresh.1⟩

end SvelteRender.Pkg11Bindings08
