/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: the shape of the content of a page and the order of the user effects
  of a flush (sec-bindthis, bind.this.each, bind.this.timing).

  `Sync`: the branches of each block are those that its value or list asks for, and each BindThis has the parts that the
  variables of its own items have. `Ord`: among the user effects of a flush, the first run of each BindThis comes before the
  `$effect` callbacks of the component that contains the directive.
-/
import SvelteRender.Pkg11Bindings08Upd

namespace SvelteRender.Pkg11Bindings08

/-! ## Content agrees with the blocks' values -/

/-- The content shows the branches that the values of the blocks ask for, in their order, and the parts of each BindThis are
    the values of the variables of the items around it. (sec-bindthis, bind.this.each) -/
def Sync (c : Ctl) : List Part → Live → Prop
  | _, .nil => True
  | env, .bind b r => b.parts = partsOf b.dir.refs env ∧ Sync c env r
  | env, .comp _ _ k r => Sync c env k ∧ Sync c env r
  | env, .block src _ k r => nodesOf k = src.entries c ∧ Sync c env k ∧ Sync c env r
  | env, .node _ p _ k r => Sync c (push p env) k ∧ Sync c env r

/-- What holds of the content of a branch. -/
def GoodItem (c : Ctl) (env : List Part) (it : Item) : Prop :=
  noNodes it.out.live ∧ WF it.out.live ∧ Sync c (push it.part env) it.out.live

theorem assemble_mem (f : Option Part → Nat → Out) (P : Item → Prop) {old : List Item} (ho : ∀ it ∈ old, P it)
    (hf : ∀ (e : Entry) nid m, P ⟨e.key, e.part, nid, true, f e.part m⟩) (es : List Entry) :
    ∀ n, ∀ it ∈ (assemble f old es n).1, P it := by
  induction es with
  | nil => simp [assemble]
  | cons e es ih =>
    intro n it hit
    simp only [assemble] at hit
    split at hit
    · rename_i i hi
      rcases List.mem_cons.1 hit with rfl | hit
      · exact ho _ (List.mem_of_find?_eq_some hi)
      · exact ih _ it hit
    · rcases List.mem_cons.1 hit with rfl | hit
      · exact hf _ _ _
      · exact ih _ it hit

/-- The branches of a block are those of its entries, in their order. -/
theorem assemble_nodes (f : Option Part → Nat → Out) {old : List Item} (es : List Entry)
    (h : ∀ it ∈ old, ∀ e ∈ es, it.key = e.key → it.part = e.part) :
    ∀ n, nodesOf (forest (assemble f old es n).1) = es := by
  induction es with
  | nil => intro n; rfl
  | cons e es ih =>
    intro n
    have ih := ih (fun it hi e' he' => h it hi e' (List.mem_cons_of_mem _ he'))
    simp only [assemble]
    split
    · rename_i it hit
      have hk := List.find?_some hit
      simp only [beq_iff_eq] at hk
      simp only [forest, nodesOf, ih, hk, h it (List.mem_of_find?_eq_some hit) e List.mem_cons_self hk]
    · simp only [forest, nodesOf, ih]

theorem forest_shape {c : Ctl} {env : List Part} {its : List Item} (h : ∀ it ∈ its, GoodItem c env it) :
    allNodes (forest its) ∧ WF (forest its) ∧ Sync c env (forest its) := by
  induction its with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons it its ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b, d⟩ := h it List.mem_cons_self
    exact ⟨h1, ⟨a, b, h2⟩, d, h3⟩

theorem create_shape {c : Ctl} (hc : c.ok) (tm : Tm) : ∀ (owners : List Nat) (env : List Part) (n : Nat),
    noNodes (create c tm owners env n).live ∧ WF (create c tm owners env n).live ∧ Sync c env (create c tm owners env n).live := by
  induction tm with
  | nil => intro _ _ _; exact ⟨trivial, trivial, trivial⟩
  | bind d r ih =>
    intro owners env n
    obtain ⟨h1, h2, h3⟩ := ih owners env (n + 1)
    exact ⟨h1, h2, rfl, h3⟩
  | comp s k r ihk ihr =>
    intro owners env n
    obtain ⟨h1, h2, h3⟩ := ihk (n :: owners) env (n + 1)
    obtain ⟨h4, h5, h6⟩ := ihr owners env (create c k (n :: owners) env (n + 1)).n
    exact ⟨h4, ⟨h1, h2, h5⟩, h3, h6⟩
  | block src k r ihk ihr =>
    intro owners env n
    obtain ⟨h4, h5, h6⟩ := ihr owners env (assemble (fun p m => create c k owners (push p env) m) [] (src.entries c) n).2
    have hi := assemble_mem (fun p m => create c k owners (push p env) m) (GoodItem c env) (old := []) (by simp)
      (fun e nid m => ihk owners (push e.part env) m) (src.entries c) n
    obtain ⟨h1, h2, h3⟩ := forest_shape hi
    have hn := assemble_nodes (fun p m => create c k owners (push p env) m) (old := []) (src.entries c) (by simp) n
    exact ⟨h4, ⟨h1, by rw [hn]; exact src.entries_nodup hc, h2, h5⟩, hn, h3, h6⟩

theorem key_inj {es : List Entry} (h : (es.map (·.key)).Nodup) {a b : Entry} (ha : a ∈ es) (hb : b ∈ es) (e : a.key = b.key) :
    a = b := by
  induction es with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · have hm : b.key ∈ xs.map (·.key) := List.mem_map_of_mem hb
      exact absurd (e ▸ hm) h.1
    · have hm : a.key ∈ xs.map (·.key) := List.mem_map_of_mem (by assumption)
      exact absurd (e ▸ hm) h.1
    · exact ih h.2 ha hb

theorem update_shape {c : Ctl} (hc : c.ok) (l : Live) : ∀ (ents : List Entry) (owners : List Nat) (env : List Part) (n : Nat),
    WF l →
    (noNodes l → noNodes (update c l ents owners env n).1.live ∧ WF (update c l ents owners env n).1.live ∧
      Sync c env (update c l ents owners env n).1.live) ∧
    (allNodes l → ∀ it ∈ (update c l ents owners env n).2, (∃ e ∈ ents, e.key = it.key ∧ e.part = it.part) ∧
      GoodItem c env it) := by
  induction l with
  | nil => intro _ _ _ _ _; exact ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun _ => by simp [update]⟩
  | bind b r ih =>
    intro ents owners env n hw
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    obtain ⟨h1, h2, h3⟩ := (ih ents owners env n hw).1 hn
    exact ⟨h1, h2, rfl, h3⟩
  | comp i s k r ihk ihr =>
    intro ents owners env n hw
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    obtain ⟨h1, h2, h3⟩ := (ihk [] (i :: owners) env n hw.2.1).1 hw.1
    obtain ⟨h4, h5, h6⟩ := (ihr ents owners env (update c k [] (i :: owners) env n).1.n hw.2.2).1 hn
    exact ⟨h4, ⟨h1, h2, h5⟩, h3, h6⟩
  | block src tm k r ihk ihr =>
    intro ents owners env n hw
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have h0 := (ihk (src.entries c) owners env n hw.2.2.1).2 hw.1
    have hi := assemble_mem (fun p m => create c tm owners (push p env) m) (GoodItem c env) (fun it h => (h0 it h).2)
      (fun e nid m => create_shape hc tm owners (push e.part env) m) (src.entries c) (update c k (src.entries c) owners env n).1.n
    obtain ⟨h1, h2, h3⟩ := forest_shape hi
    have hn' := assemble_nodes (fun p m => create c tm owners (push p env) m) (src.entries c)
      (old := (update c k (src.entries c) owners env n).2) (by
        intro it hit e he hk
        obtain ⟨⟨e', a, b, d⟩, _⟩ := h0 it hit
        rw [key_inj (src.entries_nodup hc) he a (by rw [b, hk]), d]) (update c k (src.entries c) owners env n).1.n
    obtain ⟨h4, h5, h6⟩ := (ihr ents owners env (assemble (fun p m => create c tm owners (push p env) m)
      (update c k (src.entries c) owners env n).2 (src.entries c) (update c k (src.entries c) owners env n).1.n).2 hw.2.2.2).1 hn
    exact ⟨h4, ⟨h1, by rw [hn']; exact src.entries_nodup hc, h2, h5⟩, hn', h3, h6⟩
  | node key p nid k r ihk ihr =>
    intro ents owners env n hw
    refine ⟨fun h => h.elim, fun hn => ?_⟩
    simp only [update]
    split
    · rename_i e he
      have hk' := List.find?_some he
      simp only [beq_iff_eq] at hk'
      intro it hit
      rcases List.mem_cons.1 hit with rfl | hit
      · exact ⟨⟨e, List.mem_of_find?_eq_some he, hk', rfl⟩, (ihk [] owners (push e.part env) n hw.2.1).1 hw.1⟩
      · exact (ihr ents owners env _ hw.2.2).2 hn it hit
    · exact (ihr ents owners env n hw.2.2).2 hn

/-! ## The order of the user effects -/

/-- `x` before `y` does not put an `$effect` of a component before the first run of a BindThis of a directive that the
    component contains. (bind.this.timing) -/
def Before (x y : Op) : Prop := ∀ c l b, x = .say .effect c l → y = .init b → b.owner ≠ c

/-- The user effects `ops` of content whose new instances have numbers from `n` up to `m`, inside the instances `owners`: they
    are in order, and what they belong to. Instances with numbers below `N` were there before the flush. -/
structure Ord (N : Nat) (owners : List Nat) (ops : List Op) (n m : Nat) : Prop where
  pw : ops.Pairwise Before
  own : ∀ b, .init b ∈ ops → b.owner < N ∨ b.owner ∈ owners ∨ (n ≤ b.owner ∧ b.owner < m)
  eff : ∀ c l, .say .effect c l ∈ ops → n ≤ c ∧ c < m

theorem Ord.mono {N : Nat} {owners : List Nat} {ops : List Op} {n m n' m' : Nat} (h : Ord N owners ops n m) (hn : n' ≤ n) (hm : m ≤ m') :
    Ord N owners ops n' m' where
  pw := h.pw
  own b hb := (h.own b hb).imp_right (·.imp_right (fun h => ⟨by omega, by omega⟩))
  eff c l hc := by have := h.eff c l hc; omega

theorem Ord.nil (N : Nat) (owners : List Nat) (n m : Nat) : Ord N owners [] n m := by constructor <;> simp

/-- Content with other numbers does not matter. -/
theorem Ord.cross {N : Nat} {owners : List Nat} {X Y : List Op} {n m n' m' : Nat} (hX : Ord N owners X n m) (hY : Ord N owners Y n' m')
    (h0 : N ≤ n) (ho : ∀ o ∈ owners, o < n) (hd : m ≤ n' ∨ m' ≤ n) : ∀ x ∈ X, ∀ y ∈ Y, Before x y := by
  rintro x hx y hy c l b rfl rfl e
  have h1 := hX.eff c l hx
  rcases hY.own b hy with h | h | h
  · omega
  · have := ho _ h; omega
  · omega

theorem Ord.append {N : Nat} {owners : List Nat} {X Y : List Op} {n m k : Nat} (hX : Ord N owners X n m) (hY : Ord N owners Y m k)
    (h0 : N ≤ n) (ho : ∀ o ∈ owners, o < n) (h1 : n ≤ m) (h2 : m ≤ k) : Ord N owners (X ++ Y) n k where
  pw := List.pairwise_append.2 ⟨hX.pw, hY.pw, hX.cross hY h0 ho (.inl (Nat.le_refl _))⟩
  own b hb := by
    rcases List.mem_append.1 hb with hb | hb
    · exact (hX.mono (Nat.le_refl _) h2).own b hb
    · exact (hY.mono h1 (Nat.le_refl _)).own b hb
  eff c l hc := by
    rcases List.mem_append.1 hc with hc | hc
    · exact (hX.mono (Nat.le_refl _) h2).eff c l hc
    · exact (hY.mono h1 (Nat.le_refl _)).eff c l hc

/-- The effects of two branches do not concern each other. -/
def Apart (a b : Item) : Prop := ∀ x ∈ a.out.later, ∀ y ∈ b.out.later, Before x y ∧ Before y x

/-- The user effects of the branches of a block, whatever their order. -/
theorem assemble_ord (f : Option Part → Nat → Out) {N : Nat} {owners : List Nat}
    (hf : ∀ p m, Upd [] (units (f p m).live) (f p m).now (f p m).mid (f p m).later m (f p m).n) {n m : Nat}
    (hg : ∀ p k, m ≤ k → Ord N owners (f p k).later k (f p k).n) (es : List Entry) {old : List Item}
    (h0 : N ≤ n) (ho : ∀ o ∈ owners, o < n) (hm : n ≤ m) (h1 : (old.map (·.key)).Nodup)
    (h2 : ∀ it ∈ old, it.key ∈ es.map (·.key)) (h3 : (es.map (·.key)).Nodup)
    (hp : old.Pairwise Apart) (hi : ∀ it ∈ old, Ord N owners it.out.later n m) :
    Ord N owners ((assemble f old es m).1.flatMap (·.out.later)) n (assemble f old es m).2 := by
  obtain ⟨new, a, b, c, d⟩ := assemble_spec f hf es old m h1 h2 h3
  have hnew : ∀ it ∈ new, Ord N owners it.out.later m (assemble f old es m).2 := by
    intro it hit
    obtain ⟨_, _, e, e1, e2⟩ := b it hit
    have := hg it.part (it.nid + 1) (by omega)
    rw [← e] at this
    exact this.mono (by omega) e2
  have hold : ∀ it ∈ old, Ord N owners it.out.later n (assemble f old es m).2 := fun it hit =>
    (hi it hit).mono (Nat.le_refl _) d.le
  have hall : ∀ it ∈ (assemble f old es m).1, Ord N owners it.out.later n (assemble f old es m).2 := by
    intro it hit
    rcases List.mem_append.1 (a.mem_iff.1 hit) with hit | hit
    · exact hold it hit
    · exact (hnew it hit).mono hm (Nat.le_refl _)
  have hnp : new.Pairwise Apart := by
    refine List.Pairwise.imp_of_mem (R := fun a b => a.out.n ≤ b.nid) ?_ c
    intro x y hx hy hxy
    obtain ⟨_, _, e, e1, e2⟩ := b x hx
    obtain ⟨_, _, e', e1', e2'⟩ := b y hy
    have o1 := hg x.part (x.nid + 1) (by omega)
    have o2 := hg y.part (y.nid + 1) (by omega)
    rw [← e] at o1
    rw [← e'] at o2
    have s1 : ∀ o ∈ owners, o < x.nid + 1 := fun o h => by have := ho o h; omega
    have s2 : ∀ o ∈ owners, o < y.nid + 1 := fun o h => by have := ho o h; omega
    exact fun u hu v hv => ⟨o1.cross o2 (by omega) s1 (.inl (by omega)) u hu v hv,
      o2.cross o1 (by omega) s2 (.inr (by omega)) v hv u hu⟩
  have hpw : (assemble f old es m).1.Pairwise Apart := by
    refine (a.pairwise_iff (R := Apart) (fun h x hx y hy => ⟨(h y hy x hx).2, (h y hy x hx).1⟩)).2 ?_
    refine List.pairwise_append.2 ⟨hp, hnp, fun x hx y hy u hu v hv => ?_⟩
    have s : ∀ o ∈ owners, o < m := fun o h => by have := ho o h; omega
    exact ⟨(hi x hx).cross (hnew y hy) h0 ho (.inl (Nat.le_refl _)) u hu v hv,
      (hnew y hy).cross (hi x hx) (by omega) s (.inr (Nat.le_refl _)) v hv u hu⟩
  constructor
  · rw [List.pairwise_flatMap]
    exact ⟨fun it hit => (hall it hit).pw, hpw.imp (fun h x hx y hy => (h x hx y hy).1)⟩
  · intro b hb
    obtain ⟨it, hit, hb⟩ := List.mem_flatMap.1 hb
    exact (hall it hit).own b hb
  · intro c l hc
    obtain ⟨it, hit, hc⟩ := List.mem_flatMap.1 hc
    exact (hall it hit).eff c l hc

theorem getD_owner (owners : List Nat) (i : Nat) : owners.getD i 0 = 0 ∨ owners.getD i 0 ∈ owners := by
  by_cases h : i < owners.length
  · exact .inr (by simp [h])
  · exact .inl (by simp [Nat.le_of_not_lt h])

theorem create_ord {c : Ctl} (hc : c.ok) {N : Nat} (hN : 0 < N) (tm : Tm) : ∀ (owners : List Nat) (env : List Part) (n : Nat), N ≤ n →
    (∀ o ∈ owners, o < n) → Ord N owners (create c tm owners env n).later n (create c tm owners env n).n := by
  induction tm with
  | nil => intro owners _ n _ _; exact Ord.nil N owners n n
  | bind d r ih =>
    intro owners env n h0 ho
    have h1 : Ord N owners [.init ⟨⟨n, d.inst⟩, d, owners.getD d.up 0, partsOf d.refs env⟩] n (n + 1) := by
      constructor
      · simp
      · intro b hb
        cases List.mem_singleton.1 hb
        exact (getD_owner owners d.up).imp (fun e => by simp only [e]; exact hN) .inl
      · simp
    exact h1.append (ih owners env (n + 1) (by omega) (fun o h => by have := ho o h; omega)) h0 ho (by omega)
      (create_upd hc r owners env (n + 1)).le
  | comp s k r ihk ihr =>
    intro owners env n h0 ho
    have ho' : ∀ o ∈ n :: owners, o < n + 1 := by
      intro o h
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ho o h; omega
    have h1 := ihk (n :: owners) env (n + 1) (by omega) ho'
    have l1 := (create_upd hc k (n :: owners) env (n + 1)).le
    have h2 : Ord N owners ((create c k (n :: owners) env (n + 1)).later ++ runs n s) n (create c k (n :: owners) env (n + 1)).n := by
      constructor
      · refine List.pairwise_append.2 ⟨h1.pw, ?_, ?_⟩
        · rw [List.pairwise_iff_forall_sublist]
          rintro x y hs _ _ b _ rfl
          obtain ⟨l, e⟩ := runs_effect (hs.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
          cases e
        · rintro x _ y hy _ _ b _ rfl
          obtain ⟨l, e⟩ := runs_effect hy
          cases e
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · rcases h1.own b hb with h | h | h
          · exact .inl h
          · rcases List.mem_cons.1 h with h | h
            · exact .inr (.inr ⟨by omega, by omega⟩)
            · exact .inr (.inl h)
          · exact .inr (.inr ⟨by omega, h.2⟩)
        · obtain ⟨l, e⟩ := runs_effect hb
          cases e
      · intro d l hd
        rcases List.mem_append.1 hd with hd | hd
        · have := h1.eff d l hd; omega
        · obtain ⟨l, e⟩ := runs_effect hd
          cases e
          omega
    exact h2.append (ihr owners env _ (by omega) (fun o h => by have := ho o h; omega)) h0 ho (by omega)
      (create_upd hc r owners env _).le
  | block src k r ihk ihr =>
    intro owners env n h0 ho
    have h1 := assemble_ord (owners := owners) (fun p m => create c k owners (push p env) m)
      (fun p m => create_upd hc k owners (push p env) m)
      (n := n) (m := n) (fun p m hm => ihk owners (push p env) m (by omega) (fun o h => by have := ho o h; omega))
      (src.entries c) (old := []) h0 ho (Nat.le_refl _) (by simp) (by simp) (src.entries_nodup hc) (by simp) (by simp)
    have l1 := (assemble_upd (fun p m => create c k owners (push p env) m) (fun p m => create_upd hc k owners (push p env) m)
      (src.entries c) (old := []) (B := []) (gone := []) (n := n) (m := n) ⟨by simp, by simp⟩ (Upd.empty n) (by simp) (by simp)
      (src.entries_nodup hc)).le
    exact h1.append (ihr owners env _ (by omega) (fun o h => by have := ho o h; omega)) h0 ho l1 (create_upd hc r owners env _).le

theorem update_ord {c : Ctl} (hc : c.ok) {N : Nat} (hN : 0 < N) (l : Live) : ∀ (ents : List Entry) (owners : List Nat) (env : List Part) (n : Nat),
    WF l → Fresh (units l) n → N ≤ n → (∀ u ∈ units l, u.id < N) → (∀ o ∈ owners, o < N) →
    (noNodes l → Ord N owners (update c l ents owners env n).1.later n (update c l ents owners env n).1.n) ∧
    (allNodes l → (update c l ents owners env n).2.Pairwise Apart ∧
      ∀ it ∈ (update c l ents owners env n).2, Ord N owners it.out.later n (update c l ents owners env n).1.n) := by
  induction l with
  | nil => intro _ owners _ n _ _ _ _ _; exact ⟨fun _ => Ord.nil N owners n n, fun _ => ⟨by simp [update], by simp [update]⟩⟩
  | bind b r ih =>
    intro ents owners env n hw hf h0 hu ho
    have hf' : Fresh ([.b b] ++ units r) n := hf
    exact ⟨fun hn => (ih ents owners env n hw hf'.append.2.1 h0 (fun u h => hu u (List.mem_cons_of_mem _ h)) ho).1 hn, fun h => h.elim⟩
  | comp i s k r ihk ihr =>
    intro ents owners env n hw hf h0 hu ho
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have hf' : Fresh ([.c i] ++ (units k ++ units r)) n := hf
    have hf1 := hf'.append.2.1
    have hi : i < N := hu (.c i) (by simp [units])
    have hk : ∀ u ∈ units k, u.id < N := fun u h => hu u (by simp [units, h])
    have hr : ∀ u ∈ units r, u.id < N := fun u h => hu u (by simp [units, h])
    have h1 := (ihk [] (i :: owners) env n hw.2.1 hf1.append.1 h0 hk (by
      intro o h
      rcases List.mem_cons.1 h with rfl | h
      · exact hi
      · exact ho o h)).1 hw.1
    have l1 := ((update_upd hc k [] (i :: owners) env n hw.2.1 hf1.append.1).1 hw.1).2.le
    have hf2 := hf1.append.2.1.mono l1
    have l2 := ((update_upd hc r ents owners env _ hw.2.2 hf2).1 hn).2.le
    have h2 := (ihr ents owners env _ hw.2.2 hf2 (by omega) hr ho).1 hn
    -- the instance `i` was there: none of its effects runs for the first time
    have h3 : Ord N owners (update c k [] (i :: owners) env n).1.later n (update c k [] (i :: owners) env n).1.n := by
      refine ⟨h1.pw, fun b hb => ?_, h1.eff⟩
      rcases h1.own b hb with h | h | h
      · exact .inl h
      · rcases List.mem_cons.1 h with h | h
        · exact .inl (by omega)
        · exact .inr (.inl h)
      · exact .inr (.inr h)
    exact h3.append h2 h0 (fun o h => Nat.lt_of_lt_of_le (ho o h) h0) l1 l2
  | block src tm k r ihk ihr =>
    intro ents owners env n hw hf h0 hu ho
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have hk : ∀ u ∈ units k, u.id < N := fun u h => hu u (by simp [units, h])
    have hr : ∀ u ∈ units r, u.id < N := fun u h => hu u (by simp [units, h])
    have ho' : ∀ o ∈ owners, o < n := fun o h => Nat.lt_of_lt_of_le (ho o h) h0
    obtain ⟨h1, h2⟩ := (ihk (src.entries c) owners env n hw.2.2.1 hf.append.1 h0 hk ho).2 hw.1
    obtain ⟨_, u1, u2, u3⟩ := (update_upd hc k (src.entries c) owners env n hw.2.2.1 hf.append.1).2 hw.1
    have l1 := u1.le
    have h3 := assemble_ord (owners := owners) (fun p m => create c tm owners (push p env) m)
      (fun p m => create_upd hc tm owners (push p env) m)
      (fun p m hm => create_ord hc hN tm owners (push p env) m (by omega) (fun o h => by have := ho o h; omega))
      (src.entries c) h0 ho' l1 (u2.nodup hw.2.1) u3 (src.entries_nodup hc) h1 h2
    have l2 := (assemble_upd (fun p m => create c tm owners (push p env) m) (fun p m => create_upd hc tm owners (push p env) m)
      (src.entries c) hf.append.1 u1 (u2.nodup hw.2.1) u3 (src.entries_nodup hc)).le
    have hf2 := hf.append.2.1.mono l2
    exact h3.append ((ihr ents owners env _ hw.2.2.2 hf2 (by omega) hr ho).1 hn) h0 ho' l2
      ((update_upd hc r ents owners env _ hw.2.2.2 hf2).1 hn).2.le
  | node key p nid k r ihk ihr =>
    intro ents owners env n hw hf h0 hu ho
    refine ⟨fun h => h.elim, fun hn => ?_⟩
    have hk : ∀ u ∈ units k, u.id < N := fun u h => hu u (by simp [units, h])
    have hr : ∀ u ∈ units r, u.id < N := fun u h => hu u (by simp [units, h])
    simp only [update]
    split
    · rename_i e he
      have h1 := (ihk [] owners (push e.part env) n hw.2.1 hf.append.1 h0 hk ho).1 hw.1
      have l1 := ((update_upd hc k [] owners (push e.part env) n hw.2.1 hf.append.1).1 hw.1).2.le
      have hf2 := hf.append.2.1.mono l1
      have ho' : ∀ o ∈ owners, o < (update c k [] owners (push e.part env) n).1.n := fun o h => by have := ho o h; omega
      obtain ⟨h2, h3⟩ := (ihr ents owners env _ hw.2.2 hf2 (by omega) hr ho).2 hn
      have l2 := ((update_upd hc r ents owners env _ hw.2.2 hf2).2 hn).2.1.le
      refine ⟨List.pairwise_cons.2 ⟨fun it hit x hx y hy => ?_, h2⟩, fun it hit => ?_⟩
      · exact ⟨h1.cross (h3 it hit) h0 (fun o h => Nat.lt_of_lt_of_le (ho o h) h0) (.inl (Nat.le_refl _)) x hx y hy,
          (h3 it hit).cross h1 (by omega) ho' (.inr (Nat.le_refl _)) y hy x hx⟩
      · rcases List.mem_cons.1 hit with rfl | hit
        · exact h1.mono (Nat.le_refl _) l2
        · exact (h3 it hit).mono l1 (Nat.le_refl _)
    · exact (ihr ents owners env n hw.2.2 hf.append.2.1 h0 hr ho).2 hn

end SvelteRender.Pkg11Bindings08
