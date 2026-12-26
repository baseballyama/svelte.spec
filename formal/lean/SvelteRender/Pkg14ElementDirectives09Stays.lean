/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: a place of a template that stays when the
  scope changes, and what happens to its nodes.

  `Stays t s s' t' r r'`: the part `t'` of the template `t` is rendered before and after a change of the scope
  from `s` to `s'`, by the same branches of the blocks around it; its own scope changes from `r` to `r'`.
  `up_stays`: the nodes there after the change are what `up` makes of those before it.
-/
import SvelteRender.Pkg14ElementDirectives09Life

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type} [DecidableEq V]

/-- What the first member with the key `k` has. -/
def firstKey {α : Type} (k : Key V) : List (Key V × α) → Option α
  | [] => none
  | (k', a) :: r => if k' = k then some a else firstKey k r

/-- The place of `t'` stays when the scope of `t` changes from `s` to `s'`: every block around it shows the
    branch with the same key before and after the change. -/
inductive Stays : T V σ → σ → σ → T V σ → σ → σ → Prop
  | here (t : T V σ) (s s' : σ) : Stays t s s' t s s'
  | left {a b : T V σ} {s s' : σ} {t' : T V σ} {r r' : σ} (h : Stays a s s' t' r r') : Stays (.seq a b) s s' t' r r'
  | right {a b : T V σ} {s s' : σ} {t' : T V σ} {r r' : σ} (h : Stays b s s' t' r r') : Stays (.seq a b) s s' t' r r'
  | el {first : Bool} {ns : Ns} {tag : String} {data : σ → EData V} {dirs : List (Dir σ)} {c : T V σ} {s s' : σ}
      {t' : T V σ} {r r' : σ} (h : Stays c s s' t' r r') : Stays (.el first ns tag data dirs c) s s' t' r r'
  | block {sel : σ → List (Key V × σ)} {body : Key V → T V σ} {s s' : σ} {k : Key V} {q q' : σ} {t' : T V σ}
      {r r' : σ} (hk : firstKey k (sel s) = some q) (hk' : firstKey k (sel s') = some q')
      (h : Stays (body k) q q' t' r r') : Stays (.block sel body) s s' t' r r'
  | comp {props : σ → σ} {pre effs : List String} {c : T V σ} {s s' : σ} {t' : T V σ} {r r' : σ}
      (h : Stays c (props s) (props s') t' r r') : Stays (.comp props pre effs c) s s' t' r r'

theorem rel_first {k : Key V} {R : Key V × σ → Key V × N V σ → Prop} (hR : ∀ p q, R p q → q.1 = p.1) :
    ∀ {ks : List (Key V × σ)} {xs : List (Key V × N V σ)} {r : σ}, Rel2 R ks xs → firstKey k ks = some r →
      ∃ c, firstKey k xs = some c ∧ R (k, r) (k, c) ∧ (k, c) ∈ xs
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, h, _ => h.elim
  | (k1, r1) :: ks, (k2, c2) :: xs, r, h, hk => by
    have h1 : k2 = k1 := hR _ _ h.1
    subst h1
    unfold firstKey at hk ⊢
    split at hk
    · rename_i hx
      subst hx
      cases hk
      exact ⟨c2, by simp, h.1, List.mem_cons_self⟩
    · rename_i hx
      obtain ⟨c, h2, h3, h4⟩ := rel_first hR h.2 hk
      exact ⟨c, by rw [ite_eq_right hx]; exact h2, h3, List.mem_cons_of_mem _ h4⟩

theorem takeKey_first {k : Key V} : ∀ {xs : List (Key V × N V σ)} {c : N V σ}, firstKey k xs = some c →
    ∃ r, takeKey k xs = some (c, r)
  | [], _, h => by cases h
  | (k1, c1) :: xs, c, h => by
    unfold firstKey at h
    unfold takeKey
    split at h
    · rename_i hx; cases h; exact ⟨xs, by rw [ite_eq_left hx]⟩
    · rename_i hx
      obtain ⟨r, hr⟩ := takeKey_first h
      exact ⟨_, by rw [ite_eq_right hx, hr]; rfl⟩

theorem takeKey_other {k k2 : Key V} (hne : k2 ≠ k) : ∀ {xs : List (Key V × N V σ)} {c : N V σ}
    {r : List (Key V × N V σ)}, takeKey k2 xs = some (c, r) → firstKey k r = firstKey k xs
  | [], _, _, h => by cases h
  | (k1, c1) :: xs, c, r, h => by
    unfold takeKey at h
    split at h
    · rename_i hx
      cases h
      unfold firstKey
      rw [ite_eq_right (hx ▸ hne)]
      cases xs <;> rfl
    · cases ht : takeKey k2 xs with
      | none => rw [ht] at h; cases h
      | some q =>
        rw [ht] at h
        cases h
        have ih := takeKey_other hne (c := q.1) (r := q.2) ht
        show firstKey k ((k1, c1) :: q.2) = _
        unfold firstKey
        rw [ih]

theorem plan_split {k : Key V} {q : σ} {c : N V σ} : ∀ {ks : List (Key V × σ)} {xs : List (Key V × N V σ)},
    firstKey k ks = some q → firstKey k xs = some c → ∃ l1 l2, (plan ks xs).1 = l1 ++ (k, q, some c) :: l2
  | [], _, h, _ => by cases h
  | (k1, q1) :: ks, xs, h, hx => by
    unfold firstKey at h
    split at h
    · rename_i hk
      cases h; subst hk
      obtain ⟨r, hr⟩ := takeKey_first hx
      exact ⟨[], (plan ks r).1, by rw [plan, hr]; rfl⟩
    · rename_i hk
      rw [plan]
      cases ht : takeKey k1 xs with
      | none =>
        obtain ⟨l1, l2, hl⟩ := plan_split (xs := xs) h hx
        exact ⟨(k1, q1, none) :: l1, l2, by simp only [hl, List.cons_append]⟩
      | some p =>
        obtain ⟨c1, r⟩ := p
        obtain ⟨l1, l2, hl⟩ := plan_split (xs := r) h (by rw [takeKey_other hk ht]; exact hx)
        exact ⟨(k1, q1, some c1) :: l1, l2, by simp only [hl, List.cons_append]⟩

omit [DecidableEq V] in
theorem mapS_split {α β : Type} {f : α → St V → β × St V} (hf : ∀ a S, S.next ≤ (f a S).2.next) (a : α) (l2 : List α) :
    ∀ (l1 : List α) (S : St V), ∃ S1 S2, S.next ≤ S1.next ∧ S.next ≤ S2.next ∧
      (mapS f (l1 ++ a :: l2) S).1 = (mapS f l1 S).1 ++ (f a S1).1 :: (mapS f l2 S2).1
  | [], S => ⟨S, (f a S).2, Nat.le_refl _, hf a S, rfl⟩
  | b :: l1, S => by
    obtain ⟨S1, S2, h1, h2, h3⟩ := mapS_split hf a l2 l1 (f b S).2
    refine ⟨S1, S2, Nat.le_trans (hf b S) h1, Nat.le_trans (hf b S) h2, ?_⟩
    show (f b S).1 :: (mapS f (l1 ++ a :: l2) (f b S).2).1 = _
    rw [h3]; rfl

omit [DecidableEq V] in
theorem flat_list : ∀ (n : N V σ) {x : Nat}, x ∈ flat n.list → x ∈ n.ids := by
  intro n
  induction n with
  | item k c r _ ih =>
    intro x h
    rcases List.mem_append.mp (show x ∈ c.ids ++ flat r.list from h) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (ih h)
  | _ => intro x h; cases h

/-- What a branch of the plan becomes. -/
theorem branch_ids {body : Key V → T V σ} (ih : ∀ k (s : σ) (n : N V σ) (S : St V) x,
      x ∈ (up (body k) s n S).1.ids → x ∈ n.ids ∨ S.next ≤ x)
    {l : List (Key V × σ × Option (N V σ))} {S T : St V} {i : Nat} (hS : i ≤ S.next) (hT : i ≤ T.next) {b : Key V × N V σ}
    (hb : b ∈ (mapS (keepStep body) (mapS (createStep body) l S).1 T).1) {x : Nat} (hx : x ∈ b.2.ids) :
    x ∈ l.flatMap keptIds ∨ i ≤ x := by
  obtain ⟨p, hp, T', hT', rfl⟩ := mapS_mem_next (keep_next body) hb
  obtain ⟨a, ha, S', hS', rfl⟩ := mapS_mem_next (create_next body) hp
  unfold keepStep createStep at hx
  cases ho : a.2.2 with
  | none =>
    rw [ho] at hx
    have := ((mk_spec (body a.1) a.2.1 S').range x hx).1
    exact .inr (by omega)
  | some c =>
    rw [ho] at hx
    rcases ih _ _ c T' x hx with h | h
    · exact .inl (List.mem_flatMap.mpr ⟨a, ha, by unfold keptIds; rw [ho]; exact h⟩)
    · exact .inr (by omega)

/-- What is on the page after a change was there or is new. -/
theorem up_fresh (t : T V σ) : ∀ (s : σ) (n : N V σ) (S : St V) (x : Nat), x ∈ (up t s n S).1.ids →
    x ∈ n.ids ∨ S.next ≤ x := by
  induction t with
  | nil => intro s n S x h; exact .inl h
  | seq a b iha ihb =>
    intro s n S x h; cases n <;> first | exact .inl h | skip
    rcases List.mem_append.mp h with h | h
    · exact (iha _ _ _ _ h).imp (List.mem_append_left _) id
    · exact (ihb _ _ _ _ h).imp (List.mem_append_right _) fun h => Nat.le_trans (up_next _ _ _ _) h
  | text f => intro s n S x h; cases n <;> exact .inl h
  | el first ns tag data dirs c ih =>
    intro s n S x h; cases n <;> first | exact .inl h | skip
    rw [up] at h
    split at h <;> rcases List.mem_cons.mp h with rfl | h
    · exact .inl List.mem_cons_self
    · exact (ih _ _ _ _ h).imp (List.mem_cons_of_mem _) id
    · exact .inl List.mem_cons_self
    · exact (ih _ _ _ _ h).imp (List.mem_cons_of_mem _) id
  | special t dirs => intro s n S x h; cases n <;> exact .inl h
  | block sel body ih =>
    intro s n S x h; cases n <;> first | exact .inl h | skip
    rename_i items
    have h : x ∈ (N.ofList (mapS (keepStep body) (mapS (createStep body) (plan (sel s) items.list).1 S).1
      (((plan (sel s) items.list).2.map (·.2)).foldl destroy
        (mapS (createStep body) (plan (sel s) items.list).1 S).2)).1).ids := h
    rw [ids_ofList] at h
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp h
    have hT : S.next ≤ (((plan (sel s) items.list).2.map (·.2)).foldl destroy
        (mapS (createStep body) (plan (sel s) items.list).1 S).2).next := by
      rw [destroys_next]; exact mapS_next (create_next body) _ _
    rcases branch_ids ih (Nat.le_refl _) hT hb hx with h | h
    · exact .inl (flat_list items ((plan_spec (sel s) items.list).2.2.mem_iff.mpr (List.mem_append_left _ h)))
    · exact .inr h
  | comp props pre effs c ih =>
    intro s n S x h; cases n <;> first | exact .inl h | skip
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl List.mem_cons_self
    · exact (ih _ _ _ _ h).imp (List.mem_cons_of_mem _) id

/-- **A place that stays**: its nodes `m` before the change become what `up` makes of them, and what goes away
    there is not anywhere else on the page. -/
theorem up_stays {t t' : T V σ} {s s' r r' : σ} (st : Stays t s s' t' r r') : ∀ {n : N V σ} {S : St V},
    Conf t s n → n.ids.Nodup → (∀ x ∈ n.ids, x < S.next) →
    ∃ m S1, n.Sub m ∧ Conf t' r m ∧ S.next ≤ S1.next ∧ (up t s' n S).1.Sub (up t' r' m S1).1 ∧
      ∀ x ∈ m.ids, x ∉ (up t' r' m S1).1.ids → x ∉ (up t s' n S).1.ids := by
  induction st with
  | here t s s' => intro n S hc _ _; exact ⟨n, S, .refl _, hc, Nat.le_refl _, .refl _, fun x _ h => h⟩
  | @left a b s s' _ _ _ _ ih =>
    intro n S hc hn hl; cases n <;> first | exact hc.elim | skip
    rename_i x y
    have hd := List.nodup_append.mp hn
    obtain ⟨m, S1, h1, h2, h3, h4, h5⟩ := ih (S := S) hc.1 hd.1 fun z hz => hl z (List.mem_append_left _ hz)
    refine ⟨m, S1, .left h1, h2, h3, .left h4, fun z hz hz' hz2 => ?_⟩
    rcases List.mem_append.mp hz2 with hz2 | hz2
    · exact h5 z hz hz' hz2
    · have hzx := sub_ids h1 hz
      rcases up_fresh b s' y _ z hz2 with h | h
      · exact hd.2.2 z hzx z h rfl
      · have := hl z (List.mem_append_left _ hzx); have := up_next a s' x S; omega
  | @right a b s s' _ _ _ _ ih =>
    intro n S hc hn hl; cases n <;> first | exact hc.elim | skip
    rename_i x y
    have hd := List.nodup_append.mp hn
    obtain ⟨m, S1, h1, h2, h3, h4, h5⟩ := ih (S := (up a s' x S).2) hc.2 hd.2.1
      fun z hz => Nat.lt_of_lt_of_le (hl z (List.mem_append_right _ hz)) (up_next _ _ _ _)
    refine ⟨m, S1, .right h1, h2, Nat.le_trans (up_next a s' x S) h3, .right h4, fun z hz hz' hz2 => ?_⟩
    rcases List.mem_append.mp hz2 with hz2 | hz2
    · have hzy := sub_ids h1 hz
      rcases up_fresh a s' x S z hz2 with h | h
      · exact hd.2.2 z h z hzy rfl
      · have := hl z (List.mem_append_right _ hzy); omega
    · exact h5 z hz hz' hz2
  | @el first ns tag data dirs c s s' t0 q q' _ ih =>
    intro n S hc hn hl; cases n <;> first | exact hc.elim | skip
    rename_i first' id ns' tag' d ds x
    have hd := List.nodup_cons.mp hn
    have key : ∀ (S' : St V), S'.next = S.next → ∀ (d' : EData V) (ds' : List (DSt σ)),
        (up (.el first ns tag data dirs c) s' (.el first' id ns' tag' d ds x) S).1 =
          .el first' id ns' tag' d' ds' (up c s' x S').1 →
        ∃ m S1, (N.el first' id ns' tag' d ds x).Sub m ∧ Conf t0 q m ∧ S.next ≤ S1.next ∧
          (up (.el first ns tag data dirs c) s' (.el first' id ns' tag' d ds x) S).1.Sub (up t0 q' m S1).1 ∧
          ∀ z ∈ m.ids, z ∉ (up t0 q' m S1).1.ids →
            z ∉ (up (.el first ns tag data dirs c) s' (.el first' id ns' tag' d ds x) S).1.ids := by
      intro S' hS d' ds' he
      obtain ⟨m, S1, h1, h2, h3, h4, h5⟩ := ih (S := S') hc.2.2.2.2.2 hd.2
        fun z hz => by rw [hS]; exact hl z (List.mem_cons_of_mem _ hz)
      rw [he]
      refine ⟨m, S1, .el h1, h2, by rw [← hS]; exact h3, .el h4, fun z hz hz' hz2 => ?_⟩
      rcases List.mem_cons.mp hz2 with rfl | hz2
      · exact hd.1 (sub_ids h1 hz)
      · exact h5 z hz hz' hz2
    by_cases hf : first' = true
    · exact key (upHost s' id .element ds S) rfl _ _ (by rw [up, ite_eq_left hf])
    · exact key S rfl _ _ (by rw [up, ite_eq_right hf])
  | @block sel body s s' k q q' _ _ _ hk hk' _ ih =>
    intro n S hc hn hl; cases n <;> first | exact hc.elim | skip
    obtain ⟨xs, rfl, hr⟩ := hc
    obtain ⟨c, h1, ⟨_, h2⟩, h3⟩ := rel_first (fun _ _ h => h.1) hr hk
    obtain ⟨l1, l2, hsplit⟩ := plan_split (xs := xs) hk' h1
    have hsub : (N.block (N.ofList xs)).Sub c := .block (sub_ofList h3 (.refl _))
    have hn' : (flat xs).Nodup := by rw [← ids_ofList]; exact hn
    have hkept : ((plan (sel s') xs).1.flatMap keptIds).Nodup :=
      (List.nodup_append.mp ((plan_spec (sel s') xs).2.2.nodup_iff.mp hn')).1
    obtain ⟨S1, S2, _, g2, g3⟩ := mapS_split (create_next body) (k, q', some c) l2 l1 S
    let U := ((plan (sel s') xs).2.map (·.2)).foldl destroy (mapS (createStep body) (plan (sel s') xs).1 S).2
    have hU : S.next ≤ U.next :=
      Nat.le_trans (mapS_next (create_next body) _ _) (Nat.le_of_eq (destroys_next _ _).symm)
    obtain ⟨U1, U2, g4, g5, g6⟩ := mapS_split (keep_next body) (k, q', c, false)
      (mapS (createStep body) l2 S2).1 (mapS (createStep body) l1 S).1 U
    have hup : (up (.block sel body) s' (.block (N.ofList xs)) S).1 =
        .block (N.ofList ((mapS (keepStep body) (mapS (createStep body) l1 S).1 U).1 ++
          (k, (up (body k) q' c U1).1) :: (mapS (keepStep body) (mapS (createStep body) l2 S2).1 U2).1)) := by
      rw [up_block]
      show N.block (N.ofList (mapS (keepStep body) (mapS (createStep body) (plan (sel s') xs).1 S).1 U).1) = _
      rw [hsplit, g3]
      exact congrArg (fun l => N.block (N.ofList l)) g6
    obtain ⟨m, S3, a1, a2, a3, a4, a5⟩ := ih (S := U1) h2 (sub_nodup hsub hn)
      fun z hz => Nat.lt_of_lt_of_le (hl z (sub_ids hsub hz)) (Nat.le_trans hU g4)
    rw [hup]
    refine ⟨m, S3, .trans hsub a1, a2, Nat.le_trans (Nat.le_trans hU g4) a3,
      .block (sub_ofList (List.mem_append_right _ List.mem_cons_self) a4), fun z hz hz' hz2 => ?_⟩
    have hzc := sub_ids a1 hz
    have hzS := hl z (sub_ids hsub hzc)
    rw [hsplit, List.flatMap_append, List.flatMap_cons] at hkept
    have hd1 := List.nodup_append.mp hkept
    have hd2 := List.nodup_append.mp hd1.2.1
    rw [N.ids, ids_ofList] at hz2
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hz2
    have hfresh := fun k s n S x => up_fresh (V := V) (body k) s n S x
    rcases List.mem_append.mp hb with hb | hb
    · rcases branch_ids hfresh (Nat.le_refl _) hU hb hzb with h | h
      · exact hd1.2.2 z h z (List.mem_append_left _ hzc) rfl
      · omega
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact a5 z hz hz' hzb
      · rcases branch_ids hfresh g2 (Nat.le_trans hU g5) hb hzb with h | h
        · exact hd2.2.2 z hzc z h rfl
        · omega
  | @comp props pre effs c s s' _ _ _ _ ih =>
    intro n S hc hn hl; cases n <;> first | exact hc.elim | skip
    have hd := List.nodup_cons.mp hn
    obtain ⟨m, S1, h1, h2, h3, h4, h5⟩ := ih (S := S) hc.2.2 hd.2 fun z hz => hl z (List.mem_cons_of_mem _ hz)
    refine ⟨m, S1, .comp h1, h2, h3, .comp h4, fun z hz hz' hz2 => ?_⟩
    rcases List.mem_cons.mp hz2 with rfl | hz2
    · exact hd.1 (sub_ids h1 hz)
    · exact h5 z hz hz' hz2

end SvelteRender.Pkg14ElementDirectives09
