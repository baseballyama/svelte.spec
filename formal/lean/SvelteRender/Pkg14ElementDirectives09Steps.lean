/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: what one operation does to the elements in
  the document and to the log.

  * `Conf t s n`: the nodes `n` are those of the template `t` in the scope `s`; `mk_conf`, `up_conf`.
  * `Tr L S L' S' ms ts`: a step from the nodes with the identities `L` to those with `L'`, which destroys
    the branches `ms`: what it does to the document and to the log. `up_tr`: this holds for the change of a
    page. Steps on disjoint nodes compose (`Tr.trans`, `Tr.frame`).
-/
import SvelteRender.Pkg14ElementDirectives09Order

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## Lists -/

/-- The lists have the same length and their members are related by `R`, one by one. -/
def Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

theorem Rel2.mem_right {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Rel2 R as bs →
    ∀ {b}, b ∈ bs → ∃ a ∈ as, R a b
  | [], [], _, b, h => by cases h
  | a :: as, b' :: bs, h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨a', ha, hr⟩ := h.2.mem_right hb
      exact ⟨a', List.mem_cons_of_mem _ ha, hr⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem Rel2.mem_left {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Rel2 R as bs →
    ∀ {a}, a ∈ as → ∃ b ∈ bs, R a b
  | [], [], _, b, h => by cases h
  | a' :: as, b :: bs, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨b', hb, hr⟩ := h.2.mem_left ha
      exact ⟨b', List.mem_cons_of_mem _ hb, hr⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem Rel2.imp {α β : Type} {R R' : α → β → Prop} : ∀ {as : List α} {bs : List β}, Rel2 R as bs →
    (∀ a b, b ∈ bs → R a b → R' a b) → Rel2 R' as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, hi => ⟨hi _ _ List.mem_cons_self h.1, h.2.imp fun a b hb => hi a b (List.mem_cons_of_mem _ hb)⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem mapS_mem {α β γ : Type} {f : α → γ → β × γ} : ∀ {as : List α} {S : γ} {b : β},
    b ∈ (mapS f as S).1 → ∃ a ∈ as, ∃ S', b = (f a S').1
  | [], _, _, h => by cases h
  | a :: as, S, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self, S, rfl⟩
    · obtain ⟨a', ha, S', hb⟩ := mapS_mem h
      exact ⟨a', List.mem_cons_of_mem _ ha, S', hb⟩

theorem mapS_rel {α α' β γ : Type} {f : α → γ → β × γ} {R : α' → α → Prop} {Q : α' → β → Prop} :
    ∀ {xs : List α'} {as : List α} {S : γ}, Rel2 R xs as → (∀ x a S, a ∈ as → R x a → Q x (f a S).1) →
      Rel2 Q xs (mapS f as S).1
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _, h, hf => ⟨hf _ _ _ List.mem_cons_self h.1,
      mapS_rel h.2 fun x a S ha => hf x a S (List.mem_cons_of_mem _ ha)⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

@[simp] theorem list_ofList : ∀ xs : List (Key V × N V σ), (N.ofList xs).list = xs
  | [] => rfl
  | (k, c) :: r => by simp [N.ofList, N.list, list_ofList r]

/-- The identities of the nodes of the branches. -/
def flat (xs : List (Key V × N V σ)) : List Nat := xs.flatMap (·.2.ids)

@[simp] theorem ids_ofList : ∀ xs : List (Key V × N V σ), (N.ofList xs).ids = flat xs
  | [] => rfl
  | (k, c) :: r => by simp [N.ofList, N.ids, flat, ids_ofList r]

theorem users_ofList : ∀ xs : List (Key V × N V σ), (N.ofList xs).users = xs.flatMap (·.2.users)
  | [] => rfl
  | (k, c) :: r => by simp [N.ofList, users_ofList r]

/-! ## Branches and conformance -/

/-- `m` is the content of a branch of a block, anywhere in the nodes. -/
def N.Branch : N V σ → N V σ → Prop
  | .nil, _ => False
  | .seq a b, m => a.Branch m ∨ b.Branch m
  | .text _, _ => False
  | .el _ _ _ _ _ _ c, m => c.Branch m
  | .special _ _ _, _ => False
  | .block items, m => items.Branch m
  | .item _ c r, m => m = c ∨ c.Branch m ∨ r.Branch m
  | .comp _ _ _ _ c, m => c.Branch m

theorem branch_ofList {xs : List (Key V × N V σ)} {m : N V σ} :
    (N.ofList xs).Branch m ↔ ∃ p ∈ xs, m = p.2 ∨ p.2.Branch m := by
  induction xs with
  | nil => simp [N.ofList, N.Branch]
  | cons p xs ih => simp [N.ofList, N.Branch, ih, or_assoc]

/-- The directives of an element are those of its template in the scope `s`: the value of an attachment
    expression is the current one, and an action has the value that it was called with. -/
def DConf (s : σ) (dirs : List (Dir σ)) (ds : List (DSt σ)) : Prop :=
  ds.map (·.dir) = dirs ∧ ∀ (i : Nat) (d : DSt σ), ds[i]? = some d →
    d.pos = i ∧ (d.dir.attach = true ∨ d.due = true → d.cur = d.dir.fn s)

/-- The nodes are those of the template in the scope `s` (sec-instantiatefragment). -/
def Conf : T V σ → σ → N V σ → Prop
  | .nil, _, .nil => True
  | .seq a b, s, .seq x y => Conf a s x ∧ Conf b s y
  | .text f, s, .text t => t = f s
  | .el first ns tag data dirs c, s, .el first' _ ns' tag' d ds x =>
    first' = first ∧ ns' = ns ∧ tag' = tag ∧ d = data s ∧ DConf s dirs ds ∧ Conf c s x
  | .special t dirs, s, .special _ t' ds => t' = t ∧ DConf s dirs ds
  | .block sel body, s, .block items => ∃ xs, items = N.ofList xs ∧
      Rel2 (fun (p : Key V × σ) (q : Key V × N V σ) => q.1 = p.1 ∧ Conf (body p.1) p.2 q.2) (sel s) xs
  | .comp props pre effs c, s, .comp _ pre' effs' _ x => pre' = pre ∧ effs' = effs ∧ Conf c (props s) x
  | _, _, _ => False

/-- No `user` effect is due. -/
def Calm : N V σ → Prop
  | .nil => True
  | .seq a b => Calm a ∧ Calm b
  | .text _ => True
  | .el _ _ _ _ _ ds c => (∀ d ∈ ds, d.due = false) ∧ Calm c
  | .special _ _ ds => ∀ d ∈ ds, d.due = false
  | .block items => Calm items
  | .item _ c r => Calm c ∧ Calm r
  | .comp _ _ _ due c => due = false ∧ Calm c

theorem calm_ofList {xs : List (Key V × N V σ)} : Calm (N.ofList xs) ↔ ∀ p ∈ xs, Calm p.2 := by
  induction xs with
  | nil => simp [N.ofList, Calm]
  | cons p xs ih => simp [N.ofList, Calm, ih]

theorem mkDirs_conf (s : σ) : ∀ (dirs : List (Dir σ)) (i : Nat), (mkDirs s i dirs).map (·.dir) = dirs ∧
    ∀ (j : Nat) (d : DSt σ), (mkDirs s i dirs)[j]? = some d → d.pos = i + j ∧ d.cur = d.dir.fn s
  | [], i => ⟨rfl, fun j d h => by simp [mkDirs] at h⟩
  | d :: ds, i => by
    obtain ⟨h1, h2⟩ := mkDirs_conf s ds (i + 1)
    refine ⟨by simp [mkDirs, h1], fun j d' h => ?_⟩
    cases j with
    | zero => simp only [mkDirs, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    | succ j =>
      simp only [mkDirs, List.getElem?_cons_succ] at h
      obtain ⟨h3, h4⟩ := h2 j d' h
      exact ⟨by omega, h4⟩

theorem mkDirs_dconf (s : σ) (dirs : List (Dir σ)) : DConf s dirs (mkDirs s 0 dirs) :=
  ⟨(mkDirs_conf s dirs 0).1, fun j d h =>
    ⟨by have := ((mkDirs_conf s dirs 0).2 j d h).1; omega, fun _ => ((mkDirs_conf s dirs 0).2 j d h).2⟩⟩

theorem rel2_refl {α : Type} : ∀ l : List α, Rel2 Eq l l
  | [] => trivial
  | _ :: l => ⟨rfl, rel2_refl l⟩

/-- An instantiated template has the nodes of the template. -/
theorem mk_conf (t : T V σ) : ∀ (s : σ) (S : St V), Conf t s (mk t s S).1 := by
  induction t with
  | nil => intro s S; trivial
  | seq a b iha ihb => intro s S; exact ⟨iha _ _, ihb _ _⟩
  | text f => intro s S; rfl
  | el first ns tag data dirs c ih => intro s S; exact ⟨rfl, rfl, rfl, rfl, mkDirs_dconf _ _, ih _ _⟩
  | special t dirs => intro s S; exact ⟨rfl, mkDirs_dconf _ _⟩
  | block sel body ih =>
    intro s S
    refine ⟨_, rfl, mapS_rel (rel2_refl _) fun x a S' _ h => ?_⟩
    subst h
    exact ⟨rfl, ih _ _ _⟩
  | comp props pre effs c ih => intro s S; exact ⟨rfl, rfl, ih _ _⟩

section up
variable [DecidableEq V]

theorem upDir_dir (s : σ) (d : DSt σ) : (upDir s d).dir = d.dir := by unfold upDir; split <;> rfl
theorem upDir_pos (s : σ) (d : DSt σ) : (upDir s d).pos = d.pos := by unfold upDir; split <;> rfl

theorem up_dconf {s0 s : σ} {dirs : List (Dir σ)} {ds : List (DSt σ)} (h : DConf s0 dirs ds)
    (hc : ∀ d ∈ ds, d.due = false) : DConf s dirs (ds.map (upDir s)) := by
  refine ⟨by rw [List.map_map, ← h.1]; exact List.map_congr_left fun d _ => upDir_dir s d, fun i d hd => ?_⟩
  rw [List.getElem?_map] at hd
  cases hi : ds[i]? with
  | none => rw [hi] at hd; cases hd
  | some d0 =>
    rw [hi] at hd; cases hd
    refine ⟨(upDir_pos s d0).trans (h.2 i d0 hi).1, fun hk => ?_⟩
    rw [upDir_dir] at hk ⊢
    have hd0 := hc d0 (List.mem_of_getElem? hi)
    unfold upDir at hk ⊢
    split at hk
    · rename_i hx; rw [ite_eq_left hx]
    · rename_i hx
      rw [ite_eq_right hx]
      rcases hk with hk | hk
      · exact Classical.byContradiction fun hne => hx ⟨hk, fun h => hne h.symm⟩
      · rw [hd0] at hk; cases hk

theorem takeKey_mem {k : Key V} : ∀ {xs : List (Key V × N V σ)} {c : N V σ} {r : List (Key V × N V σ)},
    takeKey k xs = some (c, r) → (k, c) ∈ xs ∧ (∀ p ∈ r, p ∈ xs) ∧ (flat xs).Perm (c.ids ++ flat r)
  | [], _, _, h => by cases h
  | (k', c') :: xs, c, r, h => by
    unfold takeKey at h
    split at h
    · rename_i hk
      cases h
      exact ⟨by rw [hk]; exact List.mem_cons_self, fun p hp => List.mem_cons_of_mem _ hp, by simp [flat]⟩
    · cases ht : takeKey k xs with
      | none => rw [ht] at h; cases h
      | some q =>
        obtain ⟨c1, r1⟩ := q
        rw [ht] at h
        cases h
        obtain ⟨h1, h2, h3⟩ := takeKey_mem ht
        refine ⟨List.mem_cons_of_mem _ h1, fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 p hp)
        · show (c'.ids ++ flat xs).Perm (c1.ids ++ (c'.ids ++ flat r1))
          refine (h3.append_left _).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _

/-- What a branch of the plan keeps, if it keeps something. -/
def keptIds (p : Key V × σ × Option (N V σ)) : List Nat := match p.2.2 with
  | some c => c.ids
  | none => []

theorem plan_spec : ∀ (ks : List (Key V × σ)) (xs : List (Key V × N V σ)),
    Rel2 (fun p q => q.1 = p.1 ∧ q.2.1 = p.2 ∧ ∀ c, q.2.2 = some c → (p.1, c) ∈ xs) ks (plan ks xs).1 ∧
    (∀ p ∈ (plan ks xs).2, p ∈ xs) ∧
    (flat xs).Perm ((plan ks xs).1.flatMap keptIds ++ flat (plan ks xs).2)
  | [], xs => ⟨trivial, fun _ h => h, .refl _⟩
  | (k, s) :: ks, xs => by
    unfold plan
    cases ht : takeKey k xs with
    | none =>
      obtain ⟨h1, h2, h3⟩ := plan_spec ks xs
      exact ⟨⟨⟨rfl, rfl, fun _ h => by cases h⟩, h1⟩, h2, h3⟩
    | some q =>
      obtain ⟨c, r⟩ := q
      obtain ⟨h1, h2, h3⟩ := takeKey_mem ht
      obtain ⟨g1, g2, g3⟩ := plan_spec ks r
      refine ⟨⟨⟨rfl, rfl, fun _ h => by cases h; exact h1⟩, g1.imp fun a b _ h => ⟨h.1, h.2.1, fun c hc => h2 _ (h.2.2 c hc)⟩⟩,
        fun p hp => h2 p (g2 p hp), ?_⟩
      show (flat xs).Perm ((c.ids ++ (plan ks r).1.flatMap keptIds) ++ flat (plan ks r).2)
      rw [List.append_assoc]
      exact h3.trans (g3.append_left _)

/-- The first pass of a block: new branches are created. -/
def createStep (body : Key V → T V σ) (p : Key V × σ × Option (N V σ)) (S : St V) :
    (Key V × σ × N V σ × Bool) × St V :=
  match p.2.2 with
  | some c => ((p.1, p.2.1, c, false), S)
  | none =>
    let r := mk (body p.1) p.2.1 S
    ((p.1, p.2.1, r.1, true), insert r.1 r.2)

/-- The last pass of a block: the effects inside the branches that stay run. -/
def keepStep (body : Key V → T V σ) (p : Key V × σ × N V σ × Bool) (S : St V) : (Key V × N V σ) × St V :=
  if p.2.2.2 then ((p.1, p.2.2.1), S)
  else
    let r := up (body p.1) p.2.1 p.2.2.1 S
    ((p.1, r.1), r.2)

theorem up_block (sel : σ → List (Key V × σ)) (body : Key V → T V σ) (s : σ) (xs : List (Key V × N V σ))
    (S : St V) : up (.block sel body) s (.block (N.ofList xs)) S =
      let pl := plan (sel s) xs
      let r1 := mapS (createStep body) pl.1 S
      let r3 := mapS (keepStep body) r1.1 ((pl.2.map (·.2)).foldl destroy r1.2)
      (.block (N.ofList r3.1), r3.2) := by
  rw [up, list_ofList]
  rfl

/-- The branches that a block has created or kept before the last pass. -/
theorem create_rel {body : Key V → T V σ} {s : σ} {sel : σ → List (Key V × σ)}
    {xs : List (Key V × N V σ)} {S : St V} :
    Rel2 (fun p q => q.1 = p.1 ∧ q.2.1 = p.2 ∧ ((q.2.2.2 = false ∧ (p.1, q.2.2.1) ∈ xs) ∨
        (q.2.2.2 = true ∧ ∃ S', q.2.2.1 = (mk (body p.1) p.2 S').1))) (sel s)
      (mapS (createStep body) (plan (sel s) xs).1 S).1 := by
  refine mapS_rel (plan_spec (sel s) xs).1 fun p q S' _ h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  unfold createStep
  cases hq : q.2.2 with
  | none => exact ⟨h1, h2, .inr ⟨rfl, S', by rw [h1, h2]⟩⟩
  | some c => exact ⟨h1, h2, .inl ⟨rfl, h3 c hq⟩⟩

/-- **After a change the nodes are those of the template in the new scope.** -/
theorem up_conf (t : T V σ) : ∀ (s0 s : σ) (n : N V σ) (S : St V), Conf t s0 n → Calm n →
    Conf t s (up t s n S).1 := by
  induction t with
  | nil => intro s0 s n S h _; cases n <;> first | exact h.elim | trivial
  | seq a b iha ihb =>
    intro s0 s n S h hc
    cases n <;> first | exact h.elim | skip
    exact ⟨iha _ _ _ _ h.1 hc.1, ihb _ _ _ _ h.2 hc.2⟩
  | text f => intro s0 s n S h _; cases n <;> first | exact h.elim | rfl
  | el first ns tag data dirs c ih =>
    intro s0 s n S h hc
    cases n <;> first | exact h.elim | skip
    obtain ⟨rfl, rfl, rfl, rfl, h5, h6⟩ := h
    rw [up]
    split <;> exact ⟨rfl, rfl, rfl, rfl, up_dconf h5 hc.1, ih _ _ _ _ h6 hc.2⟩
  | special t dirs =>
    intro s0 s n S h hc
    cases n <;> first | exact h.elim | skip
    exact ⟨h.1, up_dconf h.2 hc⟩
  | block sel body ih =>
    intro s0 s n S h hc
    cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, hr⟩ := h
    rw [up_block]
    refine ⟨_, rfl, mapS_rel create_rel fun p q S' _ h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h
    unfold keepStep
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, S0, h4⟩
    · rw [h3]
      obtain ⟨p0, _, h5, h6⟩ := hr.mem_right h4
      have h5 : p.1 = p0.1 := h5
      have h6 : Conf (body p0.1) p0.2 q.2.2.1 := h6
      rw [← h5] at h6
      refine ⟨h1, ?_⟩
      show Conf (body p.1) p.2 (up (body q.1) q.2.1 q.2.2.1 S').1
      rw [h1, h2]
      exact ih _ _ _ _ _ h6 (calm_ofList.mp hc _ h4)
    · rw [h3]
      refine ⟨h1, ?_⟩
      show Conf (body p.1) p.2 q.2.2.1
      rw [h4]
      exact mk_conf _ _ _
  | comp props pre effs c ih =>
    intro s0 s n S h hc
    cases n <;> first | exact h.elim | skip
    exact ⟨h.1, h.2.1, ih _ _ _ _ h.2.2 hc.2⟩

end up

/-! ## Instantiation -/

/-- The `$effect.pre` callbacks of the components, in the order in which they run. -/
def N.pres : N V σ → List (Nat × String)
  | .nil => []
  | .seq a b => a.pres ++ b.pres
  | .text _ => []
  | .el _ _ _ _ _ _ c => c.pres
  | .special _ _ _ => []
  | .block items => items.pres
  | .item _ c r => c.pres ++ r.pres
  | .comp id pre _ _ c => pre.map (id, ·) ++ c.pres

/-- The line of a `$effect.pre` callback. -/
def preEntry (p : Nat × String) : Entry V := ⟨.pre p.1 p.2, false, none⟩

theorem pres_ofList : ∀ xs : List (Key V × N V σ), (N.ofList xs).pres = xs.flatMap (·.2.pres)
  | [] => rfl
  | (k, c) :: r => by simp [N.ofList, N.pres, pres_ofList r]

/-- What instantiating a template does: identities from the counter, no change of the document, and the
    `$effect.pre` callbacks in the log. -/
structure Mk (ids : List Nat) (pres : List (Nat × String)) (S S' : St V) : Prop where
  next : S.next ≤ S'.next
  nodup : ids.Nodup
  range : ∀ x ∈ ids, S.next ≤ x ∧ x < S'.next
  live : S'.live = S.live
  created : S'.created = S.created
  log : S'.log = S.log ++ pres.map preEntry

theorem Mk.trans {i1 i2 : List Nat} {p1 p2 : List (Nat × String)} {S1 S2 S3 : St V} (h1 : Mk i1 p1 S1 S2)
    (h2 : Mk i2 p2 S2 S3) : Mk (i1 ++ i2) (p1 ++ p2) S1 S3 where
  next := Nat.le_trans h1.next h2.next
  nodup := List.nodup_append.mpr ⟨h1.nodup, h2.nodup, fun a ha b hb h => by
    have := h1.range a ha; have := h2.range b hb; omega⟩
  range x hx := by
    have := h1.next; have := h2.next
    rcases List.mem_append.mp hx with hx | hx
    · have := h1.range x hx; omega
    · have := h2.range x hx; omega
  live := h2.live.trans h1.live
  created := h2.created.trans h1.created
  log := by rw [h2.log, h1.log, List.map_append, List.append_assoc]

theorem Mk.refl (S : St V) : Mk [] [] S S :=
  ⟨Nat.le_refl _, .nil, (fun _ h => by cases h), rfl, rfl, by simp⟩

/-- A new identity, with callbacks that run. -/
theorem Mk.one (S : St V) (ls : List String) : Mk [S.next] (ls.map (S.next, ·)) S
    { S with next := S.next + 1, log := S.log ++ ls.map (fun l => ⟨.pre S.next l, false, none⟩) } := by
  refine ⟨Nat.le_succ _, by simp, fun x hx => ?_, rfl, rfl, ?_⟩
  · rw [List.mem_singleton.mp hx]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  · show _ = S.log ++ (ls.map _).map preEntry
    rw [List.map_map]; rfl

/-- A new identity. -/
theorem Mk.new (S : St V) : Mk [S.next] [] S { S with next := S.next + 1 } := by
  refine ⟨Nat.le_succ _, by simp, fun x hx => ?_, rfl, rfl, by simp⟩
  rw [List.mem_singleton.mp hx]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩

/-- A block instantiates its branches in order. -/
def mkStep (body : Key V → T V σ) (p : Key V × σ) (S : St V) : (Key V × N V σ) × St V :=
  let r := mk (body p.1) p.2 S
  ((p.1, r.1), r.2)

theorem mk_spec (t : T V σ) : ∀ (s : σ) (S : St V), Mk (mk t s S).1.ids (mk t s S).1.pres S (mk t s S).2 := by
  induction t with
  | nil => intro s S; exact .refl S
  | seq a b iha ihb => intro s S; exact (iha _ _).trans (ihb _ _)
  | text f => intro s S; exact .refl S
  | el first ns tag data dirs c ih =>
    intro s S
    exact (Mk.new S).trans (ih s _)
  | special t dirs =>
    intro s S
    exact Mk.new S
  | block sel body ih =>
    intro s S
    show Mk (N.ofList (mapS (mkStep body) (sel s) S).1).ids (N.ofList (mapS (mkStep body) (sel s) S).1).pres S
      (mapS (mkStep body) (sel s) S).2
    rw [ids_ofList, pres_ofList]
    generalize sel s = ks
    induction ks generalizing S with
    | nil => exact .refl S
    | cons p ks ihk => exact (ih p.1 p.2 S).trans (ihk _)
  | comp props pre effs c ih => intro s S; exact (Mk.one S pre).trans (ih _ _)

/-! ## Steps -/

/-- The nodes `L` are in the document (or mounted), and the counter is above every identity. -/
structure Good (L : List Nat) (S : St V) : Prop where
  nodup : L.Nodup
  live : ∀ x ∈ L, x ∈ S.live
  bound : ∀ x ∈ S.live, x < S.next

/-- A teardown of something that has been removed. -/
def isGone (e : Entry V) : Bool := match e.ev with
  | .tear _ => !e.live
  | _ => false

/-- The teardowns of a destroyed branch: those of its effects that have run, in tree order, when the branch is
    not in the document any more. -/
def goneOf (m : N V σ) : List (Entry V) := (m.users.filter (!·.due)).map (fun u => ⟨.tear u, false, none⟩)

/-- What a step adds to the log besides the teardowns of what it removes: callbacks of `$effect.pre`, and
    cleanups of attachments of the hosts `ts`, which are in the document, because of a new value of the
    attachment expression. -/
def Other (ts : List Nat) (e : Entry V) : Prop :=
  isGone e = true ∨ (∃ id l, e.ev = .pre id l) ∨ ∃ u, e = ⟨.tear u, true, none⟩ ∧ u.kind = .attach ∧ u.id ∈ ts

/-- **A step** from the nodes `L` to the nodes `L'`, which destroys the branches `ms`. -/
structure Tr (L : List Nat) (S : St V) (L' : List Nat) (S' : St V) (ms : List (N V σ)) (ts : List Nat) : Prop where
  next : S.next ≤ S'.next
  nodup : L'.Nodup
  bound : ∀ x ∈ L', x < S'.next
  fresh : ∀ x ∈ L', x ∈ L ∨ S.next ≤ x
  live : ∀ x, x ∈ S'.live ↔ x ∈ L' ∨ (x ∈ S.live ∧ x ∉ L)
  dead : ∀ m ∈ ms, ∀ x ∈ m.ids, x ∉ L' ∧ x < S'.next ∧ (x ∈ L ∨ S.next ≤ x)
  once : (ms.flatMap (·.ids)).Nodup
  gone : ∀ x ∈ L, x ∈ L' ∨ ∃ m ∈ ms, x ∈ m.ids
  hosts : ∀ x ∈ ts, x ∈ L'
  log : ∃ evs, S'.log = S.log ++ evs ∧ evs.filter isGone = ms.flatMap goneOf ∧ ∀ e ∈ evs, Other ts e

variable {L L' L'' : List Nat} {S S' S'' : St V} {ms ms' : List (N V σ)} {ts ts' : List Nat}

theorem Tr.good (h : Tr L S L' S' ms ts) (g : Good L S) : Good L' S' :=
  ⟨h.nodup, fun x hx => (h.live x).mpr (.inl hx), fun x hx => ((h.live x).mp hx).elim (h.bound x)
    fun hx => Nat.lt_of_lt_of_le (g.bound x hx.1) h.next⟩

theorem Tr.refl (g : Good L S) : Tr L S L S ([] : List (N V σ)) [] where
  next := Nat.le_refl _
  nodup := g.nodup
  bound x hx := g.bound x (g.live x hx)
  fresh x hx := .inl hx
  live x := ⟨fun h => if hx : x ∈ L then .inl hx else .inr ⟨h, hx⟩, fun h => h.elim (g.live x) (·.1)⟩
  dead m hm := by cases hm
  once := .nil
  gone x hx := .inl hx
  hosts x hx := by cases hx
  log := ⟨[], by simp, rfl, fun e he => by cases he⟩

theorem Other.mono {ts ts' : List Nat} (hs : ∀ x ∈ ts, x ∈ ts') {e : Entry V} (h : Other ts e) : Other ts' e :=
  h.imp id (.imp id fun ⟨u, h1, h2, h3⟩ => ⟨u, h1, h2, hs _ h3⟩)

theorem Tr.trans (h : Tr L S L' S' ms ts) (h' : Tr L' S' L'' S'' ms' ts') (g : Good L S)
    (hts : ∀ x ∈ ts, x ∈ L'') : Tr L S L'' S'' (ms ++ ms') (ts ++ ts') where
  next := Nat.le_trans h.next h'.next
  nodup := h'.nodup
  bound := h'.bound
  fresh x hx := by
    have := h.next
    rcases h'.fresh x hx with hx | hx
    · exact h.fresh x hx
    · exact .inr (by omega)
  live x := by
    rw [h'.live, h.live]
    constructor
    · rintro (hx | ⟨hx | hx, hn⟩)
      · exact .inl hx
      · exact absurd hx hn
      · exact .inr hx
    · rintro (hx | hx)
      · exact .inl hx
      · refine .inr ⟨.inr hx, fun hx' => ?_⟩
        rcases h.fresh x hx' with hx' | hx'
        · exact hx.2 hx'
        · have := g.bound x hx.1; omega
  dead m hm x hx := by
    have := h.next; have := h'.next
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h1, h2, h3⟩ := h.dead m hm x hx
      refine ⟨fun hx' => ?_, by omega, h3⟩
      rcases h'.fresh x hx' with hx' | hx'
      · exact h1 hx'
      · omega
    · obtain ⟨h1, h2, h3⟩ := h'.dead m hm x hx
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · exact h.fresh x h3
      · exact .inr (by omega)
  once := by
    rw [List.flatMap_append, List.nodup_append]
    refine ⟨h.once, h'.once, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨m, hm, hx⟩ := List.mem_flatMap.mp ha
    obtain ⟨m', hm', hx'⟩ := List.mem_flatMap.mp hb
    obtain ⟨h1, h2, _⟩ := h.dead m hm a hx
    rcases (h'.dead m' hm' a hx').2.2 with h3 | h3
    · exact h1 h3
    · omega
  gone x hx := by
    rcases h.gone x hx with hx | ⟨m, hm, hx⟩
    · rcases h'.gone x hx with hx | ⟨m, hm, hx⟩
      · exact .inl hx
      · exact .inr ⟨m, List.mem_append_right _ hm, hx⟩
    · exact .inr ⟨m, List.mem_append_left _ hm, hx⟩
  hosts x hx := (List.mem_append.mp hx).elim (hts x) (h'.hosts x)
  log := by
    obtain ⟨e1, h1, h2, h3⟩ := h.log
    obtain ⟨e2, h4, h5, h6⟩ := h'.log
    refine ⟨e1 ++ e2, by rw [h4, h1, List.append_assoc], by rw [List.filter_append, h2, h5, List.flatMap_append], ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (h3 e he).mono fun x hx => List.mem_append_left _ hx
    · exact (h6 e he).mono fun x hx => List.mem_append_right _ hx

theorem Tr.congr (h : Tr L S L' S' ms ts) {K K' : List Nat} (p : L.Perm K) (p' : L'.Perm K') :
    Tr K S K' S' ms ts where
  next := h.next
  nodup := p'.nodup_iff.mp h.nodup
  bound x hx := h.bound x (p'.mem_iff.mpr hx)
  fresh x hx := (h.fresh x (p'.mem_iff.mpr hx)).imp p.mem_iff.mp id
  live x := by rw [h.live, p'.mem_iff, p.mem_iff]
  dead m hm x hx := by rw [← p'.mem_iff, ← p.mem_iff]; exact h.dead m hm x hx
  once := h.once
  gone x hx := (h.gone x (p.mem_iff.mpr hx)).imp p'.mem_iff.mp id
  hosts x hx := p'.mem_iff.mp (h.hosts x hx)
  log := h.log

/-- A step does nothing to the nodes `K` beside those that it is about. -/
theorem Tr.frame (h : Tr L S L' S' ms ts) {K : List Nat} (g : Good (K ++ L) S) :
    Tr (K ++ L) S (K ++ L') S' ms ts := by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp g.nodup
  have hK : ∀ x ∈ K, x < S.next ∧ x ∉ L := fun x hx =>
    ⟨g.bound x (g.live x (List.mem_append_left _ hx)), fun hx' => n3 x hx x hx' rfl⟩
  have hK' : ∀ x ∈ K, x ∉ L' := fun x hx hx' => by
    rcases h.fresh x hx' with h1 | h1
    · exact (hK x hx).2 h1
    · have := (hK x hx).1; omega
  have := h.next
  refine ⟨h.next, List.nodup_append.mpr ⟨n1, h.nodup, fun a ha b hb hab => hK' a ha (hab ▸ hb)⟩, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_, fun m hm x hx => ?_, h.once, fun x hx => ?_, fun x hx => List.mem_append_right _ (h.hosts x hx), h.log⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have := (hK x hx).1; omega
    · exact h.bound x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    · exact (h.fresh x hx).imp (List.mem_append_right _) id
  · rw [h.live]
    simp only [List.mem_append, not_or]
    constructor
    · rintro (hx | ⟨h1, h2⟩)
      · exact .inl (.inr hx)
      · by_cases hx : x ∈ K
        · exact .inl (.inl hx)
        · exact .inr ⟨h1, hx, h2⟩
    · rintro ((hx | hx) | ⟨h1, _, h2⟩)
      · exact .inr ⟨g.live x (List.mem_append_left _ hx), (hK x hx).2⟩
      · exact .inl hx
      · exact .inr ⟨h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := h.dead m hm x hx
    refine ⟨fun hx' => ?_, h2, h3.imp (List.mem_append_right _) id⟩
    rcases List.mem_append.mp hx' with hx' | hx'
    · rcases h3 with h3 | h3
      · exact (hK x hx').2 h3
      · have := (hK x hx').1; omega
    · exact h1 hx'
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    · exact (h.gone x hx).imp (List.mem_append_right _) id

theorem Good.right {K : List Nat} (g : Good (K ++ L) S) : Good L S :=
  ⟨(List.nodup_append.mp g.nodup).2.1, fun x hx => g.live x (List.mem_append_right _ hx), g.bound⟩

theorem Good.perm {K : List Nat} (g : Good L S) (p : L.Perm K) : Good K S :=
  ⟨p.nodup_iff.mp g.nodup, fun x hx => g.live x (p.mem_iff.mpr hx), g.bound⟩

theorem Good.left {K : List Nat} (g : Good (L ++ K) S) : Good L S := (g.perm List.perm_append_comm).right

/-- Two steps, on nodes side by side. -/
theorem Tr.both {A A' B B' : List Nat} (g : Good (A ++ B) S) (h : Tr A S A' S' ms ts)
    (h' : Good B S' → Tr B S' B' S'' ms' ts') : Tr (A ++ B) S (A' ++ B') S'' (ms ++ ms') (ts ++ ts') := by
  have h1 := (h.frame (g.perm List.perm_append_comm)).congr (K := A ++ B) (K' := A' ++ B)
    List.perm_append_comm List.perm_append_comm
  have g1 := h1.good g
  exact h1.trans ((h' g1.right).frame g1) g fun x hx => List.mem_append_left _ (h.hosts x hx)

/-- The same with the second part first. -/
theorem Tr.both' {A A' B B' : List Nat} (g : Good (A ++ B) S) (h : Tr B S B' S' ms ts)
    (h' : Good A S' → Tr A S' A' S'' ms' ts') : Tr (A ++ B) S (A' ++ B') S'' (ms ++ ms') (ts ++ ts') :=
  (Tr.both (g.perm List.perm_append_comm) h h').congr List.perm_append_comm List.perm_append_comm

theorem create_tr (t : T V σ) (s : σ) (S : St V) :
    Tr [] S (mk t s S).1.ids (insert (mk t s S).1 (mk t s S).2) ([] : List (N V σ)) [] := by
  have h := mk_spec t s S
  refine ⟨h.next, h.nodup, fun x hx => (h.range x hx).2, fun x hx => .inr (h.range x hx).1, fun x => ?_,
    fun m hm => (by cases hm), .nil, fun x hx => (by cases hx), fun x hx => (by cases hx),
    (mk t s S).1.pres.map preEntry, h.log, ?_, fun e he => ?_⟩
  · show x ∈ _ ++ (mk t s S).2.live ↔ _
    rw [h.live, List.mem_append]; simp
  · exact List.filter_eq_nil_iff.mpr fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; simp [preEntry, isGone]
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    exact .inr (.inl ⟨_, _, rfl⟩)

theorem destroy_log (S : St V) (m : N V σ) : (destroy S m).log = S.log ++ goneOf m := by
  unfold destroy goneOf
  rw [eff_tears]
  refine congrArg (S.log ++ ·) (List.map_congr_left fun u hu => ?_)
  have hu := user_mem (List.mem_filter.mp hu).1
  rw [Entry.mk.injEq]
  refine ⟨rfl, ?_, rfl⟩
  rw [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_filter]
  simp [hu]

theorem goneOf_gone (m : N V σ) : ∀ e ∈ goneOf m, isGone e = true := by
  intro e he
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem destroy_tr (m : N V σ) (g : Good m.ids S) : Tr m.ids S [] (destroy S m) [m] [] := by
  refine ⟨Nat.le_refl _, .nil, fun x hx => (by cases hx), fun x hx => (by cases hx), fun x => ?_, fun m' hm x hx => ?_,
    by simpa using g.nodup, fun x hx => .inr ⟨m, List.mem_singleton_self m, hx⟩, fun x hx => (by cases hx),
    goneOf m, destroy_log S m, ?_, fun e he => .inl (goneOf_gone m e he)⟩
  · simp [destroy]
  · rw [List.mem_singleton.mp hm] at hx
    exact ⟨by simp, g.bound x (g.live x hx), .inl hx⟩
  · rw [List.filter_eq_self.mpr (goneOf_gone m)]; simp

theorem destroys_tr : ∀ (xs : List (Key V × N V σ)) (S : St V), Good (flat xs) S →
    Tr (flat xs) S [] ((xs.map (·.2)).foldl destroy S) (xs.map (·.2)) []
  | [], _, g => Tr.refl g
  | p :: xs, _, g => Tr.both (A := p.2.ids) (B := flat xs) (B' := []) (ts := []) (ms := [p.2]) g
      (destroy_tr p.2 g.left) (destroys_tr xs _)

theorem mapS_tr {α β : Type} (f : α → St V → β × St V) (I : α → List Nat) (O : β → List Nat)
    (P : N V σ → Prop) (Q : Nat → Prop) (R : List (N V σ) → Prop) (h0 : R []) (hR : ∀ {a b}, R a → R b → R (a ++ b)) :
    ∀ (as : List α) (S : St V),
      (∀ a ∈ as, ∀ S, Good (I a) S → ∃ ms ts, Tr (I a) S (O (f a S).1) (f a S).2 ms ts ∧ (∀ m ∈ ms, P m) ∧
        (∀ x ∈ ts, Q x) ∧ R ms) →
      Good (as.flatMap I) S →
      ∃ ms ts, Tr (as.flatMap I) S ((mapS f as S).1.flatMap O) (mapS f as S).2 ms ts ∧ (∀ m ∈ ms, P m) ∧
        (∀ x ∈ ts, Q x) ∧ R ms
  | [], S, _, g => ⟨[], [], Tr.refl g, (fun m hm => by cases hm), (fun m hm => by cases hm), h0⟩
  | a :: as, S, hf, g => by
    obtain ⟨ms, ts, h1, h2, h2', r1⟩ := hf a List.mem_cons_self S g.left
    have g' : Good (as.flatMap I) (f a S).2 := by
      have := (h1.frame (g.perm List.perm_append_comm)).good (g.perm List.perm_append_comm)
      exact this.left
    obtain ⟨ms', ts', h3, h4, h4', r2⟩ := mapS_tr f I O P Q R h0 hR as (f a S).2 (fun a ha => hf a (List.mem_cons_of_mem _ ha)) g'
    exact ⟨ms ++ ms', ts ++ ts', Tr.both g h1 fun _ => h3,
      fun m hm => (List.mem_append.mp hm).elim (h2 m) (h4 m), (fun m hm => (List.mem_append.mp hm).elim (h2' m) (h4' m)), hR r1 r2⟩

theorem upHost_tr (s : σ) (id : Nat) (h : Host) (ds : List (DSt σ)) (g : Good [id] S) :
    Tr [id] S [id] (upHost s id h ds S) ([] : List (N V σ)) [id] := by
  have r := Tr.refl (σ := σ) g
  have hl : S.live.contains id = true := by simpa using g.live id List.mem_cons_self
  have he : ∀ e ∈ upTears (V := V) s id h S.live ds, ∃ u, e = ⟨.tear u, true, none⟩ ∧ u.kind = .attach ∧ u.id = id := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    refine ⟨u, by rw [dirs_id hu, hl], ?_, dirs_id hu⟩
    obtain ⟨d, hd, hu⟩ := List.mem_filterMap.mp hu
    have hd := (List.mem_filter.mp hd).2
    simp only [Bool.and_eq_true] at hd
    unfold DSt.user at hu
    rw [hd.1.1] at hu
    cases hc : d.cur with
    | none => rw [hc] at hu; cases hu
    | some l => rw [hc] at hu; cases hu; rfl
  refine ⟨r.next, r.nodup, r.bound, r.fresh, r.live, r.dead, r.once, r.gone, fun x hx => hx, _, rfl, ?_, fun e h => ?_⟩
  · exact List.filter_eq_nil_iff.mpr fun e h => by obtain ⟨u, rfl, _⟩ := he e h; simp [isGone]
  · obtain ⟨u, h1, h2, h3⟩ := he e h
    exact .inr (.inr ⟨u, h1, h2, List.mem_singleton.mpr h3⟩)

/-- The nodes `m` are a part of the nodes. -/
inductive N.Sub : N V σ → N V σ → Prop
  | refl (n : N V σ) : N.Sub n n
  | left {a b m : N V σ} (h : a.Sub m) : N.Sub (.seq a b) m
  | right {a b m : N V σ} (h : b.Sub m) : N.Sub (.seq a b) m
  | el {first : Bool} {id : Nat} {ns : Ns} {tag : String} {d : EData V} {ds : List (DSt σ)} {c m : N V σ}
      (h : c.Sub m) : N.Sub (.el first id ns tag d ds c) m
  | block {items m : N V σ} (h : items.Sub m) : N.Sub (.block items) m
  | item {k : Key V} {c r m : N V σ} (h : c.Sub m) : N.Sub (.item k c r) m
  | rest {k : Key V} {c r m : N V σ} (h : r.Sub m) : N.Sub (.item k c r) m
  | comp {id : Nat} {pre effs : List String} {due : Bool} {c m : N V σ} (h : c.Sub m) :
      N.Sub (.comp id pre effs due c) m

theorem sub_ofList {m : N V σ} : ∀ {xs : List (Key V × N V σ)} {k : Key V} {c : N V σ}, (k, c) ∈ xs →
    c.Sub m → (N.ofList xs).Sub m
  | [], _, _, h, _ => by cases h
  | (k', c') :: xs, k, c, h, hs => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact .item hs
    · exact .rest (sub_ofList h hs)

theorem N.Sub.trans {a b c : N V σ} (h : a.Sub b) (h' : b.Sub c) : a.Sub c := by
  induction h with
  | refl => exact h'
  | left _ ih => exact .left (ih h')
  | right _ ih => exact .right (ih h')
  | el _ ih => exact .el (ih h')
  | block _ ih => exact .block (ih h')
  | item _ ih => exact .item (ih h')
  | rest _ ih => exact .rest (ih h')
  | comp _ ih => exact .comp (ih h')

/-- The nodes in a part of the nodes have their effects in the same order. -/
theorem sub_users {n m : N V σ} (h : n.Sub m) : m.users.Sublist n.users := by
  induction h with
  | refl => exact .refl _
  | left _ ih => rw [users_seq]; exact ih.trans (List.sublist_append_left _ _)
  | right _ ih => rw [users_seq]; exact ih.trans (List.sublist_append_right _ _)
  | el _ ih =>
    rw [users_el]
    split
    · exact ih.trans (List.sublist_append_right _ _)
    · exact ih.trans (List.sublist_append_left _ _)
  | block _ ih => rw [users_block]; exact ih
  | item _ ih => rw [users_item]; exact ih.trans (List.sublist_append_left _ _)
  | rest _ ih => rw [users_item]; exact ih.trans (List.sublist_append_right _ _)
  | comp _ ih => rw [users_comp]; exact ih.trans (List.sublist_append_left _ _)

/-- `g` are branches of one block of the nodes `n`, in their order in the document. -/
def N.OfBlock (n : N V σ) (g : List (N V σ)) : Prop :=
  ∃ items, n.Sub (.block items) ∧ g.Sublist (items.list.map (·.2))

/-- The branches `ms` are, in order, those that one block after the other removes. -/
def N.Groups (n : N V σ) (ms : List (N V σ)) : Prop := ∃ gs : List (List (N V σ)), ms = gs.flatten ∧ ∀ g ∈ gs, n.OfBlock g

theorem N.Groups.nil (n : N V σ) : n.Groups [] := ⟨[], rfl, fun _ h => by cases h⟩

theorem N.Groups.append {n : N V σ} {a b : List (N V σ)} (ha : n.Groups a) (hb : n.Groups b) : n.Groups (a ++ b) := by
  obtain ⟨x, rfl, hx⟩ := ha
  obtain ⟨y, rfl, hy⟩ := hb
  exact ⟨x ++ y, List.flatten_append.symm, fun g hg => (List.mem_append.mp hg).elim (hx g) (hy g)⟩

theorem N.Groups.lift {n m : N V σ} (h : n.Sub m) {a : List (N V σ)} : m.Groups a → n.Groups a
  | ⟨gs, h1, h2⟩ => ⟨gs, h1, fun g hg => let ⟨i, h3, h4⟩ := h2 g hg; ⟨i, h.trans h3, h4⟩⟩

section up
variable [DecidableEq V]

theorem takeKey_sublist {k : Key V} : ∀ {xs : List (Key V × N V σ)} {c : N V σ} {r : List (Key V × N V σ)},
    takeKey k xs = some (c, r) → r.Sublist xs
  | [], _, _, h => by cases h
  | (k', c') :: xs, c, r, h => by
    unfold takeKey at h
    split at h
    · cases h; exact List.sublist_cons_self _ _
    · cases ht : takeKey k xs with
      | none => rw [ht] at h; cases h
      | some q => rw [ht] at h; cases h; exact (takeKey_sublist ht).cons_cons _

/-- The branches that a block does not show any more are in the order that they have in the document. -/
theorem plan_sublist : ∀ (ks : List (Key V × σ)) (xs : List (Key V × N V σ)), (plan ks xs).2.Sublist xs
  | [], xs => .refl _
  | (k, s) :: ks, xs => by
    unfold plan
    split
    · rename_i c old' ht
      exact (plan_sublist ks old').trans (takeKey_sublist ht)
    · exact plan_sublist ks xs

/-- **What a change does to the document and to the log**: the branches `ms`, which are branches of the
    page, are destroyed, and what stays or is new is in the document. -/
theorem up_tr (t : T V σ) : ∀ (s0 s : σ) (n : N V σ) (S : St V), Conf t s0 n → Good n.ids S →
    ∃ ms ts, Tr n.ids S (up t s n S).1.ids (up t s n S).2 ms ts ∧ (∀ m ∈ ms, n.Branch m) ∧ (∀ x ∈ ts, x ∈ n.ids) ∧ n.Groups ms := by
  induction t with
  | nil => intro s0 s n S h g; cases n <;> first | exact h.elim | exact ⟨[], [], .refl g, (fun m hm => by cases hm), (fun m hm => by cases hm), .nil _⟩
  | seq a b iha ihb =>
    intro s0 s n S h g
    cases n <;> first | exact h.elim | skip
    rename_i x y
    obtain ⟨ms, ts, h1, h2, h2', r1⟩ := iha _ s x S h.1 g.left
    have g' := (h1.frame (g.perm List.perm_append_comm)).good (g.perm List.perm_append_comm)
    obtain ⟨ms', ts', h3, h4, h4', r2⟩ := ihb _ s y _ h.2 g'.left
    exact ⟨ms ++ ms', ts ++ ts', Tr.both g h1 fun _ => h3,
      (fun m hm => show x.Branch m ∨ y.Branch m from (List.mem_append.mp hm).imp (h2 m) (h4 m)),
      (fun z hz => List.mem_append.mpr ((List.mem_append.mp hz).imp (h2' z) (h4' z))),
      (r1.lift (.left (.refl _))).append (r2.lift (.right (.refl _)))⟩
  | text f => intro s0 s n S h g; cases n <;> first | exact h.elim | exact ⟨[], [], .refl g, (fun m hm => by cases hm), (fun m hm => by cases hm), .nil _⟩
  | el first ns tag data dirs c ih =>
    intro s0 s n S h g
    cases n <;> first | exact h.elim | skip
    rename_i first' id ns' tag' d ds x
    have g : Good ([id] ++ x.ids) S := g
    rw [up]
    split
    · have h1 := upHost_tr s id .element ds g.left
      have g' := (h1.frame (g.perm List.perm_append_comm)).good (g.perm List.perm_append_comm)
      obtain ⟨ms, ts, h3, h4, h4', r1⟩ := ih _ s x _ h.2.2.2.2.2 g'.left
      exact ⟨[] ++ ms, [id] ++ ts, Tr.both (A := [id]) (A' := [id]) g h1 fun _ => h3,
        (fun m hm => show x.Branch m from h4 m hm),
        (fun z hz => List.mem_append.mpr ((List.mem_append.mp hz).imp _root_.id (h4' z))), r1.lift (.el (.refl _))⟩
    · obtain ⟨ms, ts, h3, h4, h4', r1⟩ := ih _ s x _ h.2.2.2.2.2 g.right
      exact ⟨ms ++ [], ts ++ [id], Tr.both' (A := [id]) (A' := [id]) g h3 (upHost_tr s id .element ds),
        (fun m hm => show x.Branch m from h4 m (by simpa using hm)),
        (fun z hz => List.mem_append.mpr ((List.mem_append.mp hz).symm.imp _root_.id (h4' z))),
        (by rw [List.append_nil]; exact r1.lift (.el (.refl _)))⟩
  | special t dirs =>
    intro s0 s n S h g
    cases n <;> first | exact h.elim | skip
    exact ⟨[], _, upHost_tr s _ _ _ g, (fun m hm => by cases hm), (fun x hx => hx), .nil _⟩
  | block sel body ih =>
    intro s0 s n S h g
    cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, hr⟩ := h
    have g : Good (flat xs) S := by rw [← ids_ofList]; exact g
    rw [up_block]
    show ∃ ms ts, Tr (N.ofList xs).ids S (N.ofList _).ids _ ms ts ∧ _
    rw [ids_ofList, ids_ofList]
    obtain ⟨p1, p2, p3⟩ := plan_spec (sel s) xs
    have g1 := g.perm p3
    -- the new branches are created
    obtain ⟨ms1, ts1, a1, a2, a2', _⟩ := mapS_tr (createStep body) keptIds (·.2.2.1.ids) (fun _ : N V σ => False)
      (fun _ => False) (fun _ => True) trivial (fun _ _ => trivial) (plan (sel s) xs).1 S (fun a _ _ g => by
        unfold keptIds at g ⊢
        unfold createStep
        cases ha : a.2.2 with
        | none => rw [ha] at g; exact ⟨[], [], create_tr _ _ _, (fun m hm => by cases hm), (fun m hm => by cases hm), trivial⟩
        | some c => rw [ha] at g; exact ⟨[], [], .refl g, (fun m hm => by cases hm), (fun m hm => by cases hm), trivial⟩) g1.left
    have hms1 : ms1 = [] := List.eq_nil_iff_forall_not_mem.mpr a2
    have hts1 : ts1 = [] := List.eq_nil_iff_forall_not_mem.mpr a2'
    subst hms1 hts1
    have g2 := (a1.frame (g1.perm List.perm_append_comm)).good (g1.perm List.perm_append_comm)
    -- the branches that are not shown any more are destroyed
    have a3 := destroys_tr (plan (sel s) xs).2 _ g2.left
    have a4 := Tr.both g1 a1 fun _ => a3
    rw [List.append_nil] at a4
    -- the effects inside the others run
    obtain ⟨ms3, ts3, a5, a6, a7, a8⟩ := mapS_tr (keepStep body) (·.2.2.1.ids) (·.2.ids) (N.ofList xs).Branch
      (· ∈ (N.ofList xs).ids) (N.block (N.ofList xs)).Groups (.nil _) .append
      (mapS (createStep body) (plan (sel s) xs).1 S).1
      (((plan (sel s) xs).2.map (·.2)).foldl destroy (mapS (createStep body) (plan (sel s) xs).1 S).2)
      (fun q hq S g => by
        obtain ⟨p, _, h1, h2, h3⟩ := (create_rel (body := body) (S := _)).mem_right hq
        unfold keepStep
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, _⟩
        · rw [h3]
          obtain ⟨p0, _, h5, h6⟩ := hr.mem_right h4
          have h5 : p.1 = p0.1 := h5
          have h6 : Conf (body p0.1) p0.2 q.2.2.1 := h6
          rw [← h5, ← h1] at h6
          obtain ⟨ms, ts, h7, h8, h9, r1⟩ := ih _ _ q.2.1 _ S h6 g
          exact ⟨ms, ts, h7, (fun m hm => branch_ofList.mpr ⟨_, h4, .inr (h8 m hm)⟩), (fun x hx => by
            rw [ids_ofList]; exact List.mem_flatMap.mpr ⟨_, h4, h9 x hx⟩), r1.lift (.block (sub_ofList h4 (.refl _)))⟩
        · rw [h3]
          exact ⟨[], [], .refl g, (fun m hm => by cases hm), (fun x hx => by cases hx), .nil _⟩) (a4.good g1)
    refine ⟨_, _, (a4.trans a5 g1 fun x hx => by cases hx).congr p3.symm (.refl _), fun m hm => ?_, fun x hx => ?_, ?_⟩
    · show (N.ofList xs).Branch m
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact branch_ofList.mpr ⟨p, p2 p hp, .inl rfl⟩
      · exact a6 m hm
    · exact a7 x hx
    · refine N.Groups.append ⟨[(plan (sel s) xs).2.map (·.2)], by simp, fun g hg => ?_⟩ a8
      rw [List.mem_singleton.mp hg]
      exact ⟨_, .refl _, by rw [list_ofList]; exact (plan_sublist _ _).map _⟩
  | comp props pre effs c ih =>
    intro s0 s n S h g
    cases n <;> first | exact h.elim | skip
    rename_i id pre' effs' due x
    have g : Good ([id] ++ x.ids) S := g
    obtain ⟨ms, ts, h3, h4, h4', r1⟩ := ih _ (props s) x S h.2.2 g.right
    exact ⟨ms, ts, h3.frame g, (fun m hm => show x.Branch m from h4 m hm), (fun z hz => List.mem_append_right [id] (h4' z hz)),
      r1.lift (.comp (.refl _))⟩

end up

end SvelteRender.Pkg14ElementDirectives09
