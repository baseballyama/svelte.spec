/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: the life of a page.

  * `Reach t s p`: the page `p` of the template `t` after its mount and some changes, in the scope `s`;
    `Built t s p q`: `q` is the page after the mount or a change, when its `user` effects are about to run, and
    `p` is the page before it (`emptyPage` before the mount).
  * `built_spec`: what holds then; `step_log`: what the step adds to the log.
  * `called`, `use_kept`: the effects of a page are those that have been called and not torn down.
-/
import SvelteRender.Pkg14ElementDirectives09Created

namespace SvelteRender.Pkg14ElementDirectives09

variable {V σ : Type}

/-! ## After the flush -/

/-- The effect when it has run. -/
def User.ran (u : User) : User := { u with due := false }

theorem settle_ids (n : N V σ) : n.settle.ids = n.ids := by
  induction n <;> simp_all [N.settle, N.ids]

theorem settle_dirs (id : Nat) (h : Host) (ds : List (DSt σ)) :
    (ds.map ({ · with due := false })).filterMap (DSt.user id h) = (ds.filterMap (DSt.user id h)).map User.ran := by
  rw [List.filterMap_map, List.map_filterMap]
  refine congrArg (List.filterMap · ds) (funext fun d => ?_)
  show Option.map _ d.cur = Option.map _ (Option.map _ d.cur)
  cases d.cur <;> rfl

theorem settle_effs (id : Nat) (due : Bool) : ∀ (ls : List String) (i : Nat),
    (effsEff id false i ls).runs = (effsEff id due i ls).runs.map User.ran
  | [], _ => rfl
  | l :: ls, i => by
    simp only [effsEff, Eff.runs, Option.toList, List.append_nil, List.map_append, settle_effs id due ls (i + 1)]
    rfl

theorem settle_users (n : N V σ) : n.settle.users = n.users.map User.ran := by
  induction n with
  | nil => rfl
  | seq a b iha ihb => simp only [N.settle, users_seq, iha, ihb, List.map_append]
  | text s => rfl
  | el first id ns tag d ds c ih =>
    simp only [N.settle, users_el, settle_dirs, ih]
    split <;> simp only [List.map_append]
  | special id t ds => simp only [N.settle, users_special, settle_dirs]
  | block items ih => simp only [N.settle, users_block, ih]
  | item k c r ihc ihr => simp only [N.settle, users_item, ihc, ihr, List.map_append]
  | comp id pre effs due c ih =>
    simp only [N.settle, users_comp, ih, List.map_append, settle_effs id due effs 0]

theorem settle_calm (n : N V σ) : Calm n.settle := by
  induction n with
  | nil => trivial
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | text s => trivial
  | el first id ns tag d ds c ih =>
    exact ⟨fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl, ih⟩
  | special id t ds => exact fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl
  | block items ih => exact ih
  | item k c r ihc ihr => exact ⟨ihc, ihr⟩
  | comp id pre effs due c ih => exact ⟨rfl, ih⟩

theorem settle_dconf {s : σ} {dirs : List (Dir σ)} {ds : List (DSt σ)} (h : DConf s dirs ds) :
    DConf s dirs (ds.map ({ · with due := false })) := by
  refine ⟨by rw [← h.1, List.map_map]; rfl, fun i d hd => ?_⟩
  rw [List.getElem?_map] at hd
  cases hi : ds[i]? with
  | none => rw [hi] at hd; cases hd
  | some d0 =>
    rw [hi] at hd; cases hd
    exact ⟨(h.2 i d0 hi).1, fun hk => (h.2 i d0 hi).2 (.inl (hk.resolve_right (by simp)))⟩

theorem settle_ofList : ∀ xs : List (Key V × N V σ),
    (N.ofList xs).settle = N.ofList (xs.map fun p => (p.1, p.2.settle))
  | [] => rfl
  | (k, c) :: r => by simp only [N.ofList, N.settle, settle_ofList r, List.map_cons]

theorem Rel2.map_right {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop} (f : β → γ) :
    ∀ {as : List α} {bs : List β}, Rel2 R as bs → (∀ a b, R a b → Q a (f b)) → Rel2 Q as (bs.map f)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, hf => ⟨hf _ _ h.1, h.2.map_right f hf⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem settle_conf (t : T V σ) : ∀ {s : σ} {n : N V σ}, Conf t s n → Conf t s n.settle := by
  induction t with
  | nil => intro s n h; cases n <;> first | exact h.elim | trivial
  | seq a b iha ihb => intro s n h; cases n <;> first | exact h.elim | exact ⟨iha h.1, ihb h.2⟩
  | text f => intro s n h; cases n <;> first | exact h.elim | exact h
  | el first ns tag data dirs c ih =>
    intro s n h; cases n <;> first | exact h.elim | skip
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, settle_dconf h.2.2.2.2.1, ih h.2.2.2.2.2⟩
  | special t dirs =>
    intro s n h; cases n <;> first | exact h.elim | exact ⟨h.1, settle_dconf h.2⟩
  | block sel body ih =>
    intro s n h; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, h⟩ := h
    exact ⟨_, settle_ofList xs, h.map_right _ fun p q hq => ⟨hq.1, ih _ hq.2⟩⟩
  | comp props pre effs c ih =>
    intro s n h; cases n <;> first | exact h.elim | exact ⟨h.1, h.2.1, ih h.2.2⟩

/-! ## What is new is due -/

/-- All directives and `$effect`s of the hosts with an identity from `k` on are due. -/
def NewDue (k : Nat) : N V σ → Prop
  | .nil => True
  | .seq a b => NewDue k a ∧ NewDue k b
  | .text _ => True
  | .el _ id _ _ _ ds c => (k ≤ id → ∀ d ∈ ds, d.due = true) ∧ NewDue k c
  | .special id _ ds => k ≤ id → ∀ d ∈ ds, d.due = true
  | .block items => NewDue k items
  | .item _ c r => NewDue k c ∧ NewDue k r
  | .comp id _ _ due c => (k ≤ id → due = true) ∧ NewDue k c

theorem newDue_ofList {k : Nat} {xs : List (Key V × N V σ)} : NewDue k (N.ofList xs) ↔ ∀ p ∈ xs, NewDue k p.2 := by
  induction xs with
  | nil => simp [N.ofList, NewDue]
  | cons p xs ih => simp [N.ofList, NewDue, ih]

theorem newDue_sub {k : Nat} {n m : N V σ} (h : n.Sub m) : NewDue k n → NewDue k m := by
  induction h with
  | refl => exact id
  | left _ ih => exact fun h => ih h.1
  | right _ ih => exact fun h => ih h.2
  | el _ ih => exact fun h => ih h.2
  | block _ ih => exact fun h => ih h
  | item _ ih => exact fun h => ih h.1
  | rest _ ih => exact fun h => ih h.2
  | comp _ ih => exact fun h => ih h.2

theorem mk_newDue {k : Nat} (t : T V σ) : ∀ (s : σ) (S : St V), NewDue k (mk t s S).1 := by
  induction t with
  | nil => intro s S; trivial
  | seq a b iha ihb => intro s S; exact ⟨iha _ _, ihb _ _⟩
  | text f => intro s S; trivial
  | el first ns tag data dirs c ih => intro s S; exact ⟨fun _ => mkDirs_due s dirs 0, ih _ _⟩
  | special t dirs => intro s S; exact fun _ => mkDirs_due s dirs 0
  | block sel body ih =>
    intro s S
    refine newDue_ofList.mpr fun q hq => ?_
    obtain ⟨p, _, S', rfl⟩ := mapS_mem hq
    exact ih _ _ _
  | comp props pre effs c ih => intro s S; exact ⟨fun _ => rfl, ih _ _⟩

section up
variable [DecidableEq V]

theorem up_newDue {k : Nat} (t : T V σ) : ∀ (s0 s : σ) (n : N V σ) (S : St V), Conf t s0 n →
    (∀ x ∈ n.ids, x < k) → k ≤ S.next → NewDue k (up t s n S).1 := by
  induction t with
  | nil => intro s0 s n S h _ _; cases n <;> first | exact h.elim | trivial
  | seq a b iha ihb =>
    intro s0 s n S h hl hk; cases n <;> first | exact h.elim | skip
    exact ⟨iha _ _ _ _ h.1 (fun x hx => hl x (List.mem_append_left _ hx)) hk,
      ihb _ _ _ _ h.2 (fun x hx => hl x (List.mem_append_right _ hx)) (Nat.le_trans hk (up_next _ _ _ _))⟩
  | text f => intro s0 s n S h _ _; cases n <;> first | exact h.elim | trivial
  | el first ns tag data dirs c ih =>
    intro s0 s n S h hl hk; cases n <;> first | exact h.elim | skip
    have h0 := hl _ List.mem_cons_self
    have h1 := fun S' hS => ih _ s _ S' h.2.2.2.2.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hS
    rw [up]
    split
    · exact ⟨fun h2 => by omega, h1 (upHost s _ .element _ S) hk⟩
    · exact ⟨fun h2 => by omega, h1 S hk⟩
  | special t dirs =>
    intro s0 s n S h hl _; cases n <;> first | exact h.elim | skip
    have h0 := hl _ List.mem_cons_self
    exact fun h2 => by omega
  | block sel body ih =>
    intro s0 s n S h hl hk; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, hr⟩ := h
    rw [up_block]
    refine newDue_ofList.mpr fun q hq => ?_
    obtain ⟨p, hp, S', hS, rfl⟩ := mapS_mem_next (keep_next body) hq
    rw [destroys_next] at hS
    have hS := Nat.le_trans hk (Nat.le_trans (mapS_next (create_next body) _ _) hS)
    obtain ⟨a, _, h1, _, h3⟩ := (create_rel (body := body)).mem_right hp
    unfold keepStep
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, S0, h4⟩
    · rw [h3]
      obtain ⟨p0, _, h5, h6⟩ := hr.mem_right h4
      have h5 : a.1 = p0.1 := h5
      have h6 : Conf (body p0.1) p0.2 p.2.2.1 := h6
      rw [← h5, ← h1] at h6
      have hs : (N.block (N.ofList xs)).Sub p.2.2.1 := .block (sub_ofList h4 (.refl _))
      exact ih _ _ _ _ _ h6 (fun x hx => hl x (sub_ids hs hx)) hS
    · rw [h3]
      show NewDue k p.2.2.1
      rw [h4]
      exact mk_newDue _ _ _
  | comp props pre effs c ih =>
    intro s0 s n S h hl hk; cases n <;> first | exact h.elim | skip
    have h0 := hl _ List.mem_cons_self
    exact ⟨fun h2 => by omega, ih _ _ _ _ h.2.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hk⟩

omit [DecidableEq V] in
/-- Two branches of a block with a common host are the same. -/
theorem flat_inj {x : Nat} : ∀ {xs : List (Key V × N V σ)}, (flat xs).Nodup → ∀ {p q : Key V × N V σ}, p ∈ xs →
    q ∈ xs → x ∈ p.2.ids → x ∈ q.2.ids → p = q
  | [], _, _, _, h, _, _, _ => by cases h
  | a :: xs, hn, p, q, hp, hq, hxp, hxq => by
    have hd := List.nodup_append.mp (show (a.2.ids ++ flat xs).Nodup from hn)
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd rfl (hd.2.2 x hxp x (List.mem_flatMap.mpr ⟨_, hq', hxq⟩))
    · exact absurd rfl (hd.2.2 x hxq x (List.mem_flatMap.mpr ⟨_, hp', hxp⟩))
    · exact flat_inj hd.2.1 hp' hq' hxp hxq

omit [DecidableEq V] in
theorem upDirs_use {s : σ} {id : Nat} {g : Host} {ds : List (DSt σ)} {u : User}
    (hu : u ∈ ds.filterMap (DSt.user id g)) (hk : u.kind ≠ .attach) :
    u ∈ (ds.map (upDir s)).filterMap (DSt.user id g) := by
  obtain ⟨d, hd, hu⟩ := List.mem_filterMap.mp hu
  refine List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem hd, ?_⟩
  have ha : d.dir.attach = false := by
    unfold DSt.user at hu
    cases hc : d.cur with
    | none => rw [hc] at hu; cases hu
    | some l =>
      rw [hc] at hu; cases hu
      cases ha : d.dir.attach with
      | false => rfl
      | true => exact absurd (by simp [ha]) hk
  unfold upDir
  rw [ite_eq_right (by simp [ha])]
  exact hu

/-- **A change does not apply the actions of a host again**: the effect of an action or of a component is the
    same as long as its host is there (use.not-reapplied). -/
theorem up_use (t : T V σ) : ∀ (s0 s : σ) (n : N V σ) (S : St V), Conf t s0 n → n.ids.Nodup →
    (∀ x ∈ n.ids, x < S.next) → ∀ u ∈ n.users, u.kind ≠ .attach → u.id ∈ (up t s n S).1.ids →
    u ∈ (up t s n S).1.users := by
  induction t with
  | nil => intro s0 s n S h _ _ u hu _ _; cases n <;> first | exact h.elim | cases hu
  | seq a b iha ihb =>
    intro s0 s n S h hn hl u hu hk hi; cases n <;> first | exact h.elim | skip
    rename_i x y
    have hd := List.nodup_append.mp hn
    have hnext := up_next a s x S
    rcases List.mem_append.mp (users_seq .. ▸ hu) with hu | hu
    · have hx := user_mem hu
      refine List.mem_append_left _ (iha _ _ _ _ h.1 hd.1 (fun z hz => hl z (List.mem_append_left _ hz)) u hu hk ?_)
      rcases List.mem_append.mp hi with hi | hi
      · exact hi
      · rcases up_fresh b s y _ _ hi with h1 | h1
        · exact absurd rfl (hd.2.2 _ hx _ h1)
        · have := hl _ (List.mem_append_left _ hx); omega
    · have hy := user_mem hu
      refine List.mem_append_right _ (ihb _ _ _ _ h.2 hd.2.1
        (fun z hz => Nat.lt_of_lt_of_le (hl z (List.mem_append_right _ hz)) hnext) u hu hk ?_)
      rcases List.mem_append.mp hi with hi | hi
      · rcases up_fresh a s x _ _ hi with h1 | h1
        · exact absurd rfl (hd.2.2 _ h1 _ hy)
        · have := hl _ (List.mem_append_right _ hy); omega
      · exact hi
  | text f => intro s0 s n S h _ _ u hu _ _; cases n <;> first | exact h.elim | cases hu
  | el first ns tag data dirs c ih =>
    intro s0 s n S h hn hl u hu hk hi; cases n <;> first | exact h.elim | skip
    rename_i first' id ns' tag' d ds x
    have hd := List.nodup_cons.mp hn
    have inner : ∀ S' : St V, S'.next = S.next → u ∈ x.users → u.id ∈ id :: (up c s x S').1.ids →
        u ∈ (up c s x S').1.users := by
      intro S' hS hu hi
      refine ih _ _ _ _ h.2.2.2.2.2 hd.2 (fun z hz => by rw [hS]; exact hl z (List.mem_cons_of_mem _ hz)) u hu hk ?_
      exact (List.mem_cons.mp hi).resolve_left fun h1 => hd.1 (h1 ▸ user_mem hu)
    rw [up] at hi ⊢
    rw [users_el] at hu
    split at hi <;> rename_i hf <;> simp only [hf, ite_true, Bool.false_eq_true, ite_false] at hu ⊢ <;>
      rw [users_el] <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact List.mem_append.mpr ((List.mem_append.mp hu).imp (upDirs_use · hk) (inner _ rfl · hi))
    · exact List.mem_append.mpr ((List.mem_append.mp hu).imp (inner _ rfl · hi) (upDirs_use · hk))
  | special t dirs =>
    intro s0 s n S h _ _ u hu hk _; cases n <;> first | exact h.elim | skip
    rw [up, users_special]
    exact upDirs_use (users_special .. ▸ hu) hk
  | block sel body ih =>
    intro s0 s n S h hn hl u hu hk hi; cases n <;> first | exact h.elim | skip
    obtain ⟨xs, rfl, hr⟩ := h
    have hn' : (flat xs).Nodup := by rw [← ids_ofList]; exact hn
    rw [users_block, users_ofList] at hu
    obtain ⟨p1, hp1, hu⟩ := List.mem_flatMap.mp hu
    have hs1 : (N.block (N.ofList xs)).Sub p1.2 := .block (sub_ofList hp1 (.refl _))
    have hlt := hl _ (sub_ids hs1 (user_mem hu))
    rw [up_block] at hi ⊢
    rw [users_block, users_ofList]
    simp only [N.ids, ids_ofList] at hi
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hi
    refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
    obtain ⟨p, hp, S', hS, rfl⟩ := mapS_mem_next (keep_next body) hq
    rw [destroys_next] at hS
    have hS := Nat.le_trans (mapS_next (create_next body) _ _) hS
    obtain ⟨a, _, h1, _, h3⟩ := (create_rel (body := body)).mem_right hp
    unfold keepStep at hx ⊢
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, _, _⟩
    · rw [h3] at hx ⊢
      obtain ⟨p0, _, h5, h6⟩ := hr.mem_right h4
      have h5 : a.1 = p0.1 := h5
      have h6 : Conf (body p0.1) p0.2 p.2.2.1 := h6
      rw [← h5, ← h1] at h6
      have hs : (N.block (N.ofList xs)).Sub p.2.2.1 := .block (sub_ofList h4 (.refl _))
      have hx : u.id ∈ (up (body p.1) p.2.1 p.2.2.1 S').1.ids := hx
      have hin : u.id ∈ p.2.2.1.ids := (up_fresh _ _ _ _ _ hx).resolve_right (by omega)
      have he : p1 = (a.1, p.2.2.1) := flat_inj hn' hp1 h4 (user_mem hu) hin
      rw [he] at hu
      exact ih _ _ _ _ _ h6 (sub_nodup hs hn) (fun z hz => Nat.lt_of_lt_of_le (hl z (sub_ids hs hz)) hS) u hu hk hx
    · -- a new branch has only new hosts
      rw [h3] at hx
      have hx : u.id ∈ p.2.2.1.ids := hx
      obtain ⟨a', _, S1, hS1, hp'⟩ := mapS_mem_next (create_next body) hp
      unfold createStep at hp'
      cases ho : a'.2.2 with
      | some c => rw [ho] at hp'; rw [hp'] at h3; cases h3
      | none =>
        rw [ho] at hp'
        rw [hp'] at hx
        have := ((mk_spec (body a'.1) a'.2.1 S1).range _ hx).1
        omega
  | comp props pre effs c ih =>
    intro s0 s n S h hn hl u hu hk hi; cases n <;> first | exact h.elim | skip
    have hd := List.nodup_cons.mp hn
    rw [up] at hi ⊢
    rw [users_comp] at hu ⊢
    refine List.mem_append.mpr ((List.mem_append.mp hu).imp (fun hu => ?_) id)
    refine ih _ _ _ _ h.2.2 hd.2 (fun z hz => hl z (List.mem_cons_of_mem _ hz)) u hu hk ?_
    exact (List.mem_cons.mp hi).resolve_left fun h1 => hd.1 (h1 ▸ user_mem hu)

/-! ## The pages -/

/-- There is nothing before the mount. -/
def emptyPage : Page V σ := ⟨.nil, ⟨0, [], [], []⟩⟩

/-- The page of the template `t` after its mount and some changes of its scope, which is `s` now. -/
inductive Reach (t : T V σ) : σ → Page V σ → Prop
  | mount (s : σ) : Reach t s (mountPage t s)
  | set {s : σ} {p : Page V σ} (h : Reach t s p) (s' : σ) : Reach t s' (setPage t s' p)

/-- `q` is the page when the `user` effects of the mount or of a change to the scope `s` are about to run, and
    `p` is the page before the mount or change. -/
inductive Built (t : T V σ) : σ → Page V σ → Page V σ → Prop
  | mount (s : σ) : Built t s emptyPage (builtPage t s)
  | set {s : σ} {p : Page V σ} (h : Reach t s p) (s' : σ) : Built t s' p (changedPage t s' p)

theorem Built.reach {t : T V σ} {s : σ} {p q : Page V σ} (h : Built t s p q) : Reach t s (flush q) := by
  cases h with
  | mount s => exact .mount s
  | set h _ => exact .set h _

/-- What the subcommand computes are such pages. -/
theorem run_reach (t : T V σ) (s : σ) (ss : List σ) : Reach t (ss.getLastD s) (run t s ss) := by
  have h : ∀ (ss : List σ) (s : σ) (p : Page V σ), Reach t s p →
      Reach t (ss.getLastD s) (ss.foldl (fun p s => setPage t s p) p) := by
    intro ss
    induction ss with
    | nil => intro s p h; exact h
    | cons a ss ih => intro s p h; rw [List.getLastD_cons]; exact ih a _ (.set h a)
  exact h ss s _ (.mount s)

/-- What holds when the `user` effects are about to run. -/
structure BuiltSpec (t : T V σ) (s : σ) (p q : Page V σ) : Prop where
  conf : Conf t s q.n
  before : Good p.n.ids p.st
  calm : Calm p.n
  newDue : NewDue p.st.next q.n
  created : Cr q.n q.st.created
  step : ∃ ms ts, Tr p.n.ids p.st q.n.ids q.st ms ts ∧ (∀ m ∈ ms, p.n.Branch m) ∧ p.n.Groups ms

omit [DecidableEq V] in
theorem empty_good : Good (emptyPage : Page V σ).n.ids (emptyPage : Page V σ).st :=
  ⟨.nil, (fun x hx => by cases hx), fun x hx => by cases hx⟩

omit [DecidableEq V] in
theorem mount_spec (t : T V σ) (s : σ) : BuiltSpec t s emptyPage (builtPage t s) :=
  ⟨mk_conf t s _, empty_good, trivial, mk_newDue t s _,
    by
      show Cr _ ((mk t s _).2.created ++ _)
      rw [(mk_spec t s _).created]
      exact users_cr (mk_conf t s _) (mk_spec t s _).nodup (mk_due t s _),
    [], [], create_tr t s _, (fun m hm => by cases hm), .nil _⟩

omit [DecidableEq V] in
theorem BuiltSpec.good {t : T V σ} {s : σ} {p q : Page V σ} (h : BuiltSpec t s p q) : Good q.n.ids q.st := by
  obtain ⟨ms, ts, h1, _⟩ := h.step
  exact h1.good h.before

omit [DecidableEq V] in
theorem flush_good {q : Page V σ} (h : Good q.n.ids q.st) : Good (flush q).n.ids (flush q).st := by
  refine ⟨?_, fun x hx => ?_, h.bound⟩
  · show q.n.settle.ids.Nodup; rw [settle_ids]; exact h.nodup
  · exact h.live x (settle_ids q.n ▸ hx)

theorem set_spec {t : T V σ} {s : σ} {p : Page V σ} (h1 : Conf t s p.n) (h2 : Good p.n.ids p.st) (h3 : Calm p.n)
    (h0 : p.st.created = []) (s' : σ) : BuiltSpec t s' p (changedPage t s' p) := by
  obtain ⟨ms, ts, h4, h5, _, h8⟩ := up_tr t s s' p.n p.st h1 h2
  obtain ⟨l, h6, h7⟩ := up_created t s s' p.n p.st h1 h3 h4.nodup
  have h6 : (up t s' p.n p.st).2.created = l := by rw [h6, h0]; rfl
  exact ⟨up_conf t s s' _ _ h1 h3, h2, h3,
    up_newDue t s s' _ _ h1 (fun x hx => h2.bound x (h2.live x hx)) (Nat.le_refl _),
    (by show Cr _ (up t s' p.n p.st).2.created; rw [h6]; exact h7), ms, ts, h4, h5, h8⟩

theorem reach_spec {t : T V σ} {s : σ} {p : Page V σ} (h : Reach t s p) :
    Conf t s p.n ∧ Good p.n.ids p.st ∧ Calm p.n ∧ p.st.created = [] := by
  induction h with
  | mount s =>
    have h := mount_spec t s
    exact ⟨settle_conf t h.conf, flush_good h.good, settle_calm _, rfl⟩
  | set _ s' ih =>
    have h := set_spec ih.1 ih.2.1 ih.2.2.1 ih.2.2.2 s'
    exact ⟨settle_conf t h.conf, flush_good h.good, settle_calm _, rfl⟩

theorem built_spec {t : T V σ} {s : σ} {p q : Page V σ} (h : Built t s p q) : BuiltSpec t s p q := by
  cases h with
  | mount s => exact mount_spec t s
  | set h _ => obtain ⟨h1, h2, h3, h4⟩ := reach_spec h; exact set_spec h1 h2 h3 h4 _

/-- The effects that run in the flush, in order. -/
def dueOf (q : Page V σ) : List User := q.st.created

/-- The calls of the flush. -/
def callsOf (q : Page V σ) : List (Entry V) := (dueOf q).map (callEntry q)

/-- A line that is a call. -/
def isCall (e : Entry V) : Bool := match e.ev with
  | .call _ => true
  | _ => false

omit [DecidableEq V] in
theorem flush_log (q : Page V σ) : (flush q).st.log = q.st.log ++ callsOf q := rfl

/-- **The two phases of a mount or change**: first the nodes are created, changed and destroyed, which calls no
    action, attachment or `$effect`; then the calls (sec-processbatch, sec-mount). -/
theorem step_log {t : T V σ} {s : σ} {p q : Page V σ} (h : Built t s p q) :
    ∃ evs, (flush q).st.log = p.st.log ++ evs ++ callsOf q ∧ q.st.log = p.st.log ++ evs ∧
      (∀ e ∈ evs, isCall e = false) ∧ ∀ e ∈ callsOf q, isCall e = true := by
  obtain ⟨ms, ts, h1, _⟩ := (built_spec h).step
  obtain ⟨evs, h2, _, h3⟩ := h1.log
  refine ⟨evs, by rw [flush_log, h2], h2, fun e he => ?_, fun e he => ?_⟩
  · rcases h3 e he with h | ⟨id, l, h⟩ | ⟨u, h, _⟩
    · unfold isGone at h; unfold isCall; split at h <;> simp_all
    · unfold isCall; rw [h]
    · rw [h]; rfl
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
    rfl

/-- They are exactly those that are due. -/
theorem mem_due {t : T V σ} {s : σ} {p q : Page V σ} (h : Built t s p q) {u : User} :
    u ∈ dueOf q ↔ u ∈ q.n.users ∧ u.due = true :=
  (built_spec h).created.perm.mem_iff.trans List.mem_filter

theorem user_live {t : T V σ} {s : σ} {p q : Page V σ} (h : Built t s p q) {x : Nat} (hx : x ∈ q.n.ids) :
    q.st.live.contains x = true := by
  simpa using (built_spec h).good.live x hx

/-- The first scopes and changes of a page: what holds for the calls of every step holds for all calls. -/
theorem run_calls (t : T V σ) (s : σ) (ss : List σ) (P : Entry V → Prop)
    (h : ∀ s' ∈ s :: ss, ∀ p q, Built t s' p q → ∀ e ∈ callsOf q, P e) :
    ∀ e ∈ (run t s ss).st.log, isCall e = true → P e := by
  have key : ∀ (ss : List σ) (s0 : σ) (p : Page V σ), Reach t s0 p →
      (∀ s' ∈ ss, ∀ p q, Built t s' p q → ∀ e ∈ callsOf q, P e) → (∀ e ∈ p.st.log, isCall e = true → P e) →
      ∀ e ∈ (ss.foldl (fun p s => setPage t s p) p).st.log, isCall e = true → P e := by
    intro ss
    induction ss with
    | nil => intro s0 p _ _ hp; exact hp
    | cons a ss ih =>
      intro s0 p hr hs hp
      refine ih a _ (.set hr a) (fun s' h' => hs s' (List.mem_cons_of_mem _ h')) fun e he hc => ?_
      obtain ⟨evs, h1, _, h2, _⟩ := step_log (.set hr a)
      rw [show (setPage t a p).st.log = _ from h1] at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hp e he hc
        · rw [h2 e he] at hc; cases hc
      · exact hs a List.mem_cons_self _ _ (.set hr a) e he
  refine key ss s _ (.mount s) (fun s' h' => h s' (List.mem_cons_of_mem _ h')) fun e he hc => ?_
  obtain ⟨evs, h1, _, h2, _⟩ := step_log (.mount (t := t) s)
  rw [show (mountPage t s).st.log = _ from h1] at he
  rcases List.mem_append.mp he with he | he
  · have he : e ∈ evs := (List.mem_append.mp he).resolve_left (by intro h; cases h)
    rw [h2 e he] at hc; cases hc
  · exact h s List.mem_cons_self _ _ (.mount s) e he

/-- **The effects of a page have been called**: each action and attachment that will be torn down with its host
    has been called with it, while it was in the document. -/
theorem called {t : T V σ} {s : σ} {p : Page V σ} (h : Reach t s p) :
    ∀ u ∈ p.n.users, ∃ v dom, v.ran = u ∧ (⟨.call v, true, dom⟩ : Entry V) ∈ p.st.log := by
  have key : ∀ {s p q}, Built t s p q → (∀ u ∈ q.n.users, u.due = true ∨ (u.due = false ∧ u ∈ p.n.users)) →
      (∀ u ∈ p.n.users, ∃ v dom, v.ran = u ∧ (⟨.call v, true, dom⟩ : Entry V) ∈ p.st.log) →
      ∀ u ∈ (flush q).n.users, ∃ v dom, v.ran = u ∧ (⟨.call v, true, dom⟩ : Entry V) ∈ (flush q).st.log := by
    intro s p q hb hq hp u hu
    have hu : u ∈ q.n.settle.users := hu
    rw [settle_users] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨evs, h1, _, _⟩ := step_log hb
    rw [h1]
    rcases hq v hv with hd | ⟨hd, hv'⟩
    · refine ⟨v, q.n.find v.id, rfl, List.mem_append_right _ (List.mem_map.mpr
        ⟨v, (mem_due hb).mpr ⟨hv, hd⟩, ?_⟩)⟩
      unfold callEntry; rw [user_live hb (user_mem hv)]
    · obtain ⟨w, dom, h2, h3⟩ := hp v hv'
      refine ⟨w, dom, ?_, List.mem_append_left _ (List.mem_append_left _ h3)⟩
      rw [h2]; unfold User.ran; rw [← hd]
  induction h with
  | mount s => exact key (.mount s) (fun u hu => .inl (mk_due t s _ u hu)) fun u hu => by cases hu
  | @set s0 p0 hr s' ih =>
    obtain ⟨h1, _, h3, _⟩ := reach_spec hr
    refine key (.set hr s') (fun u hu => ?_) ih
    rcases up_users t s0 s' p0.n p0.st h1 h3 u hu with h | h | h
    · exact .inl h.2
    · exact .inl h.2.2
    · exact .inr ⟨h.2, h.1⟩

/-- **An action that has been called is an effect of the page as long as its host is there**, so it is torn down
    when the host is destroyed. -/
theorem use_kept {t : T V σ} {s : σ} {p : Page V σ} (h : Reach t s p) :
    ∀ v live dom, (⟨.call v, live, dom⟩ : Entry V) ∈ p.st.log → v.id < p.st.next ∧
      (v.kind ≠ .attach → v.id ∈ p.n.ids → v.ran ∈ p.n.users) := by
  have now : ∀ {s p q}, Built t s p q → ∀ v live dom, (⟨.call v, live, dom⟩ : Entry V) ∈ callsOf q →
      v.id < (flush q).st.next ∧ v.ran ∈ (flush q).n.users := by
    intro s p q hb v live dom hv
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hv
    unfold callEntry at he
    cases he
    have hu := ((mem_due hb).mp hu).1
    have g := (built_spec hb).good
    refine ⟨g.bound _ (g.live _ (user_mem hu)), ?_⟩
    show v.ran ∈ q.n.settle.users
    rw [settle_users]; exact List.mem_map_of_mem hu
  induction h with
  | mount s =>
    intro v live dom hv
    obtain ⟨evs, h1, _, h2, _⟩ := step_log (.mount (t := t) s)
    rw [show (mountPage t s).st.log = _ from h1] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have hv : _ ∈ evs := (List.mem_append.mp hv).resolve_left (by intro h; cases h)
      cases h2 _ hv
    · obtain ⟨h3, h4⟩ := now (.mount s) v live dom hv
      exact ⟨h3, fun _ _ => h4⟩
  | @set s0 p0 hr s' ih =>
    intro v live dom hv
    obtain ⟨evs, h1, _, h2, _⟩ := step_log (.set hr s')
    rw [show (setPage t s' p0).st.log = _ from h1] at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨h3, h4⟩ := ih v live dom hv
        obtain ⟨c1, c2, _⟩ := reach_spec hr
        refine ⟨Nat.lt_of_lt_of_le h3 (up_next t s' p0.n p0.st), fun hk hi => ?_⟩
        have hi : v.id ∈ (up t s' p0.n p0.st).1.settle.ids := hi
        rw [settle_ids] at hi
        have h5 := h4 hk ((up_fresh t s' p0.n p0.st _ hi).resolve_right (by omega))
        have h6 := up_use t s0 s' p0.n p0.st c1 c2.nodup (fun x hx => c2.bound x (c2.live x hx)) _ h5 hk hi
        show v.ran ∈ (up t s' p0.n p0.st).1.settle.users
        rw [settle_users]
        exact List.mem_map.mpr ⟨_, h6, rfl⟩
      · cases h2 _ hv
    · obtain ⟨h3, h4⟩ := now (.set hr s') v live dom hv
      exact ⟨h3, fun _ _ => h4⟩

end up

end SvelteRender.Pkg14ElementDirectives09
