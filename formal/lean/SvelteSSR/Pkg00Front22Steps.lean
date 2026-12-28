/-
  Annex D.7 (SvelteSSR), work package 00-front-22: the steps of a batch keep the tree good (conformance.runtime.client).

  `stp_ok`: one visit of the traversal, or one re-run of an eager block, makes a good tree of a good one, when the writes that
  it makes are marked in the rest. `com_good` and `res_good` are the same for the commit and for the marks of ResolveRoots.
-/
import SvelteSSR.Pkg00Front22Good

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11

set_option autoImplicit false

/-! ## Lists -/

theorem split_eq {α : Type} {p : α → Bool} : ∀ {l : List α} {a : List α} {x : α} {c : List α}, split p l = some (a, x, c) → l = a ++ x :: c
  | [], _, _, _, h => by cases h
  | y :: l, a, x, c, h => by
    simp only [split] at h
    split at h
    · cases h; rfl
    · obtain ⟨⟨a', x', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      rw [split_eq h1]; rfl

theorem all2_split {α β : Type} {R : α → β → Prop} : ∀ {bs : List β} {as : List α} {b : β} {cs : List β}, All2 R as (bs ++ b :: cs) →
    ∃ a1 a a2, as = a1 ++ a :: a2 ∧ All2 R a1 bs ∧ R a b ∧ All2 R a2 cs
  | [], _, _, _, h => by cases h with | cons h1 h2 => exact ⟨[], _, _, rfl, .nil, h1, h2⟩
  | _ :: bs, _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨a1, a, a2, rfl, g1, g2, g3⟩ := all2_split h2
      exact ⟨_ :: a1, a, a2, rfl, .cons h1 g1, g2, g3⟩

theorem all2_app {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} {cs : List α} {ds : List β} (h : All2 R as bs)
    (k : All2 R cs ds) : All2 R (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

/-! ## One effect -/

theorem ei_step {u pre : Bool} {S S' : Sto} {x : ENd} (k : Step [] S S') (h : EI u pre S x) : EI u pre S' x :=
  ⟨h.kind, h.known, h.ran, fun q => (h.held q).step k, fun hr => by
    obtain ⟨S0, a, b, c⟩ := h.last hr; exact ⟨S0, a, b.trans k.grow, c⟩⟩

/-- **IsDirty** (sec-isdirty): the check brings deriveds up to date; an effect that is not dirty has read nothing that has
    changed, and one that has read nothing that has changed is dirty only if a change marked it `dirty`. -/
theorem dec_ok {e : CE} {x : Eff} {S : Sto} (hw : Wf S) (hk : ∀ d ∈ x.deps, Known e d.1) : Step [] S (dec e x S).1 ∧
    ((dec e x S).2 = false → x.st = .clean ∨ Held (dec e x S).1 x.deps) ∧
    ((dec e x S).2 = true → x.st = .dirty ∨ (x.st = .maybe ∧ ¬ Held S x.deps)) := by
  unfold dec
  split
  · exact ⟨.refl S, fun _ => .inl ‹_›, by simp⟩
  · exact ⟨.refl S, by simp, fun _ => .inl ‹_›⟩
  · obtain ⟨h1, h2, h3, _⟩ := chk_ok (subs_ok e) hk hw
    exact ⟨h1, fun h => .inr (h2 h), fun h => .inr ⟨‹_›, h3 h⟩⟩

theorem dec_dirty {e : CE} {x : Eff} {S : Sto} (h : (dec e x S).2 = false) : x.st ≠ .dirty := by
  intro hd; simp [dec, hd] at h

theorem visR_ok {u : Bool} {S : Sto} {e : CE} {r : Rec} (hw : Wf S) (h : RI u S e r) : Step [] S (visR S r).1 ∧
    RI u (visR S r).1 e (visR S r).2 ∧ (visR S r).2.name = r.name := by
  obtain ⟨rfl, h1, h2⟩ := h
  obtain ⟨g1, g2, _⟩ := dec_ok hw h1.known
  unfold visR
  dsimp only
  split
  · have k := run_ok (e := r.e) (g1.wf hw)
    exact ⟨g1.then k.step, ⟨rfl, Hist.of_held k rfl, fun _ => k.held⟩, rfl⟩
  · rename_i hd
    refine ⟨g1, ⟨rfl, h1.grow g1.grow, fun q => ?_⟩, rfl⟩
    rcases g2 (by simpa using hd) with hc | hc
    · exact (h2 ⟨hc, q.2⟩).step g1
    · exact hc

theorem visP_ok {u : Bool} {S : Sto} {x : ENd} (hw : Wf S) (h : EI u true S x) : Step [] S (visP S x).1 ∧
    EI u true (visP S x).1 (visP S x).2.2 ∧ (visP S x).2.2.spec = x.spec := by
  obtain ⟨g1, g2, _⟩ := dec_ok hw h.known
  unfold visP
  dsimp only
  split
  · obtain ⟨k1, k2, k3⟩ := runP_ok (u := u) (h.kind.mpr rfl) (g1.wf hw)
    exact ⟨g1.then k1, k2, k3⟩
  · rename_i hd
    have hd : (dec x.e x.x S).2 = false := by simpa using hd
    refine ⟨g1, ⟨h.kind, h.known, fun _ => h.ran (dec_dirty hd), fun q => ?_, (ei_step g1 h).last⟩, rfl⟩
    rcases g2 hd with hc | hc
    · exact (h.held ⟨hc, q.2⟩).step g1
    · exact hc

/-! ## The branches of a block -/

/-- What the lemmas need of the contents of a block: they stay good when something else is written, and new ones are good. -/
structure GOk (u : Bool) (b : Blk) (L : Path) (env : Env) (e : CE) (G : Sto → Nat → List Nd → Prop) : Prop where
  move : ∀ {ws : List CE} {S S' : Sto} {p : Phase} (k : Nat) (ns : List Nd), (p = .user → u = true) → Wf S → Step ws S S' →
    (∀ c ∈ ws, ¬ At (L ++ [k]) c) → G S k ns → G S' k (mapL (markM p S ws) ns)
  make : ∀ (k : Nat) (S : Sto), Wf S →
    MadeOk (AtF (L ++ [k]) 0) (fun S ns => G S k ns) S (instL (b.body k) (L ++ [k]) 0 (b.env L env e k) S)

/-- The contents of the branches of `{#if}`. -/
abbrev GIf (u : Bool) (a b : List Tm) (L : Path) (env : Env) (S : Sto) (k : Nat) (ns : List Nd) : Prop :=
  if k = 0 then GoodL u S a (L ++ [k]) 0 env ns else GoodL u S b (L ++ [k]) 0 env ns

/-- The contents of the items of `{#each}`. -/
abbrev GEach (u keyed : Bool) (e : CE) (body : List Tm) (L : Path) (env : Env) (S : Sto) (k : Nat) (ns : List Nd) : Prop :=
  GoodL u S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) ns

theorem gok_if (u : Bool) (a b : List Tm) (L : Path) (env : Env) (e : CE) : GOk u (.ifb a b) L env e (GIf u a b L env) := by
  refine ⟨fun k ns hp hw hk hn h => ?_, fun k S hw => ?_⟩
  · unfold GIf at h ⊢
    split
    · rename_i h0; rw [ite_eq_left h0] at h; exact good_moveL hp hw hk (fun c hc ha => hn c hc ha.at) h
    · rename_i h0; rw [ite_eq_right h0] at h; exact good_moveL hp hw hk (fun c hc ha => hn c hc ha.at) h
  · unfold GIf
    simp only [Blk.body, Blk.env]
    split <;> exact inst_okL _ _ _ _ _ hw

theorem gok_each (u keyed : Bool) (body : List Tm) (L : Path) (env : Env) (e : CE) :
    GOk u (.each keyed body) L env e (GEach u keyed e body L env) :=
  ⟨fun _ _ hp hw hk hn h => good_moveL hp hw hk (fun c hc ha => hn c hc ha.at) h, fun k S hw => inst_okL body (L ++ [k]) 0 _ S hw⟩

theorem mkItems_ok {u : Bool} {b : Blk} {L : Path} {env : Env} {e : CE} {G : Sto → Nat → List Nd → Prop} (hg : GOk u b L env e G) (v : V)
    (sh : Bool) (ks : List Nat) (S : Sto) (hn : ks.Nodup) (hw : Wf S) :
    KeysOk L G (b.var L e) v sh ks S (mkKeys (mkItem b L env e v sh) ks S) :=
  mkKeys_ok (fun _ _ => var_src) (fun k ns hw hk hn h => hg.move k ns (by simp) hw hk hn h)
    (fun k S hw => item_ok (fun _ => var_src) (fun S hw => hg.make k S hw) hw rfl) ks S hn hw

theorem set_ws {S : Sto} {c c' : CE} {x : V} (h : c' ∈ (S.set c x).2) : c' = c := by
  unfold Sto.set at h
  split at h
  · cases h
  · exact List.mem_singleton.mp h

theorem setVars_ok {b : Blk} {L : Path} {e : CE} {v : V} : ∀ (ks : List Nat) (S : Sto), ks.Nodup → Wf S →
    Step (setVars b L e v ks S).2 S (setVars b L e v ks S).1 ∧
      (∀ c ∈ (setVars b L e v ks S).2, ∃ k ∈ ks, b.var L e k = some c) ∧
      ∀ k ∈ ks, ∀ c, b.var L e k = some c → ((setVars b L e v ks S).1.val c).v = v.v.nth k
  | [], S, _, _ => ⟨.refl S, by simp [setVars], by simp⟩
  | k :: ks, S, hn, hw => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    simp only [setVars]
    cases hv : b.var L e k with
    | none =>
      obtain ⟨g1, g2, g3⟩ := setVars_ok (b := b) (L := L) (e := e) (v := v) ks S hn hw
      refine ⟨g1, fun c hc => by obtain ⟨j, hj, h⟩ := g2 c hc; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩, fun j hj c hc => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hv] at hc; cases hc
      · exact g3 j hj c hc
    | some c0 =>
      obtain ⟨hs, e0, he0⟩ := var_src hv
      have k1 := set_step hs ⟨v.v.nth k, none⟩ hw
      obtain ⟨g1, g2, g3⟩ := setVars_ok (b := b) (L := L) (e := e) (v := v) ks _ hn (k1.wf hw)
      have hval : ((S.set c0 ⟨v.v.nth k, none⟩).1.val c0).v = v.v.nth k := by
        unfold Sto.set
        split
        · rename_i h; exact (same_eq h).1
        · simp [Sto.put, named_v]
      refine ⟨k1.trans g1, fun c hc => ?_, fun j hj c hc => ?_⟩
      · rcases List.mem_append.mp hc with hc | hc
        · cases set_ws hc; exact ⟨k, List.mem_cons_self, hv⟩
        · obtain ⟨j, hj, h⟩ := g2 c hc; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [hv] at hc; cases hc
          dsimp only
          rw [src_kept g1 hs fun hm => ?_]
          · exact hval
          · obtain ⟨i, hi, h⟩ := g2 _ hm
            obtain ⟨_, e1, he1⟩ := var_src h
            rw [he0] at he1
            have h2 := ((CE.memo.injEq ..).mp he1).1
            have : j = i := by simpa using h2
            exact hk (this ▸ hi)
        · exact g3 j hj c hc

theorem key_hd (n : Nd) : n.hd.1 = n.key := by cases n <;> rfl

theorem keys_hd (ns : List Nd) : (ns.map Nd.hd).map (·.1) = ns.map Nd.key := by
  rw [List.map_map]; exact List.map_congr_left fun n _ => key_hd n

theorem pick_ok {G : Nat → List Nd → Prop} {l : List Nd} (hl : ∀ n ∈ l, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) :
    ∀ (ks : List Nat), (∀ k ∈ ks, k ∈ l.map Nd.key) → (pick ks l).map Nd.hd = ks.map (fun k => (k, true, false)) ∧
      ∀ n ∈ pick ks l, ∃ m ∈ l, m.key ∈ ks ∧ n = m.show
  | [], _ => ⟨rfl, by simp [pick]⟩
  | k :: ks, h => by
    obtain ⟨g1, g2⟩ := pick_ok hl ks fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨n0, hn0, hk0⟩ := List.mem_map.mp (h k List.mem_cons_self)
    cases hf : l.find? fun n => n.key = k with
    | none => exact absurd (by simpa using hk0) (List.find?_eq_none.mp hf n0 hn0)
    | some n =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 : n.key = k := by simpa using List.find?_some hf
      have hp : pick (k :: ks) l = n.show :: pick ks l := by simp [pick, hf]
      rw [hp]
      refine ⟨?_, fun m hm => ?_⟩
      · obtain ⟨k', born, s, h, kids, rfl, _⟩ := hl n h1
        rw [List.map_cons, List.map_cons, g1]
        have : k' = k := h2
        rw [← this]; rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨n, h1, by simp [h2], rfl⟩
        · obtain ⟨m', a, b, c⟩ := g2 m hm; exact ⟨m', a, List.mem_cons_of_mem _ b, c⟩

theorem nodup_app {α : Type} {a b : List α} (h1 : a.Nodup) (h2 : b.Nodup) (h : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx _ hy he => h x hx (he ▸ hy)⟩

/-- **A run of a block effect** (sec-updatebranchslot, sec-createeachblock, sec-runeagerblocks): the branches that the new value
    selects are there with good contents, the item variables have the new items, and only variables of the block and
    below it are written. -/
theorem runB_ok {u eager : Bool} {ea : Option Nat} {b : Blk} {L : Path} {env : Env} {born : Nat} {r : Rec} {items : List Nd} {p : Bool} {S0 S : Sto} {e : CE}
    {G : Sto → Nat → List Nd → Prop} (hg : GOk u b L env e G) (h : BI u S0 b L e (G S0) p r items) (hw0 : Wf S0) (k0 : Step [] S0 S)
    {ph : Phase} (hp : ph = .user → u = true) :
    let q := runB eager ea b L env born r items S
    Step q.ws S q.S ∧ (∀ c ∈ q.ws, IsGet c ∨ At L c) ∧ ∃ r' items', q.n (markM ph S0 q.ws) = .blk b L env born eager r' items' ∧
      BI u q.S b L e (G q.S) eager r' items' := by
  intro q
  obtain ⟨⟨rfl, h1, _⟩, h2, h3, _⟩ := h
  have hw := k0.wf hw0
  have r1 := run_ok (e := r.e) hw
  have hw1 := r1.step.wf hw
  let v := (run r.e S).2.1
  let ks := b.keys v.v
  let has : Nat → Bool := fun k => items.any fun n => n.key = k
  have hks : ks.Nodup := keys_nodup b v.v
  have hhas : ∀ k, has k = true ↔ k ∈ items.map Nd.key := by intro k; simp [has]
  obtain ⟨s1, s2, s3⟩ := setVars_ok (b := b) (L := L) (e := r.e) (v := v) (ks.filter has) (run r.e S).1 (hks.filter _) hw1
  have hw2 := s1.wf hw1
  obtain ⟨c1, c2, c3, c4, c5⟩ := mkItems_ok hg v (!eager) (ks.filter fun k => !has k) _ (hks.filter _) hw2
  -- names for the results
  have hws : q.ws = (setVars b L r.e v (ks.filter has) (run r.e S).1).2 ++
      (mkKeys (mkItem b L env r.e v (!eager)) (ks.filter fun k => !has k) (setVars b L r.e v (ks.filter has) (run r.e S).1).1).ws := rfl
  have hS : q.S = (mkKeys (mkItem b L env r.e v (!eager)) (ks.filter fun k => !has k) (setVars b L r.e v (ks.filter has) (run r.e S).1).1).S := rfl
  generalize hsv : setVars b L r.e v (ks.filter has) (run r.e S).1 = w at *
  generalize hmk : mkKeys (mkItem b L env r.e v (!eager)) (ks.filter fun k => !has k) w.1 = c at *
  have hstep1 : Step q.ws (run r.e S).1 q.S := by rw [hws, hS]; exact s1.trans c1
  have hstep : Step q.ws S q.S := by have := r1.step.trans hstep1; simpa using this
  have hstep0 : Step q.ws S0 q.S := by have := k0.trans hstep; simpa using this
  have hwk : ∀ x ∈ q.ws, ∃ k, WK L k x ∧ ((∃ e, x = .memo (L ++ [k], 0) e) ∨ k ∉ items.map Nd.key) := by
    intro x hx
    rw [hws] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨k, _, hk⟩ := s2 x hx
      exact ⟨k, .inr (.inl (var_src hk).2), .inl (var_src hk).2⟩
    · obtain ⟨k, hk, h⟩ := c2 x hx
      exact ⟨k, h, .inr fun hm => by have := (hhas k).mpr hm; simp [this] at hk⟩
  refine ⟨hstep, fun x hx => by obtain ⟨k, h, _⟩ := hwk x hx; exact h.at, ?_⟩
  -- the branches that were there
  let m := markM ph S0 q.ws
  have hold : ∀ n ∈ mapL m items, ∃ k born s h kids, n = .item k born s h kids ∧ G q.S k kids := by
    intro n hn
    rw [mapL_map] at hn
    obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
    obtain ⟨k, bo, s, h, kids, rfl, hG⟩ := h2 n0 hn0
    refine ⟨k, bo, s, h, _, rfl, hg.move k kids hp hw0 hstep0 (fun x hx ha => ?_) hG⟩
    obtain ⟨k', h1, h2⟩ := hwk x hx
    have := wk_at h1 ha
    subst this
    rcases h2 with ⟨e', rfl⟩ | h2
    · obtain ⟨s, e, a, q, h, h'⟩ := ha; cases h; simp at h'
    · exact h2 (List.mem_map.mpr ⟨_, hn0, rfl⟩)
  have hkeys : (mapL m items).map Nd.key = items.map Nd.key := by rw [← keys_hd, hd_mapL, keys_hd]
  have hcn : ∀ n ∈ c.n, ∃ k born s h kids, n = .item k born s h kids ∧ G q.S k kids := by rw [hS]; exact c4
  have h0 : RI u (run r.e S).1 r.e { r with x := ⟨.clean, r.x.nx, (run r.e S).2.2, false, ea⟩, v := v } :=
    ⟨rfl, Hist.of_held r1 rfl, fun _ => r1.held⟩
  have hown : RI u q.S r.e ((markM .trav (run r.e S).1 q.ws).b { r with x := ⟨.clean, r.x.nx, (run r.e S).2.2, false, ea⟩, v := v }) :=
    ri_mark (p := .trav) (by simp) hw1 hstep1 h0 true
  have hvar : ∀ k ∈ ks, ∀ c', b.var L r.e k = some c' → (q.S.val c').v = v.v.nth k := by
    intro k hk c' hc
    rw [hS]
    by_cases hh : has k = true
    · obtain ⟨hs, e', rfl⟩ := var_src hc
      rw [src_kept c1 hs fun hm => ?_]
      · exact s3 k (List.mem_filter.mpr ⟨hk, hh⟩) _ hc
      · obtain ⟨j, hj, h⟩ := c2 _ hm
        have := wk_var h; subst this
        simp [hh] at hj
    · exact c5 k (List.mem_filter.mpr ⟨hk, by simpa using hh⟩) c' hc
  have hcover : ∀ k ∈ ks, k ∈ (mapL m items ++ c.n).map Nd.key := by
    intro k hk
    rw [List.map_append, hkeys]
    by_cases hh : has k = true
    · exact List.mem_append_left _ ((hhas k).mp hh)
    · refine List.mem_append_right _ ?_
      rw [← keys_hd, c3, List.map_map]
      exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk, by simpa using hh⟩, rfl⟩
  cases eager with
  | false =>
    obtain ⟨p1, p2⟩ := pick_ok (G := G q.S) (l := mapL m items ++ c.n)
      (fun n hn => (List.mem_append.mp hn).elim (hold n) (hcn n)) ks hcover
    refine ⟨_, pick ks (mapL m items ++ c.n), ?_, hown, fun n hn => ?_, ?_, hvar⟩
    · subst hmk hsv; rfl
    · obtain ⟨n0, a, _, rfl⟩ := p2 n hn
      obtain ⟨k, bo, s, h, kids, rfl, hG⟩ := (List.mem_append.mp a).elim (hold n0) (hcn n0)
      exact ⟨k, bo, true, false, kids, rfl, hG⟩
    · rw [p1]
      refine ⟨by simpa [Function.comp_def] using hks, by simp [markM, ks], fun x hx => ?_, fun _ => rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      simpa [markM] using hk
  | true =>
    have hhd : ((mapL m items).map (fun n => n.skipIf (!ks.contains n.key))).map Nd.hd =
        (items.map Nd.hd).map fun x => (x.1, x.2.1, !ks.contains x.1) := by
      rw [← hd_mapL m items, List.map_map, List.map_map]
      refine List.map_congr_left fun n hn => ?_
      obtain ⟨k, bo, s, h, kids, rfl, _⟩ := hold n hn
      rfl
    refine ⟨_, (mapL m items).map (fun n => n.skipIf (!ks.contains n.key)) ++ c.n, ?_, hown, fun n hn => ?_, ?_, hvar⟩
    · subst hmk hsv; rfl
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n0, a, rfl⟩ := List.mem_map.mp hn
        obtain ⟨k, bo, s, h, kids, rfl, hG⟩ := hold n0 a
        exact ⟨k, bo, s, _, kids, rfl, hG⟩
      · exact hcn n hn
    · rw [List.map_append, hhd, c3]
      refine ⟨?_, fun k hk => ?_, fun x hx => ?_, by simp⟩
      · rw [List.map_append, List.map_map, List.map_map]
        refine nodup_app (by simpa [Function.comp_def] using h3.nodup) (by have h := hks.filter fun k => !has k; rw [← List.map_id (ks.filter fun k => !has k)] at h; rw [List.map_map]; exact h) fun k hk hk' => ?_
        have h1 : k ∈ items.map Nd.key := by rw [← keys_hd]; simpa [Function.comp_def] using hk
        have := (hhas k).mpr h1
        simp [Function.comp_def, this] at hk'
      · have := hcover k hk
        rw [List.map_append, hkeys] at this
        rw [List.map_append]
        refine List.mem_append.mpr ((List.mem_append.mp this).imp (fun h => ?_) fun h => ?_)
        · rw [← keys_hd] at h; simpa [Function.comp_def] using h
        · rw [← keys_hd, c3] at h; exact h
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          have := (List.mem_filter.mp hk).1
          simpa [markM] using this

/-! ## One visit -/

/-- What a visit gives: `P` holds for the item variables that it writes, and `Q` for the tree when its writes are marked. -/
structure ResOk (u : Bool) {α : Type} (P : CE → Prop) (Q : Sto → α → Prop) (S : Sto) (q : Res α) : Prop where
  step : Step q.ws S q.S
  writes : ∀ c ∈ q.ws, IsGet c ∨ P c
  good : ∀ p : Phase, (p = .user → u = true) → Q q.S (q.n (markM p S q.ws))

theorem atf_key {L : Path} {k k' : Nat} {c : CE} (h : IsGet c ∨ AtF (L ++ [k]) 0 c) (h' : At (L ++ [k']) c) : k = k' := by
  rcases h with h | h
  · exact absurd h' (not_at_get h)
  · exact at_keys h.at h'

/-- A visit in a branch of a block. -/
theorem stpI_ok {u : Bool} {g : Option BName} {b : Blk} {L : Path} {env : Env} {e : CE} {G : Sto → Nat → List Nd → Prop} (hg : GOk u b L env e G) {S : Sto}
    (hw : Wf S) (ih : ∀ k ns q, G S k ns → stpL g S ns = some q → ResOk u (AtF (L ++ [k]) 0) (fun S ns => G S k ns) S q) :
    ∀ (items : List Nd) (q : Res (List Nd)), (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G S k kids) →
      (items.map Nd.key).Nodup → stpL g S items = some q → Step q.ws S q.S ∧
      (∃ k ∈ items.map Nd.key, ∀ c ∈ q.ws, IsGet c ∨ AtF (L ++ [k]) 0 c) ∧ ∀ p : Phase, (p = .user → u = true) →
        (q.n (markM p S q.ws)).map Nd.hd = items.map Nd.hd ∧
        ∀ n ∈ q.n (markM p S q.ws), ∃ k born s h kids, n = .item k born s h kids ∧ G q.S k kids
  | [], q, _, _, h => by cases h
  | n :: ns, q, hi, hn, h => by
    obtain ⟨k, born, s, h0, kids, rfl, hk⟩ := hi n List.mem_cons_self
    obtain ⟨hk1, hn⟩ := List.nodup_cons.mp hn
    simp only [stpL] at h
    split at h
    · rename_i q1 h1
      cases h
      simp only [stp] at h1
      split at h1
      · cases h1
      · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨g1, g2, g3⟩ := ih k kids q0 hk h2
        refine ⟨g1, ⟨k, List.mem_cons_self, g2⟩, fun p hp => ⟨?_, fun m hm => ?_⟩⟩
        · simp only [List.map_cons, hd_mapL]; rfl
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨k, born, s, h0, _, rfl, g3 p hp⟩
          · rw [mapL_map] at hm
            obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
            obtain ⟨j, b', s', h', kids', rfl, hj⟩ := hi m0 (List.mem_cons_of_mem _ hm0)
            refine ⟨j, b', s', h', _, rfl, hg.move j kids' hp hw g1 (fun c hc ha => ?_) hj⟩
            have := atf_key (g2 c hc) ha
            exact hk1 (List.mem_map.mpr ⟨_, hm0, this.symm⟩)
    · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, ⟨j, hj, g2⟩, g3⟩ := stpI_ok hg hw ih ns q0 (fun n hn => hi n (List.mem_cons_of_mem _ hn)) hn h2
      refine ⟨g1, ⟨j, List.mem_cons_of_mem _ hj, g2⟩, fun p hp => ⟨?_, fun m hm => ?_⟩⟩
      · simp only [List.map_cons, (g3 p hp).1]; rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · refine ⟨k, born, s, h0, _, rfl, hg.move k kids hp hw g1 (fun c hc ha => ?_) hk⟩
          have := atf_key (g2 c hc) ha
          exact hk1 (this ▸ hj)
        · exact (g3 p hp).2 m hm

/-- A visit of a block or in it. -/
theorem stpB_ok {u : Bool} {g : Option BName} {b : Blk} {L : Path} {env : Env} {e : CE} {G : Sto → Nat → List Nd → Prop} (hg : GOk u b L env e G) {S : Sto}
    (hw : Wf S) (ih : ∀ k ns q, G S k ns → stpL g S ns = some q → ResOk u (AtF (L ++ [k]) 0) (fun S ns => G S k ns) S q)
    {born : Nat} {p : Bool} {r : Rec} {items : List Nd} {q : Res Nd} (h : BI u S b L e (G S) p r items)
    (hs : stp g S (.blk b L env born p r items) = some q) :
    ResOk u (At L) (fun S n => ∃ born p r items, n = .blk b L env born p r items ∧ BI u S b L e (G S) p r items) S q := by
  have hfull : ∀ (eager : Bool) (ea : Option Nat) (S1 : Sto), Step [] S S1 → ResOk u (At L) (fun S n => ∃ born p r items, n = .blk b L env born p r items ∧
      BI u S b L e (G S) p r items) S (runB eager ea b L env born r items S1) := by
    intro eager ea S1 k
    obtain ⟨g1, g2, _⟩ := runB_ok (ph := .trav) (eager := eager) (ea := ea) (born := born) hg h hw k (by simp)
    refine ⟨by have := k.trans g1; simpa using this, g2, fun ph hp => ?_⟩
    obtain ⟨_, _, r', items', e1, e2⟩ := runB_ok (ph := ph) (eager := eager) (ea := ea) (born := born) hg h hw k hp
    exact ⟨_, _, _, _, e1, e2⟩
  simp only [stp] at hs
  split at hs
  · cases hs; exact hfull true _ S (.refl S)
  · split at hs
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have hk : ∀ d ∈ r.x.deps, Known r.e d.1 := h1.same ▸ h1.hist.known
      obtain ⟨g1, g2, _⟩ := dec_ok hw hk
      split at hs
      · cases hs; exact hfull false _ _ g1
      · rename_i hd
        cases hs
        refine ⟨g1, by simp, fun ph hp => ⟨_, _, _, _, rfl, ⟨h1.same, h1.hist.grow g1.grow, fun hq => ?_⟩, fun n hn => ?_, ?_, fun k hk c hc => ?_⟩⟩
        · rcases g2 (by simpa using hd) with hc | hc
          · exact (h1.held ⟨hc, hq.2⟩).step g1
          · exact hc
        · rw [mapL_map] at hn
          obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
          obtain ⟨k, bo, s, h, kids, rfl, hG⟩ := h2 n0 hn0
          exact ⟨k, bo, s, h, _, rfl, hg.move k kids hp hw g1 (by simp) hG⟩
        · rw [hd_mapL]; exact h3
        · rw [← h4 k hk c hc, src_kept g1 (var_src hc).1 (by simp)]
    · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨g1, ⟨j, _, g2⟩, g3⟩ := stpI_ok hg hw ih items q0 h.each (by rw [← keys_hd]; exact h.sel.nodup) h2
      have hat : ∀ c ∈ q0.ws, IsGet c ∨ At L c := fun c hc => (g2 c hc).imp id fun h => by
        obtain ⟨s, e, a, q, h1, h2⟩ := h.at; exact ⟨s, e, j, a :: q, h1, by simpa using h2⟩
      refine ⟨g1, hat, fun ph hp => ⟨_, _, _, _, rfl, ri_mark hp hw g1 h.own true, (g3 ph hp).2, ?_, fun k hk c hc => ?_⟩⟩
      · rw [(g3 ph hp).1]; exact h.sel
      · obtain ⟨hs, e', rfl⟩ := var_src hc
        rw [src_kept g1 hs fun hm => ?_]
        · exact h.var k hk _ hc
        · rcases g2 _ hm with ⟨s, h⟩ | h
          · cases h
          · obtain ⟨s, e, i, a, q, h1, _, h2⟩ := h; cases h1; simp at h2

mutual
/-- **One visit keeps the tree good** (sec-traverseeffecttree, sec-runeagerblocks): it brings the visited effect up to date,
    and marks every effect that depends on something that it wrote. -/
theorem stp_ok {u : Bool} {g : Option BName} {S : Sto} (hw : Wf S) : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (q : Res Nd),
    Good u S t L env n → stp g S n = some q → ResOk u (At L) (fun S n => Good u S t L env n) S q
  | .text e, L, env, n, q, h, hs => by
    obtain ⟨r, rfl, h⟩ := h
    simp only [stp] at hs
    split at hs
    · cases hs
      obtain ⟨g1, g2, _⟩ := visR_ok hw h
      exact ⟨g1, by simp, fun _ _ => ⟨_, rfl, g2⟩⟩
    · cases hs
  | .el tag as click kids, L, env, n, q, h, hs => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    simp only [stp] at hs
    split at hs
    · rename_i a r c ha
      cases hs
      have ha : split (fun r => r.x.todo) rs = some (a, r, c) := by
        split at ha
        · cases ha
        · exact ha
      rw [split_eq ha] at h1
      obtain ⟨a1, y, a2, rfl, e1, e2, e3⟩ := all2_split h1
      obtain ⟨g1, g2, g3⟩ := visR_ok hw e2.2
      refine ⟨g1, by simp, fun p hp => ⟨_, _, rfl, ?_, good_moveL hp hw g1 (by simp) h2⟩⟩
      exact all2_app (all2_map e1 fun _ _ h => ⟨h.1, ri_mark hp hw g1 h.2 _⟩)
        (.cons ⟨g3.trans e2.1, g2⟩ (all2_map e3 fun _ _ h => ⟨h.1, ri_mark hp hw g1 h.2 _⟩))
    · obtain ⟨q0, h3, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨g1, g2, g3⟩ := stp_okL hw kids L 0 env ns q0 h2 h3
      exact ⟨g1, fun c hc => (g2 c hc).imp id AtF.at, fun p hp =>
        ⟨_, _, rfl, all2_map h1 fun _ _ h => ⟨h.1, ri_mark hp hw g1 h.2 _⟩, g3 p hp⟩⟩
  | .ifb c a b, L, env, n, q, h, hs => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine stpB_ok (gok_if u a b L env (c.close env)) hw (fun k ns q hk hq => ?_) h hs
    by_cases h0 : k = 0
    · simp only [GIf, h0, ite_true] at hk ⊢
      exact stp_okL hw a _ 0 env ns q hk hq
    · simp only [GIf, h0, ite_false] at hk ⊢
      exact stp_okL hw b _ 0 env ns q hk hq
  | .each keyed c body, L, env, n, q, h, hs => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    exact stpB_ok (gok_each u keyed body L env (c.close env)) hw (fun k ns q hk hq => stp_okL hw body _ 0 _ ns q hk hq) h hs
  | .comp props script body, L, env, n, q, h, hs => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    have hme : ∀ {p : Phase} {ws : List CE} {S' : Sto}, (p = .user → u = true) → Step ws S S' → ∀ {pre : Bool} {xs : List ENd},
        (∀ x ∈ xs, EI u pre S x) → ∀ x ∈ xs.map (markM p S ws).e, EI u pre S' x := by
      intro p ws S' hp k pre xs hx x hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact ei_mark hp hw k (hx y hy)
    have hms : ∀ (p : Phase) (ws : List CE) (xs : List ENd), (xs.map (markM p S ws).e).map (·.spec) = xs.map (·.spec) := by
      intro p ws xs; rw [List.map_map]; rfl
    simp only [stp] at hs
    split at hs
    · rename_i a x c ha
      cases hs
      have ha : split (fun x => x.x.todo) pres = some (a, x, c) := by
        split at ha
        · cases ha
        · exact ha
      have hp0 := split_eq ha
      subst hp0
      obtain ⟨g1, g2, g3⟩ := visP_ok hw (h3 x (by simp))
      refine ⟨g1, by simp, fun p hp => ⟨_, _, _, _, rfl, ?_, by rw [hms]; exact h2, ?_, hme hp g1 h4, good_moveL hp hw g1 (by simp) h5⟩⟩
      · rw [← h1, List.map_append, List.map_append, List.map_cons, List.map_cons, hms, hms, g3]
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hme hp g1 (fun x hx => h3 x (List.mem_append_left _ hx)) y hy
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact g2
          · exact hme hp g1 (fun x hx => h3 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) y hy
    · split at hs
      · rename_i q0 h6
        cases hs
        obtain ⟨g1, g2, g3⟩ := stp_okL hw body L 0 _ ns q0 h5 h6
        exact ⟨g1, fun c hc => (g2 c hc).imp id AtF.at, fun p hp =>
          ⟨_, _, _, _, rfl, by rw [hms]; exact h1, by rw [hms]; exact h2, hme hp g1 h3, hme hp g1 h4, g3 p hp⟩⟩
      · split at hs
        · rename_i a x c ha
          cases hs
          have ha : split (fun x => x.x.todo) lates = some (a, x, c) := by
            split at ha
            · cases ha
            · exact ha
          have hp0 := split_eq ha
          subst hp0
          have g1 := Step.refl S
          refine ⟨g1, by simp, fun p hp => ⟨_, _, _, _, rfl, by rw [hms]; exact h1, ?_, hme hp g1 h3, ?_, good_moveL hp hw g1 (by simp) h5⟩⟩
          · rw [← h2, List.map_append, List.map_append, List.map_cons, List.map_cons, hms, hms]
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hme hp g1 (fun x hx => h4 x (List.mem_append_left _ hx)) y hy
            · rcases List.mem_cons.mp hy with rfl | hy
              · obtain ⟨a1, a2, a3, a4, a5⟩ := h4 x (by simp); exact ⟨a1, a2, a3, a4, a5⟩
              · exact hme hp g1 (fun x hx => h4 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) y hy
        · cases hs

theorem stp_okL {u : Bool} {g : Option BName} {S : Sto} (hw : Wf S) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (q : Res (List Nd)),
    GoodL u S ts L i env ns → stpL g S ns = some q → ResOk u (AtF L i) (fun S ns => GoodL u S ts L i env ns) S q
  | [], _, _, _, ns, q, h, hs => by subst h; cases hs
  | t :: ts, L, i, env, ns, q, h, hs => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [stpL] at hs
    split at hs
    · rename_i q0 h3
      cases hs
      obtain ⟨g1, g2, g3⟩ := stp_ok hw t _ env n q0 h1 h3
      refine ⟨g1, fun c hc => (g2 c hc).imp id At.frag, fun p hp => ⟨_, _, rfl, g3 p hp, good_moveL hp hw g1 (fun c hc ha => ?_) h2⟩⟩
      rcases g2 c hc with h | h
      · exact not_at_get h ha.at
      · exact at_sib h ha
    · obtain ⟨q0, h3, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨g1, g2, g3⟩ := stp_okL hw ts L (i + 1) env ns' q0 h2 h3
      refine ⟨g1, fun c hc => (g2 c hc).imp id AtF.next, fun p hp => ⟨_, _, rfl, good_move hp hw g1 (fun c hc ha => ?_) h1, g3 p hp⟩⟩
      rcases g2 c hc with h | h
      · exact not_at_get h ha
      · exact at_sib ha h
end

/-! ## The marks of the traversal and the commit -/

/-- A change of the branches of a block that keeps what the document shows of them. -/
theorem bi_items {u : Bool} {S : Sto} {b : Blk} {L : Path} {e : CE} {G : Nat → List Nd → Prop} {p : Bool} {r r' : Rec} {items items' : List Nd}
    (h : BI u S b L e G p r items) (hr : RI u S e r') (hv : r'.v = r.v) (hh : items'.map Nd.hd = items.map Nd.hd)
    (hi : ∀ n ∈ items', ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) : BI u S b L e G p r' items' :=
  ⟨hr, hi, by rw [hh, hv]; exact h.sel, by rw [hv]; exact h.var⟩

theorem ri_todo {u : Bool} {S : Sto} {e : CE} {r : Rec} (on : Bool) (h : RI u S e r) : RI u S e ((todoM on).r r) := ⟨h.same, h.hist, h.held⟩

theorem ei_todo {u pre : Bool} {S : Sto} {x : ENd} (on : Bool) (h : EI u pre S x) : EI u pre S ((todoM on).e x) :=
  ⟨h.kind, h.known, h.ran, h.held, h.last⟩

theorem resL_items {on : Bool} {G : Nat → List Nd → Prop} (hG : ∀ k ns on, G k ns → G k (resL on ns)) : ∀ (items : List Nd),
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) → (resL on items).map Nd.hd = items.map Nd.hd ∧
      ∀ n ∈ resL on items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids
  | [], _ => ⟨rfl, by simp [resL]⟩
  | n :: ns, h => by
    obtain ⟨g1, g2⟩ := resL_items (on := on) hG ns fun n hn => h n (List.mem_cons_of_mem _ hn)
    obtain ⟨k, born, s, h0, kids, rfl, hk⟩ := h n List.mem_cons_self
    refine ⟨by simp only [resL, List.map_cons, g1]; rfl, fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨k, born, s, h0, _, rfl, hG k kids _ hk⟩
    · exact g2 m hm

mutual
theorem res_good {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (on : Bool), Good u S t L env n → Good u S t L env (resN on n)
  | .text e, L, env, n, on, h => by obtain ⟨r, rfl, h⟩ := h; exact ⟨_, rfl, ri_todo on h⟩
  | .el tag as click kids, L, env, n, on, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, all2_map h1 fun _ _ h => ⟨h.1, ri_todo on h.2⟩, res_goodL kids L 0 env ns on h2⟩
  | .ifb c a b, L, env, n, on, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨g1, g2⟩ := resL_items (on := on) (G := GIf u a b L env S) (fun k ns on hk => by
      by_cases h0 : k = 0
      · simp only [GIf, h0, ite_true] at hk ⊢; exact res_goodL a _ 0 env ns on hk
      · simp only [GIf, h0, ite_false] at hk ⊢; exact res_goodL b _ 0 env ns on hk) items h.each
    exact ⟨_, _, _, _, rfl, bi_items h (ri_todo on h.own) rfl g1 g2⟩
  | .each keyed c body, L, env, n, on, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨g1, g2⟩ := resL_items (on := on) (G := GEach u keyed (c.close env) body L env S)
      (fun k ns on hk => res_goodL body _ 0 _ ns on hk) items h.each
    exact ⟨_, _, _, _, rfl, bi_items h (ri_todo on h.own) rfl g1 g2⟩
  | .comp props script body, L, env, n, on, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    refine ⟨_, _, _, _, rfl, by rw [List.map_map]; exact h1, by rw [List.map_map]; exact h2, ?_, ?_, res_goodL body L 0 _ ns on h5⟩
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_todo on (h3 y hy)
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact ei_todo on (h4 y hy)

theorem res_goodL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (on : Bool),
    GoodL u S ts L i env ns → GoodL u S ts L i env (resL on ns)
  | [], _, _, _, ns, _, h => by subst h; rfl
  | t :: ts, L, i, env, ns, on, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, res_good t _ env n on h1, res_goodL ts L (i + 1) env ns' on h2⟩
end

theorem comL_items {G : Nat → List Nd → Prop} (hG : ∀ k ns, G k ns → G k (comL ns).2) : ∀ (items : List Nd),
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) → (comL items).2.map Nd.hd = items.map Nd.hd ∧
      ∀ n ∈ (comL items).2, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids
  | [], _ => ⟨rfl, by simp [comL]⟩
  | n :: ns, h => by
    obtain ⟨g1, g2⟩ := comL_items hG ns fun n hn => h n (List.mem_cons_of_mem _ hn)
    obtain ⟨k, born, s, h0, kids, rfl, hk⟩ := h n List.mem_cons_self
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [comL, List.map_cons, g1, comN]; split <;> rfl
    · simp only [comL] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [comN]
        split
        · exact ⟨k, born, s, h0, _, rfl, hk⟩
        · exact ⟨k, born, s, h0, _, rfl, hG k kids hk⟩
      · exact g2 m hm

theorem com_blk {u : Bool} {S : Sto} {b : Blk} {L : Path} {env : Env} {e : CE} {G : Nat → List Nd → Prop} {born : Nat} {p : Bool} {r : Rec}
    {items : List Nd} (hG : ∀ k ns, G k ns → G k (comL ns).2) (h : BI u S b L e G p r items) :
    ∃ items', (comN (.blk b L env born p r items)).2 = .blk b L env born false r items' ∧ BI u S b L e G false r items' ∧
      items' = if p then pick (b.keys r.v.v) (comL items).2 else (comL items).2 := by
  obtain ⟨g1, g2⟩ := comL_items hG items h.each
  cases p with
  | false => exact ⟨_, rfl, bi_items h h.own rfl g1 g2, rfl⟩
  | true =>
    obtain ⟨p1, p2⟩ := pick_ok g2 (b.keys r.v.v) (by rw [← keys_hd, g1]; exact h.sel.has)
    refine ⟨_, rfl, ⟨h.own, fun n hn => ?_, ?_, h.var⟩, rfl⟩
    · obtain ⟨n0, a, _, rfl⟩ := p2 n hn
      obtain ⟨k, bo, s, h, kids, rfl, hk⟩ := g2 n0 a
      exact ⟨k, bo, true, false, kids, rfl, hk⟩
    · rw [p1]
      refine ⟨by simpa [Function.comp_def] using keys_nodup b r.v.v, by simp, fun x hx => ?_, fun _ => rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      simpa using hk

mutual
/-- **The commit keeps the tree good** (sec-processbatch step 8). -/
theorem com_good {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → Good u S t L env (comN n).2
  | .text e, L, env, n, h => by obtain ⟨r, rfl, h⟩ := h; exact ⟨_, rfl, h⟩
  | .el tag as click kids, L, env, n, h => by
    obtain ⟨rs, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, h1, com_goodL kids L 0 env ns h2⟩
  | .ifb c a b, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨items', g1, g2, _⟩ := com_blk (env := env) (born := born) (G := GIf u a b L env S) (fun k ns hk => by
      by_cases h0 : k = 0
      · simp only [GIf, h0, ite_true] at hk ⊢; exact com_goodL a _ 0 env ns hk
      · simp only [GIf, h0, ite_false] at hk ⊢; exact com_goodL b _ 0 env ns hk) h
    exact ⟨_, _, _, _, g1, g2⟩
  | .each keyed c body, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    obtain ⟨items', g1, g2, _⟩ := com_blk (env := env) (born := born) (G := GEach u keyed (c.close env) body L env S)
      (fun k ns hk => com_goodL body _ 0 _ ns hk) h
    exact ⟨_, _, _, _, g1, g2⟩
  | .comp props script body, L, env, n, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, h3, h4, h5⟩ := h
    exact ⟨_, _, _, _, rfl, h1, h2, h3, h4, com_goodL body L 0 _ ns h5⟩

theorem com_goodL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd),
    GoodL u S ts L i env ns → GoodL u S ts L i env (comL ns).2
  | [], _, _, _, ns, h => by subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, com_good t _ env n h1, com_goodL ts L (i + 1) env ns' h2⟩
end

end SvelteSSR.Pkg00Front22
