/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the order of a whole flush and of a whole run, for the source text
  (conformance.runtime.client, conformance.profile.hydration).

  `Batch`, `Flushes` and `OpOrd` say, with `ordA` and without the machine, in which order the side effects of a batch, a flush and an
  operation come: the rounds of the traversal, the commit, and the turns of the user effects in the order in which the last round
  collected them, each with its teardown function, its function, and the creations by the blocks that it invalidated.
  `flush_order` and `client_order` prove it for each run of the machine.
-/
import SvelteSSR.Pkg00Front24Round

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## The source -/

mutual
/-- All effects in the source. -/
def effsAll : Tm → List Eff0
  | .text _ => []
  | .el _ _ _ kids => effsAllL kids
  | .ifb _ a b => effsAllL a ++ effsAllL b
  | .each _ _ body => effsAllL body
  | .comp _ script body => effsOf true script ++ effsOf false script ++ effsAllL body

/-- `effsAll` of a fragment. -/
def effsAllL : List Tm → List Eff0
  | [] => []
  | t :: ts => effsAll t ++ effsAllL ts
end

mutual
/-- The contents of the branches of all blocks in the source. -/
def bodies : Tm → List (List Tm)
  | .text _ => []
  | .el _ _ _ kids => bodiesL kids
  | .ifb _ a b => a :: b :: (bodiesL a ++ bodiesL b)
  | .each _ _ body => body :: bodiesL body
  | .comp _ _ body => bodiesL body

/-- `bodies` of a fragment. -/
def bodiesL : List Tm → List (List Tm)
  | [] => []
  | t :: ts => bodies t ++ bodiesL ts
end

/-- What the re-run of a block outside of a traversal does (sec-runeagerblocks): it creates branches of a block of the source. -/
def Again (t : Tm) (E : List Lab) : Prop := ∃ (ks : List Nat) (f : Nat → List Tm) (C : List Nat), ks.Nodup ∧ (∀ k, f k ∈ bodies t) ∧
  Each (fun k => (ordL (f k)).create) ks E C

/-- Re-runs one after the other. -/
inductive Agains (t : Tm) : List Lab → Prop where
  | nil : Agains t []
  | step {E E' : List Lab} : Again t E → Agains t E' → Agains t (E ++ E')

/-- The turn of the user effect with the label `l` (sec-runusereffects): it does not run, or its teardown function runs, if it has one and
    ran before, then its function, and then the blocks that depend on what it wrote. -/
def Turn (t : Tm) (l : Nat) (E : List Lab) : Prop := E = [] ∨ ∃ e ∈ effsAll t, e.l = l ∧ ∃ R, Agains t R ∧
  (E = .run l :: e.logs ++ R ∨ (e.td = true ∧ E = .stop l :: .run l :: e.logs ++ R))

/-- The turns of user effects, one after the other. -/
def Turns (t : Tm) : List Nat → List Lab → Prop
  | [], E => E = []
  | l :: ls, E => ∃ A B, E = A ++ B ∧ Turn t l A ∧ Turns t ls B

/-- The rounds of a batch: each is a traversal in the order of the source, or has nothing to do. `C` is what the last one collects. -/
inductive Travs (t : Tm) : List Lab → List Nat → Prop where
  | last {E : List Lab} {C : List Nat} : ((ordA.tm t [] []).tr E C ∨ (E = [] ∧ C = [])) → Travs t E C
  | more {E E' : List Lab} {C C' : List Nat} : ((ordA.tm t [] []).tr E C ∨ (E = [] ∧ C = [])) → Travs t E' C' → Travs t (E ++ E') C'

/-- A batch (sec-processbatch): the rounds, the commit, and the turns of the collected effects, each effect once. -/
def Batch (t : Tm) (E : List Lab) : Prop := ∃ E1 E2 E3 C C', Travs t E1 C ∧ (ordA.tm t [] []).com E2 ∧ C'.Sublist C ∧ (∀ l ∈ C, l ∈ C') ∧
  Turns t C' E3 ∧ E = E1 ++ E2 ++ E3

/-- A flush: batches one after the other. One that throws `effect_update_depth_exceeded` (`false`) stops in the rounds of a batch, or before
    one. -/
inductive Flushes (t : Tm) : Bool → List Lab → Prop where
  | done {b : Bool} : Flushes t b []
  | cut {E : List Lab} {C : List Nat} : Travs t E C → Flushes t false E
  | next {b : Bool} {E E' : List Lab} : Batch t E → Flushes t b E' → Flushes t b (E ++ E')

/-- The side effects of an operation; `threw` says that it threw. -/
def OpOrd (t : Tm) (o : Op) (threw : Bool) (E : List Lab) : Prop := match o with
  | .flush _ => Flushes t (!threw) E
  | .unmount => E = [] ∨ (ordA.tm t [] []).del E
  | _ => ∀ x ∈ E, ∃ l, x = .log l

/-! ## Effects and blocks of the tree are in the source -/

theorem items_find (s : Spec) (x : ENd) (es : List Eff0) : ∀ items : List Nd, (∀ n ∈ items, ∃ k born s' h kids, n = .item k born s' h kids ∧
    (∀ x, findL s kids = some x → srcOf x.spec ∈ es)) → findL s items = some x → srcOf x.spec ∈ es
  | [], _, h => by cases h
  | n :: items, hi, h => by
    simp only [findL, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · obtain ⟨k, born, s', hh, kids, rfl, g⟩ := hi n (by simp)
      simp only [Nd.find] at h
      split at h
      · cases h
      · exact g x h
    · exact items_find s x es items (fun n hn => hi n (by simp [hn])) h

theorem lates_src {lates : List ENd} {L : Path} {env : Env} {ss : List Stmt} (h : lates.map (·.spec) = scriptEffs false L 0 env ss) {x : ENd}
    (hx : x ∈ lates) : srcOf x.spec ∈ effsOf false ss := by
  rw [← specs_src h]; exact List.mem_map.mpr ⟨x, hx, rfl⟩

mutual
theorem find_src (s : Spec) {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (x : ENd), Good u S t L env n → n.find s = some x →
    srcOf x.spec ∈ effsAll t
  | .text _, _, _, _, _, h, hf => by obtain ⟨r, rfl, _⟩ := h; cases hf
  | .el _ _ _ kids, L, env, _, x, h, hf => by obtain ⟨rs, ns, rfl, _, h⟩ := h; exact find_srcL s kids L 0 env ns x h hf
  | .ifb c a b, L, env, _, x, h, hf => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine items_find s x (effsAllL a ++ effsAllL b) items (fun n hn => ?_) hf
    obtain ⟨k, born, s', hh, kids, rfl, g⟩ := h.each n hn
    refine ⟨k, born, s', hh, kids, rfl, fun x hx => List.mem_append.mpr ?_⟩
    split at g
    · exact .inl (find_srcL s a _ 0 env kids x g hx)
    · exact .inr (find_srcL s b _ 0 env kids x g hx)
  | .each keyed c body, L, env, _, x, h, hf => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine items_find s x (effsAllL body) items (fun n hn => ?_) hf
    obtain ⟨k, born, s', hh, kids, rfl, g⟩ := h.each n hn
    exact ⟨k, born, s', hh, kids, rfl, fun x hx => find_srcL s body _ 0 _ kids x g hx⟩
  | .comp props script body, L, env, _, x, h, hf => by
    obtain ⟨born, pres, ns, lates, rfl, _, h2, _, _, h⟩ := h
    simp only [Nd.find, Option.or_eq_some_iff] at hf
    simp only [effsAll, List.mem_append]
    rcases hf with hf | ⟨_, hf⟩
    · exact .inr (find_srcL s body L 0 _ ns x h hf)
    · exact .inl (.inr (lates_src h2 (List.mem_of_find?_eq_some hf)))

theorem find_srcL (s : Spec) {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (x : ENd),
    GoodL u S ts L i env ns → findL s ns = some x → srcOf x.spec ∈ effsAllL ts
  | [], _, _, _, _, _, h, hf => by rw [GoodL] at h; subst h; cases hf
  | t :: ts, L, i, env, _, x, h, hf => by
    obtain ⟨n, ns, rfl, h1, h2⟩ := h
    simp only [findL, Option.or_eq_some_iff] at hf
    simp only [effsAllL, List.mem_append]
    rcases hf with hf | ⟨_, hf⟩
    · exact .inl (find_src s t _ env n x h1 hf)
    · exact .inr (find_srcL s ts L (i + 1) env ns x h2 hf)
end

theorem runB_again {t : Tm} {b : Blk} (hb : ∀ k, b.body k ∈ bodies t) (ea : Option Nat) (L : Path) (env : Env) (born : Nat) (r : Rec) (items : List Nd) (S : Sto) :
    Again t ((runB true ea b L env born r items S).evs.map lab) :=
  ⟨_, b.body, _, (keys_nodup b (Pkg00Front22.run r.e S).2.1.v).filter _, hb, by
    simp only [runB, ite_true, List.append_nil]
    exact item_create b L env r.e _ _ _ _⟩

/-- A re-run of a block that has its branches in the list `bs`. -/
def AgainB (bs : List (List Tm)) (E : List Lab) : Prop := ∃ (ks : List Nat) (f : Nat → List Tm) (C : List Nat), ks.Nodup ∧ (∀ k, f k ∈ bs) ∧
  Each (fun k => (ordL (f k)).create) ks E C

theorem AgainB.mono {bs bs' : List (List Tm)} (h : ∀ b ∈ bs, b ∈ bs') {E : List Lab} : AgainB bs E → AgainB bs' E
  | ⟨ks, f, C, h1, h2, h3⟩ => ⟨ks, f, C, h1, fun k => h _ (h2 k), h3⟩

theorem items_again {bs : List (List Tm)} (k : BName) (S : Sto) : ∀ (items : List Nd) (q : Res (List Nd)),
    (∀ n ∈ items, ∃ k' born s h kids, n = .item k' born s h kids ∧ ∀ q, stpL (some k) S kids = some q → AgainB bs (q.evs.map lab)) →
    stpL (some k) S items = some q → AgainB bs (q.evs.map lab)
  | [], _, _, h => by simp [stpL] at h
  | n :: items, q, hi, h => by
    simp only [stpL] at h
    split at h
    · rename_i q0 h1; cases h
      obtain ⟨k', born, s, hh, kids, rfl, g⟩ := hi n (by simp)
      simp only [stp] at h1
      split at h1
      · cases h1
      · obtain ⟨q1, h2, rfl⟩ := Option.map_eq_some_iff.mp h1; exact g q1 h2
    · obtain ⟨q1, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact items_again k S items q1 (fun n hn => hi n (by simp [hn])) h2

mutual
/-- A step of RunEagerBlocks re-runs a block of the source. -/
theorem stp_again (k : BName) {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd) (q : Res Nd), Good u S t L env n → stp (some k) S n = some q →
    AgainB (bodies t) (q.evs.map lab)
  | .text _, _, _, _, _, h, hs => by obtain ⟨r, rfl, _⟩ := h; simp [stp] at hs
  | .el _ _ _ kids, L, env, _, q, h, hs => by
    obtain ⟨rs, ns, rfl, _, h⟩ := h
    simp only [stp, Option.isSome_some, ite_true] at hs
    obtain ⟨q1, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact stp_againL k kids L 0 env ns q1 h h2
  | .ifb c a b, L, env, _, q, h, hs => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    simp only [stp, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs
      exact runB_again (t := .ifb c a b) (fun k => by simp only [Blk.body, bodies]; split <;> simp) _ _ _ _ _ _ _
    · obtain ⟨q1, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
      refine items_again k S items q1 (fun n hn => ?_) h2
      obtain ⟨k', born, s', hh, kids, rfl, g⟩ := h.each n hn
      refine ⟨k', born, s', hh, kids, rfl, fun q hq => ?_⟩
      split at g
      · exact (stp_againL k a _ 0 env kids q g hq).mono fun b hb => by simp [bodies, hb]
      · exact (stp_againL k b _ 0 env kids q g hq).mono fun b hb => by simp [bodies, hb]
  | .each keyed c body, L, env, _, q, h, hs => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    simp only [stp, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs
      exact runB_again (t := .each keyed c body) (fun k => by simp [Blk.body, bodies]) _ _ _ _ _ _ _
    · obtain ⟨q1, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
      refine items_again k S items q1 (fun n hn => ?_) h2
      obtain ⟨k', born, s', hh, kids, rfl, g⟩ := h.each n hn
      exact ⟨k', born, s', hh, kids, rfl, fun q hq => (stp_againL k body _ 0 _ kids q g hq).mono fun b hb => by simp [bodies, hb]⟩
  | .comp props script body, L, env, _, q, h, hs => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h⟩ := h
    simp only [stp, Option.isSome_some, ite_true] at hs
    split at hs
    · rename_i q1 h2; cases hs; exact stp_againL k body L 0 _ ns q1 h h2
    · cases hs

theorem stp_againL (k : BName) {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd) (q : Res (List Nd)),
    GoodL u S ts L i env ns → stpL (some k) S ns = some q → AgainB (bodiesL ts) (q.evs.map lab)
  | [], _, _, _, _, _, h, hs => by rw [GoodL] at h; subst h; simp [stpL] at hs
  | t :: ts, L, i, env, _, q, h, hs => by
    obtain ⟨n, ns, rfl, h1, h2⟩ := h
    simp only [stpL] at hs
    split at hs
    · rename_i q0 h3; cases hs
      exact (stp_again k t _ env n q0 h1 h3).mono fun b hb => by simp [bodiesL, hb]
    · obtain ⟨q1, h3, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact (stp_againL k ts L (i + 1) env ns q1 h2 h3).mono fun b hb => by simp [bodiesL, hb]
end

/-! ## User effects -/

theorem eloop_order {t : Tm} : ∀ (n : Nat) (o : List BName) {m : M}, Inv true t m → Agains t ((eloop n o m).2.map lab)
  | 0, _, _, _ => .nil
  | n + 1, o, m, h => by
    simp only [eloop]
    split
    · exact .nil
    · split
      · exact .nil
      rename_i q hq
      rw [List.map_append]
      exact .step (stp_again _ t [] [] m.t q h.good hq) (eloop_order n _ (inv_sync (step_inv (p := .user) h hq fun _ => rfl)))

theorem turn_order {t : Tm} {m : M} (h : Inv true t m) (s : Spec) : Turn t s.l ((turn m s).2.map lab) := by
  cases hf : m.t.find s with
  | none => left; simp only [turn, hf]; rfl
  | some x =>
    obtain ⟨hx, hs⟩ := find_mem s t [] [] m.t x h.good hf
    have hm := find_src s t [] [] m.t x h.good hf
    obtain ⟨d1, d2, _⟩ := dec_ok h.wf hx.known
    have hk : s.k ≠ .pre := fun hk => by have := hx.kind.mp (hs ▸ hk); cases this
    have he : x.e = fnExp s.fn := by rw [← hs]; rfl
    cases hd : (dec x.e x.x m.S).2 with
    | false => left; simp only [turn, hf, hd, Bool.false_eq_true, ite_false]; rfl
    | true =>
      by_cases hk' : s.k = .destroy
      · left; simp only [turn, hf, hd, hk', ite_true]; rfl
      · right
        have d1 := d1.then (sync_step (dec x.e x.x m.S).1 m.t)
        have hw1 := d1.wf h.wf
        let S := (dec x.e x.x m.S).1.sync m.t
        obtain ⟨f1, f2, f3, _⟩ := runFn_ok (some s.t) true s.fn S hw1
        let r := runFn (some s.t) true s.fn S
        let ds := if s.k = .user then r.deps else []
        let t' := m.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)
        let l := eloop ((t'.size + 1) * (t'.size + 1)) (S.eager r.ws) ⟨r.S.sync t', t'⟩
        have hturn : (turn m s).2 = x.stop ++ .run s.t s.l m.t.dom :: r.evs ++ l.2 := by
          simp only [turn, hf, hd, hk', ite_true, ite_false]; rfl
        have h1 : Inv true t ⟨r.S, t'⟩ := by
          refine inv_map h (f1.wf hw1) (with_ok (mark_after hw1 d1 f1) hk ?_) fun c ha hc => ?_
          · refine ⟨by simp [hk], fun d hd => ?_, fun _ => rfl, fun q => self_ok (keep_clean (q.2 rfl)), fun _ => ⟨_, hw1, f1.grow, by simp only [depsOf, hk, ite_false]; rfl⟩⟩
            by_cases hu : s.k = .user
            · exact f2 d (by simpa only [ds, hu, ite_true] using hd)
            · simp only [ds, hu, ite_false] at hd; cases hd
          · rw [keep_gets f1 f3 c ha hc, src_kept d1 hc (by simp)]
        have he := eloop_order ((t'.size + 1) * (t'.size + 1)) (S.eager r.ws) (inv_sync h1)
        rw [hs] at hm
        refine ⟨srcOf s, hm, rfl, _, he, ?_⟩
        rw [hturn]
        simp only [List.map_append, List.map_cons, r, logs_fn]
        unfold ENd.stop
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rw [hs] at hc ⊢
          exact .inr ⟨hc.2, rfl⟩
        · exact .inl rfl

theorem turns_order {t : Tm} : ∀ (ss : List Spec) {m : M}, Inv true t m → Turns t (lbls ss) ((turns ss m).2.map lab)
  | [], _, _ => rfl
  | s :: ss, m, h => by
    simp only [turns, List.map_append]
    exact ⟨_, _, rfl, turn_order h s, turns_order ss (turn_ok h s).1⟩

/-! ## The commit -/

theorem items_com {f : Nat → Order} : ∀ (items : List Nd), (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ (f k).com ((comL kids).1.map lab)) →
    Each (fun k E (C : List Nat) => ((f k).com E ∨ E = []) ∧ C = []) (items.map Nd.key) ((comL items).1.map lab) []
  | [], _ => ⟨rfl, rfl⟩
  | n :: items, hi => by
    obtain ⟨k, born, s, hh, kids, rfl, g⟩ := hi n (by simp)
    refine ⟨_, _, [], [], by simp only [comL, List.map_append]; rfl, rfl, ⟨?_, rfl⟩, items_com items fun n hn => hi n (by simp [hn])⟩
    simp only [comN]; split
    · exact .inr rfl
    · exact .inl g

theorem blk_com {f : Nat → Order} {b : Blk} {L : Path} {env : Env} {n : Nat} {p : Bool} {r : Rec} {items : List Nd} (hd : (items.map Nd.key).Nodup)
    (hi : ∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ (f k).com ((comL kids).1.map lab) ∧ (f k).del ((stopL kids).map lab)) :
    blockCom f ((comN (.blk b L env n p r items)).1.map lab) := by
  have h2 := items_com (f := f) items fun n hn => by obtain ⟨k, born, s, h, kids, e, g, _⟩ := hi n hn; exact ⟨k, born, s, h, kids, e, g⟩
  cases p with
  | false => exact ⟨[], _, [], _, List.nil_sublist _, hd, ⟨rfl, rfl⟩, h2, rfl⟩
  | true =>
    refine ⟨_, _, _, _, (List.filter_sublist (p := fun n => !(b.keys r.v.v).contains n.key)).map _, hd,
      items_del (f := f) (items.filter fun n => !(b.keys r.v.v).contains n.key) fun n hn => ?_, h2, by simp only [comN, ite_true, List.map_append]⟩
    obtain ⟨k, born, s, h, kids, e, _, g⟩ := hi n (List.mem_filter.mp hn).1; exact ⟨k, born, s, h, kids, e, g⟩

mutual
theorem com_order {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → (ordA.tm t L env).com ((comN n).1.map lab)
  | .text _, _, _, _, h => by obtain ⟨r, rfl, _⟩ := h; rfl
  | .el _ _ _ kids, L, env, _, h => by obtain ⟨rs, ns, rfl, _, h⟩ := h; exact com_orderL kids L 0 env ns h
  | .ifb c a b, L, env, _, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine blk_com (sel_keys h.sel h.each) fun n hn => ?_
    obtain ⟨k, born, s, hh, kids, rfl, g⟩ := h.each n hn
    refine ⟨k, born, s, hh, kids, rfl, ?_⟩
    split at g
    · rename_i hk; subst hk; exact ⟨com_orderL a _ 0 env kids g, stop_delL a _ 0 env kids g⟩
    · rename_i hk; simp only [hk, ite_false]; rw [ordL_eq, ← ordL_eq b (L ++ [k]) 0 env]
      exact ⟨com_orderL b _ 0 env kids g, stop_delL b _ 0 env kids g⟩
  | .each keyed c body, L, env, _, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine blk_com (sel_keys h.sel h.each) fun n hn => ?_
    obtain ⟨k, born, s, hh, kids, rfl, g⟩ := h.each n hn
    exact ⟨k, born, s, hh, kids, rfl, com_orderL body _ 0 _ kids g, stop_delL body _ 0 _ kids g⟩
  | .comp props script body, L, env, _, h => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h⟩ := h; exact com_orderL body L 0 _ ns h

theorem com_orderL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns →
    (ordA.tms ts L i env).com ((comL ns).1.map lab)
  | [], _, _, _, _, h => by rw [GoodL] at h; subst h; rfl
  | t :: ts, L, i, env, _, h => by
    obtain ⟨n, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, by simp only [comL, List.map_append], com_order t _ env n h1, com_orderL ts L (i + 1) env ns h2⟩
end

/-! ## Batches and flushes -/

theorem rounds_order {t : Tm} : ∀ (n : Nat) {m : M}, Inv false t m → ∃ C, Gets [] C (rounds n m).1.coll ∧ Travs t ((rounds n m).1.evs.map lab) (lbls C)
  | 0, m, _ => ⟨[], ⟨[], .slnil, rfl, by simp⟩, .last (.inr ⟨rfl, rfl⟩)⟩
  | n + 1, m, h => by
    obtain ⟨C, h1, h2⟩ := round_order h
    have h2 : (ordA.tm t [] []).tr ((round m).evs.map lab) (lbls C) ∨ ((round m).evs.map lab = [] ∧ lbls C = []) :=
      h2.imp id fun h => ⟨by rw [h.1]; rfl, by rw [h.2]; rfl⟩
    simp only [rounds]
    split
    · obtain ⟨C', g1, g2⟩ := rounds_order n (round_ok h).1
      exact ⟨C', g1, by rw [List.map_append]; exact .more h2 g2⟩
    · exact ⟨C, h1, .last h2⟩

/-- **The order of a batch** (sec-processbatch). -/
theorem batch_order {t : Tm} {k : Nat} {m : M} (h : Inv true t m) : ((batch k m).2 = true → Batch t ((batch k m).1.2.map lab)) ∧
    ((batch k m).2 = false → ∃ C, Travs t ((batch k m).1.2.map lab) C) := by
  have h0 : Inv false t ⟨m.S, m.t.map openM⟩ := inv_map h h.wf (open_ok _) fun _ _ _ => rfl
  obtain ⟨g1, _, _⟩ := rounds_ok k h0
  obtain ⟨C, ⟨C', c1, c2, c3⟩, c4⟩ := rounds_order k h0
  simp only [batch]
  split
  · refine ⟨fun _ => ?_, by simp⟩
    have h1 := inv_sync (⟨g1.wf, com_good t [] [] _ g1.good⟩ :
      Inv false t ⟨(rounds k ⟨m.S, m.t.map openM⟩).1.m.S, (comN (rounds k ⟨m.S, m.t.map openM⟩).1.m.t).2⟩)
    refine ⟨_, _, _, _, lbls (rounds k ⟨m.S, m.t.map openM⟩).1.coll, c4, com_order t [] [] _ g1.good, ?_, fun l hl => ?_, turns_order _ (inv_true h1), by
      simp only [List.map_append]⟩
    · rw [c2]; exact c1.map _
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨s, c3 s hs, rfl⟩
  · exact ⟨by simp, fun _ => ⟨_, c4⟩⟩

/-- **The order of a flush** (sec-flushbatch, conformance.runtime.client). -/
theorem flush_order {t : Tm} : ∀ (r k : Nat) {m : M}, Inv true t m → Flushes t (flush r k m).2 ((flush r k m).1.2.map lab)
  | _, 0, m, _ => .done
  | r, k + 1, m, h => by
    simp only [flush]
    split
    · split
      · rename_i hb
        rw [List.map_append]
        exact .next ((batch_order h).1 hb) (flush_order _ k (batch_inv h))
      · rename_i hb
        have hb : (batch r m).2 = false := by simpa using hb
        rw [hb]
        obtain ⟨C, hc⟩ := (batch_order h).2 hb
        exact .cut hc
    · exact .done

/-! ## Operations -/

theorem fire_logs (n : Nd) (e : Pkg00Front23.Event) (S : Sto) : ∀ x ∈ (n.fire e S).evs.map lab, ∃ l, x = .log l := by
  have : ∀ (as : List CAct) (x : Lab), x ∈ fnLogs as → ∃ l, x = .log l := fun as => by
    induction as with
    | nil => intro x h; cases h
    | cons a as ih =>
      intro x h
      cases a <;> simp only [fnLogs] at h
      case log l e => exact (List.mem_cons.mp h).elim (fun h => ⟨l, h⟩) (ih x)
      all_goals exact ih x h
  intro x hx
  rw [show (n.fire e S).evs.map lab = fnLogs _ from logs_fn _ _ _ _] at hx
  exact this _ x hx

/-- **The order of an operation** (sec-effect-ordering), also when a flush throws. -/
theorem op_order {t : Tm} {x : StT} (h : StOk t x.s) (o : Op) : OpOrd t o (opRunT o x).threw ((opRunT o x).evs.map lab) := by
  unfold opRunT
  split
  · rename_i hi
    simp only [Bool.and_eq_true] at hi
    cases o <;> first | (cases hi.2; done) | exact .done
  · have key : OpOrd t o (!(opRun o x.s).2) ((opRun o x.s).1.2.map lab) := by
      cases ht : x.s.tree with
      | none => cases o <;> simp only [opRun, ht] <;> first | exact .done | exact .inl rfl | (intro x h; cases h)
      | some n =>
        have hi := h.2 n ht
        cases o with
        | click i => simp only [opRun, ht]; exact fire_logs n _ _
        | event e => simp only [opRun, ht]; exact fire_logs n _ _
        | write y v => simp only [opRun, ht]; intro x h; cases h
        | flush k => simp only [opRun, ht, OpOrd, Bool.not_not]; exact flush_order k k hi
        | unmount => simp only [opRun, ht]; exact .inr (stop_del t [] [] n hi.good)
    dsimp only
    split
    · rename_i hr; rw [hr] at key; exact key
    · rename_i hr
      have hr : (opRun o x.s).2 = false := by simpa using hr
      rw [hr] at key; exact key

/-- The side effects of the steps of a trace. -/
inductive Steps (t : Tm) : List Op → List Seen → Prop where
  | nil : Steps t [] []
  | cons {o : Op} {os : List Op} {s : Seen} {ss : List Seen} : OpOrd t o s.threw (s.evs.map lab) → Steps t os ss → Steps t (o :: os) (s :: ss)

theorem ops_order {t : Tm} : ∀ (os : List Op) {x : StT}, StOk t x.s → Steps t os (runOpsT os x).2
  | [], _, _ => .nil
  | o :: os, _, h => .cons (op_order h o) (ops_order os (opT_ok h o))

/-- **The order of effects of a component on the client, for its source text** (conformance.runtime.client, sec-effect-ordering): creation runs
    scripts and content in document order, and each operation, a flush that throws included, has the order that `OpOrd` gives. -/
theorem client_order (p : App) (os : List Op) : ∃ s ss, (runClientT p os).2 = s :: ss ∧ (∃ C, (ordA.tm p.tm [] []).create (s.evs.map lab) C) ∧
    Steps p.tm os ss :=
  ⟨_, _, rfl, ⟨_, inst_create p.tm [] [] .empty⟩, ops_order os (mount_ok p)⟩

/-- **The order of effects of a component that is hydrated** on the nodes that the server's output has (conformance.profile.hydration): what a
    created component has. -/
theorem hydrate_order (M : Markers) (p : App) (pre post : List (DNode Unit)) (hpre : ∀ n ∈ pre, n ≠ .comment (M.opening .root))
    (os : List Op) (hs : List (List (DNode Unit)) := []) : ∃ r s ss,
    runHydrateT M p (pre ++ Pkg00Front22.bodyNodes M p ++ post) os (Pkg00Front22.headPieces M p ++ hs) = some r ∧ r.2 = s :: ss ∧
      (∃ C, (ordA.tm p.tm [] []).create (s.evs.map lab) C) ∧ Steps p.tm os ss := by
  obtain ⟨C, h1, -⟩ := Pkg00Front22.hyd_ok M p.tm [] [] .empty
  have h1 := h1 (.comment M.close :: post) hs
  simp only [curOf] at h1
  have hh : Pkg00Front22.hydrateApp M p (pre ++ Pkg00Front22.bodyNodes M p ++ post) (Pkg00Front22.headPieces M p ++ hs) =
      some (⟨(Pkg00Front22.mountApp p).1.S, (Pkg00Front22.mountApp p).1.tree, C, pre ++ [.comment (M.opening .root)], .comment M.close :: post⟩,
        (Pkg00Front22.mountApp p).2) := by
    unfold Pkg00Front22.hydrateApp Pkg00Front22.bodyNodes Pkg00Front22.headPieces Pkg00Front22.outNodes rootOut
    simp only [List.append_assoc, List.cons_append, List.nil_append, live_comment, head_comment, Pkg00Front23.liveL_append, Pkg00Front23.headL_append,
      Pkg00Front23.liveL, Pkg00Front23.piecesL, Pkg00Front23.liveN, Pkg00Front23.piecesN, List.append_nil, findRoot_ok M pre _ hpre, h1, claimC_cons,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Pkg00Front22.mountApp]
  refine ⟨_, _, _, by unfold runHydrateT; rw [hh]; rfl, rfl, ⟨_, inst_create p.tm [] [] .empty⟩, ops_order os ⟨(mount_ok p).1, (mount_ok p).2⟩⟩

end SvelteSSR.Pkg00Front24
