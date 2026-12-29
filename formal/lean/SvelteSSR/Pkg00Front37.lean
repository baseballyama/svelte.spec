/-
  Annex D.7 (SvelteSSR), work package 00-front-37: the output of the server for other values is claimed by every tree that the machine can have
  (hydrate.text.repair, hydrate.attribute.repair, if.hydrate.mismatch, each.hydrate.count, await.hydrate.mismatch, conformance.profile.hydration).

  `other_server` of package 00-front-31 says it for the tree that creation makes. While a component of the joined language is hydrated, its tree changes: boundaries take
  exceptions, an `{#await}` learns whether its value is a thenable, a `$effect.pre` writes state, and what is behind it is created afterwards. What stays is `Good` of package
  00-front-22: the tree represents the template in the store. `good_server` needs only that, and that no block waits for the commit of a batch (`Nd.pends`).
-/
import SvelteSSR.Pkg00Front31Other
import SvelteSSR.Pkg00Front34Start

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env Ev Exp CE propEnv scriptEnv itemOf keysOf closeOn)
open SvelteSSR.Pkg00Front22 (Nd Rec Sto Good GoodL BI RI Blk pendsL srv srvL srvKeys Sel)
open SvelteSSR.Pkg00Front24 (NN NCur AOut claimM Claims Stop glue plain_cons claimM_plain stop_com isHtml)
open SvelteSSR.Pkg00Front28 (repair repairL repairI skipTo make tidyN tidyL isItem item_close)
open SvelteSSR.Pkg00Front31

set_option autoImplicit false

/-! ## The branches of a block that does not wait -/

/-- The branches of a block that does not wait for a commit: those of the keys, in their order, in the document. -/
theorem items_done {u : Bool} {S : Sto} {b : Blk} {L : Path} {e : CE} {G : Nat → List Nd → Prop} {r : Rec} {items : List Nd} (h : BI u S b L e G false r items) :
    items.map Nd.hd = (b.keys r.v.v).map fun k => (k, true, false) := h.sel.done rfl

/-- One of them. -/
def IsBr (G : Nat → List Nd → Prop) (n : Nd) : Prop := ∃ k born kids, n = .item k born true false kids ∧ G k kids

theorem items_br {u : Bool} {S : Sto} {b : Blk} {L : Path} {e : CE} {G : Nat → List Nd → Prop} {r : Rec} {items : List Nd} (h : BI u S b L e G false r items) :
    ∀ n ∈ items, IsBr G n := fun n hn => by
  obtain ⟨k, born, s, hh, kids, rfl, hG⟩ := h.each n hn
  have : (Nd.item k born s hh kids).hd ∈ items.map Nd.hd := List.mem_map_of_mem hn
  rw [items_done h] at this
  obtain ⟨j, -, hj⟩ := List.mem_map.mp this
  simp only [Nd.hd, Prod.mk.injEq] at hj
  obtain ⟨rfl, rfl, rfl⟩ := hj
  exact ⟨_, _, _, rfl, hG⟩

/-- The branch of an `{#if}` block. -/
theorem if_one {u : Bool} {S : Sto} {a b : List Tm} {L : Path} {e : CE} {G : Nat → List Nd → Prop} {r : Rec} {items : List Nd} (h : BI u S (.ifb a b) L e G false r items) :
    ∃ born kids, items = [.item (if r.v.v.truthy then 0 else 1) born true false kids] ∧ G (if r.v.v.truthy then 0 else 1) kids := by
  have h1 := items_done h
  have h2 := items_br h
  clear h
  simp only [Blk.keys, List.map_cons, List.map_nil] at h1
  match items, h1, h2 with
  | [], h1, _ => simp at h1
  | _ :: _ :: _, h1, _ => simp at h1
  | [n], h1, h2 =>
    obtain ⟨k, born, kids, rfl, hG⟩ := h2 n List.mem_cons_self
    simp only [List.map_cons, List.map_nil, Nd.hd, List.cons.injEq, Prod.mk.injEq, and_true] at h1
    subst h1
    exact ⟨born, kids, rfl, hG⟩

theorem pends_mem : ∀ {ns : List Nd}, pendsL ns = false → ∀ n ∈ ns, n.pends = false
  | [], _, _, h => by cases h
  | m :: ns, h, n, hn => by
    simp only [pendsL, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact pends_mem h.2 n hn

/-! ## The claims -/

theorem glue_good {u : Bool} {S : Sto} (g : Bool) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns → glue g ns = glueT env g ts
  | [], _, _, _, ns, h => by subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    have ih := glue_good g ts L (i + 1) env ns' h2
    cases t with
    | text e => obtain ⟨r, rfl, h⟩ := h1; simp only [glue, glueT, h.same]
    | el tag as click kids =>
      obtain ⟨rs, ks, rfl, -, h3⟩ := h1
      have hk : ks.isEmpty = kids.isEmpty := by
        cases kids with
        | nil => have : ks = [] := h3; subst this; rfl
        | cons k kids => obtain ⟨n, ns, rfl, -⟩ := h3; rfl
      simp only [glue, glueT, ih, hk]
    | ifb c a b => obtain ⟨_, _, _, _, rfl, -⟩ := h1; rfl
    | each keyed c body => obtain ⟨_, _, _, _, rfl, -⟩ := h1; rfl
    | comp props script body => obtain ⟨_, _, _, _, rfl, -⟩ := h1; rfl

/-- **Other items of an `{#each}` block** (each.hydrate.count), for any items of the client. -/
theorem good_items {M : Markers} (hM : M.OK) {f : Nat → Sto → Sto × List (DNode Unit)} (hk : ∀ k S, Skips M (liveL true (f k S).2) ∧ piecesL true (f k S).2 = []) :
    ∀ (items : List Nd), (∀ n ∈ items, isItem n = true ∧ ∀ k' S', Claims true (repair M false n) ((f k' S').2 ++ [.comment M.sep])) →
      ∀ (ks' : List Nat) (S' : Sto) (c : NCur) (rest : List (DNode Unit)), Pkg00Front24.plainL c.here = liveL true (itemsOut M (srvKeys f ks' S').2) ++ .comment M.close :: rest →
      ∃ o i l, repairI M items c = some o ∧ skipTo M 0 o.rest.here = some (.com i M.close :: l) ∧ Pkg00Front24.plainL l = rest ∧ o.rest.heads.map Pkg00Front24.plainL = c.heads.map Pkg00Front24.plainL
  | [], _, ks', S', c, rest, h => by
    obtain ⟨l, h1, h2⟩ := (skips_keys hM hk ks' S').1 c.here _ h
    obtain ⟨n, l', rfl, p1, p2⟩ := plain_cons h1
    cases n with
    | com i d =>
      simp only [NN.plain, DNode.comment.injEq] at p1; subst p1
      exact ⟨_, i, l', rfl, by rw [h2 0]; simp [skipTo], p2, rfl⟩
    | text i d => cases p1
    | el i ns n as cs => cases p1
  | m :: items, hi, [], S', c, rest, h => by
    simp only [srvKeys, itemsOut, liveL, List.nil_append] at h
    obtain ⟨n, l', hc, p1, p2⟩ := plain_cons h
    cases n with
    | com i d =>
      simp only [NN.plain, DNode.comment.injEq] at p1; subst p1
      refine ⟨_, i, l', by simp only [repairI, hc, claimM, ite_true, Option.isSome_some]; rfl, ?_, p2, rfl⟩
      simp only [make, hc, skipTo, ite_true]
    | text i d => cases p1
    | el i ns n as cs => cases p1
  | m :: items, hi, k' :: ks', S', c, rest, h => by
    simp only [srvKeys, itemsOut] at h
    rw [show (f k' S').2 ++ .comment M.sep :: itemsOut M (srvKeys f ks' (f k' S').1).2 = ((f k' S').2 ++ [.comment M.sep]) ++ itemsOut M (srvKeys f ks' (f k' S').1).2 by simp,
      liveL_append, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := hi m List.mem_cons_self
    obtain ⟨x, a1, a2, a3⟩ := h2 k' S' c _ (c.heads.map Pkg00Front24.plainL) (fun hh => by cases hh) h (by rw [headL_append, (hk k' S').2]; rfl)
    have hc : claimM M.close c.here = none := item_close hM h1 a1
    obtain ⟨y, i, l, b1, b2, b3, b4⟩ := good_items hM hk items (fun n hn => hi n (List.mem_cons_of_mem _ hn)) ks' (f k' S').1 x.rest rest a2
    refine ⟨_, i, l, by simp only [repairI, hc, Option.isSome_none, Bool.false_eq_true, ite_false, a1, b1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b2, b3, b4.trans a3⟩

mutual
/-- **The output of the server for other values, and the tree of any state** (sec-hydration-repairs, conformance.profile.hydration): from the nodes that the server renders for a template
    node, in any scope and with any store and place, `repair` claims exactly these nodes for every tree that represents the template node and has no block that waits for a commit: other
    texts, attributes, branches and items are repaired. -/
theorem good_server {M : Markers} (hM : M.OK) {u : Bool} {S : Sto} : ∀ (t : Tm) (b g : Bool) (L L' : Path) (env env' : Env) (S' : Sto) (n : Nd), steadyN b t = true → (b = false → g = false) →
    EnvOK env → EnvOK env' → Good u S t L env n → n.pends = false → Claims g (repair M g n) (srv M t L' env' S').2
  | .text e, b, g, L, L', env, env', S', n, h, hb, h1, h2, hn, _ => by
    simp only [steadyN, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hg := hb h.2
    subst hg
    obtain ⟨r, rfl, hr⟩ := hn
    exact other_text M (by rw [hr.same]; exact close_html h1 h.1) (close_html h2 h.1) _
  | .el (.lit s) as click kids, b, g, L, L', env, env', S', n, h, hb, h1, h2, hn, hp => by
    simp only [steadyN] at h
    obtain ⟨rs, ns, rfl, -, hk⟩ := hn
    simp only [srv, Pkg00Front11.TagName.name]
    refine other_el M g s _ _ _ _ (good_serverL hM kids _ _ L L' 0 0 env env' _ ns h (fun hh => ?_) h1 h2 hk hp)
    cases hx : decide (s.name ≠ headTag) && special s.name.toList with
    | false => rfl
    | true => rw [hx] at hh; exact hb hh
  | .el (.item _) _ _ _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | .ifb c a b, _, g, L, L', env, env', S', n, h, _, h1, h2, hn, hp => by
    simp only [steadyN, Bool.and_eq_true] at h
    obtain ⟨born, p, r, items, rfl, hi⟩ := hn
    simp only [Nd.pends, Bool.or_eq_false_iff] at hp
    obtain ⟨rfl, hp⟩ := hp
    obtain ⟨born', kids, rfl, hG⟩ := if_one hi
    have hp : pendsL kids = false := by simpa [pendsL, Nd.pends] using hp
    simp only [srv]
    generalize (Pkg00Front22.newRec "" (c.close env') S').2.v.v.truthy = t'
    generalize r.v.v.truthy = t at hG ⊢
    cases t <;> cases t' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hG ⊢
    · exact other_if hM g false false _ a b L env _ _ (fun _ => good_serverL hM b false false _ _ 0 0 env env' _ _ h.2 id h1 h2 hG hp) (skips_srvL hM b _ 0 env' _ h.1.1.2 h2)
    · exact other_if hM g false true _ a b L env _ _ (fun hh => by cases hh) (skips_srvL hM a _ 0 env' _ h.1.1.1 h2)
    · exact other_if hM g true false _ a b L env _ _ (fun hh => by cases hh) (skips_srvL hM b _ 0 env' _ h.1.1.2 h2)
    · exact other_if hM g true true _ a b L env _ _ (fun _ => good_serverL hM a false false _ _ 0 0 env env' _ _ h.1.2 id h1 h2 hG hp) (skips_srvL hM a _ 0 env' _ h.1.1.1 h2)
  | .each keyed e body, _, g, L, L', env, env', S', n, h, _, h1, h2, hn, hp => by
    simp only [steadyN, Bool.and_eq_true] at h
    obtain ⟨born, p, r, items, rfl, hi⟩ := hn
    simp only [Nd.pends, Bool.or_eq_false_iff] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hsk := fun k S => skips_srvL hM body (L' ++ [k]) 0 (env' ++ [itemOf L' keyed (e.close env') k]) S h.1 (env_item h2 L' keyed _ k)
    have hx := good_items hM
      (f := fun k S => srvL M body (L' ++ [k]) 0 (env' ++ [itemOf L' keyed (e.close env') k])
        (Pkg00Front22.putVar ((Blk.each keyed body).var L' (e.close env') k) (Pkg00Front22.newRec "" (e.close env') S').2.v k S).1) (fun k S => hsk k _) items
      (fun m hm => by
        have hq := pends_mem hp m hm
        obtain ⟨k, bo, kids, rfl, hG⟩ := items_br hi m hm
        have hq : pendsL kids = false := by simpa [Nd.pends] using hq
        exact ⟨rfl, fun k' S' => other_item M false k _ false (good_serverL hM body false false _ _ 0 0 _ _ _ _ h.2 id (env_item h1 L keyed _ k) (env_item h2 L' keyed _ k') hG hq)⟩)
    simp only [srv]
    intro c rest hs hg e1 e2
    rw [show ∀ xs : List (DNode Unit), rootOut M .each xs = .comment (M.opening .each) :: (xs ++ [M.close].map .comment) from fun _ => rfl] at e1 e2
    rw [live_block] at e1
    rw [pieces_block, (skips_keys hM (fun k S => hsk k _) _ _).2, List.nil_append] at e2
    obtain ⟨o, a1, a2⟩ := claimM_plain e1
    obtain ⟨x, i, l, b1, b2, b3, b4⟩ := hx (keysOf keyed (Pkg00Front22.newRec "" (e.close env') S').2.v.v) (Pkg00Front22.newRec "" (e.close env') S').1 ⟨o.2, c.heads⟩ rest (by rw [a2]; simp)
    have hcl : claimM M.close (.com i M.close :: l) = some (.com i M.close, l) := by simp [claimM]
    refine ⟨_, by simp only [repair, Pkg00Front28.shut, a1, b1, b2, hcl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b3, b4.trans e2⟩
  | .comp props script body, _, g, L, L', env, env', S', n, h, _, h1, h2, hn, hp => by
    simp only [steadyN, Bool.and_eq_true] at h
    obtain ⟨born, pres, ns, lates, rfl, -, -, -, -, hk⟩ := hn
    simp only [srv]
    exact other_inst M g L _ _ _ (good_serverL hM body false false L L' 0 0 _ _ _ ns h.2 id (env_script L script (env_props h1 h.1)) (env_script L' script (env_props h2 h.1)) hk hp)

/-- `good_server` for a fragment. -/
theorem good_serverL {M : Markers} (hM : M.OK) {u : Bool} {S : Sto} : ∀ (ts : List Tm) (b g : Bool) (L L' : Path) (i i' : Nat) (env env' : Env) (S' : Sto) (ns : List Nd), steadyL b ts = true →
    (b = false → g = false) → EnvOK env → EnvOK env' → GoodL u S ts L i env ns → pendsL ns = false → Claims g (repairL M g ns) (srvL M ts L' i' env' S').2
  | [], _, _, _, _, _, _, _, _, _, ns, _, _, _, _, hn, _ => by subst hn; exact fun c rest hs _ h1 h2 => ⟨_, rfl, h1, h2⟩
  | t :: ts, b, g, L, L', i, i', env, env', S', ns, h, hb, h1, h2, hn, hp => by
    simp only [steadyL, Bool.and_eq_true] at h
    obtain ⟨n, ns, rfl, n1, n2⟩ := hn
    simp only [pendsL, Bool.or_eq_false_iff] at hp
    have hS := (Pkg00Front22.hyd_ok M t (L' ++ [i']) env' S').choose_spec.2
    have hgl := glue_good g ts L (i + 1) env ns n2
    simp only [srvL]
    intro c rest hs hg e1 e2
    simp only [liveL_append, headL_append, List.append_assoc] at e1 e2
    obtain ⟨x, a1, a2, a3⟩ := good_server hM t (!stopS b ts) (glueT env g ts) (L ++ [i]) (L' ++ [i']) env env' S' n h.1
      (fun hh => stop_glue env ts g b hb (by simpa using hh)) h1 h2 n1 hp.1 c _ _ (fun hh => by
        rw [hS]
        exact Pkg00Front24.stops_inst M ts L' (i' + 1) env' _ g (by rw [glue_inst, ← glue_same h1 h2 ts g b h.2]; exact hh) rest hg) e1 e2
    obtain ⟨y, b1, b2, b3⟩ := good_serverL hM ts b g L L' (i + 1) (i' + 1) env env' _ ns h.2 hb h1 h2 n2 hp.2 x.rest rest hs hg a2 a3
    refine ⟨_, by simp only [repairL, hgl, a1, b1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_⟩
    exact ⟨b2, b3⟩
end

/-! ## Trees that represent a template have the shape that the repairs need -/

theorem tidy_items {G : Nat → List Nd → Prop} (hG : ∀ k ns, G k ns → tidyL ns = true) : ∀ (items : List Nd), (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) →
    items.all isItem = true ∧ tidyL items = true
  | [], _ => ⟨rfl, rfl⟩
  | n :: ns, h => by
    obtain ⟨h1, h2⟩ := tidy_items hG ns fun n hn => h n (List.mem_cons_of_mem _ hn)
    obtain ⟨k, born, s, hh, kids, rfl, hk⟩ := h n List.mem_cons_self
    simp only [List.all_cons, tidyL, tidyN, isItem, h1, h2, hG k kids hk, Bool.and_self, and_self]

mutual
theorem tidy_good {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → tidyN n = true
  | .text e, L, env, n, h => by obtain ⟨r, rfl, h⟩ := h; rfl
  | .el tag as click kids, L, env, n, h => by obtain ⟨rs, ns, rfl, -, h2⟩ := h; exact tidy_goodL kids L 0 env ns h2
  | .ifb c a b, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    have := tidy_items (fun k ns hk => by
      by_cases h0 : k = 0
      · simp only [h0, ite_true] at hk; exact tidy_goodL a _ 0 env ns hk
      · simp only [h0, ite_false] at hk; exact tidy_goodL b _ 0 env ns hk) items h.each
    simp only [tidyN, this, Bool.and_self]
  | .each keyed c body, L, env, n, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    have := tidy_items (fun k ns hk => tidy_goodL body _ 0 _ ns hk) items h.each
    simp only [tidyN, this, Bool.and_self]
  | .comp props script body, L, env, n, h => by obtain ⟨born, pres, ns, lates, rfl, -, -, -, -, h5⟩ := h; exact tidy_goodL body L 0 _ ns h5

theorem tidy_goodL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns → tidyL ns = true
  | [], _, _, _, ns, h => by subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [tidyL, tidy_good t _ env n h1, tidy_goodL ts L (i + 1) env ns' h2, Bool.and_self]
end

end SvelteSSR.Pkg00Front37
