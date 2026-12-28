/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the order of one round, one batch and one flush, for the source text
  (conformance.runtime.client).

  `rest_step`: a visit of the machine is the first part of what the tree waits for. `round_order`: each iteration of step 5 of ProcessBatch
  has an order of side effects and of collected user effects that `ordA` allows for the source. `batch_order` and `client_order` put the
  rounds, the commit and the turns of the user effects of a batch together.
-/
import SvelteSSR.Pkg00Front24Visit

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## Trees that wait for nothing -/

mutual
/-- An effect outside of the skipped branches waits for its visit. -/
def todoN : Nd → Bool
  | .text r => r.x.todo
  | .el _ as _ kids => as.any (·.x.todo) || todoL kids
  | .blk _ _ _ _ _ r items => r.x.todo || todoL items
  | .item _ _ _ h kids => !h && todoL kids
  | .inst _ _ pres tpl lates => pres.any (·.x.todo) || todoL tpl || lates.any (·.x.todo)

/-- `todoN` of some node. -/
def todoL : List Nd → Bool
  | [] => false
  | n :: ns => todoN n || todoL ns
end

theorem any_map {α : Type} {f : α → α} {p : α → Bool} (h : ∀ x, p (f x) = p x) (xs : List α) : (xs.map f).any p = xs.any p := by
  rw [List.any_map]; exact congrArg (fun q => xs.any q) (funext h)

theorem any_r {m : Mk} (h : Tame m) (xs : List Rec) : (xs.map m.r).any (·.x.todo) = xs.any (·.x.todo) := any_map (p := fun r : Rec => r.x.todo) h.r xs

theorem any_e {m : Mk} (h : Tame m) (xs : List ENd) : (xs.map m.e).any (·.x.todo) = xs.any (·.x.todo) := any_map (p := fun x : ENd => x.x.todo) (fun x => (h.e x).1) xs

mutual
theorem todo_map {m : Mk} (h : Tame m) : ∀ n : Nd, todoN (n.map m) = todoN n
  | .text r => h.r r
  | .el _ as _ kids => by simp only [Nd.map, todoN, any_r h, todo_mapL h kids]
  | .blk _ _ _ _ _ r items => by simp only [Nd.map, todoN, h.b, todo_mapL h items]
  | .item _ _ _ _ kids => by simp only [Nd.map, todoN, todo_mapL h kids]
  | .inst _ _ pres tpl lates => by simp only [Nd.map, todoN, todo_mapL h tpl, any_e h]

theorem todo_mapL {m : Mk} (h : Tame m) : ∀ ns : List Nd, todoL (mapL m ns) = todoL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, todoL, todo_map h n, todo_mapL h ns]
end

theorem split_none {α : Type} {p : α → Bool} : ∀ {l : List α}, split p l = none → l.any p = false
  | [], _ => rfl
  | a :: l, h => by
    simp only [split] at h; split at h
    · cases h
    · rename_i hp; simp only [List.any_cons, hp, Bool.false_or]; exact split_none (Option.map_eq_none_iff.mp h)

theorem split_some {α : Type} {p : α → Bool} : ∀ {l a c : List α} {x : α}, split p l = some (a, x, c) → l = a ++ x :: c ∧ a.any p = false ∧ p x = true
  | [], _, _, _, h => by cases h
  | y :: l, a, c, x, h => by
    simp only [split] at h; split at h
    · rename_i hp; cases h; exact ⟨rfl, rfl, hp⟩
    · rename_i hp
      obtain ⟨⟨a', x', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨g1, g2, g3⟩ := split_some h1
      exact ⟨by rw [g1]; rfl, by simp [hp, g2], g3⟩

mutual
/-- The traversal ends when nothing waits. -/
theorem stp_none {S : Sto} : ∀ n : Nd, stp none S n = none → todoN n = false
  | .text r, h => by simpa [stp, todoN] using h
  | .el _ as _ kids, h => by
    simp only [stp, Option.isSome_none, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · rename_i hs; simp only [todoN, split_none hs, stp_noneL kids (Option.map_eq_none_iff.mp h), Bool.or_self]
  | .blk b L _ born _ r items, h => by
    simp only [stp, aims, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.true_and] at h
    split at h
    · split at h <;> cases h
    · rename_i hr; simp only [todoN, hr, stp_noneL items (Option.map_eq_none_iff.mp h)]; rfl
  | .item _ _ _ hh kids, h => by
    simp only [stp] at h
    split at h
    · rename_i hh; simp [todoN, hh]
    · simp only [todoN, stp_noneL kids (Option.map_eq_none_iff.mp h), Bool.and_false]
  | .inst _ _ pres tpl lates, h => by
    simp only [stp, Option.isSome_none, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i h3; simp only [todoN, split_none h1, split_none h3, stp_noneL tpl h2, Bool.or_self]

theorem stp_noneL {S : Sto} : ∀ ns : List Nd, stpL none S ns = none → todoL ns = false
  | [], _ => rfl
  | n :: ns, h => by
    simp only [stpL] at h
    split at h
    · cases h
    · rename_i h1; simp only [todoL, stp_none n h1, stp_noneL ns (Option.map_eq_none_iff.mp h), Bool.or_self]
end

theorem presR_none : ∀ {xs : List ENd} {E : List Lab}, xs.any (·.x.todo) = false → (presR xs E ↔ E = [])
  | [], _, _ => .rfl
  | x :: xs, E, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [presR, presR_none h.2, h.1]
    constructor
    · rintro ⟨A, B, rfl, rfl, rfl | h⟩
      · rfl
      · exact absurd h.1 (by simp)
    · rintro rfl; exact ⟨[], [], rfl, rfl, .inl rfl⟩

theorem latesR_none {xs : List ENd} (h : xs.any (·.x.todo) = false) : latesR xs = [] := by
  unfold latesR; rw [List.filter_eq_nil_iff.mpr (by simpa using h)]; rfl

mutual
theorem rest_none : ∀ (n : Nd) (E : List Lab) (C : List Spec), todoN n = false → (Rest n E C ↔ E = [] ∧ C = [])
  | .text _, _, _, _ => .rfl
  | .el _ _ _ kids, E, C, h => rest_noneL kids E C (Bool.or_eq_false_iff.mp h).2
  | .blk _ _ _ _ _ r items, E, C, h => by
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    simp only [Rest, rest_noneL items E C h2, h1, Bool.false_eq_true, false_and, or_false]
  | .item _ _ _ hh kids, E, C, h => by
    simp only [Rest]; split
    · exact .rfl
    · rename_i hh; exact rest_noneL kids E C (by simpa [todoN, hh] using h)
  | .inst _ _ pres tpl lates, E, C, h => by
    simp only [todoN, Bool.or_eq_false_iff] at h
    simp only [Rest, presR_none h.1.1, rest_noneL tpl _ _ h.1.2, latesR_none h.2]
    constructor
    · rintro ⟨_, _, _, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨[], [], [], rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem rest_noneL : ∀ (ns : List Nd) (E : List Lab) (C : List Spec), todoL ns = false → (RestL ns E C ↔ E = [] ∧ C = [])
  | [], _, _, _ => .rfl
  | n :: ns, E, C, h => by
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    simp only [RestL, rest_none n _ _ h1, rest_noneL ns _ _ h2]
    constructor
    · rintro ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨[], [], [], [], rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
end

theorem keys_quiet {f : Nat → Sto → Pkg00Front22.Made Nd} (hf : ∀ k S, todoN (f k S).n = false) : ∀ (ks : List Nat) (S : Sto), todoL (mkKeys f ks S).n = false
  | [], _ => rfl
  | k :: ks, S => by simp only [mkKeys, todoL, todo_map (tame_mark _ _ _), hf, keys_quiet hf ks, Bool.or_self]

theorem as_quiet (env : Env) : ∀ (as : List (String × Exp)) (S : Sto), (Pkg00Front22.newAs env as S).2.any (·.x.todo) = false
  | [], _ => rfl
  | a :: as, S => by simp only [Pkg00Front22.newAs, List.any_cons, as_quiet env as]; rfl

theorem sc_quiet (L : Path) : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto),
    (runSc L j env ss S).n.1.any (·.x.todo) = false ∧ (runSc L j env ss S).n.2.any (·.x.todo) = false
  | [], _, _, _ => ⟨rfl, rfl⟩
  | .state _ :: ss, j, env, S | .derived _ :: ss, j, env, S | .log _ _ :: ss, j, env, S => by simp only [runSc]; exact sc_quiet L ss _ _ _
  | .eff .pre l fn td :: ss, j, env, S => by
    have := sc_quiet L ss (j + 1) ((Stmt.eff .pre l fn td).bind L env) (runP (specOf L j env .pre l fn td) S).1
    simp only [runSc, List.any_cons, ((tame_mark _ _ _).e _).1]
    exact ⟨by rw [this.1]; rfl, this.2⟩
  | .eff .user l fn td :: ss, j, env, S | .eff .mount l fn td :: ss, j, env, S | .eff .destroy l fn td :: ss, j, env, S => by
    simp only [runSc, List.any_cons, sc_quiet L ss, Bool.or_self, and_self]

mutual
/-- New content waits for nothing. -/
theorem inst_quiet : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), todoN (Pkg00Front22.inst t L env S).n = false
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, env, S => by
    simp only [Pkg00Front22.inst, todoN, any_r (tame_mark _ _ _), as_quiet, instL_quiet kids, Bool.or_self]
  | .ifb c a b, L, env, S => by
    simp only [Pkg00Front22.inst, todoN, (tame_mark _ _ _).b, todoL]
    split <;> simp [instL_quiet a, instL_quiet b, newRec]
  | .each keyed c body, L, env, S => by
    simp only [Pkg00Front22.inst, todoN, (tame_mark _ _ _).b]
    rw [keys_quiet (fun k S => by simp only [todoN, instL_quiet body, Bool.and_false])]; rfl
  | .comp props script body, L, env, S => by
    obtain ⟨h1, h2⟩ := sc_quiet L script 0 (propEnv env props) S
    simp only [Pkg00Front22.inst, todoN, any_e (tame_mark _ _ _), h1, h2, instL_quiet body, Bool.or_self]

theorem instL_quiet : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), todoL (Pkg00Front22.instL ts L i env S).n = false
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by simp only [Pkg00Front22.instL, todoL, todo_map (tame_mark _ _ _), inst_quiet t, instL_quiet ts, Bool.or_self]
end

/-! ## A run of a block -/

/-- A branch that waits for nothing. -/
def Idle (n : Nd) : Prop := ∃ k born s kids, n = .item k born s false kids ∧ todoL kids = false

theorem items_idle (b : Blk) (L : Path) (env : Env) (e : CE) (v : V) (sh : Bool) : ∀ (ks : List Nat) (S : Sto),
    ∀ n ∈ (mkKeys (mkItem b L env e v sh) ks S).n, Idle n
  | [], _, _, h => by simp [mkKeys] at h
  | k :: ks, S, n, h => by
    simp only [mkKeys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, _, _, _, rfl, by rw [todo_mapL (tame_mark _ _ _)]; exact instL_quiet _ _ _ _ _⟩
    · exact items_idle b L env e v sh ks _ n h

theorem find_map (m : Mk) (k : Nat) : ∀ ns : List Nd, (mapL m ns).find? (fun n => n.key = k) = (ns.find? fun n => n.key = k).map (Nd.map m)
  | [] => rfl
  | n :: ns => by
    simp only [mapL, List.find?_cons, key_map]
    split
    · rfl
    · exact find_map m k ns

theorem restF_of : ∀ (ns : List Nd) (ks : List Nat) (f : Nat → List Lab × List Spec),
    (∀ k ∈ ks, ∀ n, ns.find? (fun n => n.key = k) = some n → RestS n (f k).1 (f k).2) → RestF ns ks f
  | [], _, _, _ => trivial
  | n :: ns, ks, f, h => by
    refine ⟨fun hk => h _ hk n (by simp), restF_of ns _ f fun k hk n' hn => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact h k hk.1 n' (by rw [List.find?_cons]; simp [Ne.symm hk.2, hn])

theorem restF_to : ∀ (ns : List Nd) (ks : List Nat) (f : Nat → List Lab × List Spec), RestF ns ks f →
    ∀ k ∈ ks, ∀ n, ns.find? (fun n => n.key = k) = some n → RestS n (f k).1 (f k).2
  | [], _, _, _, _, _, _, h => by simp at h
  | m :: ns, ks, f, h, k, hk, n, hn => by
    rw [List.find?_cons] at hn
    split at hn
    · rename_i he; cases hn; have he : m.key = k := by simpa using he
      subst he; exact h.1 hk
    · rename_i he
      exact restF_to ns _ f h.2 k (by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hk, fun h => by simp [h] at he⟩) n hn

theorem any_find (k : Nat) (ns : List Nd) : ns.any (fun n => n.key = k) = (ns.find? fun n => n.key = k).isSome := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.any_cons, List.find?_cons]; split <;> simp_all

theorem flat_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), flat_congr' fun b hb => h b (by simp [hb])]

theorem fmap_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), fmap_congr fun b hb => h b (by simp [hb])]

theorem pick_cons (k : Nat) (ks : List Nat) (l : List Nd) :
    pick (k :: ks) l = ((l.find? fun n => n.key = k).map Nd.show).toList ++ pick ks l := by
  unfold pick; rw [List.filterMap_cons]; cases (l.find? fun n => n.key = k) <;> rfl

/-- What the branches wait for after a block has selected `ks` among its branches `items` and the new ones `cn`: the content of those that
    were there before. -/
theorem pick_rest {m : Mk} (hm : Tame m) (items cn : List Nd) (hc : ∀ n ∈ cn, Idle n) : ∀ (ks : List Nat), ks.Nodup → ∀ (E : List Lab) (C : List Spec),
    RestL (pick ks (mapL m items ++ cn)) E C → ∃ f : Nat → List Lab × List Spec,
      (∀ k ∈ ks, ∀ n, items.find? (fun n => n.key = k) = some n → RestS n (f k).1 (f k).2) ∧
      E = (ks.filter fun k => items.any fun n => n.key = k).flatMap (fun k => (f k).1) ∧
      C = (ks.filter fun k => items.any fun n => n.key = k).flatMap fun k => (f k).2
  | [], _, E, C, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ => ([], []), by simp, rfl, rfl⟩
  | k :: ks, hn, E, C, h => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    rw [pick_cons, List.find?_append, find_map] at h
    cases hf : items.find? (fun n => n.key = k) with
    | none =>
      have ha : items.any (fun n => n.key = k) = false := by rw [any_find, hf]; rfl
      have hr : RestL (pick ks (mapL m items ++ cn)) E C := by
        simp only [hf, Option.map_none, Option.none_or] at h
        cases hg : cn.find? (fun n => n.key = k) with
        | none => rw [hg] at h; exact h
        | some n =>
          simp only [hg, Option.map_some, Option.toList_some, List.cons_append, List.nil_append] at h
          obtain ⟨E1, E2, C1, C2, rfl, rfl, h1, h2⟩ := h
          obtain ⟨k', b, s, kids, rfl, hq⟩ := hc n (List.mem_of_find?_eq_some hg)
          simp only [Nd.show, Rest, Bool.false_eq_true, ite_false] at h1
          obtain ⟨rfl, rfl⟩ := (rest_noneL _ _ _ hq).mp h1
          exact h2
      obtain ⟨f, g1, g2, g3⟩ := pick_rest hm items cn hc ks hn E C hr
      refine ⟨f, fun j hj n hn' => ?_, by simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]; exact g2, by simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]; exact g3⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hf] at hn'; cases hn'
      · exact g1 j hj n hn'
    | some n =>
      have ha : items.any (fun n => n.key = k) = true := by rw [any_find, hf]; rfl
      simp only [hf, Option.map_some, Option.some_or, Option.toList_some, List.cons_append, List.nil_append] at h
      obtain ⟨E1, E2, C1, C2, rfl, rfl, h1, h2⟩ := h
      obtain ⟨f, g1, g2, g3⟩ := pick_rest hm items cn hc ks hn E2 C2 h2
      have hne : ∀ j ∈ ks, j ≠ k := fun j hj he => hk (he ▸ hj)
      have hs : ∀ {β : Type} (g : List Lab × List Spec → List β), (ks.filter fun k => items.any fun n => n.key = k).flatMap (fun j => g (if j = k then (E1, C1) else f j)) =
          (ks.filter fun k => items.any fun n => n.key = k).flatMap fun j => g (f j) := fun g => by
        refine flat_congr' fun j hj => ?_
        rw [ite_eq_right (hne j (List.mem_filter.mp hj).1)]
      refine ⟨fun j => if j = k then (E1, C1) else f j, fun j hj n' hn' => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [hf] at hn'; cases hn'
          simp only [ite_true]
          cases n with
          | item k' b s hh kids => simp only [Nd.map, Nd.show, Rest, Bool.false_eq_true, ite_false] at h1; exact (restL_map hm kids _ _).mp h1
          | _ => trivial
        · simp only [hne j hj, ite_false]; exact g1 j hj n' hn'
      · simp only [List.filter_cons, ha, ite_true, List.flatMap_cons, hs (·.1), ← g2]
      · simp only [List.filter_cons, ha, ite_true, List.flatMap_cons, hs (·.2), ← g3]

theorem runB_rest {m : Mk} (hm : Tame m) {b : Blk} {L : Path} {env : Env} {born : Nat} {p : Bool} {r : Rec} {items : List Nd} {S : Sto} (hr : r.x.todo = true)
    {E : List Lab} {C : List Spec} (h : Rest ((runB false none b L env born r items S).n m) E C) :
    Rest (.blk b L env born p r items) ((runB false none b L env born r items S).evs.map lab ++ E) ((runB false none b L env born r items S).tags ++ C) := by
  simp only [runB, Bool.false_eq_true, ite_false, Rest, (tame_mark _ _ _).b, false_and, or_false] at h
  have hn := keys_nodup b (Pkg00Front22.run r.e S).2.1.v
  obtain ⟨f, g1, g2, g3⟩ := pick_rest hm items _ (items_idle b L env r.e (Pkg00Front22.run r.e S).2.1 true _ _) _ hn E C h
  refine .inr ⟨hr, (b.keys (Pkg00Front22.run r.e S).2.1.v).filter (fun k => !items.any fun n => n.key = k),
    (b.keys (Pkg00Front22.run r.e S).2.1.v).filter (fun k => items.any fun n => n.key = k), _, _, f, ?_, ?_, ?_, item_create b L env r.e (Pkg00Front22.run r.e S).2.1 true _ (setVars b L r.e (Pkg00Front22.run r.e S).2.1
      ((b.keys (Pkg00Front22.run r.e S).2.1.v).filter fun k => items.any fun n => n.key = k) (Pkg00Front22.run r.e S).1).1, ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hn.filter _, hn.filter _, fun a ha c hc he => ?_⟩
    subst he; have h1 := (List.mem_filter.mp ha).2; have h2 := (List.mem_filter.mp hc).2; rw [h2] at h1; cases h1
  · intro k hk; simpa using (List.mem_filter.mp hk).2
  · intro k hk; exact (List.mem_filter.mp hk).2
  · exact restF_of items _ f fun k hk => g1 k (List.mem_filter.mp hk).1
  · rw [← g2]
    simp only [runB, Bool.false_eq_true, ite_false, List.map_append, List.append_assoc]
    congr 4
    refine List.filter_congr fun n hn' => ?_
    have : items.any (fun x => x.key = n.key) = true := List.any_eq_true.mpr ⟨n, hn', by simp⟩
    simp only [List.contains_eq_mem, List.mem_filter, this, and_true]
  · rw [← g3]; rfl

/-! ## One visit -/

theorem presR_app : ∀ {a : List ENd} {b : List ENd} {E : List Lab}, a.any (·.x.todo) = false → (presR (a ++ b) E ↔ presR b E)
  | [], _, _, _ => .rfl
  | x :: a, b, E, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.cons_append, presR, presR_app h.2, h.1]
    constructor
    · rintro ⟨A, B, rfl, h1, rfl | h⟩
      · exact h1
      · exact absurd h.1 (by simp)
    · intro h; exact ⟨[], E, rfl, h, .inl rfl⟩

theorem latesR_app (a b : List ENd) : latesR (a ++ b) = latesR a ++ latesR b := by simp [latesR]

mutual
/-- **A visit is the first part of what the tree waits for** (sec-traverseeffecttree): its side effects come first, and what it collects. -/
theorem rest_step {S : Sto} {m : Mk} (hm : Tame m) : ∀ (n : Nd) (q : Res Nd), stp none S n = some q → ∀ (E : List Lab) (C : List Spec),
    Rest (q.n m) E C → Rest n (q.evs.map lab ++ E) (q.tags ++ C)
  | .text r, q, hs, E, C, h => by
    simp only [stp, Option.isNone_none, Bool.true_and] at hs
    split at hs
    · cases hs; exact h
    · cases hs
  | .el tag as click kids, q, hs, E, C, h => by
    simp only [stp, Option.isSome_none, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs; exact (restL_map hm kids _ _).mp h
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact rest_stepL hm kids q0 h1 E C h
  | .blk b L env born p r items, q, hs, E, C, h => by
    simp only [stp, aims, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.true_and] at hs
    split at hs
    · rename_i hr
      split at hs
      · cases hs; exact runB_rest hm hr h
      · cases hs
        simp only [Rest, Eff.calm, Bool.false_eq_true, false_and, or_false] at h
        exact .inl ((restL_map hm items _ _).mp h)
    · rename_i hr
      obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [Rest, hm.b, hr, Bool.false_eq_true, false_and, or_false] at h
      exact .inl (rest_stepL hm items q0 h1 E C h)
  | .item k born s hh kids, q, hs, E, C, h => by
    simp only [stp] at hs
    split at hs
    · cases hs
    · rename_i hh
      obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      simp only [Rest, hh, Bool.false_eq_true, ite_false] at h ⊢
      exact rest_stepL hm kids q0 h1 E C h
  | .inst L born pres tpl lates, q, hs, E, C, h => by
    simp only [stp, Option.isSome_none, Bool.false_eq_true, ite_false] at hs
    split at hs
    · rename_i a x c hp
      obtain ⟨e1, e2, e3⟩ := split_some hp
      cases hs
      obtain ⟨E1, E2, C2, h1, h2, rfl, rfl⟩ := h
      rw [presR_app (by rw [any_e hm]; exact e2)] at h1
      have hv : (visP S x).2.2.x.todo = false := by simp only [visP]; split <;> rfl
      simp only [presR, hv, Bool.false_eq_true, false_and, or_false, presR_map hm] at h1
      obtain ⟨A, B, rfl, h1, rfl⟩ := h1
      refine ⟨(visP S x).2.1.map lab ++ B, E2, C2, ?_, (restL_map hm tpl _ _).mp h2, by simp, by simp [latesR_map hm]⟩
      rw [e1, presR_app e2]
      refine ⟨_, B, rfl, h1, ?_⟩
      simp only [visP]
      split
      · right; exact ⟨e3, by simp only [runP, List.map_append, List.map_cons, logs_fn]; rfl⟩
      · exact .inl rfl
    · rename_i hp
      have hp := split_none hp
      split at hs
      · rename_i q0 h1; cases hs
        obtain ⟨E1, E2, C2, g1, g2, rfl, rfl⟩ := h
        rw [presR_map hm, presR_none hp] at g1
        subst g1
        exact ⟨[], _, _, (presR_none hp).mpr rfl, rest_stepL hm tpl q0 h1 E2 C2 g2, by simp, by simp [latesR_map hm]⟩
      · rename_i ht
        have ht := stp_noneL tpl ht
        split at hs
        · rename_i a x c hl
          obtain ⟨e1, e2, e3⟩ := split_some hl
          cases hs
          obtain ⟨E1, E2, C2, g1, g2, rfl, rfl⟩ := h
          rw [restL_map hm, rest_noneL tpl _ _ ht] at g2
          obtain ⟨rfl, rfl⟩ := g2
          refine ⟨E1, [], [], (presR_map hm pres _).mp g1, (rest_noneL tpl _ _ ht).mpr ⟨rfl, rfl⟩, by simp, ?_⟩
          rw [e1, latesR_app, latesR_app, latesR_none e2, latesR_none (by rw [any_e hm]; exact e2)]
          simp only [latesR, List.filter_cons, e3, Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.map_cons, List.cons_append]
          exact congrArg _ (latesR_map hm c)
        · cases hs

theorem rest_stepL {S : Sto} {m : Mk} (hm : Tame m) : ∀ (ns : List Nd) (q : Res (List Nd)), stpL none S ns = some q → ∀ (E : List Lab) (C : List Spec),
    RestL (q.n m) E C → RestL ns (q.evs.map lab ++ E) (q.tags ++ C)
  | [], _, hs, _, _, _ => by simp [stpL] at hs
  | n :: ns, q, hs, E, C, h => by
    simp only [stpL] at hs
    split at hs
    · rename_i q0 h1; cases hs
      obtain ⟨E1, E2, C1, C2, rfl, rfl, g1, g2⟩ := h
      exact ⟨_, E2, _, C2, by simp, by simp, rest_step hm n q0 h1 _ _ g1, (restL_map hm ns _ _).mp g2⟩
    · rename_i h1
      obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨E1, E2, C1, C2, rfl, rfl, g1, g2⟩ := h
      have hn := stp_none n h1
      rw [rest_map hm, rest_none n _ _ hn] at g1
      obtain ⟨rfl, rfl⟩ := g1
      exact ⟨[], _, [], _, rfl, rfl, (rest_none n _ _ hn).mpr ⟨rfl, rfl⟩, rest_stepL hm ns q0 h2 _ _ g2⟩
end

/-! ## The traversal ends -/

mutual
/-- The number of effects that wait for a visit, also in skipped branches. -/
def cnt : Nd → Nat
  | .text r => r.x.todo.toNat
  | .el _ as _ kids => as.countP (·.x.todo) + cntL kids
  | .blk _ _ _ _ _ r items => r.x.todo.toNat + cntL items
  | .item _ _ _ _ kids => cntL kids
  | .inst _ _ pres tpl lates => pres.countP (·.x.todo) + cntL tpl + lates.countP (·.x.todo)

/-- `cnt` of a list. -/
def cntL : List Nd → Nat
  | [] => 0
  | n :: ns => cnt n + cntL ns
end

theorem countP_r {m : Mk} (h : Tame m) (xs : List Rec) : (xs.map m.r).countP (·.x.todo) = xs.countP (·.x.todo) := by
  rw [List.countP_map]; exact congrArg (fun q => xs.countP q) (funext h.r)

theorem countP_e {m : Mk} (h : Tame m) (xs : List ENd) : (xs.map m.e).countP (·.x.todo) = xs.countP (·.x.todo) := by
  rw [List.countP_map]; exact congrArg (fun q => xs.countP q) (funext fun x => (h.e x).1)

theorem countP_any {α : Type} {p : α → Bool} {xs : List α} : xs.countP p = 0 ↔ xs.any p = false := by
  rw [List.countP_eq_zero, List.any_eq_false]

mutual
theorem cnt_map {m : Mk} (h : Tame m) : ∀ n : Nd, cnt (n.map m) = cnt n
  | .text r => congrArg Bool.toNat (h.r r)
  | .el _ as _ kids => by simp only [Nd.map, cnt, countP_r h, cnt_mapL h kids]
  | .blk _ _ _ _ _ r items => by simp only [Nd.map, cnt, h.b, cnt_mapL h items]
  | .item _ _ _ _ kids => by simp only [Nd.map, cnt, cnt_mapL h kids]
  | .inst _ _ pres tpl lates => by simp only [Nd.map, cnt, countP_e h, cnt_mapL h tpl]

theorem cnt_mapL {m : Mk} (h : Tame m) : ∀ ns : List Nd, cntL (mapL m ns) = cntL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, cntL, cnt_map h n, cnt_mapL h ns]
end

theorem toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

mutual
theorem cnt_size : ∀ n : Nd, cnt n ≤ n.size
  | .text _ => toNat_le _
  | .el _ _ _ kids => Nat.add_le_add List.countP_le_length (cnt_sizeL kids)
  | .blk _ _ _ _ _ _ items => Nat.add_le_add (toNat_le _) (cnt_sizeL items)
  | .item _ _ _ _ kids => cnt_sizeL kids
  | .inst _ _ _ tpl _ => Nat.add_le_add (Nat.add_le_add List.countP_le_length (cnt_sizeL tpl)) List.countP_le_length

theorem cnt_sizeL : ∀ ns : List Nd, cntL ns ≤ sizeL ns
  | [] => Nat.le_refl _
  | n :: ns => Nat.add_le_add (cnt_size n) (cnt_sizeL ns)
end

mutual
theorem size_res (on : Bool) : ∀ n : Nd, (resN on n).size = n.size
  | .text _ => rfl
  | .el _ as _ kids => by simp only [resN, Nd.size, List.length_map, size_resL on kids]
  | .blk _ _ _ _ _ _ items => by simp only [resN, Nd.size, size_resL on items]
  | .item _ _ _ _ kids => by simp only [resN, Nd.size, size_resL _ kids]
  | .inst _ _ pres tpl lates => by simp only [resN, Nd.size, List.length_map, size_resL on tpl]

theorem size_resL (on : Bool) : ∀ ns : List Nd, sizeL (resL on ns) = sizeL ns
  | [] => rfl
  | n :: ns => by simp only [resL, sizeL, size_res on n, size_resL on ns]
end

theorem keys_cnt {f : Nat → Sto → Pkg00Front22.Made Nd} (hf : ∀ k S, cnt (f k S).n = 0) : ∀ (ks : List Nat) (S : Sto), cntL (mkKeys f ks S).n = 0
  | [], _ => rfl
  | k :: ks, S => by simp only [mkKeys, cntL, cnt_map (tame_mark _ _ _), hf, keys_cnt hf ks]

mutual
theorem inst_cnt : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), cnt (Pkg00Front22.inst t L env S).n = 0
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, env, S => by
    simp only [Pkg00Front22.inst, cnt, countP_r (tame_mark _ _ _), countP_any.mpr (as_quiet _ _ _), instL_cnt kids]
  | .ifb c a b, L, env, S => by
    simp only [Pkg00Front22.inst, cnt, (tame_mark _ _ _).b, cntL]
    split <;> simp [instL_cnt a, instL_cnt b, newRec]
  | .each keyed c body, L, env, S => by
    simp only [Pkg00Front22.inst, cnt, (tame_mark _ _ _).b]
    rw [keys_cnt (fun k S => by simp only [cnt, instL_cnt body])]; rfl
  | .comp props script body, L, env, S => by
    obtain ⟨h1, h2⟩ := sc_quiet L script 0 (propEnv env props) S
    simp only [Pkg00Front22.inst, cnt, countP_e (tame_mark _ _ _), countP_any.mpr h1, countP_any.mpr h2, instL_cnt body]

theorem instL_cnt : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), cntL (Pkg00Front22.instL ts L i env S).n = 0
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by simp only [Pkg00Front22.instL, cntL, cnt_map (tame_mark _ _ _), inst_cnt t, instL_cnt ts]
end

theorem cntL_append : ∀ a b : List Nd, cntL (a ++ b) = cntL a + cntL b
  | [], _ => (Nat.zero_add _).symm
  | n :: a, b => by simp only [List.cons_append, cntL, cntL_append a b, Nat.add_assoc]

theorem cnt_find (k : Nat) : ∀ (l : List Nd) (n : Nd), l.find? (fun n => n.key = k) = some n → cnt n + cntL (l.filter fun n => n.key ≠ k) ≤ cntL l
  | [], _, h => by simp at h
  | m :: l, n, h => by
    have hle : ∀ l : List Nd, cntL (l.filter fun n => n.key ≠ k) ≤ cntL l := fun l => by
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih => rw [List.filter_cons]; split <;> simp only [cntL] <;> omega
    rw [List.find?_cons] at h
    split at h
    · rename_i he; cases h
      have he : m.key = k := by simpa using he
      have := hle l
      rw [List.filter_cons]; simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, cntL] at this ⊢; omega
    · rename_i he
      have he : m.key ≠ k := by simpa using he
      have := cnt_find k l n h
      rw [List.filter_cons]; simp only [ne_eq, he, not_false_eq_true, decide_true, ite_true, cntL] at this ⊢; omega

theorem cnt_pick : ∀ (ks : List Nat), ks.Nodup → ∀ l : List Nd, cntL (pick ks l) ≤ cntL l
  | [], _, _ => Nat.zero_le _
  | k :: ks, h, l => by
    obtain ⟨hk, h⟩ := List.nodup_cons.mp h
    have hp : pick ks l = pick ks (l.filter fun n => n.key ≠ k) := by
      unfold pick
      refine fmap_congr fun j hj => ?_
      rw [List.find?_filter]
      congr 2
      funext n
      by_cases hn : n.key = j
      · have : n.key ≠ k := fun he => hk (by rw [← he, hn]; exact hj)
        simp [hn, hn ▸ this]
      · simp [hn]
    have ih := cnt_pick ks h (l.filter fun n => n.key ≠ k)
    rw [pick_cons, cntL_append]
    cases hf : l.find? (fun n => n.key = k) with
    | none => simp only [Option.map_none, Option.toList_none, cntL, Nat.zero_add]; exact cnt_pick ks h l
    | some n =>
      have := cnt_find k l n hf
      have hs : cnt n.show = cnt n := by cases n <;> rfl
      rw [hp]; simp only [Option.map_some, Option.toList_some, cntL, hs]; omega

theorem runB_cnt {m : Mk} (hm : Tame m) {b : Blk} {L : Path} {env : Env} {born : Nat} {r : Rec} {items : List Nd} {S : Sto} :
    cnt ((runB false none b L env born r items S).n m) ≤ cntL items := by
  simp only [runB, Bool.false_eq_true, ite_false, cnt, (tame_mark _ _ _).b]
  have h := cnt_pick _ (keys_nodup b (Pkg00Front22.run r.e S).2.1.v)
    (mapL m items ++ (mkKeys (mkItem b L env r.e (Pkg00Front22.run r.e S).2.1 (!false)) ((b.keys (Pkg00Front22.run r.e S).2.1.v).filter fun k => !items.any fun n => n.key = k)
      (setVars b L r.e (Pkg00Front22.run r.e S).2.1 ((b.keys (Pkg00Front22.run r.e S).2.1.v).filter fun k => items.any fun n => n.key = k) (Pkg00Front22.run r.e S).1).1).n)
  rw [cntL_append, cnt_mapL hm, keys_cnt fun k S => by simp only [mkItem, cnt, instL_cnt]] at h
  simpa using h

mutual
/-- A visit takes an effect that waited, and none is added. -/
theorem cnt_step {S : Sto} {m : Mk} (hm : Tame m) : ∀ (n : Nd) (q : Res Nd), stp none S n = some q → cnt (q.n m) < cnt n
  | .text r, q, hs => by
    simp only [stp, Option.isNone_none, Bool.true_and] at hs
    split at hs
    · rename_i hr; cases hs
      have : (visR S r).2.x.todo = false := by simp only [visR]; split <;> rfl
      simp only [cnt, this, hr]; decide
    · cases hs
  | .el tag as click kids, q, hs => by
    simp only [stp, Option.isSome_none, Bool.false_eq_true, ite_false] at hs
    split at hs
    · rename_i a r c hp
      obtain ⟨e1, _, e3⟩ := split_some hp
      cases hs
      have : (visR S r).2.x.todo = false := by simp only [visR]; split <;> rfl
      simp only [cnt, e1, List.countP_append, List.countP_cons, countP_r hm, this, e3, cnt_mapL hm]
      simp
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      have := cnt_stepL hm kids q0 h1
      simp only [cnt, countP_r hm]; omega
  | .blk b L env born p r items, q, hs => by
    simp only [stp, aims, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.true_and] at hs
    split at hs
    · rename_i hr
      split at hs
      · cases hs
        exact Nat.lt_of_le_of_lt (runB_cnt hm) (by simp only [cnt, hr]; simp)
      · cases hs; simp only [cnt, hr, Eff.calm, cnt_mapL hm]; simp
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      have := cnt_stepL hm items q0 h1
      simp only [cnt, hm.b]; omega
  | .item k born s hh kids, q, hs => by
    simp only [stp] at hs
    split at hs
    · cases hs
    · obtain ⟨q0, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact cnt_stepL hm kids q0 h1
  | .inst L born pres tpl lates, q, hs => by
    simp only [stp, Option.isSome_none, Bool.false_eq_true, ite_false] at hs
    split at hs
    · rename_i a x c hp
      obtain ⟨e1, _, e3⟩ := split_some hp
      cases hs
      have : (visP S x).2.2.x.todo = false := by simp only [visP]; split <;> rfl
      simp only [cnt, e1, List.countP_append, List.countP_cons, countP_e hm, this, e3, cnt_mapL hm]
      simp
    · split at hs
      · rename_i q0 h1; cases hs
        have := cnt_stepL hm tpl q0 h1
        simp only [cnt, countP_e hm]; omega
      · split at hs
        · rename_i a x c hl
          obtain ⟨e1, _, e3⟩ := split_some hl
          cases hs
          simp only [cnt, e1, List.countP_append, List.countP_cons, countP_e hm, e3, cnt_mapL hm]
          simp
        · cases hs

theorem cnt_stepL {S : Sto} {m : Mk} (hm : Tame m) : ∀ (ns : List Nd) (q : Res (List Nd)), stpL none S ns = some q → cntL (q.n m) < cntL ns
  | [], _, hs => by simp [stpL] at hs
  | n :: ns, q, hs => by
    simp only [stpL] at hs
    split at hs
    · rename_i q0 h1; cases hs
      have := cnt_step hm n q0 h1
      simp only [cntL, cnt_mapL hm]; omega
    · obtain ⟨q0, h2, rfl⟩ := Option.map_eq_some_iff.mp hs
      have := cnt_stepL hm ns q0 h2
      simp only [cntL, cnt_map hm]; omega
end

mutual
theorem cnt_none : ∀ n : Nd, cnt n = 0 → todoN n = false
  | .text r, h => by simpa [cnt, todoN] using h
  | .el _ as _ kids, h => by
    simp only [cnt, Nat.add_eq_zero_iff, countP_any] at h
    simp only [todoN, h.1, cnt_noneL kids h.2, Bool.or_self]
  | .blk _ _ _ _ _ r items, h => by
    simp only [cnt, Nat.add_eq_zero_iff, Bool.toNat_eq_zero] at h
    simp only [todoN, h.1, cnt_noneL items h.2, Bool.or_self]
  | .item _ _ _ _ kids, h => by simp only [todoN, cnt_noneL kids h, Bool.and_false]
  | .inst _ _ pres tpl lates, h => by
    simp only [cnt, Nat.add_eq_zero_iff, countP_any] at h
    simp only [todoN, h.1.1, h.2, cnt_noneL tpl h.1.2, Bool.or_self]

theorem cnt_noneL : ∀ ns : List Nd, cntL ns = 0 → todoL ns = false
  | [], _ => rfl
  | n :: ns, h => by
    simp only [cntL, Nat.add_eq_zero_iff] at h
    simp only [todoL, cnt_none n h.1, cnt_noneL ns h.2, Bool.or_self]
end

/-- The list `r` is `c` and then effects of `C` in their order, and has all of `C`: an effect that is there is not added again. -/
def Gets (c C r : List Spec) : Prop := ∃ C', C'.Sublist C ∧ r = c ++ C' ∧ ∀ s ∈ C, s ∈ r

/-- **A traversal** does all that the tree waits for. -/
theorem visits_rest : ∀ (n : Nat) (o : TOut), cnt o.m.t ≤ n → ∃ E C, Rest o.m.t E C ∧ (visits n o).evs.map lab = o.evs.map lab ++ E ∧
    Gets o.coll C (visits n o).coll
  | 0, o, h => ⟨[], [], (rest_none _ _ _ (cnt_none _ (Nat.le_zero.mp h))).mpr ⟨rfl, rfl⟩, by simp [visits], [], .slnil, by simp [visits], by simp⟩
  | n + 1, o, h => by
    simp only [visits]
    split
    · rename_i hs
      exact ⟨[], [], (rest_none _ _ _ (stp_none _ hs)).mpr ⟨rfl, rfl⟩, by simp, [], .slnil, by simp, by simp⟩
    · rename_i q hq
      have hm := tame_mark .trav o.m.S q.ws
      obtain ⟨E, C, h1, h2, C', h3, h4, h5⟩ := visits_rest n
        ⟨⟨q.S.sync (q.n (markM .trav o.m.S q.ws)), q.n (markM .trav o.m.S q.ws)⟩, o.evs ++ q.evs, o.coll ++ q.tags.filter (!o.coll.contains ·),
          o.again || q.again || o.m.t.any fun e x => hits o.m.S q.ws e x.deps && x.st != .dirty⟩ (by have := cnt_step hm _ q hq; simp only; omega)
      refine ⟨_, _, rest_step hm _ q hq E C h1, by rw [h2]; simp, q.tags.filter (!o.coll.contains ·) ++ C', List.filter_sublist.append h3, by rw [h4]; simp, fun s hs => ?_⟩
      rcases List.mem_append.mp hs with hs | hs
      · rw [h4]
        by_cases hc : s ∈ o.coll
        · simp [hc]
        · simp [hs, hc]
      · exact h5 s hs

/-! ## The order of the source -/

mutual
theorem off_none : ∀ n : Nd, n.any (fun _ x => x.busy) = false → todoN (resN false n) = false
  | .text _, _ => rfl
  | .el _ as _ kids, h => by
    simp only [Nd.any, Bool.or_eq_false_iff] at h
    simp only [resN, todoN, off_noneL kids h.2, Bool.or_false, List.any_map]
    exact List.any_eq_false.mpr fun _ _ => Bool.false_ne_true
  | .blk _ _ _ _ _ r items, h => by
    simp only [Nd.any, Bool.or_eq_false_iff] at h
    simp only [resN, todoN, off_noneL items h.2]; rfl
  | .item _ _ _ _ kids, h => by
    simp only [Nd.any] at h
    simp only [resN, todoN, h, off_noneL kids h, Bool.and_false]
  | .inst _ _ pres tpl lates, h => by
    simp only [Nd.any, Bool.or_eq_false_iff] at h
    simp only [resN, todoN, off_noneL tpl h.1.2, List.any_map, Bool.or_false]
    have : ∀ xs : List ENd, xs.any ((fun x => x.x.todo) ∘ (todoM false).e) = false := fun xs => List.any_eq_false.mpr fun _ _ => Bool.false_ne_true
    rw [this, this]; rfl

theorem off_noneL : ∀ ns : List Nd, anyL (fun _ x => x.busy) ns = false → todoL (resL false ns) = false
  | [], _ => rfl
  | n :: ns, h => by
    simp only [anyL, Bool.or_eq_false_iff] at h
    simp only [resL, todoL, off_none n h.1, off_noneL ns h.2, Bool.or_self]
end

mutual
theorem stop_res (on : Bool) : ∀ n : Nd, (resN on n).stop = n.stop
  | .text _ => rfl
  | .el _ _ _ kids => stop_resL on kids
  | .blk _ _ _ _ _ _ items => stop_resL on items
  | .item _ _ _ _ kids => stop_resL _ kids
  | .inst _ _ pres tpl lates => by
    have : ∀ xs : List ENd, (xs.map (todoM on).e).flatMap ENd.stop = xs.flatMap ENd.stop := fun xs => by rw [List.flatMap_map]; rfl
    simp only [resN, Nd.stop, stop_resL on tpl, this]

theorem stop_resL (on : Bool) : ∀ ns : List Nd, stopL (resL on ns) = stopL ns
  | [] => rfl
  | n :: ns => by simp only [resL, stopL, stop_res on n, stop_resL on ns]
end

theorem key_res (on : Bool) (n : Nd) : (resN on n).key = n.key := by cases n <;> rfl

theorem gone_res (on : Bool) (f : Nat → Bool) : ∀ ns : List Nd, stopL ((resL on ns).filter fun n => f n.key) = stopL (ns.filter fun n => f n.key)
  | [] => rfl
  | n :: ns => by
    simp only [resL, List.filter_cons, key_res]
    split <;> simp only [stopL, stop_res, gone_res on f ns]

theorem find_res (on : Bool) (k : Nat) : ∀ ns : List Nd, (resL on ns).find? (fun n => n.key = k) = (ns.find? fun n => n.key = k).map (resN on)
  | [] => rfl
  | n :: ns => by
    simp only [resL, List.find?_cons, key_res]
    split
    · rfl
    · exact find_res on k ns

theorem each_flat {β γ : Type} {R : Nat → List Lab → List γ → Prop} (g : List β → List γ) (hg : g [] = []) (ha : ∀ a b, g (a ++ b) = g a ++ g b)
    (f : Nat → List Lab × List β) : ∀ ks : List Nat, (∀ k ∈ ks, R k (f k).1 (g (f k).2)) → Each R ks (ks.flatMap fun k => (f k).1) (g (ks.flatMap fun k => (f k).2))
  | [], _ => ⟨rfl, hg⟩
  | k :: ks, h => ⟨_, _, _, _, rfl, by rw [List.flatMap_cons, ha], h k (by simp), each_flat g hg ha f ks fun j hj => h j (by simp [hj])⟩

/-- What a block needs of its branches. -/
def BrOk (f : Nat → Order) (items : List Nd) : Prop := ∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧
  (∀ E C, RestL (resL true kids) E C → (f k).tr E (lbls C)) ∧ (f k).del ((stopL kids).map lab)

theorem kids_rest {o : Order} {kids : List Nd} (h : ∀ E C, RestL (resL true kids) E C → o.tr E (lbls C)) {E : List Lab} {C : List Spec}
    (hr : RestL (resL (anyL (fun _ x => x.busy) kids) kids) E C) : o.tr E (lbls C) ∨ (E = [] ∧ lbls C = []) := by
  cases hb : anyL (fun _ x => x.busy) kids with
  | true => rw [hb] at hr; exact .inl (h E C hr)
  | false =>
    rw [hb] at hr
    obtain ⟨rfl, rfl⟩ := (rest_noneL _ _ _ (off_noneL kids hb)).mp hr
    exact .inr ⟨rfl, rfl⟩

theorem items_rest {f : Nat → Order} (on : Bool) : ∀ (items : List Nd), BrOk f items → ∀ (E : List Lab) (C : List Spec), RestL (resL on items) E C →
    Each (fun k E C => (f k).tr E C ∨ (E = [] ∧ C = [])) (items.map Nd.key) E (lbls C)
  | [], _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | n :: items, hi, E, C, h => by
    obtain ⟨E1, E2, C1, C2, rfl, rfl, h1, h2⟩ := h
    obtain ⟨k, born, s, hh, kids, rfl, g1, _⟩ := hi n (by simp)
    refine ⟨E1, E2, lbls C1, lbls C2, rfl, by simp [lbls], ?_, items_rest on items (fun n hn => hi n (by simp [hn])) E2 C2 h2⟩
    simp only [resN, Rest] at h1
    split at h1
    · obtain ⟨rfl, rfl⟩ := h1; exact .inr ⟨rfl, rfl⟩
    · exact kids_rest g1 h1

theorem items_del {f : Nat → Order} : ∀ (items : List Nd), (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ (f k).del ((stopL kids).map lab)) →
    Each (fun k E (C : List Nat) => (f k).del E ∧ C = []) (items.map Nd.key) ((stopL items).map lab) []
  | [], _ => ⟨rfl, rfl⟩
  | n :: items, hi => by
    obtain ⟨k, born, s, hh, kids, rfl, g2⟩ := hi n (by simp)
    exact ⟨_, _, [], [], by simp only [stopL, List.map_append]; rfl, rfl, ⟨g2, rfl⟩, items_del items fun n hn => hi n (by simp [hn])⟩

theorem lbls_append (a b : List Spec) : lbls (a ++ b) = lbls a ++ lbls b := List.map_append

/-- A traversal of a block has the order of the source. -/
theorem blk_rest {f : Nat → Order} {b : Blk} (hf : ∀ k, f k = ordL (b.body k)) {L : Path} {env : Env} {n : Nat} {p : Bool} {r : Rec} {items : List Nd}
    (hi : BrOk f items) (hd : (items.map Nd.key).Nodup) {on : Bool} {E : List Lab} {C : List Spec} (h : Rest (.blk b L env n p r (resL on items)) E C) :
    blockTr f E (lbls C) := by
  rcases h with h | ⟨_, new, kept, E1, C1, g, h1, h2, h3, h4, h5, rfl, rfl⟩
  · exact ⟨[], [], items.map Nd.key, [], [], E, [], lbls C, hd, List.nodup_nil, by simp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, items_rest on items hi E C h, rfl, rfl⟩
  · have hg : BrOk f (items.filter fun n => !kept.contains n.key) := fun n hn => hi n (List.mem_filter.mp hn).1
    have hk : ∀ k, (resL on items).any (fun n => n.key = k) = items.any fun n => n.key = k := fun k => by
      rw [any_find, any_find, find_res, Option.isSome_map]
    refine ⟨new, (items.filter fun n => !kept.contains n.key).map Nd.key, kept, E1, _, _, lbls C1, _, h1, hd.sublist (List.filter_sublist.map _), ?_, ?_,
      items_del _ fun n hn => (by obtain ⟨k, born, s, h, kids, e, _, g⟩ := hg n hn; exact ⟨k, born, s, h, kids, e, g⟩), each_flat lbls rfl lbls_append g kept ?_, by rw [gone_res on fun k => !kept.contains k], lbls_append _ _⟩
    · intro k hk'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk'
      obtain ⟨hn, hc⟩ := List.mem_filter.mp hn
      refine ⟨fun hc' => ?_, by simpa using hc⟩
      have h2 := h2 _ hc'
      rw [hk] at h2
      simpa using List.any_eq_false.mp h2 n hn
    · have : (fun k => (f k).create) = brNew b := funext fun k => by rw [hf]; rfl
      rw [this]; exact h4
    · intro k hk'
      have h3 := h3 k hk'
      rw [any_find, find_res, Option.isSome_map] at h3
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3
      have hs := restF_to _ _ _ h5 k hk' (resN on n) (by rw [find_res, hn]; rfl)
      obtain ⟨k', born, s, hh, kids, rfl, g1, _⟩ := hi n (List.mem_of_find?_eq_some hn)
      have hh' := List.find?_some hn
      have : k' = k := of_decide_eq_true hh'
      subst this
      exact kids_rest g1 hs

theorem pres_order (on : Bool) : ∀ (xs : List ENd) (E : List Lab), presR (xs.map (todoM on).e) E → Pres (xs.map fun x => srcOf x.spec) E
  | [], _, h => h
  | x :: xs, E, h => by
    obtain ⟨A, B, rfl, h1, h2⟩ := h
    refine ⟨A, B, rfl, pres_order on xs B h1, ?_⟩
    rcases h2 with rfl | ⟨_, rfl⟩
    · exact .inl rfl
    · right
      have hs : x.stop.map lab = [] ∨ ((srcOf x.spec).td = true ∧ x.stop.map lab = [.stop (srcOf x.spec).l]) := by
        unfold ENd.stop
        split
        · rename_i hc; simp only [Bool.and_eq_true] at hc; exact .inr ⟨hc.2, rfl⟩
        · exact .inl rfl
      change (x.stop.map lab ++ (srcOf x.spec).first = _) ∨ (_ ∧ x.stop.map lab ++ (srcOf x.spec).first = _)
      rcases hs with hs | ⟨ht, hs⟩ <;> rw [hs]
      · exact .inl rfl
      · exact .inr ⟨ht, rfl⟩

theorem lates_all (xs : List ENd) : latesR (xs.map (todoM true).e) = xs.map (·.spec) := by
  unfold latesR
  rw [List.filter_eq_self.mpr fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl, List.map_map]; rfl

theorem stops_sub : ∀ xs : List ENd, ((xs.flatMap ENd.stop).map lab).Sublist (stopsOf (xs.map fun x => srcOf x.spec))
  | [] => .slnil
  | x :: xs => by
    have ih := stops_sub xs
    simp only [List.flatMap_cons, List.map_append, stopsOf, List.map_cons, List.filter_cons]
    unfold ENd.stop
    split
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      have : (srcOf x.spec).td = true := hc.2
      simp only [this, ite_true, List.map_cons]; exact ih.cons_cons _
    · split
      · exact ih.cons _
      · exact ih

theorem specs_src {xs : List ENd} {pre : Bool} {L : Path} {env : Env} {ss : List Stmt} (h : xs.map (·.spec) = scriptEffs pre L 0 env ss) :
    xs.map (fun x => srcOf x.spec) = effsOf pre ss := by
  rw [← effs_src pre L ss 0 env, ← h, List.map_map]; rfl

theorem sel_keys {ks : List Nat} {p : Bool} {items : List Nd} {G : Nat → List Nd → Prop} (hs : Sel ks p (items.map Nd.hd))
    (hi : ∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) : (items.map Nd.key).Nodup := by
  have : items.map Nd.key = (items.map Nd.hd).map (·.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun n hn => by obtain ⟨k, born, s, h, kids, rfl, _⟩ := hi n hn; rfl
  rw [this]; exact hs.nodup

mutual
/-- Destruction has the order of the source. -/
theorem stop_del {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → (ordA.tm t L env).del (n.stop.map lab)
  | .text _, _, _, _, h => by obtain ⟨r, rfl, _⟩ := h; rfl
  | .el _ _ _ kids, L, env, _, h => by obtain ⟨rs, ns, rfl, _, h⟩ := h; exact stop_delL kids L 0 env ns h
  | .ifb c a b, L, env, _, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine ⟨items.map Nd.key, sel_keys h.sel h.each, items_del items fun n hn => ?_⟩
    obtain ⟨k, born, s, hh, kids, rfl, g⟩ := h.each n hn
    refine ⟨k, born, s, hh, kids, rfl, ?_⟩
    split at g
    · rename_i hk; subst hk; exact stop_delL a _ 0 env kids g
    · rename_i hk; simp only [hk, ite_false]; rw [ordL_eq, ← ordL_eq b (L ++ [k]) 0 env]; exact stop_delL b _ 0 env kids g
  | .each keyed c body, L, env, _, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine ⟨items.map Nd.key, sel_keys h.sel h.each, items_del items fun n hn => ?_⟩
    obtain ⟨k, born, s, hh, kids, rfl, g⟩ := h.each n hn
    exact ⟨k, born, s, hh, kids, rfl, stop_delL body _ 0 _ kids g⟩
  | .comp props script body, L, env, _, h => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, _, _, h⟩ := h
    refine ⟨(pres.flatMap ENd.stop).map lab, _, (lates.flatMap ENd.stop).map lab, ?_, stop_delL body L 0 _ ns h, ?_, by simp only [Nd.stop, List.map_append]⟩
    · rw [← specs_src h1]; exact stops_sub pres
    · rw [← specs_src h2]; exact stops_sub lates

theorem stop_delL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns →
    (ordA.tms ts L i env).del ((stopL ns).map lab)
  | [], _, _, _, _, h => by rw [GoodL] at h; subst h; rfl
  | t :: ts, L, i, env, _, h => by
    obtain ⟨n, ns, rfl, h1, h2⟩ := h
    exact ⟨_, _, by simp only [stopL, List.map_append], stop_del t _ env n h1, stop_delL ts L (i + 1) env ns h2⟩
end

mutual
/-- **What a traversal waits for has the order of the source.** -/
theorem rest_tr {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → ∀ (E : List Lab) (C : List Spec),
    Rest (resN true n) E C → (ordA.tm t L env).tr E (lbls C)
  | .text _, _, _, _, h, E, C, hr => by obtain ⟨r, rfl, _⟩ := h; obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl⟩
  | .el _ _ _ kids, L, env, _, h, E, C, hr => by obtain ⟨rs, ns, rfl, _, h⟩ := h; exact rest_trL kids L 0 env ns h E C hr
  | .ifb c a b, L, env, _, h, E, C, hr => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine blk_rest (b := .ifb a b) (fun k => ?_) (fun n hn => ?_) (sel_keys h.sel h.each) hr
    · simp only [Blk.body]; split <;> rw [ordL_eq]
    · obtain ⟨k, born, s, hh, kids, rfl, g⟩ := h.each n hn
      refine ⟨k, born, s, hh, kids, rfl, ?_⟩
      split at g
      · rename_i hk; subst hk; exact ⟨rest_trL a _ 0 env kids g, stop_delL a _ 0 env kids g⟩
      · rename_i hk; simp only [hk, ite_false]; rw [ordL_eq, ← ordL_eq b (L ++ [k]) 0 env]
        exact ⟨rest_trL b _ 0 env kids g, stop_delL b _ 0 env kids g⟩
  | .each keyed c body, L, env, _, h, E, C, hr => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine blk_rest (b := .each keyed body) (fun k => ordL_eq _ _ _ _) (fun n hn => ?_) (sel_keys h.sel h.each) hr
    obtain ⟨k, born, s, hh, kids, rfl, g⟩ := h.each n hn
    exact ⟨k, born, s, hh, kids, rfl, rest_trL body _ 0 _ kids g, stop_delL body _ 0 _ kids g⟩
  | .comp props script body, L, env, _, h, E, C, hr => by
    obtain ⟨born, pres, ns, lates, rfl, h1, h2, _, _, h⟩ := h
    obtain ⟨E1, E2, C2, g1, g2, rfl, rfl⟩ := hr
    refine ⟨E1, E2, lbls C2, ?_, rest_trL body L 0 _ ns h E2 C2 g2, rfl, ?_⟩
    · rw [← specs_src h1]; exact pres_order true pres E1 g1
    · rw [lates_all, h2, lbls_append, ← effs_src false L script 0 (propEnv env props), src_l]; rfl

theorem rest_trL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns →
    ∀ (E : List Lab) (C : List Spec), RestL (resL true ns) E C → (ordA.tms ts L i env).tr E (lbls C)
  | [], _, _, _, _, h, E, C, hr => by rw [GoodL] at h; subst h; obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, rfl⟩
  | t :: ts, L, i, env, _, h, E, C, hr => by
    obtain ⟨n, ns, rfl, h1, h2⟩ := h
    obtain ⟨E1, E2, C1, C2, rfl, rfl, g1, g2⟩ := hr
    exact ⟨E1, E2, lbls C1, lbls C2, rfl, lbls_append _ _, rest_tr t _ env n h1 E1 C1 g1, rest_trL ts L (i + 1) env ns h2 E2 C2 g2⟩
end

/-- **The order of one iteration of step 5 of ProcessBatch** (conformance.runtime.client; effect.order.component, effect.pre.timing):
    its side effects and the user effects that it collects have an order that `ordA` gives for the source text, or there are none. -/
theorem round_order {u : Bool} {t : Tm} {m : M} (h : Inv u t m) : ∃ C, Gets [] C (round m).coll ∧
    ((ordA.tm t [] []).tr ((round m).evs.map lab) (lbls C) ∨ ((round m).evs = [] ∧ C = [])) := by
  obtain ⟨E, C, h1, h2, h3⟩ := visits_rest m.t.size ⟨⟨m.S, resN (m.t.any fun _ x => x.busy) m.t⟩, [], [], false⟩
    (by have := cnt_size (resN (m.t.any fun _ x => x.busy) m.t); rw [size_res] at this; exact this)
  refine ⟨C, h3, ?_⟩
  have he : (round m).evs.map lab = E := h2
  rw [he]
  cases hb : m.t.any fun _ x => x.busy with
  | true => rw [hb] at h1; exact .inl (rest_tr t [] [] m.t h.good E C h1)
  | false =>
    rw [hb] at h1
    obtain ⟨rfl, rfl⟩ := (rest_none _ _ _ (off_none _ hb)).mp h1
    exact .inr ⟨List.map_eq_nil_iff.mp he, rfl⟩

end SvelteSSR.Pkg00Front24
