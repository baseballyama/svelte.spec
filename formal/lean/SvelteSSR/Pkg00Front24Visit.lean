/-
  Annex D.7 (SvelteSSR), work package 00-front-24: a traversal of the machine step by step, and as a whole (conformance.runtime.client).

  `Rest n E C`: the visits that the tree `n` still waits for have the side effects `E` and collect the user effects `C`.
  `rest_step`: one visit of the machine (`stp`) is the first part of the rest. `visits_rest`: so all visits of a round are.
-/
import SvelteSSR.Pkg00Front24Order

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## Creation -/

theorem each_append {β : Type} {R : Nat → List Lab → List β → Prop} : ∀ {ks ks' : List Nat} {E E' : List Lab} {C C' : List β},
    Each R ks E C → Each R ks' E' C' → Each R (ks ++ ks') (E ++ E') (C ++ C')
  | [], _, _, _, _, _, h, h' => by obtain ⟨rfl, rfl⟩ := h; exact h'
  | k :: ks, _, _, _, _, _, ⟨E1, E2, C1, C2, h1, h2, h3, h4⟩, h' =>
    ⟨E1, _, C1, _, by rw [h1, List.append_assoc], by rw [h2, List.append_assoc], h3, each_append h4 h'⟩

theorem each_imp {β γ : Type} {R : Nat → List Lab → List β → Prop} {Q : Nat → List Lab → List γ → Prop} (g : β → γ) : ∀ {ks : List Nat} {E : List Lab} {C : List β},
    (∀ k ∈ ks, ∀ E C, R k E C → Q k E (C.map g)) → Each R ks E C → Each Q ks E (C.map g)
  | [], _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | k :: ks, _, _, hq, ⟨E1, E2, C1, C2, h1, h2, h3, h4⟩ =>
    ⟨E1, E2, _, _, h1, by rw [h2, List.map_append], hq k (.head _) _ _ h3, each_imp g (fun k hk => hq k (.tail _ hk)) h4⟩

mutual
theorem specs_map' {m : Mk} (h : ∀ x, (m.e x).spec = x.spec) : ∀ n : Nd, (n.map m).specs = n.specs
  | .text _ => rfl
  | .el _ _ _ kids => specs_mapL' h kids
  | .blk _ _ _ _ _ _ items => specs_mapL' h items
  | .item _ _ _ _ kids => specs_mapL' h kids
  | .inst _ _ _ tpl lates => by
    simp only [Nd.map, Nd.specs, specs_mapL' h tpl, List.map_map]
    congr 1; exact List.map_congr_left fun x _ => h x

theorem specs_mapL' {m : Mk} (h : ∀ x, (m.e x).spec = x.spec) : ∀ ns : List Nd, specsL (mapL m ns) = specsL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, specsL, specs_map' h n, specs_mapL' h ns]
end

theorem mark_spec (p : Phase) (S : Sto) (ws : List CE) (x : ENd) : ((markM p S ws).e x).spec = x.spec := rfl

/-- The labels of the user effects of a node. -/
def lbls (ss : List Spec) : List Nat := ss.map (·.l)

theorem keys_create {R : Nat → List Lab → List Nat → Prop} {f : Nat → Sto → Pkg00Front22.Made Nd}
    (hf : ∀ k S, R k ((f k S).evs.map lab) (lbls (f k S).n.specs)) : ∀ (ks : List Nat) (S : Sto),
    Each R ks ((mkKeys f ks S).evs.map lab) (lbls (specsL (mkKeys f ks S).n))
  | [], _ => ⟨rfl, rfl⟩
  | k :: ks, S => by
    simp only [mkKeys, List.map_append, specsL, specs_map' (mark_spec _ _ _), lbls]
    exact ⟨_, _, _, _, rfl, rfl, hf k S, keys_create hf ks _⟩

theorem sc_specs (L : Path) : ∀ (ss : List Stmt) (j : Nat) (env : Env) (S : Sto), (runSc L j env ss S).n.2.map (·.spec) = scriptEffs false L j env ss
  | [], _, _, _ => rfl
  | .state _ :: ss, j, env, S | .derived _ :: ss, j, env, S | .log _ _ :: ss, j, env, S => by simp only [runSc, scriptEffs, List.nil_append, sc_specs L ss]
  | .eff .pre l fn td :: ss, j, env, S => by simp only [runSc, scriptEffs, sc_specs L ss]; rfl
  | .eff .user l fn td :: ss, j, env, S | .eff .mount l fn td :: ss, j, env, S | .eff .destroy l fn td :: ss, j, env, S => by
    simp only [runSc, scriptEffs, List.map_cons, sc_specs L ss]; rfl

theorem sc_lates (L : Path) (ss : List Stmt) (j : Nat) (env : Env) (S : Sto) :
    lbls ((runSc L j env ss S).n.2.map (·.spec)) = (effsOf false ss).map (·.l) := by
  rw [← effs_src false L ss j env, src_l, sc_specs]; rfl

mutual
/-- **Creation runs in the order of the source** (sec-instantiatefragment, sec-instantiatecomponent). -/
theorem inst_create : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto),
    (ordA.tm t L env).create ((Pkg00Front22.inst t L env S).evs.map lab) (lbls (Pkg00Front22.inst t L env S).n.specs)
  | .text _, _, _, _ => ⟨rfl, rfl⟩
  | .el tag as click kids, L, env, S => instL_create kids L 0 env _
  | .ifb c a b, L, env, S => by
    simp only [Pkg00Front22.inst]
    split
    · refine .inl ?_
      simpa only [Nd.specs, specsL, List.append_nil] using instL_create a (L ++ [0]) 0 env _
    · refine .inr ?_
      simpa only [Nd.specs, specsL, List.append_nil] using instL_create b (L ++ [1]) 0 env _
  | .each keyed c body, L, env, S => by
    refine ⟨keysOf keyed (newRec "" (c.close env) S).2.v.v, keysOf_nodup _ _, ?_⟩
    simp only [Pkg00Front22.inst, Nd.specs]
    exact keys_create (R := fun k => (ordA.tms body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])).create)
      (f := fun k S' =>
        let p := putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S'
        let r := Pkg00Front22.instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
        ⟨r.S, r.evs, .item k S'.now true false r.n, p.2 ++ r.ws⟩)
      (fun k S => instL_create body _ 0 _ _) (keysOf keyed (newRec "" (c.close env) S).2.v.v) (newRec "" (c.close env) S).1
  | .comp props script body, L, env, S => by
    have h := instL_create body L 0 (scriptEnv L (propEnv env props) script) (runSc L 0 (propEnv env props) script S).S
    refine ⟨_, _, h, ?_, ?_⟩
    · simp only [Pkg00Front22.inst, List.map_append, labs_script]
    · simp only [Pkg00Front22.inst, Nd.specs, lbls, List.map_append]
      congr 1
      rw [← sc_lates L script 0 (propEnv env props) S]
      simp only [lbls, List.map_map]; rfl

theorem instL_create : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto),
    (ordA.tms ts L i env).create ((Pkg00Front22.instL ts L i env S).evs.map lab) (lbls (specsL (Pkg00Front22.instL ts L i env S).n))
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | t :: ts, L, i, env, S => by
    have h1 := inst_create t (L ++ [i]) env S
    have h2 := instL_create ts L (i + 1) env (Pkg00Front22.inst t (L ++ [i]) env S).S
    refine ⟨_, _, _, _, ?_, ?_, h1, h2⟩
    · simp only [Pkg00Front22.instL, List.map_append]
    · simp only [Pkg00Front22.instL, specsL, specs_map' (mark_spec _ _ _), lbls, List.map_append]
end

/-- What the creation of the branch `k` of a block does. -/
def brNew (b : Blk) (k : Nat) : List Lab → List Nat → Prop := (ordL (b.body k)).create

theorem item_create (b : Blk) (L : Path) (env : Env) (e : CE) (v : V) (sh : Bool) (ks : List Nat) (S : Sto) :
    Each (brNew b) ks ((mkKeys (mkItem b L env e v sh) ks S).evs.map lab) (lbls (specsL (mkKeys (mkItem b L env e v sh) ks S).n)) :=
  keys_create (fun k S => by
    have := instL_create (b.body k) (L ++ [k]) 0 (b.env L env e k) (putVar (b.var L e k) v k S).1
    rw [ordL_eq] at this; exact this) ks S

/-! ## The rest of a traversal -/

/-- `Pres` for the effects of the machine that wait for their visit. -/
def presR : List ENd → List Lab → Prop
  | [], E => E = []
  | x :: xs, E => ∃ A B, E = A ++ B ∧ presR xs B ∧ (A = [] ∨ x.x.todo = true ∧ A = x.stop.map lab ++ (srcOf x.spec).first)

/-- The effects of an instance that wait to be collected. -/
def latesR (xs : List ENd) : List Spec := (xs.filter (·.x.todo)).map (·.spec)

mutual
/-- The visits that the tree waits for have the side effects `E` and collect `C`. A block that waits runs, or not (then only its content is
    visited); if it runs, it selects the branches `new`, which are created, and `kept`, whose content is visited; `f` is what these
    visits give. -/
def Rest : Nd → List Lab → List Spec → Prop
  | .text _, E, C => E = [] ∧ C = []
  | .el _ _ _ kids, E, C => RestL kids E C
  | .blk b _ _ _ _ r items, E, C => RestL items E C ∨ (r.x.todo = true ∧ ∃ (new kept : List Nat) (E1 : List Lab) (C1 : List Spec) (f : Nat → List Lab × List Spec),
      (new ++ kept).Nodup ∧ (∀ k ∈ new, items.any (fun n => n.key = k) = false) ∧ (∀ k ∈ kept, items.any (fun n => n.key = k) = true) ∧
      Each (brNew b) new E1 (lbls C1) ∧ RestF items kept f ∧
      E = E1 ++ (stopL (items.filter fun n => !kept.contains n.key)).map lab ++ kept.flatMap (fun k => (f k).1) ∧ C = C1 ++ kept.flatMap fun k => (f k).2)
  | .item _ _ _ h kids, E, C => if h then E = [] ∧ C = [] else RestL kids E C
  | .inst _ _ pres tpl lates, E, C => ∃ E1 E2 C2, presR pres E1 ∧ RestL tpl E2 C2 ∧ E = E1 ++ E2 ∧ C = C2 ++ latesR lates

/-- `Rest` for the nodes of a list, one after the other. -/
def RestL : List Nd → List Lab → List Spec → Prop
  | [], E, C => E = [] ∧ C = []
  | n :: ns, E, C => ∃ E1 E2 C1 C2, E = E1 ++ E2 ∧ C = C1 ++ C2 ∧ Rest n E1 C1 ∧ RestL ns E2 C2

/-- `f` is `Rest` for the content of the branch with each of the keys `ks`, also if the current batch had skipped it. -/
def RestF : List Nd → List Nat → (Nat → List Lab × List Spec) → Prop
  | [], _, _ => True
  | n :: ns, ks, f => (n.key ∈ ks → RestS n (f n.key).1 (f n.key).2) ∧ RestF ns (ks.filter (· ≠ n.key)) f

/-- `Rest` for a branch that is selected; the content of a block has only branches. -/
def RestS : Nd → List Lab → List Spec → Prop
  | .item _ _ _ _ kids, E, C => RestL kids E C
  | _, _, _ => True
end

/-- A change of the records that does not change what waits. -/
structure Tame (m : Mk) : Prop where
  r : ∀ r, (m.r r).x.todo = r.x.todo
  b : ∀ r, (m.b r).x.todo = r.x.todo
  e : ∀ x, (m.e x).x.todo = x.x.todo ∧ (m.e x).spec = x.spec ∧ (m.e x).ran = x.ran

theorem mark_todo (p : Phase) (bl : Bool) (S : Sto) (ws : List CE) (e : CE) (x : Eff) : (x.mark p bl S ws e).todo = x.todo := by
  unfold Eff.mark; split
  · cases p <;> simp only <;> split <;> rfl
  · rfl

theorem tame_mark (p : Phase) (S : Sto) (ws : List CE) : Tame (markM p S ws) := ⟨fun _ => mark_todo _ _ _ _ _ _, fun _ => mark_todo _ _ _ _ _ _, fun _ => ⟨mark_todo _ _ _ _ _ _, rfl, rfl⟩⟩

theorem tame_id : Tame .id := ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem stop_e {m : Mk} (h : Tame m) (x : ENd) : (m.e x).stop = x.stop := by unfold ENd.stop; rw [(h.e x).2.1, (h.e x).2.2]

mutual
theorem stop_map {m : Mk} (h : Tame m) : ∀ n : Nd, (n.map m).stop = n.stop
  | .text _ => rfl
  | .el _ _ _ kids => stop_mapL h kids
  | .blk _ _ _ _ _ _ items => stop_mapL h items
  | .item _ _ _ _ kids => stop_mapL h kids
  | .inst _ _ pres tpl lates => by
    have : ∀ xs : List ENd, (xs.map m.e).flatMap ENd.stop = xs.flatMap ENd.stop := fun xs => by
      rw [List.flatMap_map]; exact congrArg (fun f => xs.flatMap f) (funext fun x => stop_e h x)
    simp only [Nd.map, Nd.stop, stop_mapL h tpl, this]

theorem stop_mapL {m : Mk} (h : Tame m) : ∀ ns : List Nd, stopL (mapL m ns) = stopL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, stopL, stop_map h n, stop_mapL h ns]
end

theorem presR_map {m : Mk} (h : Tame m) : ∀ (xs : List ENd) (E : List Lab), presR (xs.map m.e) E ↔ presR xs E
  | [], _ => .rfl
  | x :: xs, E => by simp only [List.map_cons, presR, presR_map h xs, (h.e x).1, stop_e h, (h.e x).2.1]

theorem latesR_map {m : Mk} (h : Tame m) (xs : List ENd) : latesR (xs.map m.e) = latesR xs := by
  unfold latesR
  rw [List.filter_map, List.map_map]
  have h1 : ((fun x : ENd => x.x.todo) ∘ m.e) = fun x => x.x.todo := funext fun x => (h.e x).1
  have h2 : ((fun x : ENd => x.spec) ∘ m.e) = fun x => x.spec := funext fun x => (h.e x).2.1
  rw [h1, h2]

theorem key_map (m : Mk) (n : Nd) : (n.map m).key = n.key := by cases n <;> rfl

theorem any_key (m : Mk) (k : Nat) : ∀ ns : List Nd, (mapL m ns).any (fun n => n.key = k) = ns.any fun n => n.key = k
  | [] => rfl
  | n :: ns => by simp only [mapL, List.any_cons, key_map, any_key m k ns]

theorem gone_map {m : Mk} (h : Tame m) (f : Nat → Bool) : ∀ ns : List Nd, stopL ((mapL m ns).filter fun n => f n.key) = stopL (ns.filter fun n => f n.key)
  | [] => rfl
  | n :: ns => by
    simp only [mapL, List.filter_cons, key_map]
    split <;> simp only [stopL, stop_map h, gone_map h f ns]

mutual
/-- The marks of a write do not change what waits. -/
theorem rest_map {m : Mk} (h : Tame m) : ∀ (n : Nd) (E : List Lab) (C : List Spec), Rest (n.map m) E C ↔ Rest n E C
  | .text _, _, _ => .rfl
  | .el _ _ _ kids, E, C => restL_map h kids E C
  | .blk b L env n p r items, E, C => by
    have hg : ∀ kept : List Nat, stopL ((mapL m items).filter fun n => !kept.contains n.key) = stopL (items.filter fun n => !kept.contains n.key) :=
      fun kept => gone_map h (fun k => !kept.contains k) items
    simp only [Nd.map, Rest, restL_map h items, restF_map h items, h.b, any_key, hg]
  | .item _ _ _ hh kids, E, C => by simp only [Nd.map, Rest, restL_map h kids]
  | .inst _ _ pres tpl lates, E, C => by simp only [Nd.map, Rest, restL_map h tpl, presR_map h, latesR_map h]

theorem restL_map {m : Mk} (h : Tame m) : ∀ (ns : List Nd) (E : List Lab) (C : List Spec), RestL (mapL m ns) E C ↔ RestL ns E C
  | [], _, _ => .rfl
  | n :: ns, E, C => by simp only [mapL, RestL, rest_map h n, restL_map h ns]

theorem restF_map {m : Mk} (h : Tame m) : ∀ (ns : List Nd) (ks : List Nat) (f : Nat → List Lab × List Spec), RestF (mapL m ns) ks f ↔ RestF ns ks f
  | [], _, _ => .rfl
  | n :: ns, ks, f => by simp only [mapL, RestF, restS_map h n, restF_map h ns, key_map]

theorem restS_map {m : Mk} (h : Tame m) : ∀ (n : Nd) (E : List Lab) (C : List Spec), RestS (n.map m) E C ↔ RestS n E C
  | .item _ _ _ _ kids, E, C => restL_map h kids E C
  | .text _, _, _ | .el _ _ _ _, _, _ | .blk _ _ _ _ _ _ _, _, _ | .inst _ _ _ _ _, _, _ => .rfl
end

end SvelteSSR.Pkg00Front24
