/-
  Annex D.7 (SvelteSSR), work package 00-front-28: what `hydrate` does with the nodes of a target, whatever they are: which differences it
  repairs without a warning, and which make it empty the target and mount the component (sec-hydrate, conformance.profile.hydration).

  * `repair_adopt`: the repairs of blocks change nothing where the blocks are those of the server;
  * `each_repaired`: an `{#each}` block with more or fewer items than on the server is repaired (each.hydrate.count), if the items that both
    have can be hydrated;
  * `hydrateDoc`: steps 2 to 9 of sec-hydrate; `mismatch_iff`, `no_marker`, `hydrate_doc`, `server_adopted`, `trailing_mismatch`.
-/
import SvelteSSR.Pkg00Front28Hydrate
import SvelteSSR.Pkg00Front28Bare

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env)
open SvelteSSR.Pkg00Front22 (Nd Blk Rec domL Sto Mk mapL)
open SvelteSSR.Pkg00Front24 (NN NCur AOut oldL claimM adopt adoptL adoptText mendW mendsN mendsL glue opens between rootAt adoptRoot claimM_some Claims Stop)

set_option autoImplicit false

/-! ## At the end of a block nothing is claimed -/

theorem claim_ne {m d : Str} (h : d ≠ m) (i : Option Nat) (r : List NN) : claimM m (.com i d :: r) = none := by simp [claimM, h]

theorem open_close {M : Markers} (hM : M.OK) (b : Branch) : M.close ≠ M.opening b := fun e => by
  have := hM.close_not_open; rw [e, hM.opening_isOpen] at this; cases this

theorem between_close {M : Markers} {m : Str} (h : M.close ≠ m) (ms : List Str) (f : NCur → Option AOut) (i : Option Nat) (r : List NN) (hs : List (List NN)) :
    between m ms f ⟨.com i M.close :: r, hs⟩ = none := by simp [between, claim_ne h]

theorem shut_close {M : Markers} {m : Str} (h : M.close ≠ m) (f : NCur → Option AOut) (i : Option Nat) (r : List NN) (hs : List (List NN)) :
    shut M m f ⟨.com i M.close :: r, hs⟩ = none := by simp [shut, claim_ne h]

mutual
/-- At the closing marker of a block, a node claims nothing, or it is a mismatch. -/
theorem repair_close {M : Markers} (hM : M.OK) (i : Option Nat) (r : List NN) : ∀ (n : Nd) (g : Bool) (hs : List (List NN)) (o : AOut),
    repair M g n ⟨.com i M.close :: r, hs⟩ = some o → o.rest.here = .com i M.close :: r
  | .text x, g, hs, o, h => by
    simp only [repair, adopt] at h
    split at h
    · simp [claim_ne (open_close hM .html)] at h
    · cases h; rfl
  | .el tag as click kids, g, hs, o, h => by
    simp only [repair] at h
    split at h
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨x, -, h2⟩ := h
        split at h2
        · cases h2; rfl
        · cases h2
      · cases h
    · split at h
      · exact repairL_close hM i r kids g hs o h
      · cases h
  | .blk b L env born p x items, g, hs, o, h => by
    cases b with
    | each k t => simp only [repair, shut_close (open_close hM .each)] at h; cases h
    | ifb a b =>
      have h1 : M.close ≠ opens M (.ifb a b) items := open_close hM _
      simp only [repair, between_close h1, Option.orElse_none, other, Option.bind_some, shut_close (open_close hM _)] at h
      cases h
  | .item k born s hh kids, g, hs, o, h => by
    simp only [repair] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨x, h1, q, h2, -⟩ := h
      rw [repairL_close hM i r kids false hs x h1, claim_ne (Ne.symm hM.sep_ne_close)] at h2
      cases h2
    · cases h
  | .inst L born pres tpl lates, g, hs, o, h => by
    simp only [repair, between_close (open_close hM .comp)] at h; cases h

theorem repairL_close {M : Markers} (hM : M.OK) (i : Option Nat) (r : List NN) : ∀ (ns : List Nd) (g : Bool) (hs : List (List NN)) (o : AOut),
    repairL M g ns ⟨.com i M.close :: r, hs⟩ = some o → o.rest.here = .com i M.close :: r
  | [], _, hs, o, h => by cases h; rfl
  | n :: ns, g, hs, o, h => by
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    have a := repair_close hM i r n _ hs x h1
    obtain ⟨xh, xs, ⟨r1, r2⟩, w⟩ := x
    dsimp only at a h2 ⊢
    subst a
    exact repairL_close hM i r ns g r2 y h2
end

/-! ## Items -/

/-- An item of a block. -/
def isItem : Nd → Bool
  | .item .. => true
  | _ => false

/-- An item is not hydrated from the closing marker of its block. -/
theorem item_close {M : Markers} (hM : M.OK) {n : Nd} (hn : isItem n = true) {g : Bool} {c : NCur} {o : AOut} (h : repair M g n c = some o) :
    claimM M.close c.here = none := by
  cases hc : claimM M.close c.here with
  | none => rfl
  | some q =>
    obtain ⟨xs, hs⟩ := c
    cases xs with
    | nil => cases hc
    | cons x xs =>
      cases x with
      | text i d => cases hc
      | el i ns m as cs => cases hc
      | com i d =>
        simp only [claimM] at hc
        split at hc
        · rename_i hd
          subst hd
          cases n with
          | item k born s hh kids =>
            simp only [repair] at h
            split at h
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
              obtain ⟨x, h1, q, h2, -⟩ := h
              rw [repairL_close hM i xs kids false hs x h1, claim_ne (Ne.symm hM.sep_ne_close)] at h2
              cases h2
            · cases h
          | _ => cases hn
        · cases hc

theorem item_glue {M : Markers} {n : Nd} (hn : isItem n = true) (g g' : Bool) : repair M g n = repair M g' n := by
  cases n with
  | item k born s hh kids => funext c; simp only [repair]
  | _ => cases hn

/-- **Items that both have are hydrated, the others created**: `a` are the items that the server output has, `b` those after them. -/
theorem items_more {M : Markers} (hM : M.OK) : ∀ (a b : List Nd) (g : Bool) (c : NCur) (o : AOut), a.all isItem = true → repairL M g a c = some o →
    (claimM M.close o.rest.here).isSome = true →
    repairI M (a ++ b) c = some ⟨o.here ++ (make b o.rest).here, o.heads ++ (make b o.rest).heads, o.rest, o.warns⟩
  | [], b, g, c, o, _, h, hc => by
    cases h
    cases b with
    | nil => rfl
    | cons n b => simp only [List.nil_append, repairI, hc, ite_true]; rfl
  | n :: a, b, g, c, o, ha, h, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    have h3 := items_more hM a b g x.rest y ha.2 h2 hc
    rw [item_glue ha.1 _ false] at h1
    simp only [List.cons_append, repairI, item_close hM ha.1 h1, h1, h3, Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, List.append_assoc]

/-- The items of the client if the server rendered at least as many. -/
theorem items_all {M : Markers} (hM : M.OK) : ∀ (a : List Nd) (g : Bool) (c : NCur) (o : AOut), a.all isItem = true → repairL M g a c = some o →
    repairI M a c = some o
  | [], _, _, _, _, h => h
  | n :: a, g, c, o, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    rw [item_glue ha.1 _ false] at h1
    simp only [repairI, item_close hM ha.1 h1, h1, items_all hM a g x.rest y ha.2 h2, Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

theorem skip_close {M : Markers} (j : Option Nat) (r : List NN) : skipTo M 0 (.com j M.close :: r) = some (.com j M.close :: r) := by simp [skipTo]

/-- **An `{#each}` block with another number of items is repaired** (each.hydrate.count): `a` are the items of the client that the nodes
    at the cursor can be hydrated for, `b` the further items of the client and `extra` the nodes of the further items of the server, of
    which one is empty. The items `a` have the hydrated nodes, those of `b` new ones, `extra` is removed, and there is no mismatch. -/
theorem each_repaired {M : Markers} (hM : M.OK) (g k : Bool) (t : List Tm) (L : Path) (env : Env) (born : Nat) (p : Bool) (x : Rec) (a b : List Nd)
    (i j : Option Nat) (inner extra rest : List NN) (hs : List (List NN)) (o : AOut) (ha : a.all isItem = true)
    (h : repairL M false a ⟨inner, hs⟩ = some o) (hr : o.rest.here = extra ++ .com j M.close :: rest) (he : b = [] ∨ extra = [])
    (hc : skipTo M 0 (extra ++ .com j M.close :: rest) = some (.com j M.close :: rest)) :
    repair M g (.blk (.each k t) L env born p x (a ++ b)) ⟨.com i (M.opening .each) :: inner, hs⟩ =
      some ⟨.com i (M.opening .each) :: (o.here ++ newL (liveL true (domL b)) ++ [.com j M.close]), o.heads ++ (piecesL true (domL b)).map newL,
        ⟨rest, o.rest.heads⟩, o.warns⟩ := by
  have hi : repairI M (a ++ b) ⟨inner, hs⟩ = some ⟨o.here ++ newL (liveL true (domL b)), o.heads ++ (piecesL true (domL b)).map newL, o.rest, o.warns⟩ := by
    rcases he with rfl | rfl
    · rw [List.append_nil, items_all hM a false _ o ha h]; simp [domL, liveL, piecesL, newL]
    · exact items_more hM a b false _ o ha h (by rw [hr]; simp [claimM])
  simp only [repair, shut, claimM, ite_true, hi, hr, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## The repairs extend `adopt` -/

mutual
/-- The blocks for lists have items only. -/
def tidyN : Nd → Bool
  | .text _ => true
  | .el _ _ _ kids => tidyL kids
  | .blk _ _ _ _ _ _ items => items.all isItem && tidyL items
  | .item _ _ _ _ kids => tidyL kids
  | .inst _ _ _ tpl _ => tidyL tpl

/-- `tidyN` of each node. -/
def tidyL : List Nd → Bool
  | [] => true
  | n :: ns => tidyN n && tidyL ns
end

theorem isItem_map (m : Mk) (n : Nd) : isItem (n.map m) = isItem n := by cases n <;> rfl

theorem all_map (m : Mk) : ∀ ns : List Nd, (mapL m ns).all isItem = ns.all isItem
  | [] => rfl
  | n :: ns => by simp only [mapL, List.all_cons, isItem_map, all_map m ns]

mutual
theorem tidy_map (m : Mk) : ∀ n : Nd, tidyN (n.map m) = tidyN n
  | .text _ => rfl
  | .el _ _ _ kids => by simp only [Nd.map, tidyN, tidy_mapL m kids]
  | .blk _ _ _ _ _ _ items => by simp only [Nd.map, tidyN, all_map, tidy_mapL m items]
  | .item _ _ _ _ kids => by simp only [Nd.map, tidyN, tidy_mapL m kids]
  | .inst _ _ _ tpl _ => by simp only [Nd.map, tidyN, tidy_mapL m tpl]

theorem tidy_mapL (m : Mk) : ∀ ns : List Nd, tidyL (mapL m ns) = tidyL ns
  | [] => rfl
  | n :: ns => by simp only [mapL, tidyL, tidy_map m n, tidy_mapL m ns]
end

theorem tidy_keys {f : Nat → Sto → Pkg00Front22.Made Nd} (hf : ∀ k S, isItem (f k S).n = true ∧ tidyN (f k S).n = true) :
    ∀ (ks : List Nat) (S : Sto), (Pkg00Front22.mkKeys f ks S).n.all isItem = true ∧ tidyL (Pkg00Front22.mkKeys f ks S).n = true
  | [], _ => ⟨rfl, rfl⟩
  | k :: ks, S => by
    obtain ⟨h1, h2⟩ := tidy_keys hf ks (f k S).S
    simp only [Pkg00Front22.mkKeys, List.all_cons, tidyL, isItem_map, tidy_map, hf k S, h1, h2, Bool.and_self, and_self]

mutual
/-- The tree of a new instance. -/
theorem tidy_inst : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), tidyN (Pkg00Front22.inst t L env S).n = true
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, env, S => by simp only [Pkg00Front22.inst, tidyN]; exact tidy_instL kids L 0 env _
  | .ifb c a b, L, env, S => by
    simp only [Pkg00Front22.inst, tidyN, tidyL, List.all_cons, List.all_nil, isItem, Bool.and_true, Bool.true_and]
    split
    · exact tidy_instL a _ 0 env _
    · exact tidy_instL b _ 0 env _
  | .each keyed c body, L, env, S => by
    simp only [Pkg00Front22.inst, tidyN, Bool.and_eq_true]
    exact tidy_keys (fun k S => ⟨rfl, by simp only [tidyN]; exact tidy_instL body _ 0 _ _⟩) _ _
  | .comp props script body, L, env, S => by simp only [Pkg00Front22.inst, tidyN]; exact tidy_instL body L 0 _ _

theorem tidy_instL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), tidyL (Pkg00Front22.instL ts L i env S).n = true
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by
    simp only [Pkg00Front22.instL, tidyL, tidy_map, tidy_inst t _ env S, tidy_instL ts L (i + 1) env _, Bool.and_self]
end

theorem skip_claim {M : Markers} {l : List NN} {q : NN × List NN} (h : claimM M.close l = some q) : skipTo M 0 l = some l := by
  cases l with
  | nil => cases h
  | cons x l =>
    cases x with
    | com i d =>
      simp only [claimM] at h
      split at h
      · rename_i hd; subst hd; exact skip_close _ _
      · cases h
    | text i d => cases h
    | el i ns n as cs => cases h

theorem between_mono {m : Str} {ms : List Str} {f f' : NCur → Option AOut} (hf : ∀ c o, f c = some o → f' c = some o) {c : NCur} {o : AOut}
    (h : between m ms f c = some o) : between m ms f' c = some o := by
  simp only [between, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
  obtain ⟨p, h1, r, h2, h3⟩ := h
  exact ⟨p, h1, r, hf _ _ h2, h3⟩

theorem between_shut {M : Markers} {m : Str} {f f' : NCur → Option AOut} (hf : ∀ c o, f c = some o → f' c = some o) {c : NCur} {o : AOut}
    (h : between m [M.close] f c = some o) : shut M m f' c = some o := by
  simp only [between, between.ends, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, h1, r, h2, q, ⟨q', h3, q'', rfl, rfl⟩, rfl⟩ := h
  have hs := skip_claim h3
  simp only [shut, h1, hf _ _ h2, hs, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

mutual
/-- **Where the blocks are those of the server, the repairs do nothing else**: `repair` agrees with `adopt` of package 00-front-24. -/
theorem repair_adopt {M : Markers} (hM : M.OK) : ∀ (n : Nd) (g : Bool) (c : NCur) (o : AOut), tidyN n = true → adopt M g n c = some o → repair M g n c = some o
  | .text r, g, c, o, _, h => by simpa only [repair] using h
  | .el tag as click kids, g, c, o, ht, h => by
    simp only [tidyN] at ht
    simp only [adopt] at h
    simp only [repair]
    split at h
    · rename_i hh; rw [ite_eq_left hh]
      split at h
      · rename_i p hs hc
        simp only [hc]
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
        obtain ⟨r, h1, h2⟩ := h
        exact ⟨r, between_mono (fun c o => repairL_adopt hM kids false c o ht) h1, h2⟩
      · cases h
    · rename_i hh; rw [ite_eq_right hh]
      split at h
      · rename_i hs; rw [ite_eq_left hs]; exact repairL_adopt hM kids g c o ht h
      · rename_i hs; rw [ite_eq_right hs]
        split at h
        · rename_i i ns nm sv cs rest hc
          simp only [hc]
          split at h
          · rename_i he; rw [ite_eq_left he]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
            obtain ⟨r, h1, h2⟩ := h
            exact ⟨r, repairL_adopt hM kids false _ _ ht h1, h2⟩
          · cases h
        · cases h
  | .blk b L env born p r items, g, c, o, ht, h => by
    simp only [tidyN, Bool.and_eq_true] at ht
    simp only [adopt] at h
    cases b with
    | each k t =>
      simp only [repair]
      exact between_shut (fun c o e => items_all hM items false c o ht.1 (repairL_adopt hM items false c o ht.2 e)) h
    | ifb x y =>
      simp only [repair, between_mono (fun c o => repairL_adopt hM items false c o ht.2) h, Option.orElse_some]
  | .item k born s hh kids, g, c, o, ht, h => by
    simp only [tidyN] at ht
    simp only [adopt] at h
    simp only [repair]
    split at h
    · rename_i hs; rw [ite_eq_left hs]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
      obtain ⟨r, h1, h2⟩ := h
      exact ⟨r, repairL_adopt hM kids false _ _ ht h1, h2⟩
    · cases h
  | .inst L born pres tpl lates, g, c, o, ht, h => by
    simp only [tidyN] at ht
    simp only [adopt] at h
    simp only [repair]
    exact between_mono (fun c o => repairL_adopt hM tpl false c o ht) h

theorem repairL_adopt {M : Markers} (hM : M.OK) : ∀ (ns : List Nd) (g : Bool) (c : NCur) (o : AOut), tidyL ns = true → adoptL M g ns c = some o → repairL M g ns c = some o
  | [], _, _, _, _, h => h
  | n :: ns, g, c, o, ht, h => by
    simp only [tidyL, Bool.and_eq_true] at ht
    simp only [adoptL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def]
    obtain ⟨x, h1, y, h2, h3⟩ := h
    exact ⟨x, repair_adopt hM n _ _ _ ht.1 h1, y, repairL_adopt hM ns g _ _ ht.2 h2, h3⟩
end

/-! ## The warnings of a hydration that succeeds -/

/-- The warnings are only those of the values that stay. -/
def Mild (ws : List String) : Prop := ∀ w ∈ ws, w = "hydration_html_changed" ∨ w = "hydration_attribute_changed"

theorem Mild.nil : Mild [] := fun _ h => by cases h

theorem Mild.append {a b : List String} (h : Mild a) (k : Mild b) : Mild (a ++ b) := fun w hw => (List.mem_append.mp hw).elim (h w) (k w)

theorem mendW_mild (tag : EName) (as : List (String × Pkg00Front11.Val)) (sv : List (Str × Str)) : Mild (mendW tag as sv) := fun w hw => by
  simp only [mendW, List.mem_filterMap] at hw
  obtain ⟨a, -, h⟩ := hw
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact .inr h.2.symm

theorem between_mild {m : Str} {ms : List Str} {f : NCur → Option AOut} (hf : ∀ c o, f c = some o → Mild o.warns) {c : NCur} {o : AOut}
    (h : between m ms f c = some o) : Mild o.warns := by
  obtain ⟨x, xs, r, y, ys, -, -, h2, -, -, rfl⟩ := Pkg00Front24.between_some h
  have := hf _ _ h2; exact this

theorem shut_mild {M : Markers} {m : Str} {f : NCur → Option AOut} (hf : ∀ c o, f c = some o → Mild o.warns) {c : NCur} {o : AOut}
    (h : shut M m f c = some o) : Mild o.warns := by
  obtain ⟨x, xs, r, l, q, -, -, h2, -, -, rfl⟩ := shut_some h
  have := hf _ _ h2; exact this

mutual
/-- **A repair warns only of values that stay** (if.hydrate.mismatch, each.hydrate.count, hydrate.text.repair, hydrate.attribute.repair). -/
theorem repair_mild (M : Markers) : ∀ (n : Nd) (g : Bool) (c : NCur) (o : AOut), repair M g n c = some o → Mild o.warns
  | .text r, g, c, o, h => by
    simp only [repair, adopt] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨p, -, x, -, q, -, rfl⟩ := h
      dsimp only
      split
      · exact .nil
      · exact fun w hw => .inl (List.mem_singleton.mp hw)
    · cases h
      unfold adoptText
      split
      · split <;> exact .nil
      · exact .nil
  | .el tag as click kids, g, c, o, h => by
    simp only [repair] at h
    split at h
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨r, h1, h2⟩ := h
        split at h2
        · cases h2; have := between_mild (repairL_mild M kids false) h1; exact this
        · cases h2
      · cases h
    · split at h
      · exact repairL_mild M kids g c o h
      · split at h
        · split at h
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
            obtain ⟨r, h1, h2⟩ := h
            split at h2
            · cases h2; exact (mendW_mild _ _ _).append (repairL_mild M kids false _ _ h1)
            · cases h2
          · cases h
        · cases h
  | .blk b L env born p r items, g, c, o, h => by
    cases b with
    | each k t => exact shut_mild (repairI_mild M items) h
    | ifb x y =>
      simp only [repair] at h
      cases h1 : between (opens M (.ifb x y) items) [M.close] (repairL M false items) c with
      | some o' => rw [h1] at h; cases h; exact between_mild (repairL_mild M items false) h1
      | none =>
        rw [h1] at h
        replace h : (other M (.ifb x y) items).bind (fun m => shut M m (fun c => some (make items c)) c) = some o := h
        obtain ⟨m, -, h2⟩ := Option.bind_eq_some_iff.mp h
        exact shut_mild (M := M) (m := m) (f := fun c => some (make items c)) (fun c o e => by cases e; exact .nil) h2
  | .item k born s hh kids, g, c, o, h => by
    simp only [repair] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨r, h1, q, -, rfl⟩ := h
      have := repairL_mild M kids false _ _ h1; exact this
    · cases h
  | .inst L born pres tpl lates, g, c, o, h => between_mild (repairL_mild M tpl false) h

theorem repairL_mild (M : Markers) : ∀ (ns : List Nd) (g : Bool) (c : NCur) (o : AOut), repairL M g ns c = some o → Mild o.warns
  | [], _, _, _, h => by cases h; exact .nil
  | n :: ns, g, c, o, h => by
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    exact (repair_mild M n _ _ _ h1).append (repairL_mild M ns g _ _ h2)

theorem repairI_mild (M : Markers) : ∀ (ns : List Nd) (c : NCur) (o : AOut), repairI M ns c = some o → Mild o.warns
  | [], _, _, h => by cases h; exact .nil
  | n :: ns, c, o, h => by
    simp only [repairI] at h
    split at h
    · cases h; exact .nil
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, h1, y, h2, rfl⟩ := h
      exact (repair_mild M n _ _ _ h1).append (repairI_mild M ns _ _ h2)
end

/-! ## `hydrate` on any target -/

/-- A target after `hydrate`: its nodes, the contents of the `<svelte:head>` elements of the instance, the warnings, and whether the
    hydration failed and the component was mounted. -/
structure Left where
  here : List NN
  heads : List (List NN)
  warns : List String
  failed : Bool

/-- The target after steps 8 and 9 of sec-hydrate: emptied, with the content of the mounted component. What the failed attempt leaves in
    `document.head` is not modelled. -/
def mounted (n : Nd) (ws : List String) : Left := ⟨newL (liveL true n.dom), (piecesL true n.dom).map newL, ws, true⟩

/-- **`hydrate` with `recover` not false** (sec-hydrate), for the tree `n` that the component has with the values of the client, on the
    nodes `ns` in the target and `hs` in `document.head`. Without a start marker the hydration fails without a warning (step 3); if a
    difference cannot be repaired, with `hydration_mismatch` (sec-hydration-mismatch). -/
def hydrateDoc (M : Markers) (n : Nd) (ns : List NN) (hs : List (List NN)) : Left :=
  if (rootAt M ns).isNone then mounted n []
  else match repairRoot M n ns hs with
    | some o => ⟨o.here, o.heads, o.warns, false⟩
    | none => mounted n ["hydration_mismatch"]

theorem root_mild {M : Markers} {n : Nd} (hM : M.OK) (ht : tidyN n = true) {ns : List NN} {hs : List (List NN)} {o : AOut} (h : repairRoot M n ns hs = some o) :
    Mild o.warns := by
  unfold repairRoot at h
  cases ha : adoptRoot M n ns hs with
  | some o' =>
    rw [ha] at h; cases h
    simp only [adoptRoot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
    obtain ⟨r, -, x, h2, q, -, rfl⟩ := ha
    have := repair_mild M n _ _ _ (repair_adopt hM n _ _ _ ht h2); exact this
  | none =>
    rw [ha] at h
    replace h : (do
      let r ← rootAt M ns
      let o ← repair M false n ⟨r.2.2, hs⟩
      let q ← claimM M.close o.rest.here
      pure ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ : Option AOut) = some o := h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, -, x, h2, q, -, rfl⟩ := h
    have := repair_mild M n _ _ _ h2; exact this

/-- **When `hydration_mismatch` is given** (hydrate.mismatch.warning): exactly if the target has a start marker and the difference is not
    one that is repaired. So a difference of texts, attributes, branches or numbers of items that is repaired gives no such warning, and a
    target without a server output neither. -/
theorem mismatch_iff {M : Markers} {n : Nd} (hM : M.OK) (ht : tidyN n = true) (ns : List NN) (hs : List (List NN)) :
    "hydration_mismatch" ∈ (hydrateDoc M n ns hs).warns ↔ (rootAt M ns).isSome = true ∧ repairRoot M n ns hs = none := by
  unfold hydrateDoc
  cases hr : rootAt M ns with
  | none => simp [mounted]
  | some r =>
    cases ho : repairRoot M n ns hs with
    | none => simp [mounted]
    | some o =>
      have hm := root_mild hM ht ho
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, reduceCtorEq, and_false, iff_false]
      exact fun h => by rcases hm _ h with h | h <;> revert h <;> decide

/-- **A target without a server output** (api.hydrate.no-output): the hydration fails without a warning, all nodes are removed, and the
    target has the content of the mounted component. -/
theorem no_marker {M : Markers} {n : Nd} {ns : List NN} {hs : List (List NN)} (h : ∀ i, NN.com i (M.opening .root) ∉ ns) :
    hydrateDoc M n ns hs = mounted n [] := by
  have hr : ∀ ns : List NN, (∀ i, NN.com i (M.opening .root) ∉ ns) → rootAt M ns = none := by
    intro ns
    induction ns with
    | nil => intro _; rfl
    | cons x ns ih =>
      intro h
      have h1 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
      cases x with
      | com i d =>
        have hd : d ≠ M.opening .root := fun e => h i (by rw [e]; exact List.mem_cons_self)
        simp only [rootAt, claimM, hd, ite_false, h1, Option.map_none]
      | text i d => simp only [rootAt, claimM, h1, Option.map_none]
      | el i ns n as cs => simp only [rootAt, claimM, h1, Option.map_none]
  unfold hydrateDoc; rw [hr ns h]; rfl

/-- **The document after `hydrate`** (api.hydrate.mismatch-recover, api.hydrate.surrounding, conformance.profile.hydration): whatever the
    target contains, its content is that of the client, for components without the values that hydration keeps. If the hydration succeeds,
    it stands between nodes of the target, and the nodes of the target that are still there have their order and parents; if it fails,
    the target has nothing else and no node of before. -/
theorem hydrate_doc {M : Markers} {n : Nd} (hm : mendsN n = true) (ns : List NN) (hs : List (List NN)) :
    ((hydrateDoc M n ns hs).failed = false → (∃ pre post, stripList (Pkg00Front24.plainL (hydrateDoc M n ns hs).here) = pre ++ liveL true n.dom ++ post) ∧
      Emb (oldL (hydrateDoc M n ns hs).here) (oldL ns)) ∧
    ((hydrateDoc M n ns hs).failed = true → stripList (Pkg00Front24.plainL (hydrateDoc M n ns hs).here) = liveL true n.dom ∧ oldL (hydrateDoc M n ns hs).here = []) := by
  unfold hydrateDoc
  split
  · exact ⟨fun h => (by cases h), fun _ => ⟨(new_shows n hm).1, new_oldL _⟩⟩
  · split
    · rename_i o ho
      obtain ⟨⟨pre, post, -, h1, -⟩, h2, -⟩ := repaired hm ho
      exact ⟨fun _ => ⟨⟨pre, post, h1⟩, h2⟩, fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun _ => ⟨(new_shows n hm).1, new_oldL _⟩⟩

/-- The tree of a component. -/
abbrev treeOf (p : App) : Nd := (Pkg00Front22.inst p.tm [] [] .empty).n

theorem tree_of (p : App) : (Pkg00Front22.mountApp p).1.tree = some (treeOf p) := rfl

/-- Where the hydration of the server output is before the end marker, if `more` stands between the content and the end marker. -/
theorem server_run (M : Markers) (p : App) {pre more post : List (DNode Unit)} {ns : List NN} {hs : List (List NN)}
    (hp : ∀ n ∈ pre, n ≠ .comment (M.opening .root)) (hq : Stop (more ++ .comment M.close :: post))
    (h1 : Pkg00Front24.plainL ns = pre ++ .comment (M.opening .root) :: (liveL true (Pkg00Front22.srv M p.tm [] [] .empty).2 ++ (more ++ .comment M.close :: post)))
    (h2 : hs.map Pkg00Front24.plainL = Pkg00Front22.headPieces M p) :
    ∃ r o, rootAt M ns = some r ∧ adopt M false (treeOf p) ⟨r.2.2, hs⟩ = some o ∧ Pkg00Front24.plainL o.rest.here = more ++ .comment M.close :: post := by
  obtain ⟨r, a1, a2⟩ := Pkg00Front24.root_plain hp h1
  have h3 : hs.map Pkg00Front24.plainL = piecesL true (Pkg00Front22.srv M p.tm [] [] .empty).2 ++ [] := by
    rw [h2]
    simp only [Pkg00Front22.headPieces, Pkg00Front22.outNodes, rootOut, List.cons_append, Pkg00Front11.head_comment, headL_append, piecesL, piecesN, List.append_nil]
  obtain ⟨o, b1, b2, -⟩ := Pkg00Front24.adopt_server M p.tm [] [] .empty false ⟨r.2.2, hs⟩ _ [] (fun _ => hq) a2 h3
  exact ⟨r, o, a1, b1, b2⟩

/-- **`hydrate` on the server output, with other nodes around it** (api.hydrate.adopt, api.hydrate.surrounding, conformance.profile.hydration):
    it succeeds, there is no `hydration_mismatch`, and all nodes of the target are still there, in the same order and the same parents. -/
theorem server_adopted {M : Markers} (hM : M.OK) (p : App) {pre post : List (DNode Unit)} {ns : List NN} {hs : List (List NN)}
    (hp : ∀ n ∈ pre, n ≠ .comment (M.opening .root)) (h1 : Pkg00Front24.plainL ns = pre ++ (Pkg00Front22.bodyNodes M p ++ post)) (h2 : hs.map Pkg00Front24.plainL = Pkg00Front22.headPieces M p) :
    (hydrateDoc M (treeOf p) ns hs).failed = false ∧ "hydration_mismatch" ∉ (hydrateDoc M (treeOf p) ns hs).warns ∧
      oldL (hydrateDoc M (treeOf p) ns hs).here = oldL ns := by
  obtain ⟨r, o, a1, a2, a3⟩ := server_run M p (more := []) (post := post) hp (Pkg00Front24.stop_com _ _) (by
    rw [h1]
    simp only [Pkg00Front22.bodyNodes, Pkg00Front22.outNodes, rootOut, List.cons_append, Pkg00Front11.live_comment, liveL_append, liveL, liveN, List.append_nil, List.nil_append,
      List.append_assoc]) h2
  obtain ⟨q, b1, -⟩ := Pkg00Front24.claimM_plain (m := M.close) (xs := post) a3
  have he : adoptRoot M (treeOf p) ns hs = some ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ := by
    simp only [adoptRoot, a1, a2, b1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have hr : repairRoot M (treeOf p) ns hs = some ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ := by
    unfold repairRoot; rw [he]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold hydrateDoc; rw [a1, hr]; rfl
  · rw [mismatch_iff hM (tidy_inst _ _ _ _), hr]; simp
  · have := (Pkg00Front24.hydrate_keeps he).1
    unfold hydrateDoc; rw [a1, hr]; exact this

/-- **`hydrate` on the HTML of `render`** (api.hydrate.adopt, conformance.profile.hydration): `server_adopted` for the nodes that the parser makes
    of the string, for every component whose source satisfies the two conditions, and whatever names they have. The contents of the
    `<svelte:head>` elements are those of `headPieces`; `read_render` says that the parser reads them. -/
theorem render_adopted {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) (hb : p.bare = true) {ns : List NN} {hs : List (List NN)}
    (h1 : Pkg00Front24.plainL ns = parseBody (Pkg00Front22.render M p)) (h2 : hs.map Pkg00Front24.plainL = Pkg00Front22.headPieces M p) :
    (hydrateDoc M (treeOf p) ns hs).failed = false ∧ "hydration_mismatch" ∉ (hydrateDoc M (treeOf p) ns hs).warns ∧
      oldL (hydrateDoc M (treeOf p) ns hs).here = oldL ns :=
  server_adopted hM p (pre := []) (post := []) (fun _ h => by cases h) (by rw [h1, (read_render hM h hb).1]; simp) h2

/-- **Nodes after the content of the root instance are a mismatch** (hydrate.mismatch.trailing, api.hydrate.mismatch-recover): if a node other
    than a Text node or an end marker stands between the content of the server output and its end marker, `hydrate` warns with
    `hydration_mismatch`, and the target has the content of the mounted component only. -/
theorem trailing_mismatch {M : Markers} (hM : M.OK) (p : App) {pre more post : List (DNode Unit)} {x : DNode Unit} {ns : List NN} {hs : List (List NN)}
    (hp : ∀ n ∈ pre, n ≠ .comment (M.opening .root)) (hx : ∀ d, x ≠ .text d) (hx' : x ≠ .comment M.close)
    (h1 : Pkg00Front24.plainL ns = pre ++ .comment (M.opening .root) :: (liveL true (Pkg00Front22.srv M p.tm [] [] .empty).2 ++ (x :: more ++ .comment M.close :: post)))
    (h2 : hs.map Pkg00Front24.plainL = Pkg00Front22.headPieces M p) :
    hydrateDoc M (treeOf p) ns hs = mounted (treeOf p) ["hydration_mismatch"] := by
  obtain ⟨r, o, a1, a2, a3⟩ := server_run M p (more := x :: more) hp (fun d ys h => by simp only [List.cons_append, List.cons.injEq] at h; exact hx d h.1) h1 h2
  have hc : claimM M.close o.rest.here = none := by
    cases hq : claimM M.close o.rest.here with
    | none => rfl
    | some q =>
      obtain ⟨b1, b2⟩ := claimM_some hq
      rw [b1] at a3
      simp only [Pkg00Front24.plainL, List.cons_append, List.cons.injEq] at a3
      exact absurd (a3.1.symm.trans b2) hx'
  have hr : repairRoot M (treeOf p) ns hs = none := by
    have e1 : adoptRoot M (treeOf p) ns hs = none := by
      simp only [adoptRoot, a1, a2, hc, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
    unfold repairRoot
    rw [e1]
    simp only [a1, repair_adopt hM _ _ _ _ (tidy_inst _ _ _ _) a2, hc, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.orElse_none]
  unfold hydrateDoc; rw [a1, hr]; rfl

end SvelteSSR.Pkg00Front28
