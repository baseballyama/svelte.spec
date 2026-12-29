/-
  Annex D.7 (SvelteSSR), work package 00-front-31: `hydrate` run on any target (sec-hydrate, sec-hydrateroot, conformance.profile.hydration,
  conformance.runtime.client).

  Package 00-front-28 says what `hydrate` does with the nodes of a target for the tree that the instance has in the end. Here hydration is run:
  `hydR` runs the scripts, evaluates the expressions and claims the nodes in one pass, as sec-hydrateroot, with the local repairs of blocks and
  texts. If it meets a difference that cannot be repaired it stops, and gives the side effects up to there. `hydrateRun` is `hydrate` with
  the option `recover`.

  * `hydR_ok`, `hydRL_ok`: `hydR` claims what `repair` claims for the tree that `inst` creates; if it succeeds, it makes this tree, with the
    signals and the side effects of `mount`; if it stops, its side effects are the first ones of `mount`;
  * `run_hydrate`: so `hydrateRun` leaves the instance that `mount` makes, whatever the target contains, the document is that of `hydrateDoc`,
    and the side effects of an attempt that was given up come before those of `mount`; `run_refused` for `recover: false`;
  * `run_trailing`: with nodes after the content the attempt did everything, and all its warnings come before `hydration_mismatch`;
  * `run_reads`: on the output of `render` for the same props nothing is given up.
-/
import SvelteSSR.Pkg00Front31
import SvelteSSR.Pkg00Front24Visit

namespace SvelteSSR.Pkg00Front31

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env Ev Exp propEnv scriptEnv itemOf keysOf closeOn)
open SvelteSSR.Pkg00Front22 (Nd Rec Sto Mk Made mapL markM same_mark newRec newAs runSc putVar mkKeys inst instL)
open SvelteSSR.Pkg00Front24 (NN NCur AOut claimM adopt mend mendW glue opens between rootAt adoptRoot)
open SvelteSSR.Pkg00Front28 (repair repairL repairI repairRoot shut skipTo make other treeOf hydrateDoc mounted Left tidyN tidy_inst repair_adopt)

set_option autoImplicit false

/-! ## Repairs do not depend on the marks of effects -/

theorem make_map {m : Mk} (h : Pkg00Front22.Same m) (ns : List Nd) (c : NCur) : make (mapL m ns) c = make ns c := by
  simp only [make, Pkg00Front22.dom_mapL h]

theorem other_map (M : Markers) (m : Mk) (b : Pkg00Front22.Blk) (items : List Nd) : other M b (mapL m items) = other M b items := by
  cases items with
  | nil => rfl
  | cons n _ => cases n <;> cases b <;> rfl

mutual
theorem repair_map (M : Markers) {m : Mk} (h : Pkg00Front22.Same m) : ∀ (n : Nd) (g : Bool), repair M g (n.map m) = repair M g n
  | .text r, g => by funext c; exact congrFun (Pkg00Front24.adopt_map M h (.text r) g) c
  | .el tag as click kids, g => by
    have hv : (as.map m.r).map (fun r => (r.name, r.v.v)) = as.map fun r => (r.name, r.v.v) := Pkg00Front22.as_mark h as
    funext c; simp only [Nd.map, repair, repair_mapL M h kids, hv]
  | .blk b L env born p r items, g => by
    funext c
    cases b with
    | each k t => simp only [Nd.map, repair]; congr 1; funext c; exact congrFun (repair_mapI M h items) c
    | ifb x y => simp only [Nd.map, repair, repair_mapL M h items, Pkg00Front24.opens_map, other_map, make_map h]
  | .item k born s hh kids, g => by funext c; simp only [Nd.map, repair, repair_mapL M h kids]
  | .inst L born pres tpl lates, g => by funext c; simp only [Nd.map, repair, repair_mapL M h tpl]

theorem repair_mapL (M : Markers) {m : Mk} (h : Pkg00Front22.Same m) : ∀ (ns : List Nd) (g : Bool), repairL M g (mapL m ns) = repairL M g ns
  | [], _ => rfl
  | n :: ns, g => by funext c; simp only [mapL, repairL, Pkg00Front24.glue_map h, repair_map M h n, repair_mapL M h ns]

theorem repair_mapI (M : Markers) {m : Mk} (h : Pkg00Front22.Same m) : ∀ ns : List Nd, repairI M (mapL m ns) = repairI M ns
  | [] => rfl
  | n :: ns => by
    funext c
    have hm := make_map h (n :: ns) c
    simp only [mapL] at hm
    simp only [mapL, repairI, repair_map M h n, repair_mapI M h ns, hm]
end

/-! ## Hydration as a run -/

/-- What an attempt did up to a difference that is a mismatch (sec-hydration-mismatch): its side effects, the teardown functions of the
    effects that ran, which run when the attempt is given up, since its effects are destroyed, and the warnings of the elements that it had claimed
    (attr.runtime.hydration-src-warning), which come before `hydration_mismatch`. -/
structure Lost where
  evs : List Ev
  gone : List Ev
  warns : List String

/-- The same after other side effects, effects with teardown functions, and warnings. -/
def Lost.after (evs gone : List Ev) (ws : List String) (e : Lost) : Lost := ⟨evs ++ e.evs, gone ++ e.gone, ws ++ e.warns⟩

/-- Nothing was done. -/
def Lost.none : Lost := ⟨[], [], []⟩

/-- The teardown functions of the effects that ran in what a run made, in the order in which effects are destroyed. -/
class Ends (α : Type) where
  stops : α → List Ev

instance : Ends Nd := ⟨Nd.stop⟩
instance : Ends (List Nd) := ⟨Pkg00Front22.stopL⟩

/-- A run of hydration: what it made, and the nodes that it leaves; or what it did before it stopped. -/
abbrev Run (α : Type) := Except Lost (Made α × AOut)

/-- Does `f` from the place `enter` on, and leaves with `leave`. -/
def wrap {α : Type} [Ends α] (enter : Option NCur) (f : NCur → Run α) (leave : AOut → Option AOut) : Run α := match enter with
  | none => .error .none
  | some c => match f c with
    | .error e => .error e
    | .ok r => match leave r.2 with
      | none => .error ⟨r.1.evs, Ends.stops r.1.n, r.2.warns⟩
      | some o => .ok (r.1, o)

/-- What a run made, as a part of something else. -/
def Run.map {α β : Type} (f : Made α → Made β) : Run α → Run β
  | .error e => .error e
  | .ok r => .ok (f r.1, r.2)

/-- The text after the place can belong to what follows (`glue`), before the nodes there are created. -/
def glueT (env : Env) (g : Bool) : List Tm → Bool
  | [] => g
  | .text e :: _ => !Pkg00Front24.isHtml (e.close env)
  | .el tag _ _ kids :: ts => if (tag.name env).name = headTag then glueT env g ts else if special (tag.name env).name.toList then !kids.isEmpty || glueT env g ts else false
  | _ => false

/-- The place after the comment `m`, and the comment. -/
def enter (m : Str) (c : NCur) : Option NCur := (claimM m c.here).map fun o => ⟨o.2, c.heads⟩

/-- The comments that end a content. -/
def leave (o : Option NN) (ms : List Str) (r : AOut) : Option AOut := (between.ends ms r.rest.here).bind fun q =>
  o.map fun o => ⟨o :: (r.here ++ q.1), r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩

/-- The end of a block that was repaired: the nodes of the server up to its end are removed. -/
def leaveShut (M : Markers) (o : Option NN) (r : AOut) : Option AOut := (skipTo M 0 r.rest.here).bind fun l => (claimM M.close l).bind fun q =>
  o.map fun o => ⟨o :: (r.here ++ [q.1]), r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩

/-- The comment at the place. -/
def markOf (m : Str) (c : NCur) : Option NN := (claimM m c.here).map (·.1)

/-- The items of an `{#each}` block: at its end the others are created (each.hydrate.count). -/
def hydRK (M : Markers) (f : Nat → Sto → NCur → Run Nd) (mk : Nat → Sto → Made Nd) : List Nat → Sto → NCur → Run (List Nd)
  | [], S, c => .ok (⟨S, [], [], []⟩, ⟨[], [], c, []⟩)
  | k :: ks, S, c =>
    if (claimM M.close c.here).isSome then let r := mkKeys mk (k :: ks) S; .ok (r, make r.n c)
    else match f k S c with
      | .error e => .error e
      | .ok x => match hydRK M f mk ks x.1.S x.2.rest with
        | .error e => .error (e.after x.1.evs x.1.n.stop x.2.warns)
        | .ok y => .ok (⟨y.1.S, x.1.evs ++ y.1.evs, x.1.n.map (markM .trav x.1.S y.1.ws) :: y.1.n, x.1.ws ++ y.1.ws⟩,
            ⟨x.2.here ++ y.2.here, x.2.heads ++ y.2.heads, y.2.rest, x.2.warns ++ y.2.warns⟩)

mutual
/-- **Hydration of a template node** (sec-hydrateroot) from the place `c`: as `inst`, but the nodes are taken from the target, and a script runs,
    or an expression is evaluated, before the nodes that need it are claimed. -/
def hydR (M : Markers) (g : Bool) : Tm → Path → Env → Sto → NCur → Run Nd
  | .text e, _, env, S, c =>
    let x := newRec "" (e.close env) S
    match adopt M g (.text x.2) c with
    | some o => .ok (⟨x.1, [], .text x.2, []⟩, o)
    | none => .error .none
  | .el tag as click kids, L, env, S, c =>
    let a := newAs env as S
    let tg := tag.name env
    Run.map (fun r => ⟨r.S, r.evs, .el tg (a.2.map (markM .trav a.1 r.ws).r) (closeOn env click) r.n, r.ws⟩)
      (if tg.name = headTag then match c.heads with
        | p :: hs => wrap (enter (M.opening .head) ⟨p, hs⟩) (hydRL M false kids L 0 env a.1) fun r => (leave (markOf (M.opening .head) ⟨p, hs⟩) [M.close] r).bind fun r =>
            if r.rest.here.isEmpty then some ⟨[], r.here :: r.heads, ⟨c.here, r.rest.heads⟩, r.warns⟩ else none
        | [] => .error .none
      else if special tg.name.toList then hydRL M g kids L 0 env a.1 c
      else match c.here with
        | .el i ns n sv cs :: rest =>
          if ns = tg.ns ∧ n = tg.name.toList then wrap (some ⟨cs, c.heads⟩) (hydRL M false kids L 0 env a.1) fun r =>
            let vs := a.2.map fun r => (r.name, r.v.v)
            if r.rest.here.isEmpty then some ⟨[.el i ns n (mend tg vs sv) r.here], r.heads, ⟨rest, r.rest.heads⟩, mendW tg vs sv ++ r.warns⟩ else none
          else .error .none
        | _ => .error .none)
  | .ifb c a b, L, env, S, u =>
    let x := newRec "" (c.close env) S
    let t := x.2.v.v.truthy
    let k := if t then 0 else 1
    let mine := M.opening (if t then .ifT else .ifF)
    let others := M.opening (if t then .ifF else .ifT)
    let item : Made (List Nd) → Made (List Nd) := fun r => ⟨r.S, r.evs, [.item k S.now true false r.n], r.ws⟩
    Run.map (fun r => ⟨r.S, r.evs, .blk (.ifb a b) L env S.now false ((markM .trav x.1 r.ws).b x.2) r.n, r.ws⟩)
      (if (claimM mine u.here).isSome then
        Run.map item (wrap (enter mine u) (if t then hydRL M false a (L ++ [0]) 0 env x.1 else hydRL M false b (L ++ [1]) 0 env x.1) (leave (markOf mine u) [M.sep, M.close]))
      else wrap (enter others u) (fun c => let r := item (if t then instL a (L ++ [0]) 0 env x.1 else instL b (L ++ [1]) 0 env x.1); .ok (r, make r.n c)) (leaveShut M (markOf others u)))
  | .each keyed c body, L, env, S, u =>
    let e := c.close env
    let x := newRec "" e S
    let var := fun k S => putVar ((Pkg00Front22.Blk.each keyed body).var L e k) x.2.v k S
    let item : Nat → Sto → Made (List Nd) → Made Nd := fun k S r => ⟨r.S, r.evs, .item k S.now true false r.n, (var k S).2 ++ r.ws⟩
    Run.map (fun r => ⟨r.S, r.evs, .blk (.each keyed body) L env S.now false ((markM .trav x.1 r.ws).b x.2) r.n, r.ws⟩)
      (wrap (enter (M.opening .each) u)
        (hydRK M (fun k S c => Run.map (item k S) (wrap (some c) (hydRL M false body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) (var k S).1)
            fun r => (claimM M.sep r.rest.here).map fun q => ⟨r.here ++ [q.1], r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩))
          (fun k S => item k S (instL body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) (var k S).1)) (keysOf keyed x.2.v.v) x.1)
        (leaveShut M (markOf (M.opening .each) u)))
  | .comp props script body, L, env, S, u =>
    let penv := propEnv env props
    let x := runSc L 0 penv script S
    match wrap (enter (M.opening .comp) u) (hydRL M false body L 0 (scriptEnv L penv script) x.S) (leave (markOf (M.opening .comp) u) [M.sep, M.close]) with
    | .error e => .error (e.after x.evs (x.n.1.flatMap Pkg00Front22.ENd.stop) [])
    | .ok r =>
      let m := markM .trav x.S r.1.ws
      .ok (⟨r.1.S, x.evs ++ r.1.evs, .inst L S.now (x.n.1.map m.e) r.1.n (x.n.2.map m.e), x.ws ++ r.1.ws⟩, r.2)

/-- `hydR` of a fragment. -/
def hydRL (M : Markers) (g : Bool) : List Tm → Path → Nat → Env → Sto → NCur → Run (List Nd)
  | [], _, _, _, S, c => .ok (⟨S, [], [], []⟩, ⟨[], [], c, []⟩)
  | t :: ts, L, i, env, S, c => match hydR M (glueT env g ts) t (L ++ [i]) env S c with
    | .error e => .error e
    | .ok x => match hydRL M g ts L (i + 1) env x.1.S x.2.rest with
      | .error e => .error (e.after x.1.evs x.1.n.stop x.2.warns)
      | .ok y => .ok (⟨y.1.S, x.1.evs ++ y.1.evs, x.1.n.map (markM .trav x.1.S y.1.ws) :: y.1.n, x.1.ws ++ y.1.ws⟩,
          ⟨x.2.here ++ y.2.here, x.2.heads ++ y.2.heads, y.2.rest, x.2.warns ++ y.2.warns⟩)
end

/-! ## The run and the claims -/

/-- The attempt did a first part of what making `m` does, and it destroys the effects of that part. -/
def Lost.Part {α : Type} [Ends α] (e : Lost) (m : Made α) : Prop := e.evs <+: m.evs ∧ e.gone <+: Ends.stops m.n

theorem part_none {α : Type} [Ends α] (m : Made α) : Lost.none.Part m := ⟨List.nil_prefix, List.nil_prefix⟩

/-- The run `f` claims what `F` claims, and makes `m`; if it stops, it did a first part of it. -/
def Runs {α : Type} [Ends α] (f : NCur → Run α) (m : Made α) (F : NCur → Option AOut) : Prop :=
  ∀ c, match F c with
    | some o => f c = .ok (m, o)
    | none => ∃ e, f c = .error e ∧ e.Part m

theorem Runs.of {α : Type} [Ends α] {f : NCur → Run α} {m : Made α} {F : NCur → Option AOut} (h : Runs f m F) {c : NCur} : (∃ o, F c = some o ∧ f c = .ok (m, o)) ∨
    (F c = none ∧ ∃ e, f c = .error e ∧ e.Part m) := by
  have := h c
  cases hF : F c with
  | some o => rw [hF] at this; exact .inl ⟨o, rfl, this⟩
  | none => rw [hF] at this; exact .inr ⟨rfl, this⟩

/-- What `Runs` says at one place. -/
def At1 {α : Type} [Ends α] (r : Run α) (m : Made α) (o : Option AOut) : Prop := match o with
  | some o => r = .ok (m, o)
  | none => ∃ e, r = .error e ∧ e.Part m

theorem wrap_ok {α : Type} [Ends α] {f : NCur → Run α} {m : Made α} {F : NCur → Option AOut} (h : Runs f m F) (c : Option NCur) (l : AOut → Option AOut) :
    At1 (wrap c f l) m (c.bind fun c => (F c).bind l) := by
  cases c with
  | none => exact ⟨.none, rfl, part_none m⟩
  | some c =>
    simp only [Option.bind_some, wrap]
    rcases h.of (c := c) with ⟨o, h1, h2⟩ | ⟨h1, e, h2, h3⟩
    · rw [h1, h2]
      simp only [Option.bind_some]
      cases l o with
      | none => exact ⟨_, rfl, List.prefix_refl _, List.prefix_refl _⟩
      | some o' => exact rfl
    · rw [h1, h2]; exact ⟨e, rfl, h3⟩

theorem map_ok {α β : Type} [Ends α] [Ends β] {r : Run α} {m : Made α} {o : Option AOut} (h : At1 r m o) (f : Made α → Made β) (hf : (f m).evs = m.evs)
    (hg : Ends.stops m.n <+: Ends.stops (f m).n) : At1 (Run.map f r) (f m) o := by
  cases o with
  | some o => have h : r = .ok (m, o) := h; subst h; exact rfl
  | none => obtain ⟨e, rfl, h2⟩ := h; exact ⟨e, rfl, by rw [hf]; exact h2.1, h2.2.trans hg⟩

theorem stop_mark (p : Pkg00Front22.Phase) (S : Sto) (ws : List Pkg00Front11.CE) (n : Nd) : (n.map (markM p S ws)).stop = n.stop :=
  Pkg00Front24.stop_map (Pkg00Front24.tame_mark p S ws) n

/-- The parts one after the other. -/
theorem part_after {n : Nd} {S : Sto} {a : List Ev} {ws : List Pkg00Front11.CE} {m : Made (List Nd)} {e : Lost} {w : List String} (h : e.Part m) (p : Pkg00Front22.Phase) (T : Sto) (vs : List Pkg00Front11.CE) :
    (e.after a n.stop w).Part (⟨S, a ++ m.evs, n.map (markM p T vs) :: m.n, ws⟩ : Made (List Nd)) := by
  refine ⟨List.prefix_append_right_inj _ |>.mpr h.1, ?_⟩
  show n.stop ++ e.gone <+: (n.map (markM p T vs)).stop ++ Pkg00Front22.stopL m.n
  rw [stop_mark]; exact List.prefix_append_right_inj _ |>.mpr h.2

theorem part_first {x : Made Nd} {ns : List Nd} {S : Sto} {b : List Ev} {ws : List Pkg00Front11.CE} {e : Lost} (h : e.Part x) (p : Pkg00Front22.Phase) (T : Sto) (vs : List Pkg00Front11.CE) :
    e.Part (⟨S, x.evs ++ b, x.n.map (markM p T vs) :: ns, ws⟩ : Made (List Nd)) := by
  refine ⟨h.1.trans (List.prefix_append _ _), ?_⟩
  show e.gone <+: (x.n.map (markM p T vs)).stop ++ Pkg00Front22.stopL ns
  rw [stop_mark]; exact h.2.trans (List.prefix_append _ _)

theorem between_enter (m : Str) (ms : List Str) (F : NCur → Option AOut) (c : NCur) :
    between m ms F c = (enter m c).bind fun d => (F d).bind (leave (markOf m c) ms) := by
  unfold between enter markOf leave
  cases claimM m c.here with
  | none => rfl
  | some o =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]

theorem shut_enter (M : Markers) (m : Str) (F : NCur → Option AOut) (c : NCur) :
    shut M m F c = (enter m c).bind fun d => (F d).bind (leaveShut M (markOf m c)) := by
  unfold shut enter markOf leaveShut
  cases claimM m c.here with
  | none => rfl
  | some o =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]

theorem glue_inst (g : Bool) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto), glue g (instL ts L i env S).n = glueT env g ts
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by
    cases t with
    | text e => simp only [instL, inst, Nd.map, glue, glueT, (same_mark _ _ _ _).2.2]; rfl
    | el tag as click kids =>
      have hk : (mapL (markM .trav (instL kids (L ++ [i]) 0 env (newAs env as S).1).S (instL ts L (i + 1) env (instL kids (L ++ [i]) 0 env (newAs env as S).1).S).ws)
          (instL kids (L ++ [i]) 0 env (newAs env as S).1).n).isEmpty = kids.isEmpty := by cases kids <;> rfl
      simp only [instL, inst, Nd.map, glue, glueT, glue_inst g ts, hk]
    | ifb c a b => rfl
    | each keyed c body => rfl
    | comp props script body => rfl

/-- The items of an `{#each}` block. -/
theorem keys_ok (M : Markers) {f : Nat → Sto → NCur → Run Nd} {mk : Nat → Sto → Made Nd} (hf : ∀ k S g, Runs (f k S) (mk k S) (repair M g (mk k S).n)) :
    ∀ (ks : List Nat) (S : Sto), Runs (hydRK M f mk ks S) (mkKeys mk ks S) (repairI M (mkKeys mk ks S).n)
  | [], S => fun c => rfl
  | k :: ks, S => fun c => by
    show At1 _ _ _
    simp only [mkKeys, hydRK, repairI]
    split
    · exact rfl
    · rw [repair_map M (same_mark _ _ _)]
      rcases (hf k S false).of (c := c) with ⟨o, h1, h2⟩ | ⟨h1, e, h2, h3⟩
      · rw [h1, h2]
        rcases (keys_ok M hf ks (mk k S).S).of (c := o.rest) with ⟨o', g1, g2⟩ | ⟨g1, e, g2, g3⟩
        · simp only [Option.bind_eq_bind, Option.bind_some, g1, g2, Option.pure_def]; exact rfl
        · simp only [Option.bind_eq_bind, Option.bind_some, g1, g2, Option.bind_none]
          exact ⟨_, rfl, part_after g3 _ _ _⟩
      · rw [h1, h2]; exact ⟨e, rfl, part_first h3 _ _ _⟩

theorem mark_other {M : Markers} (hM : M.OK) {b b' : Branch} (h : b ≠ b') {u : NCur} (hu : (claimM (M.opening b) u.here).isSome = true) : claimM (M.opening b') u.here = none := by
  cases hh : u.here with
  | nil => rfl
  | cons n rest =>
    rw [hh] at hu
    cases n with
    | com i d =>
      simp only [claimM] at hu ⊢
      split at hu
      · rename_i e; subst e
        rw [ite_eq_right]; exact fun e => h (hM.opening_inj _ _ e)
      · cases hu
    | text i d => rfl
    | el i ns n as cs => rfl

mutual
/-- **The run claims what `repair` claims for the tree that `inst` creates** (sec-hydrateroot, conformance.profile.hydration): if it succeeds, it
    makes that tree, with the same signals and the same side effects; if it stops, its side effects are the first ones of `inst`. -/
theorem hydR_ok {M : Markers} (hM : M.OK) : ∀ (t : Tm) (g : Bool) (L : Path) (env : Env) (S : Sto), Runs (hydR M g t L env S) (inst t L env S) (repair M g (inst t L env S).n)
  | .text e, g, L, env, S => fun c => by
    show At1 _ _ _
    simp only [inst, hydR, repair]
    cases adopt M g (.text (newRec "" (e.close env) S).2) c with
    | some o => exact rfl
    | none => exact ⟨.none, rfl, part_none _⟩
  | .el tag as click kids, g, L, env, S => fun c => by
    show At1 _ _ _
    simp only [inst, hydR]
    refine map_ok (m := instL kids L 0 env (newAs env as S).1) ?_ _ rfl (List.prefix_refl _)
    have hv : ∀ m : Mk, Pkg00Front22.Same m → ((newAs env as S).2.map m.r).map (fun r => (r.name, r.v.v)) = (newAs env as S).2.map fun r => (r.name, r.v.v) :=
      fun m h => Pkg00Front22.as_mark h _
    simp only [repair, hv _ (same_mark _ _ _)]
    obtain ⟨here, heads⟩ := c
    split
    · cases heads with
      | cons p hs =>
        have := wrap_ok (hydRL_ok hM kids false L 0 env (newAs env as S).1) (enter (M.opening .head) ⟨p, hs⟩) (fun r => (leave (markOf (M.opening .head) ⟨p, hs⟩) [M.close] r).bind fun r =>
            if r.rest.here.isEmpty then some ⟨[], r.here :: r.heads, ⟨here, r.rest.heads⟩, r.warns⟩ else none)
        simp only [between_enter, Option.bind_eq_bind, Option.pure_def, Option.bind_assoc]
        exact this
      | nil => exact ⟨.none, rfl, part_none _⟩
    · split
      · exact hydRL_ok hM kids g L 0 env _ _
      · cases here with
        | nil => exact ⟨.none, rfl, part_none _⟩
        | cons x rest =>
          cases x with
          | text i d => exact ⟨.none, rfl, part_none _⟩
          | com i d => exact ⟨.none, rfl, part_none _⟩
          | el i ns n sv cs =>
            dsimp only
            split
            · exact wrap_ok (hydRL_ok hM kids false L 0 env (newAs env as S).1) (some _) _
            · exact ⟨.none, rfl, part_none _⟩
  | .ifb c a b, g, L, env, S => fun u => by
    show At1 _ _ _
    simp only [inst, hydR, repair]
    have hr : Runs (if (newRec "" (c.close env) S).2.v.v.truthy then hydRL M false a (L ++ [0]) 0 env (newRec "" (c.close env) S).1
        else hydRL M false b (L ++ [1]) 0 env (newRec "" (c.close env) S).1)
        (if (newRec "" (c.close env) S).2.v.v.truthy then instL a (L ++ [0]) 0 env (newRec "" (c.close env) S).1 else instL b (L ++ [1]) 0 env (newRec "" (c.close env) S).1)
        (repairL M false (if (newRec "" (c.close env) S).2.v.v.truthy then instL a (L ++ [0]) 0 env (newRec "" (c.close env) S).1 else instL b (L ++ [1]) 0 env (newRec "" (c.close env) S).1).n) := by
      split
      · exact hydRL_ok hM a false _ 0 env _
      · exact hydRL_ok hM b false _ 0 env _
    generalize (if (newRec "" (c.close env) S).2.v.v.truthy then hydRL M false a (L ++ [0]) 0 env (newRec "" (c.close env) S).1
        else hydRL M false b (L ++ [1]) 0 env (newRec "" (c.close env) S).1) = f at hr
    generalize (if (newRec "" (c.close env) S).2.v.v.truthy then instL a (L ++ [0]) 0 env (newRec "" (c.close env) S).1 else instL b (L ++ [1]) 0 env (newRec "" (c.close env) S).1) = r at hr
    generalize (newRec "" (c.close env) S).2.v.v.truthy = t
    refine map_ok (m := ⟨r.S, r.evs, [Nd.item (if t then 0 else 1) S.now true false r.n], r.ws⟩) ?_ _ rfl (List.prefix_refl _)
    have ho : opens M (.ifb a b) [Nd.item (if t then 0 else 1) S.now true false r.n] = M.opening (if t then .ifT else .ifF) := by cases t <;> rfl
    have ho' : other M (.ifb a b) [Nd.item (if t then 0 else 1) S.now true false r.n] = some (M.opening (if t then .ifF else .ifT)) := by cases t <;> rfl
    have hbe : between (M.opening (if t then .ifT else .ifF)) [M.close] (repairL M false [Nd.item (if t then 0 else 1) S.now true false r.n]) u =
        between (M.opening (if t then .ifT else .ifF)) [M.sep, M.close] (repairL M false r.n) u := by
      unfold between
      congr 1; funext o
      simp only [repairL, repair, ite_true, Option.bind_eq_bind, Option.pure_def, Option.bind_assoc, between.ends]
      cases repairL M false r.n ⟨o.2, u.heads⟩ with
      | none => rfl
      | some x =>
        simp only [Option.bind_some]
        cases claimM M.sep x.rest.here with
        | none => rfl
        | some q =>
          simp only [Option.bind_some]
          cases claimM M.close q.2 with
          | none => rfl
          | some q' => simp
    rw [ho, ho', Option.bind_some, hbe]
    by_cases hs : (claimM (M.opening (if t then .ifT else .ifF)) u.here).isSome = true
    · rw [ite_eq_left hs]
      have hne : (if t then Branch.ifT else Branch.ifF) ≠ if t then .ifF else .ifT := by cases t <;> simp
      rw [shut_enter, show enter (M.opening (if t then .ifF else .ifT)) u = none by unfold enter; rw [mark_other hM hne hs]; rfl]
      simp only [Option.bind_none]
      rw [show ∀ x : Option AOut, (x.orElse fun _ => none) = x from fun x => by cases x <;> rfl, between_enter]
      exact map_ok (wrap_ok hr _ _) (fun r => ⟨r.S, r.evs, [Nd.item (if t then 0 else 1) S.now true false r.n], r.ws⟩) rfl (by show _ <+: Pkg00Front22.stopL r.n ++ []; exact List.prefix_append _ _)
    · rw [ite_eq_right hs]
      have hn : claimM (M.opening (if t then .ifT else .ifF)) u.here = none := Option.not_isSome_iff_eq_none.mp hs
      rw [between_enter, show enter (M.opening (if t then .ifT else .ifF)) u = none by unfold enter; rw [hn]; rfl]
      simp only [Option.bind_none, Option.orElse_none, shut_enter]
      exact wrap_ok (m := ⟨r.S, r.evs, [Nd.item (if t then 0 else 1) S.now true false r.n], r.ws⟩) (F := fun c => some (make [Nd.item (if t then 0 else 1) S.now true false r.n] c)) (fun c => rfl) _ _
  | .each keyed c body, g, L, env, S => fun u => by
    show At1 _ _ _
    simp only [inst, hydR, repair]
    refine map_ok ?_ _ rfl (List.prefix_refl _)
    rw [shut_enter]
    refine wrap_ok (keys_ok M (fun k S' g => fun c' => ?_) _ _) _ _
    show At1 _ _ _
    simp only [repair, ite_true]
    refine map_ok (m := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) _) ?_ _ rfl (List.prefix_refl _)
    have := wrap_ok (hydRL_ok hM body false (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) (putVar ((Pkg00Front22.Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').1)
      (some c') (fun r => (claimM M.sep r.rest.here).map fun q => ⟨r.here ++ [q.1], r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩)
    simp only [Option.bind_some, Option.map_eq_bind] at this
    simp only [Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind]
    exact this
  | .comp props script body, g, L, env, S => fun u => by
    show At1 _ _ _
    simp only [inst, hydR, repair]
    have := wrap_ok (hydRL_ok hM body false L 0 (scriptEnv L (propEnv env props) script) (runSc L 0 (propEnv env props) script S).S)
      (enter (M.opening .comp) u) (leave (markOf (M.opening .comp) u) [M.sep, M.close])
    rw [← between_enter] at this
    cases hb : between (M.opening .comp) [M.sep, M.close] (repairL M false (instL body L 0 (scriptEnv L (propEnv env props) script) (runSc L 0 (propEnv env props) script S).S).n) u with
    | some o =>
      rw [hb] at this
      have this : wrap _ _ _ = _ := this
      rw [this]; exact rfl
    | none =>
      rw [hb] at this
      obtain ⟨e, h1, h2⟩ := this
      rw [h1]
      refine ⟨_, rfl, List.prefix_append_right_inj _ |>.mpr h2.1, ?_⟩
      show _ ++ e.gone <+: ((runSc L 0 (propEnv env props) script S).n.1.map _).flatMap Pkg00Front22.ENd.stop ++ Pkg00Front22.stopL _ ++ _
      rw [List.append_assoc, List.flatMap_map, show ∀ xs : List Pkg00Front22.ENd, (xs.flatMap fun x => ((markM .trav (runSc L 0 (propEnv env props) script S).S
          (instL body L 0 (scriptEnv L (propEnv env props) script) (runSc L 0 (propEnv env props) script S).S).ws).e x).stop) = xs.flatMap Pkg00Front22.ENd.stop from
        fun xs => congrArg (fun f => xs.flatMap f) (funext fun x => Pkg00Front24.stop_e (Pkg00Front24.tame_mark _ _ _) x)]
      exact List.prefix_append_right_inj _ |>.mpr (h2.2.trans (List.prefix_append _ _))

theorem hydRL_ok {M : Markers} (hM : M.OK) : ∀ (ts : List Tm) (g : Bool) (L : Path) (i : Nat) (env : Env) (S : Sto),
    Runs (hydRL M g ts L i env S) (instL ts L i env S) (repairL M g (instL ts L i env S).n)
  | [], _, _, _, _, _ => fun _ => rfl
  | t :: ts, g, L, i, env, S => fun c => by
    show At1 _ _ _
    simp only [instL, hydRL, repairL, glue_inst, repair_map M (same_mark _ _ _)]
    rcases (hydR_ok hM t (glueT env g ts) (L ++ [i]) env S).of (c := c) with ⟨o, h1, h2⟩ | ⟨h1, e, h2, h3⟩
    · rw [h1, h2]
      rcases (hydRL_ok hM ts g L (i + 1) env (inst t (L ++ [i]) env S).S).of (c := o.rest) with ⟨o', g1, g2⟩ | ⟨g1, e, g2, g3⟩
      · simp only [Option.bind_eq_bind, Option.bind_some, g1, g2, Option.pure_def]; exact rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, g1, g2, Option.bind_none]
        exact ⟨_, rfl, part_after g3 _ _ _⟩
    · rw [h1, h2]; exact ⟨e, rfl, part_first h3 _ _ _⟩
end

/-! ## `hydrate` -/

/-- **HydrateRoot** (sec-hydrateroot) and the search for the start marker (steps 2 to 4 of sec-hydrate) for the component `p` on the nodes `ns` of the
    target and the contents `hs` of the `<svelte:head>` elements in `document.head`: what the attempt makes, or its side effects up to the
    mismatch. -/
def hydRoot (M : Markers) (p : App) (ns : List NN) (hs : List (List NN)) : Run Nd := match rootAt M ns with
  | none => .error .none
  | some r => wrap (some ⟨r.2.2, hs⟩) (hydR M false p.tm [] [] .empty) fun o =>
      (claimM M.close o.rest.here).map fun q => ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩

/-- `adopt` in `repairRoot` changes nothing: the repairs agree with it. -/
theorem root_repair {M : Markers} (hM : M.OK) {n : Nd} (ht : tidyN n = true) (ns : List NN) (hs : List (List NN)) :
    repairRoot M n ns hs = (rootAt M ns).bind fun r => (repair M false n ⟨r.2.2, hs⟩).bind fun o =>
      (claimM M.close o.rest.here).map fun q => ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ := by
  unfold repairRoot adoptRoot
  cases rootAt M ns with
  | none => rfl
  | some r =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_eq_bind]
    cases ha : adopt M false n ⟨r.2.2, hs⟩ with
    | none => rfl
    | some o =>
      rw [repair_adopt hM n _ _ _ ht ha]
      simp only [Option.bind_some]
      cases claimM M.close o.rest.here <;> rfl

/-- **The attempt of `hydrate` and what it leaves** (conformance.profile.hydration): it succeeds exactly if `repairRoot` finds the nodes, with the tree, the
    signals and the side effects that `mount` makes; otherwise it stops, and its side effects are the first ones of `mount`. -/
theorem root_ok {M : Markers} (hM : M.OK) (p : App) (ns : List NN) (hs : List (List NN)) :
    At1 (hydRoot M p ns hs) (inst p.tm [] [] .empty) (repairRoot M (treeOf p) ns hs) := by
  rw [root_repair hM (tidy_inst _ _ _ _)]
  unfold hydRoot
  cases rootAt M ns with
  | none => exact ⟨.none, rfl, part_none _⟩
  | some r => exact wrap_ok (hydR_ok hM p.tm false [] [] .empty) (some _) _

/-- What `hydrate` did: the instance, what an attempt that was given up did, the side effects of the attempt that succeeded or of the `mount` after
    it, and the target. -/
structure Did where
  st : Pkg00Front25.StY
  lost : Lost
  evs : List Ev
  left : Left

/-- The instance of a tree, as after `mount`. -/
def ofTree (r : Made Nd) : Pkg00Front25.StY × List Ev := Pkg00Front25.startY (⟨r.S.sync r.n, some r.n, [], [], []⟩, r.evs)

/-- **`hydrate(component, { target, props, recover })`** (sec-hydrate): the attempt; if it fails, with `recover` the component is mounted in the
    emptied target (steps 8 and 9), and without it the error `hydration_failed` is thrown (step 7). In both cases the
    effects of the attempt are destroyed. An exception gives its code, and what the attempt did, with the warning of the mismatch. All warnings of a call are
    those of `lost` and then these (those of `left`). -/
def hydrateRun (M : Markers) (recover : Bool) (p : App) (ns : List NN) (hs : List (List NN)) : Except (String × Lost × List String) Did :=
  match hydRoot M p ns hs with
  | .ok r => let m := ofTree r.1; .ok ⟨m.1, .none, m.2, ⟨r.2.here, r.2.heads, r.2.warns, false⟩⟩
  | .error e =>
    let ws := if (rootAt M ns).isNone then [] else ["hydration_mismatch"]
    if recover then let r := inst p.tm [] [] .empty; let m := ofTree r; .ok ⟨m.1, e, m.2, mounted r.n ws⟩
    else .error ("hydration_failed", e, ws)

/-- **`hydrate` on any target** (sec-hydrate, api.hydrate.interactive, api.hydrate.mismatch-recover, api.hydrate.no-output, conformance.profile.hydration, conformance.runtime.client):
    whatever the target and `document.head` contain, the instance is that of `mount` with the side effects of `mount`, and the document and the warnings
    are those of `hydrateDoc`. Before them come the side effects of the attempt that was given up, which are the first ones of
    `mount`, and the teardown functions of its effects, which are the first ones that the mounted instance would run; there are none if the attempt succeeds. -/
theorem run_hydrate {M : Markers} (hM : M.OK) (p : App) (ns : List NN) (hs : List (List NN)) :
    ∃ d, hydrateRun M true p ns hs = .ok d ∧ (d.st, d.evs) = Pkg00Front25.startY (Pkg00Front22.mountApp p) ∧ d.left = hydrateDoc M (treeOf p) ns hs ∧
      d.lost.evs <+: (Pkg00Front22.mountApp p).2 ∧ d.lost.gone <+: (treeOf p).stop ∧ (d.left.failed = false → d.lost = .none) := by
  have h := root_ok hM p ns hs
  unfold hydrateRun hydrateDoc
  cases hr : repairRoot M (treeOf p) ns hs with
  | some o =>
    rw [hr] at h
    have h : hydRoot M p ns hs = .ok (_, o) := h
    have hn : (rootAt M ns).isNone = false := by
      cases hq : rootAt M ns with
      | none => rw [root_repair hM (tidy_inst _ _ _ _), hq] at hr; cases hr
      | some r => rfl
    rw [h, hn]
    exact ⟨_, rfl, rfl, rfl, List.nil_prefix, List.nil_prefix, fun _ => rfl⟩
  | none =>
    rw [hr] at h
    obtain ⟨e, h1, h2⟩ := h
    rw [h1]
    refine ⟨_, rfl, rfl, ?_, h2.1, h2.2, ?_⟩
    · dsimp only; split <;> rfl
    · intro hf; cases hf

/-- **`hydrate` with `recover: false`** (api.hydrate.mismatch-no-recover, api.hydrate.no-output-no-recover, hydrate.mismatch.warning): where the
    other call mounts, it throws `hydration_failed`, after the same side effects and the warnings of `hydrateDoc`; otherwise the option changes nothing. -/
theorem run_refused {M : Markers} (hM : M.OK) (p : App) (ns : List NN) (hs : List (List NN)) {d : Did} (h : hydrateRun M true p ns hs = .ok d) :
    hydrateRun M false p ns hs = if d.left.failed then .error ("hydration_failed", d.lost, (hydrateDoc M (treeOf p) ns hs).warns) else .ok d := by
  obtain ⟨d', h1, -, h2, -⟩ := run_hydrate hM p ns hs
  have := Except.ok.inj (h1.symm.trans h); subst this
  rw [← h2]
  unfold hydrateRun at h1 ⊢
  cases hr : hydRoot M p ns hs with
  | ok r => rw [hr] at h1; cases h1; rfl
  | error e => rw [hr] at h1; cases h1; rfl

/-- **Nodes after the content** (hydrate.mismatch.trailing, hydrate.mismatch.warning, attr.runtime.hydration-src-warning): if everything of the component can be
    claimed, and only the end marker does not follow, the attempt did all that `mount` does, all its effects are destroyed, and all warnings about
    the attributes that differ come before `hydration_mismatch`; with `recover` the component is then mounted, and without it `hydration_failed` is thrown. -/
theorem run_trailing {M : Markers} (hM : M.OK) (p : App) (ns : List NN) (hs : List (List NN)) {r : List NN × NN × List NN} {o : AOut} (h1 : rootAt M ns = some r)
    (h2 : repair M false (treeOf p) ⟨r.2.2, hs⟩ = some o) (h3 : claimM M.close o.rest.here = none) :
    let e : Lost := ⟨(Pkg00Front22.mountApp p).2, (treeOf p).stop, o.warns⟩
    (∃ d, hydrateRun M true p ns hs = .ok d ∧ d.lost = e ∧ d.left.failed = true ∧ d.left.warns = ["hydration_mismatch"]) ∧
      hydrateRun M false p ns hs = .error ("hydration_failed", e, ["hydration_mismatch"]) := by
  have h : hydRoot M p ns hs = .error ⟨(Pkg00Front22.mountApp p).2, (treeOf p).stop, o.warns⟩ := by
    have hk := hydR_ok hM p.tm false [] [] .empty ⟨r.2.2, hs⟩
    have h2' : repair M false (inst p.tm [] [] .empty).n ⟨r.2.2, hs⟩ = some o := h2
    rw [h2'] at hk
    have hk : hydR M false p.tm [] [] .empty ⟨r.2.2, hs⟩ = .ok (inst p.tm [] [] .empty, o) := hk
    simp only [hydRoot, h1, wrap, hk, h3, Option.map_none]
    rfl
  unfold hydrateRun
  rw [h, h1]
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **On the output of `render` for the same props the attempt is not given up** (api.hydrate.adopt, conformance.profile.hydration): for every component that satisfies the
    conditions on its source, whatever names the nodes have. -/
theorem run_reads {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) (hb : p.bare = true) {ns : List NN} {hs : List (List NN)}
    (h1 : Pkg00Front24.plainL ns = Pkg00Front28.parseBody (Pkg00Front22.render M p)) (h2 : hs.map Pkg00Front24.plainL = Pkg00Front22.headPieces M p) (recover : Bool) :
    ∃ d, hydrateRun M recover p ns hs = .ok d ∧ d.lost = .none ∧ d.left.failed = false ∧ (d.st, d.evs) = Pkg00Front25.startY (Pkg00Front22.mountApp p) := by
  obtain ⟨d, k1, k2, k3, -, -, k5⟩ := run_hydrate hM p ns hs
  have hf : d.left.failed = false := by rw [k3]; exact (Pkg00Front28.render_adopted hM h hb h1 h2).1
  refine ⟨d, ?_, k5 hf, hf, k2⟩
  cases recover with
  | true => exact k1
  | false => rw [run_refused hM p ns hs k1, hf]; rfl

/-- `hydrateAny` of package 00-front-28, which takes the mounted instance by definition, and the run: the instances behave the same for all operations. -/
theorem run_any {M : Markers} (hM : M.OK) (p : App) (ns : List NN) (hs : List (List NN)) (bs hd : List (DNode Unit)) (ops : List Pkg00Front25.OpY) :
    ∃ d, hydrateRun M true p ns hs = .ok d ∧ (Pkg00Front25.opsY ops d.st).1.2 = (Pkg00Front28.runAny M p bs hd ops).1.2.tail ∧
      (Pkg00Front25.opsY ops d.st).2 = (Pkg00Front28.runAny M p bs hd ops).2 := by
  obtain ⟨d, h1, h2, -⟩ := run_hydrate hM p ns hs
  refine ⟨d, h1, ?_⟩
  obtain ⟨k1, k2, -⟩ := Pkg00Front28.recover_ok M p bs hd ops
  have h3 : d.st = (Pkg00Front25.startY (Pkg00Front22.mountApp p)).1 := congrArg Prod.fst h2
  rw [k1, k2, h3]
  exact ⟨rfl, rfl⟩

end SvelteSSR.Pkg00Front31
