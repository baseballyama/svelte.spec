/-
  Annex D.7 (SvelteSSR), work package 00-front-37: `hydrate` on any target for the joined language (conformance.profile.hydration, conformance.runtime.client).

  `hydrateZ` runs sec-hydrate for a component of the joined language on whatever nodes the target and `document.head` have. The machine of the attempt is `hydrated` of package
  00-front-34, so the attempt has boundaries that take exceptions, `{#await}` blocks with their first state, effects with statements, and content that is created
  after the first run of a `$effect.pre`. The nodes are claimed and repaired for the tree of this machine (`repairRoot` of package 00-front-28): content that a boundary has removed or a
  `$effect.pre` has changed is content that differs from that of the server. A title has no node there (`clearN`).

  * `any_total`: the machine is that of the attempt, whose tree the nodes were claimed for, or that of `mount`;
  * `any_is_mount`: for a component that is `alike` it is always the machine of `mount`, whatever the target has, for all operations that follow;
  * `any_doc`, `any_refused`: the document, and `recover: false`;
  * `any_server`: on the output of the server for any other props and initial values nothing is given up.
-/
import SvelteSSR.Pkg00Front37Idle
import SvelteSSR.Pkg00Front37Cold

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App Tm Path Env Ev Exp Val propEnv scriptEnv)
open SvelteSSR.Pkg00Front22 (Nd Sto Good GoodL)
open SvelteSSR.Pkg00Front24 (NN NCur AOut claimM Claims rootAt oldL mendsN)
open SvelteSSR.Pkg00Front25 (renderY renderHeadY bodyY headY startY)
open SvelteSSR.Pkg00Front26 (W Halt absorb deepest bare WOk absorb_ok ens_ok)
open SvelteSSR.Pkg00Front27 (AppZ OpZ StZ StepZ startZ opsZ runZ renderZ)
open SvelteSSR.Pkg00Front28 (bareL repair repairRoot Left mounted hydrateDoc parseBody parseHead)
open SvelteSSR.Pkg00Front31 (BackZ reads_back hydRoot root_repair other_inst steadyL noHtml EnvOK env_nil env_props env_script)
open SvelteSSR.Pkg00Front34 (hydrated beginH progH at_ hydrated_mount)

set_option autoImplicit false

/-! ## The attempt -/

/-- The teardown functions when the effects of the tree `n` are destroyed, in tree order: `gone`, and those of the effects with statements (whose function runs only if its last run returned it). -/
def downs (n : Nd) (gone : List Ev) : List Ev := (n.ends.map (·.spec)).filterMap fun s =>
  if s.l = Pkg00Front26.prgM || gone.any (fun e => match e with | .stop t l => t = s.t ∧ l = s.l | _ => false) then some (.stop s.t s.l) else none

/-- The side effects of the first part `es` of the creation, and if it is given up then, its teardown functions (`gone`), with what follows from them: what an attempt logs that is given up at a mismatch. -/
def partW (thr : Bool) (p : AppZ) (es : List Ev) (gone : Option (List Ev)) : W :=
  let r := Pkg00Front22.inst (progH thr p).tm [] [] .empty
  let w := absorb (!p.free thr) .out deepest bare none es ({ S := r.S.sync r.n, t := r.n : W }).ensure
  match gone with
  | none => w
  | some g => if w.halt.isSome then w else absorb false .out deepest w.t none (downs w.t g) w

/-- A `$effect.pre` has run in the first part `es` of the creation behind which the component creates something: this content is made for the values that the function leaves, so `es` does not say where the
    nodes stop to match. -/
def restRan (thr : Bool) (p : AppZ) (es : List Ev) : Bool :=
  (Pkg00Front26.prgs (Pkg00Front22.inst (progH thr p).tm [] [] .empty).n).any fun P => P.staged && es.any fun e => match e with
    | .pre t l => t = P.reader ∧ l = Pkg00Front26.readL
    | _ => false

/-- The `{#await}` blocks whose first state is that of `mount` show their pending fragment in a microtask, if their promise is still pending then (step 8.c.vi of sec-createawaitblock). -/
def waitsW (w : W) : W := (Pkg00Front26.awts w.t).foldl (fun w a => match (w.S.val (.get a.st)).v, w.runs.lookup a.L with
  | .num 0, some r => if r.done then w else w.push (.pend a.L r.id)
  | _, _ => w) w

/-- **The machine of the attempt** on the nodes of a target: `hydrated`; if its creation asks whether it is hydrated (not `AppZ.alike`) and there is content that is not claimed but created (`cuts`),
    this content is created as by `mount`. -/
def attempt (M : Markers) (thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) : W :=
  let w := hydrated thr p
  let C := cuts M (clearN w.t) ns hs
  if p.alike thr || C.isEmpty then w else
    let r := instC (.get (Pkg00Front34.flag (at_ p))) C (progH thr p).tm [] [] .empty
    waitsW (beginH (p.free thr) (at_ p) (r.S.sync r.n) r.n r.evs)

theorem attempt_alike {M : Markers} {thr : Bool} {p : AppZ} (h : p.alike thr = true) (ns : List NN) (hs : List (List NN)) : attempt M thr p ns hs = hydrated thr p := by
  unfold attempt; dsimp only; rw [h]; rfl

/-- The model does not follow the machine of this attempt: content that is not claimed and asks whether it is hydrated is behind a `$effect.pre`, where the function of the effect makes it, and not the
    creation that `instC` changes. -/
def rough (M : Markers) (thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) : Bool :=
  let w := hydrated thr p
  !p.alike thr && (cuts M (clearN w.t) ns hs).any fun L => (Pkg00Front26.prgs w.t).any fun P => P.staged && Pkg00Front26.under P.rest L

/-- How an attempt ends. -/
inductive Tried where
  /-- the nodes are claimed; what they are then -/
  | done (o : AOut)
  /-- HYDRATION_ERROR (sec-hydration-mismatch), with what the attempt has logged; `none` if this is not known: the place is in content that a `$effect.pre` has made, or behind content that is created as by `mount` -/
  | mismatch (lost : Option (List Ev))
  /-- an exception of the component, with what the attempt has logged -/
  | threw (lost : List Ev)

/-- **HydrateRoot** (sec-hydrateroot) on the nodes `ns` of the target, which has a start marker, and the contents `hs` of the `<svelte:head>` elements: the content is created as by `mount`, and the nodes
    are claimed for it. What comes first ends the attempt: a mismatch before the exception is one. -/
def tryZ (M : Markers) (thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) : Tried :=
  let w := attempt M thr p ns hs
  let part := match hydRoot M (progH thr p).clear ns hs with
    | .error e => some (partW thr p e.evs none, if restRan thr p e.evs then none else some (partW thr p e.evs (some e.gone)))
    | .ok _ => none
  if w.halt.isSome then match part with
    | some (a, b) => if a.halt.isNone then .mismatch (b.map fun q => (startZ q).2) else .threw (startZ w).2
    | none => .threw (startZ w).2
  else match repairRoot M (clearN w.t) ns hs with
    | some o => .done o
    | none => .mismatch (if p.alike thr || (cuts M (clearN w.t) ns hs).isEmpty then part.bind fun q => q.2.map fun q => (startZ q).2 else none)

/-- What `hydrate` did: the machine, what an attempt that was given up has logged, and the target. -/
structure DidZ where
  w : W
  lost : Option (List Ev)
  left : Left

/-- **`hydrate(component, { target, props, recover })`** (sec-hydrate) on any target: without a start marker, or if the attempt fails, the component is mounted in the emptied target (steps 8 and 9), and
    without `recover` the error `hydration_failed` is thrown (step 7). The error comes with what the attempt has logged and its warnings. -/
def hydrateZ (M : Markers) (recover thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) : Except (String × Option (List Ev) × List String) DidZ :=
  let fail := fun (lost : Option (List Ev)) (ws : List String) =>
    if recover then let w := p.mount false thr; .ok ⟨w, lost, mounted w.t ws⟩ else .error ("hydration_failed", lost, ws)
  if (rootAt M ns).isNone then fail (some []) [] else match tryZ M thr p ns hs with
    | .done o => .ok ⟨attempt M thr p ns hs, some [], ⟨o.here, o.heads, o.warns, false⟩⟩
    | .mismatch lost => fail lost ["hydration_mismatch"]
    | .threw lost => fail (some lost) ["Failed to hydrate"]

/-- `hydrate`, then the operations. -/
def runAnyZ (M : Markers) (thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) (ops : List OpZ) : Option (DidZ × StZ × List StepZ) :=
  match hydrateZ M true thr p ns hs with
  | .error _ => none
  | .ok d => let m := startZ d.w; let r := opsZ ops m.1; some (d, r.1, m.1.see m.2 :: r.2)

/-! ## What it leaves -/

theorem try_done {M : Markers} {thr : Bool} {p : AppZ} {ns : List NN} {hs : List (List NN)} {o : AOut} (h : tryZ M thr p ns hs = .done o) :
    (attempt M thr p ns hs).halt = none ∧ repairRoot M (clearN (attempt M thr p ns hs).t) ns hs = some o := by
  unfold tryZ at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · rename_i hn
    split at h
    · rename_i o' ho; cases h
      exact ⟨by simpa using hn, ho⟩
    · cases h

/-- **`hydrate` always gives an instance** (sec-hydrate, api.hydrate.mismatch-recover, api.hydrate.no-output): the machine of the attempt, without an exception, whose tree has all
    nodes that were claimed; or the machine of `mount` in the emptied target. -/
theorem any_total (M : Markers) (thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) :
    ∃ d, hydrateZ M true thr p ns hs = .ok d ∧
      ((d.left.failed = false ∧ d.w = attempt M thr p ns hs ∧ d.lost = some [] ∧ d.w.halt = none ∧ ∃ o, repairRoot M (clearN d.w.t) ns hs = some o ∧ d.left = ⟨o.here, o.heads, o.warns, false⟩) ∨
       d.left.failed = true ∧ d.w = p.mount false thr ∧ ∃ ws, d.left = mounted d.w.t ws) := by
  unfold hydrateZ
  dsimp only
  split
  · exact ⟨_, rfl, .inr ⟨rfl, rfl, _, rfl⟩⟩
  · split
    · rename_i o ho
      obtain ⟨h1, h2⟩ := try_done ho
      exact ⟨_, rfl, .inl ⟨rfl, rfl, rfl, h1, o, h2, rfl⟩⟩
    · exact ⟨_, rfl, .inr ⟨rfl, rfl, _, rfl⟩⟩
    · exact ⟨_, rfl, .inr ⟨rfl, rfl, _, rfl⟩⟩

/-- **A hydrated component is the mounted one, whatever the target contains** (conformance.profile.hydration, api.hydrate.interactive): for a component in whose creation nothing asks whether it is
    hydrated (`AppZ.alike`), on the output of `render` for any values, changed or not, on other HTML and on an empty target, all operations that follow give the state and the steps
    that they give after `mount`, from the side effects of the creation on; what comes before them is `lost`, which is empty if the attempt succeeds. -/
theorem any_is_mount (M : Markers) {thr : Bool} {p : AppZ} (ha : p.alike thr = true) (ns : List NN) (hs : List (List NN)) (ops : List OpZ) :
    ∃ d, runAnyZ M thr p ns hs ops = some (d, runZ false thr p ops) ∧ (d.left.failed = false → d.lost = some []) := by
  obtain ⟨d, h1, h2⟩ := any_total M thr p ns hs
  have hw : d.w = p.mount false thr := by
    rcases h2 with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · rw [h, attempt_alike ha, hydrated_mount ha]
    · exact h
  refine ⟨d, ?_, fun hf => ?_⟩
  · unfold runAnyZ; rw [h1]; dsimp only; rw [hw]; rfl
  · rcases h2 with ⟨-, -, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [h] at hf; cases hf

/-- **The document after `hydrate`** (api.hydrate.surrounding, api.hydrate.mismatch-recover, conformance.profile.hydration), for components without the values that hydration keeps: what is
    in the target is what the machine shows (without the titles, which `render` puts after the other nodes of the head), between nodes of the target whose nodes were neither moved nor copied, or alone if the attempt failed. -/
theorem any_doc {M : Markers} {thr : Bool} {p : AppZ} {ns : List NN} {hs : List (List NN)} {d : DidZ} (h : hydrateZ M true thr p ns hs = .ok d) (hm : mendsN d.w.t = true) :
    (d.left.failed = false → (∃ pre post, stripList (Pkg00Front24.plainL d.left.here) = pre ++ liveL true (clearN d.w.t).dom ++ post) ∧ Pkg00Front28.Emb (oldL d.left.here) (oldL ns)) ∧
      (d.left.failed = true → stripList (Pkg00Front24.plainL d.left.here) = liveL true d.w.t.dom ∧ oldL d.left.here = []) := by
  obtain ⟨d', h1, h2⟩ := any_total M thr p ns hs
  cases h.symm.trans h1
  rcases h2 with ⟨h3, -, -, -, o, h4, h5⟩ | ⟨h3, -, ws, h4⟩
  · refine ⟨fun _ => ?_, fun h => (by rw [h3] at h; cases h)⟩
    obtain ⟨⟨pre, post, -, k1, -⟩, k2, -⟩ := Pkg00Front28.repaired (mends_clear _ hm) h4
    rw [h5]; exact ⟨⟨pre, post, k1⟩, k2⟩
  · refine ⟨fun h => (by rw [h3] at h; cases h), fun _ => ?_⟩
    rw [h4]; exact ⟨(Pkg00Front28.new_shows _ hm).1, Pkg00Front28.new_oldL _⟩

/-- **`recover: false`** (api.hydrate.mismatch-no-recover, api.hydrate.no-output-no-recover, api.hydrate.user-exception-no-recover): where the other call mounts, it throws `hydration_failed`,
    after the same side effects and warnings; otherwise the option changes nothing. -/
theorem any_refused (M : Markers) {thr : Bool} {p : AppZ} {ns : List NN} {hs : List (List NN)} {d : DidZ} (h : hydrateZ M true thr p ns hs = .ok d) :
    hydrateZ M false thr p ns hs = if d.left.failed then .error ("hydration_failed", d.lost, d.left.warns) else .ok d := by
  unfold hydrateZ at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i h0; cases h; rw [ite_eq_left h0]; rfl
  · rename_i h0
    rw [ite_eq_right h0]
    split at h <;> cases h <;> rfl

/-! ## The output of the server for other values -/

theorem shows_t (bs : List Pkg00Front26.Bnd) : ∀ w : W, (bs.foldl (fun w b => if (w.S.val (.get b.mode)).v = .num 3 then w.shows b else w) w).t = w.t := by
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih => intro w; simp only [List.foldl_cons]; rw [ih]; split <;> rfl

/-- A machine whose tree represents the template of `p`, and no block of it waits for a commit. -/
def Fits (thr : Bool) (p : AppZ) (w : W) : Prop := (∃ S, Good true S (progH thr p).tm [] [] w.t) ∧ w.t.pends = false

theorem begin_fits {thr : Bool} {p : AppZ} (b : Bool) (i : Nat) {r : Pkg00Front22.Made Nd} (h : Pkg00Front22.MadeOk (Pkg00Front22.At []) (fun S n => Good true S (progH thr p).tm [] [] n) .empty r)
    (hp : r.n.pends = false) : Fits thr p (beginH b i (r.S.sync r.n) r.n r.evs) := by
  obtain ⟨h1, _, h3⟩ := h
  refine ⟨?_, begin_idle _ _ _ _ hp⟩
  have h : WOk true (progH thr p).tm (absorb (!b) .out deepest bare none r.evs ({ S := r.S.sync r.n, t := r.n : W }).ensure) :=
    absorb_ok _ (by simp) _ _ _ _ (ens_ok (Pkg00Front22.inv_sync ⟨h1.wf Pkg00Front22.wf_empty, h3⟩))
  have ht : (beginH b i (r.S.sync r.n) r.n r.evs).t = (absorb (!b) .out deepest bare none r.evs ({ S := r.S.sync r.n, t := r.n : W }).ensure).t := by
    unfold beginH
    dsimp only
    split
    · rfl
    · rw [shows_t]; rfl
  rw [ht]
  exact ⟨_, h.good⟩

theorem waits_t (w : W) : (waitsW w).t = w.t := by
  unfold waitsW
  generalize Pkg00Front26.awts w.t = as
  induction as generalizing w with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [ih]; split
                    · split <;> rfl
                    · rfl

/-- **The tree of an attempt represents its template**, and no block of it waits for a commit. -/
theorem attempt_fits (M : Markers) (thr : Bool) (p : AppZ) (ns : List NN) (hs : List (List NN)) : Fits thr p (attempt M thr p ns hs) := by
  unfold attempt
  dsimp only
  split
  · exact begin_fits _ _ (Pkg00Front22.inst_ok (u := true) (progH thr p).tm [] [] .empty Pkg00Front22.wf_empty) (pends_inst _ _ _ _)
  · unfold Fits; rw [waits_t]
    exact begin_fits _ _ (instC_ok (u := true) ⟨_, rfl⟩ _ (progH thr p).tm [] [] .empty Pkg00Front22.wf_empty) (pends_instC _ _ _ _ _ _)

/-- **`hydrate` on the output of the server for other props and other initial values** (hydrate.text.repair, hydrate.attribute.repair, if.hydrate.mismatch, each.hydrate.count, await.hydrate.mismatch,
    api.hydrate.interactive, conformance.profile.hydration): `q` has the same template as `p`, with any other props and initial values, so that other branches, items, `{#await}` clauses and
    boundaries can be in its output, `pre` and `post` are other nodes in the target. If the source without its titles is `steady` (package 00-front-31) and the attempt throws nothing that no boundary takes,
    nothing is given up: also where a `$effect.pre` has changed what the server rendered, where a boundary has taken an exception, and with `recover: false`. -/
theorem any_server {M : Markers} (hM : M.OK) {thr : Bool} {p q : AppZ} (hb : (q.prog true thr).lower.body = (p.prog true thr).lower.body) (hs : (p.prog true thr).lower.clear.steady = true)
    {ns : List NN} {hd : List (List NN)} (hn : (attempt M thr p ns hd).halt = none) {pre post : List (DNode Unit)} (hp : ∀ n ∈ pre, n ≠ .comment (M.opening .root))
    (h1 : Pkg00Front24.plainL ns = pre ++ (Pkg00Front22.bodyNodes M (q.prog true thr).lower.clear ++ post)) (h2 : hd.map Pkg00Front24.plainL = Pkg00Front22.headPieces M (q.prog true thr).lower.clear) (recover : Bool) :
    ∃ o : AOut, hydrateZ M recover thr p ns hd = .ok ⟨attempt M thr p ns hd, some [], ⟨o.here, o.heads, o.warns, false⟩⟩ := by
  obtain ⟨⟨S, hg⟩, hi⟩ := attempt_fits M thr p ns hd
  have hq : ∀ vs : List Val, EnvOK (propEnv [] (vs.map fun v => (Exp.lit v, false))) := fun vs =>
    env_props env_nil (List.all_eq_true.mpr fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; rfl)
  have key : Claims false (repair M false (clearN (attempt M thr p ns hd).t)) (Pkg00Front22.srv M (q.prog true thr).lower.clear.tm [] [] .empty).2 := by
    obtain ⟨born, pres, ns, lates, h, -, -, -, -, hk⟩ := hg
    rw [h] at hi ⊢
    simp only [App.clear, App.tm, Pkg00Front22.srv, hb]
    exact other_inst M false [] _ _ _ (good_serverL hM (clearTL (p.prog true thr).lower.body) false false [] [] 0 0 _ _ _ (clearL ns) hs id (env_script [] _ (hq _)) (env_script [] _ (hq _))
      (good_clearL _ _ _ _ _ _ hs hk) (pends_clearL _ hi))
  simp only [Pkg00Front22.bodyNodes, Pkg00Front22.outNodes, rootOut, List.cons_append, Pkg00Front11.live_comment, liveL_append, liveL, liveN, List.append_nil, List.append_assoc, List.nil_append] at h1
  simp only [Pkg00Front22.headPieces, Pkg00Front22.outNodes, rootOut, List.cons_append, Pkg00Front11.head_comment, headL_append, piecesL, piecesN, List.append_nil] at h2
  obtain ⟨r, a1, a2⟩ := Pkg00Front24.root_plain (M := M) hp h1
  obtain ⟨o, b1, b2, -⟩ := key ⟨r.2.2, hd⟩ (.comment M.close :: post) [] (fun _ => Pkg00Front24.stop_com _ _) a2 (by simpa using h2)
  obtain ⟨x, c1, -⟩ := Pkg00Front24.claimM_plain b2
  have ht : ∃ o, tryZ M thr p ns hd = .done o := by
    unfold tryZ
    dsimp only
    rw [hn, root_repair hM (tidy_clear _ (tidy_good _ _ _ _ hg)), a1]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_some, b1, c1, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨o, ho⟩ := ht
  refine ⟨o, ?_⟩
  unfold hydrateZ
  rw [a1, ho]
  rfl

/-! ## The same for the two strings of `render` -/

/-- Without element properties, bindings and titles the parsed strings are the nodes of the server output (`App.bare`). -/
theorem back_nodes {M : Markers} (hM : M.OK) {thr : Bool} {q : AppZ} (hr : q.reads thr = true) (hc : (q.prog true thr).lower.bare = true) {s : Str × Str} (hs : renderZ M thr q = .ok s) :
    parseBody s.1 = Pkg00Front22.bodyNodes M (q.prog true thr).lower ∧ parseHead s.2 = (Pkg00Front22.headPieces M (q.prog true thr).lower).flatten := by
  have hs' : s = (renderY M (q.prog true thr).lower, renderHeadY M (q.prog true thr).lower) := by
    unfold renderZ at hs; dsimp only at hs; split at hs
    · cases hs
    · exact (Except.ok.inj hs).symm
  subst hs'
  have h := reads_back hM hr
  have ho := (Pkg00Front28.srv_open hM (q.prog true thr).lower.tm [] [] .empty [] [Pkg00Front28.bodyK] false false .nil (Pkg00Front28.safe_decl _) (Pkg00Front28.agree_decl _) hr hc).root (M := M) (b := .root) true
  rw [h.1, h.2]
  unfold bodyY headY
  dsimp only
  rw [show Pkg00Front22.outNodes M (q.prog true thr).lower = rootOut M .root (Pkg00Front22.srv M (q.prog true thr).lower.tm [] [] .empty).2 from rfl]
  rw [Pkg00Front28.fix_viewL _ none ho.1 (.inl rfl), Pkg00Front28.fix_viewL _ none ho.2 (.inl rfl), Pkg00Front28.open_titlesL _ ho.2]
  exact ⟨rfl, by simp only [List.getLast?_nil, List.append_nil]; rfl⟩

/-- **`render` for some values and `hydrate` with others, from the source to the operations** (conformance.profile.hydration): the HTML parser reads the two strings, the attempt succeeds, and the
    instance and all that follows are those of `mount` with the values of the client. -/
theorem any_render {M : Markers} (hM : M.OK) {thr : Bool} {p q : AppZ} (hb : (q.prog true thr).lower.body = (p.prog true thr).lower.body) (hs : (p.prog true thr).lower.clear.steady = true)
    (ha : p.alike thr = true) (hn : (p.mount false thr).halt = none) (hr : q.reads thr = true) (hc : (q.prog true thr).lower.bare = true) {s : Str × Str} (hq : renderZ M thr q = .ok s)
    {ns : List NN} {hd : List (List NN)} (h1 : Pkg00Front24.plainL ns = parseBody s.1) (h2 : hd.map Pkg00Front24.plainL = Pkg00Front22.headPieces M (q.prog true thr).lower) (ops : List OpZ) :
    (hd.map Pkg00Front24.plainL).flatten = parseHead s.2 ∧ ∃ d, runAnyZ M thr p ns hd ops = some (d, runZ false thr p ops) ∧ d.left.failed = false ∧ d.lost = some [] := by
  obtain ⟨b1, b2⟩ := back_nodes hM hr hc hq
  refine ⟨by rw [h2, b2], ?_⟩
  have hcl : (q.prog true thr).lower.clear = (q.prog true thr).lower := by
    have h : bareL (q.prog true thr).lower.body = true := hc
    simp only [App.clear, bare_clearL _ h]
  obtain ⟨o, ho⟩ := any_server hM hb hs (ns := ns) (hd := hd) (by rw [attempt_alike ha, hydrated_mount ha]; exact hn) (pre := []) (post := []) (fun _ h => by cases h) (by rw [h1, b1, hcl]; simp) (by rw [hcl]; exact h2) true
  refine ⟨⟨attempt M thr p ns hd, some [], ⟨o.here, o.heads, o.warns, false⟩⟩, ?_, rfl, rfl⟩
  unfold runAnyZ
  rw [ho]
  dsimp only
  rw [attempt_alike ha, hydrated_mount ha]
  rfl

end SvelteSSR.Pkg00Front37
