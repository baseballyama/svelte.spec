/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-06: the parts of the requirements that the
  theorems of `Pkg18SsrHydration06Proofs.lean` state only by comparison with `mount`, or only for
  one shape of a component:

  * `ret_prop`, `ret_ctx`: the values that a hydrated or recovered root has from the options `props`
    and `context` (api.hydrate.options, api.hydrate.returns);
  * `hydrate_boundary`: an error during the hydration of any boundary that is able to handle errors
    (with `onerror`, with `failed`, with both), over the server output of any content, and
    `hydrate_boundary_steps`, what its boundary task does with the result of `transformError`;
  * `inst_new`, `new_in_boundary`: `new C()` in the script of any component at any place
    (api.misuse.new);
  * `construct`, `construct_throws`, `construct_v4`: `new C(options)` outside any component.
-/
import SvelteSSR.Pkg18SsrHydration06Proofs

namespace SvelteSSR.Pkg18SsrHydration06

open SvelteRender.Comp (CMap cset cget inherit ctxMap TF OnErr BEv BRec bHandle)

set_option autoImplicit false

variable {V : Type}

/-! ## The state variables of an instance keep their values during the instantiation -/

/-- `s'` comes after `s`: it has the state variables of `s`, and those of later instances. -/
def Keep (s s' : S V) : Prop :=
  s.nextI ≤ s'.nextI ∧ ∃ pre, s'.cells = pre ++ s.cells ∧ ∀ q ∈ pre, s.nextI ≤ q.1.1

theorem Keep.refl (s : S V) : Keep s s := ⟨Nat.le_refl _, [], rfl, by simp⟩

theorem Keep.trans {a b c : S V} (h : Keep a b) (g : Keep b c) : Keep a c := by
  obtain ⟨h1, p, h2, h3⟩ := h
  obtain ⟨g1, q, g2, g3⟩ := g
  refine ⟨Nat.le_trans h1 g1, q ++ p, by rw [g2, h2, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact Nat.le_trans h1 (g3 x hx)
  · exact h3 x hx

theorem keep_bind {α β : Type} {s : S V} {x : Res V α} {f : α → S V → Res V β} (h : Keep s x.1)
    (hf : ∀ a s', Keep s' (f a s').1) : Keep s (bindR x f).1 := by
  obtain ⟨s', r⟩ := x
  cases r with
  | ok a => exact h.trans (hf a s')
  | error e => exact h

theorem keep_catch {α β : Type} {s : S V} {x : Res V α} {b : Bool} {f : α → S V → Res V β}
    {g : Er V → S V → Res V β} (h : Keep s x.1) (hf : ∀ a s', Keep s' (f a s').1)
    (hg : ∀ e s', Keep s' (g e s').1) : Keep s (catchR x b f g).1 := by
  obtain ⟨s', r⟩ := x
  match r with
  | .ok a => exact h.trans (hf a s')
  | .error .mismatch => exact h
  | .error (.err e) =>
    simp only [catchR]
    split
    · exact h.trans (hg e s')
    · exact h

mutual
theorem inst_keep (env : Env V) : ∀ (t : Tm V) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (c : Cur) (s : S V), Keep s (inst env chain ps self t c s).1
  | .text e, chain, ps, self, c, s => by
    simp only [inst]; split
    · exact Keep.refl s
    · exact ⟨Nat.le_refl _, [], rfl, by simp⟩
  | .el tag kids, chain, ps, self, c, s => by
    simp only [inst]; split
    · exact Keep.trans (b := { s with nextN := s.nextN + 1 }) ⟨Nat.le_refl _, [], rfl, by simp⟩
        (keep_bind (instL_keep env kids chain ps self none _) (fun _ s' => Keep.refl s'))
    · split
      · refine keep_bind (instL_keep env kids chain ps self _ s) (fun a s' => ?_)
        split <;> exact Keep.refl s'
      · exact Keep.refl s
    · exact Keep.refl s
  | .comp fl props exports script body this, chain, ps, self, c, s => by
    have h1 : Keep s { s with nextI := s.nextI + 1 } := ⟨Nat.le_succ _, [], rfl, by simp⟩
    simp only [inst, checkTarget_call]
    split
    · exact h1
    · refine Keep.trans ?_ (keep_bind (instL_keep env body _ _ _ c _) (fun _ s' => Keep.refl s'))
      refine ⟨Nat.le_succ _, _, rfl, fun q hq => ?_⟩
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact Nat.le_refl _
  | .boundary oe failed body, chain, ps, self, c, s => by
    simp only [inst]; split
    · exact keep_catch (instL_keep env body chain ps self none s) (fun _ s' => Keep.refl s')
        (fun _ s' => Keep.refl s')
    · refine keep_catch (instL_keep env body chain ps self _ s) (fun a s' => ?_) (fun _ s' => ?_)
      · split <;> exact Keep.refl s'
      · split <;> exact Keep.refl s'
    · exact Keep.refl s
theorem instL_keep (env : Env V) : ∀ (ts : List (Tm V)) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (c : Cur) (s : S V), Keep s (instL env chain ps self ts c s).1
  | [], _, _, _, _, s => Keep.refl s
  | t :: ts, chain, ps, self, c, s => by
    simp only [instL]
    exact keep_bind (inst_keep env t chain ps self c s) (fun a s1 =>
      keep_bind (instL_keep env ts chain ps self a.2 s1) (fun _ s2 => Keep.refl s2))
end

theorem lookup_skip {pre l : List ((Nat × String) × V)} {k : Nat × String} (h : ∀ q ∈ pre, q.1 ≠ k) :
    (pre ++ l).lookup k = l.lookup k := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    obtain ⟨k', v⟩ := a
    have : (k == k') = false := beq_eq_false_iff_ne.mpr (fun e => h (k', v) (List.mem_cons_self ..) e.symm)
    simp only [List.cons_append, List.lookup, this]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem lookup_exports (f : Ex V → V) (i : Nat) (n : String) (l : List ((Nat × String) × V)) (e : Ex V) :
    ∀ (es : List (String × Ex V)), es.lookup n = some e →
      ((es.map fun p => ((i, p.1), f p.2)) ++ l).lookup (i, n) = some (f e)
  | [], h => by cases h
  | (m, e') :: es, h => by
    simp only [List.lookup] at h
    simp only [List.map_cons, List.cons_append, List.lookup]
    by_cases hm : n = m
    · subst hm
      simp only [beq_self_eq_true, Option.some.injEq] at h
      simp [h]
    · have h1 : (n == m) = false := beq_eq_false_iff_ne.mpr hm
      have h2 : ((i, n) == (i, m)) = false := beq_eq_false_iff_ne.mpr (fun e => hm (by cases e; rfl))
      rw [h1] at h
      simp only [h2]
      exact lookup_exports f i n l e es h

/-- The state after the instance script of the root: the exported variables with their initial values. -/
def rootCells (env : Env V) (o : Opts V) (r : Root V) (s : S V) (own : Option (CMap String V)) :
    List ((Nat × String) × V) :=
  (r.exports.map fun p => ((s.nextI, p.1),
    (rdOf env.undef (o.props.map fun p => (p.1, .const p.2)) (inherit [own, o.context]) s.nextI p.2).val
      env.undef s.cells)) ++ s.cells

/-- What an instantiation of the root with the options `o` gives to the variables of the root. -/
theorem instRoot_cells {env : Env V} {o : Opts V} {r : Root V} {c : Cur} {s : S V} {a : IT V × Cur}
    (h : (instRoot env o r c s).2 = .ok a) :
    ∃ own, runScript env s.cells (o.props.map fun p => (p.1, .const p.2)) s.nextI (inherit [o.context]) none
        r.script = .ok own ∧
      ∀ n e, r.exports.lookup n = some e →
        (instRoot env o r c s).1.cells.lookup (s.nextI, n) =
          some ((rdOf env.undef (o.props.map fun p => (p.1, .const p.2)) (inherit [own, o.context]) s.nextI e).val
            env.undef s.cells) := by
  have hps : ((o.props.map fun p => (p.1, Ex.lit p.2)).map fun p =>
      (p.1, rdOf env.undef [] (inherit [o.context]) 0 p.2)) = o.props.map fun p => (p.1, Rd.const p.2) := by
    simp [rdOf]
  unfold instRoot at h ⊢
  simp only [inst, checkTarget_call, hps] at h ⊢
  split at h
  · cases h
  · rename_i own ho
    refine ⟨own, ho, fun n e he => ?_⟩
    generalize hx : instL env (own :: [o.context]) _ _ r.body c _ = x
    have hk : Keep { s with nextI := s.nextI + 1, cells := rootCells env o r s own } x.1 := by
      rw [← hx]; exact instL_keep env r.body _ _ _ c _
    obtain ⟨_, pre, hk2, hk3⟩ := hk
    have : (bindR x fun a s' => (s', Except.ok (IT.comp s.nextI r.fl (mkObj r.fl s.nextI
        (r.exports.map (·.1))) none a.1, a.2))).1 = x.1 := by
      obtain ⟨s', q⟩ := x; cases q <;> rfl
    rw [this, hk2, lookup_skip]
    · exact lookup_exports (fun e => (rdOf env.undef (o.props.map fun p => (p.1, Rd.const p.2))
        (inherit (own :: [o.context])) s.nextI e).val env.undef s.cells) s.nextI n s.cells e r.exports he
    · intro q hq e
      have := hk3 q hq
      rw [e] at this
      simp only at this
      omega

/-- After `hydrate` returned, by a hydration or by a recovery, the returned object gives for an export
    the value that its initializer has in an instance with the options of `hydrate`. -/
theorem ret_init {env : Env V} {o : Opts V} {recover intro : Option Bool} {r : Root V}
    {target : List DN} {s : S V} {x : App V} {ws : List String} {ri : Option Bool}
    (h : hydrate env o recover intro r target s = .returned x ws ri)
    (hc : ∀ p ∈ r.exports, p.1 ∉ legacyNames) :
    ∃ (env' : Env V) (s' : S V) (own : Option (CMap String V)), env'.undef = env.undef ∧
      runScript env' s'.cells (o.props.map fun p => (p.1, .const p.2)) s'.nextI (inherit [o.context]) none
        r.script = .ok own ∧
      ∀ n e, r.exports.lookup n = some e →
        readP env.undef x x.ret n = some ((rdOf env.undef (o.props.map fun p => (p.1, .const p.2))
          (inherit [own, o.context]) s'.nextI e).val env.undef s'.cells) := by
  have key : ∀ (env' : Env V) (s' : S V) (c c' : Cur), env'.undef = env.undef →
      (instRoot env' o r c s').2 = .ok (x.root, c') → x.s = (instRoot env' o r c s').1 → x.ret = x.root.obj →
      ∃ (env' : Env V) (s' : S V) (own : Option (CMap String V)), env'.undef = env.undef ∧
        runScript env' s'.cells (o.props.map fun p => (p.1, .const p.2)) s'.nextI (inherit [o.context]) none
          r.script = .ok own ∧
        ∀ n e, r.exports.lookup n = some e →
          readP env.undef x x.ret n = some ((rdOf env.undef (o.props.map fun p => (p.1, .const p.2))
            (inherit [own, o.context]) s'.nextI e).val env.undef s'.cells) := by
    intro env' s' c c' hu h1 h2 h3
    obtain ⟨own, g1, g2⟩ := instRoot_cells h1
    refine ⟨env', s', own, hu, g1, fun n e he => ?_⟩
    obtain ⟨kids, hk⟩ := (instRoot_shape env' o r c s').2 _ h1
    simp only at hk
    have hr : x.ret = mkObj r.fl s'.nextI (r.exports.map (·.1)) := by rw [h3, hk]; rfl
    have hn : n ∈ r.exports.map (·.1) := by
      clear g2 h1 h2 h3 hk hr hc
      revert he
      induction r.exports with
      | nil => intro he; cases he
      | cons a es ih =>
        obtain ⟨m, e'⟩ := a
        intro he
        simp only [List.lookup] at he
        by_cases hm : n = m
        · simp [hm]
        · rw [beq_eq_false_iff_ne.mpr hm] at he
          exact List.mem_cons_of_mem _ (ih he)
    have hb : x.ret.get n = some .binding := by
      rw [hr]
      refine mkObj_binding _ _ _ (fun m hm => ?_) n hn
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact hc p hp
    have hid : x.ret.id = s'.nextI := by rw [hr]; rfl
    simp only [readP, hb, hid]
    simp only [Rd.val]
    rw [h2, g2 n e he, hu]
    rfl
  rcases hydrate_cases h with ⟨_, _, before, rest, _, hx⟩ | ⟨_, ⟨_, hx⟩ | ⟨before, rest, _, hx⟩⟩
  · obtain ⟨i, after, h1, h2, h3, _⟩ := hydrateRoot_ok hx
    exact key env s _ _ rfl h1 h2 h3
  · obtain ⟨h1, h2, h3, _⟩ := mountApp_ok hx
    exact key env s _ _ rfl h1 h2 h3
  · obtain ⟨h1, h2, h3, _⟩ := mountApp_ok hx
    exact key { env with attempt := env.attempt + 1 } _ _ _ rfl h1 h2 h3

/-- **The `props` option reaches the live root instance** (api.hydrate.options, api.hydrate.returns):
    after a hydration or a recovery, an export initialized with the prop `q` reads, through the
    returned object, the value of `q` in the `props` given to `hydrate`. -/
theorem ret_prop {env : Env V} {o : Opts V} {recover intro : Option Bool} {r : Root V}
    {target : List DN} {s : S V} {x : App V} {ws : List String} {ri : Option Bool}
    (h : hydrate env o recover intro r target s = .returned x ws ri)
    (hc : ∀ p ∈ r.exports, p.1 ∉ legacyNames) (n q : String) (he : r.exports.lookup n = some (.prop q)) :
    readP env.undef x x.ret n = some ((o.props.lookup q).getD env.undef) := by
  obtain ⟨_, s', _, _, _, g⟩ := ret_init h hc
  rw [g n _ he]
  have : (o.props.map fun p => (p.1, Rd.const p.2)).lookup q = (o.props.lookup q).map Rd.const := by
    induction o.props with
    | nil => rfl
    | cons a l ih => obtain ⟨k, v⟩ := a; simp only [List.map_cons, List.lookup]; split <;> simp_all
  simp only [rdOf, this]
  cases o.props.lookup q <;> rfl

/-- A script without `setContext`. -/
def noCtx : List (Stm V) → Prop
  | [] => True
  | .setCtx _ _ :: _ => False
  | _ :: ss => noCtx ss

theorem runScript_noCtx (env : Env V) (cells : List ((Nat × String) × V)) (ps : List (String × Rd V))
    (self : Nat) (inh : CMap String V) : ∀ (ss : List (Stm V)) (own own' : Option (CMap String V)), noCtx ss →
    runScript env cells ps self inh own ss = .ok own' → own' = own
  | [], _, _, _, h => by cases h; rfl
  | .setCtx _ _ :: _, _, _, h, _ => h.elim
  | .throws _ _ :: ss, own, own', hn, h => by
    simp only [runScript] at h
    split at h
    · cases h
    · exact runScript_noCtx env cells ps self inh ss own own' hn h
  | .construct _ :: ss, own, own', hn, h => by
    simp only [runScript] at h
    split at h
    · cases h
    · exact runScript_noCtx env cells ps self inh ss own own' hn h

/-- **The `context` option reaches the live root instance** (api.hydrate.options): after a hydration or
    a recovery, an export initialized with `getContext(k)` in a component that does not call
    `setContext` has the entry `k` of the `Map` given to `hydrate`. -/
theorem ret_ctx {env : Env V} {o : Opts V} {recover intro : Option Bool} {r : Root V}
    {target : List DN} {s : S V} {x : App V} {ws : List String} {ri : Option Bool}
    (h : hydrate env o recover intro r target s = .returned x ws ri)
    (hc : ∀ p ∈ r.exports, p.1 ∉ legacyNames) (m : CMap String V) (hm : o.context = some m)
    (hs : noCtx r.script) (n k : String) (he : r.exports.lookup n = some (.ctx k)) :
    readP env.undef x x.ret n = some ((cget k m).getD env.undef) := by
  obtain ⟨_, s', own, _, g0, g⟩ := ret_init h hc
  rw [g n _ he, runScript_noCtx _ _ _ _ _ _ _ _ hs g0, hm]
  rfl

/-! ## Boundaries over the server output of any content -/

mutual
/-- The markers of a server output are balanced. -/
theorem skip_srvN (rd : Rd V → String) : ∀ (t : IT V) (d : Nat) (rest : List DN),
    skip d (srvN rd t ++ rest) = skip d rest
  | .text i r, d, rest => by
    simp only [srvN]; split
    · rfl
    · cases d <;> simp [skip]
  | .lit i s, d, rest => by cases d <;> simp [srvN, skip]
  | .el i tag kids, d, rest => by cases d <;> simp [srvN, skip]
  | .comp _ _ _ _ kids, d, rest => by simp only [srvN]; exact skip_srvL rd kids d rest
  | .boundary _ _ _ kids, d, rest => by
    simp only [srvN, List.cons_append, List.append_assoc, List.nil_append]
    have : ∀ l, skip d (.openB 0 :: l) = skip (d + 1) l := by intro l; cases d <;> simp [skip]
    rw [this, skip_srvL rd kids (d + 1)]
    simp [skip]
theorem skip_srvL (rd : Rd V → String) : ∀ (ts : List (IT V)) (d : Nat) (rest : List DN),
    skip d (srvL rd ts ++ rest) = skip d rest
  | [], _, _ => rfl
  | t :: ts, d, rest => by
    simp only [srvL, List.append_assoc]
    rw [skip_srvN rd t d, skip_srvL rd ts d]
end

/-- **An error during the hydration of a boundary** (api.hydrate.options, sec-boundaryhandleerror).
    Take a boundary with `onerror`, `failed` or both, at any place of any component, and the server
    output of any content between its markers. When the content throws `e` during the hydration, the
    boundary takes `e`, the hydration goes on with the node after the boundary, and the boundary
    task performs the steps of sec-boundaryhandleerrornow with the option `transformError`. In the
    same situation `mount` gives the same instance. -/
theorem hydrate_boundary (env : Env V) (chain : List (Option (CMap String V)))
    (ps : List (String × Rd V)) (self : Nat) (oe : OnErr (Er V)) (failed : Option (List Ft))
    (ha : able oe failed = true) (body : List (Tm V)) (srv : List (IT V)) (rd : Rd V → String) (i j : Nat)
    (rest' : List DN) (s s1 : S V) (e : Er V) (o : Opts V) (showE : Er V → String)
    (h : instL env chain ps self body (some (srvL rd srv ++ .closeB j :: rest')) s = (s1, .error (.err e))) :
    inst env chain ps self (.boundary oe failed body)
        (some (.openB i :: (srvL rd srv ++ .closeB j :: rest'))) s =
      (s1, .ok (.boundary (.caught e) oe failed [], some rest')) ∧
    (∃ s2, inst env chain ps self (.boundary oe failed body) none s =
      (s2, .ok (.boundary (.caught e) oe failed [], none))) ∧
    ∀ n, (settleT o showE (.boundary (.caught e) oe failed []) n).2.2 = taskEvents o oe failed e := by
  have hsk : skip 0 (srvL rd srv ++ .closeB j :: rest') = some rest' := by rw [skip_srvL]; rfl
  refine ⟨by simp only [inst, h, catchR, ha, ite_true, hsk], ?_, fun n => ?_⟩
  · have hsim := instL_sim env body chain ps self (some (srvL rd srv ++ .closeB j :: rest')) s s ⟨rfl, rfl⟩
    rcases hsim with e' | ⟨_, hv⟩
    · rw [h] at e'; cases e'
    · rw [h] at hv
      simp only [inst]
      revert hv
      cases instL env chain ps self body none s with
      | mk s2 q =>
        intro hv
        match q, hv with
        | .error (.err e'), hv =>
          simp only at hv; subst hv
          exact ⟨s2, by simp only [catchR, ha, ite_true]⟩
  · simp only [settleT]; split <;> rfl

/-- **What the boundary task does with the result of `transformError`** (api.hydrate.options,
    sec-boundaryhandleerrornow, sec-boundaryfail), whichever of `onerror` and `failed` the boundary has:

    * with the result, or the fulfillment value, `v`: `onerror`, when there is one, is called with `v`,
      and the `failed` snippet, when there is one and `onerror` returns, is rendered with `v`; no
      other value, in particular not the error itself, reaches either of them;
    * when `transformError` throws or its promise rejects, neither is called;
    * without the option, `v` is the error. -/
theorem hydrate_boundary_steps (o : Opts V) (oe : OnErr (Er V)) (failed : Option (List Ft)) (e : Er V) :
    (∀ v, transform o e = .value v ∨ transform o e = .fulfilled v →
      (oe ≠ .absent → .onerror v 0 ∈ taskEvents o oe failed e) ∧
      (failed.isSome = true → oe = .absent ∨ oe = .returns → .failed v 0 ∈ taskEvents o oe failed e) ∧
      ∀ w n, (.onerror w n ∈ taskEvents o oe failed e ∨ .failed w n ∈ taskEvents o oe failed e) → w = v) ∧
    (∀ x, transform o e = .throws x ∨ transform o e = .rejected x →
      ∀ w n, .onerror w n ∉ taskEvents o oe failed e ∧ .failed w n ∉ taskEvents o oe failed e) ∧
    (o.transformError = none → transform o e = .value e) := by
  refine ⟨fun v hv => ?_, fun x hx => ?_, fun h => by simp [transform, h]⟩
  · unfold taskEvents
    rcases hv with hv | hv <;> rw [hv] <;> cases oe <;> cases failed <;>
      simp [bHandle, SvelteRender.Comp.bFail] <;> (intros; simp_all)
  · unfold taskEvents
    rcases hx with hx | hx <;> rw [hx] <;> simp [bHandle]

/-! ## `new C()` at any place -/

/-- **`new C()` in the instance script of any component** (api.misuse.new), at any place, during
    `mount` or during a hydration: when the script reaches it and `C` was compiled in development
    mode without `compatibility.componentApi: 4`, the instantiation stops with
    `component_api_invalid_new`. -/
theorem inst_new (env : Env V) (chain : List (Option (CMap String V))) (ps : List (String × Rd V))
    (self : Nat) (c : Cur) (s : S V) (fl' : Fl) (props exports : List (String × Ex V)) (body : List (Tm V))
    (this : Option String) (fl : Fl) (hd : fl.dev = true) (h4 : fl.api4 = false) (pre post : List (Stm V))
    (hq : ∀ st ∈ pre, quiet env st) :
    (inst env chain ps self (.comp fl' props exports (pre ++ .construct fl :: post) body this) c s).2 =
      .error (.err (.svelte "component_api_invalid_new")) := by
  simp only [inst, checkTarget_call]
  rw [runScript_new env _ _ _ _ fl hd h4 post pre none hq]

/-- **A boundary around that component takes the error** (api.misuse.new, svelte-boundary.catch.render):
    when `mount` instantiates a boundary that is able to handle errors, whose content starts with
    such a component, the boundary holds `component_api_invalid_new`; any other boundary lets it
    propagate. -/
theorem new_in_boundary (env : Env V) (chain : List (Option (CMap String V))) (ps : List (String × Rd V))
    (self : Nat) (s : S V) (oe : OnErr (Er V)) (failed : Option (List Ft)) (fl' : Fl)
    (props exports : List (String × Ex V)) (body rest : List (Tm V)) (this : Option String) (fl : Fl)
    (hd : fl.dev = true) (h4 : fl.api4 = false) (pre post : List (Stm V)) (hq : ∀ st ∈ pre, quiet env st) :
    (inst env chain ps self
      (.boundary oe failed (.comp fl' props exports (pre ++ .construct fl :: post) body this :: rest)) none s).2 =
      if able oe failed then
        .ok (.boundary (.caught (.svelte "component_api_invalid_new")) oe failed [], none)
      else .error (.err (.svelte "component_api_invalid_new")) := by
  have h := inst_new env chain ps self none s fl' props exports body this fl hd h4 pre post hq
  rw [inst]
  rw [instL]
  generalize inst env chain ps self (.comp fl' props exports (pre ++ .construct fl :: post) body this) none s
    = x at h ⊢
  obtain ⟨s', q⟩ := x
  simp only at h
  subst h
  simp only [bindR, catchR]
  split <;> rfl

/-- What `new C(options)` does outside any component, as in code written for the class component API. -/
inductive NewRes (V : Type) where
  | threw (e : Er V)
  | instance_ (x : App V)
  | implDefined

/-- `new C(options)` with the root component `r` (sec-imperative-api-misuse, legacy.api.v4.new): the
    body of the component starts with the check of `new.target`; then, with
    `compatibility.componentApi: 4`, the component is mounted with the options; in production mode
    the result is implementation-defined. -/
def construct (env : Env V) (o : Opts V) (r : Root V) (s : S V) : NewRes V :=
  match checkTarget r.fl true with
  | some code => .threw (.svelte code)
  | none => if r.fl.api4 then
      match mountApp env o r s with
      | .ok x => .instance_ x
      | .error e => .threw e
    else .implDefined

/-- **`new C(options)` outside a component** (api.misuse.new): whatever the component is and whatever
    the options are, it throws `component_api_invalid_new` in development mode without
    `compatibility.componentApi: 4`; no instance is made. -/
theorem construct_throws (env : Env V) (o : Opts V) (r : Root V) (s : S V) (hd : r.fl.dev = true)
    (h4 : r.fl.api4 = false) : construct env o r s = .threw (.svelte "component_api_invalid_new") := by
  simp [construct, checkTarget, hd, h4]

/-- With `compatibility.componentApi: 4`, `new C(options)` is a `mount` (legacy.api.v4.new), and the
    code `component_api_invalid_new` can come only from a `new` in a script of `C`. -/
theorem construct_v4 (env : Env V) (o : Opts V) (r : Root V) (s : S V) (h4 : r.fl.api4 = true) :
    (∀ x, mountApp env o r s = .ok x → construct env o r s = .instance_ x) ∧
      ∀ code, construct env o r s = .threw (.svelte code) → badNew (rootTm o r) = true := by
  have hc : checkTarget r.fl true = none := by simp [checkTarget, h4]
  constructor
  · intro x hx; simp [construct, hc, h4, hx]
  · intro code h
    simp only [construct, hc, h4, ite_true] at h
    split at h
    · cases h
    · rename_i e he; cases h; exact (new_only env o r s code he).2

end SvelteSSR.Pkg18SsrHydration06
