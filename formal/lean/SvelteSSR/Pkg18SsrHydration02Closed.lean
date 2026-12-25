/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: the induction over server renders. A property
  `Q p m` of the computations `m` of the instance `p` that holds for every elementary computation, for
  one computation after another, for the creation of an instance, for a rendering of a template and for
  boundaries holds for every template and every component (`closed_rNode`, `closed_rComp`).
-/
import SvelteSSR.Pkg18SsrHydration02

namespace SvelteSSR.Pkg18SsrHydration02

set_option linter.unusedSimpArgs false

/-- A property of computations, for each instance. -/
abbrev MProp := IPath → ∀ {α : Type}, M α → Prop

/-- The events that a computation records without another effect. -/
def Ev.plain : Ev → Bool
  | .log _ | .start .. | .val .. | .head _ | .headOut .. => true
  | _ => false

/-- The closure of a property under what expressions do. -/
structure ClosedE (Q : MProp) : Prop where
  pure : ∀ p {α : Type} (a : α), Q p (M.pure a)
  bind : ∀ p {α β : Type} (m : M α) (f : α → M β), Q p m → (∀ a, Q p (f a)) → Q p (M.bind m f)
  log : ∀ p l, Q p (emit (.log l))
  raise : ∀ p {α : Type} v, Q p (raise v : M α)
  readCell : ∀ p a, Q p (readCell a)
  writeCell : ∀ p a v, Q p (writeCell a v)
  readMod : ∀ p i, Q p (readMod i)
  writeMod : ∀ p i v, Q p (writeMod i v)
  getCtx : ∀ p k, Q p (getCtx p k)
  hasCtx : ∀ p k, Q p (hasCtx p k)
  ctxKeys : ∀ p, Q p (ctxKeys p)
  readAborted : ∀ p, Q p readAborted

/-- The closure of a property under what instance scripts do. -/
structure ClosedS (Q : MProp) : Prop extends ClosedE Q where
  alloc : ∀ p v, Q p (alloc v)
  setCtx : ∀ p k v, Q p (setCtx p k v)
  register : ∀ p vs e, Q p (register vs e)
  hydrPut : ∀ p C k v, Q p (hydrPut C k v)

/-- The closure of a property under what a template does itself, without component elements. -/
structure ClosedT (Q : MProp) : Prop extends ClosedS Q where
  mark : ∀ p t q v, Q p (emit (.start t q)) ∧ Q p (emit (.val t q v)) ∧ Q p (emit (.head p))
  headOut : ∀ p h t, Q p (emit (.headOut h t))
  writeBack1 : ∀ p a v, Q p (writeBack1 p a v)
  startPart : ∀ p t q f, Q p (startPart t q f)
  guard : ∀ p {α : Type} (body : M α) h, Q p body → (∀ g, h = some g → ∀ v, Q p (g v)) →
    Q p (guard body h)

/-- The closure of a property under what templates and instances do. -/
structure Closed (Q : MProp) : Prop extends ClosedT Q where
  fuel : ∀ p {α : Type}, Q p (outOfFuel : M α)
  finals : ∀ p ds vs, Q p (readFinals ds vs)
  startRender : ∀ p f, Q p (startRender p f)
  readSettled : ∀ p, Q p readSettled
  inst : ∀ p {α : Type} src css (f : Nat → M α), (∀ id, Q (id :: p) (f id)) → Q p (withInst p src css f)

section
variable {Q : MProp}

theorem closed_ev (h : ClosedE Q) (env : Env) (e : Expr) : Q env.path (ev env e) := by
  induction e with
  | lit v => exact h.pure _ v
  | var _ => exact h.readCell _ _
  | mod _ => exact h.readMod _ _
  | ctx _ => exact h.getCtx _ _
  | hasCtx _ => exact h.hasCtx _ _
  | ctxKeys => exact h.ctxKeys _
  | aborted => exact h.readAborted _
  | log _ e ih =>
    simp only [ev, bind_eq, pure_eq]
    exact h.bind _ _ _ ih fun _ => h.bind _ _ _ (h.log _ _) fun _ => h.pure _ _
  | set _ e ih =>
    simp only [ev, bind_eq, pure_eq]
    exact h.bind _ _ _ ih fun _ => h.bind _ _ _ (h.writeCell _ _ _) fun _ => h.pure _ _
  | setMod _ e ih =>
    simp only [ev, bind_eq, pure_eq]
    exact h.bind _ _ _ ih fun _ => h.bind _ _ _ (h.writeMod _ _ _) fun _ => h.pure _ _
  | push _ e ih =>
    simp only [ev, bind_eq, pure_eq]
    exact h.bind _ _ _ ih fun _ => h.bind _ _ _ (h.readCell _ _) fun _ =>
      h.bind _ _ _ (h.writeCell _ _ _) fun _ => h.pure _ _
  | cat a b iha ihb =>
    simp only [ev, bind_eq, pure_eq]
    exact h.bind _ _ _ iha fun _ => h.bind _ _ _ ihb fun _ => h.pure _ _
  | fail e ih =>
    simp only [ev, bind_eq]
    exact h.bind _ _ _ ih fun _ => h.raise _ _
  | seq a b iha ihb =>
    simp only [ev, bind_eq]
    exact h.bind _ _ _ iha fun _ => ihb

theorem closed_propVal (h : ClosedE Q) (p : IPath) (ps : List (String × Val))
    (bs : List (String × Nat)) (n : String) : Q p (propVal ps bs n) := by
  unfold propVal
  split
  · exact h.readCell _ _
  · exact h.pure _ _

theorem closed_evAt (h : ClosedT Q) (env : Env) (q : Pos) (e : Expr) : Q env.path (evAt env q e) := by
  simp only [evAt, bind_eq, pure_eq]
  exact h.bind _ _ _ (h.mark _ _ _ .undef).1 fun _ => h.bind _ _ _ (closed_ev h.toClosedE env e) fun v =>
    h.bind _ _ _ (h.mark _ _ _ v).2.1 fun _ => h.pure _ _

theorem closed_rAttrs (h : ClosedT Q) (env : Env) (q : Pos) : ∀ (as : List Attr) (k : Nat) (acc : AAcc),
    Q env.path (rAttrs env q k as acc)
  | [], _, _ => h.pure _ _
  | a :: as, k, _ => by
    simp only [rAttrs, bind_eq]
    exact h.bind _ _ _ (closed_evAt h env _ _) fun _ => closed_rAttrs h env q as (k + 1) _

theorem closed_rExprs (h : ClosedT Q) (env : Env) (q : Pos) : ∀ (es : List Expr) (k : Nat),
    Q env.path (rExprs env q k es)
  | [], _ => h.pure _ _
  | _ :: es, k => by
    simp only [rExprs, bind_eq, pure_eq]
    exact h.bind _ _ _ (closed_evAt h env _ _) fun _ =>
      h.bind _ _ _ (closed_rExprs h env q es (k + 1)) fun _ => h.pure _ _

theorem closed_rArgs (h : ClosedT Q) (env : Env) (q : Pos) : ∀ (as : List Arg) (k : Nat),
    Q env.path (rArgs env q k as)
  | [], _ => h.pure _ _
  | .prop .. :: as, k => by
    simp only [rArgs, bind_eq, pure_eq]
    exact h.bind _ _ _ (closed_evAt h env _ _) fun _ =>
      h.bind _ _ _ (closed_rArgs h env q as (k + 1)) fun _ => h.pure _ _
  | .spread _ :: as, k => by
    simp only [rArgs, bind_eq, pure_eq]
    exact h.bind _ _ _ (closed_evAt h env _ _) fun _ =>
      h.bind _ _ _ (closed_rArgs h env q as (k + 1)) fun _ => h.pure _ _
  | .bind .. :: as, k => closed_rArgs h env q as (k + 1)

theorem closed_writeBack (h : ClosedT Q) (p : IPath) (bs : List (String × Nat)) :
    ∀ fs, Q p (writeBack p bs fs)
  | [] => h.pure _ _
  | (n, v) :: fs => by
    simp only [writeBack, bind_eq, pure_eq]
    cases bs.lookup n
    rotate_left
    · exact h.bind _ _ _ (h.writeBack1 _ _ _) fun _ => closed_writeBack h p bs fs
    · exact closed_writeBack h p bs fs

theorem closed_endHead (h : ClosedT Q) (p : IPath) (b : Bool) (o : Out) : Q p (endHead b o) := by
  unfold endHead
  split
  · exact h.pure _ _
  · exact h.headOut _ _ _

theorem closed_settle (h : Closed Q) (p : IPath) (f : Frag) (body : Nat → M Out) (hb : ∀ t, Q p (body t)) :
    ∀ n, Q p (settle p f body n)
  | 0 => h.fuel _
  | n + 1 => by
    simp only [settle, bind_eq, pure_eq]
    refine h.bind _ _ _ (h.startRender _ _) fun t => h.bind _ _ _ (hb t) fun _ =>
      h.bind _ _ _ (h.readSettled _) fun b => ?_
    cases b
    · exact closed_settle h p f body hb n
    · exact h.pure _ _

theorem closed_rItems (h : ClosedT Q) (p : IPath) (f : Nat → String → M Out) (hf : ∀ k x, Q p (f k x)) :
    ∀ xs k, Q p (rItems f k xs)
  | [], _ => h.pure _ _
  | x :: xs, k => by
    simp only [rItems, bind_eq, pure_eq]
    exact h.bind _ _ _ (hf k x) fun _ => h.bind _ _ _ (closed_rItems h p f hf xs _) fun _ => h.pure _ _

/-- What `allocs` returns is in the same instance; the property holds for what follows it. -/
theorem closed_allocs (h : ClosedS Q) {α : Type} (k : Env → M α) (p : IPath)
    (hk : ∀ env : Env, env.path = p → Q p (k env)) :
    ∀ (vs : List Val) (env : Env), env.path = p → Q p (M.bind (allocs env vs) k)
  | [], env, he => by simpa only [allocs, pure_eq, pure_bind] using hk env he
  | v :: vs, env, he => by
    simp only [allocs, bind_eq, bind_assoc]
    exact h.bind _ _ _ (h.alloc _ _) fun a => closed_allocs h k p hk vs (env.add a) he

/-- What `rParams` returns is in the same instance. -/
theorem rParams_bind {α : Type} (h : ClosedS Q) (ps : List (String × Val)) (bs : List (String × Nat))
    (k : Env → M α) (p : IPath) (hk : ∀ env : Env, env.path = p → Q p (k env)) :
    ∀ (ds : List Param) (env : Env), env.path = p → Q p (M.bind (rParams ps bs env ds) k)
  | [], env, he => by simpa only [rParams, pure_eq, pure_bind] using hk env he
  | d :: ds, env, he => by
    subst he
    have hr : ∀ v, Q env.path (M.bind (alloc v) fun a => M.bind (rParams ps bs (env.add a) ds) k) :=
      fun v => h.bind _ _ _ (h.alloc _ _) fun a => rParams_bind h ps bs k _ hk ds (env.add a) rfl
    unfold rParams
    simp only [bind_eq, pure_eq, bind_assoc]
    refine h.bind _ _ _ (closed_propVal h.toClosedE _ _ _ _) fun v => ?_
    split <;> simp only [bind_assoc]
    · exact h.bind _ _ _ (closed_ev h.toClosedE env _) hr
    · exact h.bind _ _ _ (h.pure _ _) hr

/-- What `rScript` returns is in the same instance. -/
theorem rScript_bind {α : Type} (h : ClosedS Q) (C : Cfg) (k : Env → M α) (p : IPath)
    (hk : ∀ env : Env, env.path = p → Q p (k env)) :
    ∀ (ss : List Stmt) (env : Env), env.path = p → Q p (M.bind (rScript C env ss) k)
  | [], env, he => by simpa only [rScript, pure_eq, pure_bind] using hk env he
  | .letv e :: ss, env, he => by
    subst he
    unfold rScript
    simp only [bind_eq, pure_eq, bind_assoc]
    exact h.bind _ _ _ (closed_ev h.toClosedE env e) fun _ =>
      h.bind _ _ _ (h.alloc _ _) fun a => rScript_bind h C k _ hk ss (env.add a) rfl
  | .expr e :: ss, env, he => by
    subst he
    unfold rScript
    simp only [bind_eq, pure_eq, bind_assoc]
    exact h.bind _ _ _ (closed_ev h.toClosedE env e) fun _ => rScript_bind h C k _ hk ss env rfl
  | .setCtx c e :: ss, env, he => by
    subst he
    unfold rScript
    simp only [bind_eq, pure_eq, bind_assoc]
    exact h.bind _ _ _ (closed_ev h.toClosedE env e) fun _ =>
      h.bind _ _ _ (h.setCtx _ _ _) fun _ => rScript_bind h C k _ hk ss env rfl
  | .onDestroy e :: ss, env, he => by
    subst he
    unfold rScript
    simp only [bind_eq, pure_eq, bind_assoc]
    exact h.bind _ _ _ (h.register _ _ _) fun _ => rScript_bind h C k _ hk ss env rfl
  | .hydr c e :: ss, env, he => by
    subst he
    unfold rScript
    cases C.hydrErr with
    | some c =>
      simp only [raise_bind]
      exact h.raise _ _
    | none =>
      simp only [bind_eq, pure_eq, bind_assoc]
      exact h.bind _ _ _ (closed_ev h.toClosedE env e) fun _ =>
        h.bind _ _ _ (h.hydrPut _ _ _ _) fun _ => rScript_bind h C k _ hk ss env rfl

/-- What an instance does after its creation (sec-renderinstance). -/
def instBody (C : Cfg) (path : IPath) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)) (params : List Param) (script : List Stmt) (body : Frag)
    (id : Nat) : M (Out × List (String × Val)) := do
  let env ← rParams props binds { path := id :: path, inHead := inHead } params
  let env ← rScript C env script
  let o ← settle (id :: path) body (fun t => rFrag C { env with tid := t } [] 0 body) C.fuel
  let fs ← readFinals params env.vars
  pure (o, fs)

theorem rComp_eq (C : Cfg) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)) (params : List Param) (script : List Stmt) (body : Frag)
    (css : Option (Nat × String)) :
    rComp C path src inHead props binds (.mk params script body css) =
      withInst path src css (instBody C path inHead props binds params script body) := by
  unfold rComp; rfl

theorem closed_instBody (h : Closed Q) (C : Cfg) (path : IPath) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)) (params : List Param)
    (script : List Stmt) (body : Frag) (hb : ∀ env : Env, Q env.path (rFrag C env [] 0 body)) (id : Nat) :
    Q (id :: path) (instBody C path inHead props binds params script body id) := by
  unfold instBody
  simp only [bind_eq, pure_eq]
  refine rParams_bind h.toClosedS props binds _ _ (fun env he => ?_) params _ rfl
  refine rScript_bind h.toClosedS C _ _ (fun env he => ?_) script _ he
  refine h.bind _ _ _ (closed_settle h _ _ _ (fun t => ?_) _) fun o =>
    h.bind _ _ _ (h.finals _ _ _) fun _ => h.pure _ _
  rw [← he]
  exact hb { env with tid := t }

mutual
/-- The induction over a template, for a property that component elements have. -/
theorem closedT_rNode (C : Cfg) (h : ClosedT Q)
    (hc : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val)) (binds : List (String × Nat)),
      Q path (rComp C path src inHead props binds c)) : ∀ (n : Node) (env : Env) (q : Pos),
    Q env.path (rNode C env q n)
  | .text _, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.bind _ _ _ (closed_evAt h env _ _) fun _ => h.pure _ _
  | .lit _, env, q => by unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.pure _ _
  | .html _, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.bind _ _ _ (closed_evAt h env _ _) fun _ => h.pure _ _
  | .el _ as kids, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (closed_rAttrs h env _ as _ _) fun _ =>
      h.bind _ _ _ (closedT_rFrag C h hc kids env _ _) fun _ => h.pure _ _
  | .dyn _ as kids, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h env _ _) fun v => ?_
    split
    · exact h.bind _ _ _ (closed_rAttrs h env _ as _ _) fun _ =>
        h.bind _ _ _ (closedT_rFrag C h hc kids env _ _) fun _ => h.pure _ _
    · exact h.pure _ _
  | .ifc brs, env, q => by unfold rNode; (try simp only [bind_eq, pure_eq]); exact closedT_rBrs C h hc brs env q 0
  | .each _ body els, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h env _ _) fun v => ?_
    split
    · exact closedT_rFrag C h hc els env _ _
    · exact closed_rItems h _ _ (fun k x => h.bind _ _ _ (h.startPart _ _ _ _) fun t =>
        h.bind _ _ _ (h.alloc _ _) fun a => closedT_rFrag C h hc body { (env.add a) with tid := t } _ _) _ _
  | .key _ body, env, q => by unfold rNode; (try simp only [bind_eq, pure_eq]); exact closedT_rFrag C h hc body env _ _
  | .aw _ pend body, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h env _ _) fun v => ?_
    split
    · exact closedT_rFrag C h hc pend env _ _
    · exact h.bind _ _ _ (h.alloc _ _) fun a => closedT_rFrag C h hc body (env.add a) _ _
  | .render args body, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_rExprs h env _ args _) fun vs => h.bind _ _ _ (h.startPart _ _ _ _) fun t => ?_
    exact closed_allocs h.toClosedS _ _ (fun env' he => he ▸ closedT_rFrag C h hc body { env' with tid := t } _ _) vs env rfl
  | .comp args c, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_rArgs h env _ args _) fun ps => h.bind _ _ _ (hc c _ _ _ _ _) fun x => ?_
    exact h.bind _ _ _ (closed_writeBack h _ _ _) fun _ => h.pure _ _
  | .boundary body, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.guard _ _ _ (closedT_rFrag C h hc body env _ _) (fun g e => nomatch e)
  | .boundaryF body failed, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.guard _ _ _ (closedT_rFrag C h hc body env _ _) fun g hg v => ?_
    cases htf : C.tf with
    | none => simp [htf] at hg
    | some tf =>
      simp only [htf, Option.map_some, Option.some.injEq] at hg
      subst hg
      simp only
      split
      · exact h.raise _ _
      · exact h.bind _ _ _ (h.startPart _ _ _ _) fun t => h.bind _ _ _ (h.alloc _ _) fun a =>
          closedT_rFrag C h hc failed { (env.add a) with tid := t } _ _
  | .head f, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (h.mark _ 0 [] .undef).2.2 fun _ =>
      h.bind _ _ _ (closedT_rFrag C h hc f { env with inHead := true } _ _) fun o => h.bind _ _ _ (closed_endHead h _ _ o) fun _ => h.pure _ _
  | .title _, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.bind _ _ _ (closed_evAt h env _ _) fun _ => h.pure _ _

theorem closedT_rFrag (C : Cfg) (h : ClosedT Q)
    (hc : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val)) (binds : List (String × Nat)),
      Q path (rComp C path src inHead props binds c)) : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat),
    Q env.path (rFrag C env q i f)
  | .nil, _, _, _ => by unfold rFrag; (try simp only [bind_eq, pure_eq]); exact h.pure _ _
  | .cons n rest, env, q, i => by
    unfold rFrag; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (closedT_rNode C h hc n env _) fun _ =>
      h.bind _ _ _ (closedT_rFrag C h hc rest env q (i + 1)) fun _ => h.pure _ _
  | .const _ rest, env, q, i => by
    unfold rFrag; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (closed_evAt h env _ _) fun _ => h.bind _ _ _ (h.alloc _ _) fun a =>
      closedT_rFrag C h hc rest (env.add a) q (i + 1)

theorem closedT_rBrs (C : Cfg) (h : ClosedT Q)
    (hc : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val)) (binds : List (String × Nat)),
      Q path (rComp C path src inHead props binds c)) : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat),
    Q env.path (rBrs C env q j b)
  | .els f, env, q, j => by unfold rBrs; (try simp only [bind_eq, pure_eq]); exact closedT_rFrag C h hc f env _ _
  | .br _ f rest, env, q, j => by
    unfold rBrs; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h env _ _) fun v => ?_
    split
    · exact closedT_rFrag C h hc f env _ _
    · exact closedT_rBrs C h hc rest env q (j + 1)
end

mutual
/-- **The induction over templates.** -/
theorem closed_rNode (h : Closed Q) (C : Cfg) : ∀ (n : Node) (env : Env) (q : Pos),
    Q env.path (rNode C env q n)
  | .text _, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun _ => h.pure _ _
  | .lit _, env, q => by unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.pure _ _
  | .html _, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun _ => h.pure _ _
  | .el _ as kids, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (closed_rAttrs h.toClosedT env _ as _ _) fun _ =>
      h.bind _ _ _ (closed_rFrag h C kids env _ _) fun _ => h.pure _ _
  | .dyn _ as kids, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun v => ?_
    split
    · exact h.bind _ _ _ (closed_rAttrs h.toClosedT env _ as _ _) fun _ =>
        h.bind _ _ _ (closed_rFrag h C kids env _ _) fun _ => h.pure _ _
    · exact h.pure _ _
  | .ifc brs, env, q => by unfold rNode; (try simp only [bind_eq, pure_eq]); exact closed_rBrs h C brs env q 0
  | .each _ body els, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun v => ?_
    split
    · exact closed_rFrag h C els env _ _
    · exact closed_rItems h.toClosedT _ _ (fun k x => h.bind _ _ _ (h.startPart _ _ _ _) fun t =>
        h.bind _ _ _ (h.alloc _ _) fun a => closed_rFrag h C body { (env.add a) with tid := t } _ _) _ _
  | .key _ body, env, q => by unfold rNode; (try simp only [bind_eq, pure_eq]); exact closed_rFrag h C body env _ _
  | .aw _ pend body, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun v => ?_
    split
    · exact closed_rFrag h C pend env _ _
    · exact h.bind _ _ _ (h.alloc _ _) fun a => closed_rFrag h C body (env.add a) _ _
  | .render args body, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_rExprs h.toClosedT env _ args _) fun vs => h.bind _ _ _ (h.startPart _ _ _ _) fun t => ?_
    exact closed_allocs h.toClosedS _ _ (fun env' he => he ▸ closed_rFrag h C body { env' with tid := t } _ _) vs env rfl
  | .comp args c, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_rArgs h.toClosedT env _ args _) fun ps => h.bind _ _ _ (closed_rComp h C c _ _ _ _ _) fun x => ?_
    exact h.bind _ _ _ (closed_writeBack h.toClosedT _ _ _) fun _ => h.pure _ _
  | .boundary body, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.guard _ _ _ (closed_rFrag h C body env _ _) (fun g e => nomatch e)
  | .boundaryF body failed, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    refine h.guard _ _ _ (closed_rFrag h C body env _ _) fun g hg v => ?_
    cases htf : C.tf with
    | none => simp [htf] at hg
    | some tf =>
      simp only [htf, Option.map_some, Option.some.injEq] at hg
      subst hg
      simp only
      split
      · exact h.raise _ _
      · exact h.bind _ _ _ (h.startPart _ _ _ _) fun t => h.bind _ _ _ (h.alloc _ _) fun a =>
          closed_rFrag h C failed { (env.add a) with tid := t } _ _
  | .head f, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (h.mark _ 0 [] .undef).2.2 fun _ =>
      h.bind _ _ _ (closed_rFrag h C f { env with inHead := true } _ _) fun o => h.bind _ _ _ (closed_endHead h.toClosedT _ _ o) fun _ => h.pure _ _
  | .title _, env, q => by
    unfold rNode; (try simp only [bind_eq, pure_eq]); exact h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun _ => h.pure _ _

theorem closed_rFrag (h : Closed Q) (C : Cfg) : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat),
    Q env.path (rFrag C env q i f)
  | .nil, _, _, _ => by unfold rFrag; (try simp only [bind_eq, pure_eq]); exact h.pure _ _
  | .cons n rest, env, q, i => by
    unfold rFrag; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (closed_rNode h C n env _) fun _ =>
      h.bind _ _ _ (closed_rFrag h C rest env q (i + 1)) fun _ => h.pure _ _
  | .const _ rest, env, q, i => by
    unfold rFrag; (try simp only [bind_eq, pure_eq])
    exact h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun _ => h.bind _ _ _ (h.alloc _ _) fun a =>
      closed_rFrag h C rest (env.add a) q (i + 1)

theorem closed_rBrs (h : Closed Q) (C : Cfg) : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat),
    Q env.path (rBrs C env q j b)
  | .els f, env, q, j => by unfold rBrs; (try simp only [bind_eq, pure_eq]); exact closed_rFrag h C f env _ _
  | .br _ f rest, env, q, j => by
    unfold rBrs; (try simp only [bind_eq, pure_eq])
    refine h.bind _ _ _ (closed_evAt h.toClosedT env _ _) fun v => ?_
    split
    · exact closed_rFrag h C f env _ _
    · exact closed_rBrs h C rest env q (j + 1)

/-- **The induction over instances.** -/
theorem closed_rComp (h : Closed Q) (C : Cfg) : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)),
    Q path (rComp C path src inHead props binds c)
  | .mk params script body css, path, src, inHead, props, binds => by
    rw [rComp_eq]
    exact h.inst _ _ _ _ fun id => closed_instBody h C path inHead props binds params script body
      (fun env => closed_rFrag h C body env _ _) id
end
end

end SvelteSSR.Pkg18SsrHydration02
