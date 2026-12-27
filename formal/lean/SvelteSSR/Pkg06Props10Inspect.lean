/-
  Annex D.7 (SvelteSSR), package 06-props-10: `$inspect` during server rendering (inspect.server.with,
  inspect.production, sec-inspect-rune-server).
-/
import SvelteSSR.Pkg06Props10Back

namespace SvelteSSR.Pkg06Props10

/-! ## Development mode -/

/-- New variables with the values `vs`: the state and the scope afterwards. -/
theorem allocs_ok : ∀ (vs : List Val) (env : Env) (s : St), ∃ env' s', allocs env vs s = (.ok env', s') ∧
    s'.cells = s.cells ++ vs ∧ s'.heap = s.heap ∧ s'.trace = s.trace ++ vs.map .alloc ∧
    env'.vars = env.vars ++ List.range' s.cells.length vs.length ∧ env'.path = env.path ∧ env'.dev = env.dev
  | [], env, s => ⟨env, s, by unfold allocs; exact pure_apply _ _, by simp, rfl, by simp, by simp, rfl, rfl⟩
  | v :: vs, env, s => by
    obtain ⟨env', s', h, h1, h2, h3, h4, h5, h6⟩ := allocs_ok vs (env.add s.cells.length) (s.push v)
    refine ⟨env', s', ?_, by rw [h1]; simp [St.push], h2, by rw [h3]; simp [St.push], ?_, h5, h6⟩
    · unfold allocs; simp only [bind_eq]; rw [alloc_bind]; exact h
    · rw [h4]; simp [St.push, Env.add, List.range'_succ]

/-- The inspected expressions are evaluated in order, once each. -/
inductive Values (env : Env) : Exprs → St → List Val → St → Prop
  | nil (s : St) : Values env .nil s [] s
  | cons {e : Expr} {es : Exprs} {s s1 s2 : St} {v : Val} {vs : List Val} (h : ev env e s = (.ok v, s1)) (r : Values env es s1 vs s2) :
      Values env (.cons e es) s (v :: vs) s2

theorem evs_ok {env : Env} : ∀ (es : Exprs) {s s' : St} {vs : List Val}, evs env es s = (.ok vs, s') → Values env es s vs s'
  | .nil, s, s', vs, h => by unfold evs at h; rw [pure_eq, pure_apply] at h; cases h; exact .nil _
  | .cons e es, s, s', vs, h => by
    unfold evs at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨vs', s2, h2, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    exact .cons h1 (evs_ok es h2)

/-- The state with one more event. -/
def St.log (s : St) (e : Ev) : St := { s with trace := s.trace ++ [e] }

/-- **inspect.server.with, the `.with` form in development mode**: the evaluation of
    `$inspect(...es).with(cb)` that completes is, in this order: the evaluation of the callback expression
    `pre`; the evaluation of the inspected expressions, in source order; and one call of the callback, with
    `"init"` and then exactly the values of the expressions. The function body runs in a scope whose new
    variables, after those of `env`, are these arguments. Nothing follows the call, and the value of the
    expression is `undefined`. -/
theorem with_dev {env : Env} (hd : env.dev = true) {es : Exprs} {pre body : Expr} {s s' : St} {r : Val}
    (h : ev env (.inspectW es pre body) s = (.ok r, s')) :
    r = .undef ∧ ∃ f s1 vs s2 env3 s3 w, ev env pre (s.log (.cbExpr env.path)) = (.ok f, s1) ∧
      Values env es (s1.log (.thunk env.path)) vs s2 ∧
      env3.vars = env.vars ++ List.range' s2.cells.length (vs.length + 1) ∧
      s3.cells = s2.cells ++ .str "init" :: vs ∧ s3.heap = s2.heap ∧
      s3.trace = s2.trace ++ .call env.path (.str "init" :: vs) :: (.str "init" :: vs).map .alloc ∧
      ev env3 body s3 = (.ok w, s') := by
  unfold ev at h
  rw [ite_eq_left hd] at h
  simp only [bind_eq, pure_eq] at h
  rw [emit_bind] at h
  obtain ⟨f, s1, h1, h⟩ := bind_ok_inv h
  rw [emit_bind] at h
  obtain ⟨vs, s2, h2, h⟩ := bind_ok_inv h
  rw [emit_bind] at h
  obtain ⟨env3, s3, h3, h⟩ := bind_ok_inv h
  obtain ⟨w, s4, h4, h⟩ := bind_ok_inv h
  rw [pure_apply] at h; cases h
  obtain ⟨env', sx, k, k1, k2, k3, k4, _⟩ := allocs_ok (.str "init" :: vs) env (s2.log (.call env.path (.str "init" :: vs)))
  have e := h3.symm.trans k
  simp only [Prod.mk.injEq, Except.ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, f, s1, vs, s2, env3, s3, w, h1, evs_ok es h2, k4, k1, k2, by rw [k3]; simp [St.log], h4⟩

/-- **The callback gets the values themselves, not copies** (inspect.server.with): the parameter after
    `"init"` with the position `i` is the `i`-th value, for an object the reference to the same object, and an
    assignment by the callback to a property of it changes that object, which the rest of the render sees. -/
theorem with_not_copied {env env3 : Env} {s2 s3 : St} {vs : List Val} {i a : Nat} (hv : env3.vars = env.vars ++ List.range' s2.cells.length (vs.length + 1))
    (hc : s3.cells = s2.cells ++ .str "init" :: vs) (hh : s3.heap = s2.heap) (hi : vs[i]? = some (.ref a)) (ha : a < s2.heap.length)
    (k : String) (w : Val) :
    ev env3 (.var (env.vars.length + 1 + i)) s3 = (.ok (.ref a), s3) ∧
    ∃ s4, ev env3 (.put (.var (env.vars.length + 1 + i)) k (.lit w)) s3 = (.ok w, s4) ∧ s4.heap[a]? = some (((s2.heap[a]?).getD []).put k w) := by
  have hl : i < vs.length := (List.getElem?_eq_some_iff.mp hi).1
  have h1 : ev env3 (.var (env.vars.length + 1 + i)) s3 = (.ok (.ref a), s3) := by
    unfold ev readCell
    have e1 : env3.vars[env.vars.length + 1 + i]? = some (s2.cells.length + (1 + i)) := by
      rw [hv, List.getElem?_append_right (by omega), show env.vars.length + 1 + i - env.vars.length = 1 + i by omega,
        List.getElem?_range' (by omega)]
      simp
    have e2 : s3.cells[s2.cells.length + (1 + i)]? = some (.ref a) := by
      rw [hc, List.getElem?_append_right (by omega), show s2.cells.length + (1 + i) - s2.cells.length = i + 1 by omega]
      simpa using hi
    rw [e1]; simp [e2]
  refine ⟨h1, { s3 with heap := s3.heap.set a (((s3.heap[a]?).getD []).put k w) }, ?_, ?_⟩
  · unfold ev
    simp only [bind_eq, pure_eq]
    rw [bind_ok h1, bind_ok (by unfold ev; exact pure_apply _ _), bind_ok (m := putProp (.ref a) k w) rfl, pure_apply]
  · dsimp only
    rw [hh, List.getElem?_set_self ha]

/-- **inspect.server.with, the plain form in development mode**: the inspected expressions are evaluated, in
    source order, and their values are written to the console once. -/
theorem plain_dev {env : Env} (hd : env.dev = true) {es : Exprs} {s s' : St} {r : Val} (h : ev env (.inspect es) s = (.ok r, s')) :
    r = .undef ∧ ∃ vs s1, Values env es (s.log (.thunk env.path)) vs s1 ∧ s' = s1.log (.out env.path vs) := by
  unfold ev at h
  rw [ite_eq_left hd] at h
  simp only [bind_eq, pure_eq] at h
  rw [emit_bind] at h
  obtain ⟨vs, s1, h1, h⟩ := bind_ok_inv h
  rw [emit_bind, pure_apply] at h; cases h
  exact ⟨rfl, vs, s1, evs_ok es h1, rfl⟩

/-! ## Production mode -/

/-- In production mode neither form evaluates anything: the state does not change (inspect.server.with,
    inspect.production). -/
theorem inspect_prod {env : Env} (hd : env.dev = false) (es : Exprs) (pre body : Expr) (s : St) :
    ev env (.inspect es) s = (.ok .undef, s) ∧ ev env (.inspectW es pre body) s = (.ok .undef, s) := by
  constructor <;> (unfold ev; rw [hd]; exact pure_apply _ _)

mutual
/-- The expression with `undefined` in the place of every `$inspect` (inspect.production). -/
def Expr.strip : Expr → Expr
  | .lit v => .lit v
  | .var i => .var i
  | .set i e => .set i e.strip
  | .get e k => .get e.strip k
  | .put e k v => .put e.strip k v.strip
  | .new => .new
  | .ext e k v => .ext e.strip k v.strip
  | .keys e => .keys e.strip
  | .typeof e => .typeof e.strip
  | .same a b => .same a.strip b.strip
  | .log l e => .log l e.strip
  | .seq a b => .seq a.strip b.strip
  | .cat a b => .cat a.strip b.strip
  | .fail l => .fail l
  | .inspect _ => .lit .undef
  | .inspectW _ _ _ => .lit .undef
end

/-- `Expr.strip` for the expressions of the other parts of a component. -/
def Param.strip (d : Param) : Param := { d with fallback := d.fallback.map Expr.strip }
@[inherit_doc Param.strip] def Decl.strip : Decl → Decl
  | .none => .none
  | .pattern ps rest => .pattern (ps.map Param.strip) rest
  | .ident => .ident
@[inherit_doc Param.strip] def Bnd.strip : Bnd → Bnd
  | .var i => .var i
  | .mem e k => .mem e.strip k
  | .fn g b => .fn g.strip b.strip
@[inherit_doc Param.strip] def Arg.strip : Arg → Arg
  | .prop n e => .prop n e.strip
  | .spread e => .spread e.strip
  | .bind n b => .bind n b.strip
@[inherit_doc Param.strip] def Stmt.strip : Stmt → Stmt
  | .letv e => .letv e.strip
  | .expr e => .expr e.strip

mutual
/-- The template, with its child components, without `$inspect`. -/
def Node.strip : Node → Node
  | .text e => .text e.strip
  | .el tag kids => .el tag kids.strip
  | .ifc e a b => .ifc e.strip a.strip b.strip
  | .comp args content c => .comp (args.map Arg.strip) content c.strip
/-- `Node.strip` of each node. -/
def Frag.strip : Frag → Frag
  | .nil => .nil
  | .cons n rest => .cons n.strip rest.strip
/-- The component without `$inspect`. -/
def Comp.strip : Comp → Comp
  | .mk usesId decl script body => .mk usesId decl.strip (script.map Stmt.strip) body.strip
end

theorem ev_strip {env : Env} (hd : env.dev = false) : ∀ (e : Expr), ev env e.strip = ev env e
  | .lit v => rfl
  | .var i => rfl
  | .set i e => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e]
  | .get e k => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e]
  | .put e k w => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e, ev_strip hd w]
  | .new => rfl
  | .ext e k w => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e, ev_strip hd w]
  | .keys e => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e]
  | .typeof e => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e]
  | .same a b => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd a, ev_strip hd b]
  | .log l e => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd e]
  | .seq a b => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd a, ev_strip hd b]
  | .cat a b => by simp only [Expr.strip]; unfold ev; rw [ev_strip hd a, ev_strip hd b]
  | .fail l => rfl
  | .inspect es => by simp only [Expr.strip]; unfold ev; rw [hd]; rfl
  | .inspectW es pre body => by simp only [Expr.strip]; unfold ev; rw [hd]; rfl

/-- `Expr.strip` for the accessors of a props object. -/
def Slot.strip : Slot → Slot
  | .val v => .val v
  | .acc env b => .acc env b.strip

/-- `Slot.strip` of each definition. -/
def stripP (P : PObj) : PObj := P.map fun f => (f.1, f.2.strip)

/-- The scopes of the accessors are those of production mode. -/
def ProdP (P : PObj) : Prop := ∀ k env b, (k, .acc env b) ∈ P → env.dev = false

theorem lookup_map {α β : Type} (f : α → β) (k : String) : ∀ (l : List (String × α)), (l.map fun x => (x.1, f x.2)).lookup k = (l.lookup k).map f
  | [] => rfl
  | (j, x) :: l => by
    simp only [List.map_cons, List.lookup]
    cases k == j
    · exact lookup_map f k l
    · rfl

theorem slotOf_strip (P : PObj) (k : String) : slotOf (stripP P) k = (slotOf P k).map Slot.strip := by
  unfold slotOf stripP
  rw [← List.map_reverse]; exact lookup_map Slot.strip k _

theorem getB_strip {env : Env} (hd : env.dev = false) (b : Bnd) : getB env b.strip = getB env b := by
  cases b with
  | var i => rfl
  | mem e k => exact ev_strip hd (.get e k)
  | fn g b => exact ev_strip hd g

theorem setB_strip {env : Env} (hd : env.dev = false) (b : Bnd) (v : Val) : setB env b.strip v = setB env b v := by
  cases b with
  | var i => rfl
  | mem e k => simp only [Bnd.strip]; unfold setB; simp only [ev_strip hd e]
  | fn g b =>
    simp only [Bnd.strip]; unfold setB
    simp only [ev_strip (env := env.add _) hd b]

theorem pget_strip {P : PObj} (hP : ProdP P) (k : String) : pget (stripP P) k = pget P k := by
  unfold pget
  rw [slotOf_strip]
  cases hs : slotOf P k with
  | none => rfl
  | some x =>
    cases x with
    | val v => rfl
    | acc env b => exact getB_strip (hP k env b (slotOf_mem hs)) b

/-- Sequences whose second parts agree on the results of the first. -/
theorem bind_congr {α β : Type} {m : M α} {f g : α → M β} (h : ∀ s a s', m s = (.ok a, s') → f a = g a) : M.bind m f = M.bind m g := by
  funext s
  rw [bind_apply, bind_apply]
  rcases hm : m s with ⟨e | a, s1⟩
  · rfl
  · dsimp only; rw [h s a s1 hm]

theorem rParams_strip {P : PObj} (hP : ProdP P) : ∀ (ds : List Param) (env : Env) (i : Nat), env.dev = false →
    rParams (stripP P) env i (ds.map Param.strip) = rParams P env i ds
  | [], _, _, _ => rfl
  | d :: ds, env, i, hd => by
    simp only [List.map_cons]
    unfold rParams
    have hn : d.strip.name = d.name := rfl
    have hf : ∀ v, orFallback env i v d.strip.fallback = orFallback env i v d.fallback := by
      intro v
      unfold orFallback Param.strip
      cases d.fallback with
      | none => rfl
      | some e => simp only [Option.map, ev_strip hd e]
    simp only [hn, pget_strip hP, hf, rParams_strip hP ds _ _ (show (env.add _).dev = false from hd)]

theorem rGets_strip {P : PObj} (hP : ProdP P) (p : IPath) : ∀ (ks : List String), rGets p (stripP P) ks = rGets p P ks
  | [] => rfl
  | k :: ks => by unfold rGets; simp only [pget_strip hP, rGets_strip hP p ks]

theorem rRest_strip {P : PObj} (hP : ProdP P) (env : Env) (hidden : List String) : rRest env (stripP P) hidden = rRest env P hidden := by
  have : restKeys (stripP P) hidden = restKeys P hidden := by
    unfold restKeys pkeys stripP; rw [List.map_map]; rfl
  unfold rRest
  rw [this, rGets_strip hP]

theorem names_strip (ps : List Param) : (ps.map Param.strip).map Param.name = ps.map Param.name := by
  rw [List.map_map]; rfl

theorem rDecl_strip (C : Cfg) {P : PObj} (hP : ProdP P) {env : Env} (hd : env.dev = false) (d : Decl) :
    rDecl C (stripP P) env d.strip = rDecl C P env d := by
  cases d with
  | none => rfl
  | pattern ps rest => simp only [Decl.strip]; unfold rDecl; simp only [rParams_strip hP ps env 0 hd, names_strip, rRest_strip hP]
  | ident => simp only [Decl.strip]; unfold rDecl; rw [rRest_strip hP]

theorem finals_strip : ∀ (ps : List Param) (ls : List Nat) (s : St), finals (ps.map Param.strip) ls s = finals ps ls s
  | [], _, _ => rfl
  | d :: ds, [], _ => rfl
  | d :: ds, a :: as, s => by rw [List.map_cons, finals_cons, finals_cons, finals_strip ds as s]; rfl

theorem readFinals_strip (d : Decl) (ls : List Nat) : readFinals d.strip ls = readFinals d ls := by
  cases d with
  | pattern ps rest => funext s; simp only [Decl.strip, readFinals, finals_strip]
  | _ => rfl

theorem rScript_strip : ∀ (ss : List Stmt) (env : Env), env.dev = false → rScript env (ss.map Stmt.strip) = rScript env ss
  | [], _, _ => rfl
  | .letv e :: ss, env, hd => by
    simp only [List.map_cons, Stmt.strip]
    unfold rScript
    simp only [ev_strip hd e, rScript_strip ss _ (show (env.add _).dev = false from hd)]
  | .expr e :: ss, env, hd => by
    simp only [List.map_cons, Stmt.strip]
    unfold rScript
    simp only [ev_strip hd e, rScript_strip ss env hd]

theorem writeBack_strip (C : Cfg) (p : IPath) {P : PObj} (hP : ProdP P) : ∀ (fs : List (String × Val)), writeBack C p (stripP P) fs = writeBack C p P fs
  | [] => rfl
  | (k, v) :: fs => by
    unfold writeBack
    have : writeBack1 C p (stripP P) k v = writeBack1 C p P k v := by
      unfold writeBack1
      rw [slotOf_strip]
      cases hs : slotOf P k with
      | none => rfl
      | some x =>
        cases x with
        | val v => rfl
        | acc env b =>
          have hd := hP k env b (slotOf_mem hs)
          have ha : C.again b.strip = C.again b := by cases b <;> rfl
          simp only [Option.map, Slot.strip, getB_strip hd, setB_strip hd, ha]
    rw [this, writeBack_strip C p hP fs]

theorem rArgs_strip {env : Env} (hd : env.dev = false) : ∀ (as : List Arg), rArgs env (as.map Arg.strip) = rArgs env as
  | [] => rfl
  | .prop n e :: as => by simp only [List.map_cons, Arg.strip]; unfold rArgs; rw [ev_strip hd e, rArgs_strip hd as]
  | .spread e :: as => by simp only [List.map_cons, Arg.strip]; unfold rArgs; rw [ev_strip hd e, rArgs_strip hd as]
  | .bind n b :: as => by simp only [List.map_cons, Arg.strip]; unfold rArgs; exact rArgs_strip hd as

theorem bindSlots_strip (env : Env) : ∀ (as : List Arg), bindSlots env (as.map Arg.strip) = stripP (bindSlots env as)
  | [] => rfl
  | .prop n e :: as => bindSlots_strip env as
  | .spread e :: as => bindSlots_strip env as
  | .bind n b :: as => by
    simp only [List.map_cons, Arg.strip, bindSlots, bindSlots_strip env as]; rfl

theorem propsOf_strip (C : Cfg) (env : Env) (args : List Arg) (content : Bool) {r : PObj} (hr : ∀ x ∈ r, ∃ v, x.2 = Slot.val v) :
    propsOf C env (args.map Arg.strip) content r = stripP (propsOf C env args content r) := by
  have h1 : stripP r = r := by
    unfold stripP
    conv => rhs; rw [← List.map_id r]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨v, hv⟩ := hr x hx
    obtain ⟨k, y⟩ := x
    dsimp only at hv; subst hv; rfl
  have h2 : ∀ ks : List String, stripP (ks.map fun k => (k, Slot.val .fn)) = ks.map fun k => (k, Slot.val .fn) := by
    intro ks; unfold stripP; rw [List.map_map]; rfl
  unfold propsOf
  rw [bindSlots_strip]
  have h3 : ∀ a b : PObj, stripP (a ++ b) = stripP a ++ stripP b := fun _ _ => List.map_append
  rw [h3, h3, h3, h1, h2]
  cases content <;> rfl

theorem ext_dev {b0 : Nat} {env env' : Env} (h : Env.Ext b0 env env') (hd : env.dev = false) : env'.dev = false := h.dev.trans hd

mutual
theorem rNode_strip {C : Cfg} (hC : C.dev = false) : ∀ (n : Node) (env : Env), env.dev = false → rNode C env n.strip = rNode C env n
  | .text e, env, hd => by simp only [Node.strip]; unfold rNode; rw [ev_strip hd e]
  | .el tag kids, env, hd => by simp only [Node.strip]; unfold rNode; rw [rFrag_strip hC kids env hd]
  | .ifc e a b, env, hd => by
    simp only [Node.strip]; unfold rNode; rw [ev_strip hd e, rFrag_strip hC a env hd, rFrag_strip hC b env hd]
  | .comp args content c, env, hd => by
    simp only [Node.strip]
    unfold rNode
    rw [rArgs_strip hd args]
    simp only [bind_eq, pure_eq]
    refine bind_congr fun s r s' h => ?_
    obtain ⟨_, _, hr⟩ := (runs_rArgs (pre := C.pre) (p := []) (code_any 0 env) args).at (Nat.zero_le _) h
    have hP : ProdP (propsOf C env args content r) := by
      intro k env' b hm
      obtain ⟨rfl, _⟩ := propsOf_acc (hr _ rfl) hm; exact hd
    rw [propsOf_strip C env args content (hr _ rfl), rComp_strip hC c env.path _ hP]
    simp only [writeBack_strip C env.path hP]
theorem rFrag_strip {C : Cfg} (hC : C.dev = false) : ∀ (f : Frag) (env : Env), env.dev = false → rFrag C env f.strip = rFrag C env f
  | .nil, _, _ => rfl
  | .cons n rest, env, hd => by
    simp only [Frag.strip]; unfold rFrag; rw [rNode_strip hC n env hd, rFrag_strip hC rest env hd]
theorem rComp_strip {C : Cfg} (hC : C.dev = false) : ∀ (c : Comp) (path : IPath) (P : PObj), ProdP P → rComp C path (stripP P) c.strip = rComp C path P c
  | .mk usesId decl script body, path, P, hP => by
    simp only [Comp.strip]
    unfold rComp
    congr 1
    funext n
    simp only [bind_eq, pure_eq]
    refine bind_congr fun s x s' h => ?_
    obtain ⟨_, _, q0⟩ := (runs_rId (p := n :: path) C (code_any 0 { path := n :: path, dev := C.dev }) usesId).at (Nat.zero_le _) h
    have d0 := ext_dev (q0 _ rfl) hC
    rw [rDecl_strip C hP d0]
    refine bind_congr fun s y s' h => ?_
    obtain ⟨_, _, q1⟩ := (runs_rDecl (pre := C.pre) (p := []) C (slots_any 0 P) (code_any 0 _) decl).at (Nat.zero_le _) h
    have d1 := ext_dev (q1 _ rfl) d0
    rw [rScript_strip script _ d1]
    refine bind_congr fun s env2 s' h => ?_
    obtain ⟨_, _, q2⟩ := (runs_rScript (pre := C.pre) (p := []) script _ (code_any 0 _)).at (Nat.zero_le _) h
    rw [rFrag_strip hC body env2 (ext_dev (q2 _ rfl) d1), readFinals_strip]
end

/-- **inspect.server.with, production mode** (inspect.production): a server render of any tree of components
    is that of the tree in which `undefined` stands in the place of every `$inspect(...)` and
    `$inspect(...).with(...)`, wherever it is: in scripts, templates, fallbacks, attributes and binding
    expressions. Everything is equal: the result or the exception, the variables, the objects and the
    trace. So nothing of an `$inspect` is evaluated: neither the inspected expressions, nor the callback
    expression, nor the callback. -/
theorem production {C : Cfg} (hC : C.dev = false) (props : List (String × Val)) (c : Comp) : render C props c.strip = render C props c := by
  have hP : ∀ P : PObj, (∀ x ∈ P, ∃ v, x.2 = Slot.val v) → rComp C [] P c.strip = rComp C [] P c := by
    intro P hv
    have hp : ProdP P := by intro k env b hm; obtain ⟨v, h⟩ := hv _ hm; cases h
    have e : stripP P = P := by
      unfold stripP
      conv => rhs; rw [← List.map_id P]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨v, h⟩ := hv x hx
      obtain ⟨k, y⟩ := x
      dsimp only at h; subst h; rfl
    have := rComp_strip hC c [] P hp
    rwa [e] at this
  unfold render
  rw [hP]
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> exact ⟨_, rfl⟩

end SvelteSSR.Pkg06Props10
