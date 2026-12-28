/-
  Annex D.7 (SvelteSSR), work package 00-front-19: more of the template language on the machine for whole
  components (conformance.runtime.client, conformance.profile.hydration).

  `Sx` is the template language of package 00-front-11 with `{#key}`, `<svelte:element>`, `{@const}`, `{#snippet}`
  and `{@render}` (also a snippet that is passed to a component, as the content of a component is),
  `<svelte:boundary>` without errors, attachments and actions, `{@html}`, attributes with spreads and `class:` and
  `style:` directives, handlers of any event, and snippets that render themselves. `Sx.lower` translates it to the templates `Tm` of the
  machine, as a compiler does; the command runs the machine on the result.

  What a template means is said without the translation. `Alg` is a meaning for the constructs, and `Sx.sem A`
  the meaning of a template that follows from it; `semA` is the meaning that the specification of a run uses: the
  DOM for the current sources, the effects in tree order, the instances, the handlers of each element, and what a
  flush creates, destroys and runs again. `lower_ok`: for every `Alg` the translation keeps the meaning.

  Variables are numbers, as in `Exp`: the scope of a place holds everything that is declared around it, also what
  the source text cannot name there (the variables of the parent of a component, the key of a `{#key}` block), so
  that a snippet finds the variables of the place where it is declared wherever it is rendered.
-/
import SvelteSSR.Pkg00Front11Client
import SvelteSSR.Pkg00Front23Attr

namespace SvelteSSR.Pkg00Front19

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The language -/

/-- An attachment (`{@attach fn}`), or with `use` an action (`use:a`) whose result has no `update`. Its function
    logs `l` with the text of the document, does `fn`, and with `td` returns a cleanup function (for an action:
    `destroy`) that logs `l`. The reads of an action are untracked (use.untracked), those of an attachment make it
    run again (attach.tracking). -/
structure Hook where
  use : Bool
  l : Nat
  fn : List Act
  td : Bool
deriving Repr, Inhabited

/-- A template node.
    * `el`, `text`, `ifb`, `each`, `comp`: as in `Tm`; an element also has attachments and actions, and what a start tag can
      have as attributes (`AttrX`); `<svelte:head>`, `<svelte:window>`, `<svelte:document>` and `<svelte:body>` are elements
      with the names `headTag` and `globalTags`;
    * `html`: `{@html e}` in a fragment of a namespace;
    * `dyn`: `<svelte:element this={e}>` with its static namespace; its content has one more variable, the key of the element;
    * `key`: `{#key e}`; its content has one more variable, the key;
    * `const`: `{@const x = e}` with the fragment that it is in, which has the variable `x`;
    * `snippet`: `{#snippet s(x1, ..., xn)}` with its body, and the fragment that it is declared in;
    * `srec`: `snippet` for a snippet whose body can render it; it is the last snippet of the scope of its body;
    * `render`: `{@render s(args)}` for the snippet number `i` of the scope;
    * `boundary`: `<svelte:boundary>` whose content throws no error. -/
inductive Sx where
  | text (e : Exp)
  | html (ns : Ns) (e : Exp)
  | el (tag : EName) (attrs : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (kids : List Sx)
  | dyn (ns : Ns) (this : Exp) (attrs : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (kids : List Sx)
  | ifb (c : Exp) (a b : List Sx)
  | each (keyed : Bool) (e : Exp) (body : List Sx)
  | key (e : Exp) (body : List Sx)
  | const (e : Exp) (rest : List Sx)
  | snippet (n : Nat) (body : List Sx) (rest : List Sx)
  | srec (n : Nat) (body : List Sx) (rest : List Sx)
  | render (i : Nat) (args : List Exp)
  | boundary (kids : List Sx)
  | comp (props : List (Exp × Bool)) (script : List Stmt) (body : List Sx)
deriving Repr, Inhabited

/-- A component as it is given to `mount`, `render` and `hydrate`. `fuel`: how deep a snippet can render itself; a component that
    goes deeper has the effect `deepStmt` there, and `fuel_enough` (package 00-front-23) says that `fuel` does not matter
    without it. -/
structure AppX where
  props : List Val
  script : List Stmt
  body : List Sx
  fuel : Nat := 0
deriving Repr, Inhabited

/-! ## The translation -/

/-- The effect of an attachment or an action, as a statement of a script. -/
def Hook.stmt (h : Hook) : Stmt := .eff (if h.use then .mount else .user) h.l h.fn h.td

/-- The props that hand on the first `m` variables of a scope unchanged. -/
def pass (m : Nat) : List (Exp × Bool) := (List.range m).map fun i => (.var i, true)

/-- The arguments of a render tag for a snippet with `n` parameters: a missing one is undefined. -/
def argsOf (n : Nat) (args : List Exp) : List (Exp × Bool) :=
  (List.range n).map fun j => (args[j]?.getD (.lit .undef), false)

/-- The number of variables that a script declares. -/
def decls : List Stmt → Nat
  | [] => 0
  | .state _ :: ss | .derived _ :: ss => decls ss + 1
  | _ :: ss => decls ss

/-- `n` times `f`. -/
def iter {α : Type} (z : α) (f : α → α) : Nat → α
  | 0 => z
  | n + 1 => f (iter z f n)

/-- The label of `deepStmt`. -/
def deepLabel : Nat := 4294967295

/-- What stands for the content of a snippet that rendered itself more often than the fuel allows. -/
def deepStmt : Stmt := .eff .pre deepLabel [] false

mutual
/-- A template node as one of the machine, in a scope with `m` variables. `sn` are the snippets of the scope: the
    node that renders each, for given arguments. -/
def Sx.lower (fuel : Nat) (m : Nat) (sn : List (List Exp → Tm)) : Sx → Tm
  | .text e => .text e
  | .el tag as click hooks kids =>
    let x : Tm := .el (.lit tag) (cook false as) click (lowerL fuel m sn kids)
    if hooks.isEmpty then x else .comp (pass m) (hooks.map Hook.stmt) [x]
  | .html ns e => .text (.un (.html ns) e)
  | .dyn ns e as click hooks kids =>
    .each true (.un .elem e)
      [.comp (pass (m + 1)) (hooks.map Hook.stmt) [], .el (.item ns) (cook true as) click (lowerL fuel (m + 1) sn kids)]
  | .ifb c a b => .ifb c (lowerL fuel m sn a) (lowerL fuel m sn b)
  | .each keyed e body => .each keyed e (lowerL fuel (m + 1) sn body)
  | .key e body => .each true (.un .key e) (lowerL fuel (m + 1) sn body)
  | .const e rest => .comp (pass m) [.derived e] (lowerL fuel (m + 1) sn rest)
  | .snippet n body rest =>
    .comp (pass m) [] (lowerL fuel m (sn ++ [fun (args : List Exp) => Tm.comp (pass m ++ argsOf n args) [] (lowerL fuel (m + n) sn body)]) rest)
  | .srec n body rest =>
    .comp (pass m) [] (lowerL fuel m (sn ++ [iter (fun _ => Tm.comp (pass m) [deepStmt] [])
      (fun g (args : List Exp) => Tm.comp (pass m ++ argsOf n args) [] (lowerL fuel (m + n) (sn ++ [g]) body)) fuel]) rest)
  | .render i args => match sn[i]? with
    | some f => f args
    | none => .comp (pass m) [] []
  | .boundary kids => .comp (pass m) [] (lowerL fuel m sn kids)
  | .comp props script body => .comp (pass m ++ props) script (lowerL fuel (m + props.length + decls script) sn body)

/-- `lower` of a fragment. -/
def lowerL (fuel : Nat) (m : Nat) (sn : List (List Exp → Tm)) : List Sx → List Tm
  | [] => []
  | t :: ts => t.lower fuel m sn :: lowerL fuel m sn ts
end

/-- The component for the machine. -/
def AppX.lower (p : AppX) : App := ⟨p.props, p.script, lowerL p.fuel (p.props.length + decls p.script) [] p.body⟩

/-! ## Meanings -/

/-- A meaning for the constructs of the machine. The scopes are applied already; `each` gets the meaning of an
    item for each key, and `comp` the place, the scope of the props and the script of the instance. -/
structure Alg (R : Type) where
  nil : R
  cons : R → R → R
  text : CE → R
  el : EName → List (String × CE) → List (Hnd (List CAct)) → R → R
  ifb : CE → R → R → R
  each : Bool → CE → (Nat → R) → R
  comp : Path → Env → List Stmt → R → R

variable {R : Type}

/-- The attributes in a scope. -/
def closeAttrs (env : Env) (as : List (String × Exp)) : List (String × CE) := as.map fun a => (a.1, a.2.close env)

mutual
/-- The meaning of a template node of the machine. -/
def Alg.tm (A : Alg R) : Tm → Path → Env → R
  | .text e, _, env => A.text (e.close env)
  | .el tag as click kids, L, env => A.el (tag.name env) (closeAttrs env as) (closeOn env click) (A.tms kids L 0 env)
  | .ifb c a b, L, env => A.ifb (c.close env) (A.tms a (L ++ [0]) 0 env) (A.tms b (L ++ [1]) 0 env)
  | .each keyed c body, L, env =>
    A.each keyed (c.close env) fun k => A.tms body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
  | .comp props script body, L, env =>
    A.comp L (propEnv env props) script (A.tms body L 0 (scriptEnv L (propEnv env props) script))

/-- `Alg.tm` of a fragment. -/
def Alg.tms (A : Alg R) : List Tm → Path → Nat → Env → R
  | [], _, _, _ => A.nil
  | t :: ts, L, i, env => A.cons (A.tm t (L ++ [i]) env) (A.tms ts L (i + 1) env)
end

/-- The parameters of a snippet: each reads the expression of the render tag (snippet.params.reactive). -/
def paramEnv (n : Nat) (args : List CE) : Env := (List.range n).map fun j => .prop (args[j]?.getD (.lit .undef))

/-- The variable of a block with one content at a time: its key. -/
def keyVar (k : Nat) : CE := .lit (.num k)

/-- The effects of attachments and actions, as an instance without a template. -/
def hookScript (hooks : List Hook) : List Stmt := hooks.map Hook.stmt

mutual
/-- **The meaning of a template node**, for a meaning `A` of the constructs. `sn` are the snippets of the scope:
    what each means for given arguments at a given place.
    * `{#key}` and `<svelte:element>` have at most one content, which belongs to the value of the expression;
    * `{@const}` is a derived of the block (const.derived);
    * a snippet is its body in the scope of the place where it is declared, with its parameters
      (snippet.scope.closure);
    * the last snippet that the body of a snippet can render may be the snippet itself, `fuel` times (snippet.scope.recursion);
    * the attachments of an element come after its content, those of a `<svelte:element>` before it
      (use.order.tree, use.order.svelte-element). -/
def Sx.sem (fuel : Nat) (A : Alg R) : Sx → Path → Env → List (List CE → Path → R) → R
  | .text e, _, env, _ => A.text (e.close env)
  | .el tag as click hooks kids, L, env, sn =>
    if hooks.isEmpty then A.el tag (closeAttrs env (cook false as)) (closeOn env click) (semL fuel A kids L 0 env sn)
    else A.comp L env (hookScript hooks)
      (A.cons (A.el tag (closeAttrs env (cook false as)) (closeOn env click) (semL fuel A kids (L ++ [0]) 0 env sn)) A.nil)
  | .html ns e, _, env, _ => A.text (.un (.html ns) (e.close env))
  | .dyn ns e as click hooks kids, L, env, sn =>
    A.each true (.un .elem (e.close env)) fun k =>
      let env' := env ++ [keyVar k]
      A.cons (A.comp (L ++ [k] ++ [0]) env' (hookScript hooks) A.nil)
        (A.cons (A.el (dynName ns (Val.ofCode k).text) (closeAttrs env' (cook true as)) (closeOn env' click)
          (semL fuel A kids (L ++ [k] ++ [1]) 0 env' sn)) A.nil)
  | .ifb c a b, L, env, sn => A.ifb (c.close env) (semL fuel A a (L ++ [0]) 0 env sn) (semL fuel A b (L ++ [1]) 0 env sn)
  | .each keyed c body, L, env, sn =>
    A.each keyed (c.close env) fun k => semL fuel A body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) sn
  | .key e body, L, env, sn =>
    A.each true (.un .key (e.close env)) fun k => semL fuel A body (L ++ [k]) 0 (env ++ [keyVar k]) sn
  | .const e rest, L, env, sn => A.comp L env [.derived e] (semL fuel A rest L 0 (env ++ [.memo (L, env.length) (e.close env)]) sn)
  | .snippet n body rest, L, env, sn =>
    A.comp L env [] (semL fuel A rest L 0 env (sn ++ [fun args L' =>
      A.comp L' (env ++ paramEnv n args) [] (semL fuel A body L' 0 (env ++ paramEnv n args) sn)]))
  | .srec n body rest, L, env, sn =>
    A.comp L env [] (semL fuel A rest L 0 env (sn ++ [iter (fun _ L' => A.comp L' env [deepStmt] A.nil) (fun g args L' =>
      A.comp L' (env ++ paramEnv n args) [] (semL fuel A body L' 0 (env ++ paramEnv n args) (sn ++ [g]))) fuel]))
  | .render i args, L, env, sn => match sn[i]? with
    | some f => f (args.map (·.close env)) L
    | none => A.comp L env [] A.nil
  | .boundary kids, L, env, sn => A.comp L env [] (semL fuel A kids L 0 env sn)
  | .comp props script body, L, env, sn =>
    A.comp L (env ++ propEnv env props) script (semL fuel A body L 0 (scriptEnv L (env ++ propEnv env props) script) sn)

/-- `Sx.sem` of a fragment. -/
def semL (fuel : Nat) (A : Alg R) : List Sx → Path → Nat → Env → List (List CE → Path → R) → R
  | [], _, _, _, _ => A.nil
  | t :: ts, L, i, env, sn => A.cons (t.sem fuel A (L ++ [i]) env sn) (semL fuel A ts L (i + 1) env sn)
end

/-- The meaning of a whole component. -/
def AppX.sem (A : Alg R) (p : AppX) : R :=
  let env : Env := p.props.map fun v => .prop (.lit v)
  A.comp [] env p.script (semL p.fuel A p.body [] 0 (scriptEnv [] env p.script) [])

/-! ## The translation keeps the meaning -/

/-- The lowered snippets `sn` mean `sm`, wherever the first variables of the scope are those of `env`. -/
def SnOK (A : Alg R) (env : Env) (sn : List (List Exp → Tm)) (sm : List (List CE → Path → R)) : Prop :=
  sn.length = sm.length ∧ ∀ (i : Nat) (f : List Exp → Tm) (g : List CE → Path → R), sn[i]? = some f → sm[i]? = some g → ∀ (args : List Exp) (L : Path) (e : Env),
    A.tm (f args) L (env ++ e) = g (args.map (·.close (env ++ e))) L

theorem SnOK.more {A : Alg R} {env : Env} {sn : List (List Exp → Tm)} {sm : List (List CE → Path → R)}
    (h : SnOK A env sn sm) (e' : Env) : SnOK A (env ++ e') sn sm :=
  ⟨h.1, fun i f g hf hg args L e => by rw [List.append_assoc]; exact h.2 i f g hf hg args L (e' ++ e)⟩

/-- One more snippet. -/
theorem SnOK.snoc {A : Alg R} {env : Env} {sn : List (List Exp → Tm)} {sm : List (List CE → Path → R)} (h : SnOK A env sn sm)
    {f : List Exp → Tm} {g : List CE → Path → R}
    (hf : ∀ (args : List Exp) (L : Path) (e : Env), A.tm (f args) L (env ++ e) = g (args.map (·.close (env ++ e))) L) :
    SnOK A env (sn ++ [f]) (sm ++ [g]) := by
  refine ⟨by simp [h.1], fun i f' g' hf' hg args L' e => ?_⟩
  by_cases hi : i < sn.length
  · rw [List.getElem?_append_left hi] at hf'
    rw [List.getElem?_append_left (h.1 ▸ hi)] at hg
    exact h.2 i f' g' hf' hg args L' e
  · have hl : i = sn.length := by
      have := (List.getElem?_eq_some_iff.mp hf').1
      simp at this; omega
    subst hl
    rw [h.1] at hg
    simp only [List.getElem?_concat_length, Option.some.injEq] at hf' hg
    subst hf' hg
    exact hf args L' e

theorem pass_env (env e : Env) (ps : List (Exp × Bool)) :
    propEnv (env ++ e) (pass env.length ++ ps) = env ++ propEnv (env ++ e) ps := by
  simp only [propEnv, List.map_append, pass, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [Exp.close, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]

theorem pass_same (env : Env) (ps : List (Exp × Bool)) : propEnv env (pass env.length ++ ps) = env ++ propEnv env ps := by
  simpa using pass_env env [] ps

theorem pass_only (env : Env) : propEnv env (pass env.length) = env := by
  simpa [propEnv] using pass_same env []

theorem args_env (env : Env) (n : Nat) (args : List Exp) :
    propEnv env (argsOf n args) = paramEnv n (args.map (·.close env)) := by
  simp only [propEnv, argsOf, paramEnv, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, Bool.false_eq_true, ite_false, List.getElem?_map]
  cases args[j]? <;> rfl

theorem param_length (n : Nat) (args : List CE) : (paramEnv n args).length = n := by simp [paramEnv]

theorem script_length (L : Path) : ∀ (ss : List Stmt) (env : Env), (scriptEnv L env ss).length = env.length + decls ss
  | [], env => rfl
  | s :: ss, env => by
    rw [scriptEnv_cons, script_length L ss]
    cases s <;> simp [Stmt.bind, decls] <;> omega

theorem script_hooks (L : Path) : ∀ (hs : List Hook) (env : Env), scriptEnv L env (hs.map Hook.stmt) = env
  | [], _ => rfl
  | h :: hs, env => by rw [List.map_cons, scriptEnv_cons]; exact script_hooks L hs env

theorem script_grows (L : Path) : ∀ (ss : List Stmt) (env : Env), ∃ e, scriptEnv L env ss = env ++ e
  | [], env => ⟨[], by simp [scriptEnv]⟩
  | s :: ss, env => by
    rw [scriptEnv_cons]
    obtain ⟨e, h⟩ := script_grows L ss (s.bind L env)
    cases s <;> simp only [Stmt.bind] at h ⊢ <;> first | exact ⟨e, h⟩ | exact ⟨_ :: e, by rw [h]; simp; rfl⟩

mutual
/-- **The translation keeps the meaning of a template**, for every meaning of the constructs. -/
theorem lower_ok (fuel : Nat) (A : Alg R) : ∀ (t : Sx) (L : Path) (env : Env) (sn : List (List Exp → Tm))
    (sm : List (List CE → Path → R)), SnOK A env sn sm → A.tm (t.lower fuel env.length sn) L env = t.sem fuel A L env sm
  | .text e, L, env, sn, sm, h => by simp only [Sx.lower, Alg.tm, Sx.sem]
  | .html ns e, L, env, sn, sm, h => by simp only [Sx.lower, Alg.tm, Sx.sem, Exp.close]
  | .el tag as click hooks kids, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem]
    split
    · simp only [Alg.tm, lower_okL fuel A kids L 0 env sn sm h, TagName.name]
    · simp only [Alg.tm, Alg.tms, pass_only, script_hooks, lower_okL fuel A kids (L ++ [0]) 0 env sn sm h, TagName.name,
        hookScript]
  | .dyn ns e as click hooks kids, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, Alg.tms, Exp.close]
    congr 1
    funext k
    have h1 := lower_okL fuel A kids (L ++ [k] ++ [1]) 0 (env ++ [keyVar k]) sn sm (h.more _)
    have h2 := pass_only (env ++ [keyVar k])
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h1 h2
    simp only [itemOf, ite_true]
    simp only [keyVar] at h1 h2 ⊢
    simp only [h1, h2, hookScript, TagName.name, List.getLast?_concat, Nat.zero_add]
  | .ifb c a b, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, lower_okL fuel A a (L ++ [0]) 0 env sn sm h, lower_okL fuel A b (L ++ [1]) 0 env sn sm h]
  | .each keyed c body, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm]
    congr 1
    funext k
    have := lower_okL fuel A body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) sn sm (h.more _)
    simpa using this
  | .key e body, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, Exp.close]
    congr 1
    funext k
    have := lower_okL fuel A body (L ++ [k]) 0 (env ++ [keyVar k]) sn sm (h.more _)
    simpa [itemOf, keyVar] using this
  | .const e rest, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, pass_only]
    have := lower_okL fuel A rest L 0 (env ++ [.memo (L, env.length) (e.close env)]) sn sm (h.more _)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at this
    simp only [scriptEnv, List.foldl_cons, List.foldl_nil, Stmt.bind, this]
  | .snippet n body rest, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, pass_only, scriptEnv, List.foldl_nil]
    congr 1
    refine lower_okL fuel A rest L 0 env _ _ (h.snoc fun args L' e => ?_)
    simp only [Alg.tm, pass_env, args_env, scriptEnv, List.foldl_nil]
    have := lower_okL fuel A body L' 0 (env ++ paramEnv n (args.map (·.close (env ++ e)))) sn sm (h.more _)
    simp only [List.length_append, param_length] at this
    rw [this]
  | .srec n body rest, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, pass_only, scriptEnv, List.foldl_nil]
    congr 1
    have hr : ∀ k (args : List Exp) (L' : Path) (e : Env),
        A.tm (iter (fun _ => Tm.comp (pass env.length) [deepStmt] []) (fun g (args : List Exp) =>
          Tm.comp (pass env.length ++ argsOf n args) [] (lowerL fuel (env.length + n) (sn ++ [g]) body)) k args) L' (env ++ e) =
        iter (fun _ L' => A.comp L' env [deepStmt] A.nil) (fun g args L' =>
          A.comp L' (env ++ paramEnv n args) [] (semL fuel A body L' 0 (env ++ paramEnv n args) (sm ++ [g]))) k
            (args.map (·.close (env ++ e))) L' := by
      intro k
      induction k with
      | zero =>
        intro args L' e
        have := pass_env env e []
        simp only [List.append_nil, propEnv, List.map_nil] at this
        simp only [iter, Alg.tm, Alg.tms, propEnv, this]
      | succ k ih =>
        intro args L' e
        simp only [iter, Alg.tm, pass_env, args_env, scriptEnv, List.foldl_nil]
        have := lower_okL fuel A body L' 0 (env ++ paramEnv n (args.map (·.close (env ++ e)))) _ _
          (SnOK.more (h.snoc fun args L e => ih args L e) _)
        simp only [List.length_append, param_length] at this
        rw [this]
    exact lower_okL fuel A rest L 0 env _ _ (h.snoc fun args L e => hr fuel args L e)
  | .render i args, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem]
    cases hf : sn[i]? with
    | none =>
      have : sm[i]? = none := by have := h.1; rw [List.getElem?_eq_none_iff] at hf ⊢; omega
      simp only [this, Alg.tm, Alg.tms, pass_only]
    | some f =>
      have hi := (List.getElem?_eq_some_iff.mp hf).1
      have hg : sm[i]? = some (sm[i]'(h.1 ▸ hi)) := List.getElem?_eq_getElem _
      simp only [hg]
      simpa using h.2 i f _ hf hg args L []
  | .boundary kids, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, pass_only, scriptEnv, List.foldl_nil, lower_okL fuel A kids L 0 env sn sm h]
  | .comp props script body, L, env, sn, sm, h => by
    simp only [Sx.lower, Sx.sem, Alg.tm, pass_same]
    obtain ⟨e, he⟩ := script_grows L script (env ++ propEnv env props)
    have hl : env.length + props.length + decls script = (scriptEnv L (env ++ propEnv env props) script).length := by
      rw [script_length]; simp [propEnv]
    rw [hl, lower_okL fuel A body L 0 _ sn sm (by rw [he, List.append_assoc]; exact h.more _)]

/-- `lower_ok` for a fragment. -/
theorem lower_okL (fuel : Nat) (A : Alg R) : ∀ (ts : List Sx) (L : Path) (i : Nat) (env : Env) (sn : List (List Exp → Tm))
    (sm : List (List CE → Path → R)), SnOK A env sn sm → A.tms (lowerL fuel env.length sn ts) L i env = semL fuel A ts L i env sm
  | [], _, _, _, _, _, _ => by simp only [lowerL, Alg.tms, semL]
  | t :: ts, L, i, env, sn, sm, h => by
    simp only [lowerL, Alg.tms, semL, lower_ok fuel A t _ env sn sm h, lower_okL fuel A ts L (i + 1) env sn sm h]
end

/-- The translation keeps the meaning of a component. -/
theorem app_ok (A : Alg R) (p : AppX) : A.tm p.lower.tm [] [] = p.sem A := by
  have he : propEnv [] (p.props.map fun v => (.lit v, false)) = p.props.map fun v => .prop (.lit v) := by
    simp [propEnv, Exp.close]
  simp only [App.tm, AppX.lower, Alg.tm, AppX.sem, he]
  have := lower_okL p.fuel A p.body [] 0 (scriptEnv [] (p.props.map fun v => .prop (.lit v)) p.script) [] []
    ⟨rfl, by simp⟩
  rw [script_length, List.length_map] at this
  rw [this]

/-! ## The meaning that a run needs -/

/-- What a template means for a flush that starts from the sources `S0` of the last one and ends with `S`. -/
structure Sem where
  /-- the DOM for `S` -/
  dom : List (DNode Unit)
  /-- the effects for `S0`, in tree order -/
  effs0 : List Spec
  /-- the effects for `S`, in tree order -/
  effs : List Spec
  /-- the instances for `S`, in document order -/
  insts : List Instance
  /-- the elements for `S0` with their handlers, below the ancestors (`dispatch` says which of them an event calls) -/
  clicks : Row (List CAct) → List (Row (List CAct))
  /-- the side effects of the flush before the user effects -/
  upd : List Ev
  /-- the instances that the flush creates -/
  news : List Instance
  /-- an effect that the last flush left read the variable of the item of an each block without keys, which has another
      value for `S` -/
  used : CE → Nat → Bool
  /-- the batch traverses the tree again before its user effects, if `S` are the sources when the flush starts -/
  redo : Bool
  /-- the user effects at their turns, each with whether it is new; the argument is whether the tree was
      traversed again -/
  turns : Bool → List (Spec × Bool)

/-- The effects that are not `pre` effects, all of them new. -/
def fresh (xs : List Spec) : List (Spec × Bool) := (xs.filter (·.k != .pre)).map (·, true)

/-- The meaning of the constructs for a flush (sec-effect-ordering, sec-traverseeffecttree, sec-updatebranchslot,
    sec-reconcileeachitems). Content that is new is created, then the old content is destroyed, then the content
    that stays is updated. The user effects of the new items of an each block have their turns before those of
    the items that stay (reactivity.effect.order-update), unless the batch traverses the tree again (`redo`,
    sec-processbatch step 5.d). `rd` are the dependencies of the last run of each user effect. -/
def semA (rd : Spec → List Dep) (late : Bool) (S0 S : Store) : Alg Sem where
  nil := ⟨[], [], [], [], fun _ => [], [], [], fun _ _ => false, false, fun _ => []⟩
  cons a b := ⟨a.dom ++ b.dom, a.effs0 ++ b.effs0, a.effs ++ b.effs, a.insts ++ b.insts,
    fun up => a.clicks up ++ b.clicks up, a.upd ++ b.upd, a.news ++ b.news,
    fun e k => a.used e k || b.used e k, a.redo || b.redo,
    fun re => a.turns re ++ b.turns re⟩
  text e := ⟨stripList (leaf e (e.eval S).text), [], [], [], fun up => rowsL up (leaf e (e.eval S0).text), [], [], fun x k => (e.reads S0).any (·.renewed S x k), false,
    fun _ => []⟩
  el name as click r := { r with
    dom := [.element name.ns name.name.toList (attrsDom (as.map fun a => (a.1, a.2.eval S))) [] r.dom]
    clicks := fun up => ((name, click) :: up) :: r.clicks ((name, click) :: up)
    used := fun e k => as.any (fun a => (a.2.reads S0).any (·.renewed S e k)) || r.used e k }
  ifb c a b :=
    let old := (c.eval S0).truthy
    let now := (c.eval S).truthy
    let x := if now then a else b
    let y := if old then a else b
    { dom := x.dom, effs0 := y.effs0, effs := x.effs, insts := x.insts, clicks := y.clicks
      upd := if old = now then x.upd else logOf S x.insts ++ stopsOf late y.effs0
      news := if old = now then x.news else x.insts
      used := y.used
      redo := if old = now then x.redo else false
      turns := if old = now then x.turns else fun _ => fresh x.effs }
  each keyed e f :=
    let old := keysOf keyed (e.eval S0)
    let now := keysOf keyed (e.eval S)
    { dom := now.flatMap fun k => (f k).dom
      effs0 := old.flatMap fun k => (f k).effs0
      effs := now.flatMap fun k => (f k).effs
      insts := now.flatMap fun k => (f k).insts
      clicks := fun up => old.flatMap fun k => (f k).clicks up
      upd := (now.flatMap fun k => if k ∈ old then [] else logOf S (f k).insts) ++
        (old.flatMap fun k => if k ∈ now then [] else stopsOf late (f k).effs0) ++
        (now.flatMap fun k => if k ∈ old then (f k).upd else [])
      news := now.flatMap fun k => if k ∈ old then (f k).news else (f k).insts
      used := fun x j => old.any fun k => (f k).used x j
      redo := old.any fun k => now.contains k && ((!keyed && (f k).used e k) || (f k).redo)
      turns := fun re => if re then now.flatMap fun k => if k ∈ old then (f k).turns re else fresh (f k).effs
        else (now.flatMap fun k => if k ∈ old then [] else fresh (f k).effs) ++
          now.flatMap fun k => if k ∈ old then (f k).turns re else [] }
  comp L env script r :=
    { r with
      effs0 := scriptEffs true L 0 env script ++ r.effs0 ++ scriptEffs false L 0 env script
      effs := scriptEffs true L 0 env script ++ r.effs ++ scriptEffs false L 0 env script
      insts := ⟨L, env, script⟩ :: r.insts
      upd := (scriptEffs true L 0 env script).flatMap (prev S0 S) ++ r.upd
      used := fun e k => r.used e k ||
        (scriptEffs false L 0 env script).any fun x => (rd x).any (·.renewed S e k)
      turns := fun re => r.turns re ++ (scriptEffs false L 0 env script).map (·, !late) }

mutual
/-- For the machine, `semA` says what the functions of package 00-front-11 say. -/
theorem semA_ok (rd : Spec → List Dep) (late : Bool) (S0 S : Store) : ∀ (t : Tm) (L : Path) (env : Env), (semA rd late S0 S).tm t L env =
    ⟨view S t L env, effs S0 t L env, effs S t L env, insts S t L env, fun up => clicks S0 up t L env,
      upd late S0 S t L env, news S0 S t L env,
      fun e k => Pkg00Front11.used rd S0 S e k t L env, Pkg00Front11.redo rd S0 S t L env, fun re => turns re late S0 S t L env⟩
  | .text e, L, env => by simp only [Alg.tm, semA, view, effs, insts, clicks, upd, news, turns, Pkg00Front11.redo, Pkg00Front11.used]
  | .el tag as click kids, L, env => by
    simp only [Alg.tm, semA_okL rd late S0 S kids, view, effs, insts, clicks, upd, news, turns, Pkg00Front11.redo, Pkg00Front11.used]
    simp only [semA, closeAttrs, List.map_map, List.any_map, Function.comp_def]
  | .ifb c a b, L, env => by
    simp only [Alg.tm, semA_okL rd late S0 S a, semA_okL rd late S0 S b, view, effs, insts, clicks, upd, news, turns, Pkg00Front11.redo, Pkg00Front11.used]
    simp only [semA, fresh, lateEffsL]
    cases ((c.close env).eval S0).truthy <;> cases ((c.close env).eval S).truthy <;> rfl
  | .each keyed c body, L, env => by
    simp only [Alg.tm, semA_okL rd late S0 S body, view, effs, insts, clicks, upd, news, turns, Pkg00Front11.redo, Pkg00Front11.used]
    simp only [semA, fresh, lateEffsL]
  | .comp props script body, L, env => by
    simp only [Alg.tm, semA_okL rd late S0 S body, view, effs, insts, clicks, upd, news, turns, Pkg00Front11.redo, Pkg00Front11.used]
    simp only [semA]

/-- `semA_ok` for a fragment. -/
theorem semA_okL (rd : Spec → List Dep) (late : Bool) (S0 S : Store) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env),
    (semA rd late S0 S).tms ts L i env =
    ⟨viewL S ts L i env, effsL S0 ts L i env, effsL S ts L i env, instsL S ts L i env, fun up => clicksL S0 up ts L i env,
      updL late S0 S ts L i env, newsL S0 S ts L i env,
      fun e k => usedL rd S0 S e k ts L i env, redoL rd S0 S ts L i env, fun re => turnsL re late S0 S ts L i env⟩
  | [], _, _, _ => by simp only [Alg.tms, semA, viewL, effsL, instsL, clicksL, updL, newsL, turnsL, redoL, usedL]
  | t :: ts, L, i, env => by
    simp only [Alg.tms, semA_ok rd late S0 S t, semA_okL rd late S0 S ts, viewL, effsL, instsL, clicksL, updL, newsL, turnsL, redoL, usedL]
    simp only [semA]
end

/-- What the component means for a flush. -/
abbrev AppX.at (p : AppX) (late : Bool) (S0 S : Store) : Sem := p.sem (semA (readsAt late S0) late S0 S)

/-- The DOM of the component for the sources `S`. -/
abbrev AppX.view (p : AppX) (S : Store) : List (DNode Unit) := (p.at false S S).dom

/-- The machine runs a component that means what the source means. -/
theorem app_sem (p : AppX) (late : Bool) (S0 S : Store) : p.at late S0 S =
    ⟨p.lower.view S, effs S0 p.lower.tm [] [], effs S p.lower.tm [] [], insts S p.lower.tm [] [],
      fun up => clicks S0 up p.lower.tm [] [], upd late S0 S p.lower.tm [] [], news S0 S p.lower.tm [] [],
      fun e k => Pkg00Front11.used (readsAt late S0) S0 S e k p.lower.tm [] [], Pkg00Front11.redo (readsAt late S0) S0 S p.lower.tm [] [], fun re => turns re late S0 S p.lower.tm [] []⟩ := by
  rw [AppX.at, ← app_ok, semA_ok]

end SvelteSSR.Pkg00Front19
