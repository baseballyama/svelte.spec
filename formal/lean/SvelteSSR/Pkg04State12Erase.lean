/-
  Annex D.7 (SvelteSSR), package 04-state-12: on the server a program with `$state`, `$state.raw` and `$state.eager` does the same as
  the ordinary program without them (state.server.value, state.field.server, state.eager.server).
-/
import SvelteSSR.Pkg04State12

namespace SvelteSSR.Pkg04State12

theorem erase_stateless : ∀ e : Exp, e.erase.stateful = false
  | .lit _ | .var _ | .obj _ | .func _ => rfl
  | .state _ e | .eager e => erase_stateless e
  | .asg _ e | .get e _ | .new _ e | .log e | .snap _ e => by simp [Exp.erase, Exp.stateful, erase_stateless e]
  | .bin _ a b | .seq a b | .letIn _ a b | .fld a _ b | .set a _ b | .push a b | .call a b | .method a _ b => by
    simp [Exp.erase, Exp.stateful, erase_stateless a, erase_stateless b]
  | .cond c a b => by simp [Exp.erase, Exp.stateful, erase_stateless a, erase_stateless b, erase_stateless c]

theorem initFields_erase {ev ev' : Eval} (h : ∀ env e s, ev' env (Exp.erase e) s = ev env e s) (env : Env) (o : Val) :
    ∀ (fs : List (String × Exp)) (s : S), initFields ev' env o (fs.map (fun p => (p.1, p.2.erase))) s = initFields ev env o fs s
  | [], _ => rfl
  | (k, e) :: fs, s => by
    simp only [List.map_cons, initFields, h]
    congr 1; funext x; congr 1; funext s1
    exact initFields_erase h env o fs s1

theorem lookup_map (f : Fn → Fn) (m : String) : ∀ l : List (String × Fn), (l.map (fun p => (p.1, f p.2))).lookup m = (l.lookup m).map f
  | [] => rfl
  | (k, g) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_map f m l

theorem evalE_erase (P : Prog) {ev ev' : Eval} (h : ∀ env e s, ev' env (Exp.erase e) s = ev env e s) :
    ∀ (e : Exp) (env : Env) (s : S), evalE P.erase ev' env e.erase s = evalE P ev env e s
  | .lit _, _, _ | .var _, _, _ | .obj _, _, _ | .func _, _, _ => rfl
  | .state _ e, env, s | .eager e, env, s => evalE_erase P h e env s
  | .bin op a b, env, s => by
    simp only [Exp.erase, evalE, evalE_erase P h a env, evalE_erase P h b env]; rfl
  | .cond c a b, env, s => by
    simp only [Exp.erase, evalE, evalE_erase P h a env, evalE_erase P h b env, evalE_erase P h c env]; rfl
  | .seq a b, env, s => by simp only [Exp.erase, evalE, evalE_erase P h a env, evalE_erase P h b env]
  | .letIn x a b, env, s => by simp only [Exp.erase, evalE, evalE_erase P h a env, fun env => evalE_erase P h b env]
  | .fld a k b, env, s => by simp only [Exp.erase, evalE, evalE_erase P h a env, evalE_erase P h b env]
  | .set a k b, env, s => by simp only [Exp.erase, evalE, evalE_erase P h a env, evalE_erase P h b env]
  | .push a b, env, s => by simp only [Exp.erase, evalE, evalE_erase P h a env, evalE_erase P h b env]
  | .asg x e, env, s => by simp only [Exp.erase, evalE, evalE_erase P h e env]
  | .get e k, env, s => by simp only [Exp.erase, evalE, evalE_erase P h e env]
  | .log e, env, s => by simp only [Exp.erase, evalE, evalE_erase P h e env]
  | .snap g e, env, s => by simp only [Exp.erase, evalE, evalE_erase P h e env]; rfl
  | .call f a, env, s => by
    simp only [Exp.erase, evalE, evalE_erase P h f env, evalE_erase P h a env]
    congr 1; funext x; congr 1; funext y
    cases x.1 with
    | fn i env' =>
      have : P.erase.code[i]? = (P.code[i]?).map Fn.erase := by simp [Prog.erase]
      simp only [this]
      cases P.code[i]? with
      | none => rfl
      | some f => simp [callFn, Fn.erase, h]
    | _ => rfl
  | .new c a, env, s => by
    simp only [Exp.erase, evalE, evalE_erase P h a env]
    congr 1; funext x
    have : P.erase.classes[c]? = (P.classes[c]?).map Cls.erase := by simp [Prog.erase]
    simp only [this]
    cases P.classes[c]? with
    | none => rfl
    | some cl => simp only [Option.map_some, Option.bind_some, Cls.erase, initFields_erase h, callFn, Fn.erase, h]
  | .method o m a, env, s => by
    simp only [Exp.erase, evalE, evalE_erase P h o env, evalE_erase P h a env]
    congr 1; funext x; congr 1; funext y
    cases x.1 with
    | ref b =>
      simp only
      cases y.2.objs[b]? with
      | none => rfl
      | some ob =>
        obtain ⟨k, ps⟩ := ob
        cases k with
        | inst c =>
          have : P.erase.classes[c]? = (P.classes[c]?).map Cls.erase := by simp [Prog.erase]
          simp only [this]
          cases P.classes[c]? with
          | none => rfl
          | some cl =>
            simp only [Option.map_some, Option.bind_some, Cls.erase, lookup_map]
            cases cl.methods.lookup m with
            | none => rfl
            | some f => simp only [Option.map_some, Option.bind_some, callFn, Fn.erase, h]
        | _ => rfl
    | _ => rfl

theorem eval_erase (P : Prog) : ∀ (n : Nat) (env : Env) (e : Exp) (s : S), eval P.erase n env e.erase s = eval P n env e s
  | 0, env, e, s => evalE_erase P (fun _ _ _ => rfl) e env s
  | n + 1, env, e, s => evalE_erase P (eval_erase P n) e env s

theorem script_erase (P : Prog) (n : Nat) : ∀ (ss : List Stm) (env : Env) (s : S),
    script P.erase n (ss.map Stm.erase) env s = script P n ss env s
  | [], _, _ => rfl
  | .decl x e :: ss, env, s => by
    simp only [List.map_cons, Stm.erase, script, eval_erase]
    congr 1; funext y; exact script_erase P n ss _ _
  | .exp e :: ss, env, s => by
    simp only [List.map_cons, Stm.erase, script, eval_erase]
    congr 1; funext y; exact script_erase P n ss _ _

theorem renderAttrs_erase (P : Prog) (n : Nat) (env : Env) : ∀ (as : List Attr) (s : S),
    renderAttrs P.erase n env (as.map Attr.erase) s = renderAttrs P n env as s
  | [], _ => rfl
  | a :: as, s => by
    simp only [List.map_cons, Attr.erase, renderAttrs, site, eval_erase]
    congr 1; funext y
    have := renderAttrs_erase P n env as y.2
    rw [this]; rfl

theorem renderItems_congr {f g : Val → S → Option (String × S)} (h : ∀ v s, f v s = g v s) (vs : List Val) (s : S) :
    renderItems f vs s = renderItems g vs s := by
  have : f = g := funext fun v => funext (h v)
  rw [this]

theorem render_erase (P : Prog) (n : Nat) (env : Env) : ∀ (T : Tpl) (s : S), render P.erase n env T.erase s = render P n env T s
  | .nil, _ => rfl
  | .text t k, s => by simp only [Tpl.erase, render, render_erase P n env k]
  | .expr i e k, s => by simp only [Tpl.erase, render, site, eval_erase, render_erase P n env k]; rfl
  | .el tag as kids k, s => by simp only [Tpl.erase, render, renderAttrs_erase, render_erase P n env k, render_erase P n env kids]
  | .ifb i c a b k, s => by
    simp only [Tpl.erase, render, site, eval_erase, render_erase P n env k, render_erase P n env a, render_erase P n env b]; rfl
  | .each i e x body els k, s => by
    simp only [Tpl.erase, render, site, eval_erase, fun env => render_erase P n env k, fun env => render_erase P n env els,
      fun env => render_erase P n env body]

theorem component_erase (P : Prog) (n : Nat) (C : Comp) : component P.erase n C.erase = component P n C := by
  simp only [component, Comp.erase, script_erase, render_erase]

end SvelteSSR.Pkg04State12
