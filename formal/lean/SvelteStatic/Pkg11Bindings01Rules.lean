/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: the rules of the chapter of the bind
  directive for a component whose binding expressions are rewritten.

  `check_mapBind` (Pkg11Bindings01Element) covers rewritings that keep the binding expression. A
  shorthand directive written with a value and a binding expression without its TypeScript wrappers
  have another fragment, for which the syntax oracle is asked again. `KeepsTarget x f` says that
  the directives have the same binding target up to positions, and the theorems of this file show
  that the rules of the chapter then report the same codes: `checkBinds`, `checkAwait`, the rules
  of the elements and the duplicates of a start tag.
-/
import SvelteStatic.Pkg11Bindings01Element

namespace SvelteStatic.Pkg11Bindings01

open SvelteCore Ctx

/-- A binding target without the positions of its identifiers. -/
def noSpan : BindTarget → BindTarget
  | .ident n _ => .ident n ⟨0, 0⟩
  | .member r => .member (r.map (fun p => (p.1, ⟨0, 0⟩)))
  | t => t

/-- Whether a binding expression is a function binding one of whose operands is an arrow function
    with an `await` directly in its body (bind.early.await). -/
def arrowAwait (x : Ctx) (d : Directive) : Bool :=
  ((d.value.bind (·.singleExpression?)).bind (fun e =>
    match x.syn.shape (eraseTs x.syn e) with
    | .sequence ops =>
      if ops.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) then some e.span else none
    | _ => none)).isSome

/-- A rewriting of bind directives after which each directive has the same binding target up to
    positions, and the same answer for `await` in a getter or setter. -/
structure KeepsTarget (x : Ctx) (f : Directive → Directive) : Prop extends KeepsElement f where
  target : ∀ d, d.kind = .bind → noSpan (x.bindTarget (f d)) = noSpan (x.bindTarget d)
  arrow : ∀ d, d.kind = .bind → arrowAwait x (f d) = arrowAwait x d

section
variable {f : Directive → Directive}

theorem bindTarget_ctx (x : Ctx) (d : Directive) :
    (mapCtx f x).bindTarget d = x.bindTarget d := by
  unfold bindTarget
  cases d.value.bind (·.singleExpression?) with
  | some e =>
    simp only [memberRoot_map]
    rfl
  | none => rfl

/-- The codes that `checkBinds` reports for one bind directive. -/
def bindCodes (x : Ctx) (b : BindOcc) : List Code :=
  match noSpan (x.bindTarget b.d) with
  | .invalid => [.bind_invalid_expression]
  | .text => []
  | .parenSequence n =>
    [.bind_invalid_parens] ++ (if n != 2 then [.bind_invalid_expression] else []) ++
    (if b.d.name == "group" then [.bind_group_invalid_expression] else [])
  | .sequence n =>
    (if n != 2 then [.bind_invalid_expression] else []) ++
    (if b.d.name == "group" then [.bind_group_invalid_expression] else [])
  | .member none => [.bind_invalid_expression]
  | .member (some (n, _)) =>
    if b.d.name == "group" && (resolve b.env n).any (·.form == .snippetParam) then
      [.bind_group_invalid_snippet_parameter] else []
  | .ident n _ =>
    match resolve b.env n with
    | some bd => (x.assignCode true bd).toList
    | none =>
      let store := n.startsWith "$" && n != "$" && !n.startsWith "$$" &&
          isStoreSubscription x.syn x.st x.opts x.c n
      if b.d.name != "this" && !store then [.bind_invalid_value] else []

/-- The codes of `checkBinds` are those of its directives (sec-bind-directive-early-errors): each
    depends on the binding name, the binding target without positions, and the scope. -/
theorem checkBinds_codes (x : Ctx) :
    x.checkBinds.map (·.code) = x.binds.flatMap (bindCodes x) := by
  unfold checkBinds
  rw [List.map_flatMap]
  congr 1
  funext b
  unfold bindCodes
  cases x.bindTarget b.d with
  | ident n sp =>
    simp only [noSpan]
    cases resolve b.env n with
    | some bd =>
      simp only [List.map_map]
      exact List.map_id _
    | none => simp only []; split <;> rfl
  | member r =>
    cases r with
    | none => rfl
    | some p =>
      obtain ⟨n, sp⟩ := p
      simp only [noSpan, Option.map_some]
      split <;> rfl
  | sequence n | parenSequence n =>
    simp only [noSpan, List.map_append]
    split <;> split <;> rfl
  | _ => rfl

/-- **The early errors of the binding expressions are the same** (sec-bind-directive-early-errors:
    bind.early.expression, bind.early.function-arity, bind.early.parens, bind.early.unresolved,
    bind.early.group-function, bind.early.group-snippet, bind.early.assignment). -/
theorem checkBinds_target (x : Ctx) (hk : KeepsTarget x f) :
    (mapCtx f x).checkBinds.map (·.code) = x.checkBinds.map (·.code) := by
  rw [checkBinds_codes, checkBinds_codes, binds_map hk.toKeepsName, List.flatMap_map]
  refine flatMap_congr' _ (fun b hb => ?_)
  have hd := binds_kind x b hb
  unfold bindCodes
  simp only [mapOcc, bindTarget_ctx, hk.target _ hd, hk.name _ hd]
  simp only [mapCtx, isStoreSubscription_map]
  rfl

theorem reassigned_noSpan (x : Ctx) (b : Binding) (bo : BindOcc) :
    (match x.bindTarget bo.d with
      | .ident n _ => (resolve bo.env n).any (sameBinding b) | _ => false) =
    (match noSpan (x.bindTarget bo.d) with
      | .ident n _ => (resolve bo.env n).any (sameBinding b) | _ => false) := by
  cases x.bindTarget bo.d <;> rfl

/-- **The bindings that the bind directives assign are the same** (sec-assignednames). -/
theorem reassigned_target (x : Ctx) (hk : KeepsTarget x f) (b : Binding) :
    (mapCtx f x).reassigned b = x.reassigned b := by
  unfold reassigned
  rw [binds_map hk.toKeepsName, List.any_map]
  refine congrArg (_ || ·) (any_congr' _ (fun bo hb => ?_))
  simp only [Function.comp, bindTarget_ctx]
  refine (reassigned_noSpan x b (mapOcc f bo)).trans (Eq.trans ?_ (reassigned_noSpan x b bo).symm)
  simp only [mapOcc, hk.target _ (binds_kind x bo hb)]

theorem codes_eq (c : Code) : ∀ (l l' : List Span), l.length = l'.length →
    (l.map (diag c)).map (·.code) = (l'.map (diag c)).map (·.code)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: l, _ :: l', h => by
    simp only [List.map_cons, diag]
    exact congrArg _ (codes_eq c l l' (Nat.succ.inj h))

theorem filterMap_length {α β : Type} (g g' : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (g a).isSome = (g' a).isSome) →
      (l.filterMap g).length = (l.filterMap g').length
  | [], _ => rfl
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := filterMap_length g g' l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.filterMap_cons, List.filterMap_cons]
    cases hg : g a <;> cases hg' : g' a <;> simp_all

/-- **The rules for `await` are the same** (bind.early.await), for the same fragments. -/
theorem checkAwait_target (x : Ctx) (hk : KeepsTarget x f) :
    (mapCtx f x).checkAwait.map (·.code) = x.checkAwait.map (·.code) := by
  have hl : ∀ g : Js → Option Span, (∀ d, d.kind = .bind →
      ((d.value.bind (·.singleExpression?)).bind g).isSome = arrowAwait x d) →
      ((mapCtx f x).binds.filterMap (fun b => (b.d.value.bind (·.singleExpression?)).bind g)).length
      = (x.binds.filterMap (fun b => (b.d.value.bind (·.singleExpression?)).bind g)).length := by
    intro g hg
    rw [binds_map hk.toKeepsName, List.filterMap_map]
    refine filterMap_length _ _ _ (fun b hb => ?_)
    have hd := binds_kind x b hb
    simp only [Function.comp, mapOcc]
    rw [hg _ (hk.kind _ hd), hg _ hd, hk.arrow _ hd]
  have hl := hl (fun e =>
    match x.syn.shape (eraseTs x.syn e) with
    | .sequence ops =>
      if ops.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) then some e.span else none
    | _ => none) (fun _ _ => rfl)
  unfold checkAwait
  generalize hA : (mapCtx f x).binds.filterMap _ = A
  generalize hB : x.binds.filterMap _ = B
  have hAB : A.length = B.length := by rw [← hA, ← hB]; exact hl
  show List.map _ (if (!x.opts.experimentalAsync) = true then _ else _) = _
  split
  · refine codes_eq _ _ _ ?_
    simp only [List.length_append, hAB]
    rfl
  · simp only [List.map_append]
    refine congr (congrArg _ (congr (congrArg _ ?_) rfl)) (codes_eq _ _ _ hAB)
    show List.map _ (if (x.mode == .legacy) = true then _ else _) = _
    split
    · refine codes_eq _ _ _ ?_
      simp only [List.length_take, List.length_append, hAB]
      rfl
    · rfl

end

end SvelteStatic.Pkg11Bindings01
