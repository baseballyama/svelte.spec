/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: the theorems about the server (use.server,
  attach.server, attach.key.server, class.server, style.server).
-/
import SvelteSSR.Pkg14ElementDirectives10

namespace SvelteSSR.Pkg14ElementDirectives10

open SvelteRender (Ns cssName classTokens)
open SvelteRender.Pkg14ElementDirectives03 (toClass tokenSet attrTokens ValidName mem_toClass toClass_none)
open SvelteRender.Pkg14ElementDirectives04 (Css declarations)

set_option linter.unusedSectionVars false

variable {E V H : Type}

/-! ## Actions and attachments -/

theorem foldlM_filter {α β : Type} (p : α → Bool) (f : β → α → M V H β)
    (h : ∀ b a, p a = false → f b a = pure b) : ∀ (l : List α) (b : β), (l.filter p).foldlM f b = l.foldlM f b
  | [], _ => rfl
  | a :: l, b => by
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.foldlM_cons, List.foldlM_cons]
      congr 1; funext c; exact foldlM_filter p f h l c
    · rw [List.filter_cons_of_neg ha, List.foldlM_cons, h b a (by simpa using ha), pure_bind,
        foldlM_filter p f h l b]

/-- A start tag has the values that it has without its `use:` directives and attach tags. -/
theorem evalTag_strip (O : Orc E V H) (own : V → List (PKey × V)) (ns : Ns) (sp : Bool) (env : Env V)
    (is : List (It E)) : evalTag O own ns sp env (is.filter It.stays) = evalTag O own ns sp env is := by
  have hs : (is.filter It.stays).any It.isSpread = is.any It.isSpread := by
    rw [List.any_filter]
    congr 1; funext i; cases i <;> rfl
  unfold evalTag
  rw [hs, foldlM_filter]
  rintro b a h
  cases a <;> first | rfl | cases h

theorem propsOf_strip (O : Orc E V H) (env : Env V) : ∀ ps : List (Pr E),
    propsOf O env (ps.filter Pr.stays) = propsOf O env ps
  | [] => rfl
  | .prop n e :: ps => by
    rw [List.filter_cons_of_pos rfl]; unfold propsOf; rw [propsOf_strip O env ps]
  | .spread e :: ps => by
    rw [List.filter_cons_of_pos rfl]; unfold propsOf; rw [propsOf_strip O env ps]
  | .attach e :: ps => by
    rw [List.filter_cons_of_neg (by simp [Pr.stays]), propsOf_strip O env ps]; rfl

section
variable (O : Orc E V H) (own : V → List (PKey × V)) (call : String → V → M V H Out → M V H Out)

mutual
theorem rN_strip : ∀ (n : Nd E) (ch : M V H Out) (env : Env V),
    rN O own call ch env n.strip = rN O own call ch env n
  | .text e, ch, env => rfl
  | .el ns t h is ks, ch, env => by
    simp only [Nd.strip, rN, evalTag_strip, rL_strip ks]
  | .dyn ns e h is ks, ch, env => by
    simp only [Nd.strip, rN, evalTag_strip, rL_strip ks]
  | .special n is, ch, env => rfl
  | .ifb e a b, ch, env => by simp only [Nd.strip, rN, rL_strip a, rL_strip b]
  | .each e x b f, ch, env => by simp only [Nd.strip, rN, rL_strip b, rL_strip f]
  | .key e b, ch, env => by simp only [Nd.strip, rN, rL_strip b]
  | .comp n ps ks, ch, env => by simp only [Nd.strip, rN, propsOf_strip, rL_strip ks]
  | .children, ch, env => rfl
theorem rL_strip : ∀ (ns : List (Nd E)) (ch : M V H Out) (env : Env V),
    rL O own call ch env (stripL ns) = rL O own call ch env ns
  | [], ch, env => rfl
  | n :: ns, ch, env => by simp only [stripL, rL, rN_strip n, rL_strip ns]
end

theorem lookup_map {α β γ : Type} [BEq α] (f : β → γ) (a : α) : ∀ l : List (α × β),
    (l.map fun c => (c.1, f c.2)).lookup a = (l.lookup a).map f
  | [] => rfl
  | (b, c) :: l => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases a == b
    · exact lookup_map f a l
    · rfl

theorem rComp_strip (P : Prog E) : ∀ f : Nat, rComp O own (stripP P) f = rComp O own P f
  | 0 => rfl
  | f + 1 => by
    funext n props ch
    unfold rComp stripP
    rw [lookup_map (fun c : Comp E => (⟨c.script, stripL c.body⟩ : Comp E))]
    have ih := rComp_strip P f
    unfold stripP at ih
    cases P.lookup n with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      rw [ih]
      congr 1; funext env; exact rL_strip O own _ _ _ _
end

/-- **use.server, attach.server**: rendering a component gives the same HTML, or throws the same exception, and
    leaves the same state of JavaScript as rendering the program from which every `use:` directive and every
    attach tag, on elements and on components, has been removed. The oracle is arbitrary: whatever the
    evaluation of an action reference, a parameter expression or an attachment expression did, such as
    throwing, writing to a log or calling a function, would be visible, and it does not happen. -/
theorem server_directives (O : Orc E V H) (P : Prog E) (fuel : Nat) (n : String) (props : V) :
    renderHtml O O.own (stripP P) fuel n props = renderHtml O O.own P fuel n props := by
  unfold renderHtml render
  rw [rComp_strip]

/-- **attach.server**, the props: an attach tag on a component adds no property to the props object. -/
theorem server_props (O : Orc E V H) (env : Env V) (pre post : List (Pr E)) (e : E) :
    propsOf O env (pre ++ .attach e :: post) = propsOf O env (pre ++ post) := by
  rw [← propsOf_strip O env (pre ++ .attach e :: post), ← propsOf_strip O env (pre ++ post),
    List.filter_append, List.filter_append, List.filter_cons_of_neg (by simp [Pr.stays])]

/-! ### Which expressions are evaluated -/

/-- The computation evaluates only expressions in `S`. -/
def Only (S : E → Prop) {α : Type} (m : M V (H × List E) α) : Prop :=
  ∀ s, ∃ l, (m s).2.2 = s.2 ++ l ∧ ∀ e ∈ l, S e

theorem Only.pure {S : E → Prop} {α : Type} (a : α) : Only S (pure a : M V (H × List E) α) :=
  fun s => ⟨[], by show s.2 = _; simp, by simp⟩

theorem Only.throw {S : E → Prop} {α : Type} (x : Option V) : Only S (throw x : M V (H × List E) α) :=
  fun s => ⟨[], by show s.2 = _; simp, by simp⟩

theorem bind_run {K α β : Type} (m : M V K α) (f : α → M V K β) (s : K) : (m >>= f) s = match m s with
    | (.ok a, s') => f a s'
    | (.error x, s') => (.error x, s') := by
  show ExceptT.bindCont f (m s).1 (m s).2 = _
  cases h : m s with
  | mk a s' => cases a <;> rfl

theorem Only.bind {S : E → Prop} {α β : Type} {m : M V (H × List E) α} {f : α → M V (H × List E) β}
    (hm : Only S m) (hf : ∀ a, Only S (f a)) : Only S (m >>= f) := by
  intro s
  obtain ⟨l, h1, h2⟩ := hm s
  have e := bind_run m f s
  rw [e]
  cases h : m s with
  | mk a s' =>
    rw [h] at h1
    cases a with
    | error x => exact ⟨l, h1, h2⟩
    | ok a =>
      obtain ⟨l', h3, h4⟩ := hf a s'
      refine ⟨l ++ l', ?_, fun e he => (List.mem_append.mp he).elim (h2 e) (h4 e)⟩
      show ((f a) s').2.2 = _
      rw [h3, h1, List.append_assoc]

theorem Only.map {S : E → Prop} {α β : Type} (f : α → β) {m : M V (H × List E) α} (h : Only S m) :
    Only S (f <$> m) := by
  rw [map_eq_pure_bind]
  exact .bind h (fun _ => .pure _)

section
variable (O : Orc E V H) {S : E → Prop}

theorem only_eval {e : E} (h : S e) (env : Env V) : Only S (O.logged.eval env e) :=
  fun s => ⟨[e], rfl, by simpa using h⟩

theorem only_lift {α : Type} (m : M V H α) :
    Only S (fun s => ((m s.1).1, (m s.1).2, s.2) : M V (H × List E) α) :=
  fun s => ⟨[], by simp, by simp⟩

theorem only_foldl {α β : Type} (f : β → α → M V (H × List E) β) : ∀ (l : List α),
    (∀ b, ∀ a ∈ l, Only S (f b a)) → ∀ b, Only S (l.foldlM f b)
  | [], _, b => .pure b
  | a :: l, h, b => by
    rw [List.foldlM_cons]
    exact .bind (h b a List.mem_cons_self) (fun c => only_foldl f l (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) c)

theorem only_item (own : V → List (PKey × V)) (ns : Ns) (sp : Bool) (env : Env V) (a : Vals V) (i : It E)
    (h : ∀ e ∈ i.exprs, S e) : Only S (itemStep O.logged own ns sp env a i) := by
  have hev : ∀ {e}, e ∈ i.exprs → Only S (O.logged.eval env e) := fun he => only_eval O (h _ he) env
  cases i with
  | attr n e => exact .bind (hev (by simp [It.exprs])) (fun v => .pure _)
  | classAttr c e => exact .bind (hev (by simp [It.exprs])) (fun v => .pure _)
  | styleAttr e => exact .bind (hev (by simp [It.exprs])) (fun v => .pure _)
  | classDir n e => exact .bind (hev (by simp [It.exprs])) (fun v => .pure _)
  | styleDir n e i => exact .bind (hev (by simp [It.exprs])) (fun v => .pure _)
  | spread e => exact .bind (hev (by simp [It.exprs])) (fun v => .pure _)
  | use r x => exact .pure _
  | attach e => exact .pure _

theorem only_text (v : V) : Only S (O.logged.text v) := only_lift (O.text v)

theorem only_attrText (ns : Ns) (n : String) (v : V) : Only S (attrText O.logged ns n v) := by
  unfold attrText
  split
  · exact .pure _
  · split
    · split
      · exact .pure _
      · exact .bind (only_text O v) (fun _ => .pure _)
    · exact .bind (only_text O v) (fun _ => .pure _)

theorem only_textOpt (v : V) : Only S (textOpt O.logged v) := by
  unfold textOpt
  split
  · exact .pure _
  · exact .bind (only_text O v) (fun _ => .pure _)

theorem only_attrsText (ns : Ns) : ∀ l : List (String × V), Only S (attrsText O.logged ns l)
  | [] => .pure _
  | (n, v) :: as => .bind (only_attrText O ns n v) (fun _ => .bind (only_attrsText ns as) (fun _ => .pure _))

theorem only_sdirsText : ∀ l : List (String × V × Bool), Only S (sdirsText O.logged l)
  | [] => .pure _
  | (n, v, i) :: ds => by
    unfold sdirsText
    refine .bind ?_ (fun _ => .bind (only_sdirsText ds) (fun _ => .pure _))
    split
    · exact .pure _
    · exact .map _ (only_text O v)

theorem only_tag (own : V → List (PKey × V)) (ns : Ns) (sp : Bool) (env : Env V) (is : List (It E))
    (h : ∀ e ∈ is.flatMap It.exprs, S e) : Only S (evalTag O.logged own ns sp env is) := by
  unfold evalTag
  refine .bind (only_foldl _ _ (fun b a ha => only_item O own ns _ env b a
    (fun e he => h e (List.mem_flatMap.mpr ⟨a, ha, he⟩))) _) (fun a => ?_)
  generalize (if is.any It.isSpread then a.noFns O.logged else a) = a
  unfold tagText
  refine .bind (only_attrsText O ns _) (fun _ => .bind ?_ (fun _ => .bind ?_ (fun _ =>
    .bind (only_sdirsText O _) (fun _ => .pure _))))
  · cases a.cls with
    | none => exact .pure _
    | some p =>
      refine .bind ?_ (fun w => only_textOpt O w)
      split
      · exact only_lift (O.classValue p.2)
      · exact .pure _
  · split
    · exact .pure _
    · cases a.sty with
      | none => exact .pure _
      | some v => exact only_textOpt O v

theorem only_props (env : Env V) : ∀ ps : List (Pr E), (∀ e ∈ ps.flatMap Pr.exprs, S e) →
    Only S (propsOf O.logged env ps)
  | [], _ => .pure _
  | .prop n e :: ps, h => by
    simp only [List.flatMap_cons, Pr.exprs, List.mem_append, List.mem_singleton] at h
    exact .bind (only_eval O (h e (.inl rfl)) env)
      (fun _ => .bind (only_props env ps (fun e he => h e (.inr he))) (fun _ => .pure _))
  | .spread e :: ps, h => by
    simp only [List.flatMap_cons, Pr.exprs, List.mem_append, List.mem_singleton] at h
    exact .bind (only_eval O (h e (.inl rfl)) env)
      (fun _ => .bind (only_props env ps (fun e he => h e (.inr he))) (fun _ => .pure _))
  | .attach e :: ps, h => only_props env ps (fun e he => h e (by simpa [Pr.exprs] using he))

theorem only_concat {α : Type} {f : α → M V (H × List E) Out} (h : ∀ a, Only S (f a)) : ∀ l, Only S (concatM f l)
  | [] => .pure _
  | a :: l => .bind (h a) (fun _ => .bind (only_concat h l) (fun _ => .pure _))

section
variable (own : V → List (PKey × V)) (call : String → V → M V (H × List E) Out → M V (H × List E) Out)
  (hcall : ∀ n v ch, Only S ch → Only S (call n v ch))
include hcall

mutual
theorem only_node : ∀ (n : Nd E) (ch : M V (H × List E) Out) (env : Env V), Only S ch → (∀ e ∈ n.exprs, S e) →
    Only S (rN O.logged own call ch env n)
  | .text e, ch, env, hc, h => by
    refine .bind (only_eval O (h e (by simp [Nd.exprs])) env) (fun v => .bind ?_ (fun _ => .pure _))
    split
    · exact .pure _
    · exact only_text O v
  | .el ns t hh is ks, ch, env, hc, h => by
    simp only [Nd.exprs, List.mem_append] at h
    exact .bind (only_tag O own ns _ env is (fun e he => h e (.inl he)))
      (fun _ => .bind (only_nodes ks ch env hc (fun e he => h e (.inr he))) (fun _ => .pure _))
  | .dyn ns e hh is ks, ch, env, hc, h => by
    simp only [Nd.exprs, List.mem_append, List.mem_cons] at h
    refine .bind (only_eval O (h e (.inl (.inl rfl))) env) (fun v => ?_)
    split
    · exact .bind (only_text O v) (fun _ => .bind (only_tag O own ns _ env is (fun e he => h e (.inl (.inr he))))
        (fun _ => .bind (only_nodes ks ch env hc (fun e he => h e (.inr he))) (fun _ => .pure _)))
    · exact .pure _
  | .special _ _, ch, env, hc, h => .pure _
  | .ifb e a b, ch, env, hc, h => by
    simp only [Nd.exprs, List.mem_append, List.mem_cons] at h
    refine .bind (only_eval O (h e (.inl (.inl rfl))) env) (fun v => .bind ?_ (fun _ => .pure _))
    split
    · exact only_nodes a ch env hc (fun e he => h e (.inl (.inr he)))
    · exact only_nodes b ch env hc (fun e he => h e (.inr he))
  | .each e x b f, ch, env, hc, h => by
    simp only [Nd.exprs, List.mem_append, List.mem_cons] at h
    refine .bind (only_eval O (h e (.inl (.inl rfl))) env) (fun v => .bind (only_lift (O.list v)) (fun xs => ?_))
    split
    · exact .bind (only_nodes f ch env hc (fun e he => h e (.inr he))) (fun _ => .pure _)
    · exact .bind (only_concat (fun y => only_nodes b ch _ hc (fun e he => h e (.inl (.inr he)))) xs) (fun _ => .pure _)
  | .key e b, ch, env, hc, h => .bind (only_nodes b ch env hc h) (fun _ => .pure _)
  | .comp n ps ks, ch, env, hc, h => by
    simp only [Nd.exprs, List.mem_append] at h
    exact .bind (only_props O env ps (fun e he => h e (.inl he)))
      (fun _ => .bind (hcall _ _ _ (only_nodes ks ch env hc (fun e he => h e (.inr he)))) (fun _ => .pure _))
  | .children, ch, env, hc, h => .bind hc (fun _ => .pure _)
theorem only_nodes : ∀ (ns : List (Nd E)) (ch : M V (H × List E) Out) (env : Env V), Only S ch →
    (∀ e ∈ exprsL ns, S e) → Only S (rL O.logged own call ch env ns)
  | [], ch, env, hc, h => .pure _
  | n :: ns, ch, env, hc, h => by
    simp only [exprsL, List.mem_append] at h
    exact .bind (only_node n ch env hc (fun e he => h e (.inl he)))
      (fun _ => .bind (only_nodes ns ch env hc (fun e he => h e (.inr he))) (fun _ => .pure _))
end
end

theorem only_script : ∀ (ds : List (String × E)) (env : Env V), (∀ e ∈ ds.map (·.2), S e) →
    Only S (runScript O.logged env ds)
  | [], env, _ => .pure _
  | (x, e) :: ds, env, h => by
    simp only [List.map_cons, List.mem_cons] at h
    exact .bind (only_eval O (h e (.inl rfl)) env) (fun _ => only_script ds _ (fun e he => h e (.inr he)))

theorem lookup_mem' {α β : Type} [BEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b →
    ∃ k, (k, b) ∈ l
  | (k, c) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := lookup_mem' h; exact ⟨k', List.mem_cons_of_mem _ hk⟩

theorem only_comp (own : V → List (PKey × V)) (P : Prog E) (h : ∀ e ∈ exprsP P, S e) :
    ∀ (f : Nat) (n : String) (v : V) (ch : M V (H × List E) Out), Only S ch → Only S (rComp O.logged own P f n v ch)
  | 0, n, v, ch, _ => .throw _
  | f + 1, n, v, ch, hc => by
    unfold rComp
    cases hl : P.lookup n with
    | none => exact .throw _
    | some c =>
      obtain ⟨k, hk⟩ := lookup_mem' hl
      have h' : ∀ e ∈ c.script.map (·.2) ++ exprsL c.body, S e :=
        fun e he => h e (List.mem_flatMap.mpr ⟨_, hk, he⟩)
      simp only [List.mem_append] at h'
      exact .bind (only_script O _ _ (fun e he => h' e (.inl he)))
        (fun _ => only_nodes O own _ (fun n v ch hc => only_comp own P h f n v ch hc) _ _ _ hc (fun e he => h' e (.inr he)))
end

/-- **use.server, attach.server**: the expressions that are evaluated while a component is rendered, in order
    (`O.logged` records them), are all expressions of the scripts and templates other than action references,
    parameter expressions of `use:` directives and attachment expressions, on elements and on components. -/
theorem server_evaluates (O : Orc E V H) (P : Prog E) (fuel : Nat) (n : String) (props : V) (h : H) :
    ∀ e ∈ (renderHtml O.logged O.own P fuel n props (h, [])).2.2, e ∈ exprsP P := by
  have := Only.bind (only_comp O O.own P (fun e he => he) fuel n props (Pure.pure []) (.pure _))
    (fun o => Only.pure (H := H) (serList o)) (h, [])
  obtain ⟨l, h1, h2⟩ := this
  intro e he
  have : (renderHtml O.logged O.own P fuel n props (h, [])).2.2 = [] ++ l := h1
  rw [List.nil_append] at this
  exact h2 e (this ▸ he)

/-! ## Symbol keys -/

section
variable (O : Orc E V H) (own own' : V → List (PKey × V))
  (h : evalTag O own = evalTag O own') (call : String → V → M V H Out → M V H Out)
include h

mutual
theorem symN : ∀ (n : Nd E) (ch : M V H Out) (env : Env V), rN O own call ch env n = rN O own' call ch env n
  | .text e, ch, env => rfl
  | .el ns t hh is ks, ch, env => by simp only [rN, h, symL ks]
  | .dyn ns e hh is ks, ch, env => by simp only [rN, h, symL ks]
  | .special n is, ch, env => rfl
  | .ifb e a b, ch, env => by simp only [rN, symL a, symL b]
  | .each e x b f, ch, env => by simp only [rN, symL b, symL f]
  | .key e b, ch, env => by simp only [rN, symL b]
  | .comp n ps ks, ch, env => by simp only [rN, symL ks]
  | .children, ch, env => rfl
theorem symL : ∀ (ns : List (Nd E)) (ch : M V H Out) (env : Env V), rL O own call ch env ns = rL O own' call ch env ns
  | [], ch, env => rfl
  | n :: ns, ch, env => by simp only [rL, symN n, symL ns]
end
end

/-- **attach.key.server**: `own` and `own'` give the properties of the objects that are spread onto elements. If
    they give the same properties under Strings, rendering gives the same HTML, exception and state: a
    property under a Symbol, whatever its value, makes no attribute, and nothing is done with its value.
    The case `own' v = (O.own v).filter (·.1.isStr)` compares with objects without these properties
    (`server_symbols_none`). -/
theorem server_symbols (O : Orc E V H) (own own' : V → List (PKey × V))
    (h : ∀ v, (own v).filter (·.1.isStr) = (own' v).filter (·.1.isStr)) (P : Prog E) (fuel : Nat) (n : String)
    (props : V) : renderHtml O own P fuel n props = renderHtml O own' P fuel n props := by
  have h1 : ∀ ns (l : List (PKey × V)) a, (l.filter (·.1.isStr)).foldl (spreadStep ns) a = l.foldl (spreadStep ns) a := by
    intro ns l
    induction l with
    | nil => intro a; rfl
    | cons p l ih =>
      intro a
      obtain ⟨k, v⟩ := p
      cases k with
      | str s => rw [List.filter_cons_of_pos rfl, List.foldl_cons, List.foldl_cons, ih]
      | sym n => rw [List.filter_cons_of_neg (by simp [PKey.isStr]), ih]; rfl
  have h2 : itemStep O own = itemStep O own' := by
    funext ns sp env a i
    cases i with
    | spread e =>
      show (O.eval env e >>= fun v => pure ((own v).foldl (spreadStep ns) a)) =
        (O.eval env e >>= fun v => pure ((own' v).foldl (spreadStep ns) a))
      congr 1; funext v
      rw [← h1, h v, h1]
    | _ => rfl
  have h3 : evalTag O own = evalTag O own' := by
    funext ns sp env is
    unfold evalTag; rw [h2]
  have h4 : ∀ call, (∀ (n : Nd E) ch env, rN O own call ch env n = rN O own' call ch env n) ∧
      ∀ (ns : List (Nd E)) ch env, rL O own call ch env ns = rL O own' call ch env ns := by
    intro call
    exact ⟨symN O own own' h3 call, symL O own own' h3 call⟩
  have h5 : ∀ f, rComp O own P f = rComp O own' P f := by
    intro f
    induction f with
    | zero => rfl
    | succ f ih =>
      funext n props ch
      unfold rComp
      rw [ih]
      cases P.lookup n with
      | none => rfl
      | some c => simp only [(h4 _).2]
  unfold renderHtml render
  rw [h5]

/-- **attach.key.server**, compared with objects without Symbol keys: rendering gives the same as if every object that is
    spread onto an element had only its properties under Strings. -/
theorem server_symbols_none (O : Orc E V H) (P : Prog E) (fuel : Nat) (n : String) (props : V) :
    renderHtml O O.own P fuel n props = renderHtml O (fun v => (O.own v).filter (·.1.isStr)) P fuel n props :=
  server_symbols O _ _ (fun v => by rw [List.filter_filter]; simp) P fuel n props

/-! ## The start tags of the output -/

/-- The result of a computation, if there is one, satisfies `Q`. -/
def Post {α : Type} (m : M V H α) (Q : α → Prop) : Prop := ∀ s a s', m s = (.ok a, s') → Q a

theorem Post.pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Post (pure a : M V H α) Q := by
  intro s b s' e; cases e; exact h

theorem Post.throw {α : Type} {x : Option V} {Q : α → Prop} : Post (throw x : M V H α) Q := by
  intro s b s' e; cases e

/-- The result `a` of a computation in some state. -/
def Gives {α : Type} (m : M V H α) (a : α) : Prop := ∃ s s', m s = (.ok a, s')

theorem Post.bind {α β : Type} {m : M V H α} {f : α → M V H β} {Q : β → Prop}
    (h : ∀ a, Gives m a → Post (f a) Q) : Post (m >>= f) Q := by
  intro s b s' e
  rw [bind_run] at e
  cases hm : m s with
  | mk a s1 =>
    rw [hm] at e
    cases a with
    | error x => cases e
    | ok a => exact h a ⟨s, s1, hm⟩ s1 b s' e

theorem Post.gives {α : Type} {m : M V H α} {Q : α → Prop} (h : Post m Q) {a : α} (g : Gives m a) : Q a :=
  let ⟨s, s', e⟩ := g; h s a s' e

theorem Post.map {α β : Type} {m : M V H α} {f : α → β} {Q : β → Prop} (h : ∀ a, Gives m a → Q (f a)) :
    Post (f <$> m) Q := by
  rw [map_eq_pure_bind]
  exact .bind (fun a g => .pure (h a g))

/-- An invariant of a loop: `I b l` for the value `b` after the members `l`. -/
theorem post_fold {α β : Type} (f : β → α → M V H β) (I : β → List α → Prop)
    (h : ∀ b l a, I b l → Post (f b a) (fun b' => I b' (l ++ [a]))) :
    ∀ (l l0 : List α) (b : β), I b l0 → Post (l.foldlM f b) (fun b' => I b' (l0 ++ l))
  | [], l0, b, h0 => .pure (by simpa using h0)
  | a :: l, l0, b, h0 => by
    rw [List.foldlM_cons]
    refine .bind (fun b' g => ?_)
    have := post_fold f I h l (l0 ++ [a]) b' ((h b l0 a h0).gives g)
    simpa using this

/-- The `class:` directives of a start tag: names and expressions. -/
def classDirs (is : List (It E)) : List (String × E) :=
  is.filterMap fun | .classDir n e => some (n, e) | _ => none

/-- The `style:` directives of a start tag: names, expressions, and whether they are important. -/
def styleDirs (is : List (It E)) : List (String × E × Bool) :=
  is.filterMap fun | .styleDir n e i => some (n, e, i) | _ => none

/-- The expression of an item that rendering evaluates, if it has one. -/
def It.expr? : It E → Option E
  | .attr _ e => some e
  | .classAttr _ e => some e
  | .styleAttr e => some e
  | .classDir _ e => some e
  | .styleDir _ e _ => some e
  | .spread e => some e
  | .use _ _ => none
  | .attach _ => none

/-- The properties that an item gives to the merged object (sec-applyspreadattributes step 2), in order, for the
    value `v` of its expression: the name, the value, and whether it is converted with ToClassValue when it is the class,
    also without a spread attribute. A spread attribute gives the own properties of its object under Strings, a
    directive or attach tag nothing. -/
def It.gives (own : V → List (PKey × V)) (v : V) : It E → List (String × Bool × V)
  | .attr n _ => [(n, true, v)]
  | .classAttr c _ => [("class", c, v)]
  | .styleAttr _ => [("style", false, v)]
  | .spread _ => (own v).filterMap fun p => match p.1 with
    | .str n => some (n, true, p.2)
    | .sym _ => none
  | _ => []

/-- The property `k` of the merged object: the last one with this name wins (attr.spread.merge). -/
def lastOf {α : Type} (k : String) (l : List (String × α)) : Option α :=
  l.foldl (fun o p => if p.1 = k then some p.2 else o) none

theorem lastOf_append {α : Type} (k : String) (l l' : List (String × α)) :
    lastOf k (l ++ l') = (lastOf k l').or (lastOf k l) := by
  have h : ∀ (l : List (String × α)) (o : Option α),
      l.foldl (fun o p => if p.1 = k then some p.2 else o) o = (lastOf k l).or o := by
    intro l
    induction l with
    | nil => intro o; rfl
    | cons p l ih =>
      intro o
      unfold lastOf
      rw [List.foldl_cons, List.foldl_cons, ih, ih (if p.1 = k then some p.2 else none)]
      split
      · cases lastOf k l <;> rfl
      · cases lastOf k l <;> rfl
  unfold lastOf
  rw [List.foldl_append, h l']
  rfl

/-- No other property after it has the name: that is what `lastOf` gives. -/
theorem lastOf_some {α : Type} {k : String} {l : List (String × α)} {v : α} :
    lastOf k l = some v ↔ ∃ a b, l = a ++ (k, v) :: b ∧ ∀ p ∈ b, p.1 ≠ k := by
  have none_of : ∀ b : List (String × α), (∀ p ∈ b, p.1 ≠ k) → lastOf k b = none := by
    intro b
    induction b with
    | nil => intro _; rfl
    | cons p b ih =>
      intro hb
      rw [show p :: b = [p] ++ b from rfl, lastOf_append, ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
      show (if p.1 = k then some p.2 else none) = none
      rw [ite_eq_right (hb p List.mem_cons_self)]
  constructor
  · induction l with
    | nil => intro h; cases h
    | cons p l ih =>
      intro h
      rw [show p :: l = [p] ++ l from rfl, lastOf_append] at h
      cases hl : lastOf k l with
      | some w =>
        rw [hl] at h; cases h
        obtain ⟨a, b, e, hb⟩ := ih hl
        exact ⟨p :: a, b, by rw [e]; rfl, hb⟩
      | none =>
        rw [hl] at h
        have h : (if p.1 = k then some p.2 else none) = some v := h
        split at h
        · rename_i hk
          cases h; subst hk
          refine ⟨[], l, rfl, ?_⟩
          intro q hq hqk
          obtain ⟨a, b, e⟩ := List.append_of_mem hq
          rw [e, lastOf_append, show q :: b = [q] ++ b from rfl, lastOf_append] at hl
          have hq' : lastOf p.1 [q] = some q.2 := ite_eq_left hqk
          rw [hq'] at hl
          cases h' : lastOf p.1 b <;> rw [h'] at hl <;> cases hl
        · cases h
  · rintro ⟨a, b, rfl, hb⟩
    rw [lastOf_append, show (k, v) :: b = [(k, v)] ++ b from rfl, lastOf_append, none_of b hb]
    have : lastOf k [(k, v)] = some v := ite_eq_left rfl
    rw [this]; rfl

/-- Two lists correspond member by member. -/
inductive Each2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Each2 R as bs → Each2 R (a :: as) (b :: bs)

theorem Each2.snoc {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Each2 R as bs) {a : α} {b : β}
    (hr : R a b) : Each2 R (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hr .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem Each2.nil_iff {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Each2 R as bs) :
    bs = [] ↔ as = [] := by
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem Each2.map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (h : ∀ a b, R a b → f a = g b)
    {as : List α} {bs : List β} (hr : Each2 R as bs) : as.map f = bs.map g := by
  induction hr with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, h _ _ h1, ih]

section
variable (O : Orc E V H) (own : V → List (PKey × V))

/-- `m` is what the item `i` gives to the merged object when its expression is evaluated in `env`. -/
def Gave (env : Env V) (i : It E) (m : List (String × Bool × V)) : Prop :=
  match i.expr? with
  | some e => ∃ v, Gives (O.eval env e) v ∧ m = i.gives own v
  | none => m = []

/-- What the values of a start tag are, after the items `is`. -/
structure Inv (sp : Bool) (env : Env V) (a : Vals V) (is : List (It E)) : Prop where
  dirs : Each2 (fun i d => i.1 = d.1 ∧ ∃ v, Gives (O.eval env i.2) v ∧ d.2 = O.truthy v) (classDirs is) a.dirs
  sdirs : Each2 (fun i d => cssName i.1 = d.1 ∧ Gives (O.eval env i.2.1) d.2.1 ∧ i.2.2 = d.2.2) (styleDirs is) a.sdirs
  names : ∀ p ∈ a.attrs, p.1.toLower ≠ "class" ∧ p.1.toLower ≠ "style"
  merged : ∃ ms : List (List (String × Bool × V)), Each2 (Gave O own env) is ms ∧
    a.cls = (lastOf "class" ms.flatten).map (fun p => (p.1 || sp, p.2)) ∧
    a.sty = (lastOf "style" ms.flatten).map (·.2)

theorem mem_put {l : List (String × V)} {n : String} {v : V} {p : String × V} (h : p ∈ put l n v) :
    p.1 = n ∨ p ∈ l := by
  unfold put at h
  split at h
  · obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    split at e
    · subst e; exact .inl rfl
    · subst e; exact .inr ha
  · rcases List.mem_append.mp h with h | h
    · exact .inr h
    · cases List.mem_singleton.mp h; exact .inl rfl

/-- What one property does to the class and the style. -/
theorem setKey_facts (ns : Ns) (a : Vals V) (n : String) (v : V)
    (ha : ∀ p ∈ a.attrs, p.1.toLower ≠ "class" ∧ p.1.toLower ≠ "style") :
    (setKey ns a n v).dirs = a.dirs ∧ (setKey ns a n v).sdirs = a.sdirs ∧
      (∀ p ∈ (setKey ns a n v).attrs, p.1.toLower ≠ "class" ∧ p.1.toLower ≠ "style") ∧
      (setKey ns a n v).cls = (if n = "class" then some (true, v) else a.cls) ∧
      (setKey ns a n v).sty = (if n = "style" then some v else a.sty) := by
  unfold setKey
  dsimp only
  generalize (if (ns == .html) = true then n.toLower else n) = k
  by_cases h1 : n = "class"
  · subst h1
    exact ⟨rfl, rfl, ha, rfl, rfl⟩
  · by_cases h2 : n = "style"
    · subst h2
      exact ⟨rfl, rfl, ha, rfl, rfl⟩
    · simp only [ite_eq_right h1, ite_eq_right h2]
      split
      · exact ⟨rfl, rfl, ha, rfl, rfl⟩
      · rename_i h
        refine ⟨rfl, rfl, fun p hp => ?_, rfl, rfl⟩
        rcases mem_put hp with e | hp
        · rw [e]; exact ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
        · exact ha p hp

/-- The properties of an object under Strings. -/
def strs (l : List (PKey × V)) : List (String × Bool × V) := l.filterMap fun p => match p.1 with
  | .str n => some (n, true, p.2)
  | .sym _ => none

theorem spread_facts (ns : Ns) : ∀ (l : List (PKey × V)) (a : Vals V),
    (∀ p ∈ a.attrs, p.1.toLower ≠ "class" ∧ p.1.toLower ≠ "style") →
    (l.foldl (spreadStep ns) a).dirs = a.dirs ∧ (l.foldl (spreadStep ns) a).sdirs = a.sdirs ∧
      (∀ p ∈ (l.foldl (spreadStep ns) a).attrs, p.1.toLower ≠ "class" ∧ p.1.toLower ≠ "style") ∧
      (l.foldl (spreadStep ns) a).cls = (lastOf "class" (strs l)).or a.cls ∧
      (l.foldl (spreadStep ns) a).sty = ((lastOf "style" (strs l)).map (·.2)).or a.sty
  | [], a, ha => ⟨rfl, rfl, ha, rfl, rfl⟩
  | (.sym n, v) :: l, a, ha => spread_facts ns l a ha
  | (.str n, v) :: l, a, ha => by
    rw [List.foldl_cons]
    have hs : strs ((.str n, v) :: l) = [(n, true, v)] ++ strs l := rfl
    have hc : ∀ k, lastOf k [(n, true, v)] = if n = k then some (true, v) else none := fun k => rfl
    rw [hs, lastOf_append, lastOf_append, hc, hc]
    have hstep : spreadStep ns a (.str n, v) =
        if n ≠ "class" ∧ n ≠ "style" ∧ noAttr n = true then a else setKey ns a n v := rfl
    rw [hstep]
    split
    · rename_i h
      obtain ⟨h1, h2, h3, h4, h5⟩ := spread_facts ns l a ha
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · rw [h4, ite_eq_right h.1, Option.or_none]
      · rw [h5, ite_eq_right h.2.1, Option.or_none]
    · obtain ⟨g1, g2, g3, g4, g5⟩ := setKey_facts ns a n v ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := spread_facts ns l (setKey ns a n v) g3
      refine ⟨h1.trans g1, h2.trans g2, h3, ?_, ?_⟩
      · rw [h4, g4]
        cases lastOf "class" (strs l) <;> split <;> simp
      · rw [h5, g5]
        cases lastOf "style" (strs l) <;> split <;> simp

theorem flatten_snoc {α : Type} (ms : List (List α)) (m : List α) : (ms ++ [m]).flatten = ms.flatten ++ m := by simp

/-- The class and the style after one more item, which gives `m`. -/
theorem merged_snoc {sp : Bool} {env : Env V} {a b : Vals V} {l : List (It E)} {i : It E} {m : List (String × Bool × V)}
    (h : ∃ ms : List (List (String × Bool × V)), Each2 (Gave O own env) l ms ∧
      a.cls = (lastOf "class" ms.flatten).map (fun p => (p.1 || sp, p.2)) ∧ a.sty = (lastOf "style" ms.flatten).map (·.2))
    (hm : Gave O own env i m)
    (hc : b.cls = ((lastOf "class" m).map (fun p => (p.1 || sp, p.2))).or a.cls)
    (hs : b.sty = ((lastOf "style" m).map (·.2)).or a.sty) :
    ∃ ms : List (List (String × Bool × V)), Each2 (Gave O own env) (l ++ [i]) ms ∧
      b.cls = (lastOf "class" ms.flatten).map (fun p => (p.1 || sp, p.2)) ∧
      b.sty = (lastOf "style" ms.flatten).map (·.2) := by
  obtain ⟨ms, h1, h2, h3⟩ := h
  refine ⟨ms ++ [m], h1.snoc hm, ?_, ?_⟩
  · rw [flatten_snoc, lastOf_append, hc, h2]; cases lastOf "class" m <;> rfl
  · rw [flatten_snoc, lastOf_append, hs, h3]; cases lastOf "style" m <;> rfl

theorem strs_flag : ∀ (l : List (PKey × V)) (k : String) (sp : Bool),
    (lastOf k (strs l)).map (fun p => (p.1 || sp, p.2)) = lastOf k (strs l)
  | [], _, _ => rfl
  | (.sym n, v) :: l, k, sp => strs_flag l k sp
  | (.str n, v) :: l, k, sp => by
    have hs : strs ((.str n, v) :: l) = [(n, true, v)] ++ strs l := rfl
    have hc : lastOf k [(n, true, v)] = if n = k then some (true, v) else none := rfl
    have ih := strs_flag l k sp
    rw [hs, lastOf_append, hc]
    cases h : lastOf k (strs l) with
    | some p => rw [h] at ih; exact ih
    | none => split <;> rfl

theorem item_inv (ns : Ns) (sp : Bool) (env : Env V) (a : Vals V) (l : List (It E)) (i : It E)
    (h : Inv O own sp env a l) : Post (itemStep O own ns sp env a i) (fun b => Inv O own sp env b (l ++ [i])) := by
  have hcd : classDirs (l ++ [i]) = classDirs l ++ classDirs [i] := List.filterMap_append
  have hsd : styleDirs (l ++ [i]) = styleDirs l ++ styleDirs [i] := List.filterMap_append
  have ne1 : ¬("class" = "style") := by decide
  have ne2 : ¬("style" = "class") := by decide
  cases i with
  | attr n e =>
    refine .bind (fun v hv => .pure ?_)
    obtain ⟨h1, h2, h3, h4, h5⟩ := setKey_facts ns a n v h.names
    refine ⟨?_, ?_, h3, merged_snoc O own h.merged ⟨v, hv, rfl⟩ ?_ ?_⟩
    · rw [hcd, h1]; simpa [classDirs] using h.dirs
    · rw [hsd, h2]; simpa [styleDirs] using h.sdirs
    · rw [h4]; by_cases hn : n = "class" <;> simp [lastOf, It.gives, hn]
    · rw [h5]; by_cases hn : n = "style" <;> simp [lastOf, It.gives, hn]
  | classAttr c e =>
    refine .bind (fun v hv => .pure ⟨?_, ?_, h.names, merged_snoc O own h.merged ⟨v, hv, rfl⟩ rfl ?_⟩)
    · rw [hcd]; simpa [classDirs] using h.dirs
    · rw [hsd]; simpa [styleDirs] using h.sdirs
    · simp [lastOf, It.gives]
  | styleAttr e =>
    refine .bind (fun v hv => .pure ⟨?_, ?_, h.names, merged_snoc O own h.merged ⟨v, hv, rfl⟩ ?_ rfl⟩)
    · rw [hcd]; simpa [classDirs] using h.dirs
    · rw [hsd]; simpa [styleDirs] using h.sdirs
    · simp [lastOf, It.gives]
  | classDir n e =>
    refine .bind (fun v hv => .pure ⟨?_, ?_, h.names, merged_snoc O own h.merged ⟨v, hv, rfl⟩ rfl rfl⟩)
    · rw [hcd]; exact h.dirs.snoc ⟨rfl, v, hv, rfl⟩
    · rw [hsd]; simpa [styleDirs] using h.sdirs
  | styleDir n e i =>
    refine .bind (fun v hv => .pure ⟨?_, ?_, h.names, merged_snoc O own h.merged ⟨v, hv, rfl⟩ rfl rfl⟩)
    · rw [hcd]; simpa [classDirs] using h.dirs
    · rw [hsd]; exact h.sdirs.snoc ⟨rfl, hv, rfl⟩
  | spread e =>
    refine .bind (fun v hv => .pure ?_)
    obtain ⟨h1, h2, h3, h4, h5⟩ := spread_facts ns (own v) a h.names
    refine ⟨?_, ?_, h3, merged_snoc O own h.merged ⟨v, hv, rfl⟩ ?_ h5⟩
    · rw [hcd, h1]; simpa [classDirs] using h.dirs
    · rw [hsd, h2]; simpa [styleDirs] using h.sdirs
    · rw [h4]
      show _ = ((lastOf "class" (strs (own v))).map _).or a.cls
      rw [strs_flag]
  | use r x =>
    refine .pure ⟨?_, ?_, h.names, merged_snoc O own h.merged (m := []) rfl rfl rfl⟩
    · rw [hcd]; simpa [classDirs] using h.dirs
    · rw [hsd]; simpa [styleDirs] using h.sdirs
  | attach e =>
    refine .pure ⟨?_, ?_, h.names, merged_snoc O own h.merged (m := []) rfl rfl rfl⟩
    · rw [hcd]; simpa [classDirs] using h.dirs
    · rw [hsd]; simpa [styleDirs] using h.sdirs

/-- The String of a value, for a value that is neither undefined nor null: the base of a start tag. -/
def TextOf (v : V) (s : Option String) : Prop :=
  if O.nullish v then s = none else ∃ t, s = some t ∧ Gives (O.text v) t

/-- **What a start tag is made of.** `t` has the values of the items `is`, evaluated in `env`: the directives in
    source order, each with ToBoolean of the value of its expression or with the String of its value, none
    if it is absent, under its CSS name; and the base of the class and of the style, for start tags with and without
    spread attributes: `ms.flatten` are the properties that the items give to the merged object, in source order
    (`Gave`), and the base is the last one named `class` (`style`). The class is converted with ToClassValue if the
    element is a `<svelte:element>` or has a spread attribute, and otherwise where the attribute says so. -/
structure Values (dyn : Bool) (env : Env V) (is : List (It E)) (t : Tag) : Prop where
  dirs : Each2 (fun i d => i.1 = d.1 ∧ ∃ v, Gives (O.eval env i.2) v ∧ d.2 = O.truthy v) (classDirs is) t.dirs
  sdirs : Each2 (fun i d => cssName i.1 = d.1 ∧ i.2.2 = d.2.2 ∧ ∃ v, Gives (O.eval env i.2.1) v ∧
    if O.absent v then d.2.1 = none else ∃ s, d.2.1 = some s ∧ Gives (O.text v) s) (styleDirs is) t.sdirs
  names : ∀ p ∈ t.attrs, p.1 ≠ "class" ∧ p.1 ≠ "style"
  bases : ∃ ms : List (List (String × Bool × V)), Each2 (Gave O own env) is ms ∧
    (match lastOf "class" ms.flatten with
      | none => t.base = none
      | some (c, v) => ∃ w, (if c || (dyn || is.any It.isSpread) then Gives (O.classValue v) w else w = v) ∧
          TextOf O w t.base) ∧
    match lastOf "style" ms.flatten with
      | none => t.sbase = none
      | some (_, v) => if styleDirs is ≠ [] ∧ O.truthy v = false then t.sbase = none else TextOf O v t.sbase

theorem textOpt_post (v : V) : Post (textOpt O v) (TextOf O v) := by
  unfold textOpt TextOf
  split
  · exact .pure rfl
  · exact .bind (fun s g => .pure ⟨s, rfl, g⟩)

theorem attrsText_names (ns : Ns) : ∀ l : List (String × V),
    Post (attrsText O ns l) (fun r => ∀ p ∈ r, ∃ q ∈ l, q.1 = p.1)
  | [] => .pure (by simp)
  | (n, v) :: as => by
    refine .bind (fun s _ => .bind (fun r g => .pure ?_))
    have ih := (attrsText_names ns as).gives g
    have ih' : ∀ p ∈ r, ∃ q ∈ (n, v) :: as, q.1 = p.1 := fun p hp =>
      let ⟨q, h1, h2⟩ := ih p hp; ⟨q, List.mem_cons_of_mem _ h1, h2⟩
    cases s with
    | none => exact ih'
    | some s =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ih' p hp

theorem sdirsText_post {R : String × E × Bool → String × V × Bool → Prop} : ∀ {is l}, Each2 R is l →
    Post (sdirsText O l) (Each2 (fun i d => ∃ v, R i (d.1, v, d.2.2) ∧
      if O.absent v then d.2.1 = none else ∃ s, d.2.1 = some s ∧ Gives (O.text v) s) is)
  | [], _, .nil => .pure .nil
  | i :: is, (n, v, b) :: ds, .cons h1 h2 => by
    refine .bind (fun s g => .bind (fun r gr => .pure (.cons ⟨v, h1, ?_⟩ ((sdirsText_post h2).gives gr))))
    split
    · rename_i h; rw [ite_eq_left h] at g; obtain ⟨s1, s2, e⟩ := g; cases e; rfl
    · rename_i h; rw [ite_eq_right h] at g
      have : Post (some <$> O.text v) (fun s => ∃ t, s = some t ∧ Gives (O.text v) t) :=
        .map (fun a g => ⟨a, rfl, g⟩)
      exact this.gives g

theorem Each2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β}
    (hr : Each2 R as bs) : Each2 S as bs := by
  induction hr with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h _ _ h1) ih

theorem toLower_class : "class".toLower = "class" ∧ "style".toLower = "style" := by
  have h : ∀ s : String, s.toLower.toList = s.toList.map Char.toLower := fun s => String.toList_map
  constructor <;> apply String.toList_inj.mp <;> rw [h] <;> decide

theorem evalTag_values (ns : Ns) (dyn : Bool) (env : Env V) (is : List (It E)) :
    Post (evalTag O own ns dyn env is) (Values O own dyn env is) := by
  refine .bind (fun a ga => ?_)
  have inv0 : Inv O own (dyn || is.any It.isSpread) env a is :=
    (post_fold (itemStep O own ns (dyn || is.any It.isSpread) env)
      (fun b l => Inv O own (dyn || is.any It.isSpread) env b l) (fun b l i h => item_inv O own ns _ env b l i h) is [] {}
      ⟨.nil, .nil, by simp, [], .nil, rfl, rfl⟩).gives ga
  have inv : Inv O own (dyn || is.any It.isSpread) env (if is.any It.isSpread then a.noFns O else a) is := by
    split
    · exact ⟨inv0.dirs, inv0.sdirs, fun p hp => inv0.names p (List.mem_filter.mp hp).1, inv0.merged⟩
    · exact inv0
  generalize (if is.any It.isSpread then a.noFns O else a) = a at inv
  unfold tagText
  refine .bind (fun attrs g1 => .bind (fun base g2 => .bind (fun sbase g3 => .bind (fun sdirs g4 => .pure ?_))))
  obtain ⟨ms, hms, hc, hs⟩ := inv.merged
  refine ⟨inv.dirs, ?_, ?_, ms, hms, ?_, ?_⟩
  · refine ((sdirsText_post O inv.sdirs).gives g4).imp ?_
    rintro i d ⟨v, ⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h3, v, h2, h4⟩
  · intro p hp
    obtain ⟨r, h1, h2⟩ := (attrsText_names O ns _).gives g1 p hp
    have := inv.names r h1
    rw [← h2]
    exact ⟨fun h => this.1 (by rw [h, toLower_class.1]), fun h => this.2 (by rw [h, toLower_class.2])⟩
  · dsimp only
    rw [hc] at g2
    revert g2
    cases lastOf "class" ms.flatten with
    | none => rintro ⟨s, s', e⟩; cases e; rfl
    | some p =>
      obtain ⟨c, v⟩ := p
      intro g2
      have : Post (classText O (c || (dyn || is.any It.isSpread)) v) (fun s => ∃ w,
          (if c || (dyn || is.any It.isSpread) then Gives (O.classValue v) w else w = v) ∧ TextOf O w s) := by
        unfold classText
        refine .bind (fun w hw => fun s r s' e => ⟨w, ?_, textOpt_post O w s r s' e⟩)
        split
        · rename_i h; rw [ite_eq_left h] at hw; exact hw
        · rename_i h; rw [ite_eq_right h] at hw; obtain ⟨s, s', e⟩ := hw; cases e; rfl
      exact this.gives g2
  · have hd : a.sdirs.isEmpty = true ↔ styleDirs is = [] := by
      rw [List.isEmpty_iff]; exact inv.sdirs.nil_iff
    dsimp only
    rw [hs] at g3
    revert g3
    cases lastOf "style" ms.flatten with
    | none =>
      intro g3
      have : Post (if (!a.sdirs.isEmpty && !(none : Option V).elim false O.truthy) = true then pure none
          else (none : Option V).elim (pure none) (textOpt O) : M V H (Option String)) (fun s => s = none) := by
        split <;> exact .pure rfl
      exact this.gives g3
    | some p =>
      obtain ⟨c, v⟩ := p
      intro g3
      dsimp only [Option.map] at g3 ⊢
      split
      · rename_i h
        rw [ite_eq_left (by
          have : a.sdirs.isEmpty = false := by rw [Bool.eq_false_iff]; exact fun h' => h.1 (hd.mp h')
          simp [this, h.2])] at g3
        obtain ⟨s, s', e⟩ := g3; cases e; rfl
      · rename_i h
        rw [ite_eq_right (by
          intro h'
          simp only [Bool.and_eq_true, Bool.not_eq_true', Option.elim] at h'
          exact h ⟨fun h2 => (by rw [hd.mpr h2] at h'; cases h'.1), h'.2⟩)] at g3
        exact (textOpt_post O v).gives g3

end

/-! ## Where the elements of the output come from -/

theorem elemsL_append {L : Type} : ∀ a b : List (DNode L), elemsL (a ++ b) = elemsL a ++ elemsL b
  | [], _ => rfl
  | x :: a, b => by simp only [List.cons_append, elemsL, elemsL_append a b, List.append_assoc]

theorem elemsL_blk (o : Out) : elemsL (blk o) = elemsL o := by
  unfold blk
  rw [List.cons_append]
  simp only [elemsL, elems, List.nil_append]
  rw [elemsL_append]; simp [elemsL, elems]

/-- The element comes from a start tag of the program: in some scope `env`, the start tag was evaluated to `t`,
    and the element has the attributes of `t`. -/
def Made (O : Orc E V H) (own : V → List (PKey × V)) (P : Prog E) (el : Elem) : Prop :=
  ∃ st ∈ startsP P, ∃ env t, Gives (evalTag O own st.ns st.dyn env st.items) t ∧ el.1 = st.ns ∧
    el.2.2 = attrsOut st.hash t

section
variable (O : Orc E V H) (own : V → List (PKey × V)) (P : Prog E)

/-- Every element of the output is `Made`. -/
def AllMade (o : Out) : Prop := ∀ el ∈ elemsL o, Made O own P el

variable {O own P}

theorem AllMade.nil : AllMade O own P [] := fun el h => by cases h
theorem AllMade.blk {o : Out} (h : AllMade O own P o) : AllMade O own P (blk o) := by
  intro el he; rw [elemsL_blk] at he; exact h el he
theorem AllMade.append {a b : Out} (h : AllMade O own P a) (h' : AllMade O own P b) : AllMade O own P (a ++ b) := by
  intro el he; rw [elemsL_append] at he
  exact (List.mem_append.mp he).elim (h el) (h' el)

theorem AllMade.element {ns : Ns} {tag : Str} {hash : Option String} {t : Tag} {k : Out} {dyn : Bool}
    {items : List (It E)} (hs : (⟨ns, dyn, hash, items⟩ : Start E) ∈ startsP P) {env : Env V}
    (ht : Gives (evalTag O own ns dyn env items) t) (hk : AllMade O own P k) :
    AllMade O own P [.element ns tag (attrsOut hash t) [] k] := by
  intro el he
  simp only [elemsL, elems, List.append_nil] at he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, hs, env, t, ht, rfl, rfl⟩
  · exact hk el he

theorem post_concat {α : Type} {f : α → M V H Out} (h : ∀ a, Post (f a) (AllMade O own P)) :
    ∀ l, Post (concatM f l) (AllMade O own P)
  | [] => .pure .nil
  | a :: l => .bind (fun _ g1 => .bind (fun _ g2 => .pure (((h a).gives g1).append ((post_concat h l).gives g2))))

variable (call : String → V → M V H Out → M V H Out)
  (hcall : ∀ n v ch, Post ch (AllMade O own P) → Post (call n v ch) (AllMade O own P))
include hcall

mutual
theorem made_node : ∀ (n : Nd E) (ch : M V H Out) (env : Env V), Post ch (AllMade O own P) →
    (∀ s ∈ n.starts, s ∈ startsP P) → Post (rN O own call ch env n) (AllMade O own P)
  | .text e, ch, env, hc, h => by
    refine .bind (fun v _ => .bind (fun s _ => .pure ?_))
    split
    · exact .nil
    · intro el he; simp [elemsL, elems] at he
  | .el ns t hh is ks, ch, env, hc, h =>
    .bind (fun t g => .bind (fun k g2 => .pure (.element (h _ (by simp [Nd.starts])) g
      ((made_nodes ks ch env hc (fun s hs => h s (by simp [Nd.starts, hs]))).gives g2))))
  | .dyn ns e hh is ks, ch, env, hc, h => by
    refine .bind (fun v _ => ?_)
    split
    · exact .bind (fun tag _ => .bind (fun t g => .bind (fun k g2 => .pure (.blk (.element (h _ (by simp [Nd.starts])) g
        ((made_nodes ks ch env hc (fun s hs => h s (by simp [Nd.starts, hs]))).gives g2))))))
    · exact .pure (.blk .nil)
  | .special _ _, ch, env, hc, h => .pure .nil
  | .ifb e a b, ch, env, hc, h => by
    refine .bind (fun v _ => .bind (fun o g => .pure (.blk ?_)))
    split at g
    · exact (made_nodes a ch env hc (fun s hs => h s (by simp [Nd.starts, hs]))).gives g
    · exact (made_nodes b ch env hc (fun s hs => h s (by simp [Nd.starts, hs]))).gives g
  | .each e x b f, ch, env, hc, h => by
    refine .bind (fun v _ => .bind (fun xs _ => ?_))
    split
    · exact .bind (fun o g => .pure (.blk ((made_nodes f ch env hc (fun s hs => h s (by simp [Nd.starts, hs]))).gives g)))
    · exact .bind (fun o g => .pure (.blk ((post_concat (fun y => made_nodes b ch _ hc
        (fun s hs => h s (by simp [Nd.starts, hs]))) xs).gives g)))
  | .key e b, ch, env, hc, h => .bind (fun o g => .pure (.blk ((made_nodes b ch env hc h).gives g)))
  | .comp n ps ks, ch, env, hc, h => .bind (fun _ _ => .bind (fun o g => .pure (.blk
      ((hcall _ _ _ (made_nodes ks ch env hc h)).gives g))))
  | .children, ch, env, hc, h => .bind (fun o g => .pure (.blk (hc.gives g)))
theorem made_nodes : ∀ (ns : List (Nd E)) (ch : M V H Out) (env : Env V), Post ch (AllMade O own P) →
    (∀ s ∈ startsL ns, s ∈ startsP P) → Post (rL O own call ch env ns) (AllMade O own P)
  | [], ch, env, hc, h => .pure .nil
  | n :: ns, ch, env, hc, h =>
    .bind (fun _ g1 => .bind (fun _ g2 => .pure
      (((made_node n ch env hc (fun s hs => h s (by simp [startsL, hs]))).gives g1).append
        ((made_nodes ns ch env hc (fun s hs => h s (by simp [startsL, hs]))).gives g2))))
end

omit hcall in
theorem made_comp : ∀ (f : Nat) (n : String) (v : V) (ch : M V H Out), Post ch (AllMade O own P) →
    Post (rComp O own P f n v ch) (AllMade O own P)
  | 0, n, v, ch, _ => .throw
  | f + 1, n, v, ch, hc => by
    unfold rComp
    cases hl : P.lookup n with
    | none => exact .throw
    | some c =>
      obtain ⟨k, hk⟩ := lookup_mem' hl
      exact .bind (fun env _ => made_nodes _ (fun n v ch hc => made_comp f n v ch hc) _ _ _ hc
        (fun s hs => List.mem_flatMap.mpr ⟨_, hk, hs⟩))

end

/-! ## What the HTML parser reads -/

theorem lookup_app {α β : Type} [BEq α] (a : α) : ∀ (l r : List (α × β)), (∀ p ∈ l, (a == p.1) = false) →
    (l ++ r).lookup a = r.lookup a
  | [], _, _ => rfl
  | p :: l, r, h => by
    obtain ⟨k, v⟩ := p
    rw [List.cons_append, List.lookup_cons, h _ List.mem_cons_self]
    exact lookup_app a l r (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- The `class` and the `style` attribute of the output. -/
theorem attrs_class_style {t : Tag} (hash : Option String) (h : ∀ p ∈ t.attrs, p.1 ≠ "class" ∧ p.1 ≠ "style") :
    attrOf classKey (attrsOut hash t) = toClass t.base hash t.dirs ∧
      attrOf styleKey (attrsOut hash t) = styleOut t := by
  have h1 : ∀ k : String, (∀ p ∈ t.attrs, p.1 ≠ k) →
      ∀ p ∈ t.attrs.map (fun a => (a.1.toList, a.2.toList)), (k.toList == p.1) = false := by
    intro k hk p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    rw [beq_eq_false_iff_ne]
    exact fun e => hk a ha (String.toList_inj.mp e.symm)
  have hcs : (classKey == styleKey) = false := by decide
  have hsc : (styleKey == classKey) = false := by decide
  unfold attrOf attrsOut
  constructor
  · rw [List.append_assoc, lookup_app classKey _ _ (h1 "class" (fun p hp => (h p hp).1))]
    cases toClass t.base hash t.dirs with
    | none => cases styleOut t <;> simp [List.lookup_cons, hcs]
    | some s => simp
  · rw [List.append_assoc, lookup_app styleKey _ _ (h1 "style" (fun p hp => (h p hp).2))]
    cases toClass t.base hash t.dirs <;> cases styleOut t <;> simp [List.lookup_cons, hsc]

/-- The attributes of the start tag that the HTML tokenizer reads in the text of the start tag of an element. -/
def readStart (el : Elem) : Option (List (Str × Str)) :=
  match run .data ('<' :: el.2.1 ++ serAttrs el.2.2 ++ ['>']) with
  | [.startTag _ as _] => some as
  | _ => none

/-- The tokenizer reads the attributes with their values, in every namespace. -/
theorem readStart_eq {el : Elem} (hn : nameOKU el.2.1 = true) (ha : attrsOK el.2.2 = true) :
    readStart el = some el.2.2 := by
  unfold readStart run
  rw [steps_startTag _ _ hn ha]
  split
  · rename_i h; dsimp only at h; split at h <;> · simp [eof] at h; simp [h]
  · rename_i h; exfalso
    apply h (lowerS el.2.1) el.2.2 false
    dsimp only
    split <;> simp [eof]

/-! ## class.server and style.server -/

/-- The names of the `class:` directives and the scoping class of a start tag are class names, and no two
    directives have the same name (sec-class-directive-syntax, attr.duplicate). -/
def ClassesOK (st : Start E) : Prop :=
  ((classDirs st.items).map (·.1)).Nodup ∧ (∀ d ∈ classDirs st.items, ValidName d.1) ∧ ∀ h ∈ st.hash, ValidName h

/-- **class.server**: every element of the output, in every component and at any depth, comes from a start tag `st`
    of the program with the values `t` (`Values`). In the text of its start tag the HTML parser reads a
    `class` attribute whose tokens are those of ClassTokenSet(base, directives), or none; and when the base
    has no white space, it reads none exactly when ClassTokenSet(base, directives) is empty. (With white
    space the attribute may be of white space only, which is implementation-defined.) `attrsOK` says that the
    attribute names are such as the model admits and that no value has U+0000. -/
theorem server_class (O : Orc E V H) (P : Prog E) (hP : ∀ st ∈ startsP P, ClassesOK st) (fuel : Nat) (n : String)
    (props : V) (o : Out) (ho : Gives (render O O.own P fuel n props) o) :
    ∀ el ∈ elemsL o, ∃ st ∈ startsP P, ∃ env t, Values O O.own st.dyn env st.items t ∧ (nameOKU el.2.1 = true →
      attrsOK el.2.2 = true → ∃ as, readStart el = some as ∧
      (∀ c, c ∈ attrTokens (attrOf classKey as) ↔ c ∈ tokenSet t.base st.hash t.dirs) ∧
      ((∀ s ∈ t.base, SvelteRender.Pkg14ElementDirectives03.NoWs s.toList) →
        (attrOf classKey as = none ↔ tokenSet t.base st.hash t.dirs = []))) := by
  intro el he
  obtain ⟨st, hs, env, t, ht, h1, h2⟩ := (made_comp fuel n props _ (.pure .nil)).gives ho el he
  have hv := (evalTag_values O O.own st.ns st.dyn env st.items).gives ht
  refine ⟨st, hs, env, t, hv, fun hn ha => ⟨el.2.2, readStart_eq hn ha, ?_⟩⟩
  obtain ⟨c1, c2, c3⟩ := hP st hs
  have hnames : (classDirs st.items).map (·.1) = t.dirs.map (·.1) := hv.dirs.map_eq (fun a b h => h.1)
  have hvalid : ∀ d ∈ t.dirs, ValidName d.1 := by
    intro d hd
    have : d.1 ∈ (classDirs st.items).map (·.1) := by rw [hnames]; exact List.mem_map_of_mem hd
    obtain ⟨i, hi, e⟩ := List.mem_map.mp this
    rw [← e]; exact c2 i hi
  rw [h2, (attrs_class_style st.hash hv.names).1]
  exact ⟨mem_toClass hvalid c3, fun hb => toClass_none (hnames ▸ c1) hvalid c3 hb⟩

/-- The directives of a start tag that style.server is about: the CSS names are identifiers. -/
def StylesOK (st : Start E) : Prop := ∀ d ∈ styleDirs st.items, NameOK d.1

/-- **style.server**: every element of the output with `style:` directives comes from a start tag `st` of the
    program with the values `t` (`Values`). For a base that is a well-formed declaration list and values without
    declaration-list syntax (others are implementation-defined), the HTML parser reads no `style` attribute in
    the text of the start tag exactly when StyleDeclarations(base, directives) is empty, and otherwise one
    whose value, parsed as a CSS declaration list, gives the declarations of
    StyleDeclarations(base, directives), in order and with their priorities; so the inline style is that of these
    declarations. `readDir` is a directive whose value is as CSS reads it, without comments and the white
    space around it. -/
theorem server_style (O : Orc E V H) (P : Prog E) (hP : ∀ st ∈ startsP P, StylesOK st) (fuel : Nat) (n : String)
    (props : V) (o : Out) (ho : Gives (render O O.own P fuel n props) o) (css : Css)
    (hcss : css.tok = SvelteRender.Integ.CssTok.tok) :
    ∀ el ∈ elemsL o, ∃ st ∈ startsP P, ∃ env t, Values O O.own st.dyn env st.items t ∧ (styleDirs st.items ≠ [] →
      BaseOK t.sbase → (∀ d ∈ t.sdirs, ∀ v, d.2.1 = some v → ValueOK v) → nameOKU el.2.1 = true →
      attrsOK el.2.2 = true → ∃ as, readStart el = some as ∧
      (attrOf styleKey as = none ↔ declarations css t.sbase (t.sdirs.map readDir) = []) ∧
      ∀ s, attrOf styleKey as = some s →
        SvelteRender.Integ.declsOf (css.tok s) = declarations css t.sbase (t.sdirs.map readDir)) := by
  intro el he
  obtain ⟨st, hs, env, t, ht, h1, h2⟩ := (made_comp fuel n props _ (.pure .nil)).gives ho el he
  have hv := (evalTag_values O O.own st.ns st.dyn env st.items).gives ht
  refine ⟨st, hs, env, t, hv, fun hne hb hval hn ha => ⟨el.2.2, readStart_eq hn ha, ?_⟩⟩
  have hd : t.sdirs.isEmpty = false := by
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, hv.sdirs.nil_iff]; exact hne
  rw [h2, (attrs_class_style st.hash hv.names).2]
  unfold styleOut
  rw [hd]
  refine style_text css hcss hb (fun d hd => ?_) hval
  have hnames : (styleDirs st.items).map (fun i => cssName i.1) = t.sdirs.map (·.1) := hv.sdirs.map_eq (fun a b h => h.1)
  have : d.1 ∈ (styleDirs st.items).map (fun i => cssName i.1) := by rw [hnames]; exact List.mem_map_of_mem hd
  obtain ⟨i, hi, e⟩ := List.mem_map.mp this
  rw [← e]
  exact cssName_ok (hP st hs i hi)

/-- **The document**: when the output consists of nodes that the parsing model covers (`wfList`, HTML elements and
    others whose nesting the parser keeps), parsing the text of the `body` gives exactly these nodes, so the
    elements of the document are those of `server_class` and `server_style`, with the same attributes. -/
theorem server_parse (O : Orc E V H) (P : Prog E) (fuel : Nat) (n : String) (props : V) (o : Out)
    (ho : Gives (render O O.own P fuel n props) o) (hw : wfList .html o = true) :
    ∃ html, Gives (renderHtml O O.own P fuel n props) html ∧ elemsL (parseHtml (L := Unit) html) = elemsL o := by
  obtain ⟨s, s', e⟩ := ho
  refine ⟨serList o, ⟨s, s', ?_⟩, by rw [parse_serialize o hw]⟩
  unfold renderHtml
  rw [bind_run, e]; rfl

end SvelteSSR.Pkg14ElementDirectives10
