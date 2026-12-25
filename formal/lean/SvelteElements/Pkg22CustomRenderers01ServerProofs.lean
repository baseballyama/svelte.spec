/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": the theorems about server rendering
  of programs with custom renderer components (renderer.server.renders-nothing,
  renderer.server.no-script).

  * `lRender_sRender`: the renderer with events is the one of `SvelteSSR` (`sRender`), for programs
    whose scripts do not throw.
  * `compile_irrelevant`: nothing of a custom renderer component (props, script, style sheet,
    template) changes the output, the events or the exception of any render.
  * `custom_node`: a use of a custom renderer component gives exactly the markers of a component,
    and no event.
  * `events_not_custom`: no log and no style sheet of any render comes from a custom renderer
    component.
  * `render_prune`: the events, the body and the head without the markers, and the exceptions are
    those of the program in which the custom renderer components, with their props and children, are
    deleted; `render_prune_ssr` says the same with the server model of `SvelteSSR`.
-/
import SvelteElements.Pkg22CustomRenderers01Server

namespace SvelteElements.Pkg22CustomRenderers01.Srv

open SvelteCore SvelteRender SvelteSSR

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type} {L : Type}

/-! ## The sequencing -/

theorem bind_snd {α β : Type} (x : W V α) (f : α → W V β) :
    (W.bind x f).2 = x.2.bind (fun a => (f a).2) := by
  unfold W.bind
  cases h : x.2 <;> rfl

theorem bind_lift_ok {α β : Type} (a : α) (f : α → W V β) : W.bind (lift (.ok a)) f = f a := by
  unfold W.bind lift; simp

theorem bind_lift_error {α β : Type} (e : Err V) (f : α → W V β) :
    W.bind (lift (.error e)) f = lift (.error e) := by
  unfold W.bind lift; simp

theorem bind_assoc {α β γ : Type} (x : W V α) (f : α → W V β) (g : β → W V γ) :
    W.bind (W.bind x f) g = W.bind x (fun a => W.bind (f a) g) := by
  obtain ⟨l, r⟩ := x
  cases r with
  | error e => rfl
  | ok a =>
    unfold W.bind
    simp only
    cases h : (f a).2 <;> simp [List.append_assoc]

theorem bind_ok_right {α : Type} (x : W V α) : W.bind x (fun a => lift (.ok a)) = x := by
  obtain ⟨l, r⟩ := x
  cases r <;> simp [W.bind, lift]

theorem lookup_map {K α β : Type} [BEq K] [LawfulBEq K] (f : K → α → β) (k : K) :
    ∀ l : List (K × α), (l.map fun (n, d) => (n, f n d)).lookup k = (l.lookup k).map (f k)
  | [] => rfl
  | (n, d) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    cases h : k == n with
    | true => rw [eq_of_beq h]; rfl
    | false => exact lookup_map f k l

/-! ## Agreement with `SvelteSSR` -/

section agree
variable (P : SProg) (S : SCtx V) (M : Markers)

/-- The scripts of the components of the program do not throw. -/
def ScriptsRun : Prop :=
  ∀ name d, P.comp name = some d → ∀ s, (runScript S name s d.script).2 = .ok ()

theorem toProg_comp (name : String) : P.toProg.comp name = (P.comp name).map (·.defn) :=
  lookup_map (β := CompDef) (fun (_ : String) (d : SComp) => d.defn) name P.comps

theorem addCss_snd (name : String) (o : Option String) :
    (addCss name o : W V Unit).2 = .ok () := by
  cases o <;> rfl

theorem mapW_snd {α β : Type} (f : α → W V β) (g : α → R V β) (h : ∀ a, (f a).2 = g a) :
    ∀ l, (mapW f l).2 = mapR g l
  | [] => rfl
  | a :: l => by
    simp only [mapW, mapR, bind_snd, h, mapW_snd f g h l]
    rfl

theorem propsW_snd (sc : Scope V) (name : String) (props : List (String × AVal)) :
    (propsW S sc name props).2 = propVals S sc props := by
  unfold propsW
  cases propVals S sc props <;> rfl

variable (call : Scope V → List RNode → W V (List (DNode L)))
  (call' : Scope V → List RNode → R V (List (DNode L)))
  (hcall : ∀ s ns, (call s ns).2 = call' s ns) (hs : ScriptsRun P S)
include hcall hs

theorem runComp_snd (sc : Scope V) (name : String) (d : SComp) (hd : P.comp name = some d)
    (vals : List (String × V)) (snips : List (String × Nat)) :
    (runComp S M call sc name d vals snips).2 =
      (propScope S.srv sc d.defn vals snips).bind fun s =>
        (call' s d.defn.body).bind fun c => .ok (blk1 M .comp c) := by
  unfold runComp
  simp only [bind_snd, addCss_snd, hs name d hd, hcall]
  rfl

mutual
theorem lList_snd (sc : Scope V) : ∀ ns : List RNode,
    (lList P S M call sc ns).2 = sList P.toProg S M call' sc ns
  | [] => rfl
  | n :: ns => by
    simp only [lList, sList, bind_snd, lNode_snd sc n, lList_snd sc ns]
    rfl

theorem lNode_snd (sc : Scope V) : ∀ n : RNode,
    (lNode P S M call sc n).2 = sNode P.toProg S M call' sc n
  | .text parts => rfl
  | .html e => rfl
  | .element ns tag as cs => by
    simp only [lNode, sNode, bind_snd, fun s => lList_snd s cs]
    rfl
  | .dynamic ns te as cs => by
    simp only [lNode, sNode, bind_snd]
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext v
    split
    · cases S.srv.string? v with
      | some t => simp only [bind_snd, fun s => lList_snd s cs]; rfl
      | none => rfl
    · rfl
  | .ifb t c a => by
    simp only [lNode, sNode, bind_snd]
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext v
    split
    · simp only [bind_snd, fun s => lList_snd s c]; rfl
    · simp only [bind_snd, fun s => lList_snd s a]; rfl
  | .each coll ctx idx key body fb => by
    simp only [lNode, sNode, bind_snd]
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext v
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext xs
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext scs
    split
    · simp only [bind_snd, fun s => lList_snd s fb]; rfl
    · simp only [bind_snd]
      rw [mapW_snd _ (fun s0 => do
        let s ← fragScope S.srv s0 body
        sList P.toProg S M call' s body) (by
          intro s0
          simp only [bind_snd, fun s => lList_snd s body]
          rfl)]
      rfl
  | .key e body => by
    simp only [lNode, sNode, bind_snd, fun s => lList_snd s body]
    rfl
  | .await e pend tp tb cp cb hc => by
    simp only [lNode, sNode, bind_snd]
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext v
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext st
    split
    · simp only [bind_snd, fun s => lList_snd s pend]; rfl
    · simp only [bind_snd, fun s => lList_snd s tb]
      cases tp <;> rfl
    · split
      · simp only [bind_snd, fun s => lList_snd s cb]
        cases cp <;> rfl
      · rfl
  | .snippet _ _ => rfl
  | .constTag _ _ => rfl
  | .render f args opt => by
    simp only [lNode, sNode]
    cases sc.lookup f with
    | none => cases opt <;> rfl
    | some b => cases b with
      | val v => simp only; split <;> rfl
      | snip sid clo =>
        simp only [bind_snd]
        show Except.bind _ _ = Except.bind _ _
        congr 1; funext vs
        have h : P.toProg.snip sid = P.snip sid := rfl
        rw [h]
        cases P.snip sid with
        | none => rfl
        | some d => simp only [bind_snd, hcall]; rfl
  | .comp name props snips => by
    simp only [lNode, sNode, bind_snd, propsW_snd, toProg_comp]
    show Except.bind _ _ = Except.bind _ _
    congr 1; funext vals
    cases hd : P.comp name with
    | none => rfl
    | some d => exact runComp_snd P S M call call' hcall hs sc name d hd vals snips
  | .boundary failed cs => by
    have hx : ((lift (fragScope S.srv sc cs)).bind fun s => lList P S M call s cs).2 =
        (do let s ← fragScope S.srv sc cs; sList P.toProg S M call' s cs) := by
      simp only [bind_snd, fun s => lList_snd s cs]
      rfl
    simp only [lNode, sNode]
    rw [hx]
    cases (do let s ← fragScope S.srv sc cs; sList P.toProg S M call' s cs :
        R V (List (DNode L))) with
    | ok f => rfl
    | error e => cases e with
      | model m => rfl
      | js e =>
        cases failed with
        | none => rfl
        | some sid => cases S.transformError with
          | none => rfl
          | some tf =>
            have h : P.toProg.snip sid = P.snip sid := rfl
            simp only [h]
            cases P.snip sid with
            | none => rfl
            | some d => simp only [bind_snd, hcall]; rfl
end

end agree

/-- **The renderer with events is the server renderer of `SvelteSSR`** (sec-renderinstance): for a
    program whose instance scripts do not throw, the output (or the exception) is the one of
    `SvelteSSR.sRender`. -/
theorem lRender_sRender (P : SProg) (S : SCtx V) (M : Markers) (hs : ScriptsRun P S) :
    ∀ (fuel : Nat) (sc : Scope V) (ns : List RNode),
      (lRender (L := L) P S M fuel sc ns).2 = sRender P.toProg S M fuel sc ns
  | 0, _, _ => rfl
  | n + 1, sc, ns => by
    simp only [lRender, sRender, bind_snd,
      fun s => lList_snd P S M _ _ (lRender_sRender P S M hs n) hs s ns]
    rfl

/-- The components that `compileServer` empties are those that have a String as their renderer module
    (ComponentRendererModule), so the theorems of this file are about them. -/
theorem customNames_iff (P : Project) (paths : List (String × Path)) (name : String) :
    customNames P paths name = true ↔ ∃ p c s, paths.lookup name = some p ∧
      P.file p = some (.component c) ∧ (P.rendererModule p c).2 = .ok (.module s) := by
  unfold customNames
  cases hp : paths.lookup name with
  | none => simp
  | some p => cases hf : P.file p with
    | none => simp [hf]
    | some f => cases f with
      | js es => simp [hf]
      | component c =>
        simp only [Option.bind_some, hf, Option.map_some]
        cases hm : (P.rendererModule p c).2 with
        | error e => simp [hf, hm]
        | ok m => cases m <;> simp [hf, hm, isCustom]

/-! ## Nothing of a custom renderer component is read -/

theorem compile_comp (custom : String → Bool) (P : SProg) (name : String) :
    (compileServer custom P).comp name =
      (P.comp name).map fun d => if custom name then emptyComp else d :=
  lookup_map (β := SComp) (fun (n : String) (d : SComp) => if custom n then emptyComp else d) name P.comps

/-- The program with other definitions `alt` of the custom renderer components. -/
def replaceCustom (custom : String → Bool) (alt : String → SComp) (P : SProg) : SProg :=
  { P with comps := P.comps.map fun (n, d) => (n, if custom n then alt n else d) }

/-- **renderer.server.renders-nothing, renderer.server.no-script: the custom renderer components of a
    program do not matter**: replacing the props, the script, the style sheet and the template of
    every custom renderer component by any others changes neither the body, nor the head, nor the
    logs and the style sheets, nor the exception of any render. -/
theorem compile_irrelevant (custom : String → Bool) (alt : String → SComp) (P : SProg)
    (S : SCtx V) (M : Markers) (fuel : Nat) (sc : Scope V) (ns : List RNode) :
    renderPage (L := L) (compileServer custom (replaceCustom custom alt P)) S M fuel sc ns =
      renderPage (compileServer custom P) S M fuel sc ns := by
  have : compileServer custom (replaceCustom custom alt P) = compileServer custom P := by
    unfold compileServer replaceCustom
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨n, d⟩ _
    simp only [Function.comp]
    cases custom n <;> rfl
  rw [this]

theorem runComp_empty (S : SCtx V) (M : Markers) (call : Scope V → List RNode → W V (List (DNode L)))
    (sc : Scope V) (name : String) (vals : List (String × V)) (snips : List (String × Nat)) :
    runComp S M call sc name emptyComp vals snips =
      (call [] []).bind fun c => lift (.ok (blk1 M .comp c)) := by
  unfold runComp emptyComp
  have : propScope S.srv sc { props := [], body := [] } vals snips = .ok [] := rfl
  simp only [addCss, runScript, bind_lift_ok, this]

theorem lRender_nil (P : SProg) (S : SCtx V) (M : Markers) (n : Nat) :
    lRender (L := L) P S M (n + 1) [] [] = lift (.ok []) := by
  have : fragScope S.srv [] [] = .ok [] := rfl
  simp only [lRender, this, bind_lift_ok, lList]

/-- **renderer.server.renders-nothing: only the markers of a component** (sec-hydration-markers): a
    use of a custom renderer component, whose props the parent can evaluate, gives exactly the
    comments that every component gives, with nothing between them, no log and no style sheet. -/
theorem custom_node (custom : String → Bool) (P : SProg) (S : SCtx V) (M : Markers) (n : Nat)
    (sc : Scope V) (name : String) (props : List (String × AVal)) (snips : List (String × Nat))
    (d : SComp) (hd : P.comp name = some d) (hc : custom name = true) (vals : List (String × V))
    (hv : propVals S sc props = .ok vals) :
    lNode (L := L) (compileServer custom P) S M (lRender (compileServer custom P) S M (n + 1)) sc
        (.comp name props snips) =
      ([], .ok [.comment (M.opening .comp), .comment M.sep, .comment M.close]) := by
  simp only [lNode, propsW, hv, bind_lift_ok, compile_comp, hd, hc, Option.map_some, ↓reduceIte,
    runComp_empty, lRender_nil]
  rfl

/-! ## No event comes from a custom renderer component -/

/-- An event that the program can give: a log of a component with a script, the style sheet of a
    component, or a failed evaluation of props. -/
def EvOk (P : SProg) : Ev → Prop
  | .log n _ => ∃ d, P.comp n = some d ∧ d.script ≠ []
  | .css n s => ∃ d, P.comp n = some d ∧ d.css = some s
  | .threw _ => True

/-- Every event of a result can come from the program. -/
def Evs {α : Type} (P : SProg) (x : W V α) : Prop := ∀ e ∈ x.1, EvOk P e

theorem evs_lift {α : Type} (P : SProg) (r : R V α) : Evs P (lift r) := by
  intro e he; cases he

theorem evs_bind {α β : Type} {P : SProg} {x : W V α} {f : α → W V β} (hx : Evs P x)
    (hf : ∀ a, Evs P (f a)) : Evs P (W.bind x f) := by
  unfold W.bind Evs
  intro e he
  cases h : x.2 with
  | error er => rw [h] at he; exact hx e he
  | ok a =>
    rw [h] at he
    rcases List.mem_append.mp he with he | he
    · exact hx e he
    · exact hf a e he

theorem evs_mapW {α β : Type} {P : SProg} {f : α → W V β} (hf : ∀ a, Evs P (f a)) :
    ∀ l, Evs P (mapW f l)
  | [] => evs_lift P _
  | a :: l => evs_bind (hf a) fun _ => evs_bind (evs_mapW hf l) fun _ => evs_lift P _

section events
variable (P : SProg) (S : SCtx V) (M : Markers)
  (call : Scope V → List RNode → W V (List (DNode L))) (hcall : ∀ s ns, Evs P (call s ns))

theorem evs_script (name : String) (d : SComp) (hd : P.comp name = some d) (s : Scope V) :
    ∀ es, (es ≠ [] → d.script ≠ []) → Evs P (runScript S name s es)
  | [], _ => evs_lift P _
  | e :: es, h => by
    unfold runScript
    split
    · refine evs_bind ?_ fun _ => evs_script name d hd s es fun _ => h (by simp)
      intro ev hev
      simp only [List.mem_singleton] at hev
      subst hev
      exact ⟨d, hd, h (by simp)⟩
    · intro ev hev; cases hev

include hcall

theorem evs_comp (sc : Scope V) (name : String) (d : SComp) (hd : P.comp name = some d)
    (vals : List (String × V)) (snips : List (String × Nat)) :
    Evs P (runComp S M call sc name d vals snips) := by
  unfold runComp
  refine evs_bind ?_ fun _ => evs_bind (evs_lift P _) fun _ =>
    evs_bind (evs_script P S name d hd _ _ id) fun _ => evs_bind (hcall _ _) fun _ => evs_lift P _
  unfold addCss
  cases hc : d.css with
  | none => exact evs_lift P _
  | some s =>
    intro ev hev
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨d, hd, hc⟩

mutual
theorem evs_list (sc : Scope V) : ∀ ns : List RNode, Evs P (lList P S M call sc ns)
  | [] => evs_lift P _
  | n :: ns => evs_bind (evs_node sc n) fun _ => evs_bind (evs_list sc ns) fun _ => evs_lift P _

theorem evs_node (sc : Scope V) : ∀ n : RNode, Evs P (lNode P S M call sc n)
  | .text _ => evs_lift P _
  | .html _ => evs_lift P _
  | .element _ _ _ cs => evs_bind (evs_lift P _) fun _ => evs_bind (evs_lift P _) fun s =>
      evs_bind (evs_list s cs) fun _ => evs_lift P _
  | .dynamic _ _ _ cs => by
    refine evs_bind (evs_lift P _) fun v => ?_
    split
    · split
      · exact evs_bind (evs_lift P _) fun _ => evs_bind (evs_lift P _) fun s =>
          evs_bind (evs_list s cs) fun _ => evs_lift P _
      · exact evs_lift P _
    · exact evs_lift P _
  | .ifb _ c a => by
    refine evs_bind (evs_lift P _) fun v => ?_
    split
    · exact evs_bind (evs_lift P _) fun s => evs_bind (evs_list s c) fun _ => evs_lift P _
    · exact evs_bind (evs_lift P _) fun s => evs_bind (evs_list s a) fun _ => evs_lift P _
  | .each _ _ _ _ body fb => by
    refine evs_bind (evs_lift P _) fun v => evs_bind (evs_lift P _) fun xs =>
      evs_bind (evs_lift P _) fun scs => ?_
    split
    · exact evs_bind (evs_lift P _) fun s => evs_bind (evs_list s fb) fun _ => evs_lift P _
    · exact evs_bind (evs_mapW (fun _ => evs_bind (evs_lift P _) fun s => evs_list s body) _)
        fun _ => evs_lift P _
  | .key _ body => evs_bind (evs_lift P _) fun s => evs_bind (evs_list s body) fun _ => evs_lift P _
  | .await _ pend _ tb _ cb _ => by
    refine evs_bind (evs_lift P _) fun v => evs_bind (evs_lift P _) fun st => ?_
    split
    · exact evs_bind (evs_lift P _) fun s => evs_bind (evs_list s pend) fun _ => evs_lift P _
    · exact evs_bind (evs_lift P _) fun _ => evs_bind (evs_lift P _) fun s =>
        evs_bind (evs_list s tb) fun _ => evs_lift P _
    · split
      · exact evs_bind (evs_lift P _) fun _ => evs_bind (evs_lift P _) fun s =>
          evs_bind (evs_list s cb) fun _ => evs_lift P _
      · exact evs_lift P _
  | .snippet _ _ => evs_lift P _
  | .constTag _ _ => evs_lift P _
  | .render f args opt => by
    unfold lNode
    split
    · refine evs_bind (evs_lift P _) fun vs => ?_
      split
      · exact evs_bind (evs_lift P _) fun _ => evs_bind (hcall _ _) fun _ => evs_lift P _
      · exact evs_lift P _
    · split <;> exact evs_lift P _
    · split <;> exact evs_lift P _
  | .comp name props _ => by
    have hp : Evs P (propsW S sc name props) := by
      unfold propsW
      split
      · exact evs_lift P _
      · intro ev hev
        simp only [List.mem_singleton] at hev
        subst hev
        trivial
    refine evs_bind hp fun vals => ?_
    split
    · rename_i d hd; exact evs_comp P S M call hcall sc name d hd _ _
    · exact evs_lift P _
  | .boundary failed cs => by
    have hx : Evs P ((lift (fragScope S.srv sc cs)).bind fun s => lList P S M call s cs) :=
      evs_bind (evs_lift P _) fun s => evs_list s cs
    unfold lNode
    simp only
    split
    · exact hx
    · split
      · split
        · exact evs_bind (α := Unit) hx fun _ => evs_bind (evs_lift P _) fun _ =>
            evs_bind (evs_lift P _) fun _ => evs_bind (hcall _ _) fun _ => evs_lift P _
        · exact hx
      · exact hx
    · exact hx
end

end events

theorem evs_render (P : SProg) (S : SCtx V) (M : Markers) : ∀ (fuel : Nat) (sc : Scope V)
    (ns : List RNode), Evs P (lRender (L := L) P S M fuel sc ns)
  | 0, _, _ => evs_lift P _
  | n + 1, _, ns => evs_bind (evs_lift P _) fun s =>
      evs_list P S M _ (evs_render P S M n) s ns

/-- **renderer.server.no-script: the instance script of a custom renderer component never runs on the
    server** (and it adds no style sheet): every log and every style sheet of a render comes from a
    component that is not a custom renderer component, for every program, scope, fuel and markers,
    also when the render ends with an exception. -/
theorem events_not_custom (custom : String → Bool) (P : SProg) (S : SCtx V) (M : Markers)
    (fuel : Nat) (sc : Scope V) (ns : List RNode) (e : Ev)
    (he : e ∈ (renderPage (L := L) (compileServer custom P) S M fuel sc ns).1)
    (ho : e.own = true) : custom e.comp = false := by
  have h : Evs (compileServer custom P)
      (renderPage (L := L) (compileServer custom P) S M fuel sc ns) :=
    evs_bind (evs_render _ S M fuel sc ns) fun _ => evs_lift _ _
  have hcomp : ∀ n d, (compileServer custom P).comp n = some d → (d.script ≠ [] ∨ d.css ≠ none) →
      custom n = false := by
    intro n d hd hk
    rw [compile_comp] at hd
    cases hc : custom n with
    | false => rfl
    | true =>
      exfalso
      simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at hd
      obtain ⟨_, -, rfl⟩ := hd
      rcases hk with hk | hk <;> exact hk rfl
  have hev := h e he
  cases e with
  | log n t => obtain ⟨d, hd, hk⟩ := hev; exact hcomp n d hd (.inl hk)
  | css n s => obtain ⟨d, hd, hk⟩ := hev; exact hcomp n d hd (.inr (by rw [hk]; simp))
  | threw n => cases ho

/-! ## The program without its custom renderer components -/

/-- Two results that agree: the first exhausted its recursion bound, or both have the same events
    and related values or the same exception. -/
def Agree {α β : Type} (Q : α → β → Prop) (a : W V α) (b : W V β) : Prop :=
  a.2 = .error fuelErr ∨ (a.1 = b.1 ∧
    ((∃ x y, a.2 = .ok x ∧ b.2 = .ok y ∧ Q x y) ∨ ∃ e, a.2 = .error e ∧ b.2 = .error e))

/-- A parent threw while it evaluated the props for a custom renderer component: an error of the DOM
    content, which is not there any more when the component is deleted. -/
def PropsThrew {α : Type} (custom : String → Bool) (a : W V α) : Prop :=
  ∃ n, custom n = true ∧ Ev.threw n ∈ a.1

/-- `Agree`, unless the props of a custom renderer component threw in the first result. -/
def Rel {α β : Type} (custom : String → Bool) (Q : α → β → Prop) (a : W V α) (b : W V β) : Prop :=
  PropsThrew custom a ∨ Agree Q a b

section rel
variable {custom : String → Bool}

theorem rel_ok {α β : Type} {Q : α → β → Prop} {x : α} {y : β} (h : Q x y) :
    Rel (V := V) custom Q (lift (.ok x)) (lift (.ok y)) :=
  .inr (.inr ⟨rfl, .inl ⟨x, y, rfl, rfl, h⟩⟩)

theorem rel_err {α β : Type} {Q : α → β → Prop} (l : List Ev) (e : Err V) :
    Rel custom Q ((l, .error e) : W V α) ((l, .error e) : W V β) :=
  .inr (.inr ⟨rfl, .inr ⟨e, rfl, rfl⟩⟩)

theorem rel_same {α : Type} (r : R V α) : Rel custom (fun x y => x = y) (lift r) (lift r) := by
  cases r with
  | ok a => exact rel_ok rfl
  | error e => exact rel_err [] e

theorem rel_bind {α β α' β' : Type} {Q : α → β → Prop} {Q' : α' → β' → Prop} {a : W V α}
    {b : W V β} {f : α → W V α'} {g : β → W V β'} (h : Rel custom Q a b)
    (hf : ∀ x y, Q x y → Rel custom Q' (f x) (g y)) : Rel custom Q' (W.bind a f) (W.bind b g) := by
  obtain ⟨la, ra⟩ := a
  obtain ⟨lb, rb⟩ := b
  rcases h with ⟨n, hc, hn⟩ | h | ⟨hl, ⟨x, y, hx, hy, hq⟩ | ⟨e, hx, hy⟩⟩
  · refine .inl ⟨n, hc, ?_⟩
    unfold W.bind
    split
    · exact List.mem_append.mpr (.inl hn)
    · exact hn
  · simp only at h; subst h; exact .inr (.inl rfl)
  · simp only at hl hx hy; subst hl; subst hx; subst hy
    rcases hf x y hq with ⟨n, hc, hn⟩ | h | ⟨hl, ⟨u, v, hu, hv, hq'⟩ | ⟨e, hu, hv⟩⟩
    · exact .inl ⟨n, hc, List.mem_append.mpr (.inr hn)⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by simp only [W.bind, hl], .inl ⟨u, v, hu, hv, hq'⟩⟩)
    · exact .inr (.inr ⟨by simp only [W.bind, hl], .inr ⟨e, hu, hv⟩⟩)
  · simp only at hl hx hy; subst hl; subst hx; subst hy
    exact .inr (.inr ⟨rfl, .inr ⟨e, rfl, rfl⟩⟩)

/-- A result agrees with itself. -/
theorem rel_eq {α : Type} (w : W V α) : Rel custom (fun x y => x = y) w w := by
  obtain ⟨l, r⟩ := w
  cases r with
  | ok a => exact .inr (.inr ⟨rfl, .inl ⟨a, a, rfl, rfl, rfl⟩⟩)
  | error e => exact rel_err _ _

/-- Sequencing after the same computation. -/
theorem rel_bind_same {α α' β' : Type} {Q' : α' → β' → Prop} (r : R V α) {f : α → W V α'}
    {g : α → W V β'} (hf : ∀ x, Rel custom Q' (f x) (g x)) :
    Rel custom Q' (W.bind (lift r) f) (W.bind (lift r) g) :=
  rel_bind (rel_same r) fun x _ h => h ▸ hf x

/-- The same nodes when the comments (the hydration markers) are left out
    (ssr.output.markers). -/
def SameNodes (x y : List (DNode L)) : Prop :=
  (normList x : List (DNode Unit)) = normList y

theorem same_blk1 (M : Markers) (b b' : Branch) {x y : List (DNode L)} (h : SameNodes x y) :
    SameNodes (blk1 M b x) (blk1 M b' y) := by
  unfold SameNodes at h ⊢
  simp only [normList_blk1, h]

theorem rel_mapW {α : Type} {f g : α → W V (List (DNode L))} (h : ∀ a, Rel custom SameNodes (f a) (g a)) :
    ∀ l, Rel custom (fun xs ys => SameNodes (L := L) xs.flatten ys.flatten) (mapW f l) (mapW g l)
  | [] => rel_ok rfl
  | a :: l => rel_bind (h a) fun x y hxy => rel_bind (rel_mapW h l) fun xs ys hs => rel_ok (by
      unfold SameNodes at hxy hs ⊢
      simp only [List.flatten_cons, normList_append, hxy, hs])

end rel

theorem constBinds_prune (custom : String → Bool) (C : RCtx V) : ∀ (ns : List RNode) (sc : Scope V),
    constBinds C sc (pruneL custom ns) = constBinds C sc ns
  | [], _ => rfl
  | n :: ns, sc => by
    have ih := fun s => constBinds_prune custom C ns s
    cases n with
    | constTag p e => simp [pruneL, pruneN, constBinds, ih]
    | comp name props snips =>
      cases h : custom name <;> simp [pruneL, pruneN, constBinds, ih, h]
    | _ => simp [pruneL, pruneN, constBinds, ih]

theorem snippetBinds_prune (custom : String → Bool) (sc : Scope V) : ∀ ns : List RNode,
    snippetBinds sc (pruneL custom ns) = snippetBinds sc ns
  | [] => rfl
  | n :: ns => by
    have ih := snippetBinds_prune custom sc ns
    cases n with
    | comp name props snips =>
      cases h : custom name <;> simp [pruneL, pruneN, snippetBinds, ih, h]
    | _ => simp [pruneL, pruneN, snippetBinds, ih]

/-- Deleting component elements does not change what a fragment declares. -/
theorem fragScope_prune (custom : String → Bool) (C : RCtx V) (sc : Scope V) (ns : List RNode) :
    fragScope C sc (pruneL custom ns) = fragScope C sc ns := by
  unfold fragScope
  simp only [constBinds_prune, snippetBinds_prune]

theorem rel_bind_id {custom : String → Bool} (r : R V (List (DNode L))) : Rel custom (SameNodes (L := L)) (lift r) (lift r) := by
  cases r with
  | ok a => exact rel_ok rfl
  | error e => exact rel_err [] e

/-- Text runs and HTML tags do not read the program. -/
theorem rel_text_html {custom : String → Bool} (S : SCtx V) (M : Markers) (P P' : SvelteRender.Prog) (sc : Scope V)
    (n : RNode) (hn : (match n with | .text _ => true | .html _ => true | _ => false) = true) :
    Rel (V := V) custom (SameNodes (L := L)) (lift (sNode P S M (fun _ _ => .ok []) sc n))
      (lift (sNode P' S M (fun _ _ => .ok []) sc n)) := by
  have h : sNode (L := L) P S M (fun _ _ => .ok []) sc n =
      sNode P' S M (fun _ _ => .ok []) sc n := by
    cases n with
    | text _ => rfl
    | html _ => rfl
    | _ => cases hn
  rw [h]
  exact rel_bind_id _

section prune
variable (custom : String → Bool) (P : SProg) (S : SCtx V) (M : Markers)

/-- The custom renderer components used in a fragment are components of the program. -/
def KnownL (ns : List RNode) : Prop :=
  ∀ u ∈ usesL custom ns, (P.comp u.1).isSome = true

/-- `KnownL` for one node. -/
def KnownN (n : RNode) : Prop :=
  ∀ u ∈ usesN custom n, (P.comp u.1).isSome = true

/-- `KnownL` for every component and snippet of the program. -/
def KnownProg : Prop :=
  (∀ name d, P.comp name = some d → KnownL custom P d.defn.body) ∧
    (∀ sid d, P.snip sid = some d → KnownL custom P d.body)

theorem prune_comp (name : String) : (pruneProg custom P).comp name =
    (P.comp name).map fun d =>
      { d with defn := { d.defn with body := pruneL custom d.defn.body } } :=
  lookup_map (β := SComp) (fun (_ : String) (d : SComp) =>
    { d with defn := { d.defn with body := pruneL custom d.defn.body } }) name P.comps

theorem prune_snip (sid : Nat) : (pruneProg custom P).snip sid =
    (P.snip sid).map fun d => { d with body := pruneL custom d.body } :=
  lookup_map (β := SnipDef) (fun (_ : Nat) (d : SnipDef) => { d with body := pruneL custom d.body }) sid P.snippets

variable (call call' : Scope V → List RNode → W V (List (DNode L)))

theorem lList_append (Q : SProg) (sc : Scope V) : ∀ a b : List RNode,
    lList Q S M call sc (a ++ b) =
      (lList Q S M call sc a).bind fun x => (lList Q S M call sc b).bind fun y => lift (.ok (x ++ y))
  | [], b => by simp only [List.nil_append, lList, bind_lift_ok, bind_ok_right]
  | n :: a, b => by
    simp only [List.cons_append, lList, lList_append Q sc a b, bind_assoc, bind_lift_ok,
      List.append_assoc]

theorem lList_single (Q : SProg) (sc : Scope V) (n : RNode) :
    lList Q S M call sc [n] = lNode Q S M call sc n := by
  simp only [lList, bind_lift_ok, List.append_nil, bind_ok_right]

variable (hcall : ∀ s body, KnownL custom P body →
    Rel custom SameNodes (call s body) (call' s (pruneL custom body)))
  (hempty : call [] [] = lift (.ok []) ∨ (call [] []).2 = .error fuelErr)
  (hP : KnownProg custom P)
include hcall hempty hP

mutual
theorem prune_list (sc : Scope V) : ∀ ns : List RNode, KnownL custom P ns →
    Rel custom SameNodes (lList (compileServer custom P) S M call sc ns)
      (lList (pruneProg custom P) S M call' sc (pruneL custom ns))
  | [], _ => rel_ok rfl
  | n :: ns, hq => by
    simp only [pruneL, lList_append, lList]
    refine rel_bind (prune_node sc n fun u hu => hq u (by simp [usesL, hu])) fun x y hxy =>
      rel_bind (prune_list sc ns fun u hu => hq u (by simp [usesL, hu])) fun x' y' hxy' => rel_ok ?_
    unfold SameNodes at hxy hxy' ⊢
    simp only [normList_append, hxy, hxy']

/-- `prune_list` for a fragment rendered in its own scope. -/
theorem prune_frag (sc : Scope V) (ns : List RNode) (hq : KnownL custom P ns) :
    Rel custom SameNodes
      ((lift (fragScope S.srv sc ns)).bind fun s => lList (compileServer custom P) S M call s ns)
      ((lift (fragScope S.srv sc (pruneL custom ns))).bind fun s =>
        lList (pruneProg custom P) S M call' s (pruneL custom ns)) := by
  rw [fragScope_prune]
  exact rel_bind_same _ fun s => prune_list s ns hq

theorem prune_node (sc : Scope V) : ∀ n : RNode, KnownN custom P n →
    Rel custom SameNodes (lNode (compileServer custom P) S M call sc n)
      (lList (pruneProg custom P) S M call' sc (pruneN custom n))
  | .text parts, _ => by
    simp only [pruneN, lList_single, lNode]
    show Rel custom _ (lift (sNode _ S M _ sc (.text parts))) (lift (sNode _ S M _ sc (.text parts)))
    exact rel_text_html S M _ _ sc (.text parts) rfl
  | .html e, _ => by
    simp only [pruneN, lList_single, lNode]
    exact rel_text_html S M _ _ sc (.html e) rfl
  | .element ns tag as cs, hq => by
    simp only [pruneN, lList_single, lNode]
    refine rel_bind_same _ fun d => ?_
    rw [← bind_assoc, ← bind_assoc]
    refine rel_bind (prune_frag sc cs hq) fun x y hxy => rel_ok ?_
    unfold SameNodes at hxy ⊢
    simp only [normList, normNode, hxy]
  | .dynamic ns te as cs, hq => by
    simp only [pruneN, lList_single, lNode]
    refine rel_bind_same _ fun v => ?_
    split
    · split
      · refine rel_bind_same _ fun d => ?_
        rw [← bind_assoc, ← bind_assoc]
        refine rel_bind (prune_frag sc cs hq) fun x y hxy => rel_ok ?_
        unfold SameNodes at hxy ⊢
        simp only [normList_blk1, normList, normNode, hxy]
      · exact rel_err _ _
    · exact rel_ok rfl
  | .ifb t c a, hq => by
    simp only [pruneN, lList_single, lNode]
    refine rel_bind_same _ fun v => ?_
    split
    · rw [← bind_assoc, ← bind_assoc]
      exact rel_bind (prune_frag sc c fun u hu => hq u (by simp [usesN, hu])) fun x y hxy =>
        rel_ok (same_blk1 M _ _ hxy)
    · rw [← bind_assoc, ← bind_assoc]
      exact rel_bind (prune_frag sc a fun u hu => hq u (by simp [usesN, hu])) fun x y hxy =>
        rel_ok (same_blk1 M _ _ hxy)
  | .each coll ctx idx key body fb, hq => by
    simp only [pruneN, lList_single, lNode]
    refine rel_bind_same _ fun v => rel_bind_same _ fun xs => rel_bind_same _ fun scs => ?_
    split
    · rw [← bind_assoc, ← bind_assoc]
      exact rel_bind (prune_frag sc fb fun u hu => hq u (by simp [usesN, hu])) fun x y hxy =>
        rel_ok (same_blk1 M _ _ hxy)
    · refine rel_bind (rel_mapW (fun s0 => prune_frag s0 body fun u hu => hq u (by simp [usesN, hu])) scs)
        fun x y hxy => rel_ok ?_
      unfold SameNodes at hxy ⊢
      simp only [normList_rootOut, normList_itemsOut, hxy]
  | .key e body, hq => by
    simp only [pruneN, lList_single, lNode]
    rw [← bind_assoc, ← bind_assoc]
    exact rel_bind (prune_frag sc body hq) fun x y hxy => rel_ok (same_blk1 M _ _ hxy)
  | .await e pend tp tb cp cb hc, hq => by
    simp only [pruneN, lList_single, lNode]
    refine rel_bind_same _ fun v => rel_bind_same _ fun st => ?_
    split
    · rw [← bind_assoc, ← bind_assoc]
      exact rel_bind (prune_frag sc pend fun u hu => hq u (by simp [usesN, hu])) fun x y hxy =>
        rel_ok (same_blk1 M _ _ hxy)
    · refine rel_bind_same _ fun bs => ?_
      rw [← bind_assoc, ← bind_assoc]
      exact rel_bind (prune_frag _ tb fun u hu => hq u (by simp [usesN, hu])) fun x y hxy =>
        rel_ok (same_blk1 M _ _ hxy)
    · split
      · refine rel_bind_same _ fun bs => ?_
        rw [← bind_assoc, ← bind_assoc]
        exact rel_bind (prune_frag _ cb fun u hu => hq u (by simp [usesN, hu])) fun x y hxy =>
          rel_ok (same_blk1 M _ _ hxy)
      · exact rel_err _ _
  | .snippet _ _, _ => by
    simp only [pruneN, lList_single, lNode]; exact rel_ok rfl
  | .constTag _ _, _ => by
    simp only [pruneN, lList_single, lNode]; exact rel_ok rfl
  | .render f args opt, _ => by
    simp only [pruneN, lList_single, lNode]
    cases sc.lookup f with
    | none => cases opt <;> first | exact rel_ok rfl | exact rel_err _ _
    | some b => cases b with
      | val v => simp only; split <;> first | exact rel_ok rfl | exact rel_err _ _
      | snip sid clo =>
        refine rel_bind_same _ fun vs => ?_
        have h1 : (compileServer custom P).snip sid = P.snip sid := rfl
        rw [h1, prune_snip]
        cases hs : P.snip sid with
        | none => exact rel_err _ _
        | some d =>
          simp only [Option.map_some]
          refine rel_bind_same _ fun s => ?_
          exact rel_bind (hcall s d.body (hP.2 sid d hs)) fun x y hxy =>
            rel_ok (same_blk1 M _ _ hxy)
  | .comp name props snips, hq => by
    cases hc : custom name with
    | true =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hq (name, props) (by simp [usesN, hc]))
      simp only at hd
      cases hv : propVals S sc props with
      | error e =>
        exact .inl ⟨name, hc, by simp [lNode, propsW, hv, W.bind]⟩
      | ok vals =>
        simp only [pruneN, hc, ↓reduceIte, lList, lNode, propsW, hv, bind_lift_ok, compile_comp, hd,
          Option.map_some, runComp_empty]
        rcases hempty with h | h
        · rw [h, bind_lift_ok]
          exact rel_ok rfl
        · exact .inr (.inl (by rw [bind_snd, h]; rfl))
    | false =>
      simp only [pruneN, hc, Bool.false_eq_true, ↓reduceIte, lList_single, lNode, compile_comp,
        prune_comp]
      refine rel_bind (rel_eq _) fun vals _ h => h ▸ ?_
      cases hd : P.comp name with
      | none => exact rel_err _ _
      | some d =>
        simp only [Option.map_some, runComp]
        refine rel_bind (rel_eq _) fun _ _ _ => rel_bind_same _ fun s => ?_
        refine rel_bind (rel_eq _) fun _ _ _ => ?_
        exact rel_bind (hcall s d.defn.body (hP.1 name d hd)) fun x y hxy =>
          rel_ok (same_blk1 M _ _ hxy)
  | .boundary failed cs, hq => by
    simp only [pruneN, lList_single, lNode]
    have h := prune_frag sc cs hq
    revert h
    generalize ((lift (fragScope S.srv sc cs)).bind fun s =>
      lList (compileServer custom P) S M call s cs) = a
    generalize ((lift (fragScope S.srv sc (pruneL custom cs))).bind fun s =>
        lList (pruneProg custom P) S M call' s (pruneL custom cs)) = b
    intro h
    obtain ⟨la, ra⟩ := a
    obtain ⟨lb, rb⟩ := b
    rcases h with ⟨n, hc, hn⟩ | h | ⟨hl, ⟨x, y, hx, hy, hxy⟩ | ⟨e, hx, hy⟩⟩
    · refine .inl ⟨n, hc, ?_⟩
      simp only at hn ⊢
      split
      · exact hn
      · split
        · split
          · unfold W.bind; exact List.mem_append.mpr (.inl hn)
          · exact hn
        · exact hn
      · exact hn
    · simp only at h; subst h; exact .inr (.inl rfl)
    · simp only at hl hx hy; subst hl; subst hx; subst hy
      exact .inr (.inr ⟨rfl, .inl ⟨_, _, rfl, rfl, same_blk1 M _ _ hxy⟩⟩)
    · simp only at hl hx hy; subst hl; subst hx; subst hy
      cases e with
      | model m => exact rel_err _ _
      | js e =>
        cases failed with
        | none => exact rel_err _ _
        | some sid => cases S.transformError with
          | none => exact rel_err _ _
          | some tf =>
            have h1 : (compileServer custom P).snip sid = P.snip sid := rfl
            simp only [h1, prune_snip]
            cases hs : P.snip sid with
            | none => exact rel_err _ _
            | some d =>
              simp only [Option.map_some]
              refine rel_bind (Q := fun _ _ => True) (.inr (.inr ⟨rfl, .inl ⟨(), (), rfl, rfl, trivial⟩⟩))
                fun _ _ _ => rel_bind_same _ fun e' => rel_bind_same _ fun s => ?_
              exact rel_bind (hcall s d.body (hP.2 sid d hs)) fun x y hxy =>
                rel_ok (same_blk1 M _ _ hxy)
end

end prune

/-- **renderer.server.renders-nothing, renderer.server.no-script, for a fragment**: with fuel, the
    server output of a fragment of the compiled program has the events, the nodes without markers and
    the exception of the same fragment, without its custom renderer components, in the program
    without them. -/
theorem lRender_prune (custom : String → Bool) (P : SProg) (S : SCtx V) (M : Markers)
    (hP : KnownProg custom P) : ∀ (fuel : Nat) (sc : Scope V) (ns : List RNode),
      KnownL custom P ns →
      Rel custom (SameNodes (L := L)) (lRender (compileServer custom P) S M fuel sc ns)
        (lRender (pruneProg custom P) S M fuel sc (pruneL custom ns))
  | 0, _, _, _ => .inr (.inl rfl)
  | n + 1, sc, ns, hq => by
    have hempty : lRender (L := L) (compileServer custom P) S M n [] [] = lift (.ok []) ∨
        (lRender (L := L) (compileServer custom P) S M n [] []).2 = .error fuelErr := by
      cases n with
      | zero => exact .inr rfl
      | succ n => exact .inl (lRender_nil _ S M n)
    exact prune_frag custom P S M _ _ (fun s body h => lRender_prune custom P S M hP n s body h)
      hempty hP sc ns hq

/-! ## The body and the head -/

mutual
theorem dStrip_norm : ∀ x : DNode L,
    (normList (dStrip x) : List (DNode Unit)) = dStripL (normNode x)
  | .text d => by
    unfold dStrip normNode
    cases h : d.isEmpty <;> simp [normList, normNode, h, dStripL, dStrip]
  | .comment d => rfl
  | .raw h => rfl
  | .element ns n as ls cs => by
    unfold dStrip normNode
    cases h : dSpecial n <;>
      simp [normList, normNode, dStripL, dStrip, h, dStripL_norm cs]

/-- Removing the special elements and the markers commute. -/
theorem dStripL_norm : ∀ xs : List (DNode L),
    (normList (dStripL xs) : List (DNode Unit)) = dStripL (normList xs)
  | [] => rfl
  | x :: xs => by
    simp only [dStripL, normList, normList_append, dStripL_append, dStrip_norm x, dStripL_norm xs]
end

mutual
theorem dSpecials_norm : ∀ x : DNode L,
    dSpecialsL (normNode x : List (DNode Unit)) = (dSpecials x).map fun p => (p.1, normList p.2)
  | .text d => by
    unfold normNode
    cases d.isEmpty <;> rfl
  | .comment d => rfl
  | .raw h => rfl
  | .element ns n as ls cs => by
    simp only [normNode, dSpecialsL, dSpecials, dSpecialsL_norm cs, List.append_nil]
    cases dSpecial n <;> simp

/-- The special elements of the nodes without markers. -/
theorem dSpecialsL_norm : ∀ xs : List (DNode L),
    dSpecialsL (normList xs : List (DNode Unit)) =
      (dSpecialsL xs).map fun p => (p.1, normList p.2)
  | [] => rfl
  | x :: xs => by
    simp only [dSpecialsL, normList, dSpecialsL_append, List.map_append, dSpecials_norm x,
      dSpecialsL_norm xs]
end

theorem dHeadL_norm (M : Markers) (xs : List (DNode L)) :
    (normList (dHeadL M xs) : List (DNode Unit)) =
      ((dSpecialsL (normList xs : List (DNode Unit))).filter (fun x => x.1 == headName)).flatMap
        fun x => dStripL x.2 := by
  rw [dSpecialsL_norm]
  unfold dHeadL
  induction dSpecialsL xs with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p.1 == headName with
    | true => simp [normList_append, normList_blk1, dStripL_norm, ih]
    | false => simpa using ih

/-- **renderer.server.renders-nothing, renderer.server.no-script**: for every program, every set
    `custom` of custom renderer components, every page and scope: the events of the render (the logs of
    the instance scripts, in order, and the style sheets of the head) are those of the program in
    which the custom renderer components are deleted from every template, with their props and
    children; and either both renders end with the same exception, or the body and the head are the
    same without the markers (comments, ssr.output.markers). So a custom renderer component
    contributes nothing, none of its descendants is rendered and no script of them runs, and the DOM
    content around it is rendered normally.

    `hP` and `hq`: the custom renderer components that are used exist. `ht`: in this render, no parent
    threw while it evaluated the props for a custom renderer component; the props may be any
    expressions. The first alternative of `Agree` is an exhausted recursion bound. -/
theorem render_prune (custom : String → Bool) (P : SProg) (S : SCtx V) (M : Markers)
    (hP : KnownProg custom P) (fuel : Nat) (sc : Scope V) (ns : List RNode)
    (hq : KnownL custom P ns)
    (ht : ∀ n, custom n = true →
      Ev.threw n ∉ (renderPage (L := L) (compileServer custom P) S M fuel sc ns).1) :
    Agree (fun a b => SameNodes (L := L) a.1 b.1 ∧ SameNodes a.2 b.2)
      (renderPage (compileServer custom P) S M fuel sc ns)
      (renderPage (pruneProg custom P) S M fuel sc (pruneL custom ns)) := by
  refine Or.resolve_left (?_ : Rel custom _ _ _) fun ⟨n, hc, hn⟩ => ht n hc hn
  refine rel_bind (lRender_prune custom P S M hP fuel sc ns hq) fun x y hxy => rel_ok ⟨?_, ?_⟩
  · unfold SameNodes at hxy ⊢
    simp only [normList_rootOut, dStripL_norm, hxy]
  · unfold SameNodes at hxy ⊢
    simp only [dHeadL_norm, hxy]

theorem prune_scripts (custom : String → Bool) (P : SProg) (S : SCtx V) (h : ScriptsRun P S) :
    ScriptsRun (pruneProg custom P) S := by
  intro name d hd s
  rw [prune_comp] at hd
  obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hd
  exact h name d' hd' s

/-- **render_prune with the server model of `SvelteSSR`** (sec-rendercomponent): when the page of a
    program with custom renderer components is rendered, `SvelteSSR.ssrTree` renders the program
    without them, which has no notion of a custom renderer, to the same body and head without the
    markers. -/
theorem render_prune_ssr (custom : String → Bool) (P : SProg) (S : SCtx V) (M : Markers)
    (hP : KnownProg custom P) (hs : ScriptsRun P S) (fuel : Nat) (sc : Scope V) (ns : List RNode)
    (hq : KnownL custom P ns) (es : List Ev) (body head : List (DNode L))
    (h : renderPage (compileServer custom P) S M fuel sc ns = (es, .ok (body, head)))
    (ht : ∀ n, custom n = true → Ev.threw n ∉ es) :
    ∃ body' head', ssrTree (pruneProg custom P).toProg S M fuel sc (pruneL custom ns) =
        .ok (body', head') ∧ SameNodes body body' ∧ SameNodes head head' := by
  have hssr : (renderPage (L := L) (pruneProg custom P) S M fuel sc (pruneL custom ns)).2 =
      ssrTree (pruneProg custom P).toProg S M fuel sc (pruneL custom ns) := by
    unfold renderPage ssrTree
    rw [bind_snd, lRender_sRender _ S M (prune_scripts custom P S hs)]
    rfl
  have hr := render_prune (L := L) custom P S M hP fuel sc ns hq (by rw [h]; exact ht)
  rw [h] at hr
  rcases hr with hr | ⟨-, ⟨x, y, hx, hy, h1, h2⟩ | ⟨e, hx, -⟩⟩
  · cases hr
  · cases hx
    exact ⟨y.1, y.2, by rw [← hssr, hy], h1, h2⟩
  · cases hx

/-- Props that are texts or absent values never throw, so the hypothesis `hv` of `custom_node` holds
    for props that are written as text. -/
theorem propVals_static (S : SCtx V) (sc : Scope V) : ∀ props : List (String × AVal),
    (∀ p ∈ props, p.2 = .bool ∨ ∃ s, p.2 = .text s) → ∃ vals, propVals S sc props = .ok vals
  | [], _ => ⟨[], rfl⟩
  | (n, a) :: props, h => by
    obtain ⟨vals, hv⟩ := propVals_static S sc props fun p hp => h p (by simp [hp])
    unfold propVals at hv ⊢
    rw [List.mapM_cons, hv]
    rcases h (n, a) (by simp) with ha | ⟨s, ha⟩ <;> simp only at ha <;> subst ha <;>
      exact ⟨_, rfl⟩

end SvelteElements.Pkg22CustomRenderers01.Srv
