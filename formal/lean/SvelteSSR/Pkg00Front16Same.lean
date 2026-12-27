/-
  Annex D.7 (SvelteSSR), work package 00-front-16: **server rendering and hydration of two components that
  differ only in the amount or kind of white space** (notation.tests.whitespace-insignificant). The server
  output reads the expressions only through the evaluation of JavaScript (`sRender_j`), so the commands `ssr`
  and `hydrate` give the same output for both: the body and head HTML, and what hydration does.
-/
import SvelteRender.Pkg00Front16Same
import SvelteSSR.Exe

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace SvelteSSR.Pkg00Front16

open SvelteCore SvelteRender SvelteRender.Lower SvelteRender.Cmd SvelteRender.Tiny SvelteSSR.Cmd Lean
open SvelteRender.Pkg00Front16
open SvelteStatic.Pkg00Front16 (L2 E2)

variable {V : Type}

/-- The operations of the server with every expression changed by `f` before it is evaluated
    (sec-annex-d-ssr-render). -/
def onJsS (f : Js → Js) (S : SCtx V) : SCtx V := { S with toRCtx := onJs f S.toRCtx }

section
variable (f : Js → Js) (S : SCtx V)

theorem srv_j : (onJsS f S).srv = onJs f S.srv := rfl

theorem serializeAttr_j (b : Bool) (n : String) (v : V) : serializeAttr (onJsS f S) b n v = serializeAttr S b n v := rfl

theorem boolCovered_j (ns : Ns) (t : String) (b : Bool) (n : String) (v : AVal) :
    boolCovered ns t b n (jVal f v) = boolCovered ns t b n v := by
  cases v <;> rfl

theorem attrStep_j' (b : Bool) (sc : Scope V) (acc : AttrAcc V) (a : RAttr) :
    attrStep S.srv b sc acc (jAttr f a) = attrStep (onJsS f S).srv b sc acc a := attrStep_j f S.srv b sc acc a

/-- One item of a start tag on the server (sec-attribute-runtime-server) with other expressions. -/
theorem srvStep_j (ns : Ns) (t : String) (b : Bool) (sc : Scope V) (acc : AttrAcc V) (a : RAttr) :
    srvStep S ns t b sc acc (jAttr f a) = srvStep (onJsS f S) ns t b sc acc a := by
  cases a with
  | attr n v => simp only [jAttr, srvStep, attrValue_j, boolCovered_j]; rfl
  | event t e => rfl
  | classAttr v c => exact attrStep_j' f S b sc acc (.classAttr v c)
  | styleAttr v => exact attrStep_j' f S b sc acc (.styleAttr v)
  | classDir n e => exact attrStep_j' f S b sc acc (.classDir n e)
  | styleDir n v i => exact attrStep_j' f S b sc acc (.styleDir n v i)

theorem srvData_j (ns : Ns) (t : String) (b : Bool) (sc : Scope V) (as : List RAttr) :
    srvData S ns t b sc (as.map (jAttr f)) = srvData (onJsS f S) ns t b sc as := by
  unfold srvData
  rw [List.foldlM_map]
  simp only [srvStep_j]

end

section
variable (f : Js → Js) (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
  {call' call : Scope V → List RNode → R V (List (DNode L))} (hc : ∀ s ns, call' s (jL f ns) = call s ns)
include hc

mutual
theorem sList_j : ∀ (ns : List RNode) (sc : Scope V),
    sList (jProg f P) S M call' sc (jL f ns) = sList P (onJsS f S) M call sc ns
  | [], _ => rfl
  | n :: ns, sc => by simp only [jL, sList, sNode_j n sc, sList_j ns sc]
theorem sNode_j : ∀ (n : RNode) (sc : Scope V),
    sNode (jProg f P) S M call' sc (jN f n) = sNode P (onJsS f S) M call sc n
  | .text ps, sc => by simp only [jN, sNode, textRun_j]; rfl
  | .html e, sc => rfl
  | .element ns t as cs, sc => by simp only [jN, sNode, srvData_j, fragScope_j, sList_j cs]; rfl
  | .dynamic ns t as cs, sc => by simp only [jN, sNode, srvData_j, fragScope_j, sList_j cs]; rfl
  | .ifb t a b, sc => by simp only [jN, sNode, fragScope_j, sList_j a, sList_j b]; rfl
  | .each c x i k b e, sc => by simp only [jN, sNode, fragScope_j, itemScope_j, sList_j b, sList_j e]; rfl
  | .key e b, sc => by simp only [jN, sNode, fragScope_j, sList_j b]; rfl
  | .await e p tp tb cp cb h, sc => by
    simp only [jN, sNode, fragScope_j, sList_j p, sList_j tb, sList_j cb]
    cases tp <;> cases cp <;> rfl
  | .snippet _ _, _ => rfl
  | .constTag _ _, _ => rfl
  | .render g as o, sc => by
    simp only [jN, sNode, mapM_args, snip_j]
    split
    · rename_i sid clo _
      cases P.snip sid with
      | none => rfl
      | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc]; rfl
    · rfl
    · rfl
  | .comp n ps ss, sc => by
    simp only [jN, sNode, mapM_props, comp_j]
    cases P.comp n with
    | none => rfl
    | some d => simp only [Option.map_some, propScope_j, jComp_body, hc]; rfl
  | .boundary e cs, sc => by
    simp only [jN, sNode, fragScope_j, sList_j cs, srv_j]
    split <;> try rfl
    cases e with
    | none => rfl
    | some sid =>
      rw [show (onJsS f S).transformError = S.transformError from rfl]
      cases S.transformError with
      | none => rfl
      | some tf =>
        simp only [snip_j]
        cases P.snip sid with
        | none => rfl
        | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc]; rfl
end
end

/-- **The server output of a fragment** (sec-renderinstance) with other expressions. -/
theorem sRender_j (f : Js → Js) (P : Prog) (S : SCtx V) (M : Markers) {L : Type} :
    ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
      sRender (L := L) (jProg f P) S M n sc (jL f ns) = sRender P (onJsS f S) M n sc ns
  | 0, _, _ => rfl
  | n + 1, sc, ns => by simp only [sRender, fragScope_j, sList_j f P S M (sRender_j f P S M n)]; rfl

/-! ## Admissible templates -/

section
variable (f : Js → Js)

theorem attrAdm_j (a : RAttr) : attrAdm (jAttr f a) = attrAdm a := by
  cases a with
  | attr n v => cases v <;> rfl
  | _ => rfl

mutual
theorem tadm_j : ∀ n : RNode, tadm (jN f n) = tadm n
  | .text _ | .html _ | .snippet _ _ | .constTag _ _ | .render _ _ _ | .comp _ _ _ => rfl
  | .element _ _ as cs | .dynamic _ _ as cs => by
    simp only [jN, tadm, tadmList_j cs, List.all_map]
    refine congrArg (fun g => List.all as g && tadmList cs) (funext fun a => attrAdm_j f a)
  | .ifb _ a b | .each _ _ _ _ a b => by simp only [jN, tadm, tadmList_j a, tadmList_j b]
  | .key _ a | .boundary _ a => by simp only [jN, tadm, tadmList_j a]
  | .await _ a _ b _ c _ => by simp only [jN, tadm, tadmList_j a, tadmList_j b, tadmList_j c]
theorem tadmList_j : ∀ l : List RNode, tadmList (jL f l) = tadmList l
  | [] => rfl
  | n :: l => by simp only [jL, tadmList, tadm_j n, tadmList_j l]
end

theorem progAdmB_j (P : Prog) : progAdmB (jProg f P) = progAdmB P := by
  simp only [progAdmB, jProg, List.all_map]
  have h1 : (fun s : Nat × SnipDef => tadmList s.2.body) ∘ (fun p : Nat × SnipDef => (p.1, jSnip f p.2)) =
      fun s => tadmList s.2.body := funext fun p => tadmList_j f p.2.body
  have h2 : (fun s : String × CompDef => tadmList s.2.body) ∘ (fun p : String × CompDef => (p.1, jComp f p.2)) =
      fun s => tadmList s.2.body := funext fun p => tadmList_j f p.2.body
  rw [h1, h2]

end

/-! ## The same output -/

/-- Two operations that agree on expressions without positions (sec-annex-d-core-javascript). -/
def TextOnlyS (S : SCtx V) : Prop := onJsS noPos S = S

/-- The tiny oracle of the executable reads the text of a fragment only (sec-annex-d-ssr-executable). -/
theorem tinyS_text : TextOnlyS tinyS := rfl

theorem TextOnlyS.srv' {S : SCtx V} (h : TextOnlyS S) : TextOnly S.srv := congrArg SCtx.srv h
theorem TextOnlyS.client {S : SCtx V} (h : TextOnlyS S) : TextOnly S.toRCtx := congrArg SCtx.toRCtx h

section
variable {S : SCtx V} (hS : TextOnlyS S) {P₁ P₂ : Prog} (hP : jProg noPos P₁ = jProg noPos P₂)
  {b₁ b₂ : List RNode} (hb : jL noPos b₁ = jL noPos b₂)
include hS hP hb

/-- **The server output does not depend on the amount or kind of white space**
    (notation.tests.whitespace-insignificant, sec-rendercomponent): the nodes of the body and of the head, for
    every recursion bound, scope and choice of the hydration markers. -/
theorem ssrTree_same (M : Markers) {L : Type} (n : Nat) (sc : Scope V) :
    ssrTree (L := L) P₁ S M n sc b₁ = ssrTree P₂ S M n sc b₂ := by
  have h₁ := sRender_j (L := L) noPos P₁ S M n sc b₁
  have h₂ := sRender_j (L := L) noPos P₂ S M n sc b₂
  rw [show onJsS noPos S = S from hS] at h₁ h₂
  unfold ssrTree
  rw [← h₁, ← h₂, hP, hb]

/-- **Hydration does not depend on the amount or kind of white space**
    (notation.tests.whitespace-insignificant, sec-hydrate): the same nodes are adopted, repaired and created, or
    the same error is thrown. -/
theorem hydrate_same (M : Markers) (g n : Nat) (sc : Scope V) (target head : List (DNode (Lis V))) (r : Bool) :
    hydrate P₁ S M g n sc b₁ target head r = hydrate P₂ S M g n sc b₂ target head r := by
  have h₁ := mount_same (TextOnlyS.srv' hS) hP hb g n [] sc
  have h₂ := mount_same (TextOnlyS.client hS) hP hb g n [] sc
  simp only [hydrate, recoverOrFail, h₁, h₂]

end

/-! ## The commands `ssr` and `hydrate` -/

/-- Two lowered programs that are the same up to positions (sec-annex-d-ssr-executable). -/
structure SameLowered (l₁ l₂ : Lowered) : Prop where
  prog : jProg noPos l₁.prog = jProg noPos l₂.prog
  body : jL noPos l₁.body = jL noPos l₂.body
  fuel : l₁.fuel = l₂.fuel
  scopes : l₁.scopes = l₂.scopes

theorem lowerInput_eq (j : Json) : lowerInput j = (do
    let inp ← (fromJson? j : Except String RenderIn)
    let P ← progOf (Lower.lowerComponent (inp.components.map (·.name)) Tiny.renderCall) inp.components
    let mainDef ← match P.comp inp.main with
      | some d => pure d
      | none => throw s!"unknown main component {inp.main}"
    let scopes ← inp.steps.mapM stepScope
    pure { prog := P, body := mainDef.body, fuel := inp.fuel.getD 64, scopes := scopes }) := by
  simp only [lowerInput, progOf, bind_assoc, pure_bind]
  rfl

/-- The lowering of an input that is not JSON (sec-annex-d-ssr-executable). -/
def lowerIn (inp : RenderIn) : Except String Lowered := do
  let P ← progOf (Lower.lowerComponent (inp.components.map (·.name)) Tiny.renderCall) inp.components
  let mainDef ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scopes ← inp.steps.mapM stepScope
  pure { prog := P, body := mainDef.body, fuel := inp.fuel.getD 64, scopes := scopes }

theorem lowerInput_in (j : Json) : lowerInput j = (fromJson? j : Except String RenderIn) >>= lowerIn := lowerInput_eq j

/-- Two inputs of `ssr` whose components differ only in the positions of their nodes are lowered to the same
    program up to positions, or give the same error. -/
theorem lowerIn_same {i₁ i₂ : RenderIn}
    (hm : i₁.main = i₂.main) (hs : i₁.steps = i₂.steps) (hf : i₁.fuel = i₂.fuel) (hc : L2 SameComp i₁.components i₂.components) :
    E2 SameLowered (lowerIn i₁) (lowerIn i₂) := by
  unfold lowerIn
  simp only [bind, Except.bind]
  rw [names_same hc]
  have hp := progOf_same (lower_moves (i₂.components.map (·.name))) hc
  generalize progOf _ i₁.components = r₁ at hp ⊢
  generalize progOf _ i₂.components = r₂ at hp ⊢
  cases hp with
  | error => exact .error
  | @ok P₁ P₂ hp =>
    have hd : (P₁.comp i₁.main).map (jComp noPos) = (P₂.comp i₂.main).map (jComp noPos) := by
      rw [← comp_j, ← comp_j, hp, hm]
    dsimp only
    rw [hm] at hd ⊢
    cases h1 : P₁.comp i₂.main <;> cases h2 : P₂.comp i₂.main <;> rw [h1, h2] at hd <;> try cases hd
    · exact .error
    · rename_i d₁ d₂
      have hb : jL noPos d₁.body = jL noPos d₂.body := congrArg CompDef.body (Option.some.inj hd)
      simp only [pure, Except.pure, hs, hf]
      cases List.mapM stepScope i₂.steps with
      | error => exact .error
      | ok sc => exact .ok ⟨hp, hb, rfl, rfl⟩

section
variable {l₁ l₂ : Lowered} (h : SameLowered l₁ l₂)
include h

theorem serverOf_same (sc : Scope TV) : serverOf l₁ sc = serverOf l₂ sc := by
  unfold serverOf
  rw [h.fuel]
  exact ssrTree_same tinyS_text h.prog h.body _ _ _

theorem hydrateJson_same (s : List (DNode (Lis TV)) × List (DNode (Lis TV))) (sc : Scope TV) :
    hydrateJson l₁ s sc = hydrateJson l₂ s sc := by
  unfold hydrateJson
  rw [h.fuel]
  simp only [hydrate_same tinyS_text h.prog h.body]

theorem hypsJson_same (sc : Scope TV) : hypsJson l₁ sc = hypsJson l₂ sc := by
  have e1 : tadmList l₁.body = tadmList l₂.body := by rw [← tadmList_j noPos, h.body, tadmList_j]
  have e2 : progAdmB l₁.prog = progAdmB l₂.prog := by rw [← progAdmB_j noPos, h.prog, progAdmB_j]
  unfold hypsJson
  rw [h.fuel, e1, e2, mount_same (TextOnlyS.srv' tinyS_text) h.prog h.body]

end

/-- The command `ssr` on an input that is not JSON (sec-annex-d-ssr-executable): the server output of every step,
    the client DOM, and the hydration of the server output of the first step. -/
def ssrIn (inp : RenderIn) : Except String Json := do
  let lw ← lowerIn inp
  let first := match lw.scopes with
    | sc :: _ => serverOf lw sc
    | [] => .error (.model "no step")
  let out := lw.scopes.map fun sc =>
    match serverOf lw sc with
    | .error e => errJson e
    | .ok (b, h) =>
      let body := String.ofList (serList b)
      let head := String.ofList (serList h)
      let parsed : List (DNode Unit) := parseHtml (serList b)
      let rend := match render lw.prog tinyS.srv lw.fuel sc lw.body with
        | .ok ts => [("html", Json.str (canon (Tree.stripL ts))),
            ("headHtml", Json.str (canon (headL ts)))]
        | .error e => [("html", errJson e)]
      let hyd := match first with
        | .ok s => [("hydrated", hydrateJson lw s sc)]
        | .error _ => []
      Json.mkObj ([("body", Json.str body), ("head", Json.str head),
        ("parsed", Json.str (canonD (dStripL parsed)))] ++ rend ++ hyd ++
        [("hyps", hypsJson lw sc)])
  pure (Json.mkObj [("steps", Json.arr out.toArray)])

/-- `ssr` reads its input and runs `ssrIn` (sec-annex-d-ssr-executable). -/
theorem runSsr_in (j : Json) : runSsr j = (fromJson? j : Except String RenderIn) >>= ssrIn := by
  unfold runSsr ssrIn
  rw [lowerInput_in, bind_assoc]
  rfl

/-- **The command `ssr` does not depend on the amount or kind of white space**
    (notation.tests.whitespace-insignificant): two inputs with the same steps whose components differ only in
    the positions of their nodes give the same output, or the same error. -/
theorem ssrIn_same {i₁ i₂ : RenderIn}
    (hm : i₁.main = i₂.main) (hs : i₁.steps = i₂.steps) (hf : i₁.fuel = i₂.fuel) (hc : L2 SameComp i₁.components i₂.components) :
    ssrIn i₁ = ssrIn i₂ := by
  have hl := lowerIn_same hm hs hf hc
  unfold ssrIn
  generalize lowerIn i₁ = r₁ at hl ⊢
  generalize lowerIn i₂ = r₂ at hl ⊢
  cases hl with
  | error => rfl
  | @ok a b h =>
    simp only [bind, Except.bind, h.scopes, serverOf_same h, hydrateJson_same h, hypsJson_same h, h.fuel,
      render_same (TextOnlyS.srv' tinyS_text) h.prog h.body]

/-- `ssrIn_same` for the inputs of the command as JSON. -/
theorem runSsr_same {j₁ j₂ : Json} {i₁ i₂ : RenderIn} (h₁ : fromJson? j₁ = .ok i₁) (h₂ : fromJson? j₂ = .ok i₂)
    (hm : i₁.main = i₂.main) (hs : i₁.steps = i₂.steps) (hf : i₁.fuel = i₂.fuel) (hc : L2 SameComp i₁.components i₂.components) :
    runSsr j₁ = runSsr j₂ := by
  rw [runSsr_in, runSsr_in, h₁, h₂]
  exact ssrIn_same hm hs hf hc

/-- **The command `hydrate` does not depend on the amount or kind of white space**
    (notation.tests.whitespace-insignificant). -/
theorem runHydrate_same {j₁ j₂ : Json} {i₁ i₂ : RenderIn} (h₁ : fromJson? j₁ = .ok i₁) (h₂ : fromJson? j₂ = .ok i₂)
    (hm : i₁.main = i₂.main) (hs : i₁.steps = i₂.steps) (hf : i₁.fuel = i₂.fuel) (hc : L2 SameComp i₁.components i₂.components)
    (hsv : j₁.getObjValAs? Nat "server" = j₂.getObjValAs? Nat "server")
    (hcl : j₁.getObjValAs? Nat "client" = j₂.getObjValAs? Nat "client") :
    runHydrate j₁ = runHydrate j₂ := by
  have hl : E2 SameLowered (lowerInput j₁) (lowerInput j₂) := by
    rw [lowerInput_in, lowerInput_in, h₁, h₂]; exact lowerIn_same hm hs hf hc
  unfold runHydrate
  generalize lowerInput j₁ = r₁ at hl ⊢
  generalize lowerInput j₂ = r₂ at hl ⊢
  cases hl with
  | error => rfl
  | @ok a b h => simp only [bind, Except.bind, hsv, hcl, h.scopes, serverOf_same h, hydrateJson_same h]

end SvelteSSR.Pkg00Front16
