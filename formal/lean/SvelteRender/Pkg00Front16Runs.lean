/-
  Annex D.6 (SvelteRender), work package 00-front-16: **rendering reads the expressions only through the
  evaluation of JavaScript** (notation.tests.whitespace-insignificant). A program whose expressions are
  changed by `f` renders as the program itself when every evaluation first applies `f`: `render`, `mount`
  and `update` (sec-instantiatefragment, sec-effects).
-/
import SvelteRender.Pkg00Front16Types
import SvelteRender.Semantics

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg00Front16

open SvelteCore SvelteRender

variable {V : Type}

/-- The operations on values, with every expression changed by `f` before it is evaluated
    (sec-annex-d-render-javascript). -/
def onJs (f : Js → Js) (C : RCtx V) : RCtx V :=
  { C with
    eval := fun sc e => C.eval sc (f e)
    bind := fun sc p v => C.bind sc (f p) v
    bindParams := fun sc p vs => C.bindParams sc (f p) vs }

section
variable (f : Js → Js) (C : RCtx V)

theorem textRun_j (sc : Scope V) : ∀ ps, textRun C sc (ps.map (jPart f)) = textRun (onJs f C) sc ps
  | [] => rfl
  | .text s :: ps => by simp only [List.map_cons, jPart, textRun, textRun_j sc ps]
  | .expr e :: ps => by simp only [List.map_cons, jPart, textRun, textRun_j sc ps]; rfl

theorem attrValue_j (sc : Scope V) (v : AVal) : attrValue C sc (jVal f v) = attrValue (onJs f C) sc v := by
  cases v <;> first | rfl | (simp only [jVal, attrValue, textRun_j]; rfl)

theorem attrString_j (sc : Scope V) (n : String) (v : AVal) :
    attrString C sc n (jVal f v) = attrString (onJs f C) sc n v := by
  cases v <;> first | rfl | simp only [jVal, attrString, textRun_j]

theorem classBase_j (sc : Scope V) (b : Bool) (v : AVal) :
    classBase C sc b (jVal f v) = classBase (onJs f C) sc b v := by
  cases v <;> first | rfl | simp only [jVal, classBase, textRun_j]

theorem styleBase_j (sc : Scope V) (v : AVal) :
    styleBase C sc (jVal f v) = styleBase (onJs f C) sc v := by
  cases v <;> first | rfl | simp only [jVal, styleBase, textRun_j]

theorem attrStep_j (b : Bool) (sc : Scope V) (acc : AttrAcc V) (a : RAttr) :
    attrStep C b sc acc (jAttr f a) = attrStep (onJs f C) b sc acc a := by
  cases a with
  | classAttr v c =>
    simp only [jAttr, attrStep, attrValue_j, classBase_j]
    cases b <;> cases v <;> rfl
  | _ => simp only [jAttr, attrStep, attrValue_j, attrString_j, styleBase_j]; rfl

theorem attrsOf_j (b : Bool) (sc : Scope V) (as : List RAttr) :
    attrsOf C b sc (as.map (jAttr f)) = attrsOf (onJs f C) b sc as := by
  have : (fun acc a => attrStep C b sc acc (jAttr f a)) = attrStep (onJs f C) b sc :=
    funext fun acc => funext fun a => attrStep_j f C b sc acc a
  simp only [attrsOf, List.foldlM_map, this]

theorem snippetBinds_j (sc : Scope V) : ∀ ns, snippetBinds sc (jL f ns) = snippetBinds sc ns
  | [] => rfl
  | n :: ns => by
    have ih := snippetBinds_j sc ns
    cases n <;> simp only [jL, jN, snippetBinds, ih]

theorem constBinds_j : ∀ (ns : List RNode) (sc : Scope V), constBinds C sc (jL f ns) = constBinds (onJs f C) sc ns
  | [], _ => rfl
  | n :: ns, sc => by
    have ih := constBinds_j ns
    cases n <;> simp only [jL, jN, constBinds, ih] <;> rfl

theorem fragScope_j (sc : Scope V) (ns : List RNode) :
    fragScope C sc (jL f ns) = fragScope (onJs f C) sc ns := by
  simp only [fragScope, constBinds_j, snippetBinds_j]

theorem itemScope_j (sc : Scope V) (c : Option Js) (i : Option String) (x : V) (k : Nat) :
    itemScope C sc (c.map f) i x k = itemScope (onJs f C) sc c i x k := by
  cases c <;> rfl

theorem eachKeys_j (k : Option Js) (scs : List (Scope V)) :
    eachKeys C (k.map f) scs = eachKeys (onJs f C) k scs := by
  cases k <;> rfl

theorem snippetScope_j (sc : Scope V) (d : SnipDef) (vs : List V) :
    snippetScope C sc (jSnip f d) vs = snippetScope (onJs f C) sc d vs := by
  obtain ⟨p, b, g⟩ := d
  cases p <;> rfl

theorem propScope_j (sc : Scope V) (d : CompDef) (vals : List (String × V)) (s : List (String × Nat)) :
    propScope C sc (jComp f d) vals s = propScope (onJs f C) sc d vals s := by
  simp only [propScope, jComp, List.mapM_map]
  congr 1
  funext ⟨n, e⟩
  cases e <;> rfl

theorem lookup_map {α β : Type} (g : α → β) {κ : Type} [BEq κ] (k : κ) : ∀ l : List (κ × α),
    (l.map fun p => (p.1, g p.2)).lookup k = (l.lookup k).map g
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup]
    cases k == a
    · exact lookup_map g k l
    · rfl

theorem snip_j (P : Prog) (s : Nat) : (jProg f P).snip s = (P.snip s).map (jSnip f) := lookup_map _ _ _
theorem comp_j (P : Prog) (s : String) : (jProg f P).comp s = (P.comp s).map (jComp f) := lookup_map _ _ _

theorem mapM_args (sc : Scope V) (as : List Js) :
    (as.map f).mapM (C.eval sc) = as.mapM ((onJs f C).eval sc) := by
  rw [List.mapM_map]; rfl

theorem mapM_props (sc : Scope V) (ps : List (String × AVal)) :
    ((ps.map fun p => (p.1, jVal f p.2)).mapM (fun (n, a) => (do
        let v ← attrValue C sc a
        pure (n, v) : R V (String × V)))) =
      ps.mapM (fun (n, a) => (do
        let v ← attrValue (onJs f C) sc a
        pure (n, v) : R V (String × V))) := by
  rw [List.mapM_map]
  congr 1
  funext ⟨n, a⟩
  simp only [Function.comp, attrValue_j]

theorem jSnip_body (d : SnipDef) : (jSnip f d).body = jL f d.body := rfl
theorem jComp_body (d : CompDef) : (jComp f d).body = jL f d.body := rfl

end

/-! ## The denotational semantics -/

section
variable (f : Js → Js) (P : Prog) (C : RCtx V)
  {call' call : Scope V → List RNode → R V (List (Tree V))} (hc : ∀ s ns, call' s (jL f ns) = call s ns)
include hc

mutual
theorem rList_j : ∀ (ns : List RNode) (sc : Scope V),
    rList (jProg f P) C call' sc (jL f ns) = rList P (onJs f C) call sc ns
  | [], _ => rfl
  | n :: ns, sc => by simp only [jL, rList, rNode_j n sc, rList_j ns sc]
theorem rNode_j : ∀ (n : RNode) (sc : Scope V),
    rNode (jProg f P) C call' sc (jN f n) = rNode P (onJs f C) call sc n
  | .text ps, sc => by simp only [jN, rNode, textRun_j]
  | .html e, sc => rfl
  | .element ns t as cs, sc => by simp only [jN, rNode, attrsOf_j, fragScope_j, rList_j cs]
  | .dynamic ns t as cs, sc => by simp only [jN, rNode, attrsOf_j, fragScope_j, rList_j cs]; rfl
  | .ifb t a b, sc => by simp only [jN, rNode, fragScope_j, rList_j a, rList_j b]; rfl
  | .each c x i k b e, sc => by
    simp only [jN, rNode, fragScope_j, itemScope_j, eachKeys_j, rList_j b, rList_j e]; rfl
  | .key e b, sc => by simp only [jN, rNode, fragScope_j, rList_j b]; rfl
  | .await e p tp tb cp cb h, sc => by
    simp only [jN, rNode, fragScope_j, rList_j p, rList_j tb, rList_j cb]
    cases tp <;> cases cp <;> rfl
  | .snippet _ _, _ => rfl
  | .constTag _ _, _ => rfl
  | .render g as o, sc => by
    simp only [jN, rNode, mapM_args, snip_j]
    split
    · rename_i sid clo _
      cases P.snip sid with
      | none => rfl
      | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc]
    · rfl
    · rfl
  | .comp n ps ss, sc => by
    simp only [jN, rNode, mapM_props, comp_j]
    cases P.comp n with
    | none => rfl
    | some d => simp only [Option.map_some, propScope_j, jComp_body, hc]
  | .boundary e cs, sc => by
    simp only [jN, rNode, fragScope_j, rList_j cs]
    split <;> try rfl
    cases e with
    | none => rfl
    | some sid =>
      simp only [snip_j]
      cases P.snip sid with
      | none => rfl
      | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc]; rfl
end
end

/-- **What the template denotes** (sec-instantiatefragment) with other expressions. -/
theorem render_j (f : Js → Js) (P : Prog) (C : RCtx V) : ∀ (n : Nat) (sc : Scope V) (ns : List RNode),
    render (jProg f P) C n sc (jL f ns) = render P (onJs f C) n sc ns
  | 0, _, _ => rfl
  | n + 1, sc, ns => by simp only [render, fragScope_j, rList_j f P C (render_j f P C n)]

/-! ## Instantiation -/

section
variable (f : Js → Js) (P : Prog) (C : RCtx V) (g : Nat)
  {call' call : List Nat → Scope V → List RNode → R V (List (Inst V))}
  (hc : ∀ p s ns, call' p s (jL f ns) = call p s ns)
include hc

mutual
theorem mList_j : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V),
    mList (jProg f P) C g call' p i sc (jL f ns) = mList P (onJs f C) g call p i sc ns
  | [], _, _, _ => rfl
  | n :: ns, p, i, sc => by simp only [jL, mList, mNode_j n, mList_j ns]
theorem mNode_j : ∀ (n : RNode) (p : List Nat) (sc : Scope V),
    mNode (jProg f P) C g call' p sc (jN f n) = mNode P (onJs f C) g call p sc n
  | .text ps, p, sc => by simp only [jN, mNode, textRun_j]
  | .html e, p, sc => rfl
  | .element ns t as cs, p, sc => by simp only [jN, mNode, attrsOf_j, fragScope_j, mList_j cs]
  | .dynamic ns t as cs, p, sc => by simp only [jN, mNode, attrsOf_j, fragScope_j, mList_j cs]; rfl
  | .ifb t a b, p, sc => by simp only [jN, mNode, fragScope_j, mList_j a, mList_j b]; rfl
  | .each c x i k b e, p, sc => by
    simp only [jN, mNode, fragScope_j, itemScope_j, eachKeys_j, mList_j b, mList_j e]; rfl
  | .key e b, p, sc => by simp only [jN, mNode, fragScope_j, mList_j b]; rfl
  | .await e pd tp tb cp cb h, p, sc => by
    simp only [jN, mNode, fragScope_j, mList_j pd, mList_j tb, mList_j cb]
    cases tp <;> cases cp <;> rfl
  | .snippet _ _, _, _ => rfl
  | .constTag _ _, _, _ => rfl
  | .render h as o, p, sc => by
    simp only [jN, mNode, mapM_args, snip_j]
    split
    · rename_i sid clo _
      cases P.snip sid with
      | none => rfl
      | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc]
    · rfl
    · rfl
  | .comp n ps ss, p, sc => by
    simp only [jN, mNode, mapM_props, comp_j]
    cases P.comp n with
    | none => rfl
    | some d => simp only [Option.map_some, propScope_j, jComp_body, hc]
  | .boundary e cs, p, sc => by
    simp only [jN, mNode, fragScope_j, mList_j cs]
    split <;> try rfl
    cases e with
    | none => rfl
    | some sid =>
      simp only [snip_j]
      cases P.snip sid with
      | none => rfl
      | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc]; rfl
end
end

/-- **Mounting** (sec-instantiatefragment, sec-term-mount) with other expressions. -/
theorem mount_j (f : Js → Js) (P : Prog) (C : RCtx V) (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode),
      mount (jProg f P) C g n p sc (jL f ns) = mount P (onJs f C) g n p sc ns
  | 0, _, _, _ => rfl
  | n + 1, p, sc, ns => by simp only [mount, fragScope_j, mList_j f P C g (mount_j f P C g n)]

/-! ## Updates -/

section
variable (f : Js → Js) (P : Prog) (C : RCtx V) (g : Nat)
  {call' call : List Nat → Scope V → List RNode → R V (List (Inst V))}
  (hc : ∀ p s ns, call' p s (jL f ns) = call p s ns)
  {upd' upd : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V))}
  (hu : ∀ p s ns is, upd' p s (jL f ns) is = upd p s ns is)
include hc hu

mutual
theorem uList_j : ∀ (ns : List RNode) (p : List Nat) (i : Nat) (sc : Scope V) (is : List (Inst V)),
    uList (jProg f P) C g call' upd' p i sc (jL f ns) is = uList P (onJs f C) g call upd p i sc ns is
  | [], _, _, _, is => by cases is <;> rfl
  | n :: ns, p, i, sc, is => by
    cases is with
    | nil => rfl
    | cons x is => simp only [jL, uList, uNode_j n, uList_j ns]
theorem uNode_j : ∀ (n : RNode) (p : List Nat) (sc : Scope V) (x : Inst V),
    uNode (jProg f P) C g call' upd' p sc (jN f n) x = uNode P (onJs f C) g call upd p sc n x
  | .text ps, p, sc, x => by cases x <;> simp only [jN, uNode, textRun_j]
  | .html e, p, sc, x => by cases x <;> rfl
  | .element ns t as cs, p, sc, x => by
    cases x <;> simp only [jN, uNode, attrsOf_j, fragScope_j, uList_j cs]
  | .dynamic ns t as cs, p, sc, x => by
    cases x <;> simp only [jN, uNode, attrsOf_j, fragScope_j, uList_j cs, mList_j f P C g hc cs] <;> rfl
  | .ifb t a b, p, sc, x => by
    cases x <;> simp only [jN, uNode, fragScope_j, uList_j a, uList_j b, mList_j f P C g hc] <;> rfl
  | .each c y i k b e, p, sc, x => by
    cases x <;> simp only [jN, uNode, fragScope_j, itemScope_j, eachKeys_j, uList_j b, uList_j e,
      mList_j f P C g hc, Option.isSome_map] <;> rfl
  | .key e b, p, sc, x => by
    cases x <;> simp only [jN, uNode, fragScope_j, uList_j b, mList_j f P C g hc] <;> rfl
  | .await e pd tp tb cp cb h, p, sc, x => by
    cases x <;> simp only [jN, uNode, fragScope_j, uList_j pd, uList_j tb, uList_j cb, mList_j f P C g hc]
    cases tp <;> cases cp <;> rfl
  | .snippet _ _, _, _, x => by cases x <;> rfl
  | .constTag _ _, _, _, x => by cases x <;> rfl
  | .render h as o, p, sc, x => by
    simp only [jN, uNode, mapM_args, snip_j]
    split
    · rename_i sid clo _
      cases P.snip sid with
      | none => rfl
      | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc, hu]
    · rfl
    · rfl
  | .comp n ps ss, p, sc, x => by
    cases x <;> simp only [jN, uNode, mapM_props, comp_j]
    cases P.comp n with
    | none => rfl
    | some d => simp only [Option.map_some, propScope_j, jComp_body, hu]
  | .boundary e cs, p, sc, x => by
    cases x <;> simp only [jN, uNode]
    rename_i fl c
    cases fl <;> simp only [fragScope_j, uList_j cs]
    all_goals
      cases e with
      | none => rfl
      | some sid =>
        simp only [snip_j]
        cases P.snip sid with
        | none => rfl
        | some d => simp only [Option.map_some, snippetScope_j, jSnip_body, hc, hu]; rfl
end
end

/-- **An update** (sec-effects, sec-term-flush) with other expressions. -/
theorem update_j (f : Js → Js) (P : Prog) (C : RCtx V) (g : Nat) :
    ∀ (n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V)),
      update (jProg f P) C g n p sc (jL f ns) is = update P (onJs f C) g n p sc ns is
  | 0, _, _, _, _ => rfl
  | n + 1, p, sc, ns, is => by
    simp only [update, fragScope_j, uList_j f P C g (mount_j f P C g n) (update_j f P C g n)]

end SvelteRender.Pkg00Front16
