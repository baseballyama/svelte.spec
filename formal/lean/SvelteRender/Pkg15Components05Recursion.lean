/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): recursion
  (component.recursive): "A component MUST be able to instantiate itself, for example by importing its
  own module, subject only to the termination of the recursion in the user's code."

  `render` expands components and snippets up to a bound. `Instantiates P C (sc, ns) (s, b)` says that
  rendering the fragment `ns` in the scope `sc` instantiates the template `b` of a component or the
  body `b` of a snippet in the scope `s`: which instances are created depends on the values of the
  tests, collections and props, so it is the recursion of the user's code. The recursion from
  `(sc, ns)` terminates when there is no infinite chain of `Instantiates` from it (`Acc`).

  * `recursion_terminates`: if the recursion terminates, there is a bound from which `render` gives one
    result, and this result does not depend on what `render` does when its bound is exhausted
    (`renderFrom`): the bound is not reached. No other condition is needed: a component may name
    itself, or a component that names it, anywhere in its template;
  * `recursion_measure`: the same when each instantiation decreases a natural number;
  * `tree_acc`, `tree_render`: a component that instantiates itself for each child of a tree renders
    every tree, of any depth and any number of children;
  * `loop_never`, `loop_not_acc`: without termination there is no such bound.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.ComponentsFuel
import SvelteRender.WFProofs

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender

variable {V : Type}

/-! ## The bound -/

/-- `render` with another result in place of the exhausted bound (sec-instantiatefragment): `base` is
    what an instance below the bound gives. -/
def renderFrom (P : Prog) (C : RCtx V) (base : Scope V → List RNode → R V (List (Tree V))) :
    Nat → Scope V → List RNode → R V (List (Tree V))
  | 0, sc, ns => base sc ns
  | n + 1, sc, ns => do
    let s ← fragScope C sc ns
    rList P C (renderFrom P C base n) s ns

/-- `render` is `renderFrom` with the model error of the exhausted bound. -/
theorem render_eq_from (P : Prog) (C : RCtx V) : ∀ n,
    render P C n = renderFrom P C (fun _ _ => throw (.model "recursion bound exhausted")) n
  | 0 => rfl
  | n + 1 => by
    funext sc ns
    simp only [render, renderFrom, render_eq_from P C n]

/-! ## The recursion of a program -/

/-- `Starts P C sc n s b`: rendering the node `n` in the scope `sc` instantiates the template `b` of a
    component, or the body `b` of a snippet, in the scope `s`: directly, or in the content that the
    values of the expressions select (sec-instantiatefragment, component.recursive). -/
inductive Starts (P : Prog) (C : RCtx V) :
    Scope V → RNode → Scope V → List RNode → Prop where
  | element {sc s s' : Scope V} {b : List RNode} {ns : Ns} {tag : String} {as : List RAttr}
      {cs : List RNode} {n : RNode} : fragScope C sc cs = .ok s → n ∈ cs → Starts P C s n s' b →
      Starts P C sc (.element ns tag as cs) s' b
  | dynamic {sc s s' : Scope V} {b : List RNode} {ns : Ns} {te : Js} {as : List RAttr}
      {cs : List RNode} {n : RNode} {v : V} : C.eval sc te = .ok v → C.truthy v = true →
      fragScope C sc cs = .ok s → n ∈ cs → Starts P C s n s' b →
      Starts P C sc (.dynamic ns te as cs) s' b
  | ifCons {sc s s' : Scope V} {b : List RNode} {t : Js} {c a : List RNode} {n : RNode} {v : V} :
      C.eval sc t = .ok v → C.truthy v = true → fragScope C sc c = .ok s → n ∈ c →
      Starts P C s n s' b → Starts P C sc (.ifb t c a) s' b
  | ifAlt {sc s s' : Scope V} {b : List RNode} {t : Js} {c a : List RNode} {n : RNode} {v : V} :
      C.eval sc t = .ok v → C.truthy v = false → fragScope C sc a = .ok s → n ∈ a →
      Starts P C s n s' b → Starts P C sc (.ifb t c a) s' b
  | eachBody {sc s0 s s' : Scope V} {b : List RNode} {coll : Js} {ctx : Option Js}
      {idx : Option String} {key : Option Js} {body fb : List RNode} {n : RNode} {v : V}
      {xs : List V} {scs : List (Scope V)} : C.eval sc coll = .ok v → C.list v = .ok xs →
      (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i) = .ok scs → s0 ∈ scs →
      fragScope C s0 body = .ok s → n ∈ body → Starts P C s n s' b →
      Starts P C sc (.each coll ctx idx key body fb) s' b
  | eachElse {sc s s' : Scope V} {b : List RNode} {coll : Js} {ctx : Option Js}
      {idx : Option String} {key : Option Js} {body fb : List RNode} {n : RNode} {v : V} :
      C.eval sc coll = .ok v → C.list v = .ok [] → fragScope C sc fb = .ok s → n ∈ fb →
      Starts P C s n s' b → Starts P C sc (.each coll ctx idx key body fb) s' b
  | key {sc s s' : Scope V} {b : List RNode} {e : Js} {body : List RNode} {n : RNode} :
      fragScope C sc body = .ok s → n ∈ body → Starts P C s n s' b →
      Starts P C sc (.key e body) s' b
  | pending {sc s s' : Scope V} {b : List RNode} {e : Js} {p tb cb : List RNode}
      {tp cp : Option Js} {h : Bool} {n : RNode} {v : V} : C.eval sc e = .ok v →
      C.awaitState v = .ok .pending → fragScope C sc p = .ok s → n ∈ p → Starts P C s n s' b →
      Starts P C sc (.await e p tp tb cp cb h) s' b
  | fulfilled {sc s s' : Scope V} {b : List RNode} {e : Js} {p tb cb : List RNode}
      {tp cp : Option Js} {h : Bool} {n : RNode} {v w : V} {bs : List (String × V)} :
      C.eval sc e = .ok v → C.awaitState v = .ok (.value w) →
      (match tp with | none => pure [] | some q => C.bind sc q w) = .ok bs →
      fragScope C (valBinds bs ++ sc) tb = .ok s → n ∈ tb → Starts P C s n s' b →
      Starts P C sc (.await e p tp tb cp cb h) s' b
  | rejected {sc s s' : Scope V} {b : List RNode} {e : Js} {p tb cb : List RNode}
      {tp cp : Option Js} {n : RNode} {v w : V} {bs : List (String × V)} :
      C.eval sc e = .ok v → C.awaitState v = .ok (.rejected w) →
      (match cp with | none => pure [] | some q => C.bind sc q w) = .ok bs →
      fragScope C (valBinds bs ++ sc) cb = .ok s → n ∈ cb → Starts P C s n s' b →
      Starts P C sc (.await e p tp tb cp cb true) s' b
  | snippet {sc clo s : Scope V} {f : String} {args : List Js} {o : Bool} {sid : Nat} {vs : List V}
      {d : SnipDef} : sc.lookup f = some (.snip sid clo) → args.mapM (C.eval sc) = .ok vs →
      P.snip sid = some d → snippetScope C clo d vs = .ok s →
      Starts P C sc (.render f args o) s d.body
  | component {sc s : Scope V} {name : String} {props : List (String × AVal)}
      {snips : List (String × Nat)} {vals : List (String × V)} {d : CompDef} :
      props.mapM (fun (n, a) => do
        let v ← attrValue C sc a
        pure (n, v)) = .ok vals → P.comp name = some d → propScope C sc d vals snips = .ok s →
      Starts P C sc (.comp name props snips) s d.body
  | boundary {sc s s' : Scope V} {b : List RNode} {failed : Option Nat} {cs : List RNode}
      {n : RNode} : fragScope C sc cs = .ok s → n ∈ cs → Starts P C s n s' b →
      Starts P C sc (.boundary failed cs) s' b
  | failed {sc s : Scope V} {sid : Nat} {cs : List RNode} {d : SnipDef} {e : V} {k : Nat} :
      (do let s ← fragScope C sc cs; rList P C (render P C k) s cs) = .error (.js e) →
      P.snip sid = some d → snippetScope C sc d [e, C.reset] = .ok s →
      Starts P C sc (.boundary (some sid) cs) s d.body

/-- Rendering the fragment `x.2` in the scope `x.1` instantiates `y.2` in the scope `y.1`
    (component.recursive). -/
def Instantiates (P : Prog) (C : RCtx V) (x y : Scope V × List RNode) : Prop :=
  ∃ s n, fragScope C x.1 x.2 = .ok s ∧ n ∈ x.2 ∧ Starts P C s n y.1 y.2

/-! ## Results that the bound does not change -/

/-- A result that is the same from some bound on, whatever happens when the bound is exhausted. -/
def Steady {α : Type} (F : (Scope V → List RNode → R V (List (Tree V))) → Nat → R V α) : Prop :=
  ∃ N r, ∀ base m, N ≤ m → F base m = r

section
variable {α β : Type}

theorem steady_const (r : R V α) : Steady (fun _ _ => r) := ⟨0, r, fun _ _ _ => rfl⟩

theorem steady_bind_const {x : R V α}
    {G : α → (Scope V → List RNode → R V (List (Tree V))) → Nat → R V β}
    (h : ∀ a, x = .ok a → Steady (G a)) : Steady (fun b m => x >>= fun a => G a b m) := by
  cases x with
  | error e => exact steady_const (.error e)
  | ok a => exact h a rfl

theorem steady_bind {F : (Scope V → List RNode → R V (List (Tree V))) → Nat → R V α}
    {G : α → (Scope V → List RNode → R V (List (Tree V))) → Nat → R V β} (h1 : Steady F)
    (h2 : ∀ a, Steady (G a)) : Steady (fun b m => F b m >>= fun a => G a b m) := by
  obtain ⟨N, r, hr⟩ := h1
  cases r with
  | error e => exact ⟨N, .error e, fun b m hm => by simp only [hr b m hm]; rfl⟩
  | ok a =>
    obtain ⟨N', r', hr'⟩ := h2 a
    refine ⟨max N N', r', fun b m hm => ?_⟩
    simp only [hr b m (by omega)]
    exact hr' b m (by omega)

theorem steady_mapR {f : α → (Scope V → List RNode → R V (List (Tree V))) → Nat → R V β} :
    ∀ (l : List α), (∀ a ∈ l, Steady (f a)) → Steady (fun b m => mapR (fun a => f a b m) l)
  | [], _ => steady_const (.ok [])
  | a :: l, h => by
    simp only [mapR]
    exact steady_bind (h a List.mem_cons_self) fun x =>
      steady_bind (steady_mapR l fun a ha => h a (List.mem_cons_of_mem _ ha)) fun xs =>
        steady_const (.ok (x :: xs))

end

section
variable (P : Prog) (C : RCtx V)

/-- Rendering a fragment in a scope is steady. -/
def Fine (s : Scope V) (b : List RNode) : Prop := Steady fun base m => renderFrom P C base m s b

/-- What a boundary gives for the result `x` of its content (sec-svelte-boundary-client): the
    `failed` snippet when the content throws. -/
def caught (sc : Scope V) (failed : Option Nat) (x : R V (List (Tree V)))
    (rec : Scope V → List RNode → R V (List (Tree V))) : R V (List (Tree V)) :=
  match x with
  | .ok f => pure f
  | .error (.js e) => match failed with
    | some sid => match P.snip sid with
      | some d => do
        let s ← snippetScope C sc d [e, C.reset]
        rec s d.body
      | none => throw (.model "unknown snippet")
    | none => throw (.js e)
  | .error err => throw err

theorem boundary_eq (rec : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V)
    (failed : Option Nat) (cs : List RNode) :
    rNode P C rec sc (.boundary failed cs) = caught P C sc failed (do
      let s ← fragScope C sc cs
      rList P C rec s cs) rec := by
  simp only [rNode]
  generalize (do
    let s ← fragScope C sc cs
    rList P C rec s cs : R V (List (Tree V))) = x
  rcases x with (_ | _) | _ <;> cases failed <;> rfl

theorem steady_caught {sc : Scope V} {failed : Option Nat}
    {F : (Scope V → List RNode → R V (List (Tree V))) → Nat → R V (List (Tree V))} (hF : Steady F)
    (h : ∀ N e sid d s, (∀ base m, N ≤ m → F base m = .error (.js e)) → failed = some sid →
      P.snip sid = some d → snippetScope C sc d [e, C.reset] = .ok s → Fine P C s d.body) :
    Steady fun base m => caught P C sc failed (F base m) (renderFrom P C base m) := by
  obtain ⟨N, r, hr⟩ := hF
  have key : ∀ G : (Scope V → List RNode → R V (List (Tree V))) → Nat → R V (List (Tree V)),
      Steady G → (∀ base m, caught P C sc failed r (renderFrom P C base m) = G base m) →
      Steady fun base m => caught P C sc failed (F base m) (renderFrom P C base m) := by
    rintro G ⟨N', r', h'⟩ hG
    exact ⟨max N N', r', fun base m hm => by
      simp only [hr base m (by omega), hG]; exact h' base m (by omega)⟩
  cases r with
  | ok f => exact key _ (steady_const (.ok f)) fun _ _ => rfl
  | error err =>
    cases err with
    | model msg => exact key _ (steady_const (.error (.model msg))) fun _ _ => rfl
    | js e =>
      cases failed with
      | none => exact key _ (steady_const (.error (.js e))) fun _ _ => rfl
      | some sid =>
        cases hd : P.snip sid with
        | none =>
          exact key _ (steady_const (.error (.model "unknown snippet"))) fun _ _ => by
            simp only [caught, hd]; rfl
        | some d =>
          refine key (fun base m => snippetScope C sc d [e, C.reset] >>= fun s =>
            renderFrom P C base m s d.body) ?_ fun _ _ => by simp only [caught, hd]
          exact steady_bind_const fun s hs => h N e sid d s hr rfl hd hs

mutual
theorem steady_list : ∀ (ns : List RNode) (sc : Scope V),
    (∀ n ∈ ns, ∀ s b, Starts P C sc n s b → Fine P C s b) →
    Steady (fun base m => rList P C (renderFrom P C base m) sc ns)
  | [], _, _ => steady_const (.ok [])
  | n :: ns, sc, h => by
    simp only [rList]
    exact steady_bind (steady_node n sc (h n List.mem_cons_self)) fun a =>
      steady_bind (steady_list ns sc fun n hn => h n (List.mem_cons_of_mem _ hn)) fun b =>
        steady_const (.ok (a ++ b))

theorem steady_node : ∀ (n : RNode) (sc : Scope V),
    (∀ s b, Starts P C sc n s b → Fine P C s b) →
    Steady (fun base m => rNode P C (renderFrom P C base m) sc n)
  | .text parts, sc, _ => by simp only [rNode]; exact steady_const _
  | .html e, sc, _ => by simp only [rNode]; exact steady_const _
  | .element ns tag as cs, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun d _ => steady_bind_const fun s hs => ?_
    exact steady_bind (steady_list cs s fun n hn s' b hb => h s' b (.element hs hn hb)) fun _ =>
      steady_const (.ok _)
  | .dynamic ns te as cs, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun v hv => ?_
    cases ht : C.truthy v with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact steady_const _
    | true =>
      simp only [↓reduceIte]
      cases C.string? v with
      | none => exact steady_const _
      | some t =>
        refine steady_bind_const fun d _ => steady_bind_const fun s hs => ?_
        exact steady_bind (steady_list cs s fun n hn s' b hb => h s' b (.dynamic hv ht hs hn hb))
          fun _ => steady_const (.ok _)
  | .ifb t c a, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun v hv => ?_
    cases ht : C.truthy v with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact steady_bind_const fun s hs =>
        steady_list a s fun n hn s' b hb => h s' b (.ifAlt hv ht hs hn hb)
    | true =>
      simp only [↓reduceIte]
      exact steady_bind_const fun s hs =>
        steady_list c s fun n hn s' b hb => h s' b (.ifCons hv ht hs hn hb)
  | .each coll ctx idx key body fb, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun v hv => steady_bind_const fun xs hxs =>
      steady_bind_const fun scs hscs => steady_bind_const fun keys _ => ?_
    split
    · exact steady_const _
    · split
      · rename_i he
        obtain rfl : xs = [] := by simpa using he
        exact steady_bind_const fun s hs =>
          steady_list fb s fun n hn s' b hb => h s' b (.eachElse hv hxs hs hn hb)
      · refine steady_bind (steady_mapR scs fun s0 h0 => ?_) fun parts => steady_const (.ok _)
        exact steady_bind_const fun s hs =>
          steady_list body s fun n hn s' b hb => h s' b (.eachBody hv hxs hscs h0 hs hn hb)
  | .key e body, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun _ _ => steady_bind_const fun s hs => ?_
    exact steady_list body s fun n hn s' b hb => h s' b (.key hs hn hb)
  | .await e pend tp tb cp cb hasCatch, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun v hv => steady_bind_const fun st hst => ?_
    cases st with
    | pending =>
      exact steady_bind_const fun s hs =>
        steady_list pend s fun n hn s' b hb => h s' b (.pending hv hst hs hn hb)
    | value w =>
      cases tp with
      | none =>
        exact steady_bind_const (x := pure []) fun bs hbs => steady_bind_const fun s hs =>
          steady_list tb s fun n hn s' b hb => h s' b (.fulfilled hv hst hbs hs hn hb)
      | some q =>
        exact steady_bind_const fun bs hbs => steady_bind_const fun s hs =>
          steady_list tb s fun n hn s' b hb => h s' b (.fulfilled hv hst hbs hs hn hb)
    | rejected w =>
      cases hasCatch with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact steady_const _
      | true =>
        simp only [↓reduceIte]
        cases cp with
        | none =>
          exact steady_bind_const (x := pure []) fun bs hbs => steady_bind_const fun s hs =>
            steady_list cb s fun n hn s' b hb => h s' b (.rejected hv hst hbs hs hn hb)
        | some q =>
          exact steady_bind_const fun bs hbs => steady_bind_const fun s hs =>
            steady_list cb s fun n hn s' b hb => h s' b (.rejected hv hst hbs hs hn hb)
  | .snippet _ _, _, _ => by simp only [rNode]; exact steady_const _
  | .constTag _ _, _, _ => by simp only [rNode]; exact steady_const _
  | .render f args opt, sc, h => by
    simp only [rNode]
    split
    · rename_i sid clo hl
      refine steady_bind_const fun vs hvs => ?_
      split
      · rename_i d hd
        exact steady_bind_const fun s hs => h s d.body (.snippet hl hvs hd hs)
      · exact steady_const _
    · exact steady_const _
    · exact steady_const _
  | .comp name props snips, sc, h => by
    simp only [rNode]
    refine steady_bind_const fun vals hv => ?_
    split
    · rename_i d hd
      exact steady_bind_const fun s hs => h s d.body (.component hv hd hs)
    · exact steady_const _
  | .boundary failed cs, sc, h => by
    have hc : Steady (fun base m => (do
        let s ← fragScope C sc cs
        rList P C (renderFrom P C base m) s cs)) :=
      steady_bind_const fun s hs =>
        steady_list cs s fun n hn s' b hb => h s' b (.boundary hs hn hb)
    simp only [boundary_eq]
    refine steady_caught P C hc fun N e sid d s hr hf hd hs => ?_
    subst hf
    refine h s d.body (.failed (k := N) ?_ hd hs)
    rw [render_eq_from]
    exact hr _ N (Nat.le_refl _)
end

/-- **component.recursive.** If the recursion of the user's code from the fragment `ns` in the scope
    `sc` terminates (there is no infinite chain of instantiations), then the fragment has one result
    `r`: from some bound on, `render` gives `r`, and it still does when the exhausted bound gives
    anything else instead of an error, so the bound is not reached. The program is arbitrary: a
    component can instantiate itself, directly or through others. -/
theorem recursion_terminates {sc : Scope V} {ns : List RNode}
    (h : Acc (fun y x => Instantiates P C x y) (sc, ns)) :
    ∃ N r, ∀ m, N ≤ m → render P C m sc ns = r ∧ ∀ base, renderFrom P C base m sc ns = r := by
  have main : ∀ x : Scope V × List RNode, Acc (fun y x => Instantiates P C x y) x →
      Fine P C x.1 x.2 := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      have hs : Steady (fun base m => (do
          let s ← fragScope C x.1 x.2
          rList P C (renderFrom P C base m) s x.2)) :=
        steady_bind_const fun s hs => steady_list P C x.2 s fun n hn s' b hb =>
          ih (s', b) ⟨s, n, hs, hn, hb⟩
      obtain ⟨N, r, hr⟩ := hs
      refine ⟨N + 1, r, fun base m hm => ?_⟩
      cases m with
      | zero => omega
      | succ m => exact hr base m (by omega)
  obtain ⟨N, r, hr⟩ := main (sc, ns) h
  exact ⟨N, r, fun m hm => ⟨by rw [render_eq_from]; exact hr _ m hm, fun base => hr base m hm⟩⟩

/-- **component.recursive with a measure**: if each instantiation of a component or snippet decreases a
    natural number `μ` of its scope and template (such as the depth of the data in a prop), every
    fragment has one result, which the bound does not limit. -/
theorem recursion_measure (μ : Scope V → List RNode → Nat)
    (hμ : ∀ sc ns s b, Instantiates P C (sc, ns) (s, b) → μ s b < μ sc ns) (sc : Scope V)
    (ns : List RNode) :
    ∃ N r, ∀ m, N ≤ m → render P C m sc ns = r ∧ ∀ base, renderFrom P C base m sc ns = r := by
  refine recursion_terminates P C (Subrelation.accessible (r := InvImage (· < ·) fun x => μ x.1 x.2)
    (fun h => hμ _ _ _ _ h) (InvImage.accessible _ (Nat.lt_wfRel.wf.apply _)))

/-- component.recursive for the DOM that instantiation creates: when the recursion terminates, the DOM
    of `mount` does not depend on the bound either. -/
theorem recursion_mount {sc : Scope V} {ns : List RNode}
    (h : Acc (fun y x => Instantiates P C x y) (sc, ns)) :
    ∃ N r, ∀ m, N ≤ m → ∀ g p, (mount P C g m p sc ns).map Inst.viewL = r := by
  obtain ⟨N, r, hr⟩ := recursion_terminates P C h
  exact ⟨N, r, fun m hm g p => by rw [mount_view]; exact (hr m hm).1⟩

end

/-! ## A component that instantiates itself for each child of a tree -/

/-- A tree of labels, the data of the component (component.recursive). -/
inductive LTree where
  | node (label : String) (kids : List LTree)

/-- An expression of the component `Tree`. -/
def treeJs (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The template of the component `Tree.svelte`, which imports itself (component.recursive):
    `<ul><li>{node.label}</li>{#each node.kids as k}<Tree node={k} />{/each}</ul>`. -/
def treeBody : List RNode :=
  [.element .html "ul" [] [.element .html "li" [] [.text [.expr (treeJs "node.label")]],
    .each (treeJs "node.kids") (some (treeJs "k")) none none
      [.comp "Tree" [("node", .expr (treeJs "k"))] []] []]]

/-- The program with the component `Tree` only. -/
def treeProg : Prog :=
  { snippets := [], comps := [("Tree", { props := [("node", none)], body := treeBody })] }

/-- What the expressions of `Tree` do, for an encoding `enc` of trees as values: the label and the
    children of the prop `node`, and the item `k` of the each block. -/
structure TreeHost (C : RCtx V) (enc : LTree → V) where
  labelV : LTree → V
  kidsV : LTree → V
  label : ∀ s t, s.lookup "node" = some (.val (enc t)) →
    C.eval s (treeJs "node.label") = .ok (labelV t)
  text : ∀ l ks, C.text (labelV (.node l ks)) = .ok l
  kids : ∀ s t, s.lookup "node" = some (.val (enc t)) →
    C.eval s (treeJs "node.kids") = .ok (kidsV t)
  list : ∀ l ks, C.list (kidsV (.node l ks)) = .ok (ks.map enc)
  bind : ∀ s v, C.bind s (treeJs "k") v = .ok [("k", v)]
  item : ∀ s v, s.lookup "k" = some (.val v) → C.eval s (treeJs "k") = .ok v
  defined : ∀ t, C.isUndefined (enc t) = false

/-- The scope of the instance of `Tree` for the tree `t`. -/
def treeScope (enc : LTree → V) (t : LTree) : Scope V := [("node", .val (enc t))]

/-- The state of an element without attributes. -/
def noAttrs : EData V := { attrs := [], classes := none, style := none, listeners := [] }

mutual
/-- The DOM of the component `Tree` for a tree: a list with the label and the DOM of each child. -/
def treeDom : LTree → Tree V
  | .node l ks => .elem .html "ul" noAttrs (.elem .html "li" noAttrs [.text l] :: treeDoms ks)
/-- The DOM of a list of trees. -/
def treeDoms : List LTree → List (Tree V)
  | [] => []
  | t :: ts => treeDom t :: treeDoms ts
end

mutual
/-- The number of instances on the longest chain of `Tree`. -/
def height : LTree → Nat
  | .node _ ks => heights ks + 1
/-- `height` for a list of trees. -/
def heights : List LTree → Nat
  | [] => 0
  | t :: ts => max (height t) (heights ts)
end

section
variable {C : RCtx V} {enc : LTree → V}

theorem tree_items (H : TreeHost C enc) (s : Scope V) : ∀ (vs : List V) (i : Nat),
    (indexed vs i).mapM (fun (x, i) => itemScope C s (some (treeJs "k")) none x i) =
      .ok (vs.map fun v => ("k", .val v) :: s)
  | [], _ => rfl
  | v :: vs, i => by
    have h := tree_items H s vs (i + 1)
    simp only [indexed, List.mapM_cons]
    rw [h]
    simp only [itemScope, H.bind]
    rfl

/-- An instance for the item `k`: its prop `node` has the value of `k`. -/
theorem tree_props (H : TreeHost C enc) (s : Scope V) (t : LTree) :
    [(("node" : String), AVal.expr (treeJs "k"))].mapM (fun (n, a) => do
        let v ← attrValue C (("k", .val (enc t)) :: s) a
        pure (n, v)) = .ok [("node", enc t)] := by
  simp only [List.mapM_cons, List.mapM_nil, attrValue,
    H.item (("k", .val (enc t)) :: s) (enc t) (by simp)]
  rfl

theorem tree_propScope (H : TreeHost C enc) (s : Scope V) (t : LTree) :
    propScope C s { props := [("node", none)], body := treeBody } [("node", enc t)] [] =
      .ok (treeScope enc t) := by
  simp [propScope, H.defined, treeScope]; rfl

/-- `heights` bounds the height of each child. -/
theorem height_le : ∀ {t : LTree} {ks : List LTree}, t ∈ ks → height t ≤ heights ks
  | t, k :: ks, h => by
    simp only [heights]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := height_le h; omega

/-- **component.recursive for data of any size**: a component that instantiates itself for each child
    of its prop renders every tree completely, whatever its depth and its numbers of children: from
    the bound `height t` on, the result is the DOM of the tree. -/
theorem tree_render (H : TreeHost C enc) : ∀ (t : LTree) (m : Nat), height t ≤ m →
    render treeProg C m (treeScope enc t) treeBody = .ok [treeDom t] := by
  intro t m
  induction m generalizing t with
  | zero => cases t; simp only [height]; omega
  | succ m ih =>
    intro hm
    obtain ⟨l, ks⟩ := t
    simp only [height] at hm
    have hn : (treeScope enc (.node l ks)).lookup "node" = some (.val (enc (.node l ks))) := by
      simp [treeScope]
    have hp : ∀ s : Scope V, ∀ ts : List LTree, (∀ t ∈ ts, t ∈ ks) →
        mapR (fun s => do
          let s ← fragScope C s [.comp "Tree" [("node", .expr (treeJs "k"))] []]
          rList treeProg C (render treeProg C m) s [.comp "Tree" [("node", .expr (treeJs "k"))] []])
          ((ts.map enc).map fun v => ("k", .val v) :: s) = .ok (ts.map fun t => [treeDom t]) := by
      intro s ts
      induction ts with
      | nil => intro _; rfl
      | cons t ts iht =>
        intro hts
        have h1 := ih t (by have := height_le (hts t List.mem_cons_self); omega)
        have h2 := iht fun t ht => hts t (List.mem_cons_of_mem _ ht)
        have hc : treeProg.comp "Tree" = some { props := [("node", none)], body := treeBody } := rfl
        have h3 : rList treeProg C (render treeProg C m) (("k", .val (enc t)) :: s)
            [.comp "Tree" [("node", .expr (treeJs "k"))] []] = .ok [treeDom t] := by
          have h5 := tree_props H s t
          have h6 := tree_propScope H (("k", .val (enc t)) :: s) t
          simp only [bind, Except.bind] at h5
          simp only [rList, rNode, hc, bind, Except.bind]
          rw [h5]
          simp only [h6, h1]
          rfl
        have h4 : fragScope C (("k", .val (enc t)) :: s)
            [.comp "Tree" [("node", .expr (treeJs "k"))] []] = .ok (("k", .val (enc t)) :: s) := rfl
        simp only [List.map_cons, mapR, h4, h3, bind, Except.bind]
        simp only [bind, Except.bind] at h2
        rw [h2]
        rfl
    have hd : ∀ ts : List LTree, (ts.map fun t => [(treeDom t : Tree V)]).flatten = treeDoms ts := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [treeDoms, ih]
    have hs : fragScope C (treeScope enc (.node l ks)) treeBody =
        .ok (treeScope enc (.node l ks)) := rfl
    have hdup : hasDup C.sameValueZero ([] : List V) = false := rfl
    have hi := tree_items H (treeScope enc (.node l ks)) (ks.map enc) 0
    have hq := hp (treeScope enc (.node l ks)) ks fun _ h => h
    generalize hS : treeScope enc (.node l ks) = S at *
    have e1 := H.label S _ hn
    have e2 := H.kids S _ hn
    have ha : attrsOf C false S [] = .ok noAttrs := rfl
    have hlf : fragScope C S [.text [.expr (treeJs "node.label")]] = .ok S := rfl
    have hli : rNode treeProg C (render treeProg C m) S
        (.element .html "li" [] [.text [.expr (treeJs "node.label")]]) =
          .ok [.elem .html "li" noAttrs [.text l]] := by
      simp [rList, rNode, textRun, ha, hlf, e1, H.text, bind, Except.bind, pure, Except.pure]
    have hea : rNode treeProg C (render treeProg C m) S
        (.each (treeJs "node.kids") (some (treeJs "k")) none none
          [.comp "Tree" [("node", .expr (treeJs "k"))] []] []) = .ok (treeDoms ks) := by
      simp only [rNode, e2, H.list, bind, Except.bind]
      rw [hi]
      simp only [bind, Except.bind] at hq
      cases ks with
      | nil => rfl
      | cons k ks =>
        simp only [eachKeys, pure, Except.pure, hdup] at hq ⊢
        simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        simp only [List.map_cons] at hq
        rw [hq, ← hd]
        rfl
    have hf : fragScope C S [.element .html "li" [] [.text [.expr (treeJs "node.label")]],
        .each (treeJs "node.kids") (some (treeJs "k")) none none
          [.comp "Tree" [("node", .expr (treeJs "k"))] []] []] = .ok S := rfl
    show (do
      let s ← fragScope C S treeBody
      rList treeProg C (render treeProg C m) s treeBody) = _
    rw [hs]
    show rList treeProg C (render treeProg C m) S treeBody = _
    have hul : rList treeProg C (render treeProg C m) S
        [.element .html "li" [] [.text [.expr (treeJs "node.label")]],
          .each (treeJs "node.kids") (some (treeJs "k")) none none
            [.comp "Tree" [("node", .expr (treeJs "k"))] []] []] =
          .ok (.elem .html "li" noAttrs [.text l] :: treeDoms ks) := by
      simp only [rList, hli, hea, bind, Except.bind, pure, Except.pure]
      simp
    generalize hB : [RNode.element .html "li" [] [.text [.expr (treeJs "node.label")]],
      .each (treeJs "node.kids") (some (treeJs "k")) none none
        [.comp "Tree" [("node", .expr (treeJs "k"))] []] []] = B at *
    have hT : treeBody = [.element .html "ul" [] B] := by rw [← hB]; rfl
    rw [hT]
    simp only [rList, rNode, ha, hf, hul, bind, Except.bind]
    rfl

/-- What a component node instantiates (sec-instantiatecomponent). -/
theorem starts_comp {P : Prog} {sc s : Scope V} {name : String} {props : List (String × AVal)}
    {snips : List (String × Nat)} {b : List RNode} (h : Starts P C sc (.comp name props snips) s b) :
    ∃ vals d, props.mapM (fun (n, a) => do
        let v ← attrValue C sc a
        pure (n, v)) = .ok vals ∧ P.comp name = some d ∧ propScope C sc d vals snips = .ok s ∧
      b = d.body := by
  cases h with
  | component h1 h2 h3 => exact ⟨_, _, h1, h2, h3, rfl⟩

/-- An instance for the node `l` with the children `ks` instantiates an instance for each child, and
    nothing else. -/
theorem tree_instantiates (H : TreeHost C enc) {l : String} {ks : List LTree} {s : Scope V}
    {b : List RNode}
    (h : Instantiates treeProg C (treeScope enc (.node l ks), treeBody) (s, b)) :
    ∃ t ∈ ks, s = treeScope enc t ∧ b = treeBody := by
  obtain ⟨s0, n, hf, hn, hst⟩ := h
  have e0 : fragScope C (treeScope enc (.node l ks)) treeBody =
    .ok (treeScope enc (.node l ks)) := rfl
  rw [e0] at hf
  cases hf
  obtain rfl := List.mem_singleton.mp hn
  cases hst with
  | element hf hn hst =>
    cases hf
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hst with
      | element hf hn hst =>
        obtain rfl := List.mem_singleton.mp hn
        cases hst
    · obtain rfl := List.mem_singleton.mp hn
      cases hst with
      | eachElse _ _ _ hn _ => cases hn
      | eachBody hv hl hs h0 hf hn hst =>
        rw [H.kids _ (.node l ks) (by rfl)] at hv
        cases hv
        rw [H.list] at hl
        cases hl
        rw [tree_items H] at hs
        cases hs
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h0
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        cases hf
        obtain rfl := List.mem_singleton.mp hn
        obtain ⟨vals, d, h1, h2, h3, rfl⟩ := starts_comp hst
        have h1' := (tree_props H (treeScope enc (.node l ks)) t).symm.trans h1
        cases h1'
        cases h2
        have h3' := (tree_propScope H _ t).symm.trans h3
        cases h3'
        exact ⟨t, ht, rfl, rfl⟩

/-- **The recursion of the tree component terminates** (component.recursive): the hypothesis of
    `recursion_terminates` holds for every tree, because each instantiation goes to a child. -/
theorem tree_acc (H : TreeHost C enc) (t : LTree) :
    Acc (fun y x => Instantiates treeProg C x y) (treeScope enc t, treeBody) := by
  induction h : sizeOf t using Nat.strongRecOn generalizing t with
  | ind n ih =>
    obtain ⟨l, ks⟩ := t
    refine ⟨_, fun y hy => ?_⟩
    obtain ⟨s, b⟩ := y
    obtain ⟨t, ht, rfl, rfl⟩ := tree_instantiates H hy
    refine ih (sizeOf t) ?_ t rfl
    have := List.sizeOf_lt_of_mem ht
    rw [← h]
    simp only [LTree.node.sizeOf_spec]
    omega

end

/-! ## Recursion that does not terminate -/

/-- A component that instantiates itself unconditionally: `Loop.svelte` with the template `<Loop />`. -/
def loopProg : Prog :=
  { snippets := [], comps := [("Loop", { props := [], body := [.comp "Loop" [] []] })] }

/-- The condition of component.recursive is needed: for a component that instantiates itself without an
    end, every bound is reached, so `render` never gives a DOM. (The implementation reports a stack
    overflow of the host.) -/
theorem loop_never (C : RCtx V) : ∀ n,
    render loopProg C n [] [.comp "Loop" [] []] = .error (.model "recursion bound exhausted")
  | 0 => rfl
  | n + 1 => by
    have h : render loopProg C (n + 1) [] [.comp "Loop" [] []] = (do
        let a ← render loopProg C n [] [.comp "Loop" [] []]
        pure (a ++ [])) := rfl
    rw [h, loop_never C n]
    rfl

/-- So the recursion of `Loop` does not terminate in the sense of `Instantiates`. -/
theorem loop_not_acc (C : RCtx V) :
    ¬ Acc (fun y x => Instantiates loopProg C x y) ([], [RNode.comp "Loop" [] []]) := by
  intro h
  obtain ⟨N, r, hr⟩ := recursion_terminates loopProg C h
  have h1 := (hr N (Nat.le_refl _)).2 fun _ _ => .ok []
  have h2 := (hr N (Nat.le_refl _)).1
  rw [loop_never] at h2
  subst h2
  have h3 : ∀ n, renderFrom loopProg C (fun _ _ => .ok []) n [] [.comp "Loop" [] []] = .ok [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : renderFrom loopProg C (fun _ _ => .ok []) (n + 1) [] [.comp "Loop" [] []] = (do
        let a ← renderFrom loopProg C (fun _ _ => .ok []) n [] [.comp "Loop" [] []]
        pure (a ++ [])) := rfl
      rw [h, ih]; rfl
  rw [h3] at h1
  cases h1

end SvelteRender.Pkg15Components05
