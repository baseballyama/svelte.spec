/-
  Annex D.8 (SvelteStyle), package "17-styling-11": the hypotheses of the theorems are satisfiable, and the
  conclusions are not empty (sec-annex-d-lean-checking). The examples use the configuration of the examples of package
  22-custom-renderers-04, with DOM components.
-/
import SvelteElements.Pkg17Styling11Command
import SvelteElements.Pkg22CustomRenderers04Examples

namespace SvelteElements.Pkg17Styling11.Examples

open SvelteCore SvelteRender SvelteElements
open SvelteRender.Unify (fragNs)
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers03.Cmd
open SvelteElements.Pkg22CustomRenderers03.Examples (js aExpr aText el sp txt ok_of)
open SvelteElements.Pkg22CustomRenderers04
open SvelteElements.Pkg22CustomRenderers04.Examples (exX ex_same ex_key s1 s2 s3 cp kid nodes dynNodes d1 d2 d3)

/-- The configuration of the examples of package 22-custom-renderers-04, whose component `Kid` is `<p></p>`, in the
    DOM. -/
def exD : CfgX TV := { exX with comp := fun _ => ⟨.dom, .html, fun _ => none⟩, keepStyle := true }
/-- The component that is mounted. -/
def o1 : Own := ⟨.dom, .html, fun _ => none⟩

/-- `DomProg`, `SameOK` and `KeyLaw` hold for the examples and for every program of the command. -/
theorem ex_dom : DomProg exD := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
theorem ex_same' : SameOK exD.base := ex_same
theorem ex_key' : KeyLaw exD.base := ⟨ex_key.symm, ex_key.trans⟩
example (name : String) (ns : Ns) (c : Component) : DomProg (Cmd.cfgOf [Cmd.mkSrc name [] ns 5 c]) :=
  Cmd.cmd_dom fun s hs => by simp at hs; rw [hs]; rfl
example (srcs : List Pkg22CustomRenderers04.Cmd.Src) : SameOK (Cmd.cfgOf srcs).base ∧ KeyLaw (Cmd.cfgOf srcs).base :=
  ⟨tiny_same _ _ _, tiny_key _ _ _⟩

/-- The names of the attributes of `kid` are different and custom properties (`Names`). -/
example : Names [("--a", some "x"), ("--b", none)] := ⟨by simp, by decide⟩

/-! ## Wrappers -/

/-- A tree as text: a wrapper is `<name style>`. -/
def show_ : NT TV → List String
  | .text _ s => [s]
  | .comment .. => []
  | .elem _ _ n _ cs => ["<" ++ n ++ ">"] ++ showL cs ++ ["</>"]
  | .wrapper _ ns vs cs => ["<" ++ wrapTag ns ++ " " ++ srvStyle ns vs ++ ">"] ++ showL cs ++ ["</>"]
where showL : List (NT TV) → List String
  | [] => []
  | t :: ts => show_ t ++ showL ts

/-- `<Box></Box><Kid --a={v} --b="" c="t" />`, with a value and with null (`wrapper_fragment`). -/
example : (evFragN exD 40 o1 (rootP o1 nodes s1)).toOption.map show_.showL =
      some ["<Box>", "</>", "<svelte-css-wrapper display: contents; --a: x;>", "<p>", "</>", "</>"] ∧
    (evFragN exD 40 o1 (rootP o1 nodes s3)).toOption.map show_.showL =
      some ["<Box>", "</>", "<svelte-css-wrapper display: contents; >", "<p>", "</>", "</>"] := by decide +kernel

/-- A dynamic component and `svelte:component` keep the wrapper without a component (`Content`, both cases). -/
example : (evFragN exD 40 o1 (rootP o1 dynNodes d2)).toOption.map show_.showL =
      some ["<svelte-css-wrapper display: contents; --a: y;>", "<p>", "</>", "</>",
        "<svelte-css-wrapper display: contents; --a: y;>", "</>"] := by decide +kernel

/-- The same component in `<svg>`, in `<math>`, and at a root whose regular elements are SVG elements. -/
example : (evFragN exD 40 o1 (rootP o1 [el .regular "div" [] [el .regular "svg" [] [.element kid],
        el .regular "math" [] [.element kid]]] s1)).toOption.map show_.showL =
      some ["<div>", "<svg>", "<g --a: x;>", "<p>", "</>", "</>", "</>", "<math>",
        "<svelte-css-wrapper display: contents; --a: x;>", "<p>", "</>", "</>", "</>", "</>"] ∧
    (evFragN exD 40 o1 (rootP o1 [el .regular "svg" [] [], .element kid] s1)).toOption.map show_.showL =
      some ["<svg>", "</>", "<g --a: x;>", "<p>", "</>", "</>"] := by decide +kernel

/-- The hypotheses of `root_svg`. -/
example : fragNs {} .html .rootLike [el .regular "svg" [] [], .element kid] = .svg :=
  root_svg {} .html (fun nd h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, rfl, .inr ⟨rfl, by decide +kernel⟩⟩
    · exact ⟨_, rfl, .inl rfl⟩) ⟨_, List.mem_cons_self, rfl⟩

/-- The hypothesis of `same_ns` for the content `<Kid />` of a block in MathML content, and the wrapper there. -/
example : fragNs {} .mathml .block [.element kid] = .mathml ∧ fragNs {} .svg .rootLike [.element kid] = .svg :=
  ⟨same_ns {} .mathml (.inr rfl) (by simp [Unify.nnodeOf, kid, BindEventsExt.Markup.leavesOf]),
   same_ns {} .svg (.inl rfl) (by simp [Unify.nnodeOf, kid, BindEventsExt.Markup.leavesOf])⟩

/-- Both sides of `inside_mathml` occur. -/
example : ("mrow" ∈ BindEventsExt.Markup.mathNames ∧ Unify.isSvgEl {} "mrow" [] = false) ∧
    "p" ∉ BindEventsExt.Markup.mathNames := by decide +kernel

/-! ## Props -/

/-- `Kid` with a prop `c` and a prop `--a`, both with the default value `null`: `c` has the value of the attribute, and
    `--a`, of which the element has an attribute, its default value (`comp_part`). -/
def exP : CfgX TV := { exD with
  base := { exD.base with comps := [("Kid", { body := [], props := [("--a", some (js "null")), ("c", some (js "null"))] })] } }
example : (planX exP {} .html s1 (.element kid)).toOption.map (fun ps => ps.map fun q => q.sc.map fun p => (p.1, match p.2 with
      | .val v => txt v
      | _ => "?")) =
    some [[("--a", txt .null), ("c", "t")]] := by decide +kernel

/-! ## Updates -/

/-- The hypotheses of `wrapper_update` hold for the update from `s1` to `s2`. -/
example : ∃ st lay len d1 d2, UpdateX exD .dom o1 nodes st 0 len ⟨.fragment, [], none⟩ [] lay (domL exD d2) ∧
    Level exD.base lay (domL exD d2) lay (domL exD d2) ∧ evFragN exD 40 o1 (rootP o1 nodes s1) = .ok d1 ∧
    evFragN exD 40 o1 (rootP o1 nodes s2) = .ok d2 ∧ keyEq exD.base [] [] = true ∧
    (∀ t ∈ d1, preK [] (domT exD t) ∈ eraseL lay) ∧ (∀ t ∈ d2, preK [] (domT exD t) ∈ domL exD d2) ∧
    Node.element kid ∈ nodes ∧ isComp kid = true ∧ customs kid.attributes ≠ [] ∧
    ((customs kid.attributes).map (·.1)).Nodup := by
  obtain ⟨d1, h1, _⟩ := ok_of (x := evFragN exD 40 o1 (rootP o1 nodes s1)) (f := fun _ => ()) (b := ()) (by decide +kernel)
  obtain ⟨d2, h2, _⟩ := ok_of (x := evFragN exD 40 o1 (rootP o1 nodes s2)) (f := fun _ => ()) (b := ()) (by decide +kernel)
  have h0 : Mounted exD.base (Store.empty.alloc 0 .fragment) 0 ⟨.fragment, [], none⟩ [] [] 1 :=
    mounted_target exD.base (r := ⟨.fragment, [], none⟩) (by simp [Store.alloc]) (.inr rfl) (Nat.lt_succ_self 0)
      (by simp) (fun y hy => by simp [Store.alloc, Store.empty, show y ≠ 0 by omega])
  obtain ⟨st, _, h⟩ := update_again exD ex_dom rfl ex_same' h0 h1 h2
  have pre : ∀ t : T TV Unit, preK [] t = t := fun t => by cases t <;> rfl
  refine ⟨st, _, _, d1, d2, h, .here _ _, h1, h2, rfl, fun t ht => ?_, fun t ht => ?_, by simp [nodes], rfl, ?_, ?_⟩
  · rw [erase_updL, pre]; exact domL_mem exD ht
  · rw [pre]; exact domL_mem exD ht
  · intro h
    have : (customs kid.attributes).length = 2 := by decide +kernel
    rw [h] at this; cases this
  · decide +kernel

/-- The hypotheses of `wrapper_mounted` hold after the mount in the scope `s1`, and the store has the wrapper. -/
example : ∃ st y as p' cs, (st : Store Nat TV) y =
    some ⟨.element (elN "svelte-css-wrapper") as, cs, some p'⟩ := by
  obtain ⟨d1, h1, _⟩ := ok_of (x := evFragN exD 40 o1 (rootP o1 nodes s1)) (f := fun _ => ()) (b := ()) (by decide +kernel)
  have h0 : Mounted exD.base (Store.empty.alloc 0 .fragment) 0 ⟨.fragment, [], none⟩ [] [] 1 :=
    mounted_target exD.base (r := ⟨.fragment, [], none⟩) (by simp [Store.alloc]) (.inr rfl) (Nat.lt_succ_self 0)
      (by simp) (fun y hy => by simp [Store.alloc, Store.empty, show y ≠ 0 by omega])
  obtain ⟨st, _, h⟩ := update_again exD ex_dom rfl ex_same' h0 h1 h1
  have pre : ∀ t : T TV Unit, preK [] t = t := fun t => by cases t <;> rfl
  obtain ⟨_, _, _, y, as, p', cs, _, _, _, g, _⟩ := wrapper_mounted exD ex_dom h.mounted (l := _) (fun t ht => .here ht) h1 (P0 := [])
    (fun t ht => by rw [erase_updL, pre]; exact domL_mem exD ht) (e := kid) (by simp [nodes]) rfl
    (fun h => by
      have : (customs kid.attributes).length = 2 := by decide +kernel
      rw [h] at this; cases this) (by decide +kernel)
  have e : wrapTag (fragNs (rootCtx .html).cls (rootCtx .html).inh .rootLike nodes) = "svelte-css-wrapper" := by decide +kernel
  exact ⟨st, y, as, p', _, e ▸ g⟩

/-- The calls of a mount and of two updates that change the component and its value: each wrapper is made once. -/
example : (do
    let t1 ← (evFragN exD 40 o1 (rootP o1 dynNodes d1)).toOption
    let t2 ← (evFragN exD 40 o1 (rootP o1 dynNodes d2)).toOption
    let t3 ← (evFragN exD 40 o1 (rootP o1 dynNodes d3)).toOption
    let made (cs : List (Call TV)) : List String := cs.filterMap fun c => match c with
      | .create false (.element n) => some (Pkg22CustomRenderers04.unEl n)
      | _ => none
    let a := updL exD.base 0 [] (domL exD t1) 1
    let b := updL exD.base 0 a.lay (domL exD t2) a.len
    pure (made a.calls, made b.calls, made (updL exD.base 0 b.lay (domL exD t3) b.len).calls)) =
  some (["svelte-css-wrapper", "p", "svelte-css-wrapper", "p"], [], ["p"]) := by decide +kernel

/-- The inline style over four runs of the effect: a value, another, none, a value again (`effect_history`). -/
example :
    let e0 := effect none [("--a", some "x"), ("--b", none)] (initStyle .html)
    let e1 := effect (some [("--a", some "x"), ("--b", none)]) [("--a", some "y"), ("--b", some "1")] e0
    let e2 := effect (some [("--a", some "y"), ("--b", some "1")]) [("--a", none), ("--b", some "1")] e1
    e0 = [("display", "contents"), ("--a", "x")] ∧ e1 = [("display", "contents"), ("--a", "y"), ("--b", "1")] ∧
      e2 = [("display", "contents"), ("--b", "1")] := by decide +kernel

/-! ## Inheritance -/

/-- `<div><svelte-css-wrapper --a="x"><p></p><i><b></b></i></svelte-css-wrapper></div>`, where the style sheet
    has `--a: q` for `div` and `--a: z` for the `i` in the wrapper, by its place. -/
def doc : List (NT TV) := [.elem [] .html "div" [] [.wrapper [] .html [("--a", some "x"), ("--b", none)]
  [.elem [] .html "p" [] [], .elem [] .html "i" [] [.elem [] .html "b" [] []]]]]
def sheet : Cascade TV := fun pa _ n _ => match n with
  | "div" => some "q"
  | "i" => if pa = [0, 0, 1] then some "z" else none
  | _ => none

/-- `p` has the value of the wrapper, and `b` that of the element `i` between, which `Clear` excludes. -/
example : (compL sheet "--a" none [] 0 doc).map (fun p => (p.2.1, p.2.2)) =
    [("div", some "q"), ("svelte-css-wrapper", some "x"), ("p", some "x"), ("i", some "z"), ("b", some "z")] := by
  decide +kernel

/-- The hypotheses of `custom_inherit` for `p`, and its conclusion. -/
example {n : String} {v : Option String} (h : ([0, 0, 0], n, v) ∈ compL sheet "--a" none [] 0 doc) :
    v = some "x" ∧ ∀ fallback, varOf v fallback = "x" :=
  custom_inherit sheet (p := [0, 0]) (kids := [.elem [] .html "p" [] [], .elem [] .html "i" [] [.elem [] .html "b" [] []]]) rfl (vs := [("--a", some "x"), ("--b", none)]) ⟨by simp, by decide⟩
    List.mem_cons_self (by decide) (by unfold Plain; decide +kernel) (r := [0])
    (show declOf sheet "--a" [0, 0, 0] (.elem [] .html "p" [] []) = none ∧ True from ⟨rfl, trivial⟩) h
/-- The hypotheses of `custom_unset` for `b`, whose value of `--b` is that of the parent `div` of the wrapper. -/
example {n : String} {v : Option String} (h : ([0, 0, 1, 0], n, v) ∈ compL (fun pa _ _ _ => if pa = [0] then some "q" else none) "--b" none [] 0 doc) :
    v = some "q" :=
  (custom_unset _ (p := [0, 0]) (kids := [.elem [] .html "p" [] [], .elem [] .html "i" [] [.elem [] .html "b" [] []]]) rfl (vs := [("--a", some "x"), ("--b", none)]) ⟨by simp, by decide⟩
    (List.mem_cons_of_mem _ List.mem_cons_self) (r := [1, 0]) ⟨rfl, rfl, trivial⟩ h).trans (by decide +kernel)
example : Plain "1px solid red" ∧ ¬ Plain "Inherit" ∧ ¬ Plain "calc(VAR(--b) * 2)" := by unfold Plain; decide +kernel

/-! ## The server -/

/-- The text of the output, with a value that has every escaped character. -/
example : String.ofList (srvHtml exD [.wrapper [] .html [("--a", some "\"&<"), ("--b", none), ("--c", some "1")] [.text [] "t"],
      .wrapper [] .svg [("--a", some "x")] []]) =
    "<svelte-css-wrapper style=\"display: contents; --a: &quot;&amp;&lt;; --c: 1;\">t</svelte-css-wrapper><g style=\"--a: x;\"></g>" := by
  decide +kernel

/-- The hypotheses of `server_style`, `server_tag` and `server_live`. -/
example : (customVals exD s1 (customs cp)).toOption.map (fun vs => (vs.map (·.1), (customDecls vs).length)) = some (["--a", "--b"], 1) ∧
    (∀ p ∈ ["--a", "--b"], ∀ c ∈ p.toList, c ≠ '&' ∧ c ≠ '"' ∧ c ≠ '<' ∧ c ≠ '\r') ∧
    SvelteSSR.noNul (srvStyle .html [("--a", some "x")]).toList = true ∧
    ∀ n, (n, some "") ∉ [("--a", some "x"), ("--b", none)] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun n h => by simp at h⟩

/-! ## svelte:self -/

/-- `<svelte:self --a={v} />` is the component element that the command evaluates (`self_comp`). -/
def selfEl : Element :=
  { form := .special .self, name := "svelte:self", nameSpan := sp, attributes := [.attribute (aExpr "--a" "v")],
    children := [], ending := .endTag, span := sp }
example : (match selfN "Kid" 9 (.element selfEl) with
    | .element e => some (e.name, isComp e, (customs e.attributes).map (·.1))
    | _ => none) = some (selfName "Kid", true, ["--a"]) := by decide +kernel

end SvelteElements.Pkg17Styling11.Examples
