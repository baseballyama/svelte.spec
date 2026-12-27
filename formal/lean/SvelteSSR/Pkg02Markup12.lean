/-
  Annex D.7 (SvelteSSR), package 02-markup-12: white space on the server.

  The client and the server run one program (`SvelteRender.Pkg02Markup12.progCo`), in which every fragment is white space
  processed (`SvelteRender.Pkg02Markup12.every_fragment`). `laid_server`: the instance and the server output of a fragment
  have the same texts, piece by piece, over the same nodes. `server`: this for every fragment of every component.
  `hydrates`: hydrating the server output of a component adopts every node, so no text is repaired. `pre_value_server`:
  the server output of a `pre` element whose content starts with the value of an expression tag has a line feed at the
  start of the value twice, and the HTML parser gives the content back.

  Clause references: sec-whitespace, sec-ssr-construct-output, sec-hydrate.
-/
import SvelteSSR.Theorems
import SvelteSSR.SsrIntHead
import SvelteRender.Pkg02Markup12Reqs

namespace SvelteSSR.Pkg02Markup12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt SvelteSSR
open SvelteRender.Pkg02Markup08 (lm_bind lm_pure lm_throw isRun partOf partsOf Made MadeL madeL_append made_text
  head_dropWhile mem_takeWhile_run)
open SvelteRender.Pkg02Markup12 (Laid isAside aside_none Frag Renders cleaned every_fragment placed isPre inPre)

variable {V L : Type}

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (P : Prog) (S : SCtx V)
  (M : Markers) (call : Scope V → List RNode → R V (List (DNode L)))

/-- The DOM nodes on the client and the server output of a piece of the nodes of a fragment, in the scope `sc`
    (sec-instantiatefragment, sec-ssr-construct-output): a run of texts and expression tags is one text, the same on the
    client and on the server, where an empty one has no serialization; any other node gives the instances and the server
    output of what it is lowered to. -/
inductive Both (sc : Scope V) : List Node → List (Tree V) → List (DNode L) → Prop
  | run {nds : List Node} {str : String} : nds ≠ [] → (∀ nd ∈ nds, isRun nd = true) →
      textRun S.srv sc (partsOf nds) = .ok str →
      Both sc nds [.text str] (if str = "" then [] else [.text str.toList])
  | node {nd : Node} {r : List RNode} {xs : List (Inst V)} {o : List (DNode L)} {n : Nat} {f : FCtx} {fns : Ns}
      {s s' : LState} : isRun nd = false → lowerNodeU comps renderCall n f fns nd s = .ok (r, s') →
      MadeL P S.srv sc r xs → sList P S M call sc r = .ok o →
      Both sc [nd] (Tree.stripL (Inst.viewL xs)) (dStripL o)

/-- The nodes of a fragment, its DOM nodes and its server output, piece by piece, in order; a run is maximal. -/
inductive BothL (sc : Scope V) : List Node → List (Tree V) → List (DNode L) → Prop
  | nil : BothL sc [] [] []
  | cons {nds rest : List Node} {ds ds' : List (Tree V)} {os os' : List (DNode L)} :
      Both comps renderCall P S M call sc nds ds os → BothL sc rest ds' os' →
      ((∀ nd ∈ nds, isRun nd = true) → ∀ nd ∈ rest.head?, isRun nd = false) →
      BothL sc (nds ++ rest) (ds ++ ds') (os ++ os')

variable {comps renderCall P S M call}

theorem aside_server {sc : Scope V} : ∀ {l : List RNode} {o : List (DNode L)}, (∀ r ∈ l, isAside r = true) →
    sList P S M call sc l = .ok o → dStripL o = []
  | [], _, _, h => by simp only [sList] at h; cases E.pure_ok h; rfl
  | r :: l, _, ha, h => by
    simp only [sList] at h
    obtain ⟨a, h1, h⟩ := E.bind_ok h
    obtain ⟨b, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    have h3 : dStripL a = [] := by
      have hr := ha r (List.mem_cons_self ..)
      cases r with
      | constTag _ _ => simp only [sNode] at h1; cases E.pure_ok h1; rfl
      | snippet _ _ => simp only [sNode] at h1; cases E.pure_ok h1; rfl
      | element ns t as cs =>
        simp only [sNode] at h1
        obtain ⟨_, _, h1⟩ := E.bind_ok h1
        obtain ⟨_, _, h1⟩ := E.bind_ok h1
        obtain ⟨_, _, h1⟩ := E.bind_ok h1
        cases E.pure_ok h1
        have : dSpecial t.toList = true := by
          simp only [isAside, isSpecialTag, List.contains_iff_mem] at hr
          simp only [dSpecial, List.any_eq_true]
          first
            | exact ⟨t, hr, by simp⟩
            | (obtain ⟨u, hu, he⟩ := hr; exact ⟨u, hu, by simp [eq_of_beq he]⟩)
        simp [dStripL, dStrip, this]
      | _ => cases hr
    rw [dStripL_append, h3, aside_server (fun r hr => ha r (List.mem_cons_of_mem _ hr)) h2]
    rfl

theorem run_both {sc : Scope V} {n : Nat} {f : FCtx} {fns : Ns}
    (ih : ∀ {l : List Node} {s s' : LState} {out : List RNode} {is : List (Inst V)} {o : List (DNode L)},
      lowerRunsU comps renderCall n f fns l s = .ok (out, s') → MadeL P S.srv sc out is →
        sList P S M call sc out = .ok o →
        BothL comps renderCall P S M call sc l (Tree.stripL (Inst.viewL is)) (dStripL o))
    (Q : Node → Bool) (G : Node → Option TPart) (hQ : ∀ x, Q x = isRun x) (hG : ∀ x, G x = partOf x)
    (nd : Node) (rest : List Node) (hn : isRun nd = true) {s s' : LState} {out : List RNode} {is : List (Inst V)}
    {o : List (DNode L)}
    (h : (do
        let tail ← lowerRunsU comps renderCall n f fns
          (List.drop (List.takeWhile Q (nd :: rest)).length (nd :: rest))
        pure (RNode.text (List.filterMap G (List.takeWhile Q (nd :: rest))) :: tail)) s = .ok (out, s'))
    (hm : MadeL P S.srv sc out is) (ho : sList P S M call sc out = .ok o) :
    BothL comps renderCall P S M call sc (nd :: rest) (Tree.stripL (Inst.viewL is)) (dStripL o) := by
  obtain rfl : Q = isRun := funext hQ
  obtain rfl : G = partOf := funext hG
  obtain ⟨tail, _, ht, h⟩ := lm_bind h
  obtain ⟨rfl, _⟩ := lm_pure h
  rw [← SvelteRender.Pkg02Markup12.dropWhile_drop] at ht
  simp only [sList] at ho
  obtain ⟨a, h1, ho⟩ := E.bind_ok ho
  obtain ⟨b, h2, ho⟩ := E.bind_ok ho
  cases E.pure_ok ho
  cases hm with
  | cons hx hxs =>
    obtain ⟨id, str, rfl, he⟩ := made_text hx
    simp only [sNode] at h1
    obtain ⟨str', he', h1⟩ := E.bind_ok h1
    cases E.pure_ok h1
    obtain rfl : str = str' := by rw [he] at he'; exact Except.ok.inj he'
    have hp : nd :: rest = (nd :: rest).takeWhile isRun ++ (nd :: rest).dropWhile isRun :=
      (List.takeWhile_append_dropWhile ..).symm
    have e1 : Tree.stripL (Inst.view (.text id str : Inst V)) = [.text str] := rfl
    have e2 : dStripL (if str = "" then ([] : List (DNode L)) else [.text str.toList]) =
        (if str = "" then [] else [.text str.toList]) := by split <;> rfl
    rw [Inst.viewL, Pkg02Markup12.stripL_append, e1, dStripL_append, e2]
    conv => arg 8; rw [hp]
    refine .cons (.run ?_ (fun x hx => mem_takeWhile_run _ hx) he) (ih ht hxs h2) (fun _ => head_dropWhile _)
    rw [List.takeWhile_cons, hn]; simp

theorem runs_both {sc : Scope V} : ∀ (n : Nat) {f : FCtx} {fns : Ns} {l : List Node} {s s' : LState}
    {out : List RNode} {is : List (Inst V)} {o : List (DNode L)},
    lowerRunsU comps renderCall n f fns l s = .ok (out, s') → MadeL P S.srv sc out is →
      sList P S M call sc out = .ok o →
      BothL comps renderCall P S M call sc l (Tree.stripL (Inst.viewL is)) (dStripL o)
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by simp only [lowerRunsU] at h; exact (lm_throw h).elim
  | n + 1, f, fns, [], _, _, _, _, _, h, hm, ho => by
    simp only [lowerRunsU] at h
    obtain ⟨rfl, _⟩ := lm_pure h
    simp only [sList] at ho
    cases E.pure_ok ho
    cases hm; exact .nil
  | n + 1, f, fns, nd :: rest, _, _, _, _, _, h, hm, ho => by
    simp only [lowerRunsU] at h
    split at h
    · exact run_both (runs_both n) _ _ (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _ rest rfl h hm ho
    · exact run_both (runs_both n) _ _ (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) _ rest rfl h hm ho
    · rename_i h1 h2
      have hr : isRun nd = false := by
        cases nd with
        | text t => exact (h1 t rfl rfl HEq.rfl).elim
        | expressionTag t => exact (h2 t rfl rfl HEq.rfl).elim
        | _ => rfl
      obtain ⟨r, _, hn, h⟩ := lm_bind h
      obtain ⟨tail, _, ht, h⟩ := lm_bind h
      obtain ⟨rfl, _⟩ := lm_pure h
      obtain ⟨xs, ys, rfl, h3, h4⟩ := madeL_append hm
      obtain ⟨a, b, h5, h6, rfl⟩ := (sList_append P S M call sc r tail _).mp ho
      rw [viewL_append, Pkg02Markup12.stripL_append, dStripL_append]
      exact .cons (nds := [nd]) (.node hr hn h3 h5) (runs_both n ht h4 h6)
        (fun h => by rw [h nd (by simp)] at hr; cases hr)

/-- **The client and the server give one fragment the same texts** (markup.whitespace.server, sec-ssr-construct-output): the
    DOM of an instance of the nodes `oc` and the server output of `oc`, in one scope, are made of the same pieces of the
    nodes `cl` of the fragment after white space processing; the text of each run is the same String. -/
theorem laid_server {oc : List RNode} {cl : List Node} (h : Laid comps renderCall oc cl) {sc : Scope V}
    {is : List (Inst V)} {o : List (DNode L)} (hm : MadeL P S.srv sc oc is) (ho : sList P S M call sc oc = .ok o) :
    BothL comps renderCall P S M call sc cl (Tree.stripL (Inst.viewL is)) (dStripL o) := by
  obtain ⟨aside, body, n, f, fns, s, s', rfl, h1, h2⟩ := h
  obtain ⟨xs, ys, rfl, h3, h4⟩ := madeL_append hm
  obtain ⟨a, b, h5, h6, rfl⟩ := (sList_append P S M call sc aside body _).mp ho
  rw [viewL_append, Pkg02Markup12.stripL_append, dStripL_append, aside_none h1 h3, aside_server h1 h5, List.nil_append,
    List.nil_append]
  exact runs_both n h2 h4 h6

end

section
variable {co : Rows.CompileRun} {renderCall : Js → Option (String × List Js × Bool)}
  {comps : List (String × List (String × Option Js) × List Node)} {P : Prog} {name : String}
  {tmpl as : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **Server rendering applies the white space processing of the client** (markup.whitespace.server), for every fragment of
    every component, at any depth: the program has one list of nodes `oc` for the fragment, the lowering of its nodes
    after white space processing (`cleaned`), and the DOM of every client instance of `oc` and the server output of `oc`
    have the same texts at the same places (`laid_server`). All theorems of `SvelteRender.Pkg02Markup12Reqs` are about
    `cleaned`, so they hold for the server output too. -/
theorem server (h : Frag co renderCall comps P name tmpl as g q c) :
    ∃ d oc, (name, d) ∈ P.comps ∧ (oc = d.body ∨ SvelteRender.Pkg02Markup12.In P.snippets d.body oc) ∧
      Laid (comps.map (·.1)) renderCall oc (cleaned g q c) ∧
      ∀ {V L : Type} (S : SCtx V) (M : Markers) (call : Scope V → List RNode → R V (List (DNode L))) (sc : Scope V)
        (is : List (Inst V)) (o : List (DNode L)), MadeL P S.srv sc oc is → sList P S M call sc oc = .ok o →
          BothL (comps.map (·.1)) renderCall P S M call sc (cleaned g q c) (Tree.stripL (Inst.viewL is)) (dStripL o) := by
  obtain ⟨d, oc, h1, h2, h3⟩ := every_fragment h
  exact ⟨d, oc, h1, h2, h3, fun S M call sc is o hm ho => laid_server h3 hm ho⟩

/-- **Hydration finds the same text** (markup.whitespace.server, sec-hydrate): for a component of a program that is compiled
    once for the client and for the server, the HTML of the server output is parsed and hydrated without a repair: every
    action of the hydration adopts a node of the server output, and the DOM is the one that `render` gives on the client.
    The other hypotheses are those of `SvelteSSR.ssr_hydrate`. -/
theorem hydrates (hp : SvelteRender.Pkg02Markup12.progCo co renderCall comps = .ok P) {d : CompDef}
    (hd : (name, d) ∈ P.comps) {V : Type} {S : SCtx V} (hL : S.Lawful) (hP : progAdm P) {M : Markers} (hM : M.OK)
    {fuel n : Nat} {sc : Scope V} {is : List (Inst V)} (h : mount P S.srv fuel n [] sc d.body = .ok is)
    (hadm : tadmList d.body = true) (hh : Inst.healthyL is = true) (ht : Inst.tsepL M is = true)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode (Lis V))))) = true) :
    (∃ props tmpl, (name, props, tmpl) ∈ comps ∧
      Laid (comps.map (·.1)) renderCall d.body (cleaned (Rows.rootCtxCo co tmpl) .rootLike tmpl)) ∧
    ∃ bodyNodes headNodes ts body head log, ssrTree P S M n sc d.body = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc d.body = .ok ts ∧
      hydrate P S M fuel n sc d.body (parseHtml (serList bodyNodes)) headNodes false = .hydrated is body head log ∧
      stripList body = domOfL (Tree.stripL ts) ∧ log.all HAction.adopting = true := by
  refine ⟨SvelteRender.Pkg02Markup12.body_laid hp hd, ?_⟩
  obtain ⟨b, hn, ts, h1, h2, body, head, log, h3, h4, -, h5⟩ :=
    ssr_hydrate P S hL hP M hM fuel n sc d.body is [] [] [] [] false h hadm hh ht rfl rfl hwf
  simp only [List.nil_append, List.append_nil] at h3
  exact ⟨b, hn, ts, body, head, log, h1, h2, h3, by simpa [stripList] using h4, h5⟩

/-- **The line feed of a value on the server** (markup.whitespace.pre-newline-value): when the content `c` of a `pre` element
    of the HTML namespace starts with an expression tag whose String starts with a line feed, the first node of the server
    output of `c` is a text that starts with this String, the HTML has another line feed before it, which the HTML parser
    drops, and the parsed element has the whole content, with the line feed of the value. -/
theorem pre_value_server (h : Frag co renderCall comps P name tmpl as g q c) (ha : ∃ m ∈ as, isPre m = true)
    {x : ExpressionTag} {rest : List Node} (hp : placed c = .expressionTag x :: rest) :
    ∃ d oc, (name, d) ∈ P.comps ∧ (oc = d.body ∨ SvelteRender.Pkg02Markup12.In P.snippets d.body oc) ∧
      Laid (comps.map (·.1)) renderCall oc (cleaned g q c) ∧
      ∀ {V L : Type} (S : SCtx V) (M : Markers) (call : Scope V → List RNode → R V (List (DNode L))) (sc : Scope V)
        (is : List (Inst V)) (o : List (DNode L)), MadeL P S.srv sc oc is → sList P S M call sc oc = .ok o →
          ∃ v s, S.srv.eval sc x.expr = .ok v ∧ S.srv.text v = .ok s ∧ ∀ u, s.toList = '\n' :: u →
            ∃ r o', dStripL o = .text ('\n' :: u ++ r) :: o' ∧
              ∀ (attrs : List (Str × Str)) (ls : List L),
                serNode (.element .html "pre".toList attrs ls (dStripL o)) =
                  '<' :: "pre".toList ++ serAttrs attrs ++ ['>'] ++
                    ('\n' :: serList (dStripL o) ++ '<' :: '/' :: "pre".toList ++ ['>']) ∧
                (wfList .html [.element .html "pre".toList attrs ls (dStripL o)] = true →
                  parseHtml (serList [.element .html "pre".toList attrs ls (dStripL o)]) =
                    [.element .html "pre".toList attrs ls (.text ('\n' :: u ++ r) :: o')]) := by
  have hc : cleaned g q c = .expressionTag x :: rest :=
    (SvelteRender.Pkg02Markup12.pre_newline_value h ha hp).2.1
  obtain ⟨d, oc, h1, h2, h3, h4⟩ := server h
  refine ⟨d, oc, h1, h2, h3, ?_⟩
  intro V L S M call sc is o hm ho
  have hb := h4 S M call sc is o hm ho
  rw [hc] at hb
  generalize hz : Node.expressionTag x :: rest = z at hb
  generalize he : dStripL o = e at hb ⊢
  generalize Tree.stripL (Inst.viewL is) = w at hb
  cases hb with
  | nil => cases hz
  | @cons nds rest' ds ds' os os' hpc _ _ =>
    cases hpc with
    | @run _ str hne _ hs =>
      cases nds with
      | nil => exact absurd rfl hne
      | cons w nds =>
        simp only [List.cons_append, List.cons.injEq] at hz
        obtain ⟨rfl, -⟩ := hz
        have hs : textRun S.srv sc (.expr x.expr :: partsOf nds) = .ok str := hs
        simp only [textRun] at hs
        obtain ⟨v, h5, hs⟩ := E.bind_ok hs
        obtain ⟨s, h6, hs⟩ := E.bind_ok hs
        obtain ⟨r, _, hs⟩ := E.bind_ok hs
        have hs := E.pure_ok hs
        refine ⟨v, s, h5, h6, fun u hu => ⟨r.toList, os', ?_⟩⟩
        have hl : str.toList = '\n' :: u ++ r.toList := by rw [← hs]; simp [hu]
        have h0 : str ≠ "" := by intro e; rw [e] at hl; cases hl
        have e1 : (if str = "" then ([] : List (DNode L)) else [.text str.toList]) ++ os' =
            .text ('\n' :: u ++ r.toList) :: os' := by simp [h0, hl]
        refine ⟨e1, fun attrs ls => ⟨?_, fun hw => ?_⟩⟩
        · rw [e1]
          have a1 : voidIn .html "pre".toList = false := by decide
          have a2 : rawIn .html "pre".toList = false := by decide
          have a3 : ∀ t : Str, preLF .html "pre".toList (.text ('\n' :: t) :: os') = ['\n'] := by
            intro t
            unfold preLF
            rw [ite_eq_left ⟨rfl, by decide, rfl⟩]
          simp only [serNode, a1, a2, a3, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append,
            List.nil_append]
        · rw [parse_serialize _ hw, e1]
    | node hn =>
      simp only [List.cons_append, List.cons.injEq] at hz
      obtain ⟨rfl, -⟩ := hz
      cases hn

end

end SvelteSSR.Pkg02Markup12
