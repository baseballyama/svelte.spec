/-
  Annex D.7 (SvelteSSR): the head of the core language with hoisting
  (sec-annex-d-ssr-int-head).

  `ssrTree` collects the content of the `svelte:head` elements in document order
  (sec-annex-d-ssr-simplifications), and `Head.CTree` (`FullHead.lean`) states hoisting as the
  definition of `partsOf` over a tree of instances that is not derived from `sRender`. This file
  models hoisting in the core language itself, as sec-svelte-head-order describes it: the
  `svelte:head` element of a component "is instantiated (on the client) or rendered (on the
  server) before the other nodes of the component's template, wherever it appears in the
  template". `hoistF` moves the `svelte:head` elements of a template to its start, keeping the
  order of the other nodes, and `hoistP` does so for every component of a program (a
  `svelte:head` is only allowed at the top level of a component, sec-svelte-head early errors,
  so snippets are unchanged). The server (`sRender`) and the client (`mount`, `hydrate`) are the
  existing machines, run on the hoisted program. `hoistF` and `hoistP` encode svelte-head.hoisted
  as a transformation of the program, not as a step of the machines: the theorems below are
  consequences of that encoding (`sList_append` and filters over it), and that the client mounts
  `hoistP P` is an assumption, not a result.

  * `fragScope_hoist`: hoisting does not change the scope of a template (its const tags and
    snippets keep their order).
  * `sList_hoist`: the server output of a hoisted template is the output of its `svelte:head`
    elements followed by the output of its other nodes; the body (without special elements) is
    the body of the template as written, and the head is the head content of the `svelte:head`
    elements followed by that of the other nodes (svelte-head.hoisted, svelte-head.server.order).
  * `head_before_components`: for a template `pre ++ h :: post` whose only `svelte:head` is `h`,
    the head of the hoisted render starts with the content of `h`, then the head content of
    `pre` (for example components rendered before `h` in the source), then that of `post`
    (svelte-head.hoisted, "even if the svelte:head element comes after that component in the
    source").
  * `comp_hoisted`: in the hoisted program, the server output of every component instance is
    the output of its own `svelte:head` followed by the rest of its template, so its head content
    precedes the head content of every component that its template renders (svelte-head.hoisted).
  * `ssr_hydrate_hoisted`: `ssr_hydrate_all` instantiated with the hoisted program; it holds
    for any program and says nothing specific about hoisting (svelte-head.hydrate).
-/
import SvelteSSR.SsrIntAttrs

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Hoisting -/

/-- Whether a node of a template is a `svelte:head` element (sec-svelte-head). -/
def isHeadNode : RNode → Bool
  | .element _ tag _ _ => tag == "svelte:head"
  | _ => false

/-- A template with its `svelte:head` elements moved to its start, the other nodes in order
    (sec-svelte-head-order: the `svelte:head` element of a component is hoisted). -/
def hoistF (ns : List RNode) : List RNode :=
  ns.filter isHeadNode ++ ns.filter (fun n => !isHeadNode n)

/-- A program whose component templates are hoisted (sec-svelte-head-order). Snippet bodies are
    unchanged: a `svelte:head` element is only allowed at the top level of a component
    (sec-svelte-head, `svelte_meta_invalid_placement`). -/
def hoistP (P : Prog) : Prog :=
  { P with comps := P.comps.map (fun c => (c.1, { c.2 with body := hoistF c.2.body })) }

theorem hoistP_snip (P : Prog) (sid : Nat) : (hoistP P).snip sid = P.snip sid := rfl

theorem lookup_map_snd {α β : Type} [BEq α] (f : β → β) :
    ∀ (l : List (α × β)) (a : α), (l.map (fun c => (c.1, f c.2))).lookup a = (l.lookup a).map f
  | [], _ => rfl
  | (k, v) :: l, a => by
    simp only [List.map_cons, List.lookup]
    split
    · rfl
    · exact lookup_map_snd f l a

theorem hoistP_comp (P : Prog) (name : String) :
    (hoistP P).comp name = (P.comp name).map (fun d => { d with body := hoistF d.body }) := by
  simp only [hoistP, Prog.comp]
  exact lookup_map_snd (fun d : CompDef => { d with body := hoistF d.body }) P.comps name

/-! ## The scope of a hoisted template -/

section scope
variable (C : RCtx V)

theorem constBinds_heads (sc : Scope V) :
    ∀ (ns : List RNode), constBinds C sc (ns.filter isHeadNode) = pure sc
  | [] => rfl
  | n :: ns => by
    rw [List.filter_cons]
    split
    · rename_i h
      cases n <;> simp [isHeadNode] at h
      simp only [constBinds]
      exact constBinds_heads sc ns
    · exact constBinds_heads sc ns

theorem constBinds_others (sc : Scope V) :
    ∀ (ns : List RNode), constBinds C sc (ns.filter (fun n => !isHeadNode n)) = constBinds C sc ns
  | [] => rfl
  | n :: ns => by
    rw [List.filter_cons]
    split
    · cases n with
      | constTag pat init =>
        simp only [constBinds]
        congr 1
        funext v
        congr 1
        funext bs
        exact constBinds_others _ ns
      | _ => simp only [constBinds]; exact constBinds_others sc ns
    · rename_i h
      cases n <;> simp [isHeadNode] at h
      simp only [constBinds]
      exact constBinds_others sc ns

theorem constBinds_append_pure (sc : Scope V) (a b : List RNode) (ha : constBinds C sc a = pure sc)
    (hna : ∀ n ∈ a, ∀ pat init, n ≠ .constTag pat init) :
    constBinds C sc (a ++ b) = constBinds C sc b := by
  induction a with
  | nil => rfl
  | cons n a ih =>
    cases n with
    | constTag pat init => exact absurd rfl (hna _ List.mem_cons_self pat init)
    | _ =>
      simp only [List.cons_append, constBinds] at ha ⊢
      exact ih ha (fun m hm => hna m (List.mem_cons_of_mem _ hm))

theorem snippetBinds_heads (sc : Scope V) :
    ∀ (ns : List RNode), snippetBinds sc (ns.filter isHeadNode) = []
  | [] => rfl
  | n :: ns => by
    rw [List.filter_cons]
    split
    · rename_i h
      cases n <;> simp [isHeadNode] at h
      simp only [snippetBinds]
      exact snippetBinds_heads sc ns
    · exact snippetBinds_heads sc ns

theorem snippetBinds_others (sc : Scope V) :
    ∀ (ns : List RNode), snippetBinds sc (ns.filter (fun n => !isHeadNode n)) = snippetBinds sc ns
  | [] => rfl
  | n :: ns => by
    rw [List.filter_cons]
    split
    · cases n <;> simp only [snippetBinds] <;> rw [snippetBinds_others sc ns]
    · rename_i h
      cases n <;> simp [isHeadNode] at h
      simp only [snippetBinds]
      exact snippetBinds_others sc ns

theorem snippetBinds_append (sc : Scope V) :
    ∀ (a b : List RNode), snippetBinds sc (a ++ b) = snippetBinds sc a ++ snippetBinds sc b
  | [], _ => rfl
  | n :: a, b => by
    cases n <;> simp only [List.cons_append, snippetBinds, snippetBinds_append sc a b] <;> rfl

/-- **Hoisting does not change the scope of a template** (sec-scopes-runtime,
    sec-svelte-head-order): its const tags and snippet blocks keep their order. -/
theorem fragScope_hoist (sc : Scope V) (ns : List RNode) :
    fragScope C sc (hoistF ns) = fragScope C sc ns := by
  have hna : ∀ n ∈ ns.filter isHeadNode, ∀ pat init, n ≠ .constTag pat init := by
    intro n hn pat init e
    subst e
    simp [isHeadNode] at hn
  simp only [fragScope, hoistF, constBinds_append_pure C sc _ _ (constBinds_heads C sc ns) hna,
    constBinds_others]
  congr 1
  funext sc1
  rw [snippetBinds_append, snippetBinds_heads, snippetBinds_others]
  rfl

end scope

/-! ## The server output of a hoisted template -/

section server
variable (P : Prog) (S : SCtx V) (M : Markers) {L : Type}
  (call : Scope V → List RNode → R V (List (DNode L)))

theorem sList_append (s : Scope V) :
    ∀ (a b : List RNode) (out : List (DNode L)), sList P S M call s (a ++ b) = .ok out ↔
      ∃ oa ob, sList P S M call s a = .ok oa ∧ sList P S M call s b = .ok ob ∧ out = oa ++ ob
  | [], b, out => by
    simp only [List.nil_append]
    constructor
    · intro h; exact ⟨[], out, rfl, h, rfl⟩
    · rintro ⟨oa, ob, ha, hb, rfl⟩
      simp only [sList] at ha
      cases E.pure_ok ha
      exact hb
  | n :: a, b, out => by
    simp only [List.cons_append]
    constructor
    · intro h
      simp only [sList] at h
      obtain ⟨x, hx, h⟩ := E.bind_ok h
      obtain ⟨y, hy, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨oa, ob, ha, hb, rfl⟩ := (sList_append s a b y).mp hy
      refine ⟨x ++ oa, ob, ?_, hb, by simp⟩
      simp only [sList, bind_ok_eq hx, bind_ok_eq ha]
      rfl
    · rintro ⟨oa, ob, ha, hb, rfl⟩
      simp only [sList] at ha
      obtain ⟨x, hx, ha⟩ := E.bind_ok ha
      obtain ⟨y, hy, ha⟩ := E.bind_ok ha
      cases E.pure_ok ha
      have := (sList_append s a b (y ++ ob)).mpr ⟨y, ob, hy, hb, rfl⟩
      simp only [sList, bind_ok_eq hx, bind_ok_eq this, List.append_assoc]
      rfl

/-- The server output of a `svelte:head` element is one special pseudo-element, which the body
    leaves out (svelte-head.server, sec-cleanfragmentnodes step 1). -/
theorem sNode_head (s : Scope V) (n : RNode) (hn : isHeadNode n = true) (out : List (DNode L))
    (h : sNode P S M call s n = .ok out) :
    ∃ ns as kids, out = [.element ns headName as [] kids] := by
  cases n <;> simp [isHeadNode] at hn
  rename_i ns tag as cs
  subst hn
  simp only [sNode] at h
  obtain ⟨d, -, h⟩ := E.bind_ok h
  obtain ⟨s', -, h⟩ := E.bind_ok h
  obtain ⟨k, -, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact ⟨ns, dAttrs d, k, rfl⟩

/-- The server output of nodes that are all `svelte:head` elements: their pseudo-elements, which
    the body leaves out (svelte-head.server). -/
theorem sList_heads (s : Scope V) :
    ∀ (ns : List RNode) (out : List (DNode L)), (∀ n ∈ ns, isHeadNode n = true) →
      sList P S M call s ns = .ok out →
      dStripL out = [] ∧ ∀ x ∈ out, ∃ ns as kids, x = .element ns headName as [] kids
  | [], out, _, h => by simp only [sList] at h; cases E.pure_ok h; simp [dStripL]
  | n :: ns, out, hh, h => by
    simp only [sList] at h
    obtain ⟨x, hx, h⟩ := E.bind_ok h
    obtain ⟨y, hy, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨ns', as, kids, rfl⟩ := sNode_head P S M call s n (hh n List.mem_cons_self) x hx
    obtain ⟨h1, h2⟩ := sList_heads s ns y (fun m hm => hh m (List.mem_cons_of_mem _ hm)) hy
    refine ⟨?_, ?_⟩
    · have : dSpecial headName = true := by decide
      simp [dStripL, dStrip, this, h1]
    · intro z hz
      simp only [List.singleton_append, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨ns', as, kids, rfl⟩
      · exact h2 z hz

/-- The server output of a template and of its nodes other than `svelte:head` elements have
    the same body (svelte-head.server: a `svelte:head` element outputs nothing in the body). -/
theorem sList_others (s : Scope V) :
    ∀ (ns : List RNode) (out : List (DNode L)), sList P S M call s ns = .ok out →
      ∃ oO, sList P S M call s (ns.filter (fun n => !isHeadNode n)) = .ok oO ∧
        dStripL oO = dStripL out ∧
        ∃ oH, sList P S M call s (ns.filter isHeadNode) = .ok oH
  | [], out, h => by
    simp only [sList] at h; cases E.pure_ok h
    exact ⟨[], rfl, rfl, [], rfl⟩
  | n :: ns, out, h => by
    simp only [sList] at h
    obtain ⟨x, hx, h⟩ := E.bind_ok h
    obtain ⟨y, hy, h⟩ := E.bind_ok h
    cases E.pure_ok h
    obtain ⟨oO, hO, hstrip, oH, hH⟩ := sList_others s ns y hy
    rw [List.filter_cons, List.filter_cons]
    by_cases hn : isHeadNode n = true
    · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      refine ⟨oO, hO, ?_, x ++ oH, ?_⟩
      · obtain ⟨ns', as, kids, rfl⟩ := sNode_head P S M call s n hn x hx
        have : dSpecial headName = true := by decide
        simp [dStripL, dStrip, this, hstrip]
      · simp only [sList, bind_ok_eq hx, bind_ok_eq hH]; rfl
    · simp only [hn, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      refine ⟨x ++ oO, ?_, ?_, oH, hH⟩
      · simp only [sList, bind_ok_eq hx, bind_ok_eq hO]; rfl
      · rw [dStripL_append, dStripL_append, hstrip]

/-- **The server output of a hoisted template** (svelte-head.hoisted, svelte-head.server,
    svelte-head.server.order, sec-svelte-head-order): when a template renders, its hoisted form
    renders too, as the output `oH` of its `svelte:head` elements followed by the output `oO` of
    its other nodes. The body is that of the template as written (hoisting moves only head
    content), and the head is the head content of the template's own `svelte:head` elements
    followed by the head content of every other node, whatever the source order. -/
theorem sList_hoist (s : Scope V) (ns : List RNode) (out : List (DNode L))
    (h : sList P S M call s ns = .ok out) :
    ∃ oH oO, sList P S M call s (hoistF ns) = .ok (oH ++ oO) ∧
      sList P S M call s (ns.filter isHeadNode) = .ok oH ∧
      sList P S M call s (ns.filter (fun n => !isHeadNode n)) = .ok oO ∧
      dStripL (oH ++ oO) = dStripL out ∧
      dHeadL M (oH ++ oO) = dHeadL M oH ++ dHeadL M oO ∧
      (∀ x ∈ oH, ∃ ns as kids, x = .element ns headName as [] kids) := by
  obtain ⟨oO, hO, hstrip, oH, hH⟩ := sList_others P S M call s ns out h
  obtain ⟨hH1, hH2⟩ := sList_heads P S M call s _ oH (fun n hn => by simpa using (List.mem_filter.mp hn).2) hH
  refine ⟨oH, oO, (sList_append P S M call s _ _ _).mpr ⟨oH, oO, hH, hO, rfl⟩, hH, hO, ?_,
    dHeadL_append M oH oO, hH2⟩
  rw [dStripL_append, hH1, List.nil_append, hstrip]

/-- **The head content of a component's `svelte:head` precedes that of the components its
    template renders, even those before it in the source** (svelte-head.hoisted): for a template
    `pre ++ h :: post` whose only `svelte:head` element is `h`, the head of the hoisted render is
    the head content of `h`, then the head content of `pre`, then that of `post`, while the
    template as written gives the head content of `pre` first. -/
theorem head_before_components (s : Scope V) (pre post : List RNode) (h : RNode)
    (hh : isHeadNode h = true) (hpre : ∀ n ∈ pre, isHeadNode n = false)
    (hpost : ∀ n ∈ post, isHeadNode n = false) (out : List (DNode L))
    (hout : sList P S M call s (pre ++ h :: post) = .ok out) :
    ∃ oh opre opost, sList P S M call s (hoistF (pre ++ h :: post)) = .ok (oh ++ (opre ++ opost)) ∧
      sNode P S M call s h = .ok oh ∧ sList P S M call s pre = .ok opre ∧
      sList P S M call s post = .ok opost ∧
      dHeadL M (oh ++ (opre ++ opost)) = dHeadL M oh ++ dHeadL M opre ++ dHeadL M opost ∧
      dHeadL M out = dHeadL M opre ++ dHeadL M oh ++ dHeadL M opost := by
  have fH : (pre ++ h :: post).filter isHeadNode = [h] := by
    rw [List.filter_append, List.filter_cons, List.filter_eq_nil_iff.mpr (fun n hn => by simp [hpre n hn]),
      List.filter_eq_nil_iff.mpr (fun n hn => by simp [hpost n hn])]
    simp [hh]
  have fO : (pre ++ h :: post).filter (fun n => !isHeadNode n) = pre ++ post := by
    rw [List.filter_append, List.filter_cons, List.filter_eq_self.mpr (fun n hn => by simp [hpre n hn]),
      List.filter_eq_self.mpr (fun n hn => by simp [hpost n hn])]
    simp [hh]
  obtain ⟨oa, ob, ha, hb, rfl⟩ := (sList_append P S M call s pre (h :: post) out).mp hout
  simp only [sList] at hb
  obtain ⟨oh, hoh, hb⟩ := E.bind_ok hb
  obtain ⟨op, hop, hb⟩ := E.bind_ok hb
  cases E.pure_ok hb
  refine ⟨oh, oa, op, ?_, hoh, ha, hop, ?_, ?_⟩
  · simp only [hoistF, fH, fO]
    refine (sList_append P S M call s _ _ _).mpr ⟨oh, oa ++ op, ?_, ?_, rfl⟩
    · simp only [sList, bind_ok_eq hoh]; simp; rfl
    · exact (sList_append P S M call s _ _ _).mpr ⟨oa, op, ha, hop, rfl⟩
  · simp [dHeadL_append, List.append_assoc]
  · simp [dHeadL_append, List.append_assoc]

end server

/-! ## Hoisting at every component of a program -/

/-- **Every component instance of a hoisted program outputs its own head content first**
    (svelte-head.hoisted, svelte-head.server.order): in the server output of `hoistP P`, the
    block of a component instance is the output of the `svelte:head` of the component followed
    by the output of the rest of its template, rendered in the component's scope; so the head
    content of the component precedes the head content of every component that its template
    renders. -/
theorem comp_hoisted (P : Prog) (S : SCtx V) (M : Markers) {L : Type} (n : Nat) (sc : Scope V)
    (name : String) (props : List (String × AVal)) (snips : List (String × Nat)) (d : CompDef)
    (hd : P.comp name = some d) (out : List (DNode L))
    (h : sNode (hoistP P) S M (sRender (hoistP P) S M n) sc (.comp name props snips) = .ok out) :
    ∃ s0 s1 oH oO, out = blk1 M .comp (oH ++ oO) ∧
      fragScope S.srv s0 d.body = .ok s1 ∧
      sList (hoistP P) S M (sRender (hoistP P) S M (n - 1)) s1 (d.body.filter isHeadNode) = .ok oH ∧
      sList (hoistP P) S M (sRender (hoistP P) S M (n - 1)) s1
        (d.body.filter (fun x => !isHeadNode x)) = .ok oO ∧
      dHeadL M (oH ++ oO) = dHeadL M oH ++ dHeadL M oO := by
  simp only [sNode] at h
  obtain ⟨vals, -, h⟩ := E.bind_ok h
  rw [hoistP_comp, hd] at h
  simp only [Option.map_some] at h
  obtain ⟨s0, -, h⟩ := E.bind_ok h
  obtain ⟨c, hc, h⟩ := E.bind_ok h
  cases E.pure_ok h
  cases n with
  | zero => simp [sRender] at hc
  | succ n =>
    simp only [sRender] at hc
    obtain ⟨s1, hs1, hc⟩ := E.bind_ok hc
    rw [fragScope_hoist] at hs1
    obtain ⟨oH, oO, hH, hO, rfl⟩ := (sList_append (hoistP P) S M _ s1 _ _ c).mp hc
    exact ⟨s0, s1, oH, oO, rfl, hs1, hH, hO, dHeadL_append M oH oO⟩

/-- **Hydrating the hoisted program** (svelte-head.hydrate, sec-annex-d-ssr-int-head): the
    compiler hoists `svelte:head` for the server and the client alike, so the client mounts
    `hoistP P` and claims head blocks in hoisted order (`Inst.headsL`), which is the order of the
    server's head (an assumption of the model, not a result). This is `ssr_hydrate_all`
    instantiated with the hoisted program: it holds for any program, and is listed only to state
    that hydration applies to the hoisted program unchanged. -/
theorem ssr_hydrate_hoisted (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK) (g n : Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V)) (out : List (DNode (Lis V)))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount (hoistP P) S.srv g n [] sc (hoistF ns) = .ok is)
    (hs : sRender (hoistP P) S M n sc (hoistF ns) = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree (hoistP P) S M n sc (hoistF ns) = .ok (bodyNodes, headNodes) ∧
      render (hoistP P) S.srv n sc (hoistF ns) = .ok ts ∧
      ∃ body head log,
        hydrate (hoistP P) S M g n sc (hoistF ns) (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ headNodes ++ headAfter))
          (stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter) ∧
        log.all HAction.adoptingOrAttr = true :=
  ssr_hydrate_all (hoistP P) S M hM g n sc (hoistF ns) is out before after headBefore headAfter
    recover h hs hh hf ht hb hhb hwf

end SvelteSSR
