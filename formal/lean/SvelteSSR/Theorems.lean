/-
  Annex D.7 (SvelteSSR): the theorems of server rendering and hydration
  (sec-annex-d-ssr-theorems).

  * `ssr_render`, `ssr_parse` (`SvelteSSR/ServerProofs.lean`): the server output is the client's
    DOM, and the browser parses it back.
  * `hydrate_ssr` (`SvelteSSR/HydrateProofs.lean`): hydration adopts the server output.
  * Here: `ssr_hydrate` (server rendering, parsing and hydration together), `hydrate_update`
    and `hydrate_ssr_update` (after hydration, the instance updates as the client's), and the
    repairs of hydration:
    `hydrate_text_repair`, `repairAttrs_set`, `repairAttrs_remove`, `repairAttrs_keep`,
    `hydrate_html_kept`, `hydrate_if_mismatch`, `hydrate_await_mismatch`,
    `hydrate_each_mismatch`, `hydrate_each_more`, `hydrate_each_fewer`.
-/
import SvelteSSR.HydrateProofs

namespace SvelteSSR

open SvelteCore SvelteRender

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Server rendering, parsing and hydration -/

section e2e
variable (P : Prog) (S : SCtx V) (hL : S.Lawful) (hP : progAdm P) (M : Markers) (hM : M.OK)
include hL hP hM

/-- **Server rendering followed by hydration** (api.hydrate.adopt, sec-ssr, sec-hydrate;
    sec-annex-d-ssr-theorems): for an admissible fragment that the client instantiates in the
    server's context, server rendering succeeds; when its `body` nodes are serializable, the
    browser parses the `body` HTML back into them, and hydrating the parsed `body` (between
    surrounding nodes without a root marker before it) and the `head` nodes (between surrounding
    head nodes without a head marker before them) succeeds, adopts every node, and leaves,
    without markers, the client's DOM that `SvelteRender.render` gives in the server's context,
    with its listeners: the forest without the special elements in the target, and the content
    of `svelte:head`, once, among the other nodes of the head. The head is given as nodes: its
    HTML is not parsed back (sec-annex-d-ssr-not-proved). -/
theorem ssr_hydrate (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode (Lis V))))) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        stripList body = stripList before ++ domOfL (Tree.stripL ts) ++ stripList after ∧
        stripList head = stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter ∧
        log.all HAction.adopting = true := by
  obtain ⟨ts, hr, htree, -, -⟩ :=
    ssr_render (L := Lis V) (L' := Unit) P S hL hP M g n [] sc ns is h hadm hh
  refine ⟨_, _, ts, htree, hr, ?_⟩
  have hv := mount_view P S.srv g n [] sc ns
  rw [h, hr] at hv
  simp only [Except.map, Except.ok.injEq] at hv
  rw [parse_serialize _ hwf]
  obtain ⟨body, head, log, h1, h2, h3, h4⟩ :=
    hydrate_ssr P S M hM g n sc ns is before after headBefore headAfter recover h ht hb hhb
  refine ⟨body, head, log, h1, ?_, ?_, h4⟩
  · rw [h2, ← hv, strip_domL]
  · rw [h3, hv]

end e2e

/-! ## After hydration -/

theorem recoverOrFail_ne (P : Prog) (S : SCtx V) (g fuel : Nat) (sc : Scope V) (ns : List RNode)
    (recover : Bool) (ws : List String) (is : List (Inst V)) (b h : List (DNode (Lis V)))
    (log : List HAction) : recoverOrFail P S g fuel sc ns recover ws ≠ .hydrated is b h log := by
  unfold recoverOrFail
  split
  · split <;> simp
  · simp

/-- When `hydrate` succeeds, its instance is the one that `mount` creates in the server's context
    (sec-hydrateroot step 2). -/
theorem hydrate_mount (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat) (sc : Scope V)
    (ns : List RNode) (target head : List (DNode (Lis V))) (recover : Bool) {is : List (Inst V)}
    {b h : List (DNode (Lis V))} {log : List HAction}
    (hy : hydrate P S M g fuel sc ns target head recover = .hydrated is b h log) :
    mount P S.srv g fuel [] sc ns = .ok is := by
  unfold hydrate at hy
  split at hy
  · exact absurd hy (recoverOrFail_ne _ _ _ _ _ _ _ _ _ _ _ _)
  · split at hy
    · cases hy
    · exact absurd hy (recoverOrFail_ne _ _ _ _ _ _ _ _ _ _ _ _)
    · rename_i is' hm
      split at hy
      · split at hy
        · split at hy
          · cases hy; exact hm
          · exact absurd hy (recoverOrFail_ne _ _ _ _ _ _ _ _ _ _ _ _)
        · exact absurd hy (recoverOrFail_ne _ _ _ _ _ _ _ _ _ _ _ _)
      · exact absurd hy (recoverOrFail_ne _ _ _ _ _ _ _ _ _ _ _ _)

/-- **After hydration, the instance updates as one created by `mount`** (api.hydrate.interactive):
    every update of the instance of a successful hydration, in any context and any new scope,
    has the view that `render` gives for that scope, provided no boundary of the instance shows
    its `failed` snippet. This is a statement about the instance, not about the hydrated DOM `b`:
    the model has no DOM updates, and after a repair that keeps a server value (`{@html}`, `src`)
    `b` differs from the instance's view (sec-annex-d-ssr-not-proved). `hydrate_ssr_update`
    connects the two when hydration adopts the server output. -/
theorem hydrate_update (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat) (sc : Scope V)
    (ns : List RNode) (target head : List (DNode (Lis V))) (recover : Bool) {is : List (Inst V)}
    {b h : List (DNode (Lis V))} {log : List HAction}
    (hy : hydrate P S M g fuel sc ns target head recover = .hydrated is b h log)
    (hh : Inst.healthyL is = true) (C : RCtx V) (g' : Nat) (sc' : Scope V) :
    (update P C g' fuel [] sc' ns is).map Inst.viewL = render P C fuel sc' ns :=
  update_view P C g' fuel [] sc' ns is
    (mount_wf P S.srv g fuel [] sc ns is (hydrate_mount P S M g fuel sc ns target head recover hy)) hh

/-- **Hydrating the server output, then updating** (api.hydrate.adopt, api.hydrate.interactive;
    sec-annex-d-ssr-theorems): in the situation of `hydrate_ssr`, the hydrated target, without
    markers and surrounding nodes, is the DOM of the view of the hydrated instance, and every
    update of that instance, in any context and scope, has the view that `render` gives; so the
    DOM from which the updates start is the one that the instance describes. -/
theorem hydrate_ssr_update (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK) (g n : Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hh : Inst.healthyL is = true)
    (ht : Inst.tsepL M is = true) (hb : findStart M before = none)
    (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root (dStripL (srvOfL M is)) ++ after)
        (headBefore ++ dHeadL M (srvOfL M is) ++ headAfter) recover = .hydrated is body head log ∧
      stripList body = stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after ∧
      ∀ (C : RCtx V) (g' : Nat) (sc' : Scope V),
        (update P C g' n [] sc' ns is).map Inst.viewL = render P C n sc' ns := by
  obtain ⟨body, head, log, h1, h2, -, -⟩ :=
    hydrate_ssr P S M hM g n sc ns is before after headBefore headAfter recover h ht hb hhb
  exact ⟨body, head, log, h1, h2, fun C g' sc' => hydrate_update P S M g n sc ns _ _ recover h1 hh C g' sc'⟩

/-! ## Repairs -/

/-- **Text repair** (hydrate.text.repair): a text claims the server's text node and sets its data
    to the client value when it differs, without failing. -/
theorem hydrate_text_repair (M : Markers) (id : NodeId) (s : String) (t : Str)
    (rest : List (DNode (Lis V))) :
    claimNode M (.text id s : Inst V) (.text t :: rest) =
      .ok ([.text s.toList], rest, if t = s.toList then [.claim] else [.claim, .setText]) := by
  by_cases h : t = s.toList
  · subst h; simp [claimNode]
  · simp [claimNode, h]

theorem setAttrIn_keep {sv : List (Str × Str)} {k w k' v' : Str} (h : (k, w) ∈ sv) (hk : k' ≠ k) :
    (k, w) ∈ setAttrIn sv k' v' := by
  unfold setAttrIn
  split
  · exact List.mem_map.mpr ⟨(k, w), h, by simp [hk.symm]⟩
  · exact List.mem_append_left _ h

theorem setAttrIn_mem (sv : List (Str × Str)) (k v : Str) : (k, v) ∈ setAttrIn sv k v := by
  unfold setAttrIn
  split
  · rename_i hany
    obtain ⟨a, ha, hk⟩ := List.any_eq_true.mp hany
    exact List.mem_map.mpr ⟨a, ha, by simp at hk; simp [hk]⟩
  · simp

theorem setAll_keep (el : Str) {k w : Str} :
    ∀ (cl sv : List (Str × Str)), (k, w) ∈ sv →
      (∀ e ∈ cl, e.1 ≠ k ∨ keepsServerValue el e.1 = true) → (k, w) ∈ (setAll el sv cl).1
  | [], sv, h, _ => h
  | (k', v') :: rest, sv, h, hc => by
    have hc' := fun e he => hc e (List.mem_cons_of_mem _ he)
    simp only [setAll]
    split
    · exact setAll_keep el rest sv h hc'
    · rename_i hn
      rcases hc _ (List.mem_cons_self ..) with hk | hk
      · exact setAll_keep el rest _ (setAttrIn_keep h hk) hc'
      · simp [hk] at hn

theorem setAll_set (el : Str) {k v : Str} (hk : keepsServerValue el k = false) :
    ∀ (cl sv : List (Str × Str)), (k, v) ∈ cl → (cl.map Prod.fst).Nodup →
      (k, v) ∈ (setAll el sv cl).1
  | [], _, h, _ => by cases h
  | (k', v') :: rest, sv, h, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h with e | h'
    · cases e
      have hc : ∀ e ∈ rest, e.1 ≠ k ∨ keepsServerValue el e.1 = true :=
        fun e he => Or.inl (fun ek => hn.1 ⟨e, he, ek⟩)
      simp only [setAll, hk, Bool.false_or]
      split
      · rename_i hm
        exact setAll_keep el rest sv (of_decide_eq_true hm) hc
      · exact setAll_keep el rest _ (setAttrIn_mem sv k v) hc
    · simp only [setAll]
      split
      · exact setAll_set el hk rest sv h' hn.2
      · exact setAll_set el hk rest _ h' hn.2

/-- **Attribute repair** (hydrate.attribute.repair): after hydration, a claimed element has every
    attribute that the client renders, with the client value, except those whose server value
    is kept (attr.runtime.hydration-src). -/
theorem repairAttrs_set (el : Str) (sv cl : List (Str × Str)) {k v : Str} (h : (k, v) ∈ cl)
    (hn : (cl.map Prod.fst).Nodup) (hk : keepsServerValue el k = false) :
    (k, v) ∈ (repairAttrs el sv cl).1 := by
  simp only [repairAttrs]
  refine List.mem_filter.mpr ⟨setAll_set el hk cl sv h hn, ?_⟩
  simp only [keepAttr, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact Or.inr ⟨(k, v), h, rfl⟩

/-- **Attribute repair** (hydrate.attribute.repair): after hydration, a claimed element has no
    attribute that the client does not render (a nullish value removes the attribute), except
    those whose server value is kept (attr.runtime.hydration-src). -/
theorem repairAttrs_remove (el : Str) (sv cl : List (Str × Str)) {k w : Str}
    (hc : ∀ v, (k, v) ∉ cl) (hk : keepsServerValue el k = false) :
    (k, w) ∉ (repairAttrs el sv cl).1 := by
  simp only [repairAttrs]
  intro hm
  have := (List.mem_filter.mp hm).2
  simp only [keepAttr, hk, Bool.false_or, List.any_eq_true, beq_iff_eq] at this
  obtain ⟨⟨k', v'⟩, hm', e⟩ := this
  simp only at e
  subst e
  exact hc v' hm'

/-- **Server values that hydration keeps** (attr.runtime.hydration-src): an attribute of
    `keepsServerValue` that the server rendered keeps its server value. -/
theorem repairAttrs_keep (el : Str) (sv cl : List (Str × Str)) {k w : Str} (h : (k, w) ∈ sv)
    (hk : keepsServerValue el k = true) : (k, w) ∈ (repairAttrs el sv cl).1 := by
  simp only [repairAttrs]
  refine List.mem_filter.mpr ⟨setAll_keep el cl sv h (fun e _ => ?_), by simp [keepAttr, hk]⟩
  by_cases e1 : e.1 = k
  · exact Or.inr (e1 ▸ hk)
  · exact Or.inl e1

/-! ## Balanced server output -/

section bal
variable (M : Markers) (hM : M.OK)
include hM

/-- A list of nodes that `skipBlock` passes over at every depth (sec-annex-d-ssr-markers). -/
def Bal {L : Type} (X : List (DNode L)) : Prop :=
  ∃ k, ∀ d rest, skipBlock M d (X ++ rest) = (skipBlock M d rest).map (fun r => (r.1 + k, r.2))

omit hM in
theorem bal_nil {L : Type} : Bal M ([] : List (DNode L)) :=
  ⟨0, fun d rest => by simp⟩

omit hM in
theorem bal_append {L : Type} {A B : List (DNode L)} (ha : Bal M A) (hb : Bal M B) :
    Bal M (A ++ B) := by
  obtain ⟨k1, h1⟩ := ha
  obtain ⟨k2, h2⟩ := hb
  refine ⟨k1 + k2, fun d rest => ?_⟩
  rw [List.append_assoc, h1, h2, Option.map_map]
  congr 1
  funext r
  simp [Nat.add_assoc, Nat.add_comm k2 k1]

omit hM in
theorem bal_plain {L : Type} (n : DNode L) (hn : ∀ m, n ≠ .comment m) : Bal M [n] := by
  refine ⟨1, fun d rest => ?_⟩
  cases n with
  | comment m => exact absurd rfl (hn m)
  | text t => rfl
  | element a b c e f => rfl
  | raw h => rfl

theorem bal_blk1 {L : Type} (b : Branch) {C : List (DNode L)} (hc : Bal M C) :
    Bal M (blk1 M b C) := by
  obtain ⟨k, h⟩ := hc
  refine ⟨k + 3, fun d rest => ?_⟩
  have e : blk1 M b C ++ rest = .comment (M.opening b) :: (C ++ .comment M.sep :: .comment M.close :: rest) := by
    simp [blk1]
  rw [e]
  simp only [skipBlock, hM.opening_isOpen, ite_true, h, hM.sep_not_open, Bool.false_eq_true,
    ite_false, hM.sep_ne_close, hM.close_not_open, Option.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

theorem bal_rootOut {L : Type} (b : Branch) {C : List (DNode L)} (hc : Bal M C) :
    Bal M (rootOut M b C) := by
  obtain ⟨k, h⟩ := hc
  refine ⟨k + 2, fun d rest => ?_⟩
  have e : rootOut M b C ++ rest = .comment (M.opening b) :: (C ++ .comment M.close :: rest) := by
    simp [rootOut]
  rw [e]
  simp only [skipBlock, hM.opening_isOpen, ite_true, h, hM.close_not_open, Bool.false_eq_true,
    ite_false, Option.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

mutual
theorem bal_srv : ∀ (x : Inst V), Bal M (dStripL (srvOf M x : List (DNode (Lis V))))
  | .text _ s => by
    by_cases h : s = ""
    · simp only [srvOf, h, ite_true, dStripL]; exact bal_nil M
    · simp only [srvOf, h, ite_false, dStripL, dStrip, List.append_nil]
      exact bal_plain M _ (fun _ e => by cases e)
  | .raw _ _ s => by
    rw [srvOf, dStripL_blk1]
    refine bal_blk1 M hM _ ?_
    by_cases h : s = ""
    · simp only [h, ite_true, dStripL]; exact bal_nil M
    · simp only [h, ite_false, dStripL, dStrip, List.append_nil]
      exact bal_plain M _ (fun _ e => by cases e)
  | .elem _ ns t d cs => by
    simp only [srvOf, dStripL, dStrip, List.append_nil]
    split
    · exact bal_nil M
    · exact bal_plain M _ (fun _ e => by cases e)
  | .none => bal_nil M
  | .ifb _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .each items fbOn fb => by
    cases fbOn
    · simp only [srvOf, Bool.false_eq_true, ite_false, dStripL_rootOut]
      exact bal_rootOut M hM _ (balI_srv items)
    · simp only [srvOf, ite_true, dStripL_blk1]
      exact bal_blk1 M hM _ (balL_srv fb)
  | .item _ c => by rw [srvOf]; exact balL_srv c
  | .key _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .await _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .call _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .comp c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .dyn _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)
  | .boundary _ c => by rw [srvOf, dStripL_blk1]; exact bal_blk1 M hM _ (balL_srv c)

theorem balL_srv : ∀ (xs : List (Inst V)), Bal M (dStripL (srvOfL M xs : List (DNode (Lis V))))
  | [] => bal_nil M
  | x :: xs => by
    rw [srvOfL, dStripL_append]
    exact bal_append M (bal_srv x) (balL_srv xs)

theorem balI_srv : ∀ (xs : List (Inst V)), Bal M (dStripL (srvItems M xs : List (DNode (Lis V))))
  | [] => bal_nil M
  | x :: xs => by
    simp only [srvItems, dStripL_append, dStripL, dStrip, List.singleton_append]
    refine bal_append M (bal_srv x) ?_
    refine bal_append M (L := Lis V) (A := [.comment M.sep]) ⟨1, fun d rest => ?_⟩ (balI_srv xs)
    simp [skipBlock, hM.sep_not_open, hM.sep_ne_close]
end

end bal

mutual
theorem stripList_domOf : ∀ (t : Tree V), stripList (domOf t) = domOf t
  | .text s => rfl
  | .raw s => by by_cases h : s = "" <;> simp [domOf, h, stripList, stripNode]
  | .elem ns t d cs => by simp [domOf, stripList, stripNode, stripList_domOfL cs]

theorem stripList_domOfL : ∀ (ts : List (Tree V)), stripList (domOfL ts) = domOfL ts
  | [] => rfl
  | t :: ts => by simp only [domOfL, stripList_append, stripList_domOf t, stripList_domOfL ts]
end

/-! ## Block repairs -/

section repairs
variable (M : Markers) (hM : M.OK)
include hM

/-- When the server opened a block with the opening marker of another branch, hydration removes
    the server content up to the matching end marker and creates the client's content, without
    failing (sec-blocks-hydration). -/
theorem blockWith_mismatch {L : Type} (b : Branch) (cl : List (DNode L) → Except HFail (HOut L))
    (fresh : List (DNode L)) (m : Str) (rest rest' : List (DNode L)) (k : Nat)
    (hm : m ≠ M.opening b) (ho : M.isOpen m = true) (hs : skipBlock M 0 rest = some (k, rest')) :
    blockWith M b cl fresh (.comment m :: rest) =
      .ok (.comment (M.opening b) :: fresh ++ [.comment M.sep, .comment M.close], rest',
        [.remove (k + 1), .createBlock]) := by
  simp [blockWith, hm, ho, hs]

theorem skip_srv_block (_b : Branch) (C : List (DNode (Lis V))) (hc : Bal M C)
    (rest : List (DNode (Lis V))) :
    ∃ k, skipBlock M 0 (C ++ .comment M.sep :: .comment M.close :: rest) = some (k, rest) := by
  obtain ⟨k, h⟩ := hc
  refine ⟨k + 2, ?_⟩
  rw [h]
  simp [skipBlock, hM.sep_not_open, hM.sep_ne_close, hM.close_not_open]
  omega

/-- **If block mismatch** (if.hydrate.mismatch): when the server rendered the other branch of an
    if block, hydration removes the server content of the block and creates the client's branch,
    without failing; the hydrated nodes, without markers, are the client's DOM of the branch. -/
theorem hydrate_if_mismatch (t : Bool) (c c' : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.ifb t c) (dStripL (srvOf M (.ifb (!t) c')) ++ rest) = .ok (out, rest, log) ∧
      stripList out = dStripL (domOfL (Inst.viewL c)) := by
  obtain ⟨k, hk⟩ := skip_srv_block M hM (if !t then .ifT else .ifF) _ (balL_srv M hM c') rest
  refine ⟨.comment (M.opening (if t then .ifT else .ifF)) :: freshOf c ++
      [.comment M.sep, .comment M.close], [.remove (k + 1), .createBlock], ?_, ?_⟩
  · rw [srvOf, dStripL_blk1]
    simp only [claimNode, blk1, List.cons_append, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [blockWith_mismatch M hM _ _ _ _ _ rest k ?_ (hM.opening_isOpen _) hk]
    · rfl
    intro e
    have := hM.opening_inj _ _ e
    cases t <;> simp at this
  · simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- A block whose server content opened with the marker of another branch is removed and the
    client's content created (sec-blocks-hydration). -/
theorem block_mismatch_srv (b b' : Branch) (hb : b ≠ b') (c' : List (Inst V))
    (cl : List (DNode (Lis V)) → Except HFail (HOut (Lis V))) (fresh rest : List (DNode (Lis V))) :
    ∃ k, blockWith M b cl fresh (dStripL (blk1 M b' (srvOfL M c')) ++ rest) =
      .ok (.comment (M.opening b) :: fresh ++ [.comment M.sep, .comment M.close], rest,
        [.remove (k + 1), .createBlock]) := by
  obtain ⟨k, hk⟩ := skip_srv_block M hM b' _ (balL_srv M hM c') rest
  refine ⟨k, ?_⟩
  rw [dStripL_blk1]
  simp only [blk1, List.cons_append, List.append_assoc, List.nil_append]
  rw [blockWith_mismatch M hM _ _ _ _ _ rest k (fun e => hb (hM.opening_inj _ _ e).symm)
    (hM.opening_isOpen _) hk]
  rfl

/-- **Await block mismatch** (await.hydrate.mismatch): when the server rendered another branch of
    an await block (for example the then clause while the client's value is a thenable), hydration
    removes the server content of the block and creates the client's branch, without failing. -/
theorem hydrate_await_mismatch (b b' : Nat) (hb : Branch.ofAwait b ≠ Branch.ofAwait b')
    (c c' : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.await b c) (dStripL (srvOf M (.await b' c')) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL c)) := by
  obtain ⟨k, hk⟩ := block_mismatch_srv M hM _ _ hb c' (claimList M c) (freshOf c) rest
  refine ⟨_, _, by rw [claimNode, srvOf]; exact hk, ?_⟩
  simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- **Each block mismatch, server items** (each.hydrate.mismatch): when the server rendered items
    and the client's list is empty, hydration removes the server items and creates the else
    fragment, without failing. -/
theorem hydrate_each_mismatch_items (items' fb : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each [] true fb) (dStripL (srvOf M (.each items' false [])) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL fb)) := by
  obtain ⟨k, hk⟩ := balI_srv M hM items'
  have hs : skipBlock M 0 (dStripL (srvItems M items') ++ .comment M.close :: rest) = some (k + 1, rest) := by
    rw [hk]; simp [skipBlock, hM.close_not_open]; omega
  refine ⟨.comment (M.opening .eachElse) :: freshOf fb ++ [.comment M.sep, .comment M.close],
    [.remove (k + 1 + 1), .createBlock], ?_, ?_⟩
  · rw [srvOf]
    simp only [Bool.false_eq_true, ite_false]
    rw [dStripL_rootOut]
    simp only [claimNode, ite_true, rootOut, List.cons_append, List.append_assoc,
      List.nil_append]
    rw [blockWith_mismatch M hM .eachElse _ _ (M.opening .each) _ rest (k + 1)
      (fun e => by have := hM.opening_inj _ _ e; cases this) (hM.opening_isOpen _) hs]
    rfl
  · simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- **Each block mismatch, server else fragment** (each.hydrate.mismatch): when the server
    rendered the else fragment and the client's list is not empty, hydration removes the server
    content and creates the items, without failing. -/
theorem hydrate_each_mismatch_else (items fb' : List (Inst V)) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each items false []) (dStripL (srvOf M (.each [] true fb')) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL items)) := by
  obtain ⟨k, hk⟩ := skip_srv_block M hM .eachElse _ (balL_srv M hM fb') rest
  refine ⟨.comment (M.opening .each) :: freshOf items ++ [.comment M.close],
    [.remove (k + 1), .createBlock], ?_, ?_⟩
  · rw [srvOf]
    simp only [ite_true]
    rw [dStripL_blk1]
    simp only [blk1, List.cons_append, List.append_assoc, List.nil_append]
    have hne : M.opening .eachElse ≠ M.opening .each := fun e => by
      have := hM.opening_inj _ _ e; cases this
    simp [claimNode, hne, hM.opening_isOpen, hk]
  · simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

theorem srvItems_append (xs ys : List (Inst V)) :
    (srvItems M (xs ++ ys) : List (DNode (Lis V))) = srvItems M xs ++ srvItems M ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [srvItems, ih]

theorem claimItems_prefix (ys : List (Inst V)) (Z R out0 : List (DNode (Lis V))) (log0 : List HAction)
    (D : List (DNode (Lis V))) (hbase : claimItems M ys Z = .ok (out0, R, log0))
    (hD : stripList out0 = D) :
    ∀ (xs : List (Inst V)), Inst.eokL xs = true → Inst.tsepI M xs = true →
      ∃ out log, claimItems M (xs ++ ys) (dStripL (srvItems M xs) ++ Z) = .ok (out, R, log) ∧
        stripList out = dStripL (domOfL (Inst.viewL xs)) ++ D
  | [], _, _ => ⟨out0, log0, by simpa [srvItems, dStripL] using hbase, by simp [hD, Inst.viewL, domOfL, dStripL]⟩
  | x :: xs, he, ht => by
    simp only [Inst.eokL, Bool.and_eq_true] at he
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    have e : dStripL (srvItems M (x :: xs)) ++ Z =
        dStripL (srvOf M x) ++ (.comment M.sep :: (dStripL (srvItems M xs) ++ Z)) := by
      simp [srvItems, dStripL_append, dStripL, dStrip]
    have hsc : startsClose M (dStripL (srvOf M x) ++ (.comment M.sep :: (dStripL (srvItems M xs) ++ Z))) = false :=
      startsClose_srv M hM x _ (by simp [startsClose, hM.sep_ne_close])
    obtain ⟨a, l1, h1, hs1, -⟩ := claimNode_srv M hM x (.comment M.sep :: (dStripL (srvItems M xs) ++ Z))
      he.1 ht.1 (fun _ => rfl)
    obtain ⟨b, l2, h2, hs2⟩ := claimItems_prefix ys Z R out0 log0 D hbase hD xs he.2 ht.2
    refine ⟨a ++ .comment M.sep :: b, l1 ++ .claim :: l2, ?_, ?_⟩
    · rw [e, List.cons_append]
      simp only [claimItems, hsc, Bool.false_eq_true, ite_false, h1, ite_true, h2]
    · simp [stripList_append, stripList, stripNode, hs1, hs2, Inst.viewL, domOfL_append,
        dStripL_append]

/-- **Each block with more client items** (each.hydrate.count, m > n): when the server rendered
    the first items of the client's list, hydration claims them and creates the others, without
    failing; the hydrated nodes, without markers, are the client's DOM of all its items. -/
theorem hydrate_each_fewer (xs ys : List (Inst V)) (hy : ys ≠ []) (he : Inst.eokL xs = true)
    (ht : Inst.tsepI M xs = true) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each (xs ++ ys) false []) (dStripL (srvOf M (.each xs false [])) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL (xs ++ ys))) := by
  have hbase : claimItems M ys (.comment M.close :: rest) =
      .ok (freshOf ys, .comment M.close :: rest, [.createBlock]) := by
    cases ys with
    | nil => exact absurd rfl hy
    | cons y ys => simp [claimItems, startsClose]
  obtain ⟨out, log, h1, h2⟩ := claimItems_prefix M hM ys _ _ _ _ (freshOf ys) hbase
    (by simp [freshOf, strip_domL, stripList_domOfL]) xs he ht
  refine ⟨.comment (M.opening .each) :: out ++ [.comment M.close], .claim :: log ++ [.claim], ?_, ?_⟩
  · rw [srvOf]
    simp only [Bool.false_eq_true, ite_false]
    rw [dStripL_rootOut]
    simp only [rootOut, List.cons_append, List.append_assoc]
    simp [claimNode, h1]
  · simp [stripList_append, stripList, stripNode, h2, viewL_append, domOfL_append, dStripL_append,
      freshOf]

/-- **Each block with fewer client items** (each.hydrate.count, m < n): when the server rendered
    more items than the client's list, of which the first are the client's, hydration claims
    those and removes the others, without failing. -/
theorem hydrate_each_more (xs ys : List (Inst V)) (hy : ys ≠ []) (he : Inst.eokL xs = true)
    (ht : Inst.tsepI M xs = true) (rest : List (DNode (Lis V))) :
    ∃ out log, claimNode M (.each xs false []) (dStripL (srvOf M (.each (xs ++ ys) false [])) ++ rest) =
      .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL xs)) := by
  obtain ⟨k, hk⟩ := balI_srv M hM ys
  have hbase : claimItems M [] (dStripL (srvItems M ys) ++ .comment M.close :: rest) =
      .ok ([], .comment M.close :: rest, [.remove k]) := by
    have hsc : startsClose M (dStripL (srvItems M ys) ++ .comment M.close :: rest) = false := by
      cases ys with
      | nil => exact absurd rfl hy
      | cons y ys =>
        simp only [srvItems, dStripL_append, dStripL, dStrip, List.append_assoc, List.cons_append]
        exact startsClose_srv M hM y _ (by simp [startsClose, hM.sep_ne_close])
    have hs : skipBlock M 0 (dStripL (srvItems M ys) ++ .comment M.close :: rest) = some (k + 1, rest) := by
      rw [hk]; simp [skipBlock, hM.close_not_open]; omega
    simp [claimItems, hsc, hs]
  obtain ⟨out, log, h1, h2⟩ := claimItems_prefix M hM [] _ _ _ _ [] hbase rfl xs he ht
  refine ⟨.comment (M.opening .each) :: out ++ [.comment M.close], .claim :: log ++ [.claim], ?_, ?_⟩
  · rw [srvOf]
    simp only [Bool.false_eq_true, ite_false]
    rw [dStripL_rootOut]
    simp only [rootOut, srvItems_append M hM, dStripL_append, List.cons_append, List.append_assoc]
    rw [List.append_nil] at h1
    simp [claimNode, h1]
  · simp [stripList_append, stripList, stripNode, h2]

/-- **HTML tags keep the server content** (hydrate.html.kept, html-tag.hydrate.mismatch): an
    `{@html}` tag whose string value on the client is not empty claims the nodes that the server
    rendered for it, without failing; the client value is not applied. (The model does the same
    for an empty client value, which is implementation-defined, sec-annex-d-ssr-simplifications;
    the hypothesis `_hs` restricts the statement to what the specification requires.) -/
theorem hydrate_html_kept (id id' : NodeId) (v v' : V) (s s' : String) (_hs : s ≠ "")
    (rest : List (DNode (Lis V))) :
    claimNode M (.raw id v s) (dStripL (srvOf M (.raw id' v' s' : Inst V)) ++ rest) =
      .ok (dStripL (srvOf M (.raw id' v' s' : Inst V)), rest, [.claim]) := by
  by_cases hs : s' = ""
  · subst hs
    have e : dStripL (srvOf M (Inst.raw id' v' "" : Inst V)) ++ rest =
        .comment (M.opening .html) :: ([] ++ .comment M.sep :: .comment M.close :: rest) := by
      simp [srvOf, blk1, dStripL, dStrip]
    rw [e]
    simp only [claimNode, ite_true, skip_raw M hM [] rest (Or.inl rfl)]
    simp [srvOf, blk1, dStripL, dStrip]
  · have e : dStripL (srvOf M (Inst.raw id' v' s' : Inst V)) ++ rest =
        .comment (M.opening .html) :: ([.raw s'.toList] ++ .comment M.sep :: .comment M.close :: rest) := by
      simp [srvOf, blk1, dStripL, dStrip, hs]
    rw [e]
    simp only [claimNode, ite_true, skip_raw M hM [.raw s'.toList] rest (Or.inr ⟨_, rfl⟩)]
    simp [srvOf, blk1, dStripL, dStrip, hs]

end repairs

end SvelteSSR
