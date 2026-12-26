/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-08: hydration of the server output of the same
  template with other values (each.hydrate.count, sec-hydration-repairs, sec-blocks-hydration).

  The theorems `hydrate_each_fewer` and `hydrate_each_more` of `Theorems.lean` ask that the items that
  the server and the client both render are identical. Here the two sides are two instances of one
  template: every text, attribute, HTML tag, branch and list may differ, in the items and at any depth
  in them.

  * `Twin x y`: the instance `x` of the client and the instance `y` of the server have the shape of one
    template: the same elements, and the same content constructs wherever both show the same branch.
  * `claimNode_twin`: claiming the server output of `y` for `x` succeeds, takes the whole server
    output of `y`, and leaves the client's DOM (`Like`).
  * `Like a b`: `a` is `b`, except for what the specification lets hydration keep: the server's `src`,
    `srcset` and `href` of `link` (attr.runtime.hydration-src), the server's nodes of an HTML tag
    (hydrate.html.kept), and the order of attributes.
-/
import SvelteSSR.Theorems

namespace SvelteSSR.Pkg09ControlFlow08

open SvelteCore SvelteRender SvelteSSR

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The DOM of the client, up to what hydration keeps -/

/-- The attributes `as` that an element named `n` has after hydration are the attributes `bs` of the
    client, except those whose server value hydration keeps (hydrate.attribute.repair,
    attr.runtime.hydration-src). -/
def AttrsLike (n : Str) (as bs : List (Str × Str)) : Prop :=
  ∀ k v, keepsServerValue n k = false → ((k, v) ∈ as ↔ (k, v) ∈ bs)

/-- The nodes of an HTML tag. -/
def IsRaw {L : Type} (x : DNode L) : Prop := ∃ h, x = .raw h

/-- The hydrated nodes `a` are the client's nodes `b` (each.hydrate.count, "as if rendered by the
    client"): the same nodes in the same order, with the client's texts, listeners and children, the
    attributes of `AttrsLike`, and the server's nodes of an HTML tag (hydrate.html.kept). -/
inductive Like {L : Type} : List (DNode L) → List (DNode L) → Prop where
  | nil : Like [] []
  | same (x : DNode L) {a b : List (DNode L)} : Like a b → Like (x :: a) (x :: b)
  | elem (ns : Ns) (n : Str) {as bs : List (Str × Str)} (ls : List L)
      {cs ds a b : List (DNode L)} : AttrsLike n as bs → Like cs ds → Like a b →
      Like (.element ns n as ls cs :: a) (.element ns n bs ls ds :: b)
  | raw {r r' a b : List (DNode L)} : (∀ x ∈ r, IsRaw x) → (∀ x ∈ r', IsRaw x) → Like a b →
      Like (r ++ a) (r' ++ b)

section like
variable {L : Type}

theorem Like.refl : ∀ (a : List (DNode L)), Like a a
  | [] => .nil
  | x :: a => .same x (Like.refl a)

theorem Like.append {a b c d : List (DNode L)} (h : Like a b) (h' : Like c d) :
    Like (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | same x _ ih => exact .same x ih
  | elem ns n ls ha hc _ _ ih => exact .elem ns n ls ha hc ih
  | raw hr hr' _ ih => rw [List.append_assoc, List.append_assoc]; exact .raw hr hr' ih

theorem Like.of_eq {a b : List (DNode L)} (h : a = b) : Like a b := h ▸ Like.refl a

mutual
/-- The Text nodes of a DOM node, in document order: their data. -/
def texts : DNode L → List Str
  | .text s => [s]
  | .element _ _ _ _ cs => textsL cs
  | _ => []
/-- `texts` of a list of nodes. -/
def textsL : List (DNode L) → List Str
  | [] => []
  | x :: xs => texts x ++ textsL xs
end

theorem textsL_append (a b : List (DNode L)) : textsL (a ++ b) = textsL a ++ textsL b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [textsL, ih]

theorem textsL_raw : ∀ (r : List (DNode L)), (∀ x ∈ r, IsRaw x) → textsL r = []
  | [], _ => rfl
  | x :: r, h => by
    obtain ⟨s, rfl⟩ := h _ (List.mem_cons_self ..)
    simp only [textsL, texts, List.nil_append]
    exact textsL_raw r fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Like DOMs have the same texts in the same order, so `Like` cannot hide a missing item, an extra
    item or an item in another place (each.hydrate.count, "in list order"). -/
theorem Like.texts_eq {a b : List (DNode L)} (h : Like a b) : textsL a = textsL b := by
  induction h with
  | nil => rfl
  | same x _ ih => simp only [textsL, ih]
  | elem ns n ls _ _ _ ih1 ih2 => simp only [textsL, texts, ih1, ih2]
  | raw hr hr' _ ih => rw [textsL_append, textsL_append, textsL_raw _ hr, textsL_raw _ hr', ih]

end like

/-! ## Attributes -/

theorem setAttrIn_names (sv : List (Str × Str)) (k v : Str) (h : (sv.map Prod.fst).Nodup) :
    ((setAttrIn sv k v).map Prod.fst).Nodup := by
  unfold setAttrIn
  split
  · have : (sv.map fun a => if a.1 = k then (k, v) else a).map Prod.fst = sv.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      by_cases e : a.1 = k <;> simp [e]
    rw [this]
    exact h
  · rename_i hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst e
    obtain ⟨p, hp, hk⟩ := List.mem_map.mp ha
    exact hn (List.any_eq_true.mpr ⟨p, hp, by simp [hk]⟩)

theorem setAll_names (el : Str) : ∀ (cl sv : List (Str × Str)), (sv.map Prod.fst).Nodup →
    (((setAll el sv cl).1).map Prod.fst).Nodup
  | [], _, h => h
  | (k, v) :: rest, sv, h => by
    simp only [setAll]
    split
    · exact setAll_names el rest sv h
    · exact setAll_names el rest _ (setAttrIn_names sv k v h)

theorem nodup_fst {l : List (Str × Str)} (h : (l.map Prod.fst).Nodup) {k v w : Str}
    (hv : (k, v) ∈ l) (hw : (k, w) ∈ l) : v = w := by
  induction l with
  | nil => cases hv
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp hv with rfl | hv'
    · rcases List.mem_cons.mp hw with e | hw'
      · cases e; rfl
      · exact absurd ⟨_, hw', rfl⟩ h.1
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd ⟨_, hv', rfl⟩ h.1
      · exact ih h.2 hv' hw'

/-- **The attributes of a claimed element are the client's** (hydrate.attribute.repair,
    each.hydrate.count): whatever the server wrote. -/
theorem repairAttrs_like (el : Str) (sv cl : List (Str × Str)) (hs : (sv.map Prod.fst).Nodup)
    (hc : (cl.map Prod.fst).Nodup) : AttrsLike el (repairAttrs el sv cl).1 cl := by
  intro k v hk
  refine ⟨fun h => ?_, fun h => repairAttrs_set el sv cl h hc hk⟩
  by_cases hx : ∃ w, (k, w) ∈ cl
  · obtain ⟨w, hw⟩ := hx
    have hn : (((repairAttrs el sv cl).1).map Prod.fst).Nodup :=
      (List.filter_sublist.map Prod.fst).nodup (setAll_names el cl sv hs)
    rw [nodup_fst hn h (repairAttrs_set el sv cl hw hc hk)]
    exact hw
  · exact absurd h (repairAttrs_remove el sv cl (fun w hw => hx ⟨w, hw⟩) hk)

/-! ## Twins -/

mutual
/-- The client's instance `x` and the server's instance `y` have the shape of one template; see the
    file header. Where the two show different branches of a block, their contents are not
    compared. -/
def Twin : Inst V → Inst V → Prop
  | .text _ _, .text _ _ => True
  | .raw _ _ _, .raw _ _ _ => True
  | .elem _ ns t _ cs, .elem _ ns' t' _ cs' => ns = ns' ∧ t = t' ∧ TwinL cs cs'
  | .none, .none => True
  | .ifb t c, .ifb t' c' => t = t' → TwinL c c'
  | .each xs on fb, .each ys on' fb' => (on = true → on' = true → TwinL fb fb') ∧ TwinI xs ys
  | .item _ c, .item _ c' => TwinL c c'
  | .key _ c, .key _ c' => TwinL c c'
  | .await b c, .await b' c' => Branch.ofAwait b = Branch.ofAwait b' → TwinL c c'
  | .call _ c, .call _ c' => TwinL c c'
  | .comp c, .comp c' => TwinL c c'
  | .dyn t c, .dyn t' c' => t.isSome = t'.isSome → TwinL c c'
  | .boundary f c, .boundary f' c' => f.isSome = f'.isSome → TwinL c c'
  | _, _ => False
/-- `Twin` for the nodes of a fragment. -/
def TwinL : List (Inst V) → List (Inst V) → Prop
  | [], [] => True
  | x :: xs, y :: ys => Twin x y ∧ TwinL xs ys
  | _, _ => False
/-- `Twin` for the items that both lists have (each.hydrate.count). -/
def TwinI : List (Inst V) → List (Inst V) → Prop
  | x :: xs, y :: ys => Twin x y ∧ TwinI xs ys
  | _, _ => True
end

mutual
/-- No element of an instance has two attributes of one name. -/
def Tidy : Inst V → Prop
  | .elem _ _ _ d cs => ((dAttrs d).map Prod.fst).Nodup ∧ TidyL cs
  | .ifb _ c => TidyL c
  | .each items _ fb => TidyL items ∧ TidyL fb
  | .item _ c => TidyL c
  | .key _ c => TidyL c
  | .await _ c => TidyL c
  | .call _ c => TidyL c
  | .comp c => TidyL c
  | .dyn _ c => TidyL c
  | .boundary _ c => TidyL c
  | _ => True
/-- `Tidy` for a list of instances. -/
def TidyL : List (Inst V) → Prop
  | [] => True
  | x :: xs => Tidy x ∧ TidyL xs
end

section claim
variable (M : Markers) (hM : M.OK)
include hM

/-- The conclusion of the claims: the claim succeeds and leaves `rest`, and the hydrated nodes without
    markers are like `dom`. -/
def Adapts (r : Except HFail (HOut (Lis V))) (rest dom : List (DNode (Lis V))) : Prop :=
  ∃ out log, r = .ok (out, rest, log) ∧ Like (stripList out) dom

/-- A block of the same branch claims its content. -/
theorem block_same (b : Branch) (c c' : List (Inst V)) (fr rest : List (DNode (Lis V)))
    (H : Adapts (claimList M c (dStripL (srvOfL M c') ++ (.comment M.sep :: .comment M.close :: rest)))
      (.comment M.sep :: .comment M.close :: rest) (dStripL (domOfL (Inst.viewL c)))) :
    Adapts (blockWith M b (claimList M c) fr (dStripL (blk1 M b (srvOfL M c')) ++ rest)) rest
      (dStripL (domOfL (Inst.viewL c))) := by
  obtain ⟨out, log, h1, h2⟩ := H
  rw [dStripL_blk1]
  have e : blk1 M b (dStripL (srvOfL M c')) ++ rest = .comment (M.opening b) ::
      (dStripL (srvOfL M c') ++ (.comment M.sep :: .comment M.close :: rest)) := by simp [blk1]
  rw [e]
  refine ⟨.comment (M.opening b) :: out ++ [.comment M.sep, .comment M.close],
    .claim :: log ++ [.claim, .claim], ?_, ?_⟩
  · simp [blockWith, h1]
  · simpa [stripList_append, stripList, stripNode] using h2

/-- A block of another branch is created afresh (if.hydrate.mismatch, await.hydrate.mismatch). -/
theorem block_other (b b' : Branch) (hb : b ≠ b') (c c' : List (Inst V))
    (rest : List (DNode (Lis V))) :
    Adapts (blockWith M b (claimList M c) (freshOf c) (dStripL (blk1 M b' (srvOfL M c')) ++ rest))
      rest (dStripL (domOfL (Inst.viewL c))) := by
  obtain ⟨k, hk⟩ := block_mismatch_srv M hM b b' hb c' (claimList M c) (freshOf c) rest
  refine ⟨_, _, hk, Like.of_eq ?_⟩
  simp [stripList_append, stripList, stripNode, freshOf, strip_domL, stripList_domOfL]

/-- A block of the branch `b` over a server block of the branch `b'`. -/
theorem block_any (b b' : Branch) (c c' : List (Inst V)) (rest : List (DNode (Lis V)))
    (H : b = b' → Adapts
      (claimList M c (dStripL (srvOfL M c') ++ (.comment M.sep :: .comment M.close :: rest)))
      (.comment M.sep :: .comment M.close :: rest) (dStripL (domOfL (Inst.viewL c)))) :
    Adapts (blockWith M b (claimList M c) (freshOf c) (dStripL (blk1 M b' (srvOfL M c')) ++ rest))
      rest (dStripL (domOfL (Inst.viewL c))) := by
  by_cases hb : b = b'
  · subst hb
    exact block_same M hM b c c' _ rest (H rfl)
  · exact block_other M hM b b' hb c c' rest

mutual
/-- **A node claims the server output of its twin** (each.hydrate.count, sec-hydration-repairs): the
    claim succeeds, takes the whole server output, and gives the client's DOM. -/
theorem claimNode_twin : ∀ (x y : Inst V) (rest : List (DNode (Lis V))), Twin x y →
    Inst.eok x = true → Inst.eok y = true → Tidy x → Tidy y → Inst.tsep M y = true →
    (needsSep y = true → headIsText rest = false) →
    Adapts (claimNode M x (dStripL (srvOf M y) ++ rest)) rest (dStripL (domOfL (Inst.view x)))
  | .text i s, y, rest, h, _, _, _, _, _, hn => by
    cases y with
    | text i' s' =>
      by_cases hs : s' = ""
      · subst hs
        have hr := hn rfl
        refine ⟨[.text s.toList], [.createText s.toList], ?_, Like.refl _⟩
        simp only [srvOf, ite_true, dStripL, List.nil_append]
        cases rest with
        | nil => simp [claimNode]
        | cons r rs =>
          cases r with
          | text t => simp [headIsText, DNode.isText] at hr
          | comment m => simp [claimNode]
          | element a b c d e => simp [claimNode]
          | raw h => simp [claimNode]
      · have e : dStripL (srvOf M (Inst.text i' s' : Inst V)) ++ rest = .text s'.toList :: rest := by
          simp [srvOf, hs, dStripL, dStrip]
        rw [e]
        exact ⟨_, _, hydrate_text_repair M i s _ rest, Like.refl _⟩
    | _ => simp only [Twin] at h
  | .raw i v s, y, rest, h, _, _, _, _, _, _ => by
    cases y with
    | raw i' v' s' =>
      have hd : ∀ t : String, dStripL (domOfL (Inst.view (.raw i v t : Inst V))) =
          (if t = "" then [] else [.raw t.toList]) ++ [] := by
        intro t; by_cases ht : t = "" <;> simp [Inst.view, domOfL, domOf, dStripL, dStrip, ht]
      have hr : ∀ t : String, ∀ x ∈ (if t = "" then [] else [.raw t.toList] : List (DNode (Lis V))),
          IsRaw x := by
        intro t x hx
        by_cases ht : t = ""
        · simp [ht] at hx
        · simp only [ht, ite_false, List.mem_singleton] at hx
          exact ⟨_, hx⟩
      have hclaim : claimNode M (.raw i v s) (dStripL (srvOf M (.raw i' v' s' : Inst V)) ++ rest) =
          .ok (dStripL (srvOf M (.raw i' v' s' : Inst V)), rest, [.claim]) := by
        have hk : claimNode M (.raw i v "x") (dStripL (srvOf M (.raw i' v' s' : Inst V)) ++ rest) =
            .ok (dStripL (srvOf M (.raw i' v' s' : Inst V)), rest, [.claim]) :=
          hydrate_html_kept M hM i i' v v' "x" s' (by simp) rest
        rw [← hk]
        generalize dStripL (srvOf M (.raw i' v' s' : Inst V)) ++ rest = Z
        cases Z with
        | nil => simp only [claimNode]
        | cons z Z => cases z <;> simp only [claimNode]
      refine ⟨_, _, hclaim, ?_⟩
      rw [hd s]
      have e : stripList (dStripL (srvOf M (.raw i' v' s' : Inst V))) =
          (if s' = "" then [] else [.raw s'.toList] : List (DNode (Lis V))) ++ [] := by
        by_cases ht : s' = "" <;>
          simp [srvOf, blk1, dStripL, dStrip, ht, stripList, stripNode]
      rw [e]
      exact .raw (hr s') (hr s) .nil
    | _ => simp only [Twin] at h
  | .elem i ns tag d cs, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | elem i' ns' tag' d' cs' =>
      simp only [Twin] at h
      obtain ⟨rfl, rfl, h⟩ := h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      by_cases hsp : isSpecialTag tag = true
      · refine ⟨[], [], ?_, Like.of_eq ?_⟩
        · simp [srvOf, dStripL, dStrip, dSpecial_toList, hsp, claimNode]
        · simp [Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, hsp, stripList]
      · obtain ⟨kids, log, h1, h2⟩ := claimList_twin cs cs' [] h he he' hd.2 hd'.2 ht rfl
        rw [List.append_nil] at h1
        refine ⟨[.element ns tag.toList (repairAttrs tag.toList (dAttrs d') (dAttrs d)).1 d.listeners kids],
          .claim :: (repairAttrs tag.toList (dAttrs d') (dAttrs d)).2 ++ log, ?_, ?_⟩
        · simp only [srvOf, dStripL, dStrip, dSpecial_toList, hsp, Bool.false_eq_true, ite_false,
            List.append_nil, List.cons_append, List.nil_append]
          simp only [claimNode, hsp, Bool.false_eq_true, ite_false, h1]
          rfl
        · simp only [Inst.view, domOfL, domOf, dStripL, dStrip, dSpecial_toList, hsp,
            Bool.false_eq_true, ite_false, List.append_nil, stripList, stripNode]
          exact .elem ns _ _ (repairAttrs_like _ _ _ hd'.1 hd.1) h2 .nil
    | _ => simp only [Twin] at h
  | .none, y, rest, h, _, _, _, _, _, _ => by
    cases y with
    | none => exact ⟨[], [], rfl, .nil⟩
    | _ => simp only [Twin] at h
  | .ifb t c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | ifb t' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      refine block_any M hM _ _ c c' rest fun hb => claimList_twin c c' _ (h ?_) he he' hd hd' ht rfl
      cases t <;> cases t' <;> simp_all
    | _ => simp only [Twin] at h
  | .each items on fb, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | each items' on' fb' =>
      simp only [Twin] at h
      simp only [Inst.eok, Bool.and_eq_true] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep, Bool.and_eq_true] at ht
      cases on with
      | true =>
        have hi : items = [] := by simpa using he.1.1
        subst hi
        cases on' with
        | true =>
          simp only [claimNode, srvOf, ite_true, Inst.view, Inst.viewL, List.nil_append]
          exact block_same M hM _ fb fb' _ rest
            (claimList_twin fb fb' _ (h.1 rfl rfl) he.2 he'.2 hd.2 hd'.2 ht.2 rfl)
        | false =>
          have hf : fb' = [] := by simpa using he'.1.1
          subst hf
          obtain ⟨out, log, h1, h2⟩ := hydrate_each_mismatch_items M hM items' fb rest
          exact ⟨out, log, h1, Like.of_eq (by simpa [Inst.view, Inst.viewL] using h2)⟩
      | false =>
        have hf : fb = [] := by simpa using he.1.1
        subst hf
        cases on' with
        | true =>
          have hi : items' = [] := by simpa using he'.1.1
          subst hi
          obtain ⟨out, log, h1, h2⟩ := hydrate_each_mismatch_else M hM items fb' rest
          exact ⟨out, log, h1, Like.of_eq (by simpa [Inst.view, Inst.viewL] using h2)⟩
        | false =>
          have hf : fb' = [] := by simpa using he'.1.1
          subst hf
          obtain ⟨kids, log, h1, h2⟩ :=
            claimItems_twin items items' rest h.2 he.1.2 he'.1.2 hd.1 hd'.1 ht.1
          refine ⟨.comment (M.opening .each) :: kids ++ [.comment M.close],
            .claim :: log ++ [.claim], ?_, ?_⟩
          · have e : dStripL (srvOf M (Inst.each items' false [])) ++ rest =
                .comment (M.opening .each) :: (dStripL (srvItems M items') ++ .comment M.close :: rest) := by
              simp [srvOf, rootOut, dStripL_append, dStripL, dStrip]
            rw [e]
            simp [claimNode, h1]
          · simpa [stripList_append, stripList, stripNode, Inst.view, Inst.viewL] using h2
    | _ => simp only [Twin] at h
  | .item k c, y, rest, h, he, he', hd, hd', ht, hn => by
    cases y with
    | item k' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      exact claimList_twin c c' rest h he he' hd hd' ht (hn rfl)
    | _ => simp only [Twin] at h
  | .key k c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | key k' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      exact block_same M hM _ c c' _ rest (claimList_twin c c' _ h he he' hd hd' ht rfl)
    | _ => simp only [Twin] at h
  | .await b c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | await b' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      exact block_any M hM _ _ c c' rest fun hb => claimList_twin c c' _ (h hb) he he' hd hd' ht rfl
    | _ => simp only [Twin] at h
  | .call k c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | call k' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      exact block_same M hM _ c c' _ rest (claimList_twin c c' _ h he he' hd hd' ht rfl)
    | _ => simp only [Twin] at h
  | .comp c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | comp c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      exact block_same M hM _ c c' _ rest (claimList_twin c c' _ h he he' hd hd' ht rfl)
    | _ => simp only [Twin] at h
  | .dyn t c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | dyn t' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      refine block_any M hM _ _ c c' rest fun hb => claimList_twin c c' _ (h ?_) he he' hd hd' ht rfl
      cases t <;> cases t' <;> simp_all
    | _ => simp only [Twin] at h
  | .boundary t c, y, rest, h, he, he', hd, hd', ht, _ => by
    cases y with
    | boundary t' c' =>
      simp only [Twin] at h
      simp only [Inst.eok] at he he'
      simp only [Tidy] at hd hd'
      simp only [Inst.tsep] at ht
      simp only [claimNode, srvOf, Inst.view]
      refine block_any M hM _ _ c c' rest fun hb => claimList_twin c c' _ (h ?_) he he' hd hd' ht rfl
      cases t <;> cases t' <;> simp_all
    | _ => simp only [Twin] at h

/-- `claimNode_twin` for the nodes of a fragment. -/
theorem claimList_twin : ∀ (xs ys : List (Inst V)) (rest : List (DNode (Lis V))), TwinL xs ys →
    Inst.eokL xs = true → Inst.eokL ys = true → TidyL xs → TidyL ys → Inst.tsepL M ys = true →
    headIsText rest = false →
    Adapts (claimList M xs (dStripL (srvOfL M ys) ++ rest)) rest (dStripL (domOfL (Inst.viewL xs)))
  | [], [], rest, _, _, _, _, _, _, _ => ⟨[], [], rfl, .nil⟩
  | [], y :: ys, rest, h, _, _, _, _, _, _ => by simp only [TwinL] at h
  | x :: xs, [], rest, h, _, _, _, _, _, _ => by simp only [TwinL] at h
  | x :: xs, y :: ys, rest, h, he, he', hd, hd', ht, hr => by
    simp only [TwinL] at h
    simp only [Inst.eokL, Bool.and_eq_true] at he he'
    simp only [TidyL] at hd hd'
    simp only [Inst.tsepL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ht
    obtain ⟨⟨htx, htxs⟩, hsep⟩ := ht
    obtain ⟨b, l2, h2, hs2⟩ := claimList_twin xs ys rest h.2 he.2 he'.2 hd.2 hd'.2 htxs hr
    obtain ⟨a, l1, h1, hs1⟩ := claimNode_twin x y (dStripL (srvOfL M ys) ++ rest) h.1 he.1 he'.1
      hd.1 hd'.1 htx (fun hn => by
        rcases hsep with h | h
        · rw [hn] at h; cases h
        · exact headIsText_append h hr)
    refine ⟨a ++ b, l1 ++ l2, ?_, ?_⟩
    · simp only [srvOfL, dStripL_append, List.append_assoc, claimList, h1, h2]
    · simp only [stripList_append, Inst.viewL, domOfL_append, dStripL_append]
      exact hs1.append hs2

/-- **The items of an each block over any number of server items** (each.hydrate.count): the common
    items claim, the others of the client are created, those of the server are removed. -/
theorem claimItems_twin : ∀ (xs ys : List (Inst V)) (rest : List (DNode (Lis V))), TwinI xs ys →
    Inst.eokL xs = true → Inst.eokL ys = true → TidyL xs → TidyL ys → Inst.tsepI M ys = true →
    Adapts (claimItems M xs (dStripL (srvItems M ys) ++ .comment M.close :: rest))
      (.comment M.close :: rest) (dStripL (domOfL (Inst.viewL xs)))
  | [], [], rest, _, _, _, _, _, _ =>
    ⟨[], [], by simp [srvItems, dStripL, claimItems, startsClose], .nil⟩
  | x :: xs, [], rest, _, _, _, _, _, _ => by
    refine ⟨freshOf (x :: xs), [.createBlock], by simp [srvItems, dStripL, claimItems, startsClose],
      Like.of_eq ?_⟩
    simp [freshOf, strip_domL, stripList_domOfL]
  | [], y :: ys, rest, _, _, _, _, _, _ => by
    obtain ⟨k, hk⟩ := balI_srv M hM (y :: ys)
    have hsc : startsClose M (dStripL (srvItems M (y :: ys)) ++ .comment M.close :: rest) = false := by
      simp only [srvItems, dStripL_append, dStripL, dStrip, List.append_assoc, List.cons_append]
      exact startsClose_srv M hM y _ (by simp [startsClose, hM.sep_ne_close])
    have hs : skipBlock M 0 (dStripL (srvItems M (y :: ys)) ++ .comment M.close :: rest) =
        some (k + 1, rest) := by
      rw [hk]; simp [skipBlock, hM.close_not_open]; omega
    exact ⟨[], [.remove k], by simp [claimItems, hsc, hs], .nil⟩
  | x :: xs, y :: ys, rest, h, he, he', hd, hd', ht => by
    simp only [TwinI] at h
    simp only [Inst.eokL, Bool.and_eq_true] at he he'
    simp only [TidyL] at hd hd'
    simp only [Inst.tsepI, Bool.and_eq_true] at ht
    have e : dStripL (srvItems M (y :: ys)) ++ .comment M.close :: rest =
        dStripL (srvOf M y) ++
          (.comment M.sep :: (dStripL (srvItems M ys) ++ .comment M.close :: rest)) := by
      simp [srvItems, dStripL_append, dStripL, dStrip]
    have hsc : startsClose M (dStripL (srvOf M y) ++
        (.comment M.sep :: (dStripL (srvItems M ys) ++ .comment M.close :: rest))) = false :=
      startsClose_srv M hM y _ (by simp [startsClose, hM.sep_ne_close])
    obtain ⟨a, l1, h1, hs1⟩ := claimNode_twin x y
      (.comment M.sep :: (dStripL (srvItems M ys) ++ .comment M.close :: rest))
      h.1 he.1 he'.1 hd.1 hd'.1 ht.1 (fun _ => rfl)
    obtain ⟨b, l2, h2, hs2⟩ := claimItems_twin xs ys rest h.2 he.2 he'.2 hd.2 hd'.2 ht.2
    refine ⟨a ++ .comment M.sep :: b, l1 ++ .claim :: l2, ?_, ?_⟩
    · rw [e]
      simp only [claimItems, hsc, Bool.false_eq_true, ite_false, h1, ite_true, h2]
    · simp only [stripList_append, stripList, stripNode, List.nil_append, Inst.viewL,
        domOfL_append, dStripL_append]
      exact hs1.append hs2
end

end claim

end SvelteSSR.Pkg09ControlFlow08
