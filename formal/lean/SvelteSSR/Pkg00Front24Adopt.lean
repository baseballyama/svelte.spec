/-
  Annex D.7 (SvelteSSR), work package 00-front-24: which DOM nodes hydration keeps, and what it repairs in them
  (conformance.profile.hydration).

  The nodes of package 00-front-22 have no identity. Here the nodes of the target have names (`NN`), and `adopt` gives the document
  that hydration leaves: each node of the content that the instance needs is the claimed node of the target, or a new one without a
  name (step 2.b of sec-hydrateroot, sec-hydration-repairs). The values of the server may differ from those of the client: a text and an
  attribute get the value of the client, `src`, `srcset`, the `href` of a `link` and the content of an `{@html}` tag keep that of the
  server (hydrate.text.repair, hydrate.attribute.repair, attr.runtime.hydration-src, hydrate.html.kept).

  * `adopt_keeps`: whatever the target contains, if hydration succeeds, all nodes that it claimed are still there, in the same order and
    in the same parents, and what is not claimed is not touched;
  * `adopt_dom`: whatever values the server rendered, the document is then that of the client, for all that is repaired;
  * `adopt_server`: on the output of the server for the same component hydration succeeds.
-/
import SvelteSSR.Pkg00Front22Hydrate

namespace SvelteSSR.Pkg00Front24

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-! ## Nodes with names -/

/-- A DOM node with its name; a node that hydration created has none. -/
inductive NN where
  | text (id : Option Nat) (d : Str)
  | com (id : Option Nat) (d : Str)
  | el (id : Option Nat) (ns : Ns) (name : Str) (as : List (Str × Str)) (cs : List NN)

mutual
/-- The node without its name. -/
def NN.plain : NN → DNode Unit
  | .text _ d => .text d
  | .com _ d => .comment d
  | .el _ ns n as cs => .element ns n as [] (plainL cs)

/-- `NN.plain` of each node. -/
def plainL : List NN → List (DNode Unit)
  | [] => []
  | n :: ns => n.plain :: plainL ns
end

/-- The nodes with a name, with their kinds and their children: what is the same if and only if they are the same nodes in the same
    places. -/
inductive Sh where
  | text (id : Nat)
  | com (id : Nat)
  | el (id : Nat) (ns : Ns) (name : Str) (cs : List Sh)

mutual
/-- The nodes with a name in a node. -/
def NN.old : NN → List Sh
  | .text (some i) _ => [.text i]
  | .com (some i) _ => [.com i]
  | .el (some i) ns n _ cs => [.el i ns n (oldL cs)]
  | .el none _ _ _ cs => oldL cs
  | _ => []

/-- `NN.old` of each node. -/
def oldL : List NN → List Sh
  | [] => []
  | n :: ns => n.old ++ oldL ns
end

theorem plainL_append : ∀ a b : List NN, plainL (a ++ b) = plainL a ++ plainL b
  | [], _ => rfl
  | n :: a, b => by simp [plainL, plainL_append a b]

theorem oldL_append : ∀ a b : List NN, oldL (a ++ b) = oldL a ++ oldL b
  | [], _ => rfl
  | n :: a, b => by simp [oldL, oldL_append a b]

/-! ## Claims -/

/-- Where hydration is: the nodes from the cursor on, and the contents of the `<svelte:head>` elements in `document.head`. -/
structure NCur where
  here : List NN
  heads : List (List NN)

/-- What hydration leaves: the nodes at the place, the contents of the `<svelte:head>` elements, where it is then, and the codes of the
    warnings in development mode (attr.runtime.hydration-src-warning, html-tag.hydrate.warning). -/
structure AOut where
  here : List NN
  heads : List (List NN)
  rest : NCur
  warns : List String := []

/-- Claim a comment with the data `m`. -/
def claimM (m : Str) : List NN → Option (NN × List NN)
  | .com i d :: rest => if d = m then some (.com i d, rest) else none
  | _ => none

/-- The nodes before the next comment with the data `m`, and the others. -/
def untilM (m : Str) : List NN → Option (List NN × List NN)
  | [] => none
  | n :: rest => if (claimM m [n]).isSome then some ([], n :: rest) else (untilM m rest).map fun r => (n :: r.1, r.2)

/-- The nodes of an `{@html}` tag: those of the client value `want` if they are there, otherwise all up to the closing marker. -/
def claimHtml (want : List (DNode Unit)) (m : Str) (c : List NN) : Option (List NN × List NN) :=
  if plainL (c.take want.length) = want then some (c.take want.length, c.drop want.length) else untilM m c

/-- The text of an expression: the Text node at the cursor gets the value; if there is none, because the server rendered an empty text,
    a new one is inserted. With `g` the next Text node can belong to what follows, so an empty text does not claim it. -/
def adoptText (g : Bool) (v : Str) (c : NCur) : AOut :=
  match c.here with
  | .text i _ :: rest => if g && v.isEmpty then ⟨[.text none v], [], c, []⟩ else ⟨[.text i v], [], ⟨rest, c.heads⟩, []⟩
  | _ => ⟨[.text none v], [], c, []⟩

/-- An attribute whose value hydration does not change (attr.runtime.hydration-src). -/
def keepsAttr (tag : EName) (a : String) : Bool := a = "src" || a = "srcset" || (a = "href" && tag.name = "link")

/-- The attributes of a claimed element with the attributes `sv`: those of the client, but for the ones that are kept. -/
def mend (tag : EName) (as : List (String × Val)) (sv : List (Str × Str)) : List (Str × Str) :=
  as.filterMap fun a => if keepsAttr tag a.1 then (List.lookup a.1.toList sv).map (a.1.toList, ·)
    else if a.2 = .undef then none else some (a.1.toList, a.2.text.toList)

/-- The warnings of `mend`. -/
def mendW (tag : EName) (as : List (String × Val)) (sv : List (Str × Str)) : List String :=
  as.filterMap fun a => if keepsAttr tag a.1 && List.lookup a.1.toList sv != (if a.2 = .undef then none else some a.2.text.toList) then
    some "hydration_attribute_changed" else none

/-- The expression is that of an `{@html}` tag. -/
def isHtml : CE → Bool
  | .un (.html _) _ => true
  | _ => false

/-- The nodes after the place can begin with a Text node; `g` says it for the end of the list. -/
def glue (g : Bool) : List Nd → Bool
  | [] => g
  | .text r :: _ => !isHtml r.e
  | .el tag _ _ kids :: ns => if tag.name = headTag then glue g ns else if special tag.name.toList then !kids.isEmpty || glue g ns else false
  | _ => false

/-- The marker of a block. -/
def opens (M : Markers) : Blk → List Nd → Str
  | .each _ _, _ => M.opening .each
  | .ifb _ _, items => M.opening (if (items.head?.map Nd.key).getD 0 = 0 then .ifT else .ifF)

/-- Claims a comment, does `f`, and claims the comments `ms`. -/
def between (m : Str) (ms : List Str) (f : NCur → Option AOut) (c : NCur) : Option AOut := do
  let o ← claimM m c.here
  let r ← f ⟨o.2, c.heads⟩
  let q ← ends ms r.rest.here
  pure ⟨o.1 :: (r.here ++ q.1), r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩
where
  /-- Claims comments one after the other. -/
  ends : List Str → List NN → Option (List NN × List NN)
    | [], c => some ([], c)
    | m :: ms, c => do
      let o ← claimM m c
      let q ← ends ms o.2
      pure (o.1 :: q.1, q.2)

mutual
/-- The document that hydration makes of the nodes at the cursor for a node of the instance, which `inst` created with the values of the
    client; `none` is a hydration mismatch (sec-hydration-mismatch). -/
def adopt (M : Markers) (g : Bool) : Nd → NCur → Option AOut
  | .text r, c => match r.e with
    | .un (.html ns) _ => do
      let want := htmlNodes ns r.v.v.text.toList
      let o ← claimM (M.opening .html) c.here
      let x ← claimHtml want M.close o.2
      let q ← claimM M.close x.2
      pure ⟨o.1 :: (x.1 ++ [q.1]), [], ⟨q.2, c.heads⟩, if plainL x.1 = want then [] else ["hydration_html_changed"]⟩
    | _ => some (adoptText g r.v.v.text.toList c)
  | .el tag as _ kids, c =>
    if tag.name = headTag then match c.heads with
      | p :: hs => do
        let r ← between (M.opening .head) [M.close] (adoptL M false kids) ⟨p, hs⟩
        if r.rest.here.isEmpty then pure ⟨[], r.here :: r.heads, ⟨c.here, r.rest.heads⟩, r.warns⟩ else none
      | [] => none
    else if special tag.name.toList then adoptL M g kids c
    else match c.here with
      | .el i ns n sv cs :: rest =>
        if ns = tag.ns ∧ n = tag.name.toList then do
          let r ← adoptL M false kids ⟨cs, c.heads⟩
          let vs := as.map fun r => (r.name, r.v.v)
          if r.rest.here.isEmpty then pure ⟨[.el i ns n (mend tag vs sv) r.here], r.heads, ⟨rest, r.rest.heads⟩, mendW tag vs sv ++ r.warns⟩
          else none
        else none
      | _ => none
  | .blk b _ _ _ _ _ items, c => between (opens M b items) [M.close] (adoptL M false items) c
  | .item _ _ s _ kids, c => if s then do
      let r ← adoptL M false kids c
      let q ← claimM M.sep r.rest.here
      pure ⟨r.here ++ [q.1], r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩
    else none
  | .inst _ _ _ tpl _, c => between (M.opening .comp) [M.sep, M.close] (adoptL M false tpl) c

/-- `adopt` for each node, in order. -/
def adoptL (M : Markers) (g : Bool) : List Nd → NCur → Option AOut
  | [], c => some ⟨[], [], c, []⟩
  | n :: ns, c => do
    let x ← adopt M (glue g ns) n c
    let y ← adoptL M g ns x.rest
    pure ⟨x.here ++ y.here, x.heads ++ y.heads, y.rest, x.warns ++ y.warns⟩
end

/-! ## No claimed node is lost -/

/-- The nodes that a step claimed are those that it leaves, in the same order and the same parents, and the others are untouched. -/
def Keeps (c : NCur) (o : AOut) : Prop :=
  (∃ a, c.here = a ++ o.rest.here ∧ oldL o.here = oldL a) ∧ ∃ hs, c.heads = hs ++ o.rest.heads ∧ o.heads.map oldL = hs.map oldL

theorem claimM_some {m : Str} {c : List NN} {o : NN × List NN} (h : claimM m c = some o) : c = o.1 :: o.2 ∧ o.1.plain = .comment m := by
  unfold claimM at h
  split at h
  · split at h
    · rename_i hd; cases h; exact ⟨rfl, by simp [NN.plain, hd]⟩
    · cases h
  · cases h

theorem ends_some : ∀ {ms : List Str} {c : List NN} {q : List NN × List NN}, between.ends ms c = some q → c = q.1 ++ q.2 ∧ plainL q.1 = ms.map .comment
  | [], c, q, h => by cases h; exact ⟨rfl, rfl⟩
  | m :: ms, c, q, h => by
    simp only [between.ends, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨o, h1, q', h2, rfl⟩ := h
    obtain ⟨a1, a2⟩ := claimM_some h1
    obtain ⟨b1, b2⟩ := ends_some h2
    exact ⟨by rw [a1]; simp only [List.cons_append]; rw [← b1], by simp [plainL, a2, b2]⟩

theorem between_some {m : Str} {ms : List Str} {f : NCur → Option AOut} {c : NCur} {o : AOut} (h : between m ms f c = some o) :
    ∃ x xs r y ys, c.here = x :: xs ∧ x.plain = .comment m ∧ f ⟨xs, c.heads⟩ = some r ∧ r.rest.here = y ++ ys ∧ plainL y = ms.map .comment ∧
      o = ⟨x :: (r.here ++ y), r.heads, ⟨ys, r.rest.heads⟩, r.warns⟩ := by
  simp only [between, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, h1, r, h2, q, h3, rfl⟩ := h
  obtain ⟨a1, a2⟩ := claimM_some h1
  obtain ⟨b1, b2⟩ := ends_some h3
  exact ⟨p.1, p.2, r, q.1, q.2, a1, a2, h2, b1, b2, rfl⟩

theorem between_keeps {m : Str} {ms : List Str} {f : NCur → Option AOut} (hf : ∀ c o, f c = some o → Keeps c o) {c : NCur} {o : AOut}
    (h : between m ms f c = some o) : Keeps c o := by
  obtain ⟨x, xs, r, y, ys, h1, -, h2, h3, -, rfl⟩ := between_some h
  obtain ⟨⟨a, k1, k2⟩, hs, k3, k4⟩ := hf _ _ h2
  refine ⟨⟨x :: (a ++ y), ?_, by simp [oldL, oldL_append, k2]⟩, hs, k3, k4⟩
  dsimp only at k1 ⊢
  rw [h1, k1, h3]; simp

theorem until_some {m : Str} : ∀ {c : List NN} {x : List NN × List NN}, untilM m c = some x → c = x.1 ++ x.2
  | [], _, h => by cases h
  | n :: c, x, h => by
    simp only [untilM] at h
    split at h
    · cases h; rfl
    · obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.mp h; rw [until_some h1]; rfl

theorem claimHtml_some {w : List (DNode Unit)} {m : Str} {c : List NN} {x : List NN × List NN} (h : claimHtml w m c = some x) : c = x.1 ++ x.2 := by
  unfold claimHtml at h; split at h
  · cases h; exact (List.take_append_drop _ _).symm
  · exact until_some h

theorem adoptText_keeps (g : Bool) (v : Str) (c : NCur) : Keeps c (adoptText g v c) := by
  unfold adoptText
  split
  · rename_i i d rest hc
    split
    · exact ⟨⟨[], rfl, rfl⟩, [], rfl, rfl⟩
    · exact ⟨⟨[.text i d], by rw [hc]; rfl, by cases i <;> rfl⟩, [], rfl, rfl⟩
  · exact ⟨⟨[], rfl, rfl⟩, [], rfl, rfl⟩

mutual
/-- **Hydration keeps the nodes of the target** (html-tag.hydrate.adopt, step 2.b of sec-hydrateroot, conformance.profile.hydration):
    whatever nodes and values are in the target, if hydration succeeds, the nodes that it claimed are all still there, each as the same
    node, in the same order and in the same parent, and it did not touch the others. -/
theorem adopt_keeps (M : Markers) : ∀ (n : Nd) (g : Bool) (c : NCur) (o : AOut), adopt M g n c = some o → Keeps c o
  | .text r, g, c, o, h => by
    simp only [adopt] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨p, h1, x, h2, q, h3, rfl⟩ := h
      have a := (claimM_some h1).1; have b := claimHtml_some h2; have d := (claimM_some h3).1
      exact ⟨⟨p.1 :: (x.1 ++ [q.1]), by dsimp only; rw [a, b, d]; simp, rfl⟩, [], rfl, rfl⟩
    · cases h; exact adoptText_keeps _ _ _
  | .el tag as click kids, g, c, o, h => by
    simp only [adopt] at h
    split at h
    · split at h
      · rename_i p hs hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨r, h1, h2⟩ := h
        split at h2
        · rename_i he; cases h2
          obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := between_keeps (adoptL_keeps M kids false) h1
          rw [List.isEmpty_iff.mp he, List.append_nil] at k1
          dsimp only at k1 k3
          exact ⟨⟨[], rfl, rfl⟩, p :: hs', by rw [hc, k3]; rfl, by simp [k2, k4, k1]⟩
        · cases h2
      · cases h
    · split at h
      · exact adoptL_keeps M kids g c o h
      · split at h
        · rename_i i ns nm sv cs rest hc
          split at h
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
            obtain ⟨r, h1, h2⟩ := h
            split at h2
            · rename_i he; cases h2
              obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := adoptL_keeps M kids false _ _ h1
              rw [List.isEmpty_iff.mp he, List.append_nil] at k1
              dsimp only at k1 k3
              exact ⟨⟨[.el i ns nm sv cs], by rw [hc]; rfl, by cases i <;> simp [oldL, NN.old, k2, k1]⟩, hs', k3, k4⟩
            · cases h2
          · cases h
        · cases h
  | .blk b L env born p r items, g, c, o, h => between_keeps (adoptL_keeps M items false) h
  | .item k born s hh kids, g, c, o, h => by
    simp only [adopt] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨r, h1, q, h2, rfl⟩ := h
      obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := adoptL_keeps M kids false _ _ h1
      have b := (claimM_some h2).1
      exact ⟨⟨a ++ [q.1], by rw [k1, b]; simp, by simp [oldL_append, k2]⟩, hs', k3, k4⟩
    · cases h
  | .inst L born pres tpl lates, g, c, o, h => between_keeps (adoptL_keeps M tpl false) h

theorem adoptL_keeps (M : Markers) : ∀ (ns : List Nd) (g : Bool) (c : NCur) (o : AOut), adoptL M g ns c = some o → Keeps c o
  | [], _, c, o, h => by cases h; exact ⟨⟨[], rfl, rfl⟩, [], rfl, rfl⟩
  | n :: ns, g, c, o, h => by
    simp only [adoptL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    obtain ⟨⟨a, k1, k2⟩, hs, k3, k4⟩ := adopt_keeps M n _ _ _ h1
    obtain ⟨⟨a', l1, l2⟩, hs', l3, l4⟩ := adoptL_keeps M ns g _ _ h2
    exact ⟨⟨a ++ a', by rw [k1, l1]; simp, by simp [oldL_append, k2, l2]⟩, hs ++ hs', by rw [k3, l3]; simp, by simp [k4, l4]⟩
end

/-! ## The values are those of the client -/

mutual
/-- Hydration repairs all values of the node: it has no `{@html}` tag and none of the attributes that keep the value of the server. -/
def mendsN : Nd → Bool
  | .text r => !isHtml r.e
  | .el tag as _ kids => as.all (fun r => !keepsAttr tag r.name) && mendsL kids
  | .blk _ _ _ _ _ _ items => mendsL items
  | .item _ _ _ _ kids => mendsL kids
  | .inst _ _ _ tpl _ => mendsL tpl

/-- `mendsN` of each node. -/
def mendsL : List Nd → Bool
  | [] => true
  | n :: ns => mendsN n && mendsL ns
end

theorem mend_client {tag : EName} : ∀ (as : List Rec) (sv : List (Str × Str)), (as.all fun r => !keepsAttr tag r.name) = true →
    mend tag (as.map fun r => (r.name, r.v.v)) sv = attrsDom (as.map fun r => (r.name, r.v.v))
  | [], _, _ => rfl
  | r :: as, sv, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := mend_client as sv h.2
    unfold mend attrsDom at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, h.1, Bool.false_eq_true, ite_false, ih]

/-- The document that a step leaves is that of the node, without comments. -/
def Shows (o : AOut) (d : List (DNode Unit)) : Prop :=
  stripList (plainL o.here) = liveL true d ∧ o.heads.map (fun h => stripList (plainL h)) = piecesL true d

theorem between_shows {m : Str} {ms : List Str} {f : NCur → Option AOut} {d : List (DNode Unit)} (hf : ∀ c o, f c = some o → Shows o d)
    {c : NCur} {o : AOut} (h : between m ms f c = some o) : Shows o d := by
  obtain ⟨x, xs, r, y, ys, -, h1, h2, -, h3, rfl⟩ := between_some h
  obtain ⟨k1, k2⟩ := hf _ _ h2
  exact ⟨by simp only [plainL, plainL_append, h1, h3, stripList, stripNode, stripList_append, strip_comments, k1]; simp, k2⟩

mutual
/-- **Hydration repairs the values** (hydrate.text.repair, hydrate.attribute.repair, conformance.profile.hydration): whatever texts and
    attributes the server rendered, after a hydration that succeeds the content of the target and of `document.head` is, but for
    comments, the DOM of the instance that the client created. -/
theorem adopt_dom (M : Markers) : ∀ (n : Nd) (g : Bool) (c : NCur) (o : AOut), mendsN n = true → adopt M g n c = some o → Shows o n.dom
  | .text r, g, c, o, hm, h => by
    simp only [adopt] at h
    simp only [mendsN, Bool.not_eq_true'] at hm
    split at h
    · rename_i he; rw [he] at hm; simp [isHtml] at hm
    · rename_i he
      cases h
      have hl : leaf r.e r.v.v.text = [.text r.v.v.text.toList] := by
        unfold leaf; split
        · rename_i he'; exact absurd he' (he _ _)
        · rfl
      have : ∀ i d, Shows ⟨[.text i r.v.v.text.toList], [], d, []⟩ (Nd.text r).dom := fun i d => by
        simp [Shows, Nd.dom, hl, plainL, NN.plain, stripList, stripNode, liveL, liveN, piecesL, piecesN]
      unfold adoptText; split
      · split
        · exact this _ _
        · exact this _ _
      · exact this _ _
  | .el tag as click kids, g, c, o, hm, h => by
    simp only [mendsN, Bool.and_eq_true] at hm
    simp only [adopt] at h
    split at h
    · rename_i ht
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨r, h1, h2⟩ := h
        split at h2
        · cases h2
          obtain ⟨k1, k2⟩ := between_shows (fun c o => adoptL_dom M kids false c o hm.2) h1
          simp [Shows, Nd.dom, liveL, liveN, piecesL, piecesN, ht, plainL, stripList, k1, k2]
        · cases h2
      · cases h
    · rename_i ht
      have ht' : tag.name.toList ≠ headTag.toList := fun hh => ht (String.toList_inj.mp hh)
      split at h
      · rename_i hs
        obtain ⟨k1, k2⟩ := adoptL_dom M kids g c o hm.2 h
        exact ⟨by simp [Nd.dom, liveL, liveN, ht', hs, k1], by simp [Nd.dom, piecesL, piecesN, ht', k2]⟩
      · rename_i hs
        split at h
        · split at h
          · rename_i he
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
            obtain ⟨r, h1, h2⟩ := h
            split at h2
            · cases h2
              obtain ⟨k1, k2⟩ := adoptL_dom M kids false _ _ hm.2 h1
              exact ⟨by simp [Nd.dom, liveL, liveN, ht', hs, plainL, NN.plain, stripList, stripNode, k1, he.1, he.2, mend_client as _ hm.1],
                by simp [Nd.dom, piecesL, piecesN, ht', k2]⟩
            · cases h2
          · cases h
        · cases h
  | .blk b L env born p r items, g, c, o, hm, h => between_shows (fun c o => adoptL_dom M items false c o hm) h
  | .item k born s hh kids, g, c, o, hm, h => by
    simp only [adopt] at h
    split at h
    · rename_i hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨r, h1, q, h2, rfl⟩ := h
      obtain ⟨k1, k2⟩ := adoptL_dom M kids false _ _ hm h1
      have b := (claimM_some h2).2
      exact ⟨by simp [Nd.dom, hs, plainL_append, plainL, b, stripList_append, stripList, stripNode, k1], by simp [Nd.dom, hs, k2]⟩
    · cases h
  | .inst L born pres tpl lates, g, c, o, hm, h => between_shows (fun c o => adoptL_dom M tpl false c o hm) h

theorem adoptL_dom (M : Markers) : ∀ (ns : List Nd) (g : Bool) (c : NCur) (o : AOut), mendsL ns = true → adoptL M g ns c = some o → Shows o (domL ns)
  | [], _, c, o, _, h => by cases h; exact ⟨rfl, rfl⟩
  | n :: ns, g, c, o, hm, h => by
    simp only [mendsL, Bool.and_eq_true] at hm
    simp only [adoptL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    obtain ⟨k1, k2⟩ := adopt_dom M n _ _ _ hm.1 h1
    obtain ⟨l1, l2⟩ := adoptL_dom M ns g _ _ hm.2 h2
    exact ⟨by simp [domL, plainL_append, stripList_append, liveL_append, k1, l1], by simp [domL, headL_append, k2, l2]⟩
end

end SvelteSSR.Pkg00Front24
