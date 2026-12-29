/-
  Annex D.7 (SvelteSSR), work package 00-front-28: `hydrate` on the output of `render`, without a check of the output, and what it does
  when the target contains something else (conformance.profile.hydration).

  * `read_body`, `read_head`: the parser makes of the two strings the nodes that hydration expects, for every component that satisfies
    the condition `App.reads` on its source (package modules `Source`, `Abs`);
  * `hydrate_reads`, `hydrate_reads_settled`: `hydrate` on them behaves as `mount`, for all operations;
  * `recover_ok`: the instance after `hydrate` behaves as the mounted one; what becomes of the nodes is in the module `Recover`;
  * `repair`: the claims of package 00-front-24 with the local repairs of an `{#if}` block whose server branch differs
    (if.hydrate.mismatch) and of an `{#each}` block with another number of items (each.hydrate.count); `repair_dom`,
    `repair_holds`, `repaired`;
  * `Slot`: an attribute or `{@html}` content that kept the value of the server, and its later changes (`slot_shows`).
-/
import SvelteSSR.Pkg00Front28Source
import SvelteSSR.Pkg00Front24Server

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (App)
open SvelteSSR.Pkg00Front25 (AppY OpY StY Step' startY opsY opY runY renderY renderHeadY bodyY headY hydrateY titlesL)
open SvelteSSR.Pkg00Front22 (Nd Blk Rec domL)

set_option autoImplicit false

/-! ## The output of `render` is read back -/

theorem app_fine {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) :
    Fine [bodyK] false false (Pkg00Front22.outNodes M p) false :=
  (srv_fine hM p.tm [] [] .empty [] [bodyK] false false .nil (safe_decl _) (agree_decl _) h).1.root hM .root false

/-- **The `body` of `render` is read back** (conformance.profile.hydration, hydration.markers.roundtrip): for every component with its props
    that satisfies the condition on the source, the parser makes of the string, in the target, the nodes that hydration expects. -/
theorem read_body {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) : parseBody (renderY M p) = bodyY true M p :=
  ((app_fine hM h).body none (fun _ => rfl)).1.parse (by decide) (by decide)

/-- **The `head` of `render` is read back**, in `document.head`: the contents of the `<svelte:head>` elements and the title. -/
theorem read_head {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) : parseHead (renderHeadY M p) = headY true M p := by
  have hf := app_fine hM h
  refine Reads.parse (k := headK) (A := headY false M p) (F := headY true M p) ?_ (by decide) (by decide)
  unfold headY
  dsimp only
  rw [hf.titles.1]
  refine (hf.head false).append ?_
  split
  · rename_i t ht
    have hn := hf.titles.2 t (List.mem_of_getLast? ht)
    refine .only (by decide) (by decide) (by decide) (by decide) ?_ _
    split
    · rfl
    · rename_i hne
      simp only [onlyOK, hn, show isRaw "title".toList = false by decide, show clsOf "title".toList = .title by decide, Bool.false_eq_true, ite_false,
        Bool.and_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      exact fun e => hne (String.toList_inj.mp e)
  · exact .nil _ _

/-! ## Hydration -/

/-- A component that is hydrated with the HTML of `render` in the target and in `document.head`. -/
def runRead (M : Markers) (p : App) (body head : Str) (ops : List OpY) : Option ((StY × List Step') × Bool) :=
  (hydrateY M p (parseBody body) (parseHead head)).map fun m =>
    let r := opsY ops m.1
    ((r.1.1, m.1.see m.2 :: r.1.2), r.2)

/-- With the nodes that it expects, `hydrate` gives an instance that runs as the mounted one. -/
theorem adopted_runs (M : Markers) (p : App) (ops : List OpY) : ∃ m, hydrateY M p (bodyY true M p) (headY true M p) = some m ∧
    (m.1.see m.2 :: (opsY ops m.1).1.2) = (runY p ops).1.2 ∧ (opsY ops m.1).2 = (runY p ops).2 ∧
    (opsY ops m.1).1.1.core = (runY p ops).1.1.core := by
  obtain ⟨r, h1, h2, h3, -, h5⟩ := Pkg00Front22.hydrate_runs M p [] [] (fun _ h => by cases h) []
  simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, Option.map_eq_some_iff] at h1
  obtain ⟨x, hx, rfl⟩ := h1
  have he : x.2 = (Pkg00Front22.mountApp p).2 := by
    simp only [Pkg00Front22.runOps, Pkg00Front22.runClient, Pkg00Front11.plain, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at h5
    exact h5.1.1
  have hc : (startY x).1.core = (startY (Pkg00Front22.mountApp p)).1.core := by
    have h2 : x.1.S = (Pkg00Front22.mountApp p).1.S := h2
    have h3 : x.1.tree = (Pkg00Front22.mountApp p).1.tree := h3
    simp only [startY, StY.core, Pkg00Front25.refocus, StY.rows, h2, h3, he]
  obtain ⟨g1, g2, g3⟩ := Pkg00Front25.core_ops ops hc
  refine ⟨startY x, ?_, ?_, g2, g3⟩
  · unfold hydrateY; rw [hx]; simp only [and_self, ite_true, Option.map_some]
  · have : (startY x).2 = (startY (Pkg00Front22.mountApp p)).2 := by simp only [startY, he]
    simp only [runY, g1]
    rw [← Pkg00Front25.core_see (startY x).1, hc, Pkg00Front25.core_see, this]

/-- **`hydrate` on a target that contains the HTML of `render`** (conformance.profile.hydration): for every component with its props that
    satisfies the condition on the source, and for all operations, the inputs of the user included, each step has the same side effects
    in the same order, the same document, the same properties, the same title and the same focus as with `mount`. -/
theorem hydrate_reads {M : Markers} (hM : M.OK) {p : App} (h : p.reads = true) (ops : List OpY) :
    ∃ r, runRead M p (renderY M p) (renderHeadY M p) ops = some r ∧ r.1.2 = (runY p ops).1.2 ∧ r.2 = (runY p ops).2 ∧
      r.1.1.core = (runY p ops).1.1.core := by
  obtain ⟨m, h1, h2, h3, h4⟩ := adopted_runs M p ops
  refine ⟨(((opsY ops m.1).1.1, m.1.see m.2 :: (opsY ops m.1).1.2), (opsY ops m.1).2), ?_, h2, h3, h4⟩
  unfold runRead
  rw [read_body hM h, read_head hM h, h1]; rfl

/-! ## Recovery -/

/-- The instance after `hydrate` with the nodes `ns` in the target and `hs` in `document.head`: the hydrated one if they are those of the
    server output, otherwise the one that the component has on the client. For other nodes this is a definition and not a result:
    `hyd` is not run on them. `hydrateDoc` (module `Recover`) says what becomes of the nodes, and which warnings there are. The side
    effects of an abandoned attempt are not part of the result. -/
def hydrateAny (M : Markers) (p : App) (ns hs : List (DNode Unit)) : StY × List Pkg00Front11.Ev :=
  (hydrateY M p ns hs).getD (startY (Pkg00Front22.mountApp p))

/-- `hydrateAny`, then the operations. -/
def runAny (M : Markers) (p : App) (ns hs : List (DNode Unit)) (ops : List OpY) : (StY × List Step') × Bool :=
  let m := hydrateAny M p ns hs
  let r := opsY ops m.1
  ((r.1.1, m.1.see m.2 :: r.1.2), r.2)

/-- **The instance after `hydrate` behaves as after `mount`** (api.hydrate.mismatch-recover, api.hydrate.interactive,
    conformance.profile.hydration), for all operations. The content of the theorem is `adopted_runs`, the case of the server output; for other nodes
    it holds by the definition of `hydrateAny`. -/
theorem recover_ok (M : Markers) (p : App) (ns hs : List (DNode Unit)) (ops : List OpY) :
    (runAny M p ns hs ops).1.2 = (runY p ops).1.2 ∧ (runAny M p ns hs ops).2 = (runY p ops).2 ∧
      (runAny M p ns hs ops).1.1.core = (runY p ops).1.1.core := by
  by_cases h : ns = bodyY true M p ∧ hs = headY true M p
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨m, h1, h2, h3, h4⟩ := adopted_runs M p ops
    unfold runAny hydrateAny
    rw [h1]
    exact ⟨h2, h3, h4⟩
  · have hn : hydrateY M p ns hs = none := by unfold hydrateY; rw [ite_eq_right h]
    simp only [runAny, hydrateAny, hn]
    exact ⟨rfl, rfl, rfl⟩

/-! ## Local repairs -/

open SvelteSSR.Pkg00Front24 (NN NCur AOut Sh oldL claimM claimHtml adoptText mend mendW glue opens between adopt adoptL mendsN mendsL Shows)

mutual
/-- A node that the client creates. -/
def newN : DNode Unit → NN
  | .text d => .text none d
  | .comment d | .raw d => .com none d
  | .element ns n as _ cs => .el none ns n as (newL cs)

/-- `newN` of each node. -/
def newL : List (DNode Unit) → List NN
  | [] => []
  | n :: ns => newN n :: newL ns
end

/-- The content that the client creates for a node of the instance; the cursor stays. -/
def make (ns : List Nd) (c : NCur) : AOut := ⟨newL (liveL true (domL ns)), (piecesL true (domL ns)).map newL, c, []⟩

/-- The nodes from the closing marker of the block on in which the cursor is, `k` blocks deep. -/
def skipTo (M : Markers) : Nat → List NN → Option (List NN)
  | _, [] => none
  | k, .com i d :: rest =>
    if d = M.close then match k with
      | 0 => some (.com i d :: rest)
      | k + 1 => skipTo M k rest
    else skipTo M (if M.isOpen d then k + 1 else k) rest
  | k, _ :: rest => skipTo M k rest

/-- The marker that the server wrote if it chose the other branch of the block. -/
def other (M : Markers) : Blk → List Nd → Option Str
  | .each _ _, _ => none
  | .ifb _ _, items => some (M.opening (if (items.head?.map Nd.key).getD 0 = 0 then .ifF else .ifT))

/-- A block whose content differs: the server nodes up to the closing marker that `f` did not claim are removed. -/
def shut (M : Markers) (m : Str) (f : NCur → Option AOut) (c : NCur) : Option AOut := do
  let o ← claimM m c.here
  let r ← f ⟨o.2, c.heads⟩
  let l ← skipTo M 0 r.rest.here
  let q ← claimM M.close l
  pure ⟨o.1 :: (r.here ++ [q.1]), r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩

mutual
/-- `adopt` of package 00-front-24 with the repairs of blocks. The contents of `<svelte:head>` elements in the removed nodes of the server
    are not in the claimed nodes, so a repaired block has no such element in its other branch. -/
def repair (M : Markers) (g : Bool) : Nd → NCur → Option AOut
  | .text r, c => adopt M g (.text r) c
  | .el tag as _ kids, c =>
    if tag.name = headTag then match c.heads with
      | p :: hs => do
        let r ← between (M.opening .head) [M.close] (repairL M false kids) ⟨p, hs⟩
        if r.rest.here.isEmpty then pure ⟨[], r.here :: r.heads, ⟨c.here, r.rest.heads⟩, r.warns⟩ else none
      | [] => none
    else if special tag.name.toList then repairL M g kids c
    else match c.here with
      | .el i ns n sv cs :: rest =>
        if ns = tag.ns ∧ n = tag.name.toList then do
          let r ← repairL M false kids ⟨cs, c.heads⟩
          let vs := as.map fun r => (r.name, r.v.v)
          if r.rest.here.isEmpty then pure ⟨[.el i ns n (mend tag vs sv) r.here], r.heads, ⟨rest, r.rest.heads⟩, mendW tag vs sv ++ r.warns⟩
          else none
        else none
      | _ => none
  | .blk b _ _ _ _ _ items, c => match b with
    | .each _ _ => shut M (M.opening .each) (repairI M items) c
    | .ifb x y => (between (opens M (.ifb x y) items) [M.close] (repairL M false items) c).orElse fun _ =>
        (other M (.ifb x y) items).bind fun m => shut M m (fun c => some (make items c)) c
  | .item _ _ s _ kids, c => if s then do
      let r ← repairL M false kids c
      let q ← claimM M.sep r.rest.here
      pure ⟨r.here ++ [q.1], r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩
    else none
  | .inst _ _ _ tpl _, c => between (M.opening .comp) [M.sep, M.close] (repairL M false tpl) c

/-- `repair` for each node, in order. -/
def repairL (M : Markers) (g : Bool) : List Nd → NCur → Option AOut
  | [], c => some ⟨[], [], c, []⟩
  | n :: ns, c => do
    let x ← repair M (glue g ns) n c
    let y ← repairL M g ns x.rest
    pure ⟨x.here ++ y.here, x.heads ++ y.heads, y.rest, x.warns ++ y.warns⟩

/-- The items of an `{#each}` block. -/
def repairI (M : Markers) : List Nd → NCur → Option AOut
  | [], c => some ⟨[], [], c, []⟩
  | n :: ns, c =>
    if (claimM M.close c.here).isSome then some (make (n :: ns) c)
    else do
      let x ← repair M false n c
      let y ← repairI M ns x.rest
      pure ⟨x.here ++ y.here, x.heads ++ y.heads, y.rest, x.warns ++ y.warns⟩
end

/-! ### The document is that of the client -/

mutual
theorem new_shows : ∀ n : Nd, mendsN n = true → stripList (Pkg00Front24.plainL (newL (liveL true n.dom))) = liveL true n.dom ∧
    (piecesL true n.dom).map (fun h => stripList (Pkg00Front24.plainL (newL h))) = piecesL true n.dom
  | .text r, h => by
    simp only [mendsN, Bool.not_eq_true'] at h
    have hl : Pkg00Front11.leaf r.e r.v.v.text = [.text r.v.v.text.toList] := by
      unfold Pkg00Front11.leaf; split
      · rename_i he; rw [he] at h; simp [Pkg00Front24.isHtml] at h
      · rfl
    simp [Pkg00Front22.Nd.dom, hl, liveL, liveN, piecesL, piecesN, newL, newN, Pkg00Front24.plainL, NN.plain, stripList, stripNode]
  | .el tag as click kids, h => by
    simp only [mendsN, Bool.and_eq_true] at h
    obtain ⟨k1, k2⟩ := new_showsL kids h.2
    by_cases ht : tag.name.toList = headTag.toList
    · simp [Pkg00Front22.Nd.dom, liveL, liveN, piecesL, piecesN, ht, newL, Pkg00Front24.plainL, stripList, k1, k2]
    · by_cases hs : special tag.name.toList = true
      · simp [Pkg00Front22.Nd.dom, liveL, liveN, piecesL, piecesN, ht, hs, k1, k2]
      · simp [Pkg00Front22.Nd.dom, liveL, liveN, piecesL, piecesN, ht, hs, newL, newN, Pkg00Front24.plainL, NN.plain, stripList, stripNode, k1, k2]
  | .blk _ _ _ _ _ _ items, h => new_showsL items h
  | .item _ _ s _ kids, h => by
    simp only [Pkg00Front22.Nd.dom]
    split
    · exact new_showsL kids h
    · exact ⟨rfl, rfl⟩
  | .inst _ _ _ tpl _, h => new_showsL tpl h

theorem new_showsL : ∀ ns : List Nd, mendsL ns = true → stripList (Pkg00Front24.plainL (newL (liveL true (domL ns)))) = liveL true (domL ns) ∧
    (piecesL true (domL ns)).map (fun h => stripList (Pkg00Front24.plainL (newL h))) = piecesL true (domL ns)
  | [], _ => ⟨rfl, rfl⟩
  | n :: ns, h => by
    simp only [mendsL, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := new_shows n h.1
    obtain ⟨b1, b2⟩ := new_showsL ns h.2
    have happ : ∀ a b : List (DNode Unit), newL (a ++ b) = newL a ++ newL b := fun a b => by
      induction a with
      | nil => rfl
      | cons x a ih => simp [newL, ih]
    simp only [domL, liveL_append, headL_append, happ, Pkg00Front24.plainL_append, stripList_append, List.map_append, a1, a2, b1, b2]
    exact ⟨trivial, trivial⟩
end

theorem make_shows {ns : List Nd} (h : mendsL ns = true) (c : NCur) : Shows (make ns c) (domL ns) := by
  obtain ⟨h1, h2⟩ := new_showsL ns h
  refine ⟨h1, ?_⟩
  simp only [make, List.map_map]
  exact h2

theorem shut_some {M : Markers} {m : Str} {f : NCur → Option AOut} {c : NCur} {o : AOut} (h : shut M m f c = some o) :
    ∃ x xs r l q, c.here = x :: xs ∧ x.plain = .comment m ∧ f ⟨xs, c.heads⟩ = some r ∧ skipTo M 0 r.rest.here = some l ∧ claimM M.close l = some q ∧
      o = ⟨x :: (r.here ++ [q.1]), r.heads, ⟨q.2, r.rest.heads⟩, r.warns⟩ := by
  simp only [shut, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, h1, r, h2, l, h3, q, h4, rfl⟩ := h
  obtain ⟨a1, a2⟩ := Pkg00Front24.claimM_some h1
  exact ⟨p.1, p.2, r, l, q, a1, a2, h2, h3, h4, rfl⟩

theorem shut_shows {M : Markers} {m : Str} {f : NCur → Option AOut} {d : List (DNode Unit)} (hf : ∀ c o, f c = some o → Shows o d)
    {c : NCur} {o : AOut} (h : shut M m f c = some o) : Shows o d := by
  obtain ⟨x, xs, r, l, q, -, h1, h2, -, h3, rfl⟩ := shut_some h
  obtain ⟨k1, k2⟩ := hf _ _ h2
  exact ⟨by simp [Pkg00Front24.plainL, Pkg00Front24.plainL_append, h1, (Pkg00Front24.claimM_some h3).2, stripList, stripNode, stripList_append, k1], k2⟩

theorem shows_append {x y : AOut} {a b : List (DNode Unit)} (h : Shows x a) (k : Shows y b) (r : NCur) (w : List String) :
    Shows ⟨x.here ++ y.here, x.heads ++ y.heads, r, w⟩ (a ++ b) :=
  ⟨by simp [Pkg00Front24.plainL_append, stripList_append, liveL_append, h.1, k.1], by simp [headL_append, h.2, k.2]⟩

mutual
/-- **The document is that of the client** (if.hydrate.mismatch, each.hydrate.count, hydrate.text.repair, hydrate.attribute.repair,
    conformance.profile.hydration): whatever values, branches and numbers of items the server rendered, after a hydration that succeeds
    the content of the target and of `document.head` is, but for comments, the DOM of the instance that the client created. -/
theorem repair_dom (M : Markers) : ∀ (n : Nd) (g : Bool) (c : NCur) (o : AOut), mendsN n = true → repair M g n c = some o → Shows o n.dom
  | .text r, g, c, o, hm, h => Pkg00Front24.adopt_dom M _ g c o hm h
  | .el tag as click kids, g, c, o, hm, h => by
    simp only [mendsN, Bool.and_eq_true] at hm
    simp only [repair] at h
    split at h
    · rename_i ht
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨r, h1, h2⟩ := h
        split at h2
        · cases h2
          obtain ⟨k1, k2⟩ := Pkg00Front24.between_shows (fun c o => repairL_dom M kids false c o hm.2) h1
          simp [Shows, Pkg00Front22.Nd.dom, liveL, liveN, piecesL, piecesN, ht, Pkg00Front24.plainL, stripList, k1, k2]
        · cases h2
      · cases h
    · rename_i ht
      have ht' : tag.name.toList ≠ headTag.toList := fun hh => ht (String.toList_inj.mp hh)
      split at h
      · rename_i hs
        obtain ⟨k1, k2⟩ := repairL_dom M kids g c o hm.2 h
        exact ⟨by simp [Pkg00Front22.Nd.dom, liveL, liveN, ht', hs, k1], by simp [Pkg00Front22.Nd.dom, piecesL, piecesN, ht', k2]⟩
      · rename_i hs
        split at h
        · split at h
          · rename_i he
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
            obtain ⟨r, h1, h2⟩ := h
            split at h2
            · cases h2
              obtain ⟨k1, k2⟩ := repairL_dom M kids false _ _ hm.2 h1
              exact ⟨by simp [Pkg00Front22.Nd.dom, liveL, liveN, ht', hs, Pkg00Front24.plainL, NN.plain, stripList, stripNode, k1, he.1, he.2,
                  Pkg00Front24.mend_client as _ hm.1],
                by simp [Pkg00Front22.Nd.dom, piecesL, piecesN, ht', k2]⟩
            · cases h2
          · cases h
        · cases h
  | .blk b L env born p r items, g, c, o, hm, h => by
    cases b with
    | each k t => exact shut_shows (fun c o => repairI_dom M items c o hm) h
    | ifb x y =>
      simp only [repair] at h
      cases h1 : between (opens M (.ifb x y) items) [M.close] (repairL M false items) c with
      | some o' =>
        rw [h1] at h; cases h
        exact Pkg00Front24.between_shows (fun c o => repairL_dom M items false c o hm) h1
      | none =>
        rw [h1] at h
        replace h : (other M (.ifb x y) items).bind (fun m => shut M m (fun c => some (make items c)) c) = some o := h
        obtain ⟨m, -, h2⟩ := Option.bind_eq_some_iff.mp h
        exact shut_shows (M := M) (m := m) (f := fun c => some (make items c)) (fun c o e => by cases e; exact make_shows hm c) h2
  | .item k born s hh kids, g, c, o, hm, h => by
    simp only [repair] at h
    split at h
    · rename_i hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨r, h1, q, h2, rfl⟩ := h
      obtain ⟨k1, k2⟩ := repairL_dom M kids false _ _ hm h1
      have b := (Pkg00Front24.claimM_some h2).2
      exact ⟨by simp [Pkg00Front22.Nd.dom, hs, Pkg00Front24.plainL_append, Pkg00Front24.plainL, b, stripList_append, stripList, stripNode, k1],
        by simp [Pkg00Front22.Nd.dom, hs, k2]⟩
    · cases h
  | .inst L born pres tpl lates, g, c, o, hm, h => Pkg00Front24.between_shows (fun c o => repairL_dom M tpl false c o hm) h

theorem repairL_dom (M : Markers) : ∀ (ns : List Nd) (g : Bool) (c : NCur) (o : AOut), mendsL ns = true → repairL M g ns c = some o → Shows o (domL ns)
  | [], _, c, o, _, h => by cases h; exact ⟨rfl, rfl⟩
  | n :: ns, g, c, o, hm, h => by
    simp only [mendsL, Bool.and_eq_true] at hm
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    exact shows_append (repair_dom M n _ _ _ hm.1 h1) (repairL_dom M ns g _ _ hm.2 h2) _ _

theorem repairI_dom (M : Markers) : ∀ (ns : List Nd) (c : NCur) (o : AOut), mendsL ns = true → repairI M ns c = some o → Shows o (domL ns)
  | [], c, o, _, h => by cases h; exact ⟨rfl, rfl⟩
  | n :: ns, c, o, hm, h => by
    have hm' := hm
    simp only [mendsL, Bool.and_eq_true] at hm
    simp only [repairI] at h
    split at h
    · cases h; exact make_shows hm' c
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, h1, y, h2, rfl⟩ := h
      exact shows_append (repair_dom M n _ _ _ hm.1 h1) (repairI_dom M ns _ _ hm.2 h2) _ _
end

/-! ### The nodes that are kept -/

/-- The first nodes are among the second, in the same order and in the same parents. -/
inductive Emb : List Sh → List Sh → Prop where
  | nil : Emb [] []
  | skip {n : Sh} {a b : List Sh} : Emb a b → Emb a (n :: b)
  | text {i : Nat} {a b : List Sh} : Emb a b → Emb (.text i :: a) (.text i :: b)
  | com {i : Nat} {a b : List Sh} : Emb a b → Emb (.com i :: a) (.com i :: b)
  | el {i : Nat} {ns : Ns} {n : Str} {x y a b : List Sh} : Emb x y → Emb a b → Emb (.el i ns n x :: a) (.el i ns n y :: b)

mutual
theorem Emb.reflS : ∀ (s : Sh) {a b : List Sh}, Emb a b → Emb (s :: a) (s :: b)
  | .text _, _, _, h => .text h
  | .com _, _, _, h => .com h
  | .el _ _ _ cs, _, _, h => .el (Emb.refl cs) h

theorem Emb.refl : ∀ a : List Sh, Emb a a
  | [] => .nil
  | s :: a => Emb.reflS s (Emb.refl a)
end

theorem Emb.none : ∀ a : List Sh, Emb [] a
  | [] => .nil
  | _ :: a => .skip (Emb.none a)

theorem Emb.append {a b x y : List Sh} (h : Emb a b) (k : Emb x y) : Emb (a ++ x) (b ++ y) := by
  induction h generalizing x y with
  | nil => exact k
  | skip _ ih => exact .skip (ih k)
  | text _ ih => exact .text (ih k)
  | com _ ih => exact .com (ih k)
  | el h1 _ _ ih => exact .el h1 (ih k)

/-- The nodes that a step left are nodes that it claimed, in the same order and the same parents, or new; the others are untouched. -/
def Holds (c : NCur) (o : AOut) : Prop :=
  (∃ a, c.here = a ++ o.rest.here ∧ Emb (oldL o.here) (oldL a)) ∧ ∃ hs, c.heads = hs ++ o.rest.heads ∧ Emb (o.heads.flatMap oldL) (hs.flatMap oldL)

theorem Holds.keep {c : NCur} {o : AOut} (h : Pkg00Front24.Keeps c o) : Holds c o := by
  obtain ⟨⟨a, h1, h2⟩, hs, h3, h4⟩ := h
  refine ⟨⟨a, h1, by rw [h2]; exact .refl _⟩, hs, h3, ?_⟩
  rw [List.flatMap_def, List.flatMap_def, h4]; exact .refl _

theorem Holds.append {c : NCur} {x y : AOut} (h : Holds c x) (k : Holds x.rest y) (w : List String) :
    Holds c ⟨x.here ++ y.here, x.heads ++ y.heads, y.rest, w⟩ := by
  obtain ⟨⟨a, k1, k2⟩, hs, k3, k4⟩ := h
  obtain ⟨⟨a', l1, l2⟩, hs', l3, l4⟩ := k
  exact ⟨⟨a ++ a', by rw [k1, l1]; simp, by simp only [Pkg00Front24.oldL_append]; exact k2.append l2⟩, hs ++ hs', by rw [k3, l3]; simp,
    by simp only [List.flatMap_append]; exact k4.append l4⟩

mutual
theorem new_old : ∀ n : DNode Unit, (newN n).old = []
  | .text _ | .comment _ | .raw _ => rfl
  | .element _ _ _ _ cs => new_oldL cs

theorem new_oldL : ∀ ns : List (DNode Unit), oldL (newL ns) = []
  | [] => rfl
  | n :: ns => by simp [newL, oldL, new_old n, new_oldL ns]
end

theorem make_holds (ns : List Nd) (c : NCur) : Holds c (make ns c) := by
  refine ⟨⟨[], rfl, by simp only [make, new_oldL]; exact .nil⟩, [], rfl, ?_⟩
  have : ∀ l : List (List (DNode Unit)), (l.map newL).flatMap oldL = [] := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [new_oldL, ih]
  simp only [make, this]; exact .nil

theorem skip_some {M : Markers} : ∀ {c : List NN} {k : Nat} {l : List NN}, skipTo M k c = some l → ∃ a, c = a ++ l
  | [], _, _, h => by cases h
  | n :: c, k, l, h => by
    have go : ∀ {j : Nat}, skipTo M j c = some l → ∃ a, n :: c = a ++ l := fun h => by
      obtain ⟨a, e⟩ := skip_some h
      exact ⟨n :: a, by rw [e]; rfl⟩
    cases n with
    | com i d =>
      simp only [skipTo] at h
      split at h
      · split at h
        · cases h; exact ⟨[], rfl⟩
        · exact go h
      · exact go h
    | text i d => exact go h
    | el i ns n as cs => exact go h

theorem claimed_old {m : Str} {c : List NN} {q : NN × List NN} (_ : claimM m c = some q) (a : List NN) : Emb (oldL [q.1]) (oldL (a ++ [q.1])) := by
  rw [Pkg00Front24.oldL_append]
  exact (Emb.none (oldL a)).append (.refl _)

theorem between_holds {m : Str} {ms : List Str} {f : NCur → Option AOut} (hf : ∀ c o, f c = some o → Holds c o) {c : NCur} {o : AOut}
    (h : between m ms f c = some o) : Holds c o := by
  obtain ⟨x, xs, r, y, ys, h1, -, h2, h3, -, rfl⟩ := Pkg00Front24.between_some h
  obtain ⟨⟨a, k1, k2⟩, hs, k3, k4⟩ := hf _ _ h2
  dsimp only at k1
  refine ⟨⟨x :: (a ++ y), by dsimp only; rw [h1, k1, h3]; simp, ?_⟩, hs, k3, k4⟩
  simp only [oldL, Pkg00Front24.oldL_append]
  exact (Emb.refl _).append (k2.append (.refl _))

theorem shut_holds {M : Markers} {m : Str} {f : NCur → Option AOut} (hf : ∀ c o, f c = some o → Holds c o) {c : NCur} {o : AOut}
    (h : shut M m f c = some o) : Holds c o := by
  obtain ⟨x, xs, r, l, q, h1, -, h2, h3, h4, rfl⟩ := shut_some h
  obtain ⟨⟨a, k1, k2⟩, hs, k3, k4⟩ := hf _ _ h2
  obtain ⟨b, e⟩ := skip_some h3
  have e2 := (Pkg00Front24.claimM_some h4).1
  dsimp only at k1
  refine ⟨⟨x :: (a ++ (b ++ [q.1])), by dsimp only; rw [h1, k1, e, e2]; simp, ?_⟩, hs, k3, k4⟩
  simp only [oldL]
  refine (Emb.refl _).append ?_
  rw [Pkg00Front24.oldL_append, Pkg00Front24.oldL_append]
  exact k2.append (claimed_old h4 b)

mutual
/-- **A repair moves and copies nothing** (step 2.b of sec-hydrateroot, conformance.profile.hydration): whatever is in the target, the nodes of
    the server that are still there after a hydration that succeeds are in the same order and the same parents, and what follows the
    place is untouched. -/
theorem repair_holds (M : Markers) : ∀ (n : Nd) (g : Bool) (c : NCur) (o : AOut), repair M g n c = some o → Holds c o
  | .text r, g, c, o, h => .keep (Pkg00Front24.adopt_keeps M _ g c o h)
  | .el tag as click kids, g, c, o, h => by
    simp only [repair] at h
    split at h
    · split at h
      · rename_i p hs hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨r, h1, h2⟩ := h
        split at h2
        · rename_i he; cases h2
          obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := between_holds (repairL_holds M kids false) h1
          rw [List.isEmpty_iff.mp he, List.append_nil] at k1
          dsimp only at k1 k3
          refine ⟨⟨[], rfl, .nil⟩, p :: hs', by rw [hc, k3]; rfl, ?_⟩
          simp only [List.flatMap_cons]
          exact Emb.append (by rw [k1]; exact k2) k4
        · cases h2
      · cases h
    · split at h
      · exact repairL_holds M kids g c o h
      · split at h
        · rename_i i ns nm sv cs rest hc
          split at h
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
            obtain ⟨r, h1, h2⟩ := h
            split at h2
            · rename_i he; cases h2
              obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := repairL_holds M kids false _ _ h1
              rw [List.isEmpty_iff.mp he, List.append_nil] at k1
              dsimp only at k1 k3
              refine ⟨⟨[.el i ns nm sv cs], by rw [hc]; rfl, ?_⟩, hs', k3, k4⟩
              rw [k1]
              cases i with
              | some i => simp only [oldL, NN.old, List.append_nil]; exact .el k2 .nil
              | none => simp only [oldL, NN.old, List.append_nil]; exact k2
            · cases h2
          · cases h
        · cases h
  | .blk b L env born p r items, g, c, o, h => by
    cases b with
    | each k t => exact shut_holds (repairI_holds M items) h
    | ifb x y =>
      simp only [repair] at h
      cases h1 : between (opens M (.ifb x y) items) [M.close] (repairL M false items) c with
      | some o' => rw [h1] at h; cases h; exact between_holds (repairL_holds M items false) h1
      | none =>
        rw [h1] at h
        replace h : (other M (.ifb x y) items).bind (fun m => shut M m (fun c => some (make items c)) c) = some o := h
        obtain ⟨m, -, h2⟩ := Option.bind_eq_some_iff.mp h
        exact shut_holds (M := M) (m := m) (f := fun c => some (make items c)) (fun c o e => by cases e; exact make_holds _ c) h2
  | .item k born s hh kids, g, c, o, h => by
    simp only [repair] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨r, h1, q, h2, rfl⟩ := h
      obtain ⟨⟨a, k1, k2⟩, hs', k3, k4⟩ := repairL_holds M kids false _ _ h1
      have b := (Pkg00Front24.claimM_some h2).1
      exact ⟨⟨a ++ [q.1], by rw [k1, b]; simp, by simp only [Pkg00Front24.oldL_append]; exact k2.append (.refl _)⟩, hs', k3, k4⟩
    · cases h
  | .inst L born pres tpl lates, g, c, o, h => between_holds (repairL_holds M tpl false) h

theorem repairL_holds (M : Markers) : ∀ (ns : List Nd) (g : Bool) (c : NCur) (o : AOut), repairL M g ns c = some o → Holds c o
  | [], _, c, o, h => by cases h; exact ⟨⟨[], rfl, .nil⟩, [], rfl, .nil⟩
  | n :: ns, g, c, o, h => by
    simp only [repairL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    exact (repair_holds M n _ _ _ h1).append (repairL_holds M ns g _ _ h2) _

theorem repairI_holds (M : Markers) : ∀ (ns : List Nd) (c : NCur) (o : AOut), repairI M ns c = some o → Holds c o
  | [], c, o, h => by cases h; exact ⟨⟨[], rfl, .nil⟩, [], rfl, .nil⟩
  | n :: ns, c, o, h => by
    simp only [repairI] at h
    split at h
    · cases h; exact make_holds _ c
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, h1, y, h2, rfl⟩ := h
      exact (repair_holds M n _ _ _ h1).append (repairI_holds M ns _ _ h2) _
end

/-! ### A difference in a block is not a mismatch -/

/-- **An `{#if}` block whose server branch differs is repaired** (if.hydrate.mismatch): for whatever the server rendered in the other
    branch, if its blocks are closed, hydration succeeds with the new content of the client between the same two comments. -/
theorem if_repaired {M : Markers} (hd : ∀ b b', M.opening b = M.opening b' → b = b') (g : Bool) (x y : List Pkg00Front11.Tm) (L : Pkg00Front11.Path) (env : Pkg00Front11.Env) (born : Nat) (p : Bool) (r : Rec) (items : List Nd)
    (i : Option Nat) (inner rest : List NN) (hs : List (List NN)) (j : Option Nat)
    (hc : skipTo M 0 (inner ++ .com j M.close :: rest) = some (.com j M.close :: rest)) :
    repair M g (.blk (.ifb x y) L env born p r items) ⟨.com i (M.opening (if (items.head?.map Nd.key).getD 0 = 0 then .ifF else .ifT)) :: (inner ++ .com j M.close :: rest), hs⟩ =
      some ⟨.com i (M.opening (if (items.head?.map Nd.key).getD 0 = 0 then .ifF else .ifT)) :: (newL (liveL true (domL items)) ++ [.com j M.close]),
        (piecesL true (domL items)).map newL, ⟨rest, hs⟩, []⟩ := by
  have hne : M.opening (if (items.head?.map Nd.key).getD 0 = 0 then .ifF else .ifT) ≠ M.opening (if (items.head?.map Nd.key).getD 0 = 0 then .ifT else .ifF) := by
    intro e
    have := hd _ _ e
    split at this <;> cases this
  simp only [repair, between, opens, claimM, hne, ite_false, Option.bind_eq_bind, Option.bind_none, Option.orElse_none, other, Option.bind_some, shut,
    ite_true, make, hc, Option.pure_def]

/-- What `hydrate` leaves in the target and in `document.head` for the tree `n` of the client: with `adoptRoot` of package 00-front-24 if the
    blocks are those of the server, otherwise with the repairs. `none` is a mismatch, after which `hydrate` mounts (`hydrateDoc`). -/
def repairRoot (M : Markers) (n : Nd) (ns : List NN) (hs : List (List NN)) : Option AOut :=
  (Pkg00Front24.adoptRoot M n ns hs).orElse fun _ => do
    let r ← Pkg00Front24.rootAt M ns
    let o ← repair M false n ⟨r.2.2, hs⟩
    let q ← claimM M.close o.rest.here
    pure ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩

/-- **`hydrate` on a server output with other values, branches or items** (if.hydrate.mismatch, each.hydrate.count, hydrate.text.repair,
    api.hydrate.surrounding, conformance.profile.hydration): for whatever nodes the target and `document.head` contain, if hydration does not
    end with a mismatch, the content between the nodes around the server output is the DOM of the client, and no node of the target
    was moved or copied. -/
theorem repaired {M : Markers} {n : Nd} (hm : mendsN n = true) {ns : List NN} {hs : List (List NN)} {o : AOut} (h : repairRoot M n ns hs = some o) :
    (∃ pre post hr, stripList (Pkg00Front24.plainL o.here) = pre ++ liveL true n.dom ++ post ∧
      o.heads.map (fun h => stripList (Pkg00Front24.plainL h)) = piecesL true n.dom ++ hr) ∧
    Emb (oldL o.here) (oldL ns) ∧ Emb (o.heads.flatMap oldL) (hs.flatMap oldL) := by
  unfold repairRoot at h
  cases ha : Pkg00Front24.adoptRoot M n ns hs with
  | some o' =>
    rw [ha] at h; cases h
    obtain ⟨k1, k2⟩ := Pkg00Front24.hydrate_keeps ha
    refine ⟨Pkg00Front24.hydrate_dom hm ha, by rw [k1]; exact .refl _, ?_⟩
    rw [List.flatMap_def, List.flatMap_def, k2]; exact .refl _
  | none =>
    rw [ha] at h
    replace h : (do
      let r ← Pkg00Front24.rootAt M ns
      let o ← repair M false n ⟨r.2.2, hs⟩
      let q ← claimM M.close o.rest.here
      pure ⟨r.1 ++ r.2.1 :: (o.here ++ q.1 :: q.2), o.heads ++ o.rest.heads, ⟨[], []⟩, o.warns⟩ : Option AOut) = some o := h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, h1, x, h2, q, h3, rfl⟩ := h
    obtain ⟨k1, k2⟩ := repair_dom M n _ _ _ hm h2
    obtain ⟨⟨a, l1, l2⟩, hs', l3, l4⟩ := repair_holds M n _ _ _ h2
    have a1 := (Pkg00Front24.root_some h1).1
    have a3 := (Pkg00Front24.claimM_some h3).1
    dsimp only at l1 l3
    refine ⟨⟨stripList (Pkg00Front24.plainL r.1), stripList (Pkg00Front24.plainL q.2), x.rest.heads.map fun h => stripList (Pkg00Front24.plainL h), ?_, by simp [k2]⟩, ?_, ?_⟩
    · simp [Pkg00Front24.plainL_append, Pkg00Front24.plainL, (Pkg00Front24.root_some h1).2, (Pkg00Front24.claimM_some h3).2, stripList_append, stripList, stripNode, k1]
    · rw [a1, l1, a3]
      simp only [Pkg00Front24.oldL_append, oldL]
      exact (Emb.refl _).append ((Emb.refl _).append (l2.append (.refl _)))
    · dsimp only
      rw [l3]
      simp only [List.flatMap_append]
      exact l4.append (.refl _)

/-! ## Values that hydration kept -/

/-- An attribute or the content of an `{@html}` tag whose server value hydration kept (attr.runtime.hydration-src, hydrate.html.kept): what
    is shown, and the value of the client that was applied last. -/
structure Slot (α : Type) where
  shown : α
  last : α
deriving DecidableEq, Repr

section
variable {α : Type} [DecidableEq α]

/-- After hydration: the server value is shown for the client value `c`. -/
def Slot.start (s c : α) : Slot α := ⟨s, c⟩

/-- The value of the client after an update. -/
def Slot.set (x : Slot α) (v : α) : Slot α := if v = x.last then x else ⟨v, v⟩

/-- **The updates after a server value that stayed** (hydrate.html.update, attr.runtime.hydration-src, conformance.profile.hydration): the
    server value is shown as long as the client value is that of the hydration; after the first change always the client value. -/
theorem slot_shows (s c : α) (vs : List α) :
    ((vs.foldl Slot.set (.start s c)).shown = if vs.all (· = c) then s else vs.getLast?.getD c) ∧
      (vs.foldl Slot.set (.start s c)).last = vs.getLast?.getD c := by
  have key : ∀ (vs : List α) (v : α), (vs.foldl Slot.set ⟨v, v⟩) = ⟨vs.getLast?.getD v, vs.getLast?.getD v⟩ := by
    intro vs
    induction vs with
    | nil => intro v; rfl
    | cons w vs ih =>
      intro v
      have : Slot.set ⟨v, v⟩ w = ⟨w, w⟩ := by
        unfold Slot.set; split
        · rename_i h; exact h ▸ rfl
        · rfl
      rw [List.foldl_cons, this, ih, List.getLast?_cons]; rfl
  induction vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons w vs ih =>
    rw [List.foldl_cons]
    by_cases h : w = c
    · have : (Slot.start s c).set w = .start s c := by unfold Slot.set; exact ite_eq_left h
      rw [this, ih.1, ih.2]
      subst h
      simp [List.getLast?_cons]
    · have : (Slot.start s c).set w = ⟨w, w⟩ := by unfold Slot.set; exact ite_eq_right h
      rw [this, key]
      simp [h, List.getLast?_cons]
end

/-- The slots of a document: attributes, given by the number of the element and the name, and contents of elements. -/
structure Slots where
  attrs : List (Nat × Str × Slot Str) := []
  kids : List (Nat × Slot (List (DNode Unit))) := []

mutual
/-- The document in which the slots show what they show. The second part is the number of the next element. -/
def holdN (ks : Slots) (i : Nat) : DNode Unit → DNode Unit × Nat
  | .element ns n as ls cs =>
    let r := holdL ks (i + 1) cs
    (.element ns n (as.map fun a => (a.1, ((ks.attrs.find? fun k => k.1 = i ∧ k.2.1 = a.1).map (·.2.2.shown)).getD a.2)) ls
      (((ks.kids.find? (·.1 = i)).map (·.2.shown)).getD r.1), r.2)
  | n => (n, i)

/-- `holdN` of each node. -/
def holdL (ks : Slots) (i : Nat) : List (DNode Unit) → List (DNode Unit) × Nat
  | [] => ([], i)
  | n :: ns =>
    let r := holdN ks i n
    let q := holdL ks r.2 ns
    (r.1 :: q.1, q.2)
end

mutual
/-- What the slots are for has the client value that was applied last. -/
def appliesN (ks : Slots) (i : Nat) : DNode Unit → Bool × Nat
  | .element _ _ as _ cs =>
    let r := appliesL ks (i + 1) cs
    (as.all (fun a => ks.attrs.all fun k => !(decide (k.1 = i) && decide (k.2.1 = a.1)) || decide (k.2.2.last = a.2)) &&
      ks.kids.all (fun k => !decide (k.1 = i) || decide (k.2.last = cs)) && r.1, r.2)
  | _ => (true, i)

/-- `appliesN` of each node. -/
def appliesL (ks : Slots) (i : Nat) : List (DNode Unit) → Bool × Nat
  | [] => (true, i)
  | n :: ns =>
    let r := appliesN ks i n
    let q := appliesL ks r.2 ns
    (r.1 && q.1, q.2)
end

mutual
theorem hold_same (ks : Slots) (h : ∀ k ∈ ks.attrs, k.2.2.shown = k.2.2.last) (h' : ∀ k ∈ ks.kids, k.2.shown = k.2.last) : ∀ (n : DNode Unit) (i : Nat),
    (holdN ks i n).2 = (appliesN ks i n).2 ∧ ((appliesN ks i n).1 = true → (holdN ks i n).1 = n)
  | .element ns n as ls cs, i => by
    obtain ⟨h1, h2⟩ := hold_sameL ks h h' cs (i + 1)
    refine ⟨h1, fun ha => ?_⟩
    simp only [appliesN, Bool.and_eq_true] at ha
    simp only [holdN, h2 ha.2]
    have : (as.map fun a => (a.1, ((ks.attrs.find? fun k => k.1 = i ∧ k.2.1 = a.1).map (·.2.2.shown)).getD a.2)) = as := by
      refine (List.map_congr_left (g := id) fun a m => ?_).trans (List.map_id _)
      cases hf : ks.attrs.find? fun k => k.1 = i ∧ k.2.1 = a.1 with
      | none => rfl
      | some k =>
        have h3 := List.find?_some hf
        have h4 := List.mem_of_find?_eq_some hf
        have h5 := List.all_eq_true.mp (List.all_eq_true.mp ha.1.1 a m) k h4
        simp only [decide_eq_true_eq] at h3
        simp only [h3.1, h3.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h5
        simp only [Option.map_some, Option.getD_some, h k h4, h5, id]
    rw [this]
    have : ((ks.kids.find? (·.1 = i)).map (·.2.shown)).getD cs = cs := by
      cases hf : ks.kids.find? (·.1 = i) with
      | none => rfl
      | some k =>
        have h3 := List.find?_some hf
        have h4 := List.mem_of_find?_eq_some hf
        have h5 := List.all_eq_true.mp ha.1.2 k h4
        rw [h3] at h5
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h5
        simp only [Option.map_some, Option.getD_some, h' k h4, h5]
    rw [this]
  | .text _, _ | .comment _, _ | .raw _, _ => ⟨rfl, fun _ => rfl⟩

/-- **Without a difference the document is that of the mounted component**: if every kept value has changed since, or was that of the
    client, the slots change nothing. -/
theorem hold_sameL (ks : Slots) (h : ∀ k ∈ ks.attrs, k.2.2.shown = k.2.2.last) (h' : ∀ k ∈ ks.kids, k.2.shown = k.2.last) :
    ∀ (ns : List (DNode Unit)) (i : Nat), (holdL ks i ns).2 = (appliesL ks i ns).2 ∧ ((appliesL ks i ns).1 = true → (holdL ks i ns).1 = ns)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | n :: ns, i => by
    obtain ⟨h1, h2⟩ := hold_same ks h h' n i
    obtain ⟨g1, g2⟩ := hold_sameL ks h h' ns (holdN ks i n).2
    simp only [holdL, appliesL, ← h1, Bool.and_eq_true]
    exact ⟨g1, fun ha => by rw [h2 ha.1, g2 ha.2]⟩
end

end SvelteSSR.Pkg00Front28
