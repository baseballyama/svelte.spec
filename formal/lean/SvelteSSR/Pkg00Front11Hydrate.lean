/-
  Annex D.7 (SvelteSSR), work package 00-front-11: a hydrated component behaves as a mounted one
  (conformance.profile.hydration).

  The tree that hydration makes differs from the tree that `mount` makes only in the comments of the document
  at the ends of the blocks (`er` leaves them out). `hyd_ok`: hydration claims all nodes that the server renders
  and makes the tree of `mount`, with the same side effects. `er` commutes with every operation, so all later
  side effects and DOM states are the same. `hydrate_runs` states it for whole runs, for every component, also
  if its effects write, and every sequence of events, writes and flushes.
-/
import SvelteSSR.Pkg00Front11Client

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Without the markers -/

mutual
/-- The node without the comments of the document that it owns. -/
def er : Node → Node
  | .text e deps v => .text e deps v
  | .el tag as click kids => .el tag as click (erL kids)
  | .ifb _ _ L env e a b deps on kids => .ifb [] [] L env e a b deps on (erL kids)
  | .each _ _ L env keyed e body deps items => .each [] [] L env keyed e body deps (erL items)
  | .item b _ k kids => .item b [] k (erL kids)
  | .inst _ _ pres tpl lates => .inst [] [] pres (erL tpl) lates

/-- `er` of each node. -/
def erL : List Node → List Node
  | [] => []
  | n :: ns => er n :: erL ns
end

theorem erL_map : ∀ ns : List Node, erL ns = ns.map er
  | [] => rfl
  | n :: ns => by rw [erL, erL_map ns]; rfl

theorem key_er (n : Node) : (er n).key = n.key := by cases n <;> rfl

theorem travI_keys : ∀ (ns : List Node) (k : Nat), (List.lookup k (travI (erL ns))).isSome = (List.lookup k (travI ns)).isSome
  | [], _ => rfl
  | n :: ns, k => by
    simp only [erL, travI, key_er, List.lookup]
    split
    · rfl
    · exact travI_keys ns k

mutual
theorem dom_er : ∀ n : Node, stripList (domN (er n)) = stripList (domN n)
  | .text .. => rfl
  | .el tag as click kids => by simp [er, domN, stripList, stripNode, dom_erL kids]
  | .ifb o c L env e a b deps on kids => by
    simp only [er, domN, List.map_nil, List.nil_append, List.append_nil, stripList_append, strip_comments, dom_erL kids]
  | .each o c L env keyed e body deps items => by
    simp only [er, domN, List.map_nil, List.nil_append, List.append_nil, stripList_append, strip_comments, dom_erL items]
  | .item _ c k kids => by
    simp only [er, domN, List.map_nil, List.append_nil, stripList_append, strip_comments, dom_erL kids]
  | .inst o c pres tpl lates => by
    simp only [er, domN, List.map_nil, List.nil_append, List.append_nil, stripList_append, strip_comments, dom_erL tpl]

theorem dom_erL : ∀ ns : List Node, stripList (domL (erL ns)) = stripList (domL ns)
  | [] => rfl
  | n :: ns => by simp only [erL, domL, stripList_append, dom_er n, dom_erL ns]
end

mutual
theorem stop_er : ∀ n : Node, stopN (er n) = stopN n
  | .text .. => rfl
  | .el _ _ _ kids => stop_erL kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => stop_erL kids
  | .each _ _ _ _ _ _ _ _ items => stop_erL items
  | .item _ _ _ kids => stop_erL kids
  | .inst _ _ pres tpl lates => by simp only [er, stopN, stop_erL tpl]

theorem stop_erL : ∀ ns : List Node, stopL (erL ns) = stopL ns
  | [] => rfl
  | n :: ns => by simp only [erL, stopL, stop_er n, stop_erL ns]
end

mutual
theorem waits_er (S : Store) : ∀ n : Node, waits S (er n) = waits S n
  | .text .. => rfl
  | .el _ _ _ kids => by simp only [er, waits, waits_erL S kids]
  | .ifb _ _ _ _ _ _ _ _ _ kids => by simp only [er, waits, waits_erL S kids]
  | .each _ _ _ _ _ _ _ _ items => by simp only [er, waits, waits_erL S items]
  | .item _ _ _ kids => waits_erL S kids
  | .inst _ _ pres tpl lates => by simp only [er, waits, waits_erL S tpl]

theorem waits_erL (S : Store) : ∀ ns : List Node, waitsL S (erL ns) = waitsL S ns
  | [] => rfl
  | n :: ns => by simp only [erL, waitsL, waits_er S n, waits_erL S ns]
end

mutual
theorem handlers_er : ∀ (n : Node) (up : Row (List CAct)), handlers up (er n) = handlers up n
  | .text .., _ => rfl
  | .el _ _ click kids, up => by simp only [er, handlers, handlers_erL kids]
  | .ifb _ _ _ _ _ _ _ _ _ kids, up => handlers_erL kids up
  | .each _ _ _ _ _ _ _ _ items, up => handlers_erL items up
  | .item _ _ _ kids, up => handlers_erL kids up
  | .inst _ _ _ tpl _, up => handlers_erL tpl up

theorem handlers_erL : ∀ (ns : List Node) (up : Row (List CAct)), handlersL up (erL ns) = handlersL up ns
  | [], _ => rfl
  | n :: ns, up => by simp only [erL, handlersL, handlers_er n, handlers_erL ns]
end

/-! ## New content has no markers -/

theorem forKeys_all {α : Type} {P : α → Prop} {f : Nat → Store → Made α} (h : ∀ k S, P (f k S).2.2) :
    ∀ (ks : List Nat) (S : Store), ∀ a ∈ (forKeys f ks S).2.2, P a
  | [], _, a, ha => by cases ha
  | k :: ks, S, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h k S
    · exact forKeys_all h ks _ a ha

theorem erL_id {ns : List Node} (h : ∀ n ∈ ns, er n = n) : erL ns = ns := by
  rw [erL_map]; exact (List.map_congr_left h).trans (List.map_id' ns)

mutual
theorem inst_er : ∀ (t : Tm) (L : Path) (env : Env) (S : Store), er (inst t L env S).2.2 = (inst t L env S).2.2
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, env, S => by simp only [inst, er, inst_erL kids]
  | .ifb c a b, L, env, S => by simp only [inst]; split <;> simp only [er, inst_erL]
  | .each keyed c body, L, env, S => by
    simp only [inst, er]
    rw [erL_id (forKeys_all (P := fun n => er n = n) (fun k S => ?_) _ _)]
    simp only [er, inst_erL body]
  | .comp props script body, L, env, S => by simp only [inst, er, inst_erL body]

theorem inst_erL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Store),
    erL (instL ts L i env S).2.2 = (instL ts L i env S).2.2
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by simp only [instL, erL, inst_er t, inst_erL ts]
end

/-! ## A flush does the same without the markers -/

/-- `er` of a result. -/
def erM (r : Made Node) : Made Node := (r.1, r.2.1, er r.2.2)

/-- `erL` of a result. -/
def erMs (r : Made (List Node)) : Made (List Node) := (r.1, r.2.1, erL r.2.2)

theorem visit_er {old old' : List (Nat × Trav)}
    (h : ∀ k, (List.lookup k old = none ∧ List.lookup k old' = none) ∨
      ∃ f f', List.lookup k old = some f ∧ List.lookup k old' = some f' ∧ ∀ S, f' S = erM (f S)) :
    ∀ (os : List (Option Node)) (ks : List Nat) (S : Store), (∀ o ∈ os, o.map er = o) →
      visit (os.zip (ks.map (List.lookup · old'))) S = erMs (visit (os.zip (ks.map (List.lookup · old))) S)
  | [], _, S, _ => by simp [visit, erMs, erL]
  | _ :: _, [], S, _ => by simp [visit, erMs, erL]
  | o :: os, k :: ks, S, ho => by
    have ih := visit_er h os ks
    have ho1 := ho o List.mem_cons_self
    have ho2 : ∀ o ∈ os, o.map er = o := fun x hx => ho x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.zip_cons_cons, visit]
    cases o with
    | some n =>
      have : er n = n := by simpa using ho1
      simp only [ih _ ho2, erMs, erL, List.singleton_append, this]
    | none =>
      rcases h k with ⟨h1, h2⟩ | ⟨f, f', h1, h2, h3⟩
      · simp only [h1, h2, ih _ ho2, erMs, List.nil_append]
      · simp only [h1, h2, h3, ih _ ho2, erMs, erM, erL, List.singleton_append]

theorem stop_filter (ks : List Nat) : ∀ ns : List Node,
    stopL ((erL ns).filter fun n => !ks.contains n.key) = stopL (ns.filter fun n => !ks.contains n.key)
  | [] => rfl
  | n :: ns => by
    simp only [erL, List.filter_cons, key_er]
    split
    · simp only [stopL, stop_er, stop_filter ks ns]
    · exact stop_filter ks ns

mutual
/-- The traversal does the same with and without the markers. -/
theorem trav_er : ∀ (n : Node) (S : Store), trav (er n) S = erM (trav n S)
  | .text e deps v, S => by simp only [er, trav]; split <;> rfl
  | .el tag as click kids, S => by simp only [er, trav, trav_erL kids, erM, erMs]
  | .ifb o c L env e a b deps on kids, S => by
    simp only [er, trav]
    split
    · have : erL (instBranch a b L env (!on) S).2.2 = (instBranch a b L env (!on) S).2.2 := by
        unfold instBranch; split <;> exact inst_erL _ _ _ _ _
      simp only [erM, er, this, stop_erL]
    · simp only [trav_erL kids, erM, erMs, er]
  | .each o c L env keyed e body deps items, S => by
    simp only [er, trav]
    split
    · simp only [travI_keys, stop_filter]
      rw [visit_er (trav_erI items) _ _ _ (forKeys_all (P := fun o : Option Node => o.map er = o) (fun k S => ?_) _ _)]
      · simp only [erM, erMs, er]
      · split
        · rfl
        · simp only [instItem, Option.map_some, er, inst_erL]
    · simp only [trav_erL items, erM, erMs, er]
  | .item _ c k kids, S => by simp only [er, trav, trav_erL kids, erM, erMs]
  | .inst o c pres tpl lates, S => by simp only [er, trav, trav_erL tpl, erM, erMs]

theorem trav_erL : ∀ (ns : List Node) (S : Store), travL (erL ns) S = erMs (travL ns S)
  | [], S => rfl
  | n :: ns, S => by simp only [erL, travL, trav_er n, trav_erL ns, erM, erMs]

theorem trav_erI : ∀ (ns : List Node) (k : Nat),
    (List.lookup k (travI ns) = none ∧ List.lookup k (travI (erL ns)) = none) ∨
      ∃ f f', List.lookup k (travI ns) = some f ∧ List.lookup k (travI (erL ns)) = some f' ∧ ∀ S, f' S = erM (f S)
  | [], _ => .inl ⟨rfl, rfl⟩
  | n :: ns, k => by
    simp only [erL, travI, key_er, List.lookup]
    split
    · exact .inr ⟨_, _, rfl, rfl, trav_er n⟩
    · exact trav_erI ns k
end

theorem new_er (n : Node) : (er n).isNew = n.isNew := by cases n <;> rfl

theorem merge_er : ∀ as bs : List Node, mergeI (erL as) (erL bs) = erL (mergeI as bs)
  | [], _ => by simp [mergeI, erL]
  | _ :: _, [] => by simp [mergeI, erL]
  | a :: as, b :: bs => by
    have := merge_er as bs
    simp only [mergeI] at this
    simp only [mergeI, erL, List.zipWith_cons_cons, new_er, this]
    split <;> rfl

mutual
theorem user_er (S1 : Store) (d : List (DNode Unit)) : ∀ (n : Node) (S : Store), user S1 d (er n) S = erM (user S1 d n S)
  | .text .., _ => rfl
  | .el _ _ _ kids, S => by simp only [er, user, user_erL S1 d kids, erM, erMs]
  | .ifb _ _ _ _ _ _ _ _ _ kids, S => by simp only [er, user, user_erL S1 d kids, erM, erMs]
  | .each _ _ _ _ _ _ _ _ items, S => by simp only [er, user, user_erI S1 d _ items, erM, erMs, merge_er]
  | .item _ _ _ kids, S => by simp only [er, user, user_erL S1 d kids, erM, erMs]
  | .inst _ _ _ tpl _, S => by simp only [er, user, user_erL S1 d tpl, erM, erMs]

theorem user_erL (S1 : Store) (d : List (DNode Unit)) : ∀ (ns : List Node) (S : Store),
    userL S1 d (erL ns) S = erMs (userL S1 d ns S)
  | [], _ => rfl
  | n :: ns, S => by simp only [erL, userL, user_er S1 d n, user_erL S1 d ns, erM, erMs]

theorem user_erI (S1 : Store) (d : List (DNode Unit)) (b : Bool) : ∀ (ns : List Node) (S : Store),
    userI S1 d b (erL ns) S = erMs (userI S1 d b ns S)
  | [], _ => rfl
  | n :: ns, S => by
    simp only [erL, userI, new_er]
    split <;> simp only [user_er S1 d n, user_erI S1 d b ns, erM, erMs, erL]
end

mutual
theorem calm_er : ∀ n : Node, calm (er n) = er (calm n)
  | .text .. => rfl
  | .el _ _ _ kids => by simp only [er, calm, calm_erL kids]
  | .ifb _ _ _ _ _ _ _ _ _ kids => by simp only [er, calm, calm_erL kids]
  | .each _ _ _ _ _ _ _ _ items => by simp only [er, calm, calm_erL items]
  | .item _ _ _ kids => by simp only [er, calm, calm_erL kids]
  | .inst _ _ _ tpl _ => by simp only [er, calm, calm_erL tpl]

theorem calm_erL : ∀ ns : List Node, calmL (erL ns) = erL (calmL ns)
  | [] => rfl
  | n :: ns => by simp only [erL, calmL, calm_er n, calm_erL ns]
end

mutual
theorem uses_er (S : Store) (e : CE) (k : Nat) : ∀ n : Node, uses S e k (er n) = uses S e k n
  | .text .. => rfl
  | .el _ _ _ kids => by simp only [er, uses, uses_erL S e k kids]
  | .ifb _ _ _ _ _ _ _ _ _ kids => uses_erL S e k kids
  | .each _ _ _ _ _ _ _ _ items => uses_erL S e k items
  | .item _ _ _ kids => uses_erL S e k kids
  | .inst _ _ _ tpl _ => by simp only [er, uses, uses_erL S e k tpl]

theorem uses_erL (S : Store) (e : CE) (k : Nat) : ∀ ns : List Node, usesL S e k (erL ns) = usesL S e k ns
  | [] => rfl
  | n :: ns => by simp only [erL, usesL, uses_er S e k n, uses_erL S e k ns]
end

mutual
theorem again_er (S : Store) : ∀ n : Node, again S (er n) = again S n
  | .text .. => rfl
  | .el _ _ _ kids => again_erL S kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => by simp only [er, again, again_erL S kids]
  | .each _ _ _ _ _ _ _ _ items => again_erI S _ _ items
  | .item _ _ _ kids => again_erL S kids
  | .inst _ _ _ tpl _ => again_erL S tpl

theorem again_erL (S : Store) : ∀ ns : List Node, againL S (erL ns) = againL S ns
  | [] => rfl
  | n :: ns => by simp only [erL, againL, again_er S n, again_erL S ns]

theorem again_erI (S : Store) (keyed : Bool) (e : CE) : ∀ ns : List Node, againI S keyed e (erL ns) = againI S keyed e ns
  | [] => rfl
  | n :: ns => by simp only [erL, againI, key_er, uses_er, again_er S n, again_erI S keyed e ns]
end

theorem batch_er (S : Store) (n : Node) : batch S (er n) = erM (batch S n) := by
  simp only [batch, trav_er, erM, dom_er, again_er, calm_er, ← apply_ite er, user_er]

theorem flush_er : ∀ (k : Nat) (S : Store) (n : Node), flushN k S (er n) = (erM (flushN k S n).1, (flushN k S n).2)
  | 0, S, n => by simp only [flushN, waits_er, erM]
  | k + 1, S, n => by
    simp only [flushN, waits_er]
    split
    · simp only [batch_er, erM, flush_er k]
    · rfl

/-! ## The nodes of the server are claimed -/

theorem claimC_cons (m : Str) (ns : List (DNode Unit)) : claimC m (.comment m :: ns) = some ns := by simp [claimC]

theorem claim_cons (m : Str) (ns : List (DNode Unit)) (hs : List (List (DNode Unit))) :
    Cur.claim m ⟨.comment m :: ns, hs⟩ = some ⟨ns, hs⟩ := by simp [Cur.claim, claimC]

theorem live_comment (x : Bool) (m : Str) (ns : List (DNode Unit)) : liveL x (.comment m :: ns) = .comment m :: liveL x ns := by
  simp [liveL, liveN]

theorem head_comment (x : Bool) (m : Str) (ns : List (DNode Unit)) : piecesL x (.comment m :: ns) = piecesL x ns := by
  simp [piecesL, piecesN]

/-- Where hydration is before the server output `ns`, with other nodes after it. -/
def curOf (ns rest : List (DNode Unit)) (hs : List (List (DNode Unit))) : Cur := ⟨liveL true ns ++ rest, piecesL true ns ++ hs⟩

theorem cur_append (a b rest : List (DNode Unit)) (hs : List (List (DNode Unit))) :
    curOf (a ++ b) rest hs = curOf a (liveL true b ++ rest) (piecesL true b ++ hs) := by
  simp [curOf, liveL_append, headL_append]

/-- The output of a branch is claimed with its markers. -/
theorem claimBlk_ok {α : Type} (M : Markers) (b : Branch) {f : Cur → Option (HOut α)} {r : Made α} {out : List (DNode Unit)}
    (h : ∀ rest hs, f (curOf out rest hs) = some (r, ⟨rest, hs⟩)) (rest : List (DNode Unit)) (hs : List (List (DNode Unit))) :
    claimBlk M b f (curOf (blk1 M b out) rest hs) = some (r, ⟨rest, hs⟩) := by
  have h := h (.comment M.sep :: .comment M.close :: rest) hs
  simp only [curOf] at h
  simp only [claimBlk, blk1, curOf, List.cons_append, live_comment, head_comment, liveL_append, headL_append, List.append_assoc,
    liveL, piecesL, liveN, piecesN, List.append_nil, List.nil_append, claim_cons, Option.bind_eq_bind, Option.bind_some, h,
    Option.pure_def]

/-- A text is claimed, and so are the nodes of an `{@html}` tag (html-tag.hydrate.adopt). -/
theorem hydLeaf_ok (M : Markers) (e : CE) (v : String) (rest : List (DNode Unit)) (hs : List (List (DNode Unit))) :
    hydLeaf M e v (curOf (srvLeaf M e v) rest hs) = some ⟨rest, hs⟩ := by
  by_cases hh : ∃ ns e', e = .un (.html ns) e'
  · obtain ⟨ns, e', rfl⟩ := hh
    unfold srvLeaf hydLeaf
    simp only [curOf, rootOut, List.cons_append, live_comment, head_comment, List.nil_append, liveL, piecesL, live_raw, head_raw,
      liveN, piecesN, List.append_nil, List.append_assoc, claim_cons, Option.bind_eq_bind, Option.bind_some, claimNodes_ok]
  · have h1 : srvLeaf M e v = if v = "" then [] else [.text v.toList] := by
      unfold srvLeaf; split
      · exact absurd ⟨_, _, rfl⟩ hh
      · rfl
    rw [h1]
    unfold hydLeaf
    split
    · exact absurd ⟨_, _, rfl⟩ hh
    · split <;> simp_all [curOf, liveL, piecesL, liveN, piecesN]

/-- An element is claimed with its content, and the content of `<svelte:head>` in `document.head` (svelte-head.hydrate). -/
theorem hydTag_ok (M : Markers) (tag : EName) (as : List (Str × Str)) {f : Cur → Option (HOut (List Node))}
    {r : Made (List Node)} {out : List (DNode Unit)} (h : ∀ rest hs, f (curOf out rest hs) = some (r, ⟨rest, hs⟩))
    (rest : List (DNode Unit)) (hs : List (List (DNode Unit))) :
    hydTag M tag as f (curOf [.element tag.ns tag.name.toList as [] (inTag M tag out)] rest hs) = some (r, ⟨rest, hs⟩) := by
  unfold hydTag
  by_cases h1 : tag.name = headTag
  · have h := h [.comment M.close] hs
    simp only [curOf] at h
    simp only [curOf, h1, ite_true, inTag, rootOut, liveL, piecesL, liveN, piecesN, List.nil_append, List.append_nil,
      List.cons_append, head_comment, headL_append, live_comment, liveL_append, claimC_cons,
      Option.bind_eq_bind, Option.bind_some, h, List.isEmpty_nil, Option.pure_def]
  · have h1' : tag.name.toList ≠ headTag.toList := fun hh => h1 (String.toList_inj.mp hh)
    simp only [h1, ite_false, inTag, curOf, liveL, piecesL, liveN, piecesN, h1', List.append_nil]
    by_cases h2 : special tag.name.toList = true
    · simpa only [h2, ite_true, curOf] using h rest hs
    · have h := h [] hs
      simp only [curOf, List.append_nil] at h
      simp only [h2, Bool.false_eq_true, ite_false, List.singleton_append, and_self, ite_true, h, Option.bind_eq_bind,
        Option.bind_some, List.isEmpty_nil, Option.pure_def]

theorem srvKeys_ok (M : Markers) {f : Nat → Store → Store × List (DNode Unit)} {g : Nat → Store → Made Node}
    {h : Nat → Store → Cur → Option (HOut Node)}
    (hf : ∀ k S, ∃ n, (∀ rest hs, h k S (curOf (f k S).2 rest hs) = some (((g k S).1, (g k S).2.1, n), ⟨rest, hs⟩)) ∧
      er n = (g k S).2.2 ∧ (f k S).1 = (g k S).1) : ∀ (ks : List Nat) (S : Store),
    ∃ ns, (∀ rest hs, hydKeys M h ks S (curOf (itemsOut M (srvKeys f ks S).2) rest hs) =
        some (((forKeys g ks S).1, (forKeys g ks S).2.1, ns), ⟨rest, hs⟩)) ∧ erL ns = (forKeys g ks S).2.2 ∧
      (srvKeys f ks S).1 = (forKeys g ks S).1
  | [], S => ⟨[], fun _ _ => rfl, rfl, rfl⟩
  | k :: ks, S => by
    obtain ⟨n, h1, h2, h3⟩ := hf k S
    obtain ⟨ns, g1, g2, g3⟩ := srvKeys_ok M hf ks (g k S).1
    refine ⟨n :: ns, fun rest hs => ?_, by simp only [erL, h2, g2, forKeys], by simp only [srvKeys, h3, g3, forKeys]⟩
    have g1 := g1 rest hs
    simp only [curOf] at g1
    simp only [srvKeys, h3, itemsOut, cur_append, hydKeys, h1, live_comment, head_comment, List.cons_append, claim_cons, g1,
      forKeys, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

mutual
/-- **Hydration of server output** (sec-hydratenode, conformance.profile.hydration): from the nodes that the
    server renders for a template node, followed by any others, hydration claims exactly these nodes, and makes
    the sources, the side effects and, but for the markers, the tree that `mount` makes. -/
theorem hyd_ok (M : Markers) : ∀ (t : Tm) (L : Path) (env : Env) (S : Store),
    ∃ n, (∀ rest hs, hyd M t L env S (curOf (srv M t L env S).2 rest hs) =
        some (((inst t L env S).1, (inst t L env S).2.1, n), ⟨rest, hs⟩)) ∧
      er n = (inst t L env S).2.2 ∧ (srv M t L env S).1 = (inst t L env S).1
  | .text e, L, env, S => by
    refine ⟨.text (e.close env) ((e.close env).reads S) ((e.close env).eval S).text, fun rest hs => ?_, rfl, rfl⟩
    simp only [srv, hyd, inst, hydLeaf_ok, Option.map_some]
  | .el tag as click kids, L, env, S => by
    obtain ⟨ns, h1, h2, h3⟩ := hyd_okL M kids L 0 env S
    refine ⟨.el (tag.name env) (newAttrs S env as) (closeOn env click) ns, fun rest hs => ?_, by simp only [er, h2, inst],
      by simp only [srv, h3, inst]⟩
    simp only [srv, hyd, inst, hydTag_ok M _ _ h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .ifb c a b, L, env, S => by
    by_cases ht : ((c.close env).eval S).truthy = true
    · obtain ⟨ns, h1, h2, h3⟩ := hyd_okL M a (L ++ [0]) 0 env S
      refine ⟨.ifb [M.opening .ifT] [M.sep, M.close] L env (c.close env) a b ((c.close env).reads S) true ns, fun rest hs => ?_, ?_,
        by simp only [srv, ht, ite_true, h3, inst]⟩
      · simp only [srv, hyd, ht, ite_true, inst, claimBlk_ok M _ h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      · simp only [er, h2, inst, ht, ite_true]
    · have ht : ((c.close env).eval S).truthy = false := by simpa using ht
      obtain ⟨ns, h1, h2, h3⟩ := hyd_okL M b (L ++ [1]) 0 env S
      refine ⟨.ifb [M.opening .ifF] [M.sep, M.close] L env (c.close env) a b ((c.close env).reads S) false ns, fun rest hs => ?_, ?_,
        by simp only [srv, ht, Bool.false_eq_true, ite_false, h3, inst]⟩
      · simp only [srv, hyd, ht, Bool.false_eq_true, ite_false, inst, claimBlk_ok M _ h1, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
      · simp only [er, h2, inst, ht, Bool.false_eq_true, ite_false]
  | .each keyed c body, L, env, S => by
    have := srvKeys_ok M (f := fun k S => srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) S)
      (g := fun k S =>
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) S
        (r.1, r.2.1, Node.item true [] k r.2.2))
      (h := fun k S ns => do
        let r ← hydL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) S ns
        pure ((r.1.1, r.1.2.1, Node.item true [M.sep] k r.1.2.2), r.2))
      (fun k S => by
        obtain ⟨ns, h1, h2, h3⟩ := hyd_okL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) S
        refine ⟨.item true [M.sep] k ns, fun rest hs => ?_, by simp only [er, h2], h3⟩
        simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
      (keysOf keyed ((c.close env).eval S)) S
    obtain ⟨ns, h1, h2, h3⟩ := this
    refine ⟨.each [M.opening .each] [M.close] L env keyed (c.close env) body ((c.close env).reads S) ns, fun rest hs => ?_,
      by simp only [er, h2, inst], by simp only [srv, h3, inst]⟩
    have h1 := h1 (.comment M.close :: rest) hs
    simp only [curOf, Option.bind_eq_bind, Option.pure_def] at h1
    simp only [srv, hyd, inst, rootOut, curOf, List.cons_append, live_comment, head_comment, liveL_append, headL_append,
      List.append_assoc, liveL, piecesL, liveN, piecesN, List.append_nil, List.nil_append, claim_cons,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, h1]
  | .comp props script body, L, env, S => by
    obtain ⟨ns, h1, h2, h3⟩ := hyd_okL M body L 0 (scriptEnv L (propEnv env props) script)
      (runScript L 0 (propEnv env props) script S).S
    refine ⟨.inst [M.opening .comp] [M.sep, M.close] (runScript L 0 (propEnv env props) script S).pres ns
      (runScript L 0 (propEnv env props) script S).lates, fun rest hs => ?_, by simp only [er, h2, inst], by simp only [srv, h3, inst]⟩
    simp only [srv, hyd, inst, claimBlk_ok M _ h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem hyd_okL (M : Markers) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Store),
    ∃ ns, (∀ rest hs, hydL M ts L i env S (curOf (srvL M ts L i env S).2 rest hs) =
        some (((instL ts L i env S).1, (instL ts L i env S).2.1, ns), ⟨rest, hs⟩)) ∧ erL ns = (instL ts L i env S).2.2 ∧
      (srvL M ts L i env S).1 = (instL ts L i env S).1
  | [], L, i, env, S => ⟨[], fun _ _ => rfl, rfl, rfl⟩
  | t :: ts, L, i, env, S => by
    obtain ⟨n, h1, h2, h3⟩ := hyd_ok M t (L ++ [i]) env S
    obtain ⟨ns, g1, g2, g3⟩ := hyd_okL M ts L (i + 1) env (inst t (L ++ [i]) env S).1
    refine ⟨n :: ns, fun rest hs => ?_, by simp only [erL, h2, g2, instL], by simp only [srvL, h3, g3, instL]⟩
    have g1 := g1 rest hs
    simp only [curOf] at g1
    simp only [srvL, h3, cur_append, hydL, h1, g1, instL, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
end

theorem findRoot_ok (M : Markers) : ∀ (pre ns : List (DNode Unit)), (∀ n ∈ pre, n ≠ .comment (M.opening .root)) →
    findRoot M (pre ++ .comment (M.opening .root) :: ns) = some (pre, ns)
  | [], ns, _ => by simp [findRoot, claimC]
  | n :: pre, ns, h => by
    have hn : claimC (M.opening .root) [n] = none := by
      have := h n List.mem_cons_self
      cases n with
      | comment d => simp only [claimC, ite_eq_right_iff, reduceCtorEq, imp_false]; rintro rfl; exact this rfl
      | _ => rfl
    simp only [List.cons_append, findRoot, hn, findRoot_ok M pre ns fun x hx => h x (List.mem_cons_of_mem _ hx),
      Option.map_some]

/-- The state of a hydrated component and that of a mounted one: the same but for markers and the nodes around. -/
def Twin (pre post : List (DNode Unit)) (h c : St) : Prop :=
  h.S = c.S ∧ h.tree.map er = c.tree ∧ stripList h.before = pre ∧ stripList h.after = post ∧ c.before = [] ∧ c.after = []

theorem twin_dom {pre post : List (DNode Unit)} {h c : St} (t : Twin pre post h c) :
    stripList h.dom = pre ++ stripList c.dom ++ post := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := t
  unfold St.dom
  rw [← h2, h5, h6]
  cases h.tree with
  | none => simp [stripList_append, h3, h4, stripList]
  | some n => simp [stripList_append, h3, h4, dom_er]

theorem twin_op {pre post : List (DNode Unit)} {h c : St} (t : Twin pre post h c) (o : Op) :
    (o.run h).2 = (o.run c).2 ∧ Twin pre post (o.run h).1 (o.run c).1 := by
  obtain ⟨S, tree, b, a⟩ := h
  obtain ⟨S', tree', b', a'⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h5 h6
  cases tree with
  | none => cases o <;> exact ⟨rfl, rfl, rfl, h3, h4, rfl, rfl⟩
  | some n =>
    cases o with
    | click i =>
      simp only [Op.run, fire, Option.map_some, handlers_er, true_and]
      exact ⟨rfl, rfl, h3, h4, rfl, rfl⟩
    | event e =>
      simp only [Op.run, fire, Option.map_some, handlers_er, true_and]
      exact ⟨rfl, rfl, h3, h4, rfl, rfl⟩
    | write s v => exact ⟨rfl, rfl, rfl, h3, h4, rfl, rfl⟩
    | flush k =>
      simp only [Op.run, Option.map_some, flush_er, erM, true_and]
      exact ⟨rfl, rfl, h3, h4, rfl, rfl⟩
    | unmount =>
      simp only [Op.run, Option.map_some, stop_er, true_and]
      exact ⟨rfl, rfl, h3, h4, rfl, rfl⟩

theorem twin_ops {pre post : List (DNode Unit)} : ∀ (ops : List Op) {h c : St}, Twin pre post h c →
    (runOps ops h).1.S = (runOps ops c).1.S ∧
      plain (runOps ops h).2 = (plain (runOps ops c).2).map fun s => (s.1, pre ++ s.2 ++ post)
  | [], _, _, t => ⟨t.1, rfl⟩
  | o :: ops, h, c, t => by
    obtain ⟨h1, h2⟩ := twin_op t o
    obtain ⟨g1, g2⟩ := twin_ops ops h2
    simp only [plain, List.map_map] at g2
    simp only [runOps, plain, List.map_cons, g1, h1, twin_dom h2, true_and, List.map_map]
    exact congrArg _ g2

/-- **A hydrated component behaves as a mounted one** (conformance.profile.hydration): if the target contains the
    nodes that the server renders for the component with the same props, between any other nodes, then `hydrate`
    succeeds, and for all operations each step has the side effects of the step of the mounted component, in the
    same order, and shows the same DOM between the other nodes, but for comments; the sources are the same too.
    `document.head` contains the contents of the `<svelte:head>` elements that the server renders. -/
theorem hydrate_runs (M : Markers) (p : App) (pre post : List (DNode Unit))
    (hpre : ∀ n ∈ pre, n ≠ .comment (M.opening .root)) (ops : List Op) (hs : List (List (DNode Unit)) := []) :
    ∃ r, runHydrate M p (pre ++ bodyNodes M p ++ post) ops (headPieces M p ++ hs) = some r ∧ r.1.S = (runClient p ops).1.S ∧
      plain r.2 = (plain (runClient p ops).2).map fun s => (s.1, stripList pre ++ s.2 ++ stripList post) := by
  obtain ⟨n, h1, h2, -⟩ := hyd_ok M p.tm [] [] .empty
  have h1 := h1 (.comment M.close :: post) hs
  simp only [curOf] at h1
  have hh : hydrateApp M p (pre ++ bodyNodes M p ++ post) (headPieces M p ++ hs) =
      some (⟨(mountApp p).1.S, some n, pre ++ [.comment (M.opening .root)], .comment M.close :: post⟩, (mountApp p).2) := by
    unfold hydrateApp bodyNodes headPieces outNodes rootOut
    simp only [List.append_assoc, List.cons_append, List.nil_append, live_comment, head_comment, liveL_append, headL_append,
      liveL, piecesL, liveN, piecesN, List.append_nil, findRoot_ok M pre _ hpre, h1, claimC_cons,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, mountApp]
  have ht : Twin (stripList pre) (stripList post)
      ⟨(mountApp p).1.S, some n, pre ++ [.comment (M.opening .root)], .comment M.close :: post⟩ (mountApp p).1 :=
    ⟨rfl, by simp [mountApp, h2], by simp [stripList_append, stripList, stripNode], by simp [stripList, stripNode], rfl, rfl⟩
  obtain ⟨g1, g2⟩ := twin_ops ops ht
  refine ⟨(_, ((mountApp p).2, _) :: _), by unfold runHydrate; rw [hh]; rfl, g1, ?_⟩
  simp only [plain, List.map_map] at g2
  simp only [runClient, plain, List.map_cons, twin_dom ht, List.map_map]
  exact congrArg _ g2

end SvelteSSR.Pkg00Front11
