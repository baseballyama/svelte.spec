/-
  Annex D.7 (SvelteSSR), work package 00-front-22: the server output of any component, and its hydration
  (conformance.profile.hydration).

  `hyd_ok`: hydration claims exactly the nodes that the server renders, and makes the signals, the side effects and the tree
  that `mount` makes. The comments that it adopts are beside the tree (`Cms`), and no operation reads them, so
  `hydrate_runs` follows: the hydrated component does and shows the same as the mounted one, for all operations.
-/
import SvelteSSR.Pkg00Front22Run

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The document without comments -/

mutual
theorem strip_doc (C : Cms) : ∀ (n : Nd) (L : Path), stripList (n.doc C L) = n.dom
  | .text _, _ => rfl
  | .el tag as click kids, L => by simp only [Nd.doc, Nd.dom, stripList, stripNode, strip_docL C kids, List.append_nil]
  | .blk _ _ _ _ _ _ items, L => by
    simp only [Nd.doc, Nd.dom, stripList_append, strip_comments, strip_docI C items, List.nil_append, List.append_nil]
  | .item _ _ s _ kids, L => by
    simp only [Nd.doc, Nd.dom]
    split
    · simp only [stripList_append, strip_comments, strip_docL C kids, List.append_nil]
    · rfl
  | .inst _ _ _ tpl _, L => by
    simp only [Nd.doc, Nd.dom, stripList_append, strip_comments, strip_docL C tpl, List.nil_append, List.append_nil]

theorem strip_docL (C : Cms) : ∀ (ns : List Nd) (L : Path) (i : Nat), stripList (docL C L i ns) = domL ns
  | [], _, _ => rfl
  | n :: ns, L, i => by simp only [docL, domL, stripList_append, strip_doc C n, strip_docL C ns]

theorem strip_docI (C : Cms) : ∀ (ns : List Nd) (L : Path), stripList (docI C L ns) = domL ns
  | [], _ => rfl
  | n :: ns, L => by simp only [docI, domL, stripList_append, strip_doc C n, strip_docI C ns]
end

/-- The DOM of the component, without the nodes around it and without comments. -/
def St.shown (s : St) : List (DNode Unit) := match s.tree with
  | some n => n.dom
  | none => []

theorem strip_dom (s : St) : stripList s.dom = stripList s.before ++ s.shown ++ stripList s.after := by
  unfold St.dom St.shown
  cases s.tree with
  | none => simp only [stripList_append, stripList]
  | some n => simp only [stripList_append, strip_doc]

/-! ## The nodes of the server are claimed -/

/-- The output of a branch is claimed with its markers. -/
theorem claimBlk_ok {α : Type} (M : Markers) (b : Branch) (L : Path) (born : Nat) {f : Cur → Option (HOut α)} {r : Made α} {C : Cms}
    {out : List (DNode Unit)} (h : ∀ rest hs, f (curOf out rest hs) = some ⟨r, C, ⟨rest, hs⟩⟩) (rest : List (DNode Unit))
    (hs : List (List (DNode Unit))) : claimBlk M b L born f (curOf (blk1 M b out) rest hs) =
      some ⟨r, ((L, born), [M.opening b], [M.sep, M.close]) :: C, ⟨rest, hs⟩⟩ := by
  have h := h (.comment M.sep :: .comment M.close :: rest) hs
  simp only [curOf] at h
  simp only [claimBlk, blk1, curOf, List.cons_append, live_comment, head_comment, liveL_append, headL_append, List.append_assoc,
    liveL, piecesL, liveN, piecesN, List.append_nil, List.nil_append, claim_cons, Option.bind_eq_bind, Option.bind_some, h,
    Option.pure_def]

/-- An element is claimed with its content, and the content of `<svelte:head>` in `document.head` (svelte-head.hydrate). -/
theorem hydTag_ok (M : Markers) (tag : EName) (as : List (Str × Str)) {f : Cur → Option (HOut (List Nd))}
    {r : Made (List Nd)} {C : Cms} {out : List (DNode Unit)} (h : ∀ rest hs, f (curOf out rest hs) = some ⟨r, C, ⟨rest, hs⟩⟩)
    (rest : List (DNode Unit)) (hs : List (List (DNode Unit))) :
    hydTag M tag as f (curOf [.element tag.ns tag.name.toList as [] (inTag M tag out)] rest hs) = some ⟨r, C, ⟨rest, hs⟩⟩ := by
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

theorem srvKeys_ok (M : Markers) {f : Nat → Sto → Sto × List (DNode Unit)} {g : Nat → Sto → Made Nd}
    {h : Nat → Sto → Cur → Option (HOut Nd)}
    (hf : ∀ k S, ∃ C, (∀ rest hs, h k S (curOf (f k S).2 (.comment M.sep :: rest) hs) = some ⟨g k S, C, ⟨.comment M.sep :: rest, hs⟩⟩) ∧
      (f k S).1 = (g k S).S) :
    ∀ (ks : List Nat) (S : Sto), ∃ C, (∀ rest hs, hydKeys M h ks S (curOf (itemsOut M (srvKeys f ks S).2) rest hs) =
      some ⟨mkKeys g ks S, C, ⟨rest, hs⟩⟩) ∧ (srvKeys f ks S).1 = (mkKeys g ks S).S
  | [], S => ⟨[], fun _ _ => rfl, rfl⟩
  | k :: ks, S => by
    obtain ⟨C, h1, h2⟩ := hf k S
    obtain ⟨D, g1, g2⟩ := srvKeys_ok M hf ks (g k S).S
    refine ⟨C ++ D, fun rest hs => ?_, by simp only [srvKeys, h2, g2, mkKeys]⟩
    have g1 := g1 rest hs
    simp only [curOf] at g1
    simp only [srvKeys, h2, itemsOut, cur_append, hydKeys, live_comment, head_comment, List.cons_append, h1, claim_cons, g1, mkKeys,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

mutual
/-- **Hydration of server output** (sec-hydrateroot, conformance.profile.hydration): from the nodes that the server renders for
    a template node, followed by any others, hydration claims exactly these nodes, and makes the signals, the side effects
    and the tree that `mount` makes. -/
theorem hyd_ok (M : Markers) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto),
    ∃ C, (∀ rest hs, hyd M t L env S (curOf (srv M t L env S).2 rest hs) = some ⟨inst t L env S, C, ⟨rest, hs⟩⟩) ∧
      (srv M t L env S).1 = (inst t L env S).S
  | .text e, L, env, S => ⟨[], fun rest hs => by simp only [srv, hyd, inst, hydLeaf_ok, Option.map_some], rfl⟩
  | .el tag as click kids, L, env, S => by
    obtain ⟨C, h1, h2⟩ := hyd_okL M kids L 0 env (newAs env as S).1
    refine ⟨C, fun rest hs => ?_, by simp only [srv, h2, inst]⟩
    simp only [srv, hyd, inst, hydTag_ok M _ _ h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .ifb c a b, L, env, S => by
    cases ht : (newRec "" (c.close env) S).2.v.v.truthy with
    | true =>
      obtain ⟨C, h1, h2⟩ := hyd_okL M a (L ++ [0]) 0 env (newRec "" (c.close env) S).1
      refine ⟨((L, S.now), [M.opening .ifT], [M.sep, M.close]) :: C, fun rest hs => ?_, by simp only [srv, ht, ite_true, h2, inst]⟩
      simp only [srv, hyd, ht, ite_true, inst, claimBlk_ok M _ _ _ h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | false =>
      obtain ⟨C, h1, h2⟩ := hyd_okL M b (L ++ [1]) 0 env (newRec "" (c.close env) S).1
      refine ⟨((L, S.now), [M.opening .ifF], [M.sep, M.close]) :: C, fun rest hs => ?_, by simp only [srv, ht, Bool.false_eq_true, ite_false, h2, inst]⟩
      simp only [srv, hyd, ht, Bool.false_eq_true, ite_false, inst, claimBlk_ok M _ _ _ h1, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
  | .each keyed c body, L, env, S => by
    let e := c.close env
    let x := newRec "" e S
    obtain ⟨C, h1, h2⟩ := srvKeys_ok M
      (f := fun k S' => srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) (putVar ((Blk.each keyed body).var L e k) x.2.v k S').1)
      (g := fun k S' =>
        let p := putVar ((Blk.each keyed body).var L e k) x.2.v k S'
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) p.1
        ⟨r.S, r.evs, .item k S'.now true false r.n, p.2 ++ r.ws⟩)
      (h := fun k S' ns => do
        let p := putVar ((Blk.each keyed body).var L e k) x.2.v k S'
        let r ← hydL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) p.1 ns
        pure ⟨⟨r.m.S, r.m.evs, .item k S'.now true false r.m.n, p.2 ++ r.m.ws⟩, ((L ++ [k], S'.now), [], [M.sep]) :: r.cms, r.rest⟩)
      (fun k S' => by
        obtain ⟨C, h1, h2⟩ := hyd_okL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])
          (putVar ((Blk.each keyed body).var L e k) x.2.v k S').1
        exact ⟨_, fun rest hs => by simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, h2⟩)
      (keysOf keyed x.2.v.v) x.1
    refine ⟨((L, S.now), [M.opening .each], [M.close]) :: C, fun rest hs => ?_, h2⟩
    have h1 := h1 (.comment M.close :: rest) hs
    simp only [curOf, Option.bind_eq_bind, Option.pure_def] at h1
    simp only [srv, hyd, inst, rootOut, curOf, List.cons_append, live_comment, head_comment, liveL_append, headL_append,
      List.append_assoc, liveL, piecesL, liveN, piecesN, List.append_nil, List.nil_append, claim_cons,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [h1]
    simp only [claim_cons, Option.bind_some]
    rfl
  | .comp props script body, L, env, S => by
    obtain ⟨C, h1, h2⟩ := hyd_okL M body L 0 (scriptEnv L (propEnv env props) script) (runSc L 0 (propEnv env props) script S).S
    refine ⟨((L, S.now), [M.opening .comp], [M.sep, M.close]) :: C, fun rest hs => ?_, by simp only [srv, h2, inst]⟩
    simp only [srv, hyd, inst, claimBlk_ok M _ _ _ h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem hyd_okL (M : Markers) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto),
    ∃ C, (∀ rest hs, hydL M ts L i env S (curOf (srvL M ts L i env S).2 rest hs) = some ⟨instL ts L i env S, C, ⟨rest, hs⟩⟩) ∧
      (srvL M ts L i env S).1 = (instL ts L i env S).S
  | [], L, i, env, S => ⟨[], fun _ _ => rfl, rfl⟩
  | t :: ts, L, i, env, S => by
    obtain ⟨C, h1, h2⟩ := hyd_ok M t (L ++ [i]) env S
    obtain ⟨D, g1, g2⟩ := hyd_okL M ts L (i + 1) env (inst t (L ++ [i]) env S).S
    refine ⟨C ++ D, fun rest hs => ?_, by simp only [srvL, h2, g2, instL]⟩
    have g1 := g1 rest hs
    simp only [curOf] at g1
    simp only [srvL, h2, cur_append, hydL, h1, g1, instL, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
end

/-! ## Runs -/

/-- The state of a hydrated component and that of a mounted one: the same but for comments and the nodes around. -/
structure Twin (pre post : List (DNode Unit)) (h c : St) : Prop where
  S : h.S = c.S
  tree : h.tree = c.tree
  before : stripList h.before = pre
  after : stripList h.after = post
  none : c.before = [] ∧ c.after = []

theorem twin_dom {pre post : List (DNode Unit)} {h c : St} (t : Twin pre post h c) : stripList h.dom = pre ++ stripList c.dom ++ post := by
  rw [strip_dom, strip_dom, t.before, t.after, t.none.1, t.none.2]
  simp [St.shown, t.tree, stripList]

theorem twin_op {pre post : List (DNode Unit)} {h c : St} (t : Twin pre post h c) (o : Op) : (opRun o h).1.2 = (opRun o c).1.2 ∧
    (opRun o h).2 = (opRun o c).2 ∧ Twin pre post (opRun o h).1.1 (opRun o c).1.1 := by
  obtain ⟨S, tree, C, b, a⟩ := h
  obtain ⟨S', tree', C', b', a'⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h5 h6
  cases tree <;> cases o <;> exact ⟨rfl, rfl, rfl, rfl, h3, h4, rfl, rfl⟩

theorem twin_ops {pre post : List (DNode Unit)} : ∀ (ops : List Op) {h c : St}, Twin pre post h c →
    (runOps ops h).1.1.S = (runOps ops c).1.1.S ∧ (runOps ops h).1.1.tree = (runOps ops c).1.1.tree ∧ (runOps ops h).2 = (runOps ops c).2 ∧
      plain (runOps ops h).1.2 = (plain (runOps ops c).1.2).map fun s => (s.1, pre ++ s.2 ++ post)
  | [], _, _, t => ⟨t.S, t.tree, rfl, rfl⟩
  | o :: ops, h, c, t => by
    obtain ⟨h1, h2, h3⟩ := twin_op t o
    simp only [runOps, h2]
    split
    · obtain ⟨g0, g1, g2, g3⟩ := twin_ops ops h3
      simp only [plain, List.map_map] at g3
      simp only [plain, List.map_cons, h1, twin_dom h3, List.map_map]
      exact ⟨g0, g1, g2, congrArg _ g3⟩
    · exact ⟨h3.S, h3.tree, rfl, rfl⟩

/-- **A hydrated component behaves as a mounted one** (conformance.profile.hydration): if the target contains the nodes that the
    server renders for the component with the same props, between any other nodes, then `hydrate` succeeds, and for all
    operations each step has the side effects of the step of the mounted component, in the same order, and shows the same DOM
    between the other nodes, but for comments; the signals and the effects are the same too. `document.head` contains the
    contents of the `<svelte:head>` elements that the server renders. -/
theorem hydrate_runs (M : Markers) (p : App) (pre post : List (DNode Unit)) (hpre : ∀ n ∈ pre, n ≠ .comment (M.opening .root))
    (ops : List Op) (hs : List (List (DNode Unit)) := []) : ∃ r, runHydrate M p (pre ++ bodyNodes M p ++ post) ops (headPieces M p ++ hs) = some r ∧ r.1.1.S = (runClient p ops).1.1.S ∧
      r.1.1.tree = (runClient p ops).1.1.tree ∧ r.2 = (runClient p ops).2 ∧
      plain r.1.2 = (plain (runClient p ops).1.2).map fun s => (s.1, stripList pre ++ s.2 ++ stripList post) := by
  obtain ⟨C, h1, -⟩ := hyd_ok M p.tm [] [] .empty
  have h1 := h1 (.comment M.close :: post) hs
  simp only [curOf] at h1
  have hh : hydrateApp M p (pre ++ bodyNodes M p ++ post) (headPieces M p ++ hs) =
      some (⟨(mountApp p).1.S, (mountApp p).1.tree, C, pre ++ [.comment (M.opening .root)], .comment M.close :: post⟩, (mountApp p).2) := by
    unfold hydrateApp bodyNodes headPieces outNodes rootOut
    simp only [List.append_assoc, List.cons_append, List.nil_append, live_comment, head_comment, liveL_append, headL_append,
      liveL, piecesL, liveN, piecesN, List.append_nil, findRoot_ok M pre _ hpre, h1, claimC_cons,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, mountApp]
  have ht : Twin (stripList pre) (stripList post)
      ⟨(mountApp p).1.S, (mountApp p).1.tree, C, pre ++ [.comment (M.opening .root)], .comment M.close :: post⟩ (mountApp p).1 :=
    ⟨rfl, rfl, by simp [stripList_append, stripList, stripNode], by simp [stripList, stripNode], rfl, rfl⟩
  obtain ⟨g0, g1, g2, g3⟩ := twin_ops ops ht
  refine ⟨((_, ((mountApp p).2, _) :: _), _), by unfold runHydrate; rw [hh]; rfl, g0, g1, g2, ?_⟩
  simp only [plain, List.map_map] at g3
  simp only [runClient, plain, List.map_cons, twin_dom ht, List.map_map]
  exact congrArg _ g3

/-- What the HTML parser has to make of the two strings of `render`, as `ReadBack` of package 00-front-19: the body has the nodes that
    hydration expects, and the head has the contents of the `<svelte:head>` elements. The command checks it. -/
def ReadBack (M : Markers) (p : AppX) : Prop :=
  parseHtml (render M p.lower) = bodyNodes M p.lower ∧
    splitHeads (M.opening .head) (parseHtml (renderHead M p.lower)) = headPieces M p.lower

instance (M : Markers) (p : AppX) : Decidable (ReadBack M p) := inferInstanceAs (Decidable (_ ∧ _))

/-- `hydrate` with the nodes of `body` in the target and those of `head` in `document.head` (sec-render, sec-hydrate). -/
def hydrateOn (M : Markers) (p : AppX) (body head : Str) (ops : List Op) : Option ((St × Trace) × Bool) :=
  runHydrate M p.lower (parseHtml body) ops (splitHeads (M.opening .head) (parseHtml head))

/-- **`hydrate` on a target that contains the HTML of `render`** (conformance.profile.hydration), for every component whose
    server output the HTML parser reads back (sec-ssr-hydration-conventions). -/
theorem hydrate_html (M : Markers) (p : AppX) (h : ReadBack M p) (ops : List Op) :
    ∃ r, hydrateOn M p (render M p.lower) (renderHead M p.lower) ops = some r ∧ r.1.1.S = (runClient p.lower ops).1.1.S ∧
      r.1.1.tree = (runClient p.lower ops).1.1.tree ∧ r.2 = (runClient p.lower ops).2 ∧ plain r.1.2 = plain (runClient p.lower ops).1.2 := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := hydrate_runs M p.lower [] [] (fun _ h => by cases h) ops
  refine ⟨r, ?_, h2, h3, h4, h5.trans ?_⟩
  · unfold hydrateOn; rw [h.1, h.2]; simpa using h1
  · simp [stripList]

/-- **Any component after hydration** (conformance.profile.hydration): in every state that a component reaches after `hydrate` on
    the HTML of `render` with the same props, a flush that ends leaves it settled: the DOM and the effects are those for the
    current values, and no effect has read something that changed since. -/
theorem hydrate_settled (M : Markers) (p : AppX) (h : ReadBack M p) (ops : List Op) :
    ∃ r, hydrateOn M p (render M p.lower) (renderHead M p.lower) ops = some r ∧ Reached p.lower ⟨r.1.1.S, r.1.1.tree, [], [], []⟩ ∧
      ∀ n, r.1.1.tree = some n → ∀ k, (flush k k ⟨r.1.1.S, n⟩).2 = true →
        Settled p.lower.tm (flush k k ⟨r.1.1.S, n⟩).1.1.S (flush k k ⟨r.1.1.S, n⟩).1.1.t := by
  obtain ⟨r, h1, h2, h3, _⟩ := hydrate_html M p h ops
  have hc : ∀ (os : List Op) (s : St), s.cms = [] ∧ s.before = [] ∧ s.after = [] →
      (runOps os s).1.1.cms = [] ∧ (runOps os s).1.1.before = [] ∧ (runOps os s).1.1.after = [] := by
    intro os
    induction os with
    | nil => exact fun _ h => h
    | cons o os ih =>
      intro s hs
      have ho : (opRun o s).1.1.cms = [] ∧ (opRun o s).1.1.before = [] ∧ (opRun o s).1.1.after = [] := by
        unfold opRun; split <;> split <;> exact hs
      simp only [runOps]
      split
      · exact ih _ ho
      · exact ho
  have hr : Reached p.lower ⟨r.1.1.S, r.1.1.tree, [], [], []⟩ := by
    refine ⟨ops, ?_⟩
    obtain ⟨a, b, c⟩ := hc ops (mountApp p.lower).1 ⟨rfl, rfl, rfl⟩
    rw [h2, h3]
    have : (runClient p.lower ops).1.1 = (runOps ops (mountApp p.lower).1).1.1 := rfl
    rw [this]
    generalize (runOps ops (mountApp p.lower).1).1.1 = s at a b c
    obtain ⟨S, tree, cms, before, after⟩ := s
    dsimp only at a b c
    subst a b c
    rfl
  exact ⟨r, h1, hr, fun n hn k he => client_settled hr hn k he⟩

/-! ## The HTML of the server -/

theorem srvKeys_dom {f : Nat → Sto → Sto × List (DNode Unit)} {g : Nat → Sto → Made Nd}
    (hf : ∀ k S, stripList (showL (f k S).2) = trimL (g k S).n.dom ∧ (f k S).1 = (g k S).S) :
    ∀ (ks : List Nat) (S : Sto), (srvKeys f ks S).2.flatMap (fun ns => stripList (showL ns)) = trimL (domL (mkKeys g ks S).n)
  | [], S => rfl
  | k :: ks, S => by
    obtain ⟨h1, h2⟩ := hf k S
    have g1 := srvKeys_dom hf ks (g k S).S
    simp only [srvKeys, mkKeys, List.flatMap_cons, h1, h2, g1, domL, trimL_append, dom_map (same_mark _ _ _)]

theorem as_mark {m : Mk} (h : Same m) (as : List Rec) : (as.map m.r).map (fun r => (r.name, r.v.v)) = as.map fun r => (r.name, r.v.v) := by
  rw [List.map_map]; exact List.map_congr_left fun r _ => by simp only [Function.comp, (h r).1, (h r).2.1]

mutual
/-- The server renders the DOM that `mount` creates, but for comments and empty texts, for every component (`showL`: with the nodes of
    the `{@html}` tags). -/
theorem srv_dom (M : Markers) : ∀ (t : Tm) (L : Path) (env : Env) (S : Sto), stripList (showL (srv M t L env S).2) = trimL (inst t L env S).n.dom
  | .text e, L, env, S => by
    have hn : (newRec "" (e.close env) S).2.e = e.close env := rfl
    simp only [srv, inst, Nd.dom, srvLeaf_dom, hn]
  | .el tag as click kids, L, env, S => by
    simp only [srv, inst, Nd.dom, showL, showN, List.append_nil, stripList, stripNode, inTag_dom, trimL, trimN, srvL_dom M kids, srvAs, as_mark (same_mark _ _ _)]
  | .ifb c a b, L, env, S => by
    simp only [srv, inst]
    split
    · simp [blk1, showL, showN, showL_append, Nd.dom, domL, stripList, stripNode, stripList_append, srvL_dom M a]
    · simp [blk1, showL, showN, showL_append, Nd.dom, domL, stripList, stripNode, stripList_append, srvL_dom M b]
  | .each keyed c body, L, env, S => by
    have := srvKeys_dom
      (f := fun k S' => srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
        (putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S').1)
      (g := fun k S' =>
        let p := putVar ((Blk.each keyed body).var L (c.close env) k) (newRec "" (c.close env) S).2.v k S'
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) p.1
        ⟨r.S, r.evs, .item k S'.now true false r.n, p.2 ++ r.ws⟩)
      (fun k S' => ⟨by simp only [Nd.dom, ite_true]; exact srvL_dom M body _ _ _ _, (hyd_okL M body _ _ _ _).choose_spec.2⟩)
      (keysOf keyed (newRec "" (c.close env) S).2.v.v) (newRec "" (c.close env) S).1
    simp [srv, inst, rootOut, showL, showN, showL_append, Nd.dom, stripList, stripNode, stripList_append, strip_items, this]
  | .comp props script body, L, env, S => by
    simp [srv, inst, blk1, showL, showN, showL_append, Nd.dom, stripList, stripNode, stripList_append, srvL_dom M body]

theorem srvL_dom (M : Markers) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (S : Sto),
    stripList (showL (srvL M ts L i env S).2) = trimL (domL (instL ts L i env S).n)
  | [], _, _, _, _ => rfl
  | t :: ts, L, i, env, S => by
    have h2 := (hyd_ok M t (L ++ [i]) env S).choose_spec.2
    simp only [srvL, instL, domL, showL_append, stripList_append, trimL_append, srv_dom M t, h2, srvL_dom M ts, dom_map (same_mark _ _ _)]
end

/-- **The HTML of a component** (conformance.profile.hydration), if the server output is made of what the serialization can express
    (`wfList`; then it has no `{@html}` tag and no special element): the HTML parser makes of the text of `render` the nodes of the
    server output, and without comments they are the DOM after `mount` with the same props, without empty texts. -/
theorem server_html (M : Markers) (p : App) (h : wfList .html (outNodes M p) = true) : parseHtml (render M p) = bodyNodes M p ∧
    stripList (bodyNodes M p) = trimL (stripList (mountApp p).1.dom) := by
  have hb : bodyNodes M p = outNodes M p := (wf_liveL .html true _ h).1
  constructor
  · rw [render, show liveL false (outNodes M p) = outNodes M p from (wf_liveL .html false _ h).1, hb]
    exact parse_serialize _ h
  · rw [strip_dom, hb, ← wf_showL .html _ h]
    simp only [outNodes, rootOut, showL, showN, showL_append, stripList, stripNode, List.cons_append, List.nil_append, stripList_append,
      List.append_nil, srv_dom, mountApp, St.shown]

end SvelteSSR.Pkg00Front22
