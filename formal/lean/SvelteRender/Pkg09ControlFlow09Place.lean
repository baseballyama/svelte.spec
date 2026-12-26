/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the place of the await block in the
  template. `locate` finds the block and the constructs around it (`locate_plug`); the DOM that the
  machine composes is `render` of the whole template with the state that the block shows
  (`dom_render`); an absent clause of the source is an absent clause of the block (`lower_absent`,
  await.missing-clauses); and clauses without boundaries satisfy `Calm` (`calm_of_plain`).
-/
import SvelteRender.Pkg09ControlFlow09Sync
import SvelteRender.Pkg15Components05Render

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

/-! ## Finding the block -/

mutual
/-- The first await block in a node, with the constructs around it inside the node. -/
def locateN : RNode → Option (List Frame × Block)
  | .await e p tp tb cp cb h => some ([], ⟨e, p, tp, tb, cp, cb, h⟩)
  | .element ns t as cs => (locateL cs).map fun (b, fs, B, a) => (fs ++ [.elem ns t as b a], B)
  | .ifb t c alt => (locateL c).map fun (b, fs, B, a) => (fs ++ [.cond t alt b a], B)
  | .boundary f cs => (locateL cs).map fun (b, fs, B, a) => (fs ++ [.bound f b a], B)
  | _ => none
/-- The first await block in a fragment, with the nodes before and after the node that has it. -/
def locateL : List RNode → Option (List RNode × List Frame × Block × List RNode)
  | [] => none
  | n :: ns => match locateN n with
    | some (fs, B) => some ([], fs, B, ns)
    | none => (locateL ns).map fun (b, fs, B, a) => (n :: b, fs, B, a)
end

/-- The first await block of a template in an element, a first branch of an if block or a boundary,
    and the constructs around it, innermost first. -/
def locate (ns : List RNode) : Option (List Frame × Block) :=
  (locateL ns).map fun (b, fs, B, a) => (fs ++ [.frag b a], B)

/-- Whether a construct is not the root fragment. -/
def Frame.inside : Frame → Bool
  | .frag _ _ => false
  | _ => true

theorem plug_append : ∀ (fs gs : List Frame) (x : List RNode), plug (fs ++ gs) x = plug gs (plug fs x)
  | [], _, _ => rfl
  | f :: fs, gs, x => plug_append fs gs (f.fill x)

theorem mem_inside {fs : List Frame} {g : Frame} (h : ∀ f ∈ fs, f.inside = true) (hg : g.inside = true) :
    ∀ f ∈ fs ++ [g], f.inside = true := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf
  · rw [List.mem_singleton.mp hf]; exact hg

mutual
theorem locateN_plug : ∀ (n : RNode) (fs : List Frame) (B : Block), locateN n = some (fs, B) →
    plug fs [B.node] = [n] ∧ ∀ f ∈ fs, f.inside = true
  | .await e p tp tb cp cb h, fs, B, hl => by
    simp only [locateN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨rfl, by simp⟩
  | .element ns t as cs, fs, B, hl => by
    simp only [locateN, Option.map_eq_some_iff] at hl
    obtain ⟨⟨b, gs, B', a⟩, h1, h2⟩ := hl
    cases h2
    obtain ⟨h3, h4⟩ := locateL_plug cs _ _ _ _ h1
    exact ⟨by rw [plug_append]; simp only [plug, Frame.fill]; rw [h3], mem_inside h4 rfl⟩
  | .ifb t c alt, fs, B, hl => by
    simp only [locateN, Option.map_eq_some_iff] at hl
    obtain ⟨⟨b, gs, B', a⟩, h1, h2⟩ := hl
    cases h2
    obtain ⟨h3, h4⟩ := locateL_plug c _ _ _ _ h1
    exact ⟨by rw [plug_append]; simp only [plug, Frame.fill]; rw [h3], mem_inside h4 rfl⟩
  | .boundary f cs, fs, B, hl => by
    simp only [locateN, Option.map_eq_some_iff] at hl
    obtain ⟨⟨b, gs, B', a⟩, h1, h2⟩ := hl
    cases h2
    obtain ⟨h3, h4⟩ := locateL_plug cs _ _ _ _ h1
    exact ⟨by rw [plug_append]; simp only [plug, Frame.fill]; rw [h3], mem_inside h4 rfl⟩
  | .text _, _, _, hl | .html _, _, _, hl | .dynamic _ _ _ _, _, _, hl | .each _ _ _ _ _ _, _, _, hl
  | .key _ _, _, _, hl | .snippet _ _, _, _, hl | .constTag _ _, _, _, hl | .render _ _ _, _, _, hl
  | .comp _ _ _, _, _, hl => by simp [locateN] at hl
theorem locateL_plug : ∀ (ns : List RNode) (b : List RNode) (fs : List Frame) (B : Block) (a : List RNode),
    locateL ns = some (b, fs, B, a) →
    b ++ plug fs [B.node] ++ a = ns ∧ ∀ f ∈ fs, f.inside = true
  | [], _, _, _, _, hl => by simp [locateL] at hl
  | n :: ns, b, fs, B, a, hl => by
    unfold locateL at hl
    split at hl
    · rename_i gs B' h1
      cases hl
      obtain ⟨h2, h3⟩ := locateN_plug n _ _ h1
      exact ⟨by rw [h2]; rfl, h3⟩
    · simp only [Option.map_eq_some_iff] at hl
      obtain ⟨⟨b', gs, B', a'⟩, h1, h2⟩ := hl
      cases h2
      obtain ⟨h3, h4⟩ := locateL_plug ns _ _ _ _ h1
      exact ⟨by rw [List.cons_append, List.cons_append, h3], h4⟩
end

/-- **`locate` is right**: the constructs that it gives, with the block at its place, are the
    template, and the root fragment is the outermost one. -/
theorem locate_plug {ns : List RNode} {fs : List Frame} {B : Block} (h : locate ns = some (fs, B)) :
    plug fs [B.node] = ns ∧ ∃ inner b a, fs = inner ++ [.frag b a] ∧ ∀ f ∈ inner, f.inside = true := by
  simp only [locate, Option.map_eq_some_iff] at h
  obtain ⟨⟨b, gs, B', a⟩, h1, h2⟩ := h
  cases h2
  obtain ⟨h3, h4⟩ := locateL_plug ns _ _ _ _ h1
  exact ⟨by rw [plug_append]; exact h3, _, b, a, rfl, h4⟩

/-! ## The DOM of the component is `render` of its template -/

/-- A node that declares nothing in its fragment. -/
def Declares : RNode → Bool
  | .constTag _ _ | .snippet _ _ => true
  | _ => false

section
variable {V : Type}

theorem constBinds_skip (C : RCtx V) {x : RNode} (hx : Declares x = false) (a : List RNode) :
    ∀ (b : List RNode) (sc : Scope V), constBinds C sc (b ++ x :: a) = constBinds C sc (b ++ a)
  | [], sc => by cases x <;> first | rfl | simp [Declares] at hx
  | n :: b, sc => by
    cases n with
    | constTag p i =>
      simp only [List.cons_append, constBinds]
      congr 1; funext v; congr 1; funext bs
      exact constBinds_skip C hx a b _
    | _ => exact constBinds_skip C hx a b sc

theorem snippetBinds_skip {x : RNode} (hx : Declares x = false) (a : List RNode) (sc : Scope V) :
    ∀ (b : List RNode), snippetBinds sc (b ++ x :: a) = snippetBinds sc (b ++ a)
  | [] => by cases x <;> first | rfl | simp [Declares] at hx
  | n :: b => by
    cases n with
    | snippet m sid => simp only [List.cons_append, snippetBinds]; rw [snippetBinds_skip hx a sc b]
    | _ => exact snippetBinds_skip hx a sc b

theorem fragScope_skip (C : RCtx V) {x : RNode} (hx : Declares x = false) (b a : List RNode)
    (sc : Scope V) : fragScope C sc (b ++ [x] ++ a) = fragScope C sc (b ++ a) := by
  have h : b ++ [x] ++ a = b ++ x :: a := by simp
  rw [h]
  unfold fragScope
  rw [constBinds_skip C hx a b sc]
  congr 1; funext sc1
  rw [snippetBinds_skip hx a sc1 b]

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem rList_around (P : Prog) (C : RCtx V) (call : Scope V → List RNode → R V (List (Tree V)))
    {s : Scope V} {x : RNode} {b a : List RNode} {ta tx tb : List (Tree V)}
    (h1 : rList P C call s b = .ok ta) (h2 : rNode P C call s x = .ok tx)
    (h3 : rList P C call s a = .ok tb) :
    rList P C call s (b ++ [x] ++ a) = .ok (ta ++ (tx ++ tb)) := by
  have e : b ++ [x] ++ a = b ++ (x :: a) := by simp
  rw [e, Pkg15Components05.rList_append, h1]
  simp only [rList, h2, h3, ok_bind, pure, Except.pure]

variable (S : Sys V)

/-- The DOM of the fragment inside a construct, in `wrap` and in `render`. -/
theorem inner_render {n : Nat} (hf : S.fuel - 1 = n) (sc : Scope V) (f : Frame) (rest : List Frame)
    {x : RNode} (hx : Declares x = false) {d : R V (List (Tree V))} {site : Scope V}
    (hd : ∀ s, siteScope S.C sc (f :: rest) = .ok s → ∀ r, d = .ok r →
      rNode S.P S.C (render S.P S.C n) s x = .ok r)
    (hsite : siteScope S.C sc rest = .ok site) {r : List (Tree V)}
    (h : (do
      let s' ← fragScope S.C site (f.before ++ f.after)
      let a ← rList S.P S.C (render S.P S.C (S.fuel - 1)) s' f.before
      let x ← d
      let b ← rList S.P S.C (render S.P S.C (S.fuel - 1)) s' f.after
      pure (a ++ (x ++ b)) : R V (List (Tree V))) = .ok r) :
    (do
      let s ← fragScope S.C site (f.before ++ [x] ++ f.after)
      rList S.P S.C (render S.P S.C n) s (f.before ++ [x] ++ f.after)) = .ok r := by
  rw [hf] at h
  obtain ⟨s, h1, h⟩ := E.bind_ok h
  obtain ⟨ta, h2, h⟩ := E.bind_ok h
  obtain ⟨tx, h4, h⟩ := E.bind_ok h
  obtain ⟨tb, h3, h⟩ := E.bind_ok h
  cases h
  have hx' := hd s (by
    show (siteScope S.C sc rest >>= fun s => fragScope S.C s (f.before ++ f.after)) = _
    rw [hsite, ok_bind]; exact h1) tx h4
  rw [fragScope_skip S.C hx, h1, ok_bind]
  exact rList_around _ _ _ h2 hx' h3

/-- The composition of the DOM follows the template (sec-instantiatefragment): if a node denotes
    `d` at its place, the constructs around it with that node denote what `wrap` gives. -/
theorem wrap_render {n : Nat} (hn : S.fuel = n + 1) (sc : Scope V) (b a : List RNode) :
    ∀ (fs : List Frame) (x : RNode) (d : R V (List (Tree V))) (t : List (Tree V)),
      (∀ f ∈ fs, f.inside = true) → Declares x = false →
      (∀ site, siteScope S.C sc (fs ++ [.frag b a]) = .ok site → ∀ r, d = .ok r →
        rNode S.P S.C (render S.P S.C n) site x = .ok r) →
      wrap S sc (fs ++ [.frag b a]) d = .ok t →
      render S.P S.C S.fuel sc (plug (fs ++ [.frag b a]) [x]) = .ok t
  | [], x, d, t, _, hx, hd, hw => by
    have h := inner_render S (n := n) (by omega) sc (.frag b a) [] hx (site := sc) hd rfl hw
    rw [hn]
    exact h
  | f :: fs, x, d, t, hin, hx, hd, hw => by
    have hin' : ∀ g ∈ fs, g.inside = true := fun g hg => hin g (List.mem_cons_of_mem _ hg)
    have hfi := hin f (List.mem_cons_self ..)
    have hf : S.fuel - 1 = n := by omega
    cases f with
    | frag b' a' => cases hfi
    | elem ns tg as b' a' =>
      refine wrap_render hn sc b a fs (.element ns tg as (b' ++ [x] ++ a')) _ t hin' rfl ?_ hw
      intro site hsite r hr
      have hsite' : siteScope S.C sc (fs.append [.frag b a]) = .ok site := hsite
      simp only [hsite', ok_bind] at hr
      obtain ⟨at', h1, hr⟩ := E.bind_ok hr
      obtain ⟨kids, h2, hr⟩ := E.bind_ok hr
      cases hr
      have h := inner_render S hf sc (.elem ns tg as b' a') _ hx hd hsite h2
      obtain ⟨s, h3, h4⟩ := E.bind_ok h
      simp only [rNode, h1, ok_bind, show fragScope S.C site (b' ++ [x] ++ a') = .ok s from h3,
        show rList S.P S.C (render S.P S.C n) s (b' ++ [x] ++ a') = .ok kids from h4]
      rfl
    | cond c alt b' a' =>
      refine wrap_render hn sc b a fs (.ifb c (b' ++ [x] ++ a') alt) _ t hin' rfl ?_ hw
      intro site hsite r hr
      have hsite' : siteScope S.C sc (fs.append [.frag b a]) = .ok site := hsite
      simp only [hsite', ok_bind] at hr
      obtain ⟨v, h1, hr⟩ := E.bind_ok hr
      simp only [rNode, h1, ok_bind]
      cases hv : S.C.truthy v with
      | true =>
        rw [hv] at hr
        simp only [↓reduceIte] at hr ⊢
        exact inner_render S hf sc (.cond c alt b' a') _ hx hd hsite hr
      | false =>
        rw [hv, hf] at hr
        simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
        exact hr
    | bound fl b' a' =>
      refine wrap_render hn sc b a fs (.boundary fl (b' ++ [x] ++ a')) _ t hin' rfl ?_ hw
      intro site hsite r hr
      have hsite' : siteScope S.C sc (fs.append [.frag b a]) = .ok site := hsite
      simp only [hsite', ok_bind] at hr
      have h := inner_render S hf sc (.bound fl b' a') _ hx hd hsite hr
      simp only [rNode]
      rw [show (do
        let s ← fragScope S.C site (b' ++ [x] ++ a')
        rList S.P S.C (render S.P S.C n) s (b' ++ [x] ++ a') : R V (List (Tree V))) = .ok r from h]
      rfl

/-- The block as `render` sees it, when the oracle `awaitState` of `render` gives for the value of the
    expression the state that the block shows: the denotation of the clause. -/
theorem node_render {n : Nat} (hn : S.fuel = n + 1) {sc site : Scope V} {v : V} {st : AwaitState V}
    (hs : siteScope S.C sc S.frames = .ok site) (hv : S.C.eval site S.B.e = .ok v)
    (hst : S.C.awaitState v = .ok st) (hc : ∀ e, st = .rejected e → S.B.hasCatch = true) :
    rNode S.P S.C (render S.P S.C n) site S.B.node = clauseDoc S sc st := by
  have hfuel : ∀ s ns, render S.P S.C S.fuel s ns = (do
      let s ← fragScope S.C s ns
      rList S.P S.C (render S.P S.C n) s ns) := by intro s ns; rw [hn]; rfl
  unfold clauseDoc
  rw [hs, ok_bind]
  simp only [Block.node, rNode, hv, hst, ok_bind]
  cases st with
  | pending => simp only [clauseScope, pure, Except.pure, ok_bind, hfuel, Block.body]
  | value w =>
    cases hp : S.B.thenPat with
    | none =>
      simp only [clauseScope, hp, pure, Except.pure, ok_bind, hfuel, Block.body, valBinds, List.map_nil,
        List.nil_append]
    | some p =>
      simp only [clauseScope, hp, pure, Except.pure, hfuel, Block.body]
      cases S.C.bind site p w with
      | ok bs => rfl
      | error e => rfl
  | rejected w =>
    dsimp only
    rw [ite_eq_left (hc w rfl)]
    cases hp : S.B.catchPat with
    | none =>
      simp only [clauseScope, hp, pure, Except.pure, ok_bind, hfuel, Block.body, valBinds, List.map_nil,
        List.nil_append]
    | some p =>
      simp only [clauseScope, hp, pure, Except.pure, hfuel, Block.body]
      cases S.C.bind site p w with
      | ok bs => rfl
      | error e => rfl

/-- **The DOM of the machine is `render` of the template**: when the block shows the clause of `st`
    (`Shows`), the DOM of the component is what `render` gives for the whole template `ns`, with an
    oracle that says `st` for the value of the expression. -/
theorem dom_render {n : Nat} (hn : S.fuel = n + 1) {ns : List RNode}
    (hl : locate ns = some (S.frames, S.B)) {s : St V} {r : Nat} {v : V} {st : AwaitState V}
    {d t : List (Tree V)} (h : Shows S s r st d) (hd : clauseDoc S s.sc st = .ok d)
    (hv : input S s.sc = .ok v) (hst : S.C.awaitState v = .ok st)
    (hc : ∀ e, st = .rejected e → S.B.hasCatch = true) (ht : dom S s = .ok t) :
    render S.P S.C S.fuel s.sc ns = .ok t := by
  obtain ⟨hp, inner, b, a, hfs, hin⟩ := locate_plug hl
  rw [h.dom, hfs] at ht
  rw [← hp, hfs]
  refine wrap_render S hn s.sc b a inner S.B.node (pure d) t hin rfl ?_ ht
  intro site hsite r' hr
  rw [← hfs] at hsite
  unfold input at hv
  rw [hsite, ok_bind] at hv
  rw [node_render S hn hsite hv hst hc, hd]
  cases hr; rfl

/-! ## Clauses without boundaries -/

mutual
/-- A node without boundaries, components, render tags and each blocks. -/
def plain : RNode → Bool
  | .element _ _ _ cs | .dynamic _ _ _ cs => plainL cs
  | .ifb _ c a => plainL c && plainL a
  | .key _ b => plainL b
  | .await _ p _ t _ c _ => plainL p && plainL t && plainL c
  | .each _ _ _ _ _ _ | .render _ _ _ | .comp _ _ _ | .boundary _ _ => false
  | _ => true
/-- `plain` for a fragment. -/
def plainL : List RNode → Bool
  | [] => true
  | n :: ns => plain n && plainL ns
end

mutual
theorem plain_healthy (P : Prog) : ∀ (x : Inst V) (n : RNode), WF P n x → plain n = true →
    Inst.healthy x = true
  | .text _ _, _, _, _ => rfl
  | .raw _ _ _, _, _, _ => rfl
  | .none, _, _, _ => rfl
  | .elem _ _ _ _ cs, n, h, hp => by
    cases h with
    | element h => exact plainL_healthy P cs _ h (by simpa [plain] using hp)
  | .ifb _ c, n, h, hp => by
    cases h with
    | ifT h => exact plainL_healthy P c _ h (by simp only [plain, Bool.and_eq_true] at hp; exact hp.1)
    | ifF h => exact plainL_healthy P c _ h (by simp only [plain, Bool.and_eq_true] at hp; exact hp.2)
  | .each _ _ _, n, h, hp => by cases h <;> simp [plain] at hp
  | .item _ c, n, h, hp => by cases h
  | .key _ c, n, h, hp => by
    cases h with
    | key h => exact plainL_healthy P c _ h (by simpa [plain] using hp)
  | .await _ c, n, h, hp => by
    simp only [Inst.healthy]
    cases h with
    | await0 h => exact plainL_healthy P c _ h (by simp only [plain, Bool.and_eq_true] at hp; exact hp.1.1)
    | await1 h => exact plainL_healthy P c _ h (by simp only [plain, Bool.and_eq_true] at hp; exact hp.1.2)
    | await2 h => exact plainL_healthy P c _ h (by simp only [plain, Bool.and_eq_true] at hp; exact hp.2)
  | .call _ c, n, h, hp => by cases h; simp [plain] at hp
  | .comp c, n, h, hp => by cases h; simp [plain] at hp
  | .dyn _ c, n, h, hp => by
    cases h with
    | dynNone => rfl
    | dynSome h =>
      simp only [Inst.healthy, Inst.healthyL, Bool.and_true]
      exact plainL_healthy P _ _ h (by simpa [plain] using hp)
  | .boundary _ c, n, h, hp => by cases h <;> simp [plain] at hp
theorem plainL_healthy (P : Prog) : ∀ (xs : List (Inst V)) (ns : List RNode), WFs P ns xs →
    plainL ns = true → Inst.healthyL xs = true
  | [], _, _, _ => rfl
  | x :: xs, _, .cons h1 h2, hp => by
    simp only [plainL, Bool.and_eq_true] at hp
    simp only [Inst.healthyL, Bool.and_eq_true]
    exact ⟨plain_healthy P x _ h1 hp.1, plainL_healthy P xs _ h2 hp.2⟩
end

/-- **`Calm` holds for clauses without boundaries, components, render tags and each
    blocks**: `svelte-model
    await-block` checks `plainL` for the clauses of every program that it runs. -/
theorem calm_of_plain (h : ∀ st : AwaitState V, plainL (S.B.body st) = true) : Calm S :=
  ⟨fun st _ _ _ c hm => plainL_healthy S.P c _ (mount_wf _ _ _ _ _ _ _ _ hm) (h st),
    fun st _ _ _ _ c hw _ hu => plainL_healthy S.P c _ (update_wf _ _ _ _ _ _ _ _ _ hw hu) (h st)⟩

end

/-! ## await.missing-clauses: the clauses of the source -/

/-- **await.missing-clauses**: lowering an await block of the source gives a block whose clauses are
    those of the source: a clause that the source does not have is an empty fragment without a
    pattern (`Absent`), and `hasCatch` is whether it has a catch clause. -/
theorem lower_absent (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (f : Unify.FCtx) (ns : Ns) (b : AwaitBlock) (s s' : Lower.LState) (r : List RNode)
    (h : (Unify.lowerNodeU comps rc (n + 1) f ns (.awaitBlock b)).run s = .ok (r, s')) :
    ∃ B : Block, r = [B.node] ∧ B.e = b.expression ∧ (b.pending = none → B.pend = []) ∧
      (b.thenClause = none → B.thenBody = [] ∧ B.thenPat = none) ∧
      (b.catchClause = none → B.catchBody = [] ∧ B.catchPat = none) ∧
      B.hasCatch = b.catchClause.isSome := by
  unfold Unify.lowerNodeU at h
  cases hp : b.pending <;> cases ht : b.thenClause <;> cases hk : b.catchClause <;>
    simp only [hp, ht, hk, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at h
  all_goals
    repeat' split at h
    all_goals first
      | cases h; done
      | (cases h
         exact ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, by simp, by simp, by simp, rfl⟩)

end SvelteRender.Pkg09ControlFlow09
