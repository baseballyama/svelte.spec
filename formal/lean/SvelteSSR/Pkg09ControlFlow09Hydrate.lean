/-
  Annex D.7 (SvelteSSR), work package 09-control-flow-09: the start of an await block during
  hydration (await.hydrate.pending). The machine is `SvelteRender.Pkg09ControlFlow09`; the server
  output, the markers and the claims are those of SvelteSSR.

  `hydrate_pending`: if the expression gives a thenable that does not settle in `then`, the server
  renders the pending fragment, the block selects it in its first run, and hydration adopts the
  server nodes of the block without creating any. `hydrate_continues`: from there on it does what a
  block does that `mount` created.
-/
import SvelteRender.Pkg09ControlFlow09Place
import SvelteSSR.HydrateProofs

namespace SvelteSSR.Pkg09ControlFlow09

open SvelteCore SvelteRender SvelteSSR
open SvelteRender.Pkg09ControlFlow09

set_option autoImplicit false

variable {V : Type}

/-- **await.hydrate.pending**, the machine: when the value of the expression is a thenable that calls
    no callback while `then` is called, the block starts with its pending fragment: `hydrate` returns
    with the pending content in the slot, and no task waits. `ps` are the promises that have settled
    already: they do not matter, their reactions come later. -/
theorem start_pending (S : Sys V) (ps : List (Nat × SvelteRender.Pkg09ControlFlow09.Outcome V)) (sc site : Scope V) {v : V}
    {c : List (Inst V)} (ho : isOn S.C sc S.frames = true)
    (hs : siteScope S.C sc S.frames = .ok site) (hv : S.C.eval site S.B.e = .ok v)
    (ht : isThenable S.C S.T v = .ok true) (ha : S.T.acts v = [])
    (hm : mount S.P S.C 0 S.fuel [0] site S.B.pend = .ok c) :
    let s := start S true ps sc
    s.slot = some ⟨0, .pending, c⟩ ∧ s.current 0 = true ∧ s.hasCallbacks 0 = true ∧ s.settled = [] ∧
      (∀ r, .check r ∉ s.jobs) ∧ s.log = [.ran 0 v, .callThen 0 v, .enter 0 0] := by
  intro s
  have hb : ∀ x : SvelteRender.Pkg09ControlFlow09.St V, x.sc = sc → x.slot = none → x.gen = 0 → build S x .pending = .ok c := by
    intro x h1 h2 h3
    unfold build
    simp only [h1, h2, h3, hs, clauseScope, pure, Except.pure, ok_bind, Block.body]
    exact hm
  have hrun : ∀ x : SvelteRender.Pkg09ControlFlow09.St V, x.sc = sc → x.slot = none → x.gen = 0 → x.exn = none → x.next = 0 →
      x.status = .live → x.log = [] → x.jobs = [] → x.settled = [] →
      ∃ x' : SvelteRender.Pkg09ControlFlow09.St V, runBlock S true x = x' ∧ x'.exn = none ∧ x'.slot = some ⟨0, .pending, c⟩ ∧
        x'.current 0 = true ∧ x'.settled = [] ∧ (∀ r, .check r ∉ x'.jobs) ∧
        x'.log = [.ran 0 v, .callThen 0 v, .enter 0 0] := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨_, rfl, ?_⟩
    unfold runBlock
    simp only [h1, hs, ok_bind, hv, ht]
    unfold runThenable
    simp only [ha, runActs, h4, h5, h7, St.live, h6, Option.isSome_none, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    have hsel : ∀ y : SvelteRender.Pkg09ControlFlow09.St V, y.sc = sc → y.slot = none → y.gen = 0 →
        y.status = .live → y.settled = [] → y.latest = some 0 →
        doCheck S 0 y = { y with
          slot := some ⟨0, .pending, c⟩, gen := y.gen + 1, log := y.log ++ [.enter 0 0] } := by
      intro y g1 g2 g3 g4 g5 g6
      unfold doCheck
      simp only [St.current, St.live, g4, g5, g6, beq_self_eq_true, Bool.and_self, List.contains_nil,
        Bool.not_false, ↓reduceIte]
      unfold select
      rw [hb y g1 g2 g3]
      simp [showsBranch, g2, g4, g5, g6, AwaitState.branch]
    unfold register
    split
    · rw [hsel] <;> first | rfl | assumption | exact ⟨rfl, rfl, rfl, h9, by simp [h8], rfl⟩
    · split <;> rw [hsel] <;>
        first | rfl | assumption | exact ⟨rfl, rfl, rfl, h9, by simp [h8], rfl⟩
  obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := hrun
    { init sc with proms := ps, status := .live, slot := none, latest := none }
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have he : s = x' := by
    show start S true ps sc = x'
    unfold start
    rw [ite_eq_left ho]
    unfold create
    dsimp only
    rw [show runBlock S true _ = x' from h1, h2]
    exact finish_id h2
  rw [he]
  exact ⟨h3, h4, by rw [hasCallbacks_iff, h7]; simp [calls], h5, h6, h7⟩

/-- **await.hydrate.pending**: the server and the hydrating client evaluate the component with the
    same operations (`Sv.srv`, for which a thenable is pending, await.server.pending). If the
    expression of the block gives a thenable that calls no callback while `then` is called, then
    - the block starts with its pending fragment (`start_pending`);
    - the server output of the block is that fragment, between the markers of the pending branch;
    - hydration of the block from the server nodes, followed by `rest`, succeeds and every action
      adopts a node: nothing is created, removed or replaced; without the markers the adopted
      nodes are the DOM that the pending fragment denotes.
    The remaining hypotheses are those of `ssr_hydrate`: an admissible program, a pending fragment
    in which no boundary has failed, and no empty text next to a text. -/
theorem hydrate_pending (S : Sys V) (Sv : SCtx V) (hC : S.C = Sv.srv) (hL : Sv.Lawful)
    (hP : progAdm S.P) (M : Markers) (hM : M.OK) (ps : List (Nat × SvelteRender.Pkg09ControlFlow09.Outcome V))
    (sc site : Scope V) {v : V} {c : List (Inst V)} (ho : isOn S.C sc S.frames = true)
    (hs : siteScope S.C sc S.frames = .ok site) (hv : S.C.eval site S.B.e = .ok v)
    (ht : isThenable S.C S.T v = .ok true) (hsv : Sv.isThenable v = true) (ha : S.T.acts v = [])
    (hm : mount S.P S.C 0 S.fuel [0] site S.B.pend = .ok c)
    (hadm : tadmList S.B.pend = true) (hh : Inst.healthyL c = true) (hsep : Inst.tsepL M c = true)
    (rest : List (DNode (Lis V))) :
    (start S true ps sc).slot = some ⟨0, .pending, c⟩ ∧
      clauseDoc S sc .pending = .ok (Inst.viewL c) ∧
      ∃ out, sNode S.P Sv M (sRender S.P Sv M (S.fuel - 1)) site S.B.node = .ok out ∧
        out = blk1 M .await0 (srvOfL M c) ∧
        ∃ nodes log, claimNode M (.await 0 c) (dStripL out ++ rest) = .ok (nodes, rest, log) ∧
          log.all HAction.adopting = true ∧ stripList nodes = dStripL (domOfL (Inst.viewL c)) := by
  refine ⟨(start_pending S ps sc site ho hs hv ht ha hm).1, ?_, _, ?_, rfl, ?_⟩
  · have h := mount_view S.P S.C 0 S.fuel [0] site S.B.pend
    rw [hm] at h
    unfold clauseDoc
    simp only [hs, clauseScope, pure, Except.pure, ok_bind, Block.body]
    exact h.symm
  · rw [hC] at hm hv
    have h := sRender_mount (L := Lis V) S.P Sv hL hP M 0 S.fuel [0] site S.B.pend c hm hadm hh
    cases hf : S.fuel with
    | zero => rw [hf] at hm; cases hm
    | succ n =>
      rw [hf] at h
      simp only [sRender] at h
      obtain ⟨s, h1, h2⟩ := E.bind_ok h
      have hst : Sv.srv.awaitState v = .ok .pending := by simp [SCtx.srv, hsv]; rfl
      simp only [Block.node, sNode, hv, ok_bind, hst, h1, Nat.add_sub_cancel, h2]
      rfl
  · have he : Inst.eokL c = true := mount_eok S.P S.C 0 S.fuel [0] site S.B.pend c hm
    obtain ⟨nodes, log, h1, h2, h3⟩ := claimNode_srv M hM (.await 0 c) rest
      (by simpa [Inst.eok] using he) (by simpa [Inst.tsep] using hsep) (by intro h; cases h)
    exact ⟨nodes, log, h1, h3, h2⟩

/-- **await.hydrate.pending**, "then continue as on the client": in the situation of
    `hydrate_pending`, every schedule after hydration gives the state that it gives after `mount`
    and a flush. -/
theorem hydrate_continues (S : Sys V) (ps : List (Nat × SvelteRender.Pkg09ControlFlow09.Outcome V)) (sc site : Scope V) {v : V}
    {c : List (Inst V)} (ho : isOn S.C sc S.frames = true)
    (hs : siteScope S.C sc S.frames = .ok site) (hv : S.C.eval site S.B.e = .ok v)
    (ht : isThenable S.C S.T v = .ok true) (ha : S.T.acts v = [])
    (hm : mount S.P S.C 0 S.fuel [0] site S.B.pend = .ok c)
    (hcl : Clean (start S true ps sc)) (ops : List (Op V)) :
    (start S true ps sc).slot = some ⟨0, .pending, c⟩ ∧
      exec S (start S true ps sc) ops = exec S (start S false ps sc) (.flush :: ops) := by
  refine ⟨(start_pending S ps sc site ho hs hv ht ha hm).1, ?_⟩
  rw [(hydrate_start ps sc ho hcl).1]
  rfl

end SvelteSSR.Pkg09ControlFlow09
