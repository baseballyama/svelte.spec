/-
  Annex D.9 (SvelteAsync), work package 08-async-12: examples. The hypotheses of the theorems of `Pkg08Async12Thm.lean` hold
  in reachable states of the component `{#if await s0}<b title={await s0}></b>{/if}{#await s0}{:then v}{v}{/await}`.
-/
import SvelteAsync.Pkg08Async12Thm
import SvelteAsync.Pkg08Async03Examples

namespace SvelteAsync.Pkg08Async12.Examples

open SvelteReactivity (Sig)
open SvelteAsync.Full.Pkg08Async03.Examples (g0)

/-- `await s0`. -/
def aw : Prg Int := .read (.sig (.src 0)) (fun v => .awt v .pure)

/-- The component; `s0` is 1 at first, and every number is a thenable. -/
def app : App Int where
  g := g0
  init := fun _ => 1
  truthy := fun v => decide (v ≠ 0)
  items := fun _ => []
  imm := fun _ => false
  tmpl := .seq (.ifb (.asy [] aw) (.el "b" [(.attr "title" 0, .asy [] aw)] .nil) .nil)
    (.awb [] aw .nil (.text (.sync (.read (.loc 0) .pure))) .nil)

/-- The places of the condition, of the attribute and of the operand of the await block. -/
def pc : Path Int := [.at 0, .l]
def pa : Path Int := [.at 0, .tt, .l]
def pw : Path Int := [.at 0, .r]

/-- After the mount, the condition and the operand are pending. -/
def m : St Int := init app
/-- The condition is 7, so the branch exists, and the attribute is pending. -/
def c1 : St Int := step app m (.settle (⟨1, pc⟩, 0) (.ok 7))
/-- The attribute is 8: the component shows. -/
def s1 : St Int := step app c1 (.settle (⟨2, pa⟩, 0) (.ok 8))
/-- `s0 = 2`: a batch waits for the condition. -/
def u1 : St Int := step app s1 (.update 1 [(0, 2)])
/-- All promises of the batch have settled, but not the operand of the await block. -/
def u2 : St Int := exec app u1 [.settle (⟨4, pc⟩, 0) (.ok 9), .settle (⟨6, pa⟩, 0) (.err 3)]

theorem m_reach : Reach app m := .init
theorem c1_reach : Reach app c1 := .step _ m_reach
theorem s1_reach : Reach app s1 := .step _ c1_reach
theorem u1_reach : Reach app u1 := .step _ s1_reach

/-! ## The mount -/

-- the component does not show before the condition and the attribute have settled (async.initial.root-waits)
example : dom app m = none := by decide
example : dom app c1 = none := by decide
example : dom app s1 = some [.use .ifTest pc 7, .open_ "b", .use (.attr "title" 0) pa 8, .close, .promise pw (.wait 1)] := by
  decide

/-- The element is a node that shows (`position_shown`, `no_hole`). -/
theorem el_seen : Seen app s1 (.el "b" [(.attr "title" 0, .asy [] aw)] .nil) ((Ctx.root.push .l).push .tt) :=
  .step rfl .seqL (.step rfl (.ifT (v := 7) (by decide) (by decide)) .here)

example : ∃ o, Gives app s1 ((Ctx.root.push .l).push .tt) 0 (.attr "title" 0) (.asy [] aw) o ∧
    entE (world app s1) (states app s1.recs) ((Ctx.root.push .l).push .tt) 0 (.attr "title" 0) (.asy [] aw) = some o ∧
      tokOf (.attr "title" 0) pa (some o) ∈
        [.use .ifTest pc 7, .open_ "b", .use (.attr "title" 0) pa 8, .close, .promise pw (.wait 1)] :=
  position_shown s1_reach (by decide) el_seen (n := 0) rfl

/-- The await block shows (`position_await`), and its operand awaits something that has not settled (`await_current`). -/
example : Seen app s1 (.awb [] aw .nil (.text (.sync (.read (.loc 0) .pure))) .nil) (Ctx.root.push .r) :=
  .step rfl .seqR .here
example : s1.bs = [] := by decide
example : ∃ r ∈ s1.recs, (r.res app).st = .wait 1 := by
  have h : (s1.recs.any fun r => decide ((r.res app).st = .wait 1)) = true := by decide
  simpa using h

/-! ## An update -/

/-- The batch of the update is open (`update_waits`, `position_evaluated` for a view), and the DOM is what it was, but for the
  await block (`dom_waits`, async.expr.await-block-latest). -/
example : ∃ b, b ∈ u1.bs := by
  have : u1.bs.length = 1 := by decide
  cases h : u1.bs with
  | nil => rw [h] at this; cases this
  | cons b _ => exact ⟨b, List.mem_cons_self⟩
example : m.clock ≤ 1 ∧ s1.clock ≤ 1 := by decide
example : dom app u1 = some [.use .ifTest pc 7, .open_ "b", .use (.attr "title" 0) pa 8, .close, .other pw (.wait 2)] := by
  decide
set_option maxHeartbeats 2000000 in
/-- The update is committed as a whole; the rejection of the attribute shows. -/
example : dom app u2 = some [.use .ifTest pc 9, .open_ "b", .thrown (.attr "title" 0) pa 3, .close, .promise pw (.wait 2)] := by
  decide

set_option maxHeartbeats 2000000 in
/-- The outcome of the outdated evaluation of the operand is ignored (`obsolete_ignored`). -/
example : ∀ r ∈ held u2 ++ u2.aw, waits app (⟨1, pw⟩, 0) r = false := by decide

/-! ## The end -/

/-- `{#await await s0}{:then v}{v}{/await}{await s0}` -/
def app2 : App Int := { app with
  tmpl := .seq (.awb [] aw .nil (.text (.sync (.read (.loc 0) .pure))) .nil) (.text (.asy [] aw)) }

/-- All promises have settled. -/
def e2 : St Int := exec app2 (init app2) [.settle (⟨1, [.at 0, .r]⟩, 0) (.ok 4), .settle (⟨1, [.at 0, .l]⟩, 0) (.ok 5)]

/-- No promise is pending (`nothing_left`): every run has finished. -/
example : ∀ x, pendingC app2 e2 x = false := by
  have h : ((held e2 ++ e2.aw).all fun r => !waits app2 r.cid r) = true := by decide
  intro x
  simp only [pendingC, Bool.and_eq_false_iff, List.any_eq_false]
  refine .inr (fun r hr hw => ?_)
  have h1 := List.all_eq_true.1 h r hr
  rw [(waits_spec hw).1, hw] at h1
  cases h1
example : dom app2 e2 = some [.promise [.at 0, .l] (.done (.ok 5)), .use .text [.at 0, .aw1, .l] 5, .use .text [.at 0, .r] 4] := by
  decide

/-- A call in the log (`calls_selected`), a write of a source (`update_written`). -/
example : (u1.log.any fun e => match e with | .call _ v => decide (v = 2) | _ => false) = true := by decide
example : (0, (2 : Int)) ∈ SvelteAsync.dedup [(0, (2 : Int))] := by decide

end SvelteAsync.Pkg08Async12.Examples
