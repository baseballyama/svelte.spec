/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: the hypotheses of the theorems of the package
  are satisfiable (evaluated at build time).
-/
import SvelteSSR.Pkg18SsrHydration04Server
import SvelteSSR.Pkg18SsrHydration04Tear
import SvelteSSR.Exe

namespace SvelteSSR.Pkg18SsrHydration04.Ex

/-- A page with a listener of another component and an empty target, the node 0. -/
def page : St := { ({ cells := fun _ => "a" } : St).target "div" with lis := [(0, .window, "click", "other")], nextE := 1, conts := [(0, 0)] }

theorem page_good : Good page :=
  ⟨by simp [page, St.target], by simp [page], by simp [page, St.target], by simp [page, St.target],
    by simp [page, St.target], by simp [page, St.target], by simp [page, St.target]⟩

/-- A component with a listener, a callback, a text effect, an intro and a block, and `x` in it. -/
def app (x : List Tm) : List Tm :=
  [.on .window "click" "h", .eff "e", .el "p" none [.text (.cell "a")],
    .block 1 ([.el "b" (some true) [.text (.lit "t")]] ++ x)]

/-- Its server output, with `extra` before the end marker and other nodes around it. -/
def target (extra : List HT) : St :=
  loadL 0 ([.el "header" [], .start 0] ++ serveL page.cells (app []) ++ extra ++ [.stop, .el "nav" []]) page

theorem target_good (extra : List HT) : Good (target extra) := (loadL_good _ 0 page page_good (by decide)).1

/-- The structure `Output` without and with a trailing element, for any `x` without server output. -/
def output : Output 0 (app []) [] (target []) where
  pre := [.el 1 "header" []]
  start := 2
  content := [.el 3 "p" [.text 4 "a"], .start 5 1, .el 6 "b" [.text 7 "t"], .stop 8]
  stop := 9
  post := [.el 10 "nav" []]
  lays := by repeat' constructor
  kids := rfl
  none_before := rfl
  takes := takesL_sep _ _ _ false (serve_srv page.cells (app []) _ rfl) (by decide) (by simp [startsT])

def outputDel (x : List Tm) (h : serveL page.cells x = []) (hs : sepL (app x) false = true) :
    Output 0 (app x) [.el 9 "del" []] (target [.el "del" []]) where
  pre := [.el 1 "header" []]
  start := 2
  content := [.el 3 "p" [.text 4 "a"], .start 5 1, .el 6 "b" [.text 7 "t"], .stop 8]
  stop := 10
  post := [.el 11 "nav" []]
  lays := by repeat' constructor
  kids := rfl
  none_before := rfl
  takes := takesL_sep _ _ _ false (serve_srv page.cells (app x) _ (by simp [app, serveL, serve, h]; rfl)) hs
    (by simp [startsT])

/-! `mount_ok`, `mount_unmount`, and `mount_throw`, `mount_throw_cleanup`: a component that mounts, and
    one that throws in a block after it made nodes, a listener and effects. -/
example : (evL (app [])).2 = none ∧ (evL (app [.throws (.user "x")])).2 = some (.user "x") := by decide

/-! `Failed` has values of each kind, so `recovers`, `recovered`, `recovered_throws`,
    `not_recovered` and `recovered_unmount` apply. -/
example : Failed true none 0 (app []) page := Failed.no_marker _ _ _ (by simp [page, St.target]) page_good
example : Failed true none 0 (app []) (target [.el "del" []]) :=
  Failed.srv_trailing _ _ (target_good _) (outputDel [] rfl (by decide)) (by simp) (by simp) (by decide)
example : Failed true none 0 (app [.throws (.user "x")]) (target [.el "del" []]) :=
  Failed.srv_user _ _ (target_good _) (outputDel [.throws (.user "x")] rfl (by decide)) (by simp) (v := "x") (by decide)

/-! `svelte_error`, `svelte_error_srv`, by duplicate keys, and `mismatch_warning`. -/
example : (evL (app [.keys ["k", "k"]])).2 = some (.svelte "each_key_duplicate") := by decide
example : ∃ S, findStart (children (target [.el "del" []]) 0) = some S ∧
    (hydrateRoot (modeOf false none) 0 (app []) S (target [.el "del" []])).2 = .error .mismatch :=
  trailing _ _ (target_good _) (outputDel [] rfl (by decide)) (by simp) (by simp) (by decide)

/-! `attempt_destroyed`: an `$effect.pre` with a teardown function (`q`) before the content of `app`, whose
    hydration ends with a mismatch after the content, or with a user exception in it. -/

/-- How the attempt over the children of the page ends, the teardown functions that its destruction calls,
    and the effects with a teardown function that are left after it. -/
def attempt (a : List Tm) (st : St) : Option (Bool × List String × List String) :=
  (findStart (children st 0)).map fun S =>
    let r := hydrateRoot (modeOf false none) 0 a S st
    (match r.2 with | .error .mismatch => true | .error (.exc (.user _)) => true | _ => false,
      (r.1.gone st.nextE).map (·.2.2), (r.1.destroy st.nextE).lis.map (·.2.2.2))

#guard attempt (.on .window "$effect.pre" "q" :: app []) (target [.el "del" []]) == some (true, ["q", "h"], ["other"])
#guard attempt (.on .window "$effect.pre" "q" :: app [.throws (.user "x")]) (target []) == some (true, ["q", "h"], ["other"])

/-! `trailing_total`, a text after a component that ends with a text: both cases occur. The text node after
    a text node is a mismatch; after an empty text, it is the text of the component. -/

/-- A component that ends with a text run. -/
def ends : List Tm := [.el "p" none [], .text (.cell "a")]

/-- The page with the server output of `ends`, whose text is `s`, and a text node after it. -/
def tail (s : String) : St :=
  loadL 0 (.start 0 :: serveL (fun _ => s) ends ++ [.text "tail", .stop]) page

example : takesL ends [.el 2 "p" [], .text 3 "a"] [.text 4 "tail", .stop 5] ∧
    ¬ srvL ends ([.el 2 "p" [], .text 3 "a"] ++ [.text 4 "tail"]) := by
  constructor
  · simp only [ends, takesL, takesT]
    exact ⟨[.el 2 "p" []], [.text 3 "a"], rfl, ⟨2, "p", [], rfl, rfl⟩, [.text 3 "a"], [], rfl, .inr ⟨3, "a", rfl⟩, rfl⟩
  · simp only [ends, srvL, srvT]
    rintro ⟨S1, S2, h, ⟨i, tag, I, rfl, -⟩, S3, S4, rfl, h1, rfl⟩
    rcases h1 with rfl | ⟨i, s, rfl⟩ <;> simp at h
example : srvL ends ([.el 2 "p" []] ++ [.text 3 "tail"]) :=
  serve_srv (fun _ => "tail") ends _ rfl
#guard (hydrate false none none 0 ends ends (tail "a")).1.warns == ["hydration_mismatch"]
#guard (hydrate false none none 0 ends ends (tail "")).1.warns == []
#guard dispatch .window "click" (hydrate false none none 0 ends ends (tail "a")).1 == ["other"]

/-! `not_trailing` and `no_mismatch_warning`. -/
example : (hydrate true none none 0 (app []) (app []) (target [])).2 = .ok 1 :=
  (not_trailing true none none (app []) (target_good _) (by decide) output (by decide)).1

/-! `wrong_node`: a block where the server output has an element. -/
example : takesL [.el "p" none []] [.el 3 "p" []] [.el 4 "del" []] ∧
    (evL [.el "p" none []]).2 = none ∧ fits (.block 1 []) [.el 4 "del" []] = false :=
  ⟨takesL_sep _ _ _ false (serve_srv page.cells _ _ rfl) (by decide) (by simp [startsT]), by decide, by decide⟩

/-! `settle_mismatch`: content that waits after a hydration, with an element inserted in it. -/

/-- The page after the hydration of a component with waiting content. -/
def waiting : St :=
  (hydrate false none none 0 [.wait (app []) (app [])] [] (loadL 0
    ([.start 0, .start 0] ++ serveL page.cells (app []) ++ [.el "del" [], .stop, .stop]) page)).1

theorem waiting_good : Good waiting :=
  hydrate_good _ _ _ _ _ _ _ (loadL_good _ 0 page page_good (by decide)).1
    (Nat.lt_of_lt_of_le (by decide) (loadL_good _ 0 page page_good (by decide)).2)

/-- The server nodes of the waiting content. -/
def nodes : List DT := [.el 3 "p" [.text 4 "a"], .start 5 1, .el 6 "b" [.text 7 "t"], .stop 8, .el 9 "del" []]

/-- The hypotheses of `settle_mismatch` hold for the waiting content of `waiting`. -/
example : ∃ o t S, waiting.tasks = [(o, t)] ∧ t.cur = some S ∧
    ({ waiting with tasks := [] } : St).conts.any (fun c => c.1 == o) = true ∧
    (claimTask t S { waiting with tasks := [] }).2 = .error .mismatch ∧ (evL t.again).2 = none := by
  refine ⟨1, ⟨⟨0, 1, some 10, false, false, none⟩, some nodes, app [], app []⟩, nodes, rfl, rfl, by decide, ?_, by decide⟩
  exact claimTask_trailing _ [.el 3 "p" [.text 4 "a"], .start 5 1, .el 6 "b" [.text 7 "t"], .stop 8] [.el 9 "del" []] _
    (takesL_sep _ _ _ false (serve_srv page.cells (app []) _ rfl) (by decide) (by simp [startsT])) (by decide) (by simp)

#guard (settleAll 5 waiting).warns == ["hydration_mismatch"]
#guard (settleAll 5 waiting).tasks.length == 0
#guard dispatch .window "click" (settleAll 5 waiting) == ["other", "h"]

/-! The hypotheses that `ssr_trailing` shares with `hydrate_ssr` (`h`, `ht`) are checked in
    `SvelteSSR/Examples.lean` (`hyps`); another comment satisfies those about `x`. -/
example : ∃ x : DNode (Lis SvelteRender.Tiny.TV),
    x.isText = false ∧ x ≠ .comment SvelteSSR.Cmd.modelMarkers.close := 
    ⟨.comment ['x'], rfl, by simp [SvelteSSR.Cmd.modelMarkers]⟩

end SvelteSSR.Pkg18SsrHydration04.Ex
