/-
  Annex D.6 (SvelteRender), package 15-components-09: the hypotheses of the theorems can be satisfied, and what the
  model computes for small pages (sec-mount-functions).
-/
import SvelteRender.Pkg15Components09Residue

namespace SvelteRender.Pkg15Components09

open SvelteRender.Pkg15Components08 (Op Stmt Tmpl)

/-- `onDestroy(…)`, and a block on `$state(1)` with an element, between two elements; a child with an `onDestroy` call. -/
private def app : List Stmt := [.state 1, .onDestroy]
private def tpl : List Tmpl := [.el false [], .iff 0 [.el false []] [], .comp [] [.onDestroy] []]
private def exs : Exports := [([0], [("hide", .fn [.write 0 0]), ("answer", .const 42)])]

/-- What a page shows and whether its promises are resolved, for the comparison by `decide`. -/
private def view (p : Option Page) (t : Nat) : Option (List Nd × List Bool) := p.map fun p => (p.kids t, p.proms)

/-- Two nodes of the page; the root 0 before the second, and the root 1 before the last element of the root 0. -/
private def two : List Event :=
  [.put 0 (.user 0) none, .put 0 (.user 1) none, .mount 0 0 (some (.user 1)) [] app tpl exs,
    .mount 1 0 (some (.own 0 1)) [] app tpl exs, .flush]

-- component.mount.anchor: a node of the page, and a node of another root
example : view (run true 9 two {}) 0 = some ([.user 0, .own 0 0, .own 1 0, .own 1 1, .own 1 2, .cut 1 [0, 1], .own 1 3,
    .own 0 1, .own 0 2, .cut 0 [0, 1], .own 0 3, .user 1], []) := by decide +kernel

-- component.unmount: the nodes of the root 0 are removed, also between those of the root 1
example : view (run true 9 (two ++ [.unmount (.ret 0) false]) {}) 0 = some ([.user 0, .own 1 0, .own 1 1, .own 1 2,
    .cut 1 [0, 1], .own 1 3, .user 1], [true]) := by decide +kernel

-- unmount_destroys, unmount_onDestroy, unmount_promise: the root 0 is mounted, and an `onDestroy` effect has run
example : isMounted 0 two = true := by decide +kernel
example : ((run true 9 two {}).map fun p => p.roots.map fun r =>
    (r.w.s.log.countP fun | .run _ _ => true | _ => false, r.w.leaving.isEmpty, r.w.s.doc)) = some [(2, true, [0, 1, 3, 2]), (2, true, [0, 1, 3, 2])] := by
  decide +kernel

-- component.mount.target; the block is updated in place, and `hide` and `answer` are used
private def appended : List Event :=
  [.put 0 (.user 0) none, .mount 0 0 none [] app tpl exs, .put 0 (.user 1) none, .flush, .call (.ret 0) "answer", .call (.ret 0) "hide", .flush]
example : view (run true 9 (appended.take 2) {}) 0 =
    some ([.user 0, .own 0 0, .own 0 1, .own 0 2, .cut 0 [0, 1], .own 0 3, .aux 0], []) := by decide +kernel
example : view (run true 9 appended {}) 0 = some ([.user 0, .own 0 0, .own 0 1, .cut 0 [0, 1], .own 0 3, .aux 0, .user 1], []) := by
  decide +kernel

-- component.unmount.no-residue: the hypotheses hold, and the target is that without the call of mount
private def gone : List Event := appended ++ [.unmount (.ret 0) false]
example : (gone.all fun e => (e.about 0 || !e.near 0) && !e.hydrates 0) = true := by decide +kernel
example : ((run true 9 gone {}).map fun p => p.roots.map fun r => r.w.roots.isEmpty) = some [true] := by decide +kernel
example : view (run true 9 gone {}) 0 = some ([.user 0, .user 1], [true]) := by decide +kernel
example : view (run true 9 (gone.filter fun e => !e.about 0) {}) 0 = some ([.user 0, .user 1], []) := by decide +kernel

-- unmount_pending: the content has an outro, and stays until it ends; the promise is resolved after that
private def fade : List Event := [.mount 0 0 none [] [] [.el true []] [], .unmount (.ret 0) true]
example : view (run true 9 fade {}) 0 = some ([.own 0 0, .own 0 1, .aux 0], [false]) := by decide +kernel
example : view (run true 9 (fade ++ [.finish]) {}) 0 = some ([], [true]) := by decide +kernel

-- component.unmount.not-mounted: a second call, a child instance, an object of the page, no object
example : ∀ v ∈ [Arg.ret 0, .inst 0 0, .inst 1 3, .plain 0, .prim], ∀ k ∈ [0, 1],
    v.root k = true → isMounted k (two ++ [.unmount (.ret 0) false]) = false := by decide +kernel

-- component.mount.returns, component.instance.exports-object: the instances 0 and 3 of both roots
example : ((run true 9 two {}).map fun p => ([Arg.ret 0, .inst 0 0, .inst 0 3, .ret 1, .inst 1 0, .inst 1 3].map p.ref)) =
    some [some 0, some 0, some 1, some 2, some 2, some 3] := by decide +kernel

-- hydrate_returns: the server output is adopted
example : view (run true 9 [.put 0 (.user 0) none, .put 0 (.srv 0) none, .put 0 (.user 1) none, .hydrate 0 0 [] app tpl exs] {}) 0 =
    some ([.user 0, .own 0 0, .own 0 1, .own 0 2, .cut 0 [0, 1], .own 0 3, .aux 0, .user 1], []) := by decide +kernel

end SvelteRender.Pkg15Components09
