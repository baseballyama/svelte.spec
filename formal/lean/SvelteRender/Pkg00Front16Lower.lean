/-
  Annex D.6 (SvelteRender), work package 00-front-16: **the lowering of a component does not depend on
  positions** (notation.tests.whitespace-insignificant): the two lowerings, that of the command `render`
  and that of the commands `ssr` and `hydrate`.
-/
import SvelteRender.Pkg00Front16Types
import SvelteRender.Pkg12Events06Lower

set_option maxHeartbeats 0

namespace SvelteRender.Pkg00Front16

open SvelteCore SvelteRender.Lower SvelteRender.Pkg12Events06

/-- Step 5 of CleanFragmentNodes (sec-cleanfragmentnodes) for a node with its neighbors. -/
def cleanStep (removable : Bool) (prev next : Option Node) (n : Node) : Option Node :=
  match n with
  | .text t =>
    let s := t.data
    let s := if !isExprTag prev && startsWs s then
        (match prev with
         | some (.text p) => if endsWs p.data then trimStartWs s else " " ++ trimStartWs s
         | _ => " " ++ trimStartWs s)
      else s
    let s := if !isExprTag next && endsWs s then trimEndWs s ++ " " else s
    if s = "" || (s = " " && removable) then none else some (withText (.text t) s)
  | n => some n

theorem cleanWs_steps (r : Bool) (ns : List Node) : cleanWs r ns =
    (List.range (trimmed ns).length).filterMap fun i => (trimmed ns)[i]?.bind fun n =>
      cleanStep r (if i = 0 then none else (trimmed ns)[i - 1]?) (trimmed ns)[i + 1]? n := by
  rw [cleanWs_eq]
  generalize trimmed ns = l
  refine SvelteStatic.Pkg12Events06.Quoted.filterMap_congr' _ (fun i hi => ?_)
  have hi : i < l.length := List.mem_range.mp hi
  have h1 : l.toArray[i]! = l[i] := by simp [hi]
  have h2 : (if i = 0 then none else some l.toArray[i - 1]!) = if i = 0 then none else l[i - 1]? := by
    split
    · rfl
    · have : i - 1 < l.length := by omega
      simp [this]
  have h3 : (if i + 1 < l.toArray.size then some l.toArray[i + 1]! else none) = l[i + 1]? := by
    by_cases h : i + 1 < l.length <;> simp [h]
  rw [List.getElem?_eq_getElem hi]
  show cleanAt r l.toArray i = cleanStep r _ _ l[i]
  unfold cleanAt
  rw [h1, h2, h3]
  cases l[i] <;> rfl

end SvelteRender.Pkg00Front16

namespace SvelteStatic.Pkg00Front16

param SvelteRender.Pkg12Events06.trimmed SvelteRender.Pkg00Front16.cleanStep

/-- **White space processing** (sec-cleanfragmentnodes) does not depend on positions. -/
theorem R.SvelteRender.Lower.cleanWs : param_stmt% SvelteRender.Lower.cleanWs := by
  intro σ r' r hr ns' ns hn
  have h := R.SvelteRender.Pkg12Events06.trimmed σ ns' ns hn
  rw [SvelteRender.Pkg00Front16.cleanWs_steps, SvelteRender.Pkg00Front16.cleanWs_steps, h.length]
  refine R.List.filterMap (fun x' x => x' = x) _ _ _ ?_ _ _ (L2.rfl' (fun _ => rfl) _)
  rintro i _ rfl
  refine R.Option.bind _ _ _ _ (h.get i) _ _ fun x' x hx => ?_
  refine R.SvelteRender.Pkg00Front16.cleanStep σ _ _ hr _ _ ?_ _ _ (h.get _) _ _ hx
  split
  · exact .none
  · exact h.get _

param SvelteRender.Unify.lowerComponent
param SvelteRender.Lower.lowerComponent

end SvelteStatic.Pkg00Front16
