/-
  Annex D.6 (SvelteRender), work package 11-bindings-10: examples. They show that the hypotheses of the theorems hold in runs of a page.
-/
import SvelteRender.Pkg11Bindings10Element
import SvelteRender.Pkg11Bindings10Command

namespace SvelteRender.Pkg11Bindings10.Examples

open SvelteReactivity (Sig Dep)
open SvelteReactivity.Values SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02 hiding round
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim N)
open SvelteReactivity.Pkg06Props04.Cmd (u)
open SvelteRender.Pkg11Bindings10.Cmd (keyOf nul)

def num (n : Int) : JV Prim := .prim (.num n)
def str (s : String) : JV Prim := .prim (.str s)

/-- A child with the prop `x`, which an effect reads; the component `B` declares another prop before it. -/
def childOf (before : List (Decl' Prim)) : Comp Prim :=
  { decls := before ++ [⟨"x", none, true, true⟩], effs := fun qs => match qs.getLast? with
      | some q => [(q.ref.read u).andThen .ret]
      | none => [] }

/-- The state variables hold `1`, the component, and the instance of `bind:this`; the derived 0 is the variable 0. The element 0 is bound to the derived, and the element 1 to `p.k`, where the object `p` (address 3) is ordinary. An effect reads
  the variable 0. The component element is `<Comp {...a} bind:x={v0} {...a} bind:this={v2} />`. -/
def page : Page Prim where
  N := N
  K := keyOf
  u := u
  nd := 1
  decl _ := .expr (getC (.src 0))
  vals := [num 1, str "A", .undef]
  els := [⟨"value", num 0, true, .expr (.der 0)⟩, ⟨"value", num 0, true, .expr (.mem (.val (.obj 3)) (.val (str "k")))⟩]
  effs := [getC (.src 0)]
  objs := [[("k", num 5)]]
  script := .ret .undef
  comp := some
    { which := getC (.src 1)
      table := fun v => if v = str "A" then some (childOf []) else if v = str "B" then some (childOf [⟨"y", none, false, false⟩]) else none
      items := [.spread (fun _ => .ret (num 7)), .bind "x" (.expr (.var 0)), .spread (fun _ => .ret (num 8))]
      this := some (.expr (.var 2)) }

/-- After the first flush, and after the change of the component and a flush. -/
def s : PSt Prim := page.run nul [.flush]
def s' : PSt Prim := page.run nul [.flush, .code (.act (.set 1 (str "B")) Code.done), .flush]

theorem inv : PInv page s ∧ Fwd page.blank.w.st s.w.st := run_ok page nul _
theorem inv2 : PInv page s' ∧ Fwd page.blank.w.st s'.w.st := run_ok page nul _

theorem ok_of {r : Cmp Prim} {v : JV Prim} (h : r.toOption = some v) : r = .ok v := by
  cases r with
  | ok a => cases h; rfl
  | error a => cases h

theorem comp_of {c : Option (Inst Prim)} {v : JV Prim} (h : c.map (·.comp) = some v) : ∃ i, c = some i ∧ i.comp = v := by
  cases c with
  | none => cases h
  | some i => exact ⟨i, rfl, by simpa using h⟩

theorem plain_of {st : St Prim} {a : Nat} (h : (match st.heap[a]? with | some (.plain _) => true | _ => false) = true) : ∃ ps, st.heap[a]? = some (.plain ps) := by
  split at h
  · rename_i ps hp; exact ⟨ps, hp⟩
  · cases h

/-- `Binds`, the hypothesis of `precedence`. -/
theorem binds : Binds [Item.spread (fun _ => .ret (num 7)), .bind "x" (.expr (.var 0)), .spread (fun _ => .ret (num 8))] "x" (.expr (.var 0)) :=
  ⟨[_], [_], rfl, by intro x hx; cases List.mem_singleton.1 hx; exact trivial⟩

/-- `BoundProp`, before and after the change (`same_place`): the prop has another number in the new component. -/
theorem bound : BoundProp page s 0 ⟨"x", none, true, true⟩ (.expr (.var 0)) := by
  obtain ⟨i, hi, hc⟩ : ∃ i, s.cur = some i ∧ i.comp = str "A" := comp_of (by decide +kernel)
  exact ⟨_, i, childOf [], rfl, hi, by rw [hc]; rfl, rfl, rfl, binds⟩

theorem bound2 : BoundProp page s' 1 ⟨"x", none, true, true⟩ (.expr (.var 0)) := by
  obtain ⟨i, hi, hc⟩ : ∃ i, s'.cur = some i ∧ i.comp = str "B" := comp_of (by decide +kernel)
  exact ⟨_, i, childOf [⟨"y", none, false, false⟩], rfl, hi, by rw [hc]; rfl, rfl, rfl, binds⟩

/-- `Passed`, for `component_get_unassigned`: a child whose prop is neither declared with `$bindable` nor assigned. -/
def page3 : Page Prim :=
  { page with comp := some { which := .ret (str "C"), table := fun v => if v = str "C" then some { decls := [⟨"x", none, false, false⟩], effs := fun _ => [] } else none, items := [.bind "x" (.expr (.var 0))], this := none } }

example : Passed page3 (page3.run nul [.flush]) 0 ⟨"x", none, false, false⟩ (.expr (.var 0)) := by
  obtain ⟨i, hi, hc⟩ : ∃ i, (page3.run nul [.flush]).cur = some i ∧ i.comp = str "C" := comp_of (by decide +kernel)
  exact ⟨_, i, _, rfl, hi, by rw [hc]; rfl, rfl, [], [], rfl, by intro x hx; cases hx⟩

/-- `component_get`: the expression gives a value that is not `undefined`. `component_set_variable`: the variable exists. -/
example : (exec N (upd (s.graph page)) .none ((Expr.var 0).get keyOf) s.w.st {}).res = .ok (num 1) ∧ 0 < s.w.st.nsrc ∧ Inv N s.w.st := ⟨ok_of (by decide +kernel), by decide +kernel, inv.1.winv.st⟩

/-- `readers_round`, `readers_run`: the assignment `x = 9` by the child gives the source 0 a newer version; the effects 2 (of the page) and 3 (of the child) have read it, and the component does not change. -/
example : s.w.st.d.sver 0 < (s.step page nul (.child 0 (num 9))).w.st.d.sver 0 ∧ 2 < page.pageEffs.length ∧ (∃ dp ∈ s.w.edeps 2, dp.sig = .src 0) ∧ 3 < (s.graph page).nEff ∧
    upToDate page (s.step page nul (.child 0 (num 9))) = true ∧ ∃ dp ∈ s.w.edeps 3, dp.sig = .src 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel, ?_⟩ <;> decide +kernel

/-- `component_get_reruns`: the effect 3 is a read of the prop; it ran in the first flush, then the child assigned the prop. -/
example : let g := s.graph page
    g.eff 3 = (Code.ret .undef : Code Prim).andThen (fun _ => (s.onProp 0 (fun q => q.ref.read u)).andThen .ret) ∧
      .src 0 ∈ treads N (upd g) .effect ((Expr.var 0).get keyOf) s.w.st {} ∧ ∃ w1, w1 = outside g (.act (.set 0 (num 9)) Code.done) (runE g 3 s.w) ∧ w1.edeps 3 = (runE g 3 s.w).edeps 3 ∧
      (runE g 3 s.w).st.d.sver 0 < w1.st.d.sver 0 := ⟨by with_unfolding_all rfl, by decide +kernel, _, rfl, rfl, by decide +kernel⟩

/-- `current_instance`: the flush ends, also when the component changes; the current instance is then one of the new component. -/
example : flushEnds page nul 20 (page.run nul [.flush, .code (.act (.set 1 (str "B")) Code.done)]) = true := by decide +kernel

/-- `bind_this_new`: the creation of an instance of the other component, with an old instance; the bound value is not the new instance. -/
example : ∃ c C, page.comp = some c ∧ c.this = some (.expr (.var 2)) ∧ c.table (str "B") = some C ∧ (newInit page c C s).2.2 = true ∧ 2 < s.w.st.nsrc ∧
    ∃ x, (exec N (upd (page.graph (newRefs page c C s) [])) .none ((Expr.var 2).get keyOf) (mounted page c C s).st {}).res = .ok x ∧ x ≠ (newInst page c (str "B") C s).self :=
  ⟨_, _, rfl, rfl, rfl, by decide +kernel, by decide +kernel, _, rfl, by decide +kernel⟩

/-- `event_sets`, `effect_writes`: the elements; the getter returns a value. -/
example : page.els[0]?.isSome = true ∧ (exec N (upd (s.graph page)) .effect ((Expr.der 0).get keyOf) s.w.st {}).res = .ok (num 1) := ⟨rfl, ok_of (by decide +kernel)⟩

/-- `member_event`: the object and the key of `p.k`; the object is ordinary. -/
example : (Expr.val (.obj 3)).now s.w.st = some (.obj 3) ∧ ∃ ps, (setEl 1 "value" (num 6) s.w.st).heap[3]? = some (.plain ps) := ⟨rfl, plain_of (by decide +kernel)⟩

/-- The other case of `member_event`: a state variable that holds a state proxy with the key. -/
def page2 : Page Prim :=
  { page with
    script := .act (.obj [("k", num 5)]) (fun r => match r with | .ok v => .act (.set 2 v) Code.done | .error x => .throw x)
    els := [⟨"value", num 0, true, .expr (.mem (.var 2) (.val (str "k")))⟩], objs := [], comp := none }

example : let t := page2.run nul [.flush]
    ∃ a ver keys i, (Expr.var 2).now t.w.st = some (.obj a) ∧ (setEl 0 "value" (num 6) t.w.st).heap[a]? = some (.proxy ver keys) ∧ propSrc ver keys "k" = some i := ⟨_, _, _, _, rfl, rfl, rfl⟩

/-- `derived_place`: after an event of the element 0, the derived is overridden. Its dependency keeps its version if nothing assigns it, and has another one after an assignment. -/
def t : PSt Prim := s.step page nul (.event 0 (num 9))

example : let e := readSt (t.graph page) 0 t.w.st
    e.asn 0 = t.w.st.asn 0 ∧ ∀ x ∈ t.w.st.d.deps 0, e.d.curVer x.sig = t.w.st.d.curVer x.sig := by decide +kernel

example : let t2 := t.steps page nul [.code (.act (.set 0 (num 4)) Code.done), .flush]
    let e := readSt (t2.graph page) 0 t2.w.st
    e.asn 0 = t.w.st.asn 0 ∧ ∃ x ∈ t.w.st.d.deps 0, e.d.curVer x.sig ≠ t.w.st.d.curVer x.sig := by decide +kernel

end SvelteRender.Pkg11Bindings10.Examples
