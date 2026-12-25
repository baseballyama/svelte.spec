/-
  Annex D.1, package 06-props-05: the hypotheses of the theorems of `Pkg06Props05*.lean` are satisfiable, and hold in histories of a small
  parent and child in which something happens.
-/
import SvelteReactivity.Pkg06Props05Command
import SvelteReactivity.Pkg05DerivedEffects02Examples
import SvelteStatic.Pkg06Props03Examples

namespace SvelteReactivity.Pkg06Props05.Examples

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim N)
open SvelteReactivity.Pkg05DerivedEffects02.Examples (decCmp n)
open SvelteReactivity.Pkg06Props04.Cmd (u)

abbrev C := Code Prim
abbrev V := JV Prim

def setC (i : Nat) (v : V) : C := .act (.set i v) Code.done
/-- The parent renders `<Child a={s0} b={s0} bind:c={s2} />`. -/
def ds : List (String × Def Prim) :=
  [("a", .getter (getC (.src 0))), ("b", .getter (getC (.src 0))), ("c", .accessor (getC (.src 2)) (setC 2))]
def O : PropsObj Prim := .layers [.static ds]

/-- The child has `let { a = f(s1), b = $bindable(), c = $bindable() } = $props()` and writes all of them. -/
def fb : C := getC (.src 1)
def Ra : Ref Prim := ⟨O, "a", some fb, false, 0, some 1⟩
def Rb : Ref Prim := ⟨O, "b", none, true, 2, some 3⟩
def Rc : Ref Prim := ⟨O, "c", none, true, 4, some 5⟩
def pa : PRef Prim := ⟨Ra, false⟩
def pb : PRef Prim := ⟨Rb, false⟩

/-- Effect 0 reads `a`, effect 1 reads `b.x`, effect 2 (of the parent) reads `s2`, and effect 3 reads `c`. -/
def g : Graph Prim :=
  { N := N
    decl := fun d => match d with
      | 0 => .expr (fallbackFn false fb)
      | 1 => .expr (Ra.value u)
      | 3 => .expr (Rb.value u)
      | _ => .expr (.ret .undef)
    eff := fun e => match e with
      | 0 => (Ra.read u).andThen .ret
      | 1 => (Rb.read u).andThen (fun o => (Code.act (.prop o "x") Code.done).andThen .ret)
      | 2 => (getC (.src 2)).andThen .ret
      | _ => (({ Rc with loc := none } : Ref Prim).read u).andThen .ret
    nEff := 4 }

def all : Nat → Bool := fun _ => true
def vals : List V := [n 5, n 7, n 8]
/-- The state after the operations `hs`. -/
def st (hs : List (HOp Prim)) : W Prim := runH g u (start vals all) hs
def fl : HOp Prim := .op (.flush 9)
def res (p : PRef Prim) (w : W Prim) : Cmp Prim := (readBy g u p.ref .none w.st).res
def write (p : PRef Prim) (v : V) (w : W Prim) : W Prim := after g .none (p.write u v) w {}

/-- Every history gives the hypotheses `HInv`, `Src` and `Pre`. -/
theorem hinv (hs : List (HOp Prim)) : HInv g 3 all (st hs) := Reach.hinv (u := u) ⟨vals, hs, rfl, rfl⟩
example (hs : List (HOp Prim)) : Src g (st hs).st := reach_src (u := u) (n0 := 3) (D := all) ⟨vals, hs, rfl, rfl⟩
example (hs : List (HOp Prim)) : Pre g.N .none (st hs).st.nsrc (st hs).st {} := Pre.start _ (hinv hs).inv.st (Nat.le_refl _)

theorem pure_src (k i : Nat) (h : i < 3) : Pure 3 all k (getC (P := Prim) (.src i)) := .src i _ h (fun x => Pure.done x)

/-- `IsLocal` holds for the two unbound props in every state of a history. -/
theorem local_a (hs : List (HOp Prim)) : IsLocal g 3 all u pa 1 (st hs).st := by
  have h := (runH_v u hs (hinv [])).2
  refine IsLocal.later ⟨rfl, rfl, ⟨fun c h => ?_, fun d h => ?_⟩, rfl, rfl, pure_src 1 0 (by decide)⟩ h.st <;> cases h
  · rfl
  · exact ⟨by decide, rfl⟩
theorem local_b (hs : List (HOp Prim)) : IsLocal g 3 all u pb 3 (st hs).st := by
  have h := (runH_v u hs (hinv [])).2
  refine IsLocal.later ⟨rfl, rfl, ⟨fun c h => ?_, fun d h => ?_⟩, rfl, rfl, pure_src 3 0 (by decide)⟩ h.st <;> cases h
  exact ⟨by decide, rfl⟩

-- `init_unbound`, `not_bindable`, `bound_write`: what InitializeProp leaves
#guard (initRef g .effect u Ra true (st []).st {}).1.setter = false ∧ (initRef g .effect u Rb true (st []).st {}).1.setter = false ∧
  (initRef g .effect u Rc true (st []).st {}).1.setter = true ∧ (initRef g .effect u Rc true (st []).st {}).1.ref.loc = none
#guard (initRef g .effect u Ra true (st []).st {}).2.res = .ok .undef ∧ (initRef g .effect u Ra true (st [setOp 0 .undef]).st {}).2.res = .ok .undef
example : Begins g .effect u Ra (st []).st {} false (makeD 0 (st []).st) {} := rfl
#guard (exec g.N (upd g) .effect (Ra.get u) (makeD 0 (st []).st) {}).res = .ok (n 5)

-- `local_assign`, `local_readers_run`: effect 0 read `a` as 5; after the assignment it runs once more, and effect 2 of the parent does not
#guard (let w := write pa (n 9) (st [fl]); res pa w = .ok (n 9) ∧ w.st.d.sval 0 = n 5 ∧ w.st.d.sver 0 = (st [fl]).st.d.sver 0 ∧ w.eruns 0 = 1 ∧
  (flush g 9 w).eruns 0 = 2 ∧ (flush g 9 w).eruns 2 = 1 ∧ flushDone g 9 w)
#guard ((st [fl]).edeps 0).any (fun dp => dp.sig == .der 1 && decide (dp.val = .ok (n 5)))
#guard (st [fl]).eran 2 ∧ ((st [fl]).edeps 2).all (fun dp => dp.sig == .src 2 && XM.freshB (st [fl]).st.d dp.sig && (st [fl]).st.d.curVer dp.sig == dp.ver)

-- `not_proxied`, `not_proxied_mutation`, `assigned_proxied`, `assigned_mutation`: `o = { x: 1 }`, assigned to `a` and to `b`
def mk : HOp Prim := .op (.handler (.act (.obj [("x", n 1)]) Code.done))
def w0 : W Prim := st [fl, mk]
def plainAt (w : W Prim) (a : Nat) : List (String × V) := match w.st.heap[a]? with | some (.plain ps) => ps | _ => []
def proxyAt (w : W Prim) (a : Nat) : Option (Nat × List String) := match w.st.heap[a]? with | some (.proxy v ks) => some (v, ks) | _ => none
#guard decide (plainAt w0 0 = [("x", n 1)])
#guard res pa (write pa (.obj 0) w0) = .ok (.obj 0) ∧ res pb (write pb (.obj 0) w0) = .ok (.obj 1)
#guard (let w := write pb (.obj 0) w0; (proxyAt w 1).any (fun q => q.2 == ["x"] && decide (w.st.d.sval (q.1 + 1) = n 1)))
def settledB (w : W Prim) : Bool := (List.range g.nEff).all (fun e => w.eran e && (w.edeps e).all (fun dp =>
  XM.freshB w.st.d dp.sig && w.st.d.curVer dp.sig == dp.ver))
/-- `name.x = 2` for the prop `p`. -/
def setX (p : PRef Prim) : HOp Prim := .op (.handler ((p.ref.read u).andThen (fun o => .act (.setProp o "x" (n 2)) Code.done)))
#guard (let w := flush g 9 (write pa (.obj 0) w0)
  settledB w ∧ XM.freshB w.st.d (.der 1) ∧ w.st.d.cur (.der 1) = .ok (.obj 0) ∧ (flush g 9 ((setX pa).run g u w)).eruns 0 = w.eruns 0)
#guard (let w := write pb (.obj 0) w0
  XM.freshB w.st.d (.der 3) ∧ w.st.d.cur (.der 3) = .ok (.obj 1) ∧ (runE g 1 w).eruns 1 = 2 ∧ (flush g 9 ((setX pb).run g u (runE g 1 w))).eruns 1 = 3)
example : g.eff 1 = (Rb.read u).andThen (fun o => (Code.act (.prop o "x") Code.done).andThen .ret) := rfl
-- `assigned_deep`: `b = { x: 1, y: { z: 2 } }`
def fs : Fields Prim := .cons "x" (.val (n 1)) (.cons "y" (.obj (.cons "z" (.val (n 2)) .nil)) .nil)
example : (Lit.obj fs).Distinct := by simp [fs, Lit.Distinct, Fields.Distinct, Fields.keys]

-- `assigned_object_deep`: `const o = { x: 1, y: { z: 2 } }; b = o;`
def mk2 : HOp Prim := .op (.handler ((object fs).andThen .ret))
def w2 : W Prim := st [fl, mk2]
example : (Lit.obj fs).Ordinary w2.st (.obj 1) := by
  have h0 : w2.st.heap[0]? = some (.plain [("z", n 2)]) := by decide +kernel
  have h1 : w2.st.heap[1]? = some (.plain [("x", n 1), ("y", .obj 0)]) := by decide +kernel
  simp only [fs, Lit.Ordinary, Fields.Ordinary]
  exact ⟨1, _, rfl, h1, _, _, rfl, rfl, _, _, rfl, ⟨0, _, rfl, h0, _, _, rfl, rfl, rfl⟩, rfl⟩
#guard (let w := after g .none (pb.assignObject u fs (.obj 1)) w2 {}
  match res pb w with
  | .ok (.obj a) => (proxyAt w a).any (fun q => q.2 == ["x", "y"] && (match w.st.d.sval (q.1 + 2) with | .obj b => (proxyAt w b).isSome | _ => false))
  | _ => false)

-- `discarded`, `kept`, `parent_write_wins`, `parent_variable_wins`, `same_write_kept`, `unbound_round`
def w1 : W Prim := write pa (n 9) (st [fl])
example : Ra.get u = getC (.src 0) ∧ Rb.get u = getC (.src 0) := ⟨rfl, rfl⟩
#guard res pa ((setOp 0 (n 6)).run g u w1) = .ok (n 6) ∧ res pa ((setOp 0 .undef).run g u w1) = .ok (n 7) ∧ res pa ((setOp 0 (n 5)).run g u w1) = .ok (n 9)
#guard res pa (runH g u w1 [setOp 2 (n 1), fl, setOp 0 (n 5), fl]) = .ok (n 9)
#guard jsEq g.N.toPrimOracle (proxify (n 6) w1.st {}).2.1 (w1.st.d.sval 0) = false ∧ jsEq g.N.toPrimOracle (proxify (n 5) w1.st {}).2.1 (w1.st.d.sval 0) = true
#guard (let o := readBy g u Ra .none ((setOp 0 (n 6)).run g u w1).st
  (w1.st.d.deps 1).any (fun e => o.st.d.curVer e.sig != w1.st.d.curVer e.sig) && o.st.asn 1 == w1.st.asn 1)
#guard (let o := readBy g u Ra .none (runH g u w1 [setOp 2 (n 1), fl]).st
  (w1.st.d.deps 1).all (fun e => o.st.d.curVer e.sig == w1.st.d.curVer e.sig) && !(w1.st.d.deps 1).isEmpty && o.st.asn 1 == w1.st.asn 1)

-- `bound_write`, `bound_variable`, `bound_write_readers`: `c = 1`; the parent's effect 2 and the child's effect 3 run again
example : Rc.props = .layers ([] ++ [.static ds]) ∧ lastDef ds Rc.key = some (.accessor (getC (.src 2)) (fun v => .act (.set 2 v) Code.done)) ∧
    Rc.bindable = true := ⟨rfl, rfl, rfl⟩
def pc : PRef Prim := (initRef g .effect u Rc true (st []).st {}).1
#guard (let w := write pc (n 1) (st [fl]); w.st.d.sval 2 = n 1 ∧ res pc w = .ok (n 1) ∧ (st [fl]).st.d.sver 2 < w.st.d.sver 2 ∧
  (flush g 9 w).eruns 2 = 2 ∧ (flush g 9 w).eruns 3 = 2 ∧ (flush g 9 w).eruns 0 = 1)

-- `bound_layer`: `<Child {...{ get c, set c }} a={5} {...{}} />`
def Rl : Ref Prim := { Rc with props := .layers ([] ++ [.static ds] ++ [.static [("a", .val (n 5))], .spread (lookPlain u [])]) }
example : ∀ l ∈ ([.static [("a", .val (n 5))], .spread (lookPlain u [])] : List (Layer Prim)), Layer.Lacks u Rl.key l := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rfl
#guard (let p := (initRef g .effect u Rl true (st []).st {}).1
  p.setter ∧ (write p (n 1) (st [])).st.d.sval 2 = n 1 ∧ res p (write p (n 1) (st [])) = .ok (n 1))

-- `own_setter`, `inherited_setter`: `{ __proto__: { get a, set a }, get c, set c }`
def jo : JsObj Prim := ⟨[("c", .accessor (getC (.src 2)) (setC 2))], [[("a", .accessor (getC (.src 0)) (setC 0))]]⟩
example : jo.getOwnProperty "c" = some (.accessor (getC (.src 2)) (setC 2)) ∧ jo.isBoundProp "a" = false ∧ jo.get "a" = getC (.src 0) := ⟨rfl, rfl, rfl⟩
def Rj (key : String) (d : Nat) : Ref Prim := ⟨jo.toProps, key, none, true, d - 1, some d⟩
def pj (key : String) (d : Nat) : PRef Prim := (initRef g .effect u (Rj key d) true (st []).st {}).1
#guard (pj "c" 5).setter = true ∧ (pj "a" 3).setter = false ∧ (write (pj "a" 3) (n 1) (st [])).st.d.sval 0 = n 5 ∧ (write (pj "c" 5) (n 1) (st [])).st.d.sval 2 = n 1

-- `proxy_write`, `proxy_absent`: a state proxy with the key `a`, source 0, and without `b`, source 3
def Rp (key : String) (d : Nat) : Ref Prim := ⟨.proxy (fun k => if k = "a" then 0 else 3), key, none, true, d - 1, some d⟩
def wp : W Prim := start (vals ++ [.prim u]) all
#guard wp.st.d.sval 0 ≠ .prim u ∧ wp.st.d.sval 3 = .prim u ∧ (initRef g .effect u (Rp "a" 3) true wp.st {}).1.setter = true ∧
  (initRef g .effect u (Rp "b" 3) true wp.st {}).1.setter = false
def gp : Graph Prim := { g with decl := fun d => if d = 3 then .expr ((Rp "b" 3).value u) else .expr (.ret .undef) }
example (hs : List (HOp Prim)) : IsLocal gp 4 all u ⟨Rp "b" 3, false⟩ 3 (runH gp u wp hs).st := by
  have h := (runH_v (g := gp) (n0 := 4) (D := all) (w := wp) u hs (Reach.hinv (u := u) ⟨vals ++ [.prim u], [], rfl, rfl⟩)).2
  refine IsLocal.later ⟨rfl, rfl, ⟨fun c h => ?_, fun d h => ?_⟩, rfl, rfl, ?_⟩ h.st
  · cases h
  · cases h; exact ⟨by decide, rfl⟩
  · exact .src 3 _ (by decide) (fun x => Pure.andThen (Pure.done x) (fun _ => .ret _))

-- `bind_is_written`: `let { a } = $props();` and `<input bind:value={a} />`
open SvelteStatic.Pkg05DerivedEffects01 SvelteStatic.Pkg06Props03 in
def bindProg : SvelteStatic.Pkg05DerivedEffects01.Prog :=
  let q := exScript [exLet (.objectPat [.property [] (exI "a" 6 7) ⟨6, 7⟩] ⟨4, 9⟩) (exCall "$props" [] 12 20) 0 21]
  { q with frags := q.frags ++ [{ exFrag (exI "a" 50 51) with role := .bind }] }
open SvelteStatic.Pkg06Props03 in
example : bindProg.ok = true ∧ SvelteStatic.Pkg06Props03.Bound bindProg ⟨50, 51⟩ ∧ SvelteStatic.Pkg05DerivedEffects01.Denotes bindProg ⟨50, 51⟩ ⟨6, 7⟩ :=
  ⟨by decide +kernel, ⟨_, .tail _ (.head _), "a", rfl, rfl⟩, denotes_of (p := bindProg) (s := ⟨50, 51⟩) (b := ⟨6, 7⟩) (by decide +kernel) (by decide +kernel)⟩
-- `element_binding`: an `input` event
#guard res pa ((inputEvent (elementBinding u pa) (.prim (.str "x"))).run g u (st [fl])) = .ok (.prim (.str "x"))

-- `for_head_each`, `for_head_local`, `for_head_last`: `for (a of [1, 2]) s1 = a;`
def body : C := (Ra.read u).andThen (fun v => .act (.set 1 v) Code.done)
#guard (let o := exec g.N (upd g) .none (forHead u pa body ([n 1] ++ [n 2])) (st [fl]).st {}
  o.res.toOption.isSome ∧ o.st.d.sval 1 = n 2 ∧ (exec g.N (upd g) .none (Ra.read u) o.st {}).res = .ok (n 2))
#guard (let b := exec g.N (upd g) .none (forHead u pa (.ret .undef) [n 1, n 2]) (st [fl]).st {}
  let c := exec g.N (upd g) .none body b.st b.run
  c.st.asn 1 = b.st.asn 1 ∧ (b.st.d.deps 1).all (fun e => c.st.d.curVer e.sig == b.st.d.curVer e.sig))

-- `update_prop`, `updated_value`: `a++` with 5, with the string 7, a BigInt and a Symbol
def upd1 (v : V) : Out Prim := let w := write pa v (st [fl]); exec g.N (upd g) .none (pa.update g.N u false true) w.st {}
#guard (upd1 (n 5)).res = .ok (n 5) ∧ (upd1 (.prim (.str "7"))).res = .ok (n 7) ∧ (upd1 (.prim (.big 5))).res = .ok (.prim (.big 5))
#guard (exec g.N (upd g) .none (Ra.read u) (upd1 (.prim (.str "7"))).st {}).res = .ok (n 8) ∧
  (exec g.N (upd g) .none (Ra.read u) (upd1 (.prim (.big 5))).st {}).res = .ok (.prim (.big 6))
def failed (o : Out Prim) : Bool := match o.res with | .error (.obj _) => true | _ => false
#guard failed (upd1 (.prim .sym)) ∧
  (exec g.N (upd g) .none (Ra.read u) (upd1 (.prim .sym)).st {}).res = .ok (.prim .sym)

end SvelteReactivity.Pkg06Props05.Examples
