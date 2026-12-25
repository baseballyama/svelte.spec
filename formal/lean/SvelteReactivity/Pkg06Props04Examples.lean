/-
  Annex D.1, package 06-props-04: the hypotheses of the theorems of `Pkg06Props04*.lean` are satisfiable, and hold in histories of a small
  parent and child in which something happens.
-/
import SvelteReactivity.Pkg06Props04Command
import SvelteReactivity.Pkg05DerivedEffects02Examples

namespace SvelteReactivity.Pkg06Props04.Examples

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (Prim N)
open SvelteReactivity.Pkg05DerivedEffects02.Examples (decCmp n)
open SvelteReactivity.Pkg06Props04 SvelteReactivity.Pkg06Props04.Cmd
open SvelteStatic.Pkg06Props03 (PropKey)

abbrev C := Code Prim
abbrev V := JV Prim

/-- The fallback of the props `a` and `b`: `f(s1)`, which reads the state variable of source 1. -/
def fb : C := getC (.src 1)
/-- The fallback of the prop `c`: `{ x: 1, y: { z: 2 } }`. -/
def fs : Fields Prim := .cons "x" (.val (n 1)) (.cons "y" (.obj (.cons "z" (.val (n 2)) .nil)) .nil)

/-- The parent renders `<Child {a} bind:c={s2} {...obj} />`, where `a` is the state variable of source 0, and the state proxy `obj` has a source
  for its property `d`, source 3, which it does not have at the start. -/
def O : PropsObj Prim :=
  .layers [.static [("a", .getter (getC (.src 0))), ("c", .accessor (getC (.src 2)) (fun _ => .ret .undef))],
    .spread (lookCells (fun k => if k = "d" then 3 else 4))]

/-- The pattern of the child: `{ a: x = f(s1), 'a': y = f(s1), c = $bindable({ x: 1, y: { z: 2 } }), d }`, which writes `y`. -/
def da : PropDecl Prim := ⟨.name "a", "x", some fb, false, 0, none⟩
def db : PropDecl Prim := ⟨.string "a", "y", some fb, false, 1, some 2⟩
def dc : PropDecl Prim := ⟨.name "c", "c", some (literal true fs), true, 3, none⟩
def dd : PropDecl Prim := ⟨.name "d", "d", none, false, 4, none⟩
def pat : List (PropDecl Prim) := [da, db, dc, dd]

def Ra := da.ref O
def Rb := db.ref O
def Rc := dc.ref O
def Rd := dd.ref O

/-- Effect 0 reads `x`, effect 1 reads `y`, effect 2 reads `d`, and effect 3 reads `c.x` with an unbound `c`. -/
def g : Graph Prim :=
  { N := N
    decl := fun d => match d with
      | 0 => .expr (fallbackFn false fb)
      | 1 => .expr (fallbackFn false fb)
      | 2 => .expr (Rb.value u)
      | 3 => .expr (fallbackFn true (literal true fs))
      | _ => .expr (getC (.src 1))
    eff := fun e => match e with
      | 0 => (Ra.read u).andThen .ret
      | 1 => (Rb.read u).andThen .ret
      | 2 => (Rd.read u).andThen .ret
      | _ => (fallbackRead Rc).andThen (fun o => (Code.act (.prop o "x") Code.done).andThen .ret)
    nEff := 4 }

def all : Nat → Bool := fun _ => true
def vals : List V := [n 5, n 7, n 8, .prim u, .prim u]
/-- The state after the operations `hs`. -/
def after (hs : List (HOp Prim)) : W Prim := runH g u (start vals all) hs
def fl : HOp Prim := .op (.flush 9)
def res (R : Ref Prim) (w : W Prim) : Cmp Prim := (readBy g u R .none w.st).res

/-- Every such state satisfies the hypothesis `HInv` of the theorems. -/
example (hs : List (HOp Prim)) : HInv g 5 all (after hs) := Reach.hinv (u := u) ⟨vals, hs, rfl, rfl⟩

/-- `Created` holds for the props of the pattern. -/
example : Created g u Ra ∧ Created g u Rb ∧ Created g u Rc := by
  refine ⟨⟨fun c h => ?_, fun d h => ?_⟩, ⟨fun c h => ?_, fun d h => ?_⟩, ⟨fun c h => ?_, fun d h => ?_⟩⟩ <;> cases h
  · rfl
  · rfl
  · exact ⟨by decide, rfl⟩
  · rfl

theorem pure_src (k i : Nat) (h : i < 5) : Pure 5 all k (getC (P := Prim) (.src i)) := .src i _ h (fun x => Pure.done x)

/-- The getter of the parent and the fallback only read signals. -/
example : Pure 5 all 2 (Rb.get u) ∧ Pure 5 all 0 fb :=
  ⟨by
    have : Rb.get u = (lookCells (fun k => if k = "d" then 3 else 4) "a").andThen (fun v => if v = .prim u then getC (.src 0) else .ret v) := rfl
    rw [this]
    exact Pure.andThen (pure_src 2 4 (by decide)) (fun v => by split; exact pure_src 2 0 (by decide); exact .ret v),
   pure_src 0 1 (by decide)⟩

/-- `Readable` holds in every state of a history, for a prop with [[Local]]. -/
example (hs : List (HOp Prim)) : Readable g 5 all u Rb .none (after hs).st := by
  have h := (runH_v u hs (Reach.hinv (g := g) (u := u) (w := start vals all) ⟨vals, [], rfl, rfl⟩)).2
  refine Readable.later ⟨⟨fun c h => ?_, fun d h => ?_⟩, fun _ => ⟨rfl, rfl⟩, fun d h => ?_⟩ h.st <;> cases h
  · rfl
  · exact ⟨by decide, rfl⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    have : Rb.get u = (lookCells (fun k => if k = "d" then 3 else 4) "a").andThen (fun v => if v = .prim u then getC (.src 0) else .ret v) := rfl
    rw [this]
    exact Pure.andThen (pure_src 2 4 (by decide)) (fun v => by split; exact pure_src 2 0 (by decide); exact .ret v)

-- `local_binding`, `read_value`, `read_value_local`, `rename_other`: distinct names; the local bindings `x` and `y` read the property `a`
example : (pat.map (·.name)).Nodup ∧ da ∈ pat ∧ db ∈ pat := ⟨by decide, by simp [pat], by simp [pat]⟩
#guard res Ra (after []) = .ok (n 5) ∧ res Rb (after []) = .ok (n 5) ∧ res Rc (after []) = .ok (n 8) ∧ res Rd (after []) = .ok .undef
#guard (exec g.N (upd g) .none (Ra.get u) (after []).st {}).res = .ok (n 5)
#guard (readBy g u Rb .none (after []).st).st.d.asg 2 = false ∧ passed g u Rb .none (after []).st = .ok (n 5)

-- `read_current`, `read_after_write`: a write of the parent, a read before any flush
#guard res Ra (after [fl, setOp 0 (n 6)]) = .ok (n 6) ∧ res Rb (after [fl, setOp 0 (n 6)]) = .ok (n 6) ∧
  (after [fl, setOp 0 (n 6)]).eruns 0 = 1

-- `child_reruns`: effect 0 read the source 0 through the prop; the write changes it; the flush runs the effect
example : g.eff 0 = (Code.ret (.undef : V)).andThen (fun _ => (Ra.read u).andThen .ret) ∧ Ra.loc = none := ⟨rfl, rfl⟩
#guard (treads g.N (upd g) .effect (Ra.get u) (after []).st {}).contains (.src 0) ∧
  jsEq g.N.toPrimOracle (proxify (n 6) (runE g 0 (after [])).st {}).2.1 ((runE g 0 (after [])).st.d.sval 0) = false
#guard (after [fl, setOp 0 (n 6), fl]).eruns 0 = 2 ∧ (after [fl, setOp 0 (n 5), fl]).eruns 0 = 1
-- `child_derived_reruns`: [[Local]] of `y` is a derived that depends on the source 0
#guard (let w := after [fl]; XM.freshB w.st.d (.der 2) && (w.st.d.deps 2).any (fun e => e.sig == .src 0)) = true
-- `local_reader_current`: after the flush, effect 1 has the value of the parent
def settledB (w : W Prim) : Bool := (List.range g.nEff).all (fun e => w.eran e && (w.edeps e).all (fun dp =>
  XM.freshB w.st.d dp.sig && w.st.d.curVer dp.sig == dp.ver))
#guard settledB (after [fl, setOp 0 (n 6), fl]) ∧ !settledB (after [fl, setOp 0 (n 6)])
#guard ((after [fl, setOp 0 (n 6), fl]).edeps 1).any (fun dp => dp.sig == .der 2 && decide (dp.val = .ok (n 6)))
-- `spread_key_added`: the proxy gets the key `d`, source 3
example : Rd.props = .layers ([.static [("a", .getter (getC (.src 0))), ("c", .accessor (getC (.src 2)) (fun _ => .ret .undef))]] ++
    [.spread (lookCells (fun k => if k = "d" then 3 else 4))]) ∧ g.N.strictEq (.num 1) u = false ∧ (Prim.num 1) ≠ u := ⟨rfl, rfl, by decide⟩
#guard (runE g 2 (after [])).st.d.sval 3 = .prim u ∧ res Rd (after [fl, setOp 3 (n 1)]) = .ok (n 1) ∧
  (after [fl]).eruns 2 = 1 ∧ (after [fl, setOp 3 (n 1), fl]).eruns 2 = 2

-- `read_result`, `fallback_again`, `fallback_used`: the parent passes a value, then `undefined`; the fallback is used
#guard passed g u Rb .none (after [setOp 0 .undef]).st = .ok .undef ∧ res Rb (after [setOp 0 .undef]) = .ok (n 7) ∧
  res Ra (after [setOp 0 .undef]) = .ok (n 7) ∧ res Ra (after [setOp 0 .undef, setOp 0 (n 0)]) = .ok (n 0) ∧
  res Ra (after [setOp 0 .undef, setOp 0 (n 0), setOp 0 .undef]) = .ok (n 7)
/-- `absent_undefined`: a component element without attributes. -/
example : ∀ l ∈ [Layer.static (P := Prim) []], ∃ ds, l = .static ds ∧ lastDef ds "a" = none := by
  intro l h; simp only [List.mem_singleton] at h; exact ⟨_, h, rfl⟩
-- `assigned_kept`: the child assigns `y` while the parent passes `undefined`; the parent then writes other state
def asgY : Op Prim := assignOp 2 (n 9)
#guard (let w1 := (asgY.run g (after [setOp 0 .undef, fl])).1
  let o := readBy g u Rb .none (runOps g w1 [.handler (.act (.set 2 (n 1)) Code.done), .flush 9]).st
  o.st.cuts 2 == w1.st.cuts 2 && o.st.asn 2 == w1.st.asn 2 && (w1.st.d.deps 2).all (fun e => o.st.d.curVer e.sig == w1.st.d.curVer e.sig) &&
    !(w1.st.d.deps 2).isEmpty && decide (o.res = .ok (n 9))) = true

-- `fallback_evaluated`, `fallback_now`, `fallback_reruns`, `fallback_update`: a signal that the fallback read changes
#guard (readSt g 0 (after []).st).d.runs 0 = 1 ∧ (after []).st.d.runs 0 = 0 ∧ (after []).st.d.asg 0 = false
#guard res Ra (after [setOp 0 .undef, fl, setOp 1 (n 70)]) = .ok (n 70) ∧ (after [setOp 0 .undef, fl, setOp 1 (n 70), fl]).eruns 0 = 2 ∧
  ((after [setOp 0 .undef, fl]).edeps 0).any (fun dp => dp.sig == .der 0) ∧ XM.freshB (after [setOp 0 .undef, fl]).st.d (.der 0)
-- `fallback_memo`: other values, and `undefined` again, without a change of the source 1
#guard (let o1 := readBy g u Ra .none (after [setOp 0 .undef]).st
  let o2 := readBy g u Ra .none (runH g u { after [setOp 0 .undef] with st := o1.st } [setOp 0 (n 1), fl, setOp 0 .undef]).st
  o2.st.cuts 0 == o1.st.cuts 0 && o2.st.asn 0 == o1.st.asn 0 && (o1.st.d.deps 0).all (fun e => o2.st.d.curVer e.sig == o1.st.d.curVer e.sig) &&
    !(o1.st.d.deps 0).isEmpty && o2.st.d.runs 0 == 1) = true

/-- InitializeProp of `x` in the first state. -/
def initA (w : W Prim) : W Prim := (HOp.init Ra false).run g u w
/-- `Begins` holds with the state and the answer that IsBoundProp gives, when it does not throw. -/
example {m : Mode} {R : Ref Prim} {st : St Prim} {r : Run Prim} {b : Bool} (h : (boundOf g.N (upd g) m u R (makeD R.fd st) r).1 = .ok b) :
    Begins g m u R st r b (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.1 (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.2 := by
  unfold Begins; rw [← h]

-- `init_runs_fallback`, `begins_unread`: a new FallbackDerived, and code that does not name it
theorem low_src (d i : Nat) : Low (P := Prim) d (getC (.src i)) := ⟨trivial, fun x => by cases x <;> exact trivial⟩
theorem low_get (d : Nat) : Low d (Ra.get u) := ⟨trivial, fun x => by
  cases x
  · exact trivial
  · rename_i v
    show Low d (if v = .prim u then getC (.src 0) else .ret v)
    split
    · exact low_src d _
    · exact trivial⟩
/-- For `x`, and for `y`, which the child writes: its [[Local]] reads the fallback. -/
example : Unread 0 (after [setOp 0 .undef]).st ∧ Low 0 (Ra.get u) ∧ AllLooks (Low 0) Ra.props Ra.key ∧ (∀ j, j < 0 → (g.decl j).Avoids 0) ∧
    Unread 1 (after [setOp 0 .undef]).st ∧ Low 1 (Rb.get u) ∧ AllLooks (Low 1) Rb.props Rb.key ∧ (∀ j, j < 1 → (g.decl j).Avoids 1) := by
  have hl : ∀ d, AllLooks (Low d) Ra.props Ra.key := by
    intro d look h
    simp only [List.mem_cons, reduceCtorEq, Layer.spread.injEq, List.not_mem_nil, or_false, false_or] at h
    subst h; exact low_src d _
  refine ⟨⟨by decide, by decide⟩, low_get 0, hl 0, fun j h => absurd h (Nat.not_lt_zero j), ⟨by decide, by decide⟩, low_get 1, hl 1, fun j h => ?_⟩
  have : j = 0 := by omega
  subst this
  exact (low_src 1 1).avoids
#guard ((HOp.init Rb true).run g u (after [setOp 0 .undef])).st.d.runs 1 = 1
#guard (initA (after [setOp 0 .undef])).st.d.runs 0 = 1 ∧ (initA (after [])).st.d.runs 0 = 0

/-- `never_needed`: the parent has the state variable `a`, never `undefined`; a handler assigns a number to it, and an effect and a handler
  read the prop; the fallback reads the source 1. -/
def P1 : Ref Prim := ⟨.layers [.static [("a", .getter (getC (.src 0)))]], "a", some fb, false, 0, none⟩
def g1 : Graph Prim := { N := N, decl := fun _ => .expr fb, eff := fun _ => (P1.value u).andThen .ret, nEff := 1 }
example (hs : List (HOp Prim))
    (ho : ∀ o ∈ hs, o = .op (.flush 9) ∨ o = .init P1 false ∨ (∃ k, o = setOp 0 (n k)) ∨ o = .op (.handler (P1.read u))) :
    (runH g1 u (start [n 1, n 2] all) hs).st.d.runs 0 = 0 := by
  have hsrc : Plain (P := Prim) 2 (fun σ => σ 0 ≠ .undef) 0 (getC (.src 0)) := ⟨⟨by simp [Act.Avoids], trivial⟩, fun x => by cases x <;> exact trivial⟩
  have hfb : Plain (P := Prim) 2 (fun σ => σ 0 ≠ .undef) 0 fb := ⟨⟨by simp [Act.Avoids], trivial⟩, fun x => by cases x <;> exact trivial⟩
  refine never_needed (R := P1) (I := fun σ => σ 0 ≠ .undef) [n 1, n 2] all (fun j _ => ?_) (fun e => ?_) hsrc (defined_src _ (by decide) rfl) ?_ hs (fun o h => ?_)
  · exact Plain.via hfb
  · exact .prop _ (fun v => .ret v)
  · simp [cut, n]
  · rcases ho o h with rfl | rfl | ⟨k, rfl⟩ | rfl
    · exact trivial
    · exact ⟨fun look h => by simp at h, Plain.via hsrc, .inl rfl⟩
    · refine Via.act _ _ trivial (keeps_src 0 0 _ (fun _ => by simp [n])) (fun x => ?_)
      cases x
      · exact .throw _
      · exact .ret _
    · exact Via.value (R := P1)

-- `fallback_plain`, `plain_mutation`: a fallback of a prop that is not bindable is a plain object
def g2 : Graph Prim := { N := N, decl := fun _ => .expr (fallbackFn false (literal false fs)), eff := fun _ => (getC (.der 0)).andThen .ret, nEff := 1 }
def w2 : W Prim := runH g2 u (start [n 1] all) [fl]
def isPlain (w : W Prim) (v : Cmp Prim) : Bool := match v with
  | .ok (.obj a) => match w.st.heap[a]? with | some (.plain _) => true | _ => false
  | _ => false
def isProxy (w : W Prim) (v : Cmp Prim) : Bool := match v with
  | .ok (.obj a) => match w.st.heap[a]? with | some (.proxy _ _) => true | _ => false
  | _ => false
#guard isPlain w2 (w2.st.d.cur (.der 0))
-- `fallback_proxied`, `deep_literal`, `proxy_mutation`: the fallback of `c` is a state proxy with the properties `x` and `y`
example : (Lit.obj fs).Distinct := by simp [fs, Lit.Distinct, Fields.Distinct, Fields.keys]
#guard isProxy (after [fl]) ((after [fl]).st.d.cur (.der 3))
/-- The assignment `c.x = 10` to the fallback object. -/
def setX : HOp Prim := .op (.handler (actV (.get true (.der 3)) (fun o => .act (.setProp o "x" (n 10)) Code.done)))
#guard (after [fl, setX]).eruns 3 = 1 ∧ (after [fl, setX, fl]).eruns 3 = 2 ∧
  ((after [fl, setX, fl]).edeps 3).any (fun dp => decide (dp.val = .ok (n 10)))

-- `array_proxied`, `array_push`: the fallback of a bindable prop is `[1, { z: 2 }]`; effect 0 reads `length`, effect 1 the element 2, effect 2 the element 0
def num (k : Nat) : Prim := .num k
def fa : Fields Prim := array num [.val (n 1), .obj (.cons "z" (.val (n 2)) .nil)] 2
def g3 : Graph Prim :=
  { N := N, decl := fun _ => .expr (fallbackFn true (literal true fa)),
    eff := fun e => (getC (.der 0)).andThen (fun o => (Code.act (.prop o (if e = 0 then "length" else if e = 1 then "2" else "0")) Code.done).andThen .ret), nEff := 3 }
def w3 : W Prim := runH g3 u (start [n 1] all) [fl]
def pushed : W Prim := (HOp.op (.handler (actV (.get true (.der 0)) (fun o => pushC num o 2 (n 5) .ret)))).run g3 u w3
example : ∀ l ∈ ([.val (n 1), .obj (.cons "z" (.val (n 2)) .nil)] : List (Lit Prim)), l.Distinct := by
  intro l h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp [Lit.Distinct, Fields.Distinct, Fields.keys]
def last (w : W Prim) (e : Nat) : List (Cmp Prim) := ((w.edeps e).filter (fun dp => dp.sig != .der 0)).map (·.val)
#guard isProxy w3 (w3.st.d.cur (.der 0)) ∧ last w3 0 = [.ok (n 2)] ∧ last w3 1 = [.ok .undef] ∧ last w3 2 = [.ok (n 1)]
#guard (let w := (fl.run g3 u pushed); (w.eruns 0, w.eruns 1, w.eruns 2) = (2, 2, 1) ∧ last w 0 = [.ok (n 3)] ∧ last w 1 = [.ok (n 5)])
-- the hypotheses of `array_push` on the values: the length and the element change
#guard jsEq g3.N.toPrimOracle (.prim (num 3)) (n 2) = false ∧ jsEq g3.N.toPrimOracle (n 5) .undef = false

-- `local_reader_reruns`, `local_reader_fallback`: effect 1 reads the written prop `y`; the parent changes the value, and then the fallback is in use and changes
#guard (let w := after [fl]; let w' := after [fl, setOp 0 (n 6), fl]
  settledB w' ∧ w'.st.d.asg 2 = false ∧ (w.edeps 1).any (fun dp => dp.sig == .der 2 && decide (dp.val = .ok (n 5))) ∧ w.eruns 1 = 1 ∧ w'.eruns 1 = 2)
#guard (let w := after [setOp 0 .undef, fl, setOp 1 (n 70), fl]
  settledB w ∧ w.st.d.asg 2 = false ∧ XM.freshB w.st.d (.der 1) ∧ w.st.d.cur (.der 1) = .ok (n 70) ∧
  (w.edeps 1).any (fun dp => dp.sig == .der 2 && decide (dp.val = .ok (n 70))))

-- `bind_undefined_iff`, `unbound_init`, `bound_read`: `c` is bound; its value is `undefined` in the second state
#guard (boundOf g.N (upd g) .effect u Rc (makeD 3 (after []).st) {}).1.toOption = some true
def OB : PropsObj Prim := .layers [.static [("c", .accessor (getC (.src 2)) (fun _ => .ret .undef))]]
def Rb' : Ref Prim := dc.ref OB
def initB (w : W Prim) : Init Prim := initProp g.N (upd g) .effect u Rb' false w.st {}
#guard (initB (after [])).setter = true ∧ (initB (after [])).out.res = .ok .undef
#guard (match (initB (after [setOp 2 .undef])).out.res with | .error (.obj _) => true | _ => false) = true
#guard (boundOf g.N (upd g) .effect u Rb' (makeD 3 (after []).st) {}).1.toOption = some true
example : lastDef [("c", Def.accessor (getC (P := Prim) (.src 2)) (fun _ => .ret .undef))] "c" = some (.accessor (getC (.src 2)) (fun _ => .ret .undef)) := rfl
-- `bound_read_after`: the component writes the bound prop, and no [[Local]] is left; `unbound_after`: without `bind:` it is left
def Rw : Ref Prim := { Rb' with loc := some 4 }
#guard (Rw.after (initProp g.N (upd g) .effect u Rw true (after []).st {})).loc = none
def Ru : Ref Prim := { Rw with props := .layers [.static [("c", .getter (getC (.src 2)))]] }
#guard (Ru.after (initProp g.N (upd g) .effect u Ru true (after []).st {})).loc = some 4
-- `bound_read_proxy`: a state proxy as the props object, with the key `c`
def Rp : Ref Prim := dc.ref (.proxy (fun k => if k = "c" then 2 else 4))
#guard (after []).st.d.sval 2 = n 8 ∧ (boundOf g.N (upd g) .effect u Rp (makeD 3 (after []).st) {}).1.toOption = some true ∧ res Rp (after []) = .ok (n 8)

end SvelteReactivity.Pkg06Props04.Examples
