/-
  Annex D.1, package 05-derived-effects-02: the hypotheses of the theorems of `Pkg05DerivedEffects02*.lean` are
  satisfiable, and hold in histories of small programs in which something happens; and the machine gives
  the results of the examples of sec-derived-runtime-client and sec-derived-override.
-/
import SvelteReactivity.Pkg05DerivedEffects02Command

namespace SvelteReactivity.Pkg05DerivedEffects02.Examples

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg05DerivedEffects02.Cmd

/-- Completions are compared structurally. -/
instance decCmp : DecidableEq (Cmp Prim)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

abbrev C := Code Prim
abbrev V := JV Prim

def n (k : Int) : V := .prim (.num k)

/-- The parity of an integer. -/
def par : V → V
  | .prim (.num k) => n (k % 2)
  | v => v

/-- `get s`, continuing with the value and rethrowing an exception. -/
def rd (s : Sig) (k : V → C) : C := .act (.get true s) (fun r => match r with | .ok v => k v | .error x => .throw x)
/-- An operation whose value is passed on. -/
def act (a : Act Prim) (k : V → C) : C := .act a (fun r => match r with | .ok v => k v | .error x => .throw x)

/-- The program of the examples:
  * `d0 = $derived(s0 % 2)`, `d1 = $derived(d0)`, `d2 = $derived.by(() => { throw s0 })`;
  * `d3` returns `NaN`, `d4` a new object, `d5` the zero `-0` if `s0` is not `0` and `+0` otherwise, each after a read of `s0`;
  * `d6 = $derived.by(5)`; `d7` writes `s1` after a read of `s0`;
  * `d8 = $derived.by(() => { s0; return $state({ a: 0 }) })`; `d9 = $derived(s0)`, which nothing reads;
  * effect 0 reads `d0`; effect 1 reads `d8.a`, and effect 2 reads `d4.a`. -/
def g : Graph Prim :=
  { N := N
    decl := fun d => match d with
      | 0 => .expr (rd (.src 0) (fun v => .ret (par v)))
      | 1 => .byFn (rd (.der 0) .ret)
      | 2 => .byFn (rd (.src 0) .throw)
      | 3 => .byFn (rd (.src 0) (fun _ => .ret (.prim .nan)))
      | 4 => .byFn (rd (.src 0) (fun _ => act (.obj [("a", n 1)]) .ret))
      | 5 => .byFn (rd (.src 0) (fun v => .ret (.prim (if v = n 0 then .num 0 else .nzero))))
      | 6 => .byVal (n 5)
      | 7 => .byFn ((rd (.src 0) .ret).andThen (fun v => .act (.set 1 v) Code.done))
      | 8 => .byFn (rd (.src 0) (fun _ => act (.obj [("a", n 0)]) (fun o => act (.state o) .ret)))
      | _ => .byFn (rd (.src 0) .ret)
    eff := fun e => match e with
      | 0 => rd (.der 0) .ret
      | 1 => rd (.der 8) (fun o => act (.prop o "a") .ret)
      | _ => rd (.der 4) (fun o => act (.prop o "a") .ret)
    nEff := 3 }

def decls : List (Op Prim) := (List.range 10).map .declare
def write (i : Nat) (v : V) : Op Prim := .handler (.act (.set i v) Code.done)

/-- The state after the declarations, then the operations `ops`. -/
def after (ops : List (Op Prim)) : W Prim := runOps g (W.init [n 0, n 0]) (decls ++ ops)

/-- Every such state is reachable, so it satisfies the hypothesis `WInv` of the theorems. -/
example (ops : List (Op Prim)) : WInv g.N (after ops) := Reachable.inv ⟨_, _, rfl⟩

def unchanged (d : Nat) (a b : W Prim) : Bool := (a.st.d.deps d).all (fun e => b.st.d.curVer e.sig = a.st.d.curVer e.sig)

-- `memo`, `memo_value`: `s0` changes from 0 to 2, `d0` is evaluated again to an equal value, and `d1` is not evaluated
#guard (let w1 := after [readOp 1]; let w2 := runOps g w1 [write 0 (n 2), readOp 1]
  (w1.st.made 1 && unchanged 1 w1 w2 && w2.st.cuts 1 == w1.st.cuts 1 && w2.st.asn 1 == w1.st.asn 1 &&
    w2.st.d.runs 0 == 2 && w2.st.d.runs 1 == 1) : Bool)
-- `changed_dependency_reruns`: with 3 it changes, and `d1` is evaluated
#guard (let w1 := after [readOp 1]; let w2 := runOps g w1 [write 0 (n 3), readOp 1]
  (!(unchanged 1 w1 w2) && w2.st.d.runs 1 == 2) : Bool)
-- `error_thrown`: the read of `d2` throws the value of `s0`; the second read does not evaluate it
#guard ((readOp 2).run g (after [])).2 = .error (n 0) ∧ (after [readOp 2]).st.d.runs 2 = 1 ∧
  (after [readOp 2]).st.last 2 = some (.error (n 0)) ∧ (after [readOp 2, readOp 2]).st.d.runs 2 = 1

-- `declare_lazy`, `first_read`, `never_read_never_evaluated`: nothing reads `d9`
#guard (after [write 0 (n 1), .flush 9, write 0 (n 2), .flush 9]).st.d.runs 9 = 0
#guard (after [readOp 9]).st.d.runs 9 = 1

theorem avoids_rd (d : Nat) (s : Sig) (k : V → C) (h : s ≠ .der d) (hk : ∀ v, (k v).Avoids d) : (rd s k).Avoids d :=
  ⟨h, fun x => by cases x; exact trivial; exact hk _⟩

theorem avoids_act (d : Nat) (a : Act Prim) (k : V → C) (h : a.Avoids d) (hk : ∀ v, (k v).Avoids d) : (act a k).Avoids d :=
  ⟨h, fun x => by cases x; exact trivial; exact hk _⟩

/-- The hypotheses of `never_read_never_evaluated` hold for `d9`. -/
example (vals : List V) (i : Nat) (v : V) : (runOps g (W.init vals) (decls ++ [write i v, .flush 9])).st.d.runs 9 = 0 := by
  refine never_read_never_evaluated g 9 (fun j _ => ?_) (fun e => ?_) vals _ (fun o ho => ?_)
  · have h0 : ∀ v : V, (Code.ret v : C).Avoids 9 := fun _ => trivial
    unfold g; dsimp only
    split
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
    · exact avoids_rd _ _ _ (by simp) (fun _ => avoids_act _ _ _ trivial (fun _ => trivial))
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
    · exact trivial
    · exact ⟨by simp [Act.Avoids], fun x => by
        cases x
        · exact trivial
        · exact ⟨trivial, fun y => by cases y <;> exact trivial⟩⟩
    · exact avoids_rd _ _ _ (by simp) (fun _ => avoids_act _ _ _ trivial (fun _ => avoids_act _ _ _ trivial (fun _ => trivial)))
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
  · unfold g; dsimp only
    split
    · exact avoids_rd _ _ _ (by simp) (fun _ => trivial)
    · exact avoids_rd _ _ _ (by simp) (fun _ => avoids_act _ _ _ trivial (fun _ => trivial))
    · exact avoids_rd _ _ _ (by simp) (fun _ => avoids_act _ _ _ trivial (fun _ => trivial))
  · simp only [decls, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ⟨a, _, rfl⟩ | rfl | rfl
    · exact trivial
    · exact ⟨trivial, fun x => by cases x <;> exact trivial⟩
    · exact trivial

-- `not_callable`, `not_callable_memo`
def isObjErr : Cmp Prim → Bool | .error (.obj _) => true | _ => false
#guard isObjErr ((readOp 6).run g (after [])).2 = true ∧ ((after [readOp 6]).st.d.deps 6).isEmpty ∧
  ((readOp 6).run g (after [readOp 6, write 0 (n 1)])).2 = ((readOp 6).run g (after [])).2

-- `effect_reruns_iff`, `derived_reruns_iff`: effect 0 and `d1` depend on `d0` alone, with its current version
#guard (let w := after [readOp 1, .flush 9]
  (w.eran 0 && !(w.edeps 0).isEmpty && (w.edeps 0).all (fun e => e.sig = .der 0 && e.ver = w.st.d.dver 0) &&
    !(w.st.d.deps 1).isEmpty && (w.st.d.deps 1).all (fun e => e.sig = .der 0 && e.ver = w.st.d.dver 0) &&
    (runOps g w [write 0 (n 2), .flush 9]).eruns 0 == 1 && (runOps g w [write 0 (n 3), .flush 9]).eruns 0 == 2) : Bool)
-- `nan_changes`, `object_changes`, `zeros_equal`
example : ∀ q, g.N.strictEq .nan q = false := fun _ => rfl
#guard (let w := after [readOp 3]; let u := upd g 3 (runOps g w [write 0 (n 1)]).st
  (u.d.runs 3 == 2 && decide (u.last 3 = some (.ok (.prim .nan))) && u.d.dver 3 != w.st.d.dver 3) : Bool)
#guard (let w := after [readOp 4]; let u := upd g 4 (runOps g w [write 0 (n 1)]).st
  (u.d.runs 4 == 2 && u.d.dval 4 != w.st.d.dval 4 && u.d.dver 4 != w.st.d.dver 4) : Bool)
#guard (let w := after [readOp 5]; let u := upd g 5 (runOps g w [write 0 (n 1)]).st
  (u.d.runs 5 == 2 && decide (u.last 5 = some (.ok (.prim .nzero))) && decide (u.d.dval 5 = some (.ok (n 0))) &&
    u.d.dver 5 == w.st.d.dver 5) : Bool)
/-- The oracle of the executable satisfies the laws of signed zeros. -/
example : SignedZeroLaws g.N.toPrimOracle := by
  refine ⟨fun p q h => ?_, rfl, rfl, by decide⟩
  change strictEq p q = true at h
  change p = q ∨ (p = .num 0 ∧ q = .nzero) ∨ (p = .nzero ∧ q = .num 0)
  cases p <;> cases q <;> simp_all [strictEq]

-- `assign_first`, `override_reset`, `override_holds`: `d1` was never evaluated; the assigned value holds while `d0` keeps its
-- value, and is discarded when it changes
#guard (after []).st.d.runs 1 = 0 ∧ (after [assignOp 1 (n 9)]).st.d.runs 1 = 1
#guard (let w1 := after [assignOp 1 (n 9)]; let r := (readOp 1).run g (runOps g w1 [write 0 (n 2)])
  (unchanged 1 w1 r.1 && decide (r.2 = .ok (n 9))) : Bool)
#guard (let w1 := after [assignOp 1 (n 9)]; let r := (readOp 1).run g (runOps g w1 [write 0 (n 3)])
  (!(unchanged 1 w1 r.1) && decide (r.2 = .ok (n 1))) : Bool)

/-- `d++`, `++d`, and so on. -/
def updateOp (d : Nat) (pre inc : Bool) : Op Prim := .handler (.act (.update d pre inc) Code.done)

-- `update_derived`: a Number, a BigInt, an exception, a Symbol
#guard ((updateOp 0 false true).run g (after [])).2 = .ok (n 0) ∧ ((updateOp 0 true true).run g (after [])).2 = .ok (n 1)
#guard ((readOp 0).run g (after [updateOp 0 false true])).2 = .ok (n 1)
#guard ((updateOp 9 false true).run g (after [write 0 (.prim (.big 4))])).2 = .ok (.prim (.big 4))
#guard ((readOp 9).run g (after [write 0 (.prim (.big 4)), updateOp 9 false true])).2 = .ok (.prim (.big 5))
#guard ((updateOp 2 false true).run g (after [])).2 = .error (n 0) ∧ (after [updateOp 2 false true]).st.asn 2 = 0
#guard (after [write 0 (.prim .sym), updateOp 9 false true]).st.asn 9 = 0

/-- The object that `d` returns in state `w`. -/
def objOf (d : Nat) (w : W Prim) : Nat := match w.st.d.dval d with | some (.ok (.obj a)) => a | _ => 0

def settledB (w : W Prim) : Bool := (List.range g.nEff).all (fun e => w.eran e && (w.edeps e).all (fun dp =>
  XM.freshB w.st.d dp.sig && w.st.d.curVer dp.sig == dp.ver))

-- `round_settles`, `plain_not_reactive`: the object that `d4` returned is plain and effect 2 read its property; `proxy_reactive`:
-- `d8` returned a state proxy, and effect 1 depends on the source of its property
#guard (let w := after [.flush 9]; let a := objOf 4 w
  let w1 := runOps g w [.handler (.act (.setProp (.obj a) "a" (n 7)) Code.done), .flush 9]
  (settledB w && (match w.st.heap[a]? with | some (.plain _) => true | _ => false) && w1.eruns 2 == w.eruns 2 &&
    w1.st.d.runs 4 == w.st.d.runs 4) : Bool)
#guard (let w := after [.flush 9]; let a := objOf 8 w
  let w1 := runOps g w [.handler (.act (.setProp (.obj a) "a" (n 7)) Code.done), .flush 9]
  (match w.st.heap[a]? with
    | some (.proxy ver keys) => match propSrc ver keys "a" with
      | some i => decide (i < w.st.nsrc) && (w.edeps 1).any (fun dp => dp.sig = .src i)
      | none => false
    | _ => false) && w1.eruns 1 == w.eruns 1 + 1 && w1.st.d.runs 8 == w.st.d.runs 8)

-- `write_rejected`, `unsafe_completion`, `evaluation_writes_nothing`: `d7` throws, and `s1` keeps its value
#guard (let r := (readOp 7).run g (after [write 0 (n 4)])
  (match r.2 with | .error (.obj a) => decide (r.1.st.heap[a]? = some (.err "state_unsafe_mutation")) | _ => false) &&
    decide (r.1.st.d.sval 1 = n 0))
/-- `Pre` holds when an evaluation starts, in every reachable state, and there `s1` is state that existed. -/
example (ops : List (Op Prim)) (hsrc : 1 < (after ops).st.nsrc) :
    step g.N (upBelow g 7) (.derived 7) (.set 1 (n 3)) (after ops).st {} =
      throwErr "state_unsafe_mutation" (after ops).st {} :=
  write_rejected _ (Pre.start _ (Reachable.inv ⟨_, _, rfl⟩ : WInv g.N (after ops)).st (Nat.le_refl _)) _ hsrc
#guard 1 < (after []).st.nsrc
/-- `unsafe_read` applies to `d7` in every reachable state in which `s1` exists: a read that evaluates it throws. -/
example (ops : List (Op Prim)) (hd : (after ops).st.made 7 = true) (hsrc : 1 < (after ops).st.nsrc)
    (hr : (readSt g 7 (after ops).st).d.runs 7 ≠ (after ops).st.d.runs 7) :
    let o := readSig (upd g) .effect true (.der 7) (after ops).st {}
    (∃ x, o.res = .error (.obj x) ∧ o.st.heap[x]? = some (.err "state_unsafe_mutation")) ∨
    (∃ s x, Grows (after ops).st s ∧ (exec g.N (upBelow g 7) (.derived 7) (rd (.src 0) .ret) s {}).res = .error x ∧
      o.res = .error x) :=
  unsafe_read g true (Reachable.inv ⟨_, _, rfl⟩ : WInv g.N (after ops)).st {} 7 hd rfl _ _ rfl (fun _ => hsrc) hr
#guard (after []).st.made 7 ∧ (readSt g 7 (after []).st).d.runs 7 = 1

-- `server_update`: on the server, `d++` for the string `7` gives 7 and then 8, also after a write to the state
def srv : Server.Srv Prim := ⟨fun _ => .prim (.str "7"), fun _ => none, fun _ => none⟩
def srvFn (_ : Nat) (s : Server.Srv Prim) : Cmp Prim := .ok (s.sval 0)
#guard (let u := Server.update N srvFn (fun _ => false) 0 false true srv
  (match u.1 with | .ok v => decide (v = n 7) | _ => false) &&
    (match (Server.read srvFn (fun _ => false) 0 (Server.write 0 (n 1) u.2)).1 with | .ok v => decide (v = n 8) | _ => false))

end SvelteReactivity.Pkg05DerivedEffects02.Examples
