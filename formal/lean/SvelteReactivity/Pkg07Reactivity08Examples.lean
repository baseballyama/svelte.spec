/-
  Annex D.1, package 07-reactivity-08: programs and states that satisfy the hypotheses of the theorems of the
  `Pkg07Reactivity08` modules, so that none of them holds vacuously.
-/
import SvelteReactivity.Pkg07Reactivity08Command
import SvelteReactivity.Pkg05DerivedEffects02Examples

namespace SvelteReactivity.Pkg07Reactivity08.Examples

section untracked
open SvelteReactivity.Pkg05DerivedEffects07

abbrev Prog := Pkg05DerivedEffects07.Prog
abbrev St := Pkg05DerivedEffects07.St
abbrev init := Pkg05DerivedEffects07.init
abbrev steps := Pkg05DerivedEffects07.steps

def f (p : Prog) : Pkg05DerivedEffects07.Val := .fn fun _ => p
/-- `return;` -/
def done : Prog := .ret (.prim .undef)

/-- `s0; untrack(() => { untrack(() => s1); s2; d0 }); s3`, where `d0 = $derived(s1)`. -/
def effP : Prog := .read (.src 0) fun _ => untrack (f (untrack (f (.read (.src 1) fun _ => done)) fun _ =>
  .read (.src 2) fun _ => .read (.der 0) fun _ => done)) fun _ => .read (.src 3) fun _ => done

/-- Four state variables, `d0`, and an effect root with the effect. -/
def progA : Prog := .mkSrc (.num 0) fun _ => .mkSrc (.num 1) fun _ => .mkSrc (.num 2) fun _ => .mkSrc (.num 3) fun _ =>
  .mkDer (f (.read (.src 1) fun _ => done)) fun _ => .mkEff .root (f (.mkEff .user (f effP) fun _ => done)) fun _ => done

/-- After `progA` and its flush. -/
def stA : St := steps 40 [.run progA, .job] init
theorem reachA : Pkg05DerivedEffects07.Reach 40 stA := ⟨_, rfl⟩

/-- The effect depends on `s0` and `s3`, and `d0` on `s1`: `dependency_origin` speaks about something. -/
example : (stA.effs 1).dead = false ∧ (stA.effs 1).deps = [⟨.src 0, 0⟩, ⟨.src 3, 0⟩] ∧
    (stA.ders 0).deps = [⟨.src 1, 0⟩] := by decide +kernel

/-- The number of the first read of `s2` in the log. -/
def at2 : Nat := stA.log.findIdx (fun ev => decide (ev = .read (.src 2)))
/-- The number of the start of the outer call of `untrack`. -/
def atU : Nat := stA.log.findIdx (fun ev => decide (ev = .enter .untrack .plain))

/-- `no_reaction`, `inner_unique`, `read_invisible`: the read of `s2`, after the inner call of `untrack`. -/
theorem innerA : Inner (stA.log.take at2) (stA.log.take atU) .untrack := by
  refine ⟨.plain, [] ++ (.enter .untrack .plain :: ([] ++ [.read (.src 1)]) ++ [.leave (.value false)]), by decide +kernel, ?_⟩
  exact .exec .nil (.ev .nil rfl)
example : (∀ e, (stA.effs e).dead = false →
    (stA.effs e).deps.map Dp.rd = (view (stA.log.take at2 ++ stA.log.drop (at2 + 1))).last e) :=
  (no_reaction reachA (s := .src 2) (b := stA.log.drop (at2 + 1)) (by decide +kernel) innerA rfl).1

/-- `nested_log`: the run of the effect is the innermost execution before the outer call. -/
example : ∃ l1, Inner (stA.log.take atU) l1 (.effect 1 1) ∧ (Fr.effect 1 1).isReaction (view l1).kind = true := by
  refine ⟨stA.log.take (atU - 2), ⟨.plain, [.read (.src 0)], by decide +kernel, .ev .nil rfl⟩, by decide +kernel⟩
example : let k := stA.log.take atU ++ .enter .untrack .plain :: ([] ++
      (.enter .untrack .plain :: [.read (.src 1)] ++ [.leave (.value false)]) ++ [.read (.src 2)]) ++ [.leave (.value false)]
    (view k).maker (.src 3) ≠ (view k).cur.ar := by decide +kernel

/-- `untracked_derived`: `s1 = 5` makes `d0` stale; a read by an event handler evaluates it again, and changes nothing else. -/
def stW : St := steps 40 [.run (.write 1 (.num 5) fun _ => done)] stA
example : Calm stW (go 9 (.get .top (.der 0)) stW).1 ∧ (go 9 (.get .top (.der 0)) stW).2 = .ok (.val (.prim .undef)) ∧
    ((stW.ders 0).deps = [⟨.src 1, 0⟩] ∧ ((go 9 (.get .top (.der 0)) stW).1.ders 0).deps = [⟨.src 1, 1⟩]) := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel, by decide +kernel⟩

/-- `untrack_result`, `untrack_restores`: in a run of a reaction, `untrack` of a function that returns 7 and of one that throws. -/
def cE : Ctx := ctxE .top 1 .user stA.nr
example : (go 9 (.exec (ctxU cE) (bodyOf (f (.ret (.prim (.num 7)))) ⟨.undef, []⟩)) (stA.emit (.enter .untrack ⟨.undef, []⟩))).2 =
    .ok (.val (.prim (.num 7))) := rfl
example : (go 9 (.exec (ctxU cE) (bodyOf (f (.throw (.user (.num 7)))) ⟨.undef, []⟩)) (stA.emit (.enter .untrack ⟨.undef, []⟩))).2 =
    .error (.user (.num 7)) := rfl
example : 0 < stA.ns ∧ cE.tracks = true ∧ stA.maker (.src 0) ≠ cE.ar ∧ stA.isDead cE.ae = false := by decide +kernel

theorem deps_cases {p : Dp} (h : p ∈ (stA.effs 1).deps) : p = ⟨.src 0, 0⟩ ∨ p = ⟨.src 3, 0⟩ := by
  rw [show (stA.effs 1).deps = [⟨.src 0, 0⟩, ⟨.src 3, 0⟩] by decide +kernel] at h
  simpa using h

/-- `untracked_inv`, `write_reaches_iff`: the effect is up to date; a handler reads `s0`, `s1` and `d0`; -/
theorem freshA : EffFresh stA 1 := by
  refine ⟨by decide +kernel, fun p hp => ⟨1, ?_⟩⟩
  rcases deps_cases hp with rfl | rfl <;> exact ⟨by decide +kernel, nofun⟩
def readAll : Prog := .read (.src 0) fun _ => .read (.src 1) fun _ => .read (.der 0) fun _ => done
/-- Of the signals that the effect uses, only sources matter for `Kept`. -/
theorem keptA {st' : St} (h0 : st'.ver (.src 0) = 0) (h3 : st'.ver (.src 3) = 0) : ∀ q ∈ (stA.effs 1).deps, Kept stA st' q := by
  intro q hq s _ ho
  rcases deps_cases hq with rfl | rfl <;> cases ho with
  | here h => cases h; first | (rw [h0]; decide +kernel) | (rw [h3]; decide +kernel)
  | der h => cases h
example : (go 9 (.exec .top readAll) stA).1.bad = false ∧ ((go 9 (.exec .top readAll) stA).1.effs 1).dead = false ∧
    ∀ q ∈ (stA.effs 1).deps, Kept stA (go 9 (.exec .top readAll) stA).1 q :=
  ⟨by decide +kernel, by decide +kernel, keptA (by decide +kernel) (by decide +kernel)⟩
/-- The code may write other sources, state that it creates, and create effects. -/
def busy : Prog := .write 2 (.num 9) fun _ => .mkSrc (.num 1) fun i => .write i (.num 2) fun _ =>
  .mkEff .root (f (.mkEff .user (f (.read (.src 1) fun _ => done)) fun _ => done)) fun _ => done
example : (go 9 (.exec .top busy) stA).1.bad = false ∧ (go 9 (.exec .top busy) stA).1.wc ≠ stA.wc ∧
    ((go 9 (.exec .top busy) stA).1.effs 1).dead = false ∧ ∀ q ∈ (stA.effs 1).deps, Kept stA (go 9 (.exec .top busy) stA).1 q :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, keptA (by decide +kernel) (by decide +kernel)⟩
/-- `equal_write`, `unequal_write`. -/
example : 0 < stA.ns ∧ mayWrite .top 0 stA = true ∧ stA.sval 0 = .num 0 ∧ Armed stA :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => absurd h (by decide +kernel)⟩
/-- a write to `s0` reaches it, and one to `s1` does not. -/
example : Reaches stA 0 1 ∧ ¬ Reaches stA 1 1 := by
  refine ⟨⟨⟨.src 0, 0⟩, by decide +kernel, .src rfl⟩, ?_⟩
  rintro ⟨p, hp, hu⟩
  rcases deps_cases hp with rfl | rfl <;> cases hu <;> rename_i h <;> cases h
/-- **The limit of `untracked_inv`**: the effect must be up to date before the read. `d = $derived(s)`, an effect reads `d`, and an event
  handler performs `s = 2; [read d;] s = 1`. Without the read, the flush evaluates `d` once, to the value that it had, and the effect does not
  run again; with it, `d` changes twice (step 2 of sec-setderivedvalue), and the effect runs again. So the read of a stale
  derived is no dependency, but it can be the reason for a run (tests/suite/90-formal-pkg-07-reactivity-08/stale-derived). -/
def progS : Prog := .mkSrc (.num 1) fun _ => .mkDer (f (.read (.src 0) fun r => match r with
    | .ok v => .ret (.prim v)
    | .error x => .throw x)) fun _ =>
  .mkEff .root (f (.mkEff .user (f (.read (.der 0) fun _ => done)) fun _ => done)) fun _ => done
def runs1 (st : St) : Nat := st.log.countP fun ev => match ev with | .enter (.effect 1 _) _ => true | _ => false
example :
    runs1 (steps 40 [.run progS, .job, .run (.write 0 (.num 2) fun _ => .write 0 (.num 1) fun _ => done), .job] init) = 1 ∧
    runs1 (steps 40 [.run progS, .job, .run (.write 0 (.num 2) fun _ => .read (.der 0) fun _ => .write 0 (.num 1) fun _ => done), .job]
      init) = 2 := by decide +kernel
/-- `untracked_inv_derived`. -/
example : Fresh stA (stA.dp 0) := by
  refine ⟨2, by decide +kernel, fun d hd => ?_⟩
  cases hd
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun q hq => ?_⟩
  rw [show (stA.ders 0).deps = [⟨.src 1, 0⟩] by decide +kernel] at hq
  rw [List.mem_singleton.mp hq]
  exact ⟨by decide +kernel, nofun⟩

/-- `callback_no_rerun`: after the flush no effect has anything to do; the handler changes nothing. -/
example : Pkg05DerivedEffects07.Settled stA := by
  intro e he
  have he : e < 2 := he
  match e, he with
  | 0, _ => exact .inr (.inr ⟨by decide +kernel, fun p hp => by
      rw [show (stA.effs 0).deps = [] by decide +kernel] at hp; cases hp⟩)
  | 1, _ => exact .inr (.inr freshA)
example : Calm stA (hostCall 9 readAll stA) := ⟨by decide +kernel, by decide +kernel⟩

end untracked

section proxies
open SvelteReactivity.StateExt

/-- An empty memory, Untracking being false. -/
def h0 : H Nat := ⟨[], [], 1, none, 0, false, [], [], [], []⟩
/-- `stateExt_nested`: after `untrack(() => { throw ... })` (here: a function that reads a source and throws), a read is a Get;
  inside `untrack` it is not. -/
def m0 : M Nat Unit := fun h => .peek 0 (fun _ => .ret (.err .typeError h))
example : ((M.getS 0 ((StateExt.untrack m0 h0).exec (fun _ _ _ => false) (fun _ => .missing)).1.mem).exec (fun _ _ _ => false)
    (fun _ => .missing)).2.1 = [.get 0] :=
  stateExt_nested m0 0 h0 _ _ _ rfl (by simp [StateExt.untrack, m0, h0, Prg.exec, Prg.bind, Res.mem]) _
end proxies

section equality
open SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02 SvelteReactivity.Pkg05DerivedEffects02.Examples
open SvelteReactivity.Pkg07Reactivity08.Equality (VOp runV stored assignVar VReach)
open SvelteReactivity.Pkg05DerivedEffects02.Cmd (N)

abbrev P2 := Pkg05DerivedEffects02.Cmd.Prim

/-- `d0 = $derived(s0 % 2)`, `d1 = $derived.by(() => { s0; return NaN })`; effect 0 reads `s0`, effect 1 `d0`, effect 2 `d1`. -/
def gE : Pkg05DerivedEffects02.Graph P2 :=
  { N := N
    decl := fun d => match d with
      | 0 => .expr (rd (.src 0) (fun v => .ret (par v)))
      | _ => .byFn (rd (.src 0) (fun _ => .ret (.prim .nan)))
    eff := fun e => match e with
      | 0 => rd (.src 0) .ret
      | 1 => rd (.der 0) .ret
      | _ => rd (.der 1) .ret
    nEff := 3 }

def start (v : V) : W P2 := runV gE (W.init [v]) [.base (.declare 0), .base (.declare 1), .base (.flush 9)]
theorem start_reach (v : V) : VReach gE (start v) := ⟨_, _, rfl⟩
/-- The hypothesis `WInv` of the theorems. -/
example (v : V) : WInv gE.N (start v) := (start_reach v).inv

-- `same_write`, `same_write_flush`: `s0 = 1` when `s0` is 1; no effect has anything to do before it. The value of the
-- variable is no object, so `Exists` holds.
#guard ((start (n 1)).st.d.sval 0 = n 1 ∧ jsEq N.toPrimOracle (stored true (n 1) (start (n 1)).st).2 (n 1) = true ∧
  (List.range 3).map (start (n 1)).eruns = [1, 1, 1])
example (st : Pkg05DerivedEffects02.St P2) (h : st.d.sval 0 = n 1) : Equality.Exists st (st.d.sval 0) := by
  intro a ha; rw [h] at ha; cases ha
-- `other_write`: `s0 = 3`; effects 0 and 2 run again, effect 1 does not (`d0` is still 1); `s0 = 4`: all do
#guard ((List.range 3).map (runV gE (start (n 1)) [.assign true 0 (n 3), .base (.flush 9)]).eruns = [2, 1, 2] ∧
  (List.range 3).map (runV gE (start (n 1)) [.assign false 0 (n 4), .base (.flush 9)]).eruns = [2, 2, 2])
#guard ((start (n 1)).st.nsrc = 1 ∧ ((start (n 1)).edeps 0).map (·.sig) = [.src 0])
-- `derived_equality`, `nan_derived`: effect 1 depends on `d0` alone, effect 2 on `d1` alone, with its current version, and after
-- the write the next visit evaluates the derived
#guard (let w := runV gE (start (n 1)) [.assign true 0 (n 3)]
  ((w.edeps 1).all (fun e => e.sig = .der 0 ∧ e.ver = w.st.d.dver 0) && w.edeps 1 ≠ [] && w.eran 1 &&
    (Pkg05DerivedEffects02.upd gE 0 w.st).d.runs 0 == 2 && w.st.d.runs 0 == 1 &&
    decide ((Pkg05DerivedEffects02.upd gE 0 w.st).last 0 = some (.ok (n 1))) &&
    (w.edeps 2).all (fun e => e.sig = .der 1 ∧ e.ver = w.st.d.dver 1) && w.edeps 2 ≠ [] && w.eran 2 &&
    decide (w.st.d.dval 1 = some (.ok (.prim .nan))) && (Pkg05DerivedEffects02.upd gE 1 w.st).d.runs 1 == 2 &&
    decide ((Pkg05DerivedEffects02.upd gE 1 w.st).last 1 = some (.ok (.prim .nan)))) : Bool)
-- `nan_write`: `NaN` over `NaN`
example : N.strictEq .nan .nan = false := rfl
#guard ((start (.prim .nan)).st.d.sval 0 = .prim .nan ∧
  (List.range 3).map (runV gE (start (.prim .nan)) [.assign true 0 (.prim .nan), .base (.flush 9)]).eruns = [2, 2, 2] ∧
  (List.range 3).map (runV gE (start (.prim .nan)) [.assign false 0 (.prim .nan), .base (.flush 9)]).eruns = [2, 2, 2])
-- `same_override`: `d0 = 1` when it is 1
#guard ((Pkg05DerivedEffects02.upd gE 0 { (start (n 1)).st with asn := fset (start (n 1)).st.asn 0 1 }).d.dval 0 = some (.ok (n 1)))
/-- `plain_object_changes`: a plain object at address 0, and a variable that holds it. -/
example : ({ Pkg05DerivedEffects02.St.init [(.obj 0 : V)] with heap := [.plain []] }).heap[0]? = some (.plain []) ∧
    Equality.Exists { Pkg05DerivedEffects02.St.init [(.obj 0 : V)] with heap := [.plain []] } (.obj 0) :=
  ⟨rfl, fun a h => by cases h; exact Nat.zero_lt_one⟩

end equality

end SvelteReactivity.Pkg07Reactivity08.Examples
