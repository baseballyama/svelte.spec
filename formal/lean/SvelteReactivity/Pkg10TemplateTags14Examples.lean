/-
  Annex D.1, package 10-template-tags-14: the hypotheses of the theorems hold of the programs that the executable runs.

  * `env_still`, `env_own`, `reads_ok`, `follows_ok`, `args_mute`: for every list of objects and of functions of the input, and every debug tag whose arguments are names of the script, the hypotheses `Reads`, `Follows` and `Mute` hold: the functions of the
    input print a line and evaluate an expression, which can read state, or throw.
  * `handler_ok`: every handler of the input satisfies `Handlers`.
  * a component with two state proxies and a variable: `var_rerun`, `legacy_rerun` and `other_silent` apply to it (`Last`, `Zone`, `Inv`, `Off`); what it logs.

  Clause references: sec-renderdebugtag, sec-debug-tag-server.
-/
import SvelteReactivity.Pkg10TemplateTags14Reqs
import SvelteReactivity.Pkg10TemplateTags14Command
import SvelteReactivity.Pkg04State11Examples
import SvelteReactivity.Pkg04State09Rep

namespace SvelteReactivity.Pkg10TemplateTags14.Examples

open SvelteReactivity SvelteReactivity.Pkg04State11 SvelteReactivity.Pkg04State07 SvelteReactivity.Pkg10TemplateTags14
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg10TemplateTags14.Cmd
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg04State07.Cmd (h0 σ0)
open SvelteReactivity.Pkg04State11.Cmd (Obj Fn envOf heapOf sideOf jsOf callOf ctxOf)
open SvelteReactivity.Pkg06Props08 (changes)
open SvelteReactivity.Pkg04State08 (Ok NoSetter Settable had Differs setValY)
open SvelteReactivity.Pkg04State05 (cur)
open SvelteReactivity.Pkg04State11.Examples (env_keeps env_stays env_mute env_src fns_keep prims_keep stays_same)
open SvelteReactivity.Pkg04State06 (Prm Ev StaysAt SrcAt OwnAt EnvOwn prm_own prm_stays prm_src)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### The programs of the executable -/

section env
variable (l : List Obj) (dev : Bool) (fs : List Fn) (m s d e : Nat)

theorem still_evalE {C : Ctx PV} (hE : StillEnv C.E) (J : Js PV) (ρ : Bds PV) : ∀ e : Ex PV, StillOp (evalE C.E C.K J ρ e)
  | .prim _ | .undef | .host _ => .pure _
  | .obj _ => fun _ => trivial
  | .fld o k e => by
    refine .bind (fun w => .bind (fun v => ?_) (still_evalE hE J ρ e)) (still_evalE hE J ρ o)
    split
    · exact .bind (fun _ => .pure _) (fun h => by unfold Pkg04State05.objSet; split <;> trivial)
    · exact .pure _
  | .var x => by
    unfold evalE
    split
    · exact .pure _
    · exact .bind (fun _ => .pure _) (.getS _)
    · exact .throw _
  | .get o k => .bind (fun w => still_get hE _ _) (still_evalE hE J ρ o)
  | .has o k => .bind (fun w => .bind (fun _ => .pure _) (still_has hE _ _)) (still_evalE hE J ρ o)
  | .same a b => .bind (fun w => .bind (fun _ => .pure _) (still_evalE hE J ρ b)) (still_evalE hE J ρ a)
  | .proto e => .bind (fun w => .bind (fun _ => .pure _) .getH) (still_evalE hE J ρ e)
  | .isArr e => .bind (fun w => .bind (fun _ => .pure _) .getH) (still_evalE hE J ρ e)
  | .wrap e => by
    refine .bind (fun w => ?_) (still_evalE hE J ρ e)
    split
    · exact .pure _
    · exact .throw _
  | .create e => by
    refine .bind (fun w => ?_) (still_evalE hE J ρ e)
    split
    · exact .pure _
    · exact .throw _

/-- No function of the input performs a Set. -/
theorem env_still : ∀ n, StillEnv (envOf l dev fs n)
  | 0 => fun _ _ _ => .throw _
  | n + 1 => fun f t a => by
    show StillOp (match fs[f]? with | some f => callOf (envOf l dev fs n) l f t | none => M.pure .undef)
    split
    · rename_i g _
      unfold callOf
      refine .bind (fun _ => ?_) ?_
      · split
        · exact .throw _
        · exact still_evalE (C := ⟨envOf l dev fs n, heapOf l, sideOf l 0 0 0 0, 0⟩) (env_still n) (jsOf l) _ _
      · split
        · exact fun _ => trivial
        · exact .pure _
    · exact .pure _

theorem env_own (n : Nat) : EnvOwn (envOf l dev fs n) :=
  ⟨fns_keep l dev fs (fun E h1 h2 => prm_own ⟨h1, h2⟩) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) n,
    prims_keep l dev fs (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) n⟩

/-- A debug tag of the input: its arguments are names. -/
def tagOf (C : Ctx PV) (J : Js PV) (ρ : Bds PV) (names : List (String × Nat)) : List (Arg PV) := names.map (fun q => argOf C J ρ q.1 q.2)

theorem reads_ok (ρ : Bds PV) (names : List (String × Nat)) : Reads (ctxOf l dev fs m s d e).E (tagOf (ctxOf l dev fs m s d e) (jsOf l) ρ names) := by
  refine ⟨env_still l dev fs 8, env_stays l dev fs 8, fun a ha => ?_, fun a ha => ?_⟩ <;> obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
  · exact still_evalE (C := ctxOf l dev fs m s d e) (env_still l dev fs 8) (jsOf l) ρ (.var q.2)
  · exact prm_evalE (C := ctxOf l dev fs m s d e) (prm_stays (env_stays l dev fs 8)) (fun _ h => stays_same rfl rfl rfl rfl) (jsOf l) ρ (.var q.2)

theorem follows_ok (ρ : Bds PV) (names : List (String × Nat)) : Follows (ctxOf l dev fs m s d e) (tagOf (ctxOf l dev fs m s d e) (jsOf l) ρ names) := by
  refine ⟨env_keeps l dev fs 8, env_own l dev fs 8, fun a ha => ?_, fun a ha => ?_, (reads_ok l dev fs m s d e ρ names).argStays⟩ <;> obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
  · exact prm_evalE (C := ctxOf l dev fs m s d e) (prm_src (env_src l dev fs 8)) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (jsOf l) ρ (.var q.2)
  · exact prm_evalE (C := ctxOf l dev fs m s d e) (prm_own (env_own l dev fs 8)) (fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (jsOf l) ρ (.var q.2)

/-- The hypotheses of `uncloneable_logged` and `production_silent`. -/
theorem args_mute (ρ : Bds PV) (names : List (String × Nat)) : ∀ a ∈ tagOf (ctxOf l dev fs m s d e) (jsOf l) ρ names, Ev MuteAt a.read := fun a ha => by
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
  exact prm_evalE (C := ctxOf l dev fs m s d e) (prm_mute (env_mute l dev fs 8)) (fun _ _ => rfl) (jsOf l) ρ (.var q.2)

/-- Every handler of the input keeps the state proxies and the signals. -/
theorem handler_ok (ρ : Bds PV) (q : Line) : Ev StaysAt (handler (ctxOf l dev fs m s d e) (jsOf l) ρ q) := by
  have L := prm_stays (env_stays l dev fs 8)
  have hA : ∀ o : HObj PV, Ev StaysAt (allocObj o) := fun _ h => stays_same rfl rfl rfl rfl
  have hE : ∀ x, Ev StaysAt (evalE (ctxOf l dev fs m s d e).E (ctxOf l dev fs m s d e).K (jsOf l) ρ x) := prm_evalE (C := ctxOf l dev fs m s d e) L hA (jsOf l) ρ
  have hS : ∀ s v, Ev StaysAt (Pkg06Props06.setSafe (ctxOf l dev fs m s d e).E.O s v : M PV Unit) := fun s v h _ => by dsimp only; split <;> exact .refl h
  refine L.bind (fun _ => L.pure _) ?_
  cases q with
  | runes q =>
    exact prm_evalStm (C := ctxOf l dev fs m s d e) L hA (jsOf l) (fun _ h => stays_same rfl rfl rfl rfl) (fun _ h => .refl h)
      (fun {_ _ m f g} hm hf hg h => Prg.All.bind (fun r hr => by
        cases r with
        | ok a h' => exact Prg.All.imp (fun _ k => hr.trans k) _ (hf a h')
        | err x h' => exact Prg.All.imp (fun _ k => hr.trans k) _ (hg x h')) _ (hm h))
      _ (fun _ => True) (fun _ _ _ => trivial) (fun ign _ v => stays_snapshot (C := ctxOf l dev fs m s d e) (env_stays l dev fs 8) _ v) q [] ρ trivial
  | decl x e => exact L.bind (fun _ => L.bind (fun _ => L.pure _) (.newSrc _ _)) (hE e)
  | asg x e =>
    refine L.bind (fun _ => ?_) (hE e)
    split
    · exact L.bind (fun _ => L.pure _) (hS _ _)
    · exact L.typeError
  | mutate x k e =>
    refine L.bind (fun _ => ?_) (hE e)
    split
    · refine L.bind (fun _ => ?_) (stays_untrack (L.bind (fun _ => L.pure _) (L.getS _)))
      split
      · exact L.bind (fun _ => L.bind (fun _ => L.pure _) (hS _ _)) (L.objSet _ _ _)
      · exact L.typeError
    · exact L.typeError
end env

/-! ### A component -/

/-- %Object.prototype%, %Array.prototype%, %Map.prototype%, %Set.prototype%, %Date.prototype% and %EventTarget.prototype%, and a function. -/
def objs : List Obj := [{ host := {} }, { host := { proto := some (.ext 0), arr := true } }, { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 0) } }, { host := { proto := some (.ext 0) } },
  { host := { proto := some (.ext 0), call := true } }]

/-- The context, in development mode. -/
def C : Ctx PV := ctxOf objs true [] 2 3 4 5

/-- The memory after `let p = $state({ v: 1 }); let b = $state({ v: 1 }); let count = $state(1);`: the state proxies 0 and 1 have the [[Version]]s 1 and 2, and the variables the signals 3, 4 and 5. -/
def h2 : H PV := { h0 with objs := [.ord false [(.str "v", .prim (.num 1))] 0, .ord false [(.str "v", .prim (.num 1))] 0], prx := [⟨.ho 0, [], 1, false, 0⟩, ⟨.ho 1, [], 2, false, 0⟩], nsrc := 6 }

def σ2 : Nat → SV PV := fun n => match n with | 1 => .ver 0 | 2 => .ver 0 | 3 => .js (.prx 0) | 4 => .js (.prx 1) | 5 => .js (.prim (.num 1)) | _ => .unset

/-- The state before `{@debug p, count}` is instantiated. -/
def s2 : S PV := S.init h2 σ2

def ρ : Bds PV := [(0, .ref 3), (1, .ref 4), (2, .ref 5)]
def args : List (Arg PV) := tagOf C (jsOf objs) ρ [("p", 0), ("count", 2)]

theorem reads : Reads C.E args := reads_ok objs true [] 2 3 4 5 ρ _
theorem follows : Follows C args := follows_ok objs true [] 2 3 4 5 ρ _

theorem prx_h2 {i : Nat} {r : PR PV} (h : prxAt h2 i = some r) : r = ⟨.ho 0, [], 1, false, 0⟩ ∨ r = ⟨.ho 1, [], 2, false, 0⟩ := by
  match i with
  | 0 => cases h; exact .inl rfl
  | 1 => cases h; exact .inr rfl
  | i + 2 => cases h

theorem srcs : SrcsOk h2 := by
  refine ⟨fun i r h ks hk => ?_, fun i r h => ?_, fun i r h => ?_⟩ <;> rcases prx_h2 h with rfl | rfl <;> first | cases hk | decide

/-- The object of `{@debug p, count}` is what the theorem `mount_logs` says, and the snapshots are at the addresses 2 and 3 of the memory. -/
example : ((mount C .runes args s2).2.log.map (fun en => (en.tag, en.obj, en.mem.objs[2]?))) =
    [(0, [(.str "p", .ho 2), (.str "count", .prim (.num 1))], some (.ord false [(.str "v", .prim (.num 1))] 0))] := by decide +kernel

theorem mounted (md : Mode) : (mount C md args s2).1 = none := by cases md <;> decide +kernel

/-- `Last`: the debug tag has run. -/
theorem last (md : Mode) : ∃ t l B h1, t.args = args ∧ Last C md (mount C md args s2).2 0 t h2 σ2 l B h1 ∧ DerOk (mount C md args s2).2 ∧ ReadsAll C (mount C md args s2).2 := by
  have hd : DerOk s2 := fun _ h => by cases h
  obtain ⟨en, t, l, B, _, _, h1, h2, _⟩ := mount_last (C := C) (md := md) (args := args) (s := s2) hd reads (mounted md)
  obtain ⟨h3, h4, _⟩ := mount_ready (C := C) (md := md) hd reads (fun _ _ h => by simp [s2, S.init] at h) (mounted md)
  exact ⟨t, l, B, en.mem, h1, h2, h3, h4⟩

/-- `count = 2`. -/
def setCount : M PV Unit := M.bind (Pkg04State05.setVarX C.E 5 false (.prim (.num 2))) (fun _ => M.pure ())

theorem setCount_ok : Handlers [setCount] := fun m hm => by
  obtain rfl := List.mem_singleton.1 hm
  have L := prm_stays (env_stays objs true [] 8)
  exact L.bind (fun _ => L.pure _) (L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (L.setSrc _ _)) (by rw [show Pkg04State05.conv C.E false (.prim (.num 2)) = proxify C.E (.prim (.num 2)) from rfl]; exact L.proxify _)) (L.check _))

/-- **`var_rerun` applies**: `count = 2` makes the tag log again. -/
example : Again C .runes 5 [setCount] (mount C .runes args s2).2 0 1 := by
  obtain ⟨t, l, B, h1, e, L, hd, hR⟩ := last .runes
  refine var_rerun (pre := []) (post := []) L (e ▸ follows) srcs hd hR (a := argOf C (jsOf objs) ρ "count" 2) (e ▸ List.mem_map_of_mem (a := ("count", 2)) (by simp)) (x := 5) rfl (by decide) 5 setCount_ok (fun pv h' hc => ?_) (by decide +kernel)
  have hc : (Prg.ret (.ok (.prim (.num 2)) _) : Prg (SV PV) (Res PV (XJ PV))) = .ret (.ok pv h') := hc
  cases hc
  decide +kernel

/-- **`legacy_rerun` applies**, to `count = 2` and to `p.v = 1`, which sets `p` to the same object. -/
example : Again C .legacy 5 [Pkg06Props06.setSafe C.E.O 5 (.prim (.num 2))] (mount C .legacy args s2).2 0 1 ∧ Again C .legacy 5 [Pkg06Props06.setSafe C.E.O 3 (.prx 0)] (mount C .legacy args s2).2 0 1 := by
  obtain ⟨t, l, B, h1, e, L, hd, hR⟩ := last .legacy
  have hS : ∀ s v, Handlers [(Pkg06Props06.setSafe C.E.O s v : M PV Unit)] := fun s v m hm => by
    obtain rfl := List.mem_singleton.1 hm
    exact fun h _ => by dsimp only; split <;> exact .refl h
  exact ⟨legacy_rerun (pre := []) (post := []) L (e ▸ follows) srcs hd hR (a := argOf C (jsOf objs) ρ "count" 2) (e ▸ List.mem_map_of_mem (a := ("count", 2)) (by simp)) (x := 5) rfl (by decide) 5 (hS _ _) (by decide +kernel) (by decide +kernel),
    legacy_rerun (pre := []) (post := []) L (e ▸ follows) srcs hd hR (a := argOf C (jsOf objs) ρ "p" 0) (e ▸ List.mem_map_of_mem (a := ("p", 0)) (by simp)) (x := 3) rfl (by decide) 5 (hS _ _) (by decide +kernel) (by decide +kernel)⟩

/-- `p.v = 2` and `b.v = 2`. -/
def setProp (i : Nat) : M PV Unit := Pkg04State08.setValY C.E (.prx i) (.str "v") (.prim (.num 2))

/-- **What the component logs**: `p.v = 2` makes the tag log again, once, and `b.v = 2` does not (`deep_rerun`, `other_silent`). -/
example : ((flush C .runes 5 (acts C .runes [setProp 0, setProp 0] (mount C .runes args s2).2)).2.log.map (·.tag)) = [0, 0] ∧
    ((flush C .runes 5 (acts C .runes [setProp 1] (mount C .runes args s2).2)).2.log.map (·.tag)) = [0] := by decide +kernel

/-- The state after `const d = $derived(count)`: the derived is the signal 6. -/
def s3 : S PV := newDerived (fun g => g 5) s2

/-- **`derived_rerun` applies**: after `count = 2` the derived `d` has another value, and `{@debug d}` logs again. -/
example : Again C .runes 5 [setCount] (mount C .runes (tagOf C (jsOf objs) [(3, .ref 6)] [("d", 3)]) s3).2 0 1 := by
  have hd : DerOk s3 := fun d h => by obtain rfl := List.mem_singleton.1 h; decide
  have hR : Reads C.E (tagOf C (jsOf objs) [(3, .ref 6)] [("d", 3)]) := reads_ok objs true [] 2 3 4 5 _ _
  have hF : Follows C (tagOf C (jsOf objs) [(3, .ref 6)] [("d", 3)]) := follows_ok objs true [] 2 3 4 5 _ _
  have hs3 : SrcsOk s3.h := by
    refine ⟨fun i r h ks hk => ?_, fun i r h => ?_, fun i r h => ?_⟩ <;> rcases prx_h2 (i := i) h with rfl | rfl <;> first | cases hk | decide
  have h0 : (mount C .runes (tagOf C (jsOf objs) [(3, .ref 6)] [("d", 3)]) s3).1 = none := by decide +kernel
  obtain ⟨en, t, l, B, _, _, e, L, hs⟩ := mount_last (C := C) (md := .runes) (s := s3) hd hR h0
  obtain ⟨h3, h4, _⟩ := mount_ready (C := C) (md := .runes) hd hR (fun _ _ h => by simp [s3, newDerived, s2, S.init] at h) h0
  have hseen : t.rcd.seen 6 = .js (.prim (.num 1)) := (hs 6 (by decide)).trans (by decide +kernel)
  have hcur : (acts C .runes [setCount] (mount C .runes (tagOf C (jsOf objs) [(3, .ref 6)] [("d", 3)]) s3).2).cur 6 = .js (.prim (.num 2)) := by decide +kernel
  exact derived_rerun L (e ▸ hF) hs3 h3 h4 (a := argOf C (jsOf objs) [(3, .ref 6)] "d" 3) (e ▸ List.mem_map_of_mem (a := ("d", 3)) (by simp)) (d := 6) rfl (by decide)
    (by decide +kernel) 5 setCount_ok (by rw [hseen, hcur]; decide +kernel) (by rw [hseen, hcur]; decide +kernel) (by decide +kernel)

/-- **What `{@debug f}` does with the function 6**: the logged object has the function itself, and there is one warning in development mode and none in production mode (`uncloneable_logged`, `production_silent`). -/
example : ∀ md dev, let m := mount (ctxOf objs dev [] 2 3 4 5) md [⟨"f", M.pure (.ext 6)⟩] s2
    m.1 = none ∧ m.2.log.map (·.obj) = [[(.str "f", .ext 6)]] ∧ m.2.h.warns = (if dev then [uncloneable] else []) := by
  intro md dev; cases md <;> cases dev <;> decide +kernel

/-! ### State out of reach -/

/-- The values that `p` and `count` reach: the state proxy 0 with its target, primitives, the prototypes, and the state proxies that a run creates. -/
def Reach : XJ PV → Prop
  | .undef => True
  | .prim _ => True
  | .prx i => i = 0 ∨ 2 ≤ i
  | .ho i => i = 0
  | .ext a => a < 2

theorem no_props {a : Nat} (h : a < 2) (k : PKey) : C.E.T.gop a k = none ∧ C.E.T.inh a k = none ∧ proxyOf C.E (.ext a) = none := by
  have g0 : C.K.gop 0 k = none := by unfold Heap.gop; rw [Heap.strip_self (K := C.K) (a := 0) rfl]; rfl
  have g1 : C.K.gop 1 k = none := by unfold Heap.gop; rw [Heap.strip_self (K := C.K) (a := 1) rfl]; rfl
  have c0 : C.K.chain 0 k = none := by unfold Heap.chain; rw [g0, Heap.strip_self (K := C.K) (a := 0) rfl]; rfl
  have c1 : C.K.chain 1 k = none := by unfold Heap.chain; rw [g1, Heap.strip_self (K := C.K) (a := 1) rfl]; exact c0
  match a, h with
  | 0, _ => exact ⟨g0, (show (if (C.K.gop 0 k).isSome then none else C.K.chain 0 k) = none by rw [g0, c0]; rfl), by decide +kernel⟩
  | 1, _ => exact ⟨g1, (show (if (C.K.gop 1 k).isSome then none else C.K.chain 1 k) = none by rw [g1, c1]; rfl), by decide +kernel⟩

/-- The hypotheses of `far_dep` hold for the signal 4, the variable `b`, and for the [[Version]] 2 of its state proxy: `Zone` and `Inv`. -/
theorem zone {y : Nat} (hy : y = 4 ∨ y = 2) : Zone C Reach (fun x => x = 3 ∨ x = 5) h2.prx.length σ2 y ∧ Inv C Reach (fun x => x = 3 ∨ x = 5) h2.prx.length σ2 y h2 := by
  have hs : ∀ a, a < 2 → C.S.slot a = .none ∧ C.S.iter a = none := fun a ha => by
    match a, ha with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl⟩
  constructor
  · refine ⟨trivial, fun _ => trivial, fun i h => .inr h, show 0 < 2 by decide, show 1 < 2 by decide, fun a k v w e c h hg => ?_, fun a k v w e c h hg => ?_, fun a i h hp => ?_, fun map h a l ha hl => ?_, fun a s h hs' => ?_, fun f t as _ _ => ?_, fun a f h hi => ?_⟩
    · rw [(no_props h k).1] at hg; cases hg
    · rw [(no_props h k).2.1] at hg; cases hg
    · rw [(no_props h (.str "")).2.2] at hp; cases hp
    · simp only [slotItems] at hl
      rw [(hs a ha).1] at hl
      revert hl
      cases (C.K a).pxy <;> cases map <;> intro hl <;> cases hl
    · rw [(hs a h).1] at hs'; cases hs'
    · exact NearAt.pure (fun _ => trivial)
    · rw [(hs a h).2] at hi; cases hi
  · refine ⟨by rcases hy with rfl | rfl <;> decide, fun s hs => ?_, (fun _ h => by cases h), Nat.le_refl _, fun i r hr hn => ?_, fun i arr ps n hn ho p hp => ?_, fun map i l hn hl => ?_, fun x hx => ?_, fun i hn => ?_, fun i d hn hd => ?_⟩
    · have hs : 6 ≤ s := hs
      unfold σ2; split <;> first | omega | rfl
    · match i, hn with
      | 0, _ => cases hr; exact ⟨rfl, by rcases hy with rfl | rfl <;> decide, fun _ h => by cases h⟩
      | i + 2, _ => cases hr
    · obtain rfl : i = 0 := hn
      cases ho
      rw [List.mem_singleton.1 hp]; trivial
    · obtain rfl : i = 0 := hn
      cases map <;> cases hl
    · rcases hx with rfl | rfl <;> refine ⟨by rcases hy with rfl | rfl <;> decide, by decide, ?_⟩
      · exact .inl rfl
      · trivial
    · obtain rfl : i = 0 := hn
      decide
    · obtain rfl : i = 0 := hn
      rcases hd with h | h <;> cases h

/-- **`other_silent` applies**: `b = 3` changes only the signal 4, which no argument reaches. -/
def setB : M PV Unit := M.bind (Pkg04State05.setVarX C.E 4 false (.prim (.num 3))) (fun _ => M.pure ())

example : Again C .runes 5 [setB] (mount C .runes args s2).2 0 0 := by
  obtain ⟨en, t, l, B, _, _, e, L, _⟩ := mount_last (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (mounted .runes)
  obtain ⟨hd, hR, _⟩ := mount_ready (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (fun _ _ h => by simp [s2, S.init] at h) (mounted .runes)
  have hm : Handlers [setB] := fun m hm => by
    obtain rfl := List.mem_singleton.1 hm
    have L := prm_stays (env_stays objs true [] 8)
    exact L.bind (fun _ => L.pure _) (L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (L.setSrc _ _)) (by rw [show Pkg04State05.conv C.E false (.prim (.num 3)) = proxify C.E (.prim (.num 3)) from rfl]; exact L.proxify _)) (L.check _))
  have hc : changes (eqOf C.E.O .runes) (mount C .runes args s2).2.σ (setB (endRun (mount C .runes args s2).2.h)) = [4] := by decide +kernel
  have hds : (mount C .runes args s2).2.ders = [] := by decide +kernel
  refine other_silent L hd hR 5 hm (fun y hy => .inr ⟨Reach, fun x => x = 3 ∨ x = 5, ?_⟩) (fun d _ => ?_) (by decide +kernel)
  · have hy : y = 4 := hy.elim (fun h => List.mem_singleton.1 (hc ▸ h)) (fun h => h.elim)
    obtain ⟨Z, I⟩ := zone (y := y) (.inl hy)
    refine ⟨Z, I, fun a ha => ?_⟩
    rw [e] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact near_var (.inl rfl)
    · exact near_var (.inr rfl)
  · have : (acts C .runes [setB] (mount C .runes args s2).2).isDer d = false := by
      unfold S.isDer
      rw [(acts_kept hm _).2.1, hds]; rfl
    simp only [S.moved, this, Bool.false_and]

/-! ### Properties of a state proxy -/

theorem mounted_prx : (mount C .runes args s2).2.h.prx = [⟨.ho 0, [(.str "v", 6)], 1, false, 0⟩, ⟨.ho 1, [], 2, false, 0⟩] := by decide +kernel

/-- `Ok`: the memory after the instantiation is well formed. -/
theorem mounted_ok : Ok C.E (endRun (mount C .runes args s2).2.h) (mount C .runes args s2).2.σ where
  wf := {
    pos := by decide +kernel
    prx := fun i r hr => by
      have h : [⟨.ho 0, [(.str "v", 6)], 1, false, 0⟩, ⟨.ho 1, [], 2, false, 0⟩][i]? = some r := mounted_prx ▸ hr
      match i with
      | 0 => cases h; decide +kernel
      | 1 => cases h; decide +kernel
      | i + 2 => cases h
    srcs := by decide +kernel
    nodup := by decide +kernel }
  fresh := {
    pos := by decide +kernel
    owned := fun s hs => by cases hs
    inits := by decide +kernel
    unset := fun s hs => by
      have h7 : (mount C .runes args s2).2.h.nsrc = 7 := by decide +kernel
      have hs : (mount C .runes args s2).2.h.nsrc ≤ s := hs
      have hσ : (mount C .runes args s2).2.σ = σ2 := (mount_ready (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (fun _ _ h => by simp [s2, S.init] at h) (mounted .runes)).2.2
      rw [hσ]
      unfold σ2; split <;> first | omega | rfl }

theorem prop_handler (i : Nat) (k : PKey) (n : Int) : Handlers [(setValY C.E (.prx i) k (.prim (.num n)) : M PV Unit)] := fun m hm => by
  obtain rfl := List.mem_singleton.1 hm
  exact Pkg04State09.prm_setValY (prm_stays (env_stays objs true [] 8)) _ _ _

/-- **`key_rerun` applies** to `p.w = 1`, a property that the state proxy did not have. -/
example : Again C .runes 5 [setValY C.E (.prx 0) (.str "w") (.prim (.num 1))] (mount C .runes args s2).2 0 1 := by
  obtain ⟨en, t, l, B, _, _, e, L, _⟩ := mount_last (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (mounted .runes)
  obtain ⟨hd, hR, _⟩ := mount_ready (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (fun _ _ h => by simp [s2, S.init] at h) (mounted .runes)
  have hp : prxAt (mount C .runes args s2).2.h 0 = some ⟨.ho 0, [(.str "v", 6)], 1, false, 0⟩ := by unfold prxAt; rw [mounted_prx]; rfl
  have hdeps : ((mount C .runes args s2).2.tags[0]?).map (fun t => decide (1 ∈ t.rcd.deps)) = some true := by decide +kernel
  have ht : (mount C .runes args s2).2.tags[0]? = some t := L.tag
  rw [ht] at hdeps
  refine key_rerun (pre := []) (post := []) L hd hR hp (of_decide_eq_true (Option.some.inj hdeps)) (by decide) 5 rfl (prop_handler _ _ _) mounted_ok (fun r1 h1 => ?_) (by decide +kernel)
  have h1 : prxAt (mount C .runes args s2).2.h 0 = some r1 := h1
  rw [hp] at h1; cases h1
  have hg : tGop C.E (mount C .runes args s2).2.h.objs (.ho 0) (.str "w") = none := by decide +kernel
  refine ⟨fun g f e c h => ?_, .inr (.inr ⟨hg, by decide +kernel⟩), by decide +kernel⟩
  have h : tGop C.E (mount C .runes args s2).2.h.objs (.ho 0) (.str "w") = some (.acc g (some f) e c) := h
  rw [hg] at h; cases h

/-- The hypotheses of `deep_rerun` about the assignment `p.v = 2` (those about its snapshot are the ones of `Pkg04State11.copied_tracked`, of which `Pkg04State11Examples.lean` has an example). -/
example : ∀ r1, prxAt (mount C .runes args s2).2.h 0 = some r1 → NoSetter C.E (endRun (mount C .runes args s2).2.h) r1 (.str "v") ∧
    ∀ q, srcOf r1.sources (.str "v") = some q → Differs C.E (endRun (mount C .runes args s2).2.h) (mount C .runes args s2).2.σ q (.prim (.num 2)) := by
  intro r1 h1
  have hp : prxAt (mount C .runes args s2).2.h 0 = some ⟨.ho 0, [(.str "v", 6)], 1, false, 0⟩ := by unfold prxAt; rw [mounted_prx]; rfl
  rw [hp] at h1; cases h1
  have hg : tGop C.E (mount C .runes args s2).2.h.objs (.ho 0) (.str "v") = some (.data (.prim (.num 1)) true true true) := by decide +kernel
  refine ⟨fun g f e c h => ?_, fun q hq => ?_⟩
  · have h : tGop C.E (mount C .runes args s2).2.h.objs (.ho 0) (.str "v") = some (.acc g (some f) e c) := h
    rw [hg] at h; cases h
  · obtain rfl : 6 = q := Option.some.inj hq
    have hc : cur (endRun (mount C .runes args s2).2.h) (mount C .runes args s2).2.σ 6 = .js (.prim (.num 1)) := by decide +kernel
    exact ⟨fun _ h => by rw [hc] at h; revert h; unfold Pkg04State08.Holds; decide +kernel, fun n h => by rw [hc] at h; cases h⟩

/-! ### The server -/

/-- A template: a debug tag in an element, and one in a branch that is not taken. -/
def page : List (Node PV) := [.el "p" [.text "a", .debug [("x", fun _ => .prim (.num 1))]], .cond (fun _ => false) [.debug []] [.text "b"]]

example : logged (renderL h0 page) = [[(.str "x", .prim (.num 1))]] ∧ markup (renderL h0 page) = "<p>a</p>b" := by decide +kernel

end SvelteReactivity.Pkg10TemplateTags14.Examples
