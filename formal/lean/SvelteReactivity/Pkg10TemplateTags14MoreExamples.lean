/-
  Annex D.1, package 10-template-tags-14: the hypotheses of the theorems of `Pkg10TemplateTags14More.lean` and of `uncloneable_logged` hold together.

  * `uncloneable_ok`: `uncloneable_logged` applies to every debug tag of every input of the executable in development mode.
  * `base`: the laws `Base` of the theorems about arrays hold of the environment of the executable with the invariants of Proxy objects of ECMA-262 (the executable leaves them out: no object of its input violates one).
  * `let a = $state([1, , ])` with `{@debug a}`: `a[1] = 5` (a hole), `a[2] = 5`, `a.push(5)` and `a.length = 0` make the tag log again.
  * `let p = $state({ v: 1 })` with `{@debug p, count}`: `delete p.v`; in legacy mode `p.v = 1`.

  Clause references: sec-renderdebugtag, sec-debug-tag-server, sec-state-proxy-arrays.
-/
import SvelteReactivity.Pkg10TemplateTags14More
import SvelteReactivity.Pkg10TemplateTags14Examples
import SvelteReactivity.Pkg04State09Sort

namespace SvelteReactivity.Pkg10TemplateTags14.MoreExamples

open SvelteReactivity SvelteReactivity.Pkg04State11 SvelteReactivity.Pkg04State07 SvelteReactivity.Pkg10TemplateTags14 SvelteReactivity.Pkg10TemplateTags14.Examples
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg04State07.Cmd (h0)
open SvelteReactivity.Pkg04State11.Cmd (Obj Fn envOf jsOf ctxOf)
open SvelteReactivity.Pkg04State11.Examples (env_kind env_mute env_stays stays_same)
open SvelteReactivity.Pkg04State08 (Ok setValY NoSetter)
open SvelteReactivity.Pkg04State05 (delVal objSet cur)
open SvelteReactivity.Pkg04State06 (Ev StaysAt prm_stays)
open SvelteReactivity.Pkg04State09 (Base PLaws RepR Arr Img ArrT Runs CmpOk Meth proxyOps valOps)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- **The hypotheses of `uncloneable_logged` hold for every input of the executable** in development mode; only the instantiation has to complete. -/
theorem uncloneable_ok (l : List Obj) (fs : List Fn) (m s d e : Nat) (md : Mode) (ρ : Bds PV) (names : List (String × Nat)) {st : S PV} (h : (mount (ctxOf l true fs m s d e) md (tagOf (ctxOf l true fs m s d e) (jsOf l) ρ names) st).1 = none) :
    ∃ (en : Entry PV) (Ls : List (List String)), (mount (ctxOf l true fs m s d e) md (tagOf (ctxOf l true fs m s d e) (jsOf l) ρ names) st).2.log = st.log ++ [en] ∧ Ls.length = names.length ∧
      (mount (ctxOf l true fs m s d e) md (tagOf (ctxOf l true fs m s d e) (jsOf l) ρ names) st).2.h.warns = st.h.warns ++ Ls.flatten := by
  obtain ⟨en, _, _, _, Ls, h1, _, _, h2, h3, _⟩ := uncloneable_logged (C := ctxOf l true fs m s d e) (md := md) (env_kind l true fs 8) (env_mute l true fs 8) rfl rfl (args_mute l true fs m s d e ρ names) h
  exact ⟨en, Ls, h1, by rw [h2]; simp [tagOf], h3⟩

/-! ### The laws of the environment -/

/-- The context of the examples with the invariants of Proxy objects (ECMA-262 10.5). -/
def D : Ctx PV := { C with E := { C.E with inv := Pkg04State08.ecma C.E.O } }

theorem staysD : Pkg04State06.EnvStays D.E := ⟨fun _ _ _ h => .refl h, fun _ h => .refl h⟩
theorem stillD : StillEnv D.E := fun _ _ _ => .pure _
theorem readsD (ρ : Bds PV) (names : List (String × Nat)) : Reads D.E (tagOf D (jsOf objs) ρ names) := by
  refine ⟨stillD, staysD, fun a ha => ?_, fun a ha => ?_⟩ <;> obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
  · exact still_evalE (C := D) stillD (jsOf objs) ρ (.var q.2)
  · exact prm_evalE (C := D) (prm_stays staysD) (fun _ h => stays_same rfl rfl rfl rfl) (jsOf objs) ρ (.var q.2)

theorem strictEq_num {p q : PV} (h : D.E.O.strictEq p q = true) : p = q ∨ (p = .nzero ∧ q = .num 0) ∨ (p = .num 0 ∧ q = .nzero) := by
  have h : Pkg04State05.Cmd.strictEq p q = true := h
  unfold Pkg04State05.Cmd.strictEq at h
  split at h
  · cases h
  · cases h
  · exact .inr (.inl ⟨rfl, by rw [eq_of_beq h]⟩)
  · exact .inr (.inr ⟨by rw [eq_of_beq h], rfl⟩)
  · exact .inl (eq_of_beq h)

theorem prim : PLaws D.E.O where
  natU32 := fun n hn => by show ((n : Int) % 4294967296).toNat = n; omega
  natIs := fun n _ => by show decide ((n : Int) = n) = true; simp
  u32 := fun p => by
    show (match Pkg04State05.Cmd.toNum p with | .num n => (n % 4294967296).toNat | _ => 0) < 2 ^ 32
    split
    · rename_i n _
      exact (Int.toNat_lt (Int.emod_nonneg n (show (4294967296 : Int) ≠ 0 by decide))).2 (Int.emod_lt_of_pos n (show (0 : Int) < 4294967296 by decide))
    · exact Nat.two_pow_pos 32
  eqU32 := fun p q h => by rcases strictEq_num h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  symm := fun p q h => by rcases strictEq_num h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact h | rfl
  trans := fun p q r h h' => by
    rcases strictEq_num h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases strictEq_num h' with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | assumption | (subst h1; subst h2; rfl) | (cases h1; subst h2; rfl) | cases h1

theorem base : Base D.E (eqOf D.E.O .runes) where
  laws := Heap.laws _
  inv := rfl
  eqs := fun _ _ _ => rfl
  good := ⟨fun _ _ _ => Good.pure _, fun _ => Good.throw _⟩
  fresh := ⟨fun _ _ _ => FreshOp.pure _, fun _ => FreshOp.throw _⟩
  stays := staysD
  keeps := ⟨fun _ _ _ => Keeps.pure _, fun _ => Keeps.throw _⟩
  prim := prim

/-! ### `let a = $state([1, , ])` and `{@debug a}` -/

/-- The array has the length 2 and an element at 0. The state proxy 0 has the [[Version]] 1 and the source 2 of `length`, and the variable is the signal 3. -/
def os : List (HObj PV) := [.ord true [(.idx 0, .prim (.num 1))] 2]
def ha : H PV := { h0 with objs := os, prx := [⟨.ho 0, [(.length, 2)], 1, true, 0⟩], nsrc := 4 }
def σa : Nat → SV PV := fun n => match n with | 1 => .ver 0 | 2 => .js (.prim (.num 2)) | 3 => .js (.prx 0) | _ => .unset
def sa : S PV := S.init ha σa
def argsA : List (Arg PV) := tagOf D (jsOf objs) [(0, .ref 3)] [("a", 0)]
/-- After the instantiation. -/
def ma : S PV := (mount D .runes argsA sa).2

theorem mountedA : (mount D .runes argsA sa).1 = none := by decide +kernel
theorem readsA : Reads D.E argsA := readsD _ _

/-- The snapshot created the sources 4 and 5 of the indices 0 and 1, the second for the hole. -/
def ra : PR PV := ⟨.ho 0, [(.length, 2), (.idx 0, 4), (.idx 1, 5)], 1, true, 0⟩
theorem prxA : ma.h.prx = [ra] := by decide +kernel
theorem atA : prxAt ma.h 0 = some ra := by unfold prxAt; rw [prxA]; rfl
theorem nsrcA : ma.h.nsrc = 6 := by decide +kernel
theorem objsA : ma.h.objs[0]? = some (.ord true [(.idx 0, .prim (.num 1))] 2) := by decide +kernel
theorem σA : ma.σ = σa := (mount_ready (C := D) (md := .runes) (args := argsA) (s := sa) (fun _ h => by cases h) readsA (fun _ _ h => by simp [sa, S.init] at h) mountedA).2.2

theorem onlyA {i : Nat} {r : PR PV} (hr : prxAt ma.h i = some r) : i = 0 ∧ r = ra := by
  unfold prxAt at hr
  rw [prxA] at hr
  match i with
  | 0 => cases hr; exact ⟨rfl, rfl⟩
  | i + 1 => cases hr

theorem okA : Ok D.E (endRun ma.h) ma.σ where
  wf := {
    pos := by decide +kernel
    prx := fun i r hr => by rw [(onlyA hr).2]; decide +kernel
    srcs := by decide +kernel
    nodup := by decide +kernel }
  fresh := {
    pos := by decide +kernel
    owned := fun s hs => by cases hs
    inits := by decide +kernel
    unset := fun s hs => by
      have hs : ma.h.nsrc ≤ s := hs
      rw [nsrcA] at hs
      rw [σA]
      unfold σa; split <;> first | omega | rfl }

/-- The contents: `[1, , ]`. -/
def A : Arr (XJ PV) := ⟨2, fun n => match n with | 0 => some (.prim (.num 1)) | _ => none⟩

theorem gopA (n : Nat) : tGop D.E ma.h.objs (.ho 0) (.idx (n + 1)) = none := by
  simp only [tGop, objsA]; rfl

theorem protoA (n : Nat) : D.E.T.has D.E.T.arrProto (.idx n) = false := by
  show (C.K.chain 1 (.idx n)).isSome = false
  have g0 : C.K.gop 0 (.idx n) = none := by unfold Heap.gop; rw [Heap.strip_self (K := C.K) (a := 0) rfl]; rfl
  have g1 : C.K.gop 1 (.idx n) = none := by unfold Heap.gop; rw [Heap.strip_self (K := C.K) (a := 1) rfl]; rfl
  have c0 : C.K.chain 0 (.idx n) = none := by unfold Heap.chain; rw [g0, Heap.strip_self (K := C.K) (a := 0) rfl]; rfl
  unfold Heap.chain
  rw [g1, Heap.strip_self (K := C.K) (a := 1) rfl]
  exact congrArg Option.isSome c0

theorem repA : RepR D.E (endRun ma.h) ma.σ 0 ra A where
  rec_ := atA
  arr := rfl
  tgt := by
    show ArrT D.E ma.h.objs (.ho 0)
    exact .ord (props := [(.idx 0, .prim (.num 1))]) (n := 2) objsA protoA
  len := ⟨2, .num 2, rfl, by rw [σA]; rfl, .inl rfl⟩
  small := by decide
  els := fun n => by
    match n with
    | 0 =>
      have : Pkg04State09.elem D.E (endRun ma.h) ma.σ ra (.idx 0) = some (.prim (.num 1)) := by decide +kernel
      rw [this]; exact Img.refl _ _ _
    | 1 =>
      have : Pkg04State09.elem D.E (endRun ma.h) ma.σ ra (.idx 1) = none := by decide +kernel
      rw [this]; trivial
    | n + 2 =>
      have : Pkg04State09.elem D.E (endRun ma.h) ma.σ ra (.idx (n + 2)) = none := by
        unfold Pkg04State09.elem
        have h1 : srcOf ra.sources (.idx (n + 2)) = none := rfl
        have h2 : tGop D.E (endRun ma.h).objs ra.target (.idx (n + 2)) = none := gopA (n + 1)
        simp only [h1, h2]
      rw [this]; trivial
  wf := fun n hn => by
    match n, hn with
    | n + 1, _ => rfl
  vals := fun n s hs => by
    match n with
    | 0 =>
      obtain rfl : 4 = s := Option.some.inj hs
      have : cur (endRun ma.h) ma.σ 4 = .js (.prim (.num 1)) := by decide +kernel
      exact .inr ⟨_, this, fun h => by rcases h.2 with h | h <;> cases h⟩
    | 1 =>
      obtain rfl : 5 = s := Option.some.inj hs
      exact .inl (by decide +kernel)
    | n + 2 => cases hs

theorem lastA : ∃ t l B h1, Last D .runes ma 0 t ha σa l B h1 ∧ DerOk ma ∧ ReadsAll D ma ∧ 2 ∈ t.rcd.deps ∧ 5 ∈ t.rcd.deps := by
  have hd : DerOk sa := fun _ h => by cases h
  obtain ⟨en, t, l, B, _, _, _, L, _⟩ := mount_last (C := D) (md := .runes) (args := argsA) (s := sa) hd readsA mountedA
  obtain ⟨h3, h4, _⟩ := mount_ready (C := D) (md := .runes) (args := argsA) (s := sa) hd readsA (fun _ _ h => by simp [sa, S.init] at h) mountedA
  have hdeps : (ma.tags[0]?).map (fun t => decide (2 ∈ t.rcd.deps ∧ 5 ∈ t.rcd.deps)) = some true := by decide +kernel
  have ht : ma.tags[0]? = some t := L.tag
  rw [ht] at hdeps
  exact ⟨t, l, B, en.mem, L, h3, h4, of_decide_eq_true (Option.some.inj hdeps)⟩

theorem setA (k : PKey) (n : Int) : Handlers [(setValY D.E (.prx 0) k (.prim (.num n)) : M PV Unit)] := fun m hm => by
  obtain rfl := List.mem_singleton.1 hm
  exact Pkg04State09.prm_setValY (prm_stays staysD) _ _ _

/-- **`index_rerun` applies** to `a[1] = 5`, which fills a hole, with the source of the index, and to `a[2] = 5`, which extends the array, with the source of `length`. -/
example : Again D .runes 5 [setValY D.E (.prx 0) (.idx 1) (.prim (.num 5))] ma 0 1 ∧ Again D .runes 5 [setValY D.E (.prx 0) (.idx 2) (.prim (.num 5))] ma 0 1 := by
  obtain ⟨t, l, B, h1, L, hd, hR, h2, h5⟩ := lastA
  exact ⟨index_rerun (pre := []) (post := []) (n := 5) (k := .idx 1) base L hd hR atA rfl h5 rfl (by decide) _ (setA _ _) okA repA (.inr ⟨rfl, rfl⟩) (by decide +kernel),
    index_rerun (pre := []) (post := []) (n := 5) (k := .length) base L hd hR atA rfl h2 rfl (by decide) _ (setA _ _) okA repA (.inl ⟨rfl, by decide⟩) (by decide +kernel)⟩

/-- **`length_rerun` applies** to `a.length = 0`. -/
example : Again D .runes 5 [setValY D.E (.prx 0) .length (.prim (.num 0))] ma 0 1 := by
  obtain ⟨t, l, B, h1, L, hd, hR, h2, _⟩ := lastA
  have hc : cur (endRun ma.h) ma.σ 2 = .js (.prim (.num 2)) := by decide +kernel
  refine length_rerun (pre := []) (post := []) (n := 5) (j := 0) base L hd hR atA rfl rfl h2 rfl (fun h => rfl) (setA _ _) okA ?_ (fun r1 h => ?_) (by decide +kernel)
  · show cur (endRun ma.h) ma.σ 2 ≠ .missing ∧ ¬ Pkg04State08.Holds D.E.O (cur (endRun ma.h) ma.σ 2) _
    rw [hc]
    exact ⟨(fun h => by cases h), by unfold Pkg04State08.Holds; decide +kernel⟩
  · rw [(onlyA h).2]
    exact repA.tgt.noSetterLen

/-- **`method_rerun` applies** to `a.push(5)`. -/
example : Again D .runes 5 [M.bind ((Meth.push [.prim (.num 5)]).run (proxyOps D.E (.prx 0) (fun _ _ => M.pure true))) (fun _ => M.pure ())] ma 0 1 := by
  obtain ⟨t, l, B, h1, L, hd, hR, h2, _⟩ := lastA
  refine method_rerun (pre := []) (post := []) (n := 5) (k := .length) base L hd hR atA rfl h2 rfl (CmpOk.pure (le := fun _ _ => true) (fun _ _ _ _ _ _ _ => rfl)) (.push [.prim (.num 5)]) (fun m hm => ?_) okA repA
    (Pkg04State09.push_eq repA.wf [.prim (.num 5)] (by decide)) (.inr ⟨rfl, by decide⟩) (by decide +kernel)
  obtain rfl := List.mem_singleton.1 hm
  have L := prm_stays staysD
  have hS : ∀ k v, Ev StaysAt (setValY D.E (.prx 0) k v) := fun k v => Pkg04State09.prm_setValY L _ _ _
  refine L.bind (fun _ => L.pure _) (L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (hS _ _)) (L.bind (fun _ => L.pure _) (hS _ _))) ?_)
  exact L.bind (fun _ => L.pure _) (L.vGet _ _)

/-! ### `delete p.v` and, in legacy mode, `p.v = 1` -/

/-- **`delete_rerun` applies** to `delete p.v` for the component of `Pkg10TemplateTags14Examples.lean`. -/
example : Again C .runes 5 [delVal C.E (.prx 0) (.str "v")] (mount C .runes args s2).2 0 1 := by
  obtain ⟨en, t, l, B, _, _, e, L, _⟩ := mount_last (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (mounted .runes)
  obtain ⟨hd, hR, _⟩ := mount_ready (C := C) (md := .runes) (args := args) (s := s2) (fun _ h => by cases h) reads (fun _ _ h => by simp [s2, S.init] at h) (mounted .runes)
  have hp : prxAt (mount C .runes args s2).2.h 0 = some ⟨.ho 0, [(.str "v", 6)], 1, false, 0⟩ := by unfold prxAt; rw [mounted_prx]; rfl
  have hdeps : ((mount C .runes args s2).2.tags[0]?).map (fun t => decide (6 ∈ t.rcd.deps)) = some true := by decide +kernel
  have ht : (mount C .runes args s2).2.tags[0]? = some t := L.tag
  rw [ht] at hdeps
  have hm : Handlers [(delVal C.E (.prx 0) (.str "v") : M PV Unit)] := fun m hm => by
    obtain rfl := List.mem_singleton.1 hm
    exact (prm_stays (env_stays objs true [] 8)).delVal _ _
  exact delete_rerun (pre := []) (post := []) (n := 5) L hd hR hp (of_decide_eq_true (Option.some.inj hdeps)) rfl hm mounted_ok (.inl ⟨rfl, by decide +kernel⟩) (by decide +kernel)

/-- The state of the same component in legacy mode: `let p = { v: 1 }` is the ordinary object. -/
def sl : S PV := S.init { h0 with objs := [.ord false [(.str "v", .prim (.num 1))] 0], nsrc := 4 } (fun n => match n with | 3 => .js (.ho 0) | _ => .unset)
def argsL : List (Arg PV) := tagOf C (jsOf objs) [(0, .ref 3)] [("p", 0)]

/-- **`legacy_mutate_rerun` applies** to `p.v = 1`, also though the property had this value. -/
example : Again C .legacy 5 [M.bind (objSet C.E 0 (.str "v") (.prim (.num 1))) (fun _ => Pkg06Props06.setSafe C.E.O 3 (.ho 0))] (mount C .legacy argsL sl).2 0 1 := by
  have hd : DerOk sl := fun _ h => by cases h
  have hR : Reads C.E argsL := reads_ok objs true [] 2 3 4 5 _ _
  have h0 : (mount C .legacy argsL sl).1 = none := by decide +kernel
  obtain ⟨en, t, l, B, _, _, e, L, _⟩ := mount_last (C := C) (md := .legacy) (args := argsL) (s := sl) hd hR h0
  obtain ⟨h3, h4, h5⟩ := mount_ready (C := C) (md := .legacy) (args := argsL) (s := sl) hd hR (fun _ _ h => by simp [sl, S.init] at h) h0
  have hf : Follows C argsL := follows_ok objs true [] 2 3 4 5 _ _
  have hs : SrcsOk sl.h := ⟨(fun i r h => by cases h), (fun i r h => by cases h), (fun i r h => by cases h)⟩
  have hm : Handlers [M.bind (objSet C.E 0 (.str "v") (.prim (.num 1))) (fun _ => (Pkg06Props06.setSafe C.E.O 3 (.ho 0) : M PV Unit))] := fun m hm => by
    obtain rfl := List.mem_singleton.1 hm
    have L := prm_stays (env_stays objs true [] 8)
    exact L.bind (fun _ => fun h _ => by dsimp only; split <;> exact .refl h) (L.objSet _ _ _)
  exact legacy_mutate_rerun (pre := []) (post := []) L (e ▸ hf) hs h3 h4 (a := Pkg10TemplateTags14.Cmd.argOf C (jsOf objs) [(0, .ref 3)] "p" 0) (e ▸ List.mem_map_of_mem (a := ("p", 0)) (by simp)) (x := 3) rfl (by decide) hm (by show (mount C .legacy argsL sl).2.σ 3 = _; rw [h5]; rfl)
    (by decide +kernel)

/-! ### The server -/

/-- `{#each [1, 2] as v}{@debug v}{:else}{@debug}{/each}`. -/
def list : List (Node PV) := [.each (fun _ => [.prim (.num 1), .prim (.num 2)]) (fun v => [.debug [("v", fun _ => v)], .text "x"]) [.debug []]]

example : calls (renderL h0 list) = [.log [(.str "v", .prim (.num 1))], .debugger, .log [(.str "v", .prim (.num 2))], .debugger] ∧ markup (renderL h0 list) = "xx" := by
  constructor
  · rw [server_calls]; rfl
  · rfl

end SvelteReactivity.Pkg10TemplateTags14.MoreExamples
