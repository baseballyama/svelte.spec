/-
  Annex D.1, package 04-state-09: the hypotheses of the theorems hold for the environment and the machine of the executable (`Pkg04State09Command.lean`).

  The component is `let a = $state([1, {}])` with the effects `print(a.map((x) => x))`, `print(a.length)`, `print(a[1])`, `print(a.slice(0, 1))`, `print(a.includes(1))` and `print(a.find((x) => x) !== undefined)` (sec-state-proxy-arrays).
-/
import SvelteReactivity.Pkg04State09Command
import SvelteReactivity.Pkg04State09Sort
import SvelteReactivity.Pkg04State08Examples

namespace SvelteReactivity.Pkg04State09.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08 SvelteReactivity.Pkg04State09 SvelteReactivity.Pkg04State09.Cmd
open SvelteReactivity.Pkg04State08.Cmd (eq0 memOf)
open SvelteReactivity.Pkg04State08.Examples (objs num kA)
open SvelteReactivity.StateExt.Cmd (XP O ObjD FnD tOracle strNum)
open SvelteReactivity.StateExt.TD (TGraph TReach treach_inv)
open SvelteReactivity.Pkg04State05 (MayWrite mayWrite_of)
open SvelteReactivity.Pkg04State06 (EnvStays Ev StaysAt)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### The environment -/

def E : Env XP := envN objs [] 0

theorem prim : PLaws E.O where
  natU32 := fun n hn => by show ((n : Int) % 4294967296).toNat = n; omega
  natIs := fun n _ => by show decide ((n : Int) = n) = true; simp
  u32 := fun p => by
    cases p with
    | int n => show (n % 4294967296).toNat < 2 ^ 32; omega
    | str s => exact Nat.mod_lt _ (by decide)
    | bool b => cases b <;> decide
    | _ => exact Nat.two_pow_pos 32
  eqU32 := fun p q h => by rw [of_decide_eq_true h]
  symm := fun p q h => by rw [of_decide_eq_true h]; exact decide_eq_true rfl
  trans := fun p q r h h' => by rw [of_decide_eq_true h]; exact h'

/-- ToPrimitive of the objects of the example throws: none has a `valueOf`. -/
theorem toPrim (v : XJ XP) : E.toPrim v = M.throw .typeError := by
  show (match v with | .ext a => _ | _ => _) = _
  cases v with
  | ext a =>
    have : (objs[a]?).bind (·.valueOf) = none := match a with | 0 | 1 | 2 => rfl | a + 3 => rfl
    dsimp only
    rw [this]
  | _ => rfl

theorem keeps : EnvKeeps E := ⟨fun _ _ _ => Keeps.pure _, fun v => by rw [toPrim]; exact Keeps.throw _⟩

theorem base : Base E eq0 where
  laws := Pkg04State08.Examples.laws
  inv := rfl
  eqs := fun _ _ _ => rfl
  good := ⟨fun _ _ _ => Good.pure _, fun v => by rw [toPrim]; exact Good.throw _⟩
  fresh := ⟨fun _ _ _ => FreshOp.pure _, fun v => by rw [toPrim]; exact fun _ _ _ hf => hf⟩
  stays := ⟨fun _ _ _ h => .refl h, fun v => by rw [toPrim]; exact fun h => .refl h⟩
  keeps := keeps
  prim := prim

/-- The comparisons of `sort` that the executable runs answer for a state proxy as for its target. -/
theorem strOf_img {h : H XP} {u v : XJ XP} (hi : Img O h u v) : strOf u = strOf v := by
  rcases hi with (rfl | h1) | ⟨n, r, rfl, _, _, h1⟩
  · rfl
  · cases u <;> cases v <;> first | rfl | cases h1 | (rw [of_decide_eq_true h1])
  · cases v <;> first | rfl | exact h1.elim

theorem leInt_img {h : H XP} {a b a' b' : XJ XP} (h1 : Img O h a a') (h2 : Img O h b b') : leInt a b = leInt a' b' := by
  have int : ∀ {u v : XJ XP}, Img O h u v → u = v ∨ ((∃ n, u = .prx n) ∧ IsObj v) := by
    intro u v hi
    rcases hi with (rfl | h1) | ⟨n, r, rfl, _, _, h1⟩
    · exact .inl rfl
    · cases u <;> cases v <;> first | exact .inl rfl | cases h1 | (rw [of_decide_eq_true h1]; exact .inl rfl)
    · exact .inr ⟨⟨n, rfl⟩, h1⟩
  rcases int h1 with rfl | ⟨⟨n, rfl⟩, h3⟩ <;> rcases int h2 with rfl | ⟨⟨m, rfl⟩, h4⟩
  · rfl
  · cases b' <;> first | exact h4.elim | (cases a <;> first | rfl | (rename_i p; cases p <;> rfl))
  · cases a' <;> first | exact h3.elim | rfl
  · cases a' <;> first | exact h3.elim | rfl

theorem cmp_str (i : Nat) : CmpOk E eq0 i (Cmp.str.op E J) J.leStr := CmpOk.pure (fun h a b a' b' h1 h2 => by show (!decide (strOf b < strOf a)) = !decide (strOf b' < strOf a'); rw [strOf_img h1, strOf_img h2])
theorem cmp_num (i : Nat) : CmpOk E eq0 i ((Cmp.num false).op E J) J.leNum := CmpOk.pure (fun h a b a' b' h1 h2 => leInt_img h1 h2)
theorem cmp_desc (i : Nat) : CmpOk E eq0 i ((Cmp.num true).op E J) (fun a b => J.leNum b a) := CmpOk.pure (fun h a b a' b' h1 h2 => leInt_img h2 h1)

/-! ### `let a = $state([1, {}])` -/

def os : List (HObj XP) := [.ord true [(.idx 0, num 1), (.idx 1, .ho 1)] 2, .ord false [] 0]
/-- Before the script. -/
def m0 : H XP := ⟨[], os, 1, none, 0, false, [], [], [], []⟩
def σm : Nat → SV XP := fun i => if i = 0 then .mem m0 else .unset
theorem ok0 : Ok E m0 σm where
  wf := ⟨by decide, fun i r hr => (by cases hr), by decide, by decide⟩
  fresh := ⟨fun s hs => (by have : 1 ≤ s := hs; unfold σm; rw [ite_eq_right (by omega)]), fun s hs => (by cases hs), fun s hs => (by cases hs), by decide⟩

theorem proto (n : Nat) : E.T.has E.T.arrProto (.idx n) = false := rfl
theorem arrT : ArrT E os (.ho 0) := .ord (props := [(.idx 0, num 1), (.idx 1, .ho 1)]) (n := 2) rfl proto
theorem tgop (n : Nat) (hn : 2 ≤ n) : tGop E os (.ho 0) (.idx n) = none := by
  match n, hn with
  | n + 2, _ => rfl

/-- CreateStateProxy of the array: the new state proxy holds its contents. -/
example : ∃ i h' r, mkProxyO E false (.ho 0) true m0 = .ret (.ok (.prx i) h') ∧ RepR E h' σm i r (arrOf E os (.ho 0)) := by
  obtain ⟨r, R⟩ := RepR.new (E := E) prim ok0 false (t := .ho 0) arrT (by decide) (fun n hn => tgop n hn) (i := 0) rfl
  exact ⟨0, _, r, rfl, R⟩

/-- After the script. -/
def r0 : PR XP := ⟨.ho 0, [(.length, 2)], 1, true, 0⟩
def h : H XP := ⟨[r0], os, 3, none, 0, false, [], [], [], []⟩
def σ : Nat → SV XP := fun i => match i with | 0 => .mem h | 1 => .ver 0 | 2 => .js (num 2) | _ => .unset
/-- The contents: `[1, {}]`. -/
def A : Arr (XJ XP) := ⟨2, fun n => match n with | 0 => some (num 1) | 1 => some (.ho 1) | _ => none⟩

theorem prx0 {i : Nat} {r : PR XP} (hr : prxAt h i = some r) : i = 0 ∧ r = r0 := by
  match i with
  | 0 => cases hr; exact ⟨rfl, rfl⟩
  | i + 1 => cases hr
theorem ok : Ok E h σ where
  wf := ⟨by decide, fun i r hr => (by rw [(prx0 hr).2]; rfl), by decide, by decide⟩
  fresh := ⟨fun s hs => (by
    have : 3 ≤ s := hs
    match s, this with
    | s + 3, _ => rfl), fun s hs => (by cases hs), fun s hs => (by cases hs), by decide⟩

theorem rep : RepR E h σ 0 r0 A where
  rec_ := rfl
  arr := rfl
  tgt := arrT
  len := ⟨2, .int 2, rfl, rfl, .inl rfl⟩
  small := by decide
  els := fun n => by
    match n with
    | 0 => exact Img.refl _ _ _
    | 1 => exact Img.refl _ _ _
    | n + 2 => trivial
  wf := fun n hn => by
    match n, hn with
    | n + 2, _ => rfl
  vals := fun n s hs => by cases hs

theorem hold : Holding E 0 h σ A := ⟨ok, r0, rep, mayWrite_of _ _ (.inl rfl)⟩
theorem obj1 : Proxyable E h (.ho 1) := ⟨rfl, .inl rfl⟩

/-! ### One operation -/

/-- `a[3] = {}`: the length becomes 4. -/
example := index_length base (o := .prx 0) rfl hold (n := 3) (by decide) (.ho 1)
example := index_proxied base (o := .prx 0) rfl hold (n := 3) (by decide) obj1
example := truncates base (o := .prx 0) rfl hold (n := 1) (by decide)
/-- `a.length = null`, `a.length = -1` and `a.length = {}`. -/
example : ∃ h' σ', Runs eq0 (setValY E (.prx 0) .length (.prim .null)) h σ () h' σ' := by
  obtain ⟨h', σ', a, _⟩ := length_zero base (o := .prx 0) rfl hold (p := .null) rfl rfl
  exact ⟨h', σ', a⟩
example : (setValY E (.prx 0) .length (num (-1)) h).exec eq0 σ = (.err .rangeError h, [], σ) := (length_coercion base (o := .prx 0) rfl hold (.int (-1))).2.1 (by decide)
example : (setValY E (.prx 0) .length (.ho 1) h).exec eq0 σ = (.err .typeError h, [], σ) := length_fails base (o := .prx 0) rfl hold (by
  have : toLen E (.ho 1) h = M.bind (E.toPrim (.ho 1)) (fun p1 => M.bind (E.toPrim (.ho 1)) (fun p2 => if E.O.numIs p2 (E.O.toU32 p1) then M.pure (E.O.toU32 p1) else M.throw .rangeError)) h := rfl
  rw [this, toPrim]; rfl)
/-- `a.push({}, 5)`, `a.sort()`, `a.reverse()`. -/
example := push_proxied base (o := .prx 0) rfl hold (cmp_str 0) (l := [.ho 1, num 5]) (by decide)
example := methods_contents base (o := .prx 0) rfl hold (cmp_str 0) .sort (sort_eq rep.wf (by decide) rfl)
example := methods_contents base (o := .prx 0) rfl hold (cmp_num 0) .reverse (reverse_eq rep.wf (by decide))
example := methods_proxied base (o := .prx 0) rfl hold (cmp_str 0) (.splice (some 1) none [.ho 1]) (splice_eq (le := J.leStr) rep.wf (some 1) none [.ho 1] rfl rfl (by decide)).2
example := (element_proxied base (o := .prx 0) rfl hold (n := 1) rfl obj1).1
example := isort_sorted (le := fun a b : Nat => decide (a ≤ b)) [3, 1, 2] (fun a b _ _ => by simp; omega) (fun a b c _ _ _ => by simp; omega)
example := @isort_stable (Nat × Nat) (fun a b => decide (a.1 ≤ b.1)) (fun a => a.1 == 1) (fun a b ha hb => by simp at ha hb; simp [ha, hb]) [(1, 5), (0, 0), (1, 4)]

/-! ### `let a = $state([{ a: 2 }, { a: 1 }, undefined])`, and `a.sort((x, y) => x.a - y.a)` before anything has read an element -/

def os2 : List (HObj XP) := [.ord true [(.idx 0, .ho 1), (.idx 1, .ho 2), (.idx 2, .undef)] 3, .ord false [(kA, num 2)] 0, .ord false [(kA, num 1)] 0]
def h2o : H XP := ⟨[r0], os2, 3, none, 0, false, [], [], [], []⟩
def σ2 : Nat → SV XP := fun i => match i with | 0 => .mem h2o | 1 => .ver 0 | 2 => .js (num 3) | _ => .unset
def A2 : Arr (XJ XP) := ⟨3, fun n => match n with | 0 => some (.ho 1) | 1 => some (.ho 2) | 2 => some .undef | _ => none⟩
theorem prx2 {i : Nat} {r : PR XP} (hr : prxAt h2o i = some r) : i = 0 ∧ r = r0 := by
  match i with
  | 0 => cases hr; exact ⟨rfl, rfl⟩
  | i + 1 => cases hr
theorem hold2 : Holding E 0 h2o σ2 A2 where
  ok := {
    wf := ⟨by decide, fun i r hr => (by rw [(prx2 hr).2]; rfl), by decide, by decide⟩
    fresh := ⟨fun s hs => (by
      have : 3 ≤ s := hs
      match s, this with
      | s + 3, _ => rfl), fun s hs => (by cases hs), fun s hs => (by cases hs), by decide⟩ }
  rep := ⟨r0, {
    rec_ := rfl
    arr := rfl
    tgt := .ord (props := [(.idx 0, .ho 1), (.idx 1, .ho 2), (.idx 2, .undef)]) (n := 3) rfl proto
    len := ⟨2, .int 3, rfl, rfl, .inl rfl⟩
    small := by decide
    els := fun n => by
      match n with
      | 0 | 1 | 2 => exact Img.refl _ _ _
      | n + 3 => trivial
    wf := fun n hn => by
      match n, hn with
      | n + 3, _ => rfl
    vals := fun n s hs => by cases hs }, mayWrite_of _ _ (.inl rfl)⟩
/-- The property `a` of an element. -/
def keyA : XJ XP → XJ XP | .ho 1 => num 2 | .ho 2 => num 1 | _ => .undef
theorem keyed2 (r : PR XP) (hr : prxAt h2o 0 = some r) : Keyed E σ2 0 kA A2 keyA h2o r := by
  have hn : ∀ n, ¬ Proxyable E h2o (num n) := fun n h => by rcases h.2 with h | h <;> cases h
  rw [(prx2 hr).2]
  intro n v hv hu
  match n with
  | 0 => cases hv; exact ⟨.ho 1, rfl, .inr ⟨⟨rfl, .inl rfl⟩, ⟨_, _, rfl⟩, hn 2⟩⟩
  | 1 => cases hv; exact ⟨.ho 2, rfl, .inr ⟨⟨rfl, .inl rfl⟩, ⟨_, _, rfl⟩, hn 1⟩⟩
  | 2 => cases hv; cases hu
  | n + 3 => cases hv
/-- The comparison that the executable runs is the one of the theorem. -/
example (k : PKey) (d : Bool) : (Cmp.key k d).op E J = byKey E k (fun x y => if d then J.leNum y x else J.leNum x y) := rfl
example : ∃ h' σ', Runs eq0 (sort (proxyOps E (.prx 0) (byKey E kA J.leNum))) h2o σ2 .self h' σ' ∧ Holding E 0 h' σ' ⟨3, fun n => [XJ.ho 2, .ho 1, .undef][n]?⟩ := by
  obtain ⟨h', σ', a, _, b, _⟩ := sort_key base (o := .prx 0) rfl (k := kA) (by decide) hold2 keyed2 J.leNum (sort_eq (fun n hn => by
    match n, hn with
    | n + 3, _ => rfl) (by decide) rfl)
  exact ⟨h', σ', a, b⟩

/-! ### The machine -/

/-- The effects: `print(a.map((x) => x))`, `print(a.length)`, `print(a[1])`, `print(a.slice(0, 1))`, `print(a.includes(1))`, `print(a.find((x) => x) !== undefined)`. -/
def bodyOf (e : Nat) : M XP Unit := match e with
      | 0 => M.bind ((mapR M.pure).on E (.prx 0)) (fun l => printL (J.list l))
      | 1 => M.bind (vGet E (.prx 0) .length) (fun v => printL (J.value v))
      | 2 => M.bind (vGet E (.prx 0) (.idx 1)) (fun v => printL (J.value v))
      | 3 => M.bind ((sliceR 0 (some 1)).on E (.prx 0)) (fun l => printL (J.list l))
      | 5 => M.bind ((findR true false J.truthy M.pure).on E (.prx 0)) (fun r => printL (J.value (.prim (.bool r.isSome))))
      | _ => M.bind ((scanR true (xjEq O (num 1)) 0).on E (.prx 0)) (fun r => printL (J.value (.prim (.bool r.isSome))))
def g : Graph (SV XP) :=
  ⟨fun _ => .pure .missing, fun e => react .effect (bodyOf e), 6, fun _ => none, fun _ => .user,
    fun _ _ => none, some eq0, none, fun _ => false, .spec⟩
def st0 : St (SV XP) := init g σ
theorem cells : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v := by
  intro v w h
  cases w with
  | mem u => have : v = u := by simpa [Graph.srcEquals, g, eq0, svEq] using h
             rw [this]
  | _ => cases h

/-- The effect `e` before its first run. -/
theorem caller {α : Type} {p : RP XP α} (e : Nat) {f : α → M XP Unit} (hf : ∀ a, Ev StaysAt (f a)) (he : g.eff e = react .effect (M.bind (p.on E (.prx 0)) f)) : Caller E g st0 (startRun .effect h) σ e 0 A p :=
  ⟨base, rfl, cells, ⟨Unit, .effect, h, M.pure (), (), .prx 0, fun _ => f, rfl, rfl, fun _ => hf, he, .pure _ _ _⟩, .start ok (by decide) rep .effect⟩
theorem prints (s : String) : Ev StaysAt (printL s : M XP Unit) := Pkg04State08.Examples.printL_stays s

example : DependsOn g st0 0 0 [0, 1] := map_depends (caller 0 (fun _ => prints _) rfl) (fun _ _ _ _ _ _ _ _ => Calm.pure _ _)
example : DependsOn g st0 3 0 [0] := slice_depends (caller 3 (fun _ => prints _) rfl)
example := search_depends (caller 4 (p := scanR true (xjEq O (num 1)) 0) (fun _ => prints _) rfl)

example : ∃ a : Option Nat, (∃ ks, Path E A (findR true false J.truthy M.pure) ks a) ∧ (∃ s, Reader (runEff g 5 st0) 5 0 (some .length) s) ∧ ∀ n, n < A.len → (∀ m, a = some m → if false then m ≤ n else n ≤ m) →
    ∃ s, Reader (runEff g 5 st0) 5 0 (some (.idx n)) s := find_depends (last := false) (caller 5 (f := fun r => printL (J.value (.prim (.bool r.isSome)))) (fun _ => prints _) rfl) (fun _ _ _ _ _ _ => Calm.pure _ _)

/-- `(x) => x.a` for the state proxy of the element 1, once it was read. -/
def h2 : H XP := ⟨[⟨.ho 0, [(.length, 2), (.idx 1, 4)], 1, true, 0⟩, ⟨.ho 1, [], 3, false, 0⟩], os, 5, some .effect, 1, false, [], [], [], [(3, .ver 0), (4, .js (.prx 1))]⟩
example : Calm E eq0 0 σ A h2 (vGet E (.prx 1) kA) := Calm.get base (by decide) (fun h' hl _ => by
  obtain ⟨r, h1, h3⟩ := hl.tgt 1 _ (rfl : prxAt h2 1 = some _)
  refine ⟨r, h1, .inr (.inl ?_)⟩
  rw [h3, hl.objs]; rfl)

theorem printL_good (s : String) : StateExt.Good E (printL s : M XP Unit) := fun h hw => ⟨⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩, ⟨fun _ r hr => ⟨r, hr, rfl, rfl, rfl, fun _ h => h⟩, fun _ o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩⟩
theorem printL_fresh (s : String) : FreshOp (printL s : M XP Unit) := fun _ _ _ hf => ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩

/-- The functions that a program calls have a property that sequencing keeps. -/
def CallsHave (W : ∀ {α : Type}, H XP → Prg (SV XP) (Res XP α) → Prop) {α : Type} : RP XP α → Prop
  | .ret _ => True
  | .len k => ∀ n, CallsHave W (k n)
  | .has _ k => ∀ b, CallsHave W (k b)
  | .get _ k => ∀ x, CallsHave W (k x)
  | .call f k => Ev W f ∧ ∀ y, CallsHave W (k y)

section have_
variable {W : ∀ {α : Type}, H XP → Prg (SV XP) (Res XP α) → Prop} (L : Pkg04State06.Prm E W)
include L

theorem CallsHave.on {α : Type} : ∀ {p : RP XP α}, CallsHave W p → Ev W (p.on E (.prx 0))
  | .ret a, _ => L.pure a
  | .len k, h => L.bind (fun n => CallsHave.on (p := k n) (h n)) (L.bind (fun _ => L.pure _) (L.vGet _ _))
  | .has n k, h => L.bind (fun b => CallsHave.on (p := k b) (h b)) (prm_vHas L _ _)
  | .get n k, h => L.bind (fun x => CallsHave.on (p := k x) (h x)) (L.vGet _ _)
  | .call f k, h => L.bind (fun y => CallsHave.on (p := k y) (h.2 y)) h.1

omit L in
theorem CallsHave.bind {α β : Type} : ∀ {p : RP XP α} {q : α → RP XP β}, CallsHave W p → (∀ a, CallsHave W (q a)) → CallsHave W (p.bind q)
  | .ret a, _, _, hq => hq a
  | .len k, _, h, hq => fun n => CallsHave.bind (p := k n) (h n) hq
  | .has n k, _, h, hq => fun b => CallsHave.bind (p := k b) (h b) hq
  | .get n k, _, h, hq => fun x => CallsHave.bind (p := k x) (h x) hq
  | .call f k, _, h, hq => ⟨h.1, fun y => CallsHave.bind (p := k y) (h.2 y) hq⟩

theorem map_have : ∀ ns, CallsHave W (mapGo M.pure ns)
  | [] => trivial
  | n :: ns => fun b => by
    cases b
    · exact CallsHave.bind (map_have ns) (fun _ => trivial)
    · exact fun x => ⟨L.pure x, fun y => CallsHave.bind (map_have ns) (fun _ => trivial)⟩

omit L in
theorem slice_have : ∀ ns, CallsHave W (sliceGo ns)
  | [] => trivial
  | n :: ns => fun b => by
    cases b
    · exact CallsHave.bind (slice_have ns) (fun _ => trivial)
    · exact fun x => CallsHave.bind (slice_have ns) (fun _ => trivial)

omit L in
theorem scan_have (p : XJ XP → Bool) : ∀ ns, CallsHave W (scanGo true p ns)
  | [] => trivial
  | n :: ns => fun x => by
    show CallsHave W (if p x then _ else _)
    split
    · trivial
    · exact scan_have p ns

theorem find_have : ∀ ns, CallsHave W (findGo true J.truthy M.pure ns)
  | [] => trivial
  | n :: ns => fun x => ⟨L.pure x, fun y => by
    show CallsHave W (if J.truthy y then _ else _)
    split
    · trivial
    · exact find_have ns⟩

/-- The functions of the effects have such a property when printing has it. -/
theorem effects_have (hp : ∀ s, Ev W (printL s : M XP Unit)) (e : Nat) : Ev W (bodyOf e) := by
  match e with
  | 0 => exact L.bind (fun _ => hp _) (CallsHave.on L (fun n => map_have L _))
  | 1 => exact L.bind (fun _ => hp _) (L.vGet _ _)
  | 2 => exact L.bind (fun _ => hp _) (L.vGet _ _)
  | 3 => exact L.bind (fun _ => hp _) (CallsHave.on L (fun n => slice_have _))
  | 5 => exact L.bind (fun _ => hp _) (CallsHave.on L (fun n => find_have L _))
  | 4 | e + 6 => exact L.bind (fun _ => hp _) (CallsHave.on L (fun n => scan_have _ _))

end have_

theorem tgraph : TGraph E 0 g where
  eff := fun e => ⟨.effect, bodyOf e, rfl, fun eq σ h hf => effects_have (prm_fresh base.fresh) (fun s _ _ _ hf => printL_fresh s _ _ _ hf) e h eq σ hf, effects_have (prm_good base.good) printL_good e⟩
  teardown := fun _ _ _ h => by cases h
  cell := cells

/-- The state after the first flush, and its memory: the element 1 is the state proxy 1. -/
def st1 : St (SV XP) := match flush g 9 st0 with | .ok st' => st' | _ => st0
def h1 : H XP := memOf st1
def q0 : PR XP := ⟨.ho 0, [(.length, 2), (.idx 0, 3), (.idx 1, 5)], 1, true, 0⟩

theorem world : World E g st1 h1 := by
  have a : SReach g st1 ∧ TReach E 0 g st1 := by
    have b : SReach g st0 ∧ TReach E 0 g st0 := ⟨.init σ h rfl, .init σ h rfl ok.wf ok.fresh (Nat.zero_le _)⟩
    unfold st1
    split
    · rename_i st' hf; exact ⟨.flushOk 9 b.1 hf, .flushOk 9 b.2 hf⟩
    · exact b
  obtain ⟨⟨m, c1, c2, c3, _⟩, _⟩ := treach_inv tgraph a.2
  have : h1 = m := by unfold h1 memOf; rw [c1]
  exact ⟨fun _ => trivial, ⟨rfl, fun _ _ _ _ hv hw => by obtain ⟨_, rfl⟩ := hv; obtain ⟨_, rfl⟩ := hw; rfl⟩, fun _ _ _ => rfl, a.1, by rw [this]; exact c1, by rw [this]; exact ⟨c2, c3⟩⟩
theorem awake (e : Nat) (he : e < 6) : Awake g st1 e := by
  match e, he with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem at0 : prxAt h1 0 = some q0 := by decide +kernel
theorem at1 : prxAt h1 1 = some ⟨.ho 1, [], 4, false, 0⟩ := by decide +kernel
theorem objs1 : h1.objs = os := by decide +kernel
theorem cur1 : Pkg04State05.cur h1 st1.src.val 2 = .js (num 2) ∧ Pkg04State05.cur h1 st1.src.val 3 = .js (num 1) ∧ Pkg04State05.cur h1 st1.src.val 5 = .js (.prx 1) := by decide +kernel

/-- The proxy still holds `[1, {}]`. -/
theorem rep1 : RepR E h1 st1.src.val 0 q0 A where
  rec_ := at0
  arr := rfl
  tgt := by rw [objs1]; exact arrT
  len := ⟨2, .int 2, rfl, cur1.1, .inl rfl⟩
  small := by decide
  els := fun n => by
    match n with
    | 0 => show OptR _ (slotV (Pkg04State05.cur h1 st1.src.val 3)) _; rw [cur1.2.1]; exact Img.refl _ _ _
    | 1 => show OptR _ (slotV (Pkg04State05.cur h1 st1.src.val 5)) _; rw [cur1.2.2]; exact .inr ⟨1, _, rfl, at1, rfl, trivial⟩
    | n + 2 =>
      have : elem E h1 st1.src.val q0 (.idx (n + 2)) = none := by
        have hs : srcOf q0.sources (.idx (n + 2)) = none := rfl
        have ht : tGop E h1.objs q0.target (.idx (n + 2)) = none := by rw [objs1]; exact tgop _ (Nat.le_add_left 2 n)
        unfold elem
        simp only [hs, ht]
      rw [this]; trivial
  wf := rep.wf
  vals := fun n s hs => by
    match n with
    | 0 => cases hs; exact .inr ⟨_, cur1.2.1, by rintro ⟨_, h | h⟩ <;> cases h⟩
    | 1 => cases hs; exact .inr ⟨_, cur1.2.2, by rintro ⟨h, _⟩; cases h⟩
    | n + 2 => cases hs

theorem reads0 : Reader st1 0 0 (some .length) 2 := ⟨by decide +kernel, h1, q0, world.mem, at0, rfl⟩
theorem reads1 : Reader st1 1 0 (some .length) 2 := ⟨by decide +kernel, h1, q0, world.mem, at0, rfl⟩
theorem reads2 : Reader st1 2 0 (some (.idx 1)) 5 := ⟨by decide +kernel, h1, q0, world.mem, at0, rfl⟩

/-- `a[2] = 7` runs the effects 0 and 1 again. -/
example : 1 ∈ (topRun g (top (setValY E (.prx 0) (.idx 2) (num 7))) st1).sched :=
  index_reruns (k := .length) base world (awake 1 (by decide)) reads1 rfl rep1 (by decide) (by decide) (.inl rfl) _
/-- `a.length = 1` runs the effects 1 and 2 again. -/
example : 2 ∈ (topRun g (top (setValY E (.prx 0) .length (.prim (E.O.ofNat 1)))) st1).sched :=
  truncate_reruns base world (awake 2 (by decide)) reads2 rfl rep1 (by decide) (.inr ⟨1, rfl, by decide, rfl⟩)
/-- `a.push(5)` runs effect 0 again, and `a.reverse()` effect 2: the element 1 is `1` instead of the object. -/
example : 0 ∈ (topRun g (top (M.bind ((Meth.push [num 5]).run (proxyOps E (.prx 0) (Cmp.str.op E J))) (fun _ => M.pure ()))) st1).sched :=
  methods_rerun base world (awake 0 (by decide)) reads0 rfl rep1 (cmp_str 0) _ (push_eq (le := J.leStr) rep.wf _ (by decide)) (.inr ⟨rfl, by decide⟩)
example : 2 ∈ (topRun g (top (M.bind (Meth.reverse.run (proxyOps E (.prx 0) (Cmp.str.op E J))) (fun _ => M.pure ()))) st1).sched :=
  methods_rerun base world (awake 2 (by decide)) reads2 rfl rep1 (cmp_str 0) _ (reverse_eq (le := J.leStr) rep.wf (by decide))
    (.inl ⟨1, rfl, Apart.ne prim (v := .ho 1) (w := num 1) (by rintro (h | h) <;> cases h) (fun _ h => by cases h) (fun _ h => by cases h)⟩)

/-- `a.fill(o)`, where `a[1]` is a state proxy of `o`, stores another state proxy and runs effect 2 again; the contents are the same up to `Img`, so that this is a case of `methods_rerun_seen` and not of `methods_rerun`. -/
example : 2 ∈ (topRun g (top (M.bind ((Meth.fill (.ho 1) 1 none).run (proxyOps E (.prx 0) (Cmp.str.op E J))) (fun _ => M.pure ()))) st1).sched := by decide +kernel
example := methods_rerun_seen (o := .prx 0) base world (awake 2 (by decide)) reads2 rfl rep1 rfl (cmp_str 0) (.fill (.ho 1) 1 none) (fill_eq (le := J.leStr) (.ho 1) 1 none (by decide))

end SvelteReactivity.Pkg04State09.Examples
