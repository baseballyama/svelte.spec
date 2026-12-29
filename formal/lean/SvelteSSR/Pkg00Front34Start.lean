/-
  Annex D.7 (SvelteSSR), work package 00-front-34: `hydrate` leaves the component that `mount` creates (conformance.profile.hydration).

  * `beginH`, `hydrateH`, `runH`: `hydrate` on the machine of package 00-front-27. The flag is truthy, so an `{#await}` and a boundary show what the server rendered, and not `true`, so the content behind a
    `$effect.pre` is created after its first run, as by `mount` (`Pkg00Front26.prgScript`). The flag of hydration is switched off when the content was claimed, as in
    HydrateRoot (sec-hydrateroot): it is no signal of the document, so this is no write. In `Pkg00Front26.begin` it is one, which gives all signals of later content
    other versions than after `mount`.
  * `AppZ.alike`: nothing that is created while the component is hydrated asks whether it is hydrated. This is so if the source has no `{#await}` and no boundary with a
    `pending` snippet (`freeT`), or if every `{#await}` that is reached has a value that is no thenable, no boundary with a `pending` snippet is reached, and nothing was thrown (`calm`).
  * `hydrate_is_mount`: for such a component `hydrate` on the output of `render` leaves the machine of `mount`, so all operations that follow do the same after both.
-/
import SvelteSSR.Pkg00Front34Machine

namespace SvelteSSR.Pkg00Front34

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23 SvelteSSR.Pkg00Front26
open SvelteSSR.Pkg00Front11 hiding inst instL Made
open SvelteSSR.Pkg00Front27 (AppZ OpZ StZ StepZ startZ opsZ runZ renderZ mountW)
open SvelteSSR.Pkg00Front31 (BackZ reads_back)
open SvelteSSR.Pkg00Front28 (parseBody parseHead)
open SvelteSSR.Pkg00Front25 (renderY renderHeadY bodyY headY)

set_option autoImplicit false

/-! ## Creation that does not reach the flag -/

/-- `OkE` as a test. -/
def okE (i : Nat) : CE → Bool
  | .lit _ => true
  | .get s => !s.1.isEmpty || decide (i < s.2)
  | .memo _ e | .prop e | .nth e _ | .un _ e => okE i e
  | .add a b | .cat a b | .eq a b => okE i a && okE i b
  | .cond c a b => okE i c && okE i a && okE i b

theorem okE_ok {i : Nat} : ∀ {e : CE}, okE i e = true → OkE i e
  | .lit _, _ => trivial
  | .get s, h => fun hs => by simpa [okE, hs] using h
  | .memo _ e, h | .prop e, h | .nth e _, h | .un _ e, h => okE_ok (e := e) h
  | .add a b, h | .cat a b, h | .eq a b, h => by simp only [okE, Bool.and_eq_true] at h; exact ⟨okE_ok h.1, okE_ok h.2⟩
  | .cond c a b, h => by simp only [okE, Bool.and_eq_true] at h; exact ⟨okE_ok h.1.1, okE_ok h.1.2, okE_ok h.2⟩

/-- No derived in the expression reads the flag. -/
def okT (i : Nat) : CE → Bool
  | .lit _ | .get _ => true
  | .memo _ e => okE i e && okT i e
  | .prop e | .nth e _ | .un _ e => okT i e
  | .add a b | .cat a b | .eq a b => okT i a && okT i b
  | .cond c a b => okT i c && okT i a && okT i b

theorem okT_ok {i : Nat} {x : V → V} : ∀ {e : CE}, okT i e = true → TblOff i x (subs e)
  | .lit _, _ | .get _, _ => tbl_nil
  | .memo s e, h => by
    simp only [okT, Bool.and_eq_true] at h
    exact subs_off (e := .memo s e) (okE_ok h.1)
  | .prop e, h | .nth e _, h | .un _ e, h => by unfold subs; exact okT_ok (e := e) h
  | .add a b, h | .cat a b, h | .eq a b, h => by simp only [okT, Bool.and_eq_true] at h; unfold subs; exact tbl_append (okT_ok h.1) (okT_ok h.2)
  | .cond c a b, h => by simp only [okT, Bool.and_eq_true] at h; unfold subs; exact tbl_append (tbl_append (okT_ok h.1.1) (okT_ok h.1.2)) (okT_ok h.2)

/-- `IsF` as a test. -/
def isF (i : Nat) : CE → Bool
  | .get s => s = flag i
  | .prop c => isF i c
  | _ => false

theorem isF_ok {i : Nat} : ∀ {c : CE}, isF i c = true → IsF i c
  | .get s, h => by simpa [isF, IsF] using h
  | .prop c, h => isF_ok (c := c) h
  | .lit _, h | .memo _ _, h | .nth _ _, h | .un _ _, h | .add _ _, h | .cat _ _, h | .eq _ _, h | .cond _ _ _, h => by cases h

/-- **The evaluation of the expression in the state `S` does not depend on the flag**: the expression does not name it, or asks only whether it is `true` (`stageC`), or names it only in the operand of a
    condition that is not evaluated. The first mode of an `{#await}` (`awaitScript`) names the flag for a thenable only (step 8.c.vi of sec-createawaitblock). -/
def seeE (i : Nat) (e : CE) (S : Sto) : Bool := okE i e || ((stageC e).elim false (isF i)) || match e with
  | .cond c a b => okE i c && okT i (.cond c a b) && if (ev (subs (.cond c a b)) c S).2.1.v.truthy then okE i a else okE i b
  | _ => false

theorem seeE_run {i : Nat} {x : V → V} [Same x] {e : CE} {S : Sto} (h : seeE i e S = true) :
    Pkg00Front22.run e (S.off i x) = ((Pkg00Front22.run e S).1.off i x, (Pkg00Front22.run e S).2) := by
  unfold seeE at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact run_off (okE_ok h) S
    · cases hc : stageC e with
      | none => rw [hc] at h; cases h
      | some c => rw [hc] at h; exact run_stage hc (isF_ok h) S
  · cases e with
    | cond c a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hT := okT_ok (x := x) h2
      unfold Pkg00Front22.run
      generalize subs (.cond c a b) = T at hT h3 ⊢
      simp only [ev]; rw [ev_off hT (e := c) S (okE_ok h1)]; dsimp only
      split at h3
      · rename_i ht; rw [ite_eq_left ht, ite_eq_left ht, ev_off hT (e := a) _ (okE_ok h3)]
      · rename_i ht; rw [ite_eq_right ht, ite_eq_right ht, ev_off hT (e := b) _ (okE_ok h3)]
    | _ => cases h

/-- The state after one statement of a script. -/
def aft (L : Path) (env : Env) (s : Stmt) (S : Sto) (j : Nat) : Sto := match s with
  | .state e => (Pkg00Front22.run (e.close env) S).1.put (.get (L, env.length)) (Pkg00Front22.run (e.close env) S).2.1
  | .log _ e => (Pkg00Front22.run (e.close env) S).1
  | .eff .pre l fn td => (runP (specOf L j env .pre l fn td) S).1
  | _ => S

/-- The expressions that a script evaluates while its instance is created do not read the flag. -/
def seeSc (i : Nat) (L : Path) : Nat → Env → List Stmt → Sto → Bool
  | _, _, [], _ => true
  | j, env, s :: ss, S => (match s with
    | .state e => seeE i (e.close env) S && okE i (.get (L, env.length))
    | .log _ e => okE i (e.close env)
    | .eff .pre _ fn _ => (fn.map (Act.close env)).all fun | .log _ e => okE i e | .set s e => okE i (.get s) && okE i e | .skip => true
    | _ => true) && seeSc i L (j + 1) (s.bind L env) ss (aft L env s S j)

/-- A test for each item, in the state in which it is created. -/
def seeKeys (t : Nat → Sto → Bool) (f : Nat → Sto → Made Nd) : List Nat → Sto → Bool
  | [], _ => true
  | k :: ks, S => t k S && seeKeys t f ks (f k S).S

mutual
/-- **The creation of the node evaluates no expression that names the flag**: it follows `inst` through the branches that are created. -/
def seeT (i : Nat) : Tm → Path → Env → Sto → Bool
  | .text e, _, env, _ => okE i (e.close env)
  | .el _ as _ kids, L, env, S => as.all (fun a => okE i (a.2.close env)) && seeL i kids L 0 env (newAs env as S).1
  | .ifb c a b, L, env, S =>
    let q := newRec "" (c.close env) S
    okE i (c.close env) && if q.2.v.v.truthy then seeL i a (L ++ [0]) 0 env q.1 else seeL i b (L ++ [1]) 0 env q.1
  | .each keyed c body, L, env, S =>
    let e := c.close env
    let q := newRec "" e S
    okE i e && seeKeys (fun k S => seeL i body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) (putVar ((Blk.each keyed body).var L e k) q.2.v k S).1)
      (fun k S =>
        let p := putVar ((Blk.each keyed body).var L e k) q.2.v k S
        let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) p.1
        ⟨r.S, r.evs, .item k S.now true false r.n, p.2 ++ r.ws⟩) (keysOf keyed q.2.v.v) q.1
  | .comp ps sc body, L, env, S =>
    let penv := propEnv env ps
    seeSc i L 0 penv sc S && seeL i body L 0 (scriptEnv L penv sc) (runSc L 0 penv sc S).S

/-- `seeT` of a fragment. -/
def seeL (i : Nat) : List Tm → Path → Nat → Env → Sto → Bool
  | [], _, _, _, _ => true
  | t :: ts, L, j, env, S => seeT i t (L ++ [j]) env S && seeL i ts L (j + 1) env (inst t (L ++ [j]) env S).S
end

section
variable {i : Nat} {x : V → V}

theorem newAs_see {env : Env} : ∀ {as : List (String × Exp)} (S : Sto), (as.all fun a => okE i (a.2.close env)) = true →
    newAs env as (S.off i x) = ((newAs env as S).1.off i x, (newAs env as S).2)
  | [], _, _ => rfl
  | a :: as, S, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [newAs]
    rw [newRec_off _ (okE_ok h.1), newAs_see _ h.2]

theorem runSc_see [Same x] (L : Path) : ∀ {ss : List Stmt} (j : Nat) {env : Env} (S : Sto), seeSc i L j env ss S = true → runSc L j env ss (S.off i x) = madeOff i x (runSc L j env ss S)
  | [], _, _, _, _ => rfl
  | s :: ss, j, env, S, h => by
    simp only [seeSc, Bool.and_eq_true] at h
    have h2 := h.2
    cases s with
    | state e =>
      simp only [Bool.and_eq_true] at h
      dsimp only [aft] at h2
      simp only [runSc]; rw [seeE_run h.1.1]; dsimp only
      rw [put_off _ (get_ne (okE_ok (e := .get _) h.1.2)), runSc_see L (j + 1) _ h2]; rfl
    | derived e => exact runSc_see L (j + 1) S h.2
    | log l e => dsimp only [aft] at h2; simp only [runSc]; rw [run_off (okE_ok h.1)]; dsimp only; rw [runSc_see L (j + 1) _ h2]; rfl
    | eff k l fn td =>
      cases k with
      | pre =>
        have hf : ∀ a ∈ (specOf L j env .pre l fn td).fn, OkA i a := fun a ha => by
          have := List.all_eq_true.mp h.1 a ha
          cases a with
          | log _ e => exact okE_ok this
          | set s e => simp only [Bool.and_eq_true] at this; exact ⟨okE_ok (e := .get s) this.1, okE_ok this.2⟩
          | skip => trivial
        dsimp only [aft] at h2
        unfold runP at h2
        simp only [runSc]
        unfold runP
        rw [runFn_off _ _ _ hf]
        simp only [outOff]
        rw [runSc_see L (j + 1) _ h2]
        simp only [madeOff, markM_off]
      | user | mount | destroy => simp only [runSc]; rw [runSc_see L (j + 1) S h.2]; rfl

theorem mkKeys_see {t : Nat → Sto → Bool} {f : Nat → Sto → Made Nd} (hf : ∀ k S, t k S = true → f k (S.off i x) = madeOff i x (f k S)) : ∀ (ks : List Nat) (S : Sto),
    seeKeys t f ks S = true → mkKeys f ks (S.off i x) = madeOff i x (mkKeys f ks S)
  | [], _, _ => rfl
  | k :: ks, S, h => by
    simp only [seeKeys, Bool.and_eq_true] at h
    simp only [mkKeys]; rw [hf k S h.1]; simp only [madeOff]; rw [mkKeys_see hf ks _ h.2]
    simp only [madeOff, markM_off]

mutual
theorem inst_see [Same x] : ∀ {t : Tm} (L : Path) {env : Env} (S : Sto), seeT i t L env S = true → inst t L env (S.off i x) = madeOff i x (inst t L env S)
  | .text e, L, env, S, h => by simp only [inst]; rw [newRec_off _ (okE_ok h)]; rfl
  | .el tag as click kids, L, env, S, h => by
    simp only [seeT, Bool.and_eq_true] at h
    simp only [inst]; rw [newAs_see S h.1]; dsimp only; rw [instL_see (ts := kids) L 0 _ h.2]
    simp only [madeOff, markM_off]
  | .ifb c a b, L, env, S, h => by
    simp only [seeT, Bool.and_eq_true] at h
    simp only [inst]; rw [newRec_off _ (okE_ok h.1)]; dsimp only
    have h2 := h.2
    split at h2
    · rename_i ht; rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, instL_see (ts := a) _ 0 _ h2]; simp only [madeOff, markM_off, off_now]
    · rename_i ht; rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, instL_see (ts := b) _ 0 _ h2]; simp only [madeOff, markM_off, off_now]
  | .each keyed c body, L, env, S, h => by
    simp only [seeT, Bool.and_eq_true] at h
    simp only [inst]; rw [newRec_off _ (okE_ok h.1)]; dsimp only
    rw [mkKeys_see (fun k S h => by
      rw [putVar_off (var_ne _ _ _ _)]; dsimp only; rw [instL_see (ts := body) _ 0 _ h]; rfl) _ _ h.2]
    simp only [madeOff, markM_off, off_now]
  | .comp ps sc body, L, env, S, h => by
    simp only [seeT, Bool.and_eq_true] at h
    simp only [inst]; rw [runSc_see L 0 S h.1]; simp only [madeOff]; rw [instL_see (ts := body) L 0 _ h.2]
    simp only [madeOff, markM_off, off_now]

theorem instL_see [Same x] : ∀ {ts : List Tm} (L : Path) (j : Nat) {env : Env} (S : Sto), seeL i ts L j env S = true → instL ts L j env (S.off i x) = madeOff i x (instL ts L j env S)
  | [], _, _, _, _, _ => rfl
  | t :: ts, L, j, env, S, h => by
    simp only [seeL, Bool.and_eq_true] at h
    simp only [instL]; rw [inst_see (t := t) _ S h.1]; simp only [madeOff]; rw [instL_see (ts := ts) L (j + 1) _ h.2]
    simp only [madeOff, markM_off]
end
end

/-! ## The start of a component that is hydrated -/

/-- The value of the flag after hydration. -/
def done : V := ⟨.bool false, none⟩

/-- **The end of `hydrate` after the content was claimed** (sec-hydrateroot): what follows from its side effects, with the flag on, which only an `{#await}` reads; then the flag is off for everything
    that is created later, and the boundaries whose `pending` snippet was hydrated wait for their content (svelte-boundary.hydrate.pending), of which there is
    none if the component does not name the flag (`free`). -/
def beginH (free : Bool) (i : Nat) (S : Sto) (n : Nd) (evs : List Ev) : W :=
  let w := (absorb (!free) .out deepest bare none evs ({ S := S, t := n : W }).ensure).off i fun _ => done
  if free then w else (bnds w.t).foldl (fun w b => if (w.S.val (.get b.mode)).v = .num 3 then w.shows b else w) w

/-- The number of the flag: it comes after the props. -/
abbrev at_ (p : AppZ) : Nat := p.props.length

/-- The scope of the script of the component. -/
def rootEnv (p : AppZ) : Env := propEnv [] (p.props.map fun v => (.lit v, false))

/-- The rest of the script, and the scope and the state in which it runs. -/
def restSc (thr : Bool) (p : AppZ) : List Stmt := (p.prog true thr).lower.script.tail

/-- The body of the component does not name the flag: there is no `{#await}` and no boundary with a `pending` snippet, also not in content that is not created. -/
def _root_.SvelteSSR.Pkg00Front27.AppZ.free (thr : Bool) (p : AppZ) : Bool := (restSc thr p).all (freeS (at_ p)) && freeL (at_ p) (p.prog true thr).lower.body

/-- The state after the flag was declared with the value `b`. -/
def flagged (p : AppZ) (b : Val) : Sto := Sto.empty.put (.get (flag (at_ p))) ⟨b, none⟩

/-- The value of the flag while a component is hydrated. -/
abbrev on : Val := .num 1

/-- **The program that `hydrate` runs**: that of `mount` with the flag on. -/
def progH (thr : Bool) (p : AppZ) : App := let q := (p.prog false thr).lower; { q with script := .state (.lit on) :: q.script.tail }

/-- The state after the script. -/
def scripted (thr : Bool) (p : AppZ) (b : Val) : Made Effs := runSc [] 1 (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p) (flagged p b)

/-- The attribute `autofocus` of a new element. -/
def focuses : Ev → Bool
  | .log (some _) l _ => l = focusL
  | _ => false

/-- What the side effect starts is the same while a component is hydrated and otherwise, and changes neither the state nor the tree: it is a log, an `autofocus`, or the first run of an `{#await}` whose value is no
    thenable and is shown already. No exception, no thenable, no effect with statements that runs at once. -/
def hush (i : Nat) (S : Sto) (t : Nd) (e : Ev) : Bool := (markOf e).isNone && (!stirs e || focuses e) && (match e with
    | .log (some _) l _ => l != tookL && l != ownM
    | _ => true) && match awaitOf e with
  | none => true
  | some (_, .prom _) => false
  | some (L, v) => match (awts t).find? (·.L == L) with
    | none => true
    | some a => okE i (.get a.st) && okE i (.get a.val) && decide ((S.val (.get a.st)).v = .num 2) && decide ((S.val (.get a.val)).v = v)

/-- Creation evaluates no expression that reads the flag, what it logs starts nothing that depends on hydration (`hush`), and no boundary shows its `pending` snippet. -/
def _root_.SvelteSSR.Pkg00Front27.AppZ.calm (thr : Bool) (p : AppZ) : Bool :=
  let r := inst (p.prog false thr).lower.tm [] [] .empty
  seeSc (at_ p) [] 1 (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p) (flagged p (.bool false)) &&
    seeL (at_ p) (p.prog false thr).lower.body [] 0 (scriptEnv [] (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p)) (scripted thr p (.bool false)).S &&
    r.evs.all (hush (at_ p) r.S r.n) && ((prgs r.n).all fun P => okE (at_ p) (.get P.stage) && decide ((r.S.val (.get P.stage)).v ≠ .num 3)) && (bnds r.n).all fun b => okE (at_ p) (.get b.mode) && decide ((r.S.val (.get b.mode)).v ≠ .num 3)

/-- **Nothing that is created while the component is hydrated asks whether it is.** -/
def _root_.SvelteSSR.Pkg00Front27.AppZ.alike (thr : Bool) (p : AppZ) : Bool := p.free thr || p.calm thr

/-- The machine that `hydrate` leaves if the content was claimed. -/
def hydrated (thr : Bool) (p : AppZ) : W :=
  let r := inst (progH thr p).tm [] [] .empty
  beginH (p.free thr) (at_ p) (r.S.sync r.n) r.n r.evs

/-- **`hydrate(component, { target, props })`** on a target with the children `ns` and the nodes `hs` in `document.head`, if they are those that the server renders (`Pkg00Front27.hydrateW`). -/
def hydrateH (M : Markers) (thr : Bool) (p : AppZ) (ns hs : List (DNode Unit)) : Option W :=
  let q := (p.prog true thr).lower
  if ns = bodyY true M q ∧ hs = headY true M q then
    (Pkg00Front22.hydrateApp M q (Pkg00Front22.bodyNodes M q) (Pkg00Front22.headPieces M q)).map fun _ => hydrated thr p
  else none

/-- A component that is hydrated: `hydrate` on what the HTML parser of package 00-front-28 makes of the two strings of `render`, then the operations. -/
def runH (M : Markers) (thr : Bool) (p : AppZ) (body head : Str) (ops : List OpZ) : Option (StZ × List StepZ) :=
  (hydrateH M thr p (parseBody body) (parseHead head)).map fun w =>
    let m := startZ w
    let r := opsZ ops m.1
    (r.1, m.1.see m.2 :: r.2)

/-- `hydrate` succeeds on the output of `render`, for every component of the language. -/
theorem hydrated_eq (M : Markers) (thr : Bool) (p : AppZ) : hydrateH M thr p (bodyY true M (p.prog true thr).lower) (headY true M (p.prog true thr).lower) = some (hydrated thr p) := by
  obtain ⟨r, h1, -⟩ := Pkg00Front22.hydrate_runs M (p.prog true thr).lower [] [] (fun _ h => by cases h) []
  simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, Option.map_eq_some_iff] at h1
  obtain ⟨q, hq, rfl⟩ := h1
  unfold hydrateH
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl⟩, hq, Option.map_some]

/-! ## The two programs -/

theorem root_env (p : AppZ) : OkV (at_ p) (rootEnv p ++ [.get (flag (at_ p))]) := by
  have hl : (rootEnv p).length = at_ p := by simp [rootEnv, propEnv]
  refine ⟨⟨.get (flag (at_ p)), by rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl, (rfl : flag (at_ p) = flag (at_ p))⟩, fun j c hj hc => ?_⟩
  by_cases h : j < (rootEnv p).length
  · rw [List.getElem?_append_left h] at hc
    simp only [rootEnv, propEnv, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hc
    obtain ⟨v, _, rfl⟩ := hc
    trivial
  · rw [List.getElem?_append_right (by omega)] at hc
    have := (List.getElem?_eq_some_iff.mp hc).1
    simp only [List.length_singleton] at this
    omega

/-- Another flag that is not `true`. -/
def turn (b : Val) (v : V) : V := if v.v = .bool false then ⟨b, none⟩ else v

instance turn_on : Same (turn on) := ⟨fun v => by unfold turn; split <;> simp_all⟩

/-- A flag that is off, or has another value for each number. -/
def pin (n : Nat) (v : V) : V := if v.v = .bool true then ⟨.bool true, some n⟩ else done

instance pin_same (n : Nat) : Same (pin n) := ⟨fun v => by unfold pin; split <;> simp_all [done]⟩

/-- A store that no such change changes has the flag off. -/
theorem pin_off {i : Nat} {S : Sto} (h : ∀ n, S.off i (pin n) = S) : S.off i (fun _ => done) = S := by
  have h1 : ∀ n, pin n (S.val (.get (flag i))) = S.val (.get (flag i)) := fun n => by
    have := congrFun (congrArg Sto.val (h n)) (.get (flag i))
    simpa [Sto.off] using this
  have h2 : S.val (.get (flag i)) = done := by
    have a := h1 0; have b := h1 1
    unfold pin at a b
    split at a
    · rename_i ht; rw [ite_eq_left ht, ← a] at b; cases b
    · exact a.symm
  unfold Sto.off
  congr 1
  funext c
  by_cases hc : c = .get (flag i)
  · subst hc; simp [h2]
  · simp [hc]

theorem pin_offW {i : Nat} {w : W} (h : ∀ n, w.off i (pin n) = w) : w.off i (fun _ => done) = w := by
  have h1 := pin_off fun n => congrArg W.S (h n)
  have h2 := pin_off fun n => congrArg W.prev (h n)
  have h3 : w.seen.map (Sto.off i fun _ => done) = w.seen := by
    have h3 := fun n => congrArg W.seen (h n)
    unfold W.off at h3
    dsimp only at h3
    cases hs : w.seen with
    | none => rfl
    | some S => rw [hs] at h3; simp only [Option.map, Option.some.injEq] at h3 ⊢; exact pin_off h3
  unfold W.off
  rw [h1, h2, h3]

theorem flagged_off (p : AppZ) {b : Val} {x : V → V} (hx : x done = ⟨b, none⟩) (hb : b.isArr = false) : flagged p b = (flagged p (.bool false)).off (at_ p) x := by
  unfold flagged Sto.put Sto.off
  congr 1
  funext c
  have hb' : ∀ n, (⟨b, none⟩ : V).named n = ⟨b, none⟩ := fun n => by simp [V.named, hb]
  have hd : ∀ n, (⟨.bool false, none⟩ : V).named n = done := fun n => by simp [V.named, Val.isArr, done]
  by_cases h : c = .get (flag (at_ p)) <;> simp [h, hb', hd, hx]

/-- The content of the component from the content of its script. -/
def whole (thr : Bool) (p : AppZ) (b : Val) : Made Nd :=
  let s := scripted thr p b
  let r := instL (p.prog true thr).lower.body [] 0 (scriptEnv [] (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p)) s.S
  let m := markM .trav s.S r.ws
  ⟨r.S, s.evs ++ r.evs, .inst [] 0 (s.n.1.map m.e) r.n (s.n.2.map m.e), .get (flag (at_ p)) :: (s.ws ++ r.ws)⟩

/-- **The two programs differ only in the first value of the flag.** -/
theorem inst_flag (thr : Bool) (p : AppZ) (b : Val) (q : App) (hs : q.script = .state (.lit b) :: restSc thr p) (hb : q.body = (p.prog true thr).lower.body) (hp : q.props = p.props) :
    inst q.tm [] [] .empty = whole thr p b := by
  have hl : (rootEnv p).length = at_ p := by simp [rootEnv, propEnv]
  have he : Stmt.bind [] (rootEnv p) (.state (.lit b)) = rootEnv p ++ [.get (flag (at_ p))] := by simp only [Stmt.bind, hl]
  have hv : scriptEnv [] (rootEnv p) (.state (.lit b) :: restSc thr p) = scriptEnv [] (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p) := by
    rw [← he]; rfl
  have hr : runSc [] 0 (rootEnv p) (.state (.lit b) :: restSc thr p) .empty = { scripted thr p b with ws := .get (flag (at_ p)) :: (scripted thr p b).ws } := by
    simp only [runSc, he, hl]; rfl
  simp only [App.tm, hs, hb, hp, inst]
  rw [show propEnv [] (p.props.map fun v => (.lit v, false)) = rootEnv p from rfl, hr, hv]
  rfl

theorem inst_mount (thr : Bool) (p : AppZ) : inst (p.prog false thr).lower.tm [] [] .empty = whole thr p (.bool false) := inst_flag thr p _ _ rfl rfl rfl

theorem inst_hydrate (thr : Bool) (p : AppZ) : inst (progH thr p).tm [] [] .empty = whole thr p on := inst_flag thr p _ _ rfl rfl rfl

theorem whole_free {thr : Bool} {p : AppZ} (h : p.free thr = true) {b : Val} (x : V → V) [Same x] (hx : x done = ⟨b, none⟩) (hb : b.isArr = false) : whole thr p b = madeOff (at_ p) x (whole thr p (.bool false)) ∧ OkN (at_ p) (whole thr p (.bool false)).n := by
  simp only [AppZ.free, Bool.and_eq_true] at h
  have hv := root_env p
  have h1 := runSc_off (x := x) [] 1 (flagged p (.bool false)) hv h.1
  have h2 := instL_off (x := x) (ts := (p.prog true thr).lower.body) [] 0 (scripted thr p (.bool false)).S (script_ok [] hv h.1) h.2
  have hs : scripted thr p b = madeOff (at_ p) x (scripted thr p (.bool false)) := by unfold scripted; rw [flagged_off p hx hb, h1.1]
  unfold whole
  rw [hs]
  simp only [madeOff] at h2 ⊢
  rw [h2.1]
  refine ⟨by simp only [markM_off], ?_, h2.2, ?_⟩
  · intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact h1.2.1 q hq
  · intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact h1.2.2 q hq

theorem whole_calm {thr : Bool} {p : AppZ} (h1 : seeSc (at_ p) [] 1 (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p) (flagged p (.bool false)) = true)
    (h2 : seeL (at_ p) (p.prog true thr).lower.body [] 0 (scriptEnv [] (rootEnv p ++ [.get (flag (at_ p))]) (restSc thr p)) (scripted thr p (.bool false)).S = true) {b : Val} (x : V → V) [Same x] (hx : x done = ⟨b, none⟩) (hb : b.isArr = false) :
    whole thr p b = madeOff (at_ p) x (whole thr p (.bool false)) := by
  have hs : scripted thr p b = madeOff (at_ p) x (scripted thr p (.bool false)) := by unfold scripted; rw [flagged_off p hx hb, runSc_see [] 1 _ h1]
  unfold whole
  rw [hs]
  simp only [madeOff]
  rw [instL_see (x := x) (ts := (p.prog true thr).lower.body) [] 0 (scripted thr p (.bool false)).S h2]
  simp only [madeOff, markM_off]

theorem off_off (i : Nat) (x : V → V) (y : V) (S : Sto) : (S.off i x).off i (fun _ => y) = S.off i fun _ => y := by
  unfold Sto.off; dsimp only; congr 1; funext c; split <;> rfl

theorem offW_off (i : Nat) (x : V → V) (y : V) (w : W) : (w.off i x).off i (fun _ => y) = w.off i fun _ => y := by
  have h : (w.seen.map (Sto.off i x)).map (Sto.off i fun _ => y) = w.seen.map (Sto.off i fun _ => y) := by
    simp only [Option.map_map]; exact congrArg (fun φ => w.seen.map φ) (funext fun S => off_off i x y S)
  unfold W.off
  dsimp only
  rw [h, off_off, off_off]

theorem fresh_off (i : Nat) (x : V → V) (S : Sto) (n : Nd) : ({ S := S.off i x, t := n } : W).ensure = (({ S := S, t := n } : W).ensure).off i x := rfl

/-! ## What follows from side effects that start nothing that depends on hydration -/

theorem still_stop (o : Nd) : lastStop o none = [] := by
  have : (o.ends.find? fun x => some x.spec.t = none) = none := List.find?_eq_none.mpr fun x _ => by simp
  unfold lastStop; rw [this]; rfl

/-- `w'` is `w` with another value of the flag, `w` has the store `S` and the tree `t`, and nothing was thrown. -/
def Still (i : Nat) (x : V → V) (S : Sto) (t : Nd) (w w' : W) : Prop := w' = w.off i x ∧ w.S = S ∧ w.t = t ∧ w.halt = none

theorem hear_still {i : Nat} {x : V → V} {S : Sto} {t : Nd} {f f' : Nd → List Ev → W → W} (hy hy' : Bool) {q : Path × Val} (hp : ∀ n, q.2 ≠ .prom n)
    (ha : ∀ a, (awts t).find? (·.L == q.1) = some a → okE i (.get a.st) = true ∧ okE i (.get a.val) = true ∧ (S.val (.get a.st)).v = .num 2 ∧ (S.val (.get a.val)).v = q.2)
    {w w' : W} (h : Still i x S t w w') : Still i x S t (hear f hy .out w q) (hear f' hy' .out w' q) := by
  have h0 := h
  obtain ⟨rfl, hS, ht, hh⟩ := h
  obtain ⟨L, v⟩ := q
  unfold hear
  rw [show (w.off i x).halt = w.halt from rfl, show (w.off i x).awt L = w.awt L from rfl, hh]
  cases hw : w.awt L with
  | none => exact h0
  | some a =>
    have hf : (awts t).find? (·.L == L) = some a := by
      unfold W.awt at hw; split at hw
      · cases hw
      · rw [← ht]; exact hw
    obtain ⟨h1, h2, h3, h4⟩ := ha a hf
    have k1 : (w.S.val (.get a.st)).v = .num 2 := by rw [hS]; exact h3
    have k2 : (w.S.val (.get a.val)).v = v := by rw [hS]; exact h4
    have k3 : ((w.S.off i x).val (.get a.st)).v = .num 2 := by rw [off_get (okE_ok (e := .get _) h1)]; exact k1
    have k4 : ((w.S.off i x).val (.get a.val)).v = v := by rw [off_get (okE_ok (e := .get _) h2)]; exact k2
    have k5 : (w.off i x).S = w.S.off i x := rfl
    cases v with
    | prom n => exact absurd rfl (hp n)
    | _ =>
      dsimp only
      rw [k5]
      simp only [k1, k2, k3, k4, decide_true, Bool.and_self, ite_true]
      exact ⟨rfl, hS, ht, rfl⟩

theorem deed_still {i : Nat} {x : V → V} {S : Sto} {t : Nd} {f f' : Nd → List Ev → W → W} (hy hy' : Bool) (o : Nd) (news : List Bnd) {e : Ev} (he : hush i S t e = true) {w w' : W}
    (h : Still i x S t w w') : Still i x S t (deed f hy .out o news w e) (deed f' hy' .out o news w' e) := by
  have ha : Still i x S t (w.add [e]) (w'.add [e]) := by obtain ⟨rfl, hS, ht, hh⟩ := h; exact ⟨rfl, hS, ht, hh⟩
  unfold hush at he
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
  cases e with
  | log t0 l v =>
    cases t0 with
    | none => exact ha
    | some t0 =>
      simp only [Bool.and_eq_true, bne_iff_ne] at h3
      have h2 : l ≠ latchL := by
        rcases h2 with h2 | h2
        · have := h2; simp [stirs] at this; exact this.1
        · have h2 : l = focusL := by simpa [focuses] using h2
          rw [h2]; decide
      unfold deed
      dsimp only
      rw [ite_eq_right h3.1, ite_eq_right h3.1]
      by_cases hl : l = awaitL
      · rw [ite_eq_left hl, ite_eq_left hl]
        simp only [awaitOf, hl, ite_true] at h4
        refine hear_still hy hy' (fun n hn => ?_) (fun a hf => ?_) ha
        · dsimp only at hn; subst hn; cases h4
        · cases v with
          | prom n => cases h4
          | _ => dsimp only at hf h4 ⊢; rw [hf] at h4; simpa [and_assoc] using h4
      · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right h2, ite_eq_right h2]
        by_cases hf : l = focusL
        · rw [ite_eq_left hf, ite_eq_left hf]
          obtain ⟨rfl, hS, ht, hh⟩ := h
          unfold W.asks
          rw [show (w.off i x).t = w.t from rfl]
          split
          · exact ⟨rfl, hS, ht, hh⟩
          · exact ⟨rfl, hS, ht, hh⟩
        · rw [ite_eq_right hf, ite_eq_right hf, ite_eq_right h3.2, ite_eq_right h3.2]; exact ha
  | pre t0 l => have h2 : l ≠ readL := by simpa [stirs, focuses] using h2
                unfold deed; dsimp only; rw [ite_eq_right h2, ite_eq_right h2]
                obtain ⟨rfl, hS, ht, hh⟩ := h; exact ⟨rfl, hS, ht, hh⟩
  | stop t0 l => have h2 : l ≠ prgM := by simpa [stirs, focuses] using h2
                 unfold deed; dsimp only; rw [ite_eq_right h2, ite_eq_right h2]; exact ha
  | run t0 l v => exact ha

theorem deeds_still {i : Nat} {x : V → V} {S : Sto} {t : Nd} {g g' : W → Ev → W} (hb : ∀ b ∈ bnds t, okE i (.get b.mode) = true) (o : Nd) : ∀ {es : List Ev},
    (∀ e ∈ es, hush i S t e = true ∧ ∀ w w', Still i x S t w w' → Still i x S t (g w e) (g' w' e)) → ∀ {w w' : W}, Still i x S t w w' → Still i x S t (deeds g o none es w) (deeds g' o none es w')
  | [], _, w, w', h => by
    have h0 := h
    obtain ⟨rfl, hS, ht, hh⟩ := h
    simp only [deeds, still_stop]
    rw [show (w.off i x).halt = w.halt from rfl, hh]
    exact ⟨rfl, hS, ht, hh⟩
  | e :: es, he, w, w', h => by
    obtain ⟨rfl, hS, ht, hh⟩ := h
    have h1 : Still i x S t (w.add []) ((w.off i x).add []) := ⟨rfl, hS, ht, hh⟩
    have hm : ((w.add []).off i x).mute e = (w.add []).mute e := by
      unfold W.mute
      split
      · rfl
      · split
        · rfl
        · rename_i P _
          show ((bnds w.t).any fun b => under b.L P && ((w.S.off i x).val (.get b.mode)).v = gone) = _
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          exact exists_congr fun b => and_congr_right fun hb' => by rw [off_get (okE_ok (e := .get _) (hb b (by rw [← ht]; exact hb')))]; rfl
    have hn : ∀ (g : W → Ev → W) (w : W), w.halt = none → deeds g o none (e :: es) w = if (w.add []).mute e then deeds g o none es (w.add []) else deeds g o none es (g (w.add []) e) := by
      intro g w hh
      simp only [deeds, still_stop, hh, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
      cases e with
      | log t0 l v =>
        cases t0 with
        | none => simp
        | some t0 =>
          have h3 := (he _ List.mem_cons_self).1
          unfold hush at h3
          simp only [Bool.and_eq_true, bne_iff_ne] at h3
          simp only [ite_eq_right h3.1.2.2]
      | _ => rfl
    have ih := fun {w w'} h => deeds_still (g := g) (g' := g') (x := x) (S := S) (t := t) hb o (es := es) (fun e h => he e (List.mem_cons_of_mem _ h)) (w := w) (w' := w') h
    rw [hn g w hh, hn g' (w.off i x) hh, show (w.off i x).add [] = (w.add []).off i x from rfl, hm]
    split
    · exact ih h1
    · exact ih ((he e List.mem_cons_self).2 _ _ h1)

theorem close_still {i : Nat} {x : V → V} {S : Sto} {t : Nd} {f f' : Nd → List Ev → W → W} {o : Nd} {u w w' : W} (h : Still i x S t w w') :
    Still i x S t (close f o u w) (close f' o (u.off i x) w') := by
  obtain ⟨rfl, hS, ht, hh⟩ := h
  have h1 : ∀ (f : Nd → List Ev → W → W) (u w : W), w.halt = none → close f o u w = u.back w := fun f u w h => by unfold close; simp [h]
  rw [h1 f u w hh, h1 f' _ (w.off i x) hh]
  exact ⟨rfl, hS, ht, hh⟩

/-- **What follows from the side effects of creation is the same in `hydrate` and `mount`**, if they start nothing that depends on hydration. -/
theorem absorb_still {i : Nat} {x : V → V} (hy hy' : Bool) {evs : List Ev} {w : W} (hh : w.halt = none) (he : ∀ e ∈ evs, hush i w.S w.t e = true) (hb : ∀ b ∈ bnds w.t, okE i (.get b.mode) = true)
    (hq : ∀ P ∈ prgs w.t, okE i (.get P.stage) = true ∧ (w.S.val (.get P.stage)).v ≠ .num 3) : Still i x w.S w.t (absorb hy .out deepest bare none evs w) (absorb hy' .out deepest bare none evs (w.off i x)) := by
  rw [show deepest = 63 + 1 from rfl]
  generalize 63 = k
  simp only [absorb]
  rw [show (if hy then w.early evs else evs) = evs by split <;> first | exact early_id (fun P hP => (hq P hP).2) evs | rfl,
    show (if hy' then (w.off i x).early evs else evs) = evs by split <;> first | exact early_id (w := w.off i x) (fun P hP => by rw [show (w.off i x).S = w.S.off i x from rfl, off_get (okE_ok (e := .get _) (hq P hP).1)]; exact (hq P hP).2) evs | rfl]
  split
  · exact ⟨rfl, rfl, rfl, hh⟩
  · have hm : ∀ e ∈ evs, markOf e = none := fun e h => by
      have := he e h; unfold hush at this; simp only [Bool.and_eq_true] at this; exact Option.isNone_iff_eq_none.mp this.1.1.1
    have ho : ∀ w : W, evs.map (w.ownEv bare) = evs := fun w => by
      conv => rhs; rw [← List.map_id evs]
      exact List.map_congr_left fun e h => by unfold W.ownEv; rw [hm e h]; cases e <;> rfl
    have hs : ∀ news, scan news evs.length [] evs = (evs, [], none) := fun news => by
      cases evs with
      | nil => rfl
      | cons e es => simp only [List.length_cons, scan]; rw [quiet_split _ hm]; rfl
    have hr : (w.off i x).holders w.t = w.holders w.t := by
      unfold W.holders
      show (if w.dead then _ else _) = _
      split
      · rfl
      · exact List.filter_congr fun b h => by rw [show (w.off i x).S = w.S.off i x from rfl, off_get (okE_ok (e := .get _) (hb b h))]
    rw [show (w.off i x).t = w.t from rfl, hr, ho, ho, hs]
    refine close_still ?_
    refine deeds_still hb w.t (fun e h => ⟨he e h, fun _ _ h' => ?_⟩) ⟨rfl, rfl, rfl, hh⟩
    exact deed_still hy hy' bare _ (he e h) h'

/-- **`hydrate` leaves the machine that `mount` creates** (conformance.profile.hydration): the same signals with the same versions, the same effect tree, batch, tasks, exceptions and side effects,
    if nothing that is created asks whether the component is hydrated. -/
theorem hydrated_mount {thr : Bool} {p : AppZ} (h : p.alike thr = true) : hydrated thr p = p.mount false thr := by
  unfold hydrated AppZ.mount mountW begin
  dsimp only
  rw [inst_hydrate, inst_mount, ite_eq_right (by simp)]
  by_cases hf : p.free thr = true
  · obtain ⟨h1, h2⟩ := whole_free hf (turn on) rfl rfl
    have h3 := fun n => (whole_free hf (pin n) rfl rfl).1
    rw [h1]
    unfold beginH
    rw [ite_eq_left hf, hf, Bool.not_true]
    simp only [madeOff, sync_off]
    have ht : OkN (at_ p) (({ S := (whole thr p (.bool false)).S.sync (whole thr p (.bool false)).n, t := (whole thr p (.bool false)).n } : W).ensure).t := h2
    have hb : OkN (at_ p) bare := ⟨(fun _ h => by cases h), trivial, (fun _ h => by cases h)⟩
    have k1 := absorb_rel (x := turn on) .out deepest none (whole thr p (.bool false)).evs hb ⟨rfl, ht⟩
    rw [fresh_off, k1.1, offW_off]
    refine pin_offW fun n => ?_
    have k2 := absorb_rel (x := pin n) .out deepest none (whole thr p (.bool false)).evs hb ⟨rfl, ht⟩
    refine k2.1.symm.trans ?_
    rw [← fresh_off, ← sync_off]
    have h4 : (whole thr p (.bool false)).S.off (at_ p) (pin n) = (whole thr p (.bool false)).S := (congrArg Made.S (h3 n)).symm
    rw [h4]
  · have hc : p.calm thr = true := by simpa [AppZ.alike, hf] using h
    unfold AppZ.calm at hc
    dsimp only at hc
    rw [inst_mount] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ := hc
    have k1 := whole_calm h1 h2 (turn on) rfl rfl
    have k3 : (whole thr p (.bool false)).S.off (at_ p) (fun _ => done) = (whole thr p (.bool false)).S := pin_off fun n => (congrArg Made.S (whole_calm h1 h2 (pin n) rfl rfl)).symm
    rw [k1]
    unfold beginH
    rw [ite_eq_right hf, Bool.eq_false_iff.mpr hf, Bool.not_false]
    simp only [madeOff, sync_off]
    rw [fresh_off]
    generalize hw : (({ S := (whole thr p (.bool false)).S.sync (whole thr p (.bool false)).n, t := (whole thr p (.bool false)).n } : W).ensure) = w
    have ht : w.t = (whole thr p (.bool false)).n := by rw [← hw]; rfl
    have hS : w.S.val = (whole thr p (.bool false)).S.val := by rw [← hw]; rfl
    have hh : w.halt = none := by rw [← hw]; rfl
    have hw0 : w.off (at_ p) (fun _ => done) = w := by rw [← hw, ← fresh_off, ← sync_off, k3]
    have hu : ∀ e ∈ (whole thr p (.bool false)).evs, hush (at_ p) w.S w.t e = true := fun e he => by
      have := h3 e he
      unfold hush at this ⊢
      rw [hS, ht]; exact this
    have hb : ∀ b ∈ bnds w.t, okE (at_ p) (.get b.mode) = true := fun b hb => (h4 b (by rw [← ht]; exact hb)).1
    have hq : ∀ P ∈ prgs w.t, okE (at_ p) (.get P.stage) = true ∧ (w.S.val (.get P.stage)).v ≠ .num 3 := fun P hP => by rw [hS]; exact h5 P (by rw [← ht]; exact hP)
    have q1 := absorb_still (x := turn on) false true hh hu hb hq
    have q2 := absorb_still (x := fun _ => done) false false hh hu hb hq
    rw [hw0] at q2
    rw [q1.1, offW_off, ← q2.1]
    generalize absorb false .out deepest bare none (whole thr p (.bool false)).evs w = u at q2 ⊢
    have hall : ∀ b ∈ bnds u.t, (u.S.val (.get b.mode)).v ≠ .num 3 := fun b hb => by rw [q2.2.2.1, ht] at hb; rw [q2.2.1, hS]; exact (h4 b hb).2
    revert hall
    generalize bnds u.t = bs
    intro hall
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons]
      rw [ite_eq_right (hall b List.mem_cons_self)]
      exact ih fun c hc => hall c (List.mem_cons_of_mem _ hc)

/-! ## `hydrate` and `mount` -/

/-- **A hydrated component is the mounted one** (conformance.profile.hydration, sec-hydrate): `render` returns two strings that the HTML parser reads back, and
    `hydrate` runs on them. Then, for all operations (events with inputs of the user, writes, `flushSync()`, microtasks, `unmount`), the state is that of the component that `mount` created and that had the
    same operations, and each step shows the same: the same side effects in the same order, from the scripts and the creation of the content on, the same nodes, properties, title, head and focus, and
    the same exceptions. -/
theorem hydrate_is_mount (M : Markers) {thr : Bool} {p : AppZ} (hb : BackZ M thr p) (ha : p.alike thr = true) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops : List OpZ) :
    runH M thr p s.1 s.2 ops = some (runZ false thr p ops) := by
  have hs' : s = (renderY M (p.prog true thr).lower, renderHeadY M (p.prog true thr).lower) := by
    unfold renderZ at hs; dsimp only at hs; split at hs
    · cases hs
    · exact (Except.ok.inj hs).symm
  subst hs'
  unfold runH
  rw [hb.1, hb.2, hydrated_eq, Option.map_some, hydrated_mount ha]
  rfl

/-- **The same with conditions on the source only**: no `{#await}` and no boundary with a `pending` snippet (`AppZ.free`), and strings that are read back (`AppZ.reads`). -/
theorem hydrate_is_mount_source {M : Markers} (hM : M.OK) {thr : Bool} {p : AppZ} (hr : p.reads thr = true) (hf : p.free thr = true) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops : List OpZ) :
    runH M thr p s.1 s.2 ops = some (runZ false thr p ops) :=
  hydrate_is_mount M (reads_back hM hr) (by simp [AppZ.alike, hf]) hs ops

end SvelteSSR.Pkg00Front34
