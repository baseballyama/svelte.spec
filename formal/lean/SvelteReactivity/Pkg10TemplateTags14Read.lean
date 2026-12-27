/-
  Annex D.1, package 10-template-tags-14: the evaluation and the copy of the arguments of a debug tag write no signal.

  * `Prg.Still`: no path of the program performs a Set. `StillEnv`: the functions of the program that a snapshot calls (getters, `toJSON`,
    own iterators) perform none.
  * `still_get`, `still_has`, `still_keys`: neither do [[Get]], [[HasProperty]] and the enumeration of keys, which only create the sources of
    properties. `looks_clone`: what holds of the steps of Clone holds of Clone, as with `Pkg04State11.Prm.clone`, but without the operations that
    write; so Clone performs no Set (`still_copy`).
  * `Kept`: what they keep of the memory: the values of the signals that exist, and the proxies with their sources.

  Clause references: sec-stateproxyget, sec-createpropertysource, sec-stateproxyownkeys, sec-snapshot-clone, sec-snapshot.
-/
import SvelteReactivity.Pkg10TemplateTags14

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State06 (Ev Prm Stays StaysAt EnvStays SrcInv SrcAt EnvSrc prm_stays prm_src)
open SvelteReactivity.Pkg06Props08 (CV seen lenJ changes derive)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-- No path of the program performs a Set. -/
def Still {S α : Type} : Prg S α → Prop
  | .ret _ => True
  | .get _ k => ∀ v, Still (k v)
  | .peek _ k => ∀ v, Still (k v)
  | .set _ _ _ => False

theorem Still.bind {S α β : Type} {f : α → Prg S β} (hf : ∀ a, Still (f a)) : ∀ (p : Prg S α), Still p → Still (p.bind f)
  | .ret a, _ => hf a
  | .get _ k, h => fun v => Still.bind hf (k v) (h v)
  | .peek _ k, h => fun v => Still.bind hf (k v) (h v)
  | .set _ _ _, h => h.elim

/-- A program that performs no Set changes no source, and leaves their values. -/
theorem Still.exec {S α : Type} (eq : Nat → S → S → Bool) : ∀ (p : Prg S α) (σ : Nat → S), Still p → changes eq σ p = [] ∧ (p.exec eq σ).2.2 = σ
  | .ret _, _, _ => ⟨rfl, rfl⟩
  | .get s k, σ, h => Still.exec eq (k (σ s)) σ (h _)
  | .peek s k, σ, h => Still.exec eq (k (σ s)) σ (h _)
  | .set _ _ _, _, h => h.elim

/-- An operation that performs no Set, from any memory. -/
def StillOp {α : Type} (m : M P α) : Prop := ∀ h, Still (m h)

/-- The functions of the program perform no Set. A hypothesis about the program: a getter or a `toJSON` that writes state while a debug tag
  reads it can run the tag again. -/
def StillEnv (E : Env P) : Prop := ∀ f t args, StillOp (E.fns f t args)

namespace StillOp
variable {α β : Type}

theorem pure (a : α) : StillOp (M.pure a : M P α) := fun _ => trivial
theorem pure' (a : α) : StillOp (Pure.pure a : M P α) := fun _ => trivial
theorem throw (e : Err) : StillOp (M.throw e : M P α) := fun _ => trivial
theorem getH : StillOp (M.getH : M P (H P)) := fun _ => trivial
theorem getS (s : Nat) : StillOp (M.getS s : M P (SV P)) := fun h => by unfold M.getS; split <;> exact fun _ => trivial
theorem peekS (s : Nat) : StillOp (M.peekS s : M P (SV P)) := fun _ _ => trivial
theorem bind {m : M P α} {f : α → M P β} (hf : ∀ a, StillOp (f a)) (hm : StillOp m) : StillOp (M.bind m f) := fun h =>
  Still.bind (fun r => by cases r with | ok a h' => exact hf a h' | err e h' => exact trivial) _ (hm h)
theorem addSource (i : Nat) (k : PKey) (s : Nat) : StillOp (addSource i k s : M P Unit) := fun h => by
  unfold StateExt.addSource; split <;> exact trivial
theorem createProp (i : Nat) (k : PKey) (v : SV P) : StillOp (createProp i k v : M P Nat) := fun h =>
  bind (f := fun s => M.bind (StateExt.addSource i k s) (fun _ => M.pure s)) (fun s => bind (fun _ => pure _) (addSource i k s)) (m := M.newSrc v _) (fun _ => trivial) h
theorem proxifyO (E : Env P) (own : Bool) (v : XJ P) : StillOp (proxifyO E own v) := fun h => by
  unfold StateExt.proxifyO mkProxyO
  split
  · exact trivial
  · split <;> exact trivial
theorem attempt {m : M P α} (hm : StillOp m) : StillOp (attempt m) := fun h =>
  Still.bind (fun r => by cases r <;> exact trivial) _ (hm h)
theorem untrack {m : M P α} (hm : StillOp m) : StillOp (untrack m) := fun h =>
  Still.bind (fun r => by cases r <;> exact trivial) _ (hm _)
end StillOp

/-- Closes `StillOp` of a composite operation from the steps and the hypotheses. -/
syntax "still" : tactic
macro_rules
  | `(tactic| still) => `(tactic| repeat' (first
      | with_reducible exact StillOp.pure _
      | with_reducible exact StillOp.pure' _
      | with_reducible exact StillOp.throw _
      | with_reducible exact StillOp.getH
      | with_reducible exact StillOp.getS _
      | with_reducible exact StillOp.peekS _
      | with_reducible exact StillOp.createProp _ _ _
      | with_reducible exact StillOp.proxifyO _ _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply StillOp.bind; intro _)
      | split))

section ops
variable {E : Env P} (hE : StillEnv E)
include hE

theorem still_tGet (t : XJ P) (k : PKey) (recv : XJ P) : StillOp (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), StillOp (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩ <;> first | exact .pure _ | exact hE _ _ _
  simp only [StateExt.tGet]
  split <;> exact hc _ h

theorem still_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) : StillOp (initial E born t k has) := by
  have := still_tGet hE
  have h2 : ∀ v : XJ P, StillOp (fun h => proxifyO E (ownAs h born) v h) := fun v h => StillOp.proxifyO _ _ _ h
  simp only [StateExt.initial, M.bind_eq, M.pure_eq]
  still

theorem still_pget (i : Nat) (k : PKey) : StillOp (pget E i k) := by
  intro h
  have h1 := still_initial hE
  unfold StateExt.pget
  split
  · exact trivial
  · dsimp only
    split
    · exact StillOp.bind (fun _ => .pure _) (.getS _) h
    · split
      · exact StillOp.bind (fun _ => .bind (fun _ => .bind (fun _ => .pure _) (.getS _)) (.createProp _ _ _)) (h1 _ _ _ _) h
      · exact still_tGet hE _ _ _ h

/-- [[Get]] of any value performs no Set. -/
theorem still_get (v : XJ P) (k : PKey) : StillOp (vGet E v k) := by
  have := still_pget hE; have := still_tGet hE
  unfold StateExt.vGet
  still

theorem still_phas (i : Nat) (k : PKey) : StillOp (phas E i k) := by
  intro h
  unfold phas
  split
  · exact trivial
  · refine (?_ : StillOp (M.bind _ _)) h
    refine .bind (fun has h1 => ?_) ?_
    · split
      · refine (?_ : StillOp _) h1
        refine .bind (fun s => .bind (fun _ => .pure _) (.getS _)) ?_
        split
        · exact .pure _
        · exact .bind (fun _ => .createProp _ _ _) (still_initial hE _ _ _ _)
      · exact trivial
    · split
      · exact .bind (fun _ => .pure _) (.peekS _)
      · exact .pure _

/-- [[HasProperty]] of any value performs no Set. -/
theorem still_has (o : XJ P) (k : PKey) : StillOp (vHas E o k) := by
  intro h
  unfold vHas
  split
  · exact still_phas hE _ _ h
  · exact trivial

theorem still_present (r : PR P) (h : H P) : ∀ ks : List PKey, StillOp (presentKeys r h ks)
  | [] => .pure _
  | k :: ks => by
    have := still_present r h ks
    simp only [presentKeys, M.bind_eq, M.pure_eq]
    still

theorem still_added (h : H P) (t : XJ P) : ∀ l : List (PKey × Nat), StillOp (addedKeys E h t l)
  | [] => .pure _
  | (k, s) :: l => by
    have := still_added h t l
    simp only [addedKeys, M.bind_eq, M.pure_eq]
    still

theorem still_ownKeys (v : XJ P) : StillOp (vOwnKeys E v) := by
  intro h
  unfold StateExt.vOwnKeys
  split
  · unfold StateExt.pownKeys
    split
    · exact trivial
    · rename_i r hr
      refine (?_ : StillOp _) h
      have h1 := still_present hE r h
      have h2 := still_added hE h r.target
      simp only [M.bind_eq, M.pure_eq]
      still
  · exact trivial

theorem still_gop (v : XJ P) (k : PKey) : StillOp (vGop E v k) := by
  intro h
  unfold StateExt.vGop
  split
  · have := still_phas hE
    refine (?_ : StillOp _) h
    simp only [StateExt.pgop, M.bind_eq, M.pure_eq]
    still
  · exact trivial

theorem still_keysGo (v : XJ P) : ∀ ks : List PKey, StillOp (vKeys.go E v ks)
  | [] => .pure _
  | k :: ks => by
    have h1 := still_keysGo v ks
    have h2 := still_gop hE v
    simp only [vKeys.go, M.bind_eq, M.pure_eq]
    still

/-- The enumeration of the keys of any value performs no Set. -/
theorem still_keys (v : XJ P) : StillOp (vKeys E v) := .bind (still_keysGo hE v) (still_ownKeys hE v)
end ops

/-! ### Clone -/

/-- A property of runs that holds of the operations by which Clone looks at a value (sec-snapshot-clone), of the functions of the program that it calls, and is kept by
  sequencing and by `try`. -/
structure Looks (C : Ctx P) (W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), Ev W (M.pure a : M P α)
  throw : ∀ {α : Type} (e : Err), Ev W (M.throw e : M P α)
  bind : ∀ {α β : Type} {m : M P α} {f : α → M P β}, (∀ a, Ev W (f a)) → Ev W m → Ev W (M.bind m f)
  attempt : ∀ {α : Type} {m : M P α}, Ev W m → Ev W (attempt m)
  getH : Ev W (M.getH : M P (H P))
  get : ∀ v k, Ev W (vGet C.E v k)
  has : ∀ v k, Ev W (vHas C.E v k)
  keys : ∀ v, Ev W (vKeys C.E v)
  date : ∀ v, Ev W (dateValue C v)
  time : ∀ v, Ev W (getTime C v)
  fns : ∀ f t args, Ev W (C.E.fns f t args)

section clone
variable {C : Ctx P} {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Looks C W)
include L

theorem looks_iterate (map : Bool) (v : XJ P) : Ev W (iterate C map v) := by
  intro h
  unfold Pkg04State11.iterate
  split
  · exact L.bind (f := fun r => M.bind M.getH (fun h' => M.pure (itemsOf h' r))) (fun _ => L.bind (fun _ => L.pure _) L.getH) (L.fns _ _ _) h
  · split <;> first | exact L.pure _ h | exact L.throw _ h

theorem looks_noDate (v : XJ P) : Ev W (noDate C v) := by
  unfold Pkg04State11.noDate
  split
  · exact L.bind (fun _ => L.pure _) (L.fns _ _ _)
  · exact L.throw _

theorem looks_callFn (f this : XJ P) : Ev W (callFn C f this) := by
  unfold Pkg04State11.callFn
  split
  · split
    · exact L.fns _ _ _
    · exact L.throw _
  · exact L.throw _

theorem looks_json (v : XJ P) : Ev W (jsonOf C v) := by
  unfold Pkg04State11.jsonOf
  split
  · refine L.bind (fun f => ?_) (L.get _ _)
    split
    · exact L.bind (fun g => L.bind (fun _ => L.pure _) (looks_callFn L _ _)) (L.get _ _)
    · exact L.pure _
  · exact L.pure _

theorem looks_lenOf (arr : Bool) (v : XJ P) : Ev W (lenOf C arr v) := by
  unfold Pkg04State11.lenOf
  split
  · exact L.bind (fun _ => L.pure _) (L.get _ _)
  · exact L.pure _

theorem looks_serList {rc : XJ P → SSt P → M P (Option (CV P × SSt P))} (hr : ∀ x st, Ev W (rc x st)) : ∀ (l : List (XJ P)) (st : SSt P), Ev W (serList rc l st)
  | [], st => L.pure _
  | x :: xs, st => by
    refine L.bind (fun r => ?_) (hr _ _)
    split
    · exact L.pure _
    · refine L.bind (fun r => ?_) (looks_serList hr _ _)
      split <;> exact L.pure _

theorem looks_serKeys {rc : XJ P → SSt P → M P (Option (CV P × SSt P))} (hr : ∀ x st, Ev W (rc x st)) (v : XJ P) : ∀ (l : List PKey) (st : SSt P), Ev W (serKeys C rc v l st)
  | [], st => L.pure _
  | x :: xs, st => by
    refine L.bind (fun r => ?_) (L.attempt (L.get _ _))
    split
    · exact L.pure _
    · refine L.bind (fun r => ?_) (hr _ _)
      split
      · exact L.pure _
      · refine L.bind (fun r => ?_) (looks_serKeys hr _ _ _)
        split <;> exact L.pure _

theorem looks_serial (base : Nat) : ∀ (n : Nat) (v : XJ P) (st : SSt P), Ev W (serial C base n v st)
  | 0, _, _ => L.throw _
  | n + 1, v, st => by
    intro h
    unfold Pkg04State11.serial
    split
    · exact L.pure _ h
    · split <;> exact L.pure _ h
    · split
      · exact L.pure _ h
      · dsimp only
        split
        · exact L.pure _ h
        · exact L.bind (fun _ => L.pure _) (L.date _) h
        · exact L.pure _ h
        · refine L.bind (fun r => ?_) (looks_serList L (looks_serial base n) _ _) h
          split <;> exact L.pure _
        · refine L.bind (fun r => ?_) (looks_serList L (looks_serial base n) _ _) h
          split <;> exact L.pure _
        · refine L.bind (fun _ => L.bind (fun _ => L.bind (fun r => ?_) (looks_serKeys L (looks_serial base n) _ _ _)) (L.keys _)) (looks_lenOf L _ _) h
          split <;> exact L.pure _

theorem looks_structured (b n : Nat) (v : XJ P) : Ev W (structured C b n v) := L.bind (fun _ => L.pure _) (looks_serial L _ _ _ _)

theorem looks_cloneIdx {rc : XJ P → CSt P → M P (CV P × CSt P)} (hr : ∀ x st, Ev W (rc x st)) (v : XJ P) : ∀ (ns : List Nat) (st : CSt P), Ev W (cloneIdx C rc v ns st)
  | [], _ => L.pure _
  | n :: ns, st => by
    refine L.bind (fun b => ?_) (L.has _ _)
    split
    · exact L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (looks_cloneIdx hr v ns _)) (hr _ _)) (L.get _ _)
    · exact looks_cloneIdx hr v ns _

theorem looks_cloneKeys {rc : XJ P → CSt P → M P (CV P × CSt P)} (hr : ∀ x st, Ev W (rc x st)) (v : XJ P) : ∀ (ks : List PKey) (st : CSt P), Ev W (cloneKeys C rc v ks st)
  | [], _ => L.pure _
  | k :: ks, st => L.bind (fun _ => L.bind (fun _ => L.bind (fun _ => L.pure _) (looks_cloneKeys hr v ks _)) (hr _ _)) (L.get _ _)

/-- **A property of the steps of Clone holds of Clone**, whatever it copies, and whether it completes or throws. -/
theorem looks_clone : ∀ (n : Nat) (v : XJ P) (o : Option (XJ P)) (st : CSt P), Ev W (clone C n v o st)
  | 0, _, _, _ => L.throw _
  | n + 1, v, o, st => by
    intro h
    have ih := looks_clone n
    unfold Pkg04State11.clone
    split
    · exact L.pure _ h
    · dsimp only
      split
      · exact L.bind (fun _ => L.pure _) (L.bind (fun _ => L.pure _) (looks_iterate L _ _)) h
      · exact L.bind (fun _ => L.pure _) (L.bind (fun _ => L.pure _) (looks_iterate L _ _)) h
      · exact L.bind (fun _ => L.bind (fun _ => L.pure _) (looks_cloneIdx L (fun x st => ih x none st) _ _ _)) (L.get _ _) h
      · exact L.bind (fun _ => L.bind (fun _ => L.pure _) (looks_cloneKeys L (fun x st => ih x none st) _ _ _)) (L.keys _) h
      · exact L.bind (fun _ => L.pure _) (L.bind (fun _ => L.date _) (L.time _)) h
      · refine L.bind (fun _ => L.bind (fun r => ?_) (looks_structured L _ _ _)) (looks_noDate L _) h
        split
        · exact L.pure _
        · exact L.throw _
      · exact L.throw _ h
      · refine L.bind (fun r => ?_) (looks_json L _) h
        split
        · exact ih _ _ _
        · intro h
          dsimp only
          split
          · exact L.pure _ h
          · refine L.bind (fun r => ?_) (looks_structured L _ _ _) h
            split <;> exact L.pure _

end clone

section still
variable {C : Ctx P} (hE : StillEnv C.E)
include hE

theorem looks_still : Looks C (fun _ p => Still p) where
  pure := StillOp.pure
  throw := StillOp.throw
  bind := StillOp.bind
  attempt := StillOp.attempt
  getH := StillOp.getH
  get := still_get hE
  has := still_has hE
  keys := still_keys hE
  date := fun v h => by
    unfold Pkg04State11.dateValue
    split
    · split
      · exact trivial
      · exact StillOp.bind (fun _ => .pure _) (.peekS _) h
      · exact trivial
    · exact trivial
  time := fun v => by
    unfold Pkg04State11.getTime
    split
    · exact StillOp.bind (fun _ => .pure _) (hE _ _ _)
    · split
      · split
        · exact StillOp.bind (fun _ => .pure _) (.getS _)
        · exact StillOp.pure _
      · exact StillOp.pure _
  fns := hE

/-- `$state.snapshot` performs no Set. -/
theorem still_snapshot (w : Bool) (v : XJ P) : StillOp (snapshot C w v) := .bind (fun _ _ => trivial) (looks_clone (looks_still hE) _ _ _ _)

/-- The copy of an argument performs no Set. -/
theorem still_copy (md : Mode) (v : XJ P) : StillOp (copyOf C md v) := by
  cases md with
  | runes => exact still_snapshot hE _ v
  | legacy => exact .untrack (still_snapshot hE _ v)
end still

/-! ### The memory -/

/-- What reading keeps of the memory: the initial values of the signals that exist, and the proxies with the sources of their properties. -/
structure Kept (h h' : H P) : Prop where
  nsrc : h.nsrc ≤ h'.nsrc
  inits : ∀ s, s < h.nsrc → M.initOf h'.inits s = M.initOf h.inits s
  prx : ∀ i r, prxAt h i = some r → ∃ r', prxAt h' i = some r' ∧ r'.version = r.version ∧ r'.isArray = r.isArray ∧
    ∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s

theorem Kept.of {h h' : H P} (s : Stays h h') : Kept h h' := ⟨s.nsrc, s.inits, s.prx⟩
theorem Kept.refl (h : H P) : Kept h h := .of (.refl h)
theorem Kept.trans {a b c : H P} (h1 : Kept a b) (h2 : Kept b c) : Kept a c := by
  refine ⟨Nat.le_trans h1.nsrc h2.nsrc, fun s hs => (h2.inits s (Nat.lt_of_lt_of_le hs h1.nsrc)).trans (h1.inits s hs), fun i r hr => ?_⟩
  obtain ⟨r2, c1, c2, c3, c4⟩ := h1.prx i r hr
  obtain ⟨r3, d1, d2, d3, d4⟩ := h2.prx i r2 c1
  exact ⟨r3, d1, d2.trans c2, d3.trans c3, fun k s h => d4 k s (c4 k s h)⟩
/-- The start and the end of a run (sec-updatereaction) are kept too. -/
theorem Kept.run {h h' : H P} {kd : RK} (k : Kept (startRun kd h) h') : Kept h (endRun h') := ⟨k.nsrc, k.inits, k.prx⟩
theorem Kept.outside {h h' : H P} (k : Kept (endRun h) h') : Kept h (endRun h') := ⟨k.nsrc, k.inits, k.prx⟩

theorem stays_snapshot {C : Ctx P} (hE : EnvStays C.E) (w : Bool) (v : XJ P) : Ev StaysAt (snapshot C w v) := by
  refine StaysAt.bind (fun q h => ?_) (Prm.clone (prm_stays hE) (fun hm h => all_attempt (hm h)) _ _ _ _)
  exact ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, fun _ _ h => h⟩⟩

theorem stays_untrack {α : Type} {m : M P α} (hm : Ev StaysAt m) : Ev StaysAt (untrack m) := fun h =>
  Prg.All.bind (Q := fun r : Res P α => Stays { h with untrack := true } r.mem) (fun r hr => by
    cases r <;> exact ⟨hr.nsrc, hr.rx, hr.inits, hr.prx⟩) _ (hm { h with untrack := true })

theorem stays_copy {C : Ctx P} (hE : EnvStays C.E) (md : Mode) (v : XJ P) : Ev StaysAt (copyOf C md v) := by
  cases md with
  | runes => exact stays_snapshot hE _ v
  | legacy => exact stays_untrack (stays_snapshot hE _ v)

/-- The program of a debug tag: the functions of the program and the evaluation of the arguments perform no Set, and keep the proxies and the
  signals. -/
structure Reads (E : Env P) (args : List (Arg P)) : Prop where
  still : StillEnv E
  stays : EnvStays E
  argStill : ∀ a ∈ args, StillOp a.read
  argStays : ∀ a ∈ args, Ev StaysAt a.read

theorem still_collect {C : Ctx P} (md : Mode) : ∀ {args : List (Arg P)} (ps : List (PKey × XJ P)), Reads C.E args → StillOp (collect C md args ps)
  | [], ps, _ => .pure _
  | a :: as, ps, hR => .bind (fun _ => .bind (fun _ => still_collect md _ ⟨hR.still, hR.stays, fun b hb => hR.argStill b (.tail _ hb), fun b hb => hR.argStays b (.tail _ hb)⟩)
      (still_copy hR.still md _)) (hR.argStill a (.head _))

theorem stays_collect {C : Ctx P} (md : Mode) : ∀ {args : List (Arg P)} (ps : List (PKey × XJ P)), Reads C.E args → Ev StaysAt (collect C md args ps)
  | [], ps, _ => fun h => .refl h
  | a :: as, ps, hR => .bind (fun _ => .bind (fun _ => stays_collect md _ ⟨hR.still, hR.stays, fun b hb => hR.argStill b (.tail _ hb), fun b hb => hR.argStays b (.tail _ hb)⟩)
      (stays_copy hR.stays md _)) (hR.argStays a (.head _))

end SvelteReactivity.Pkg10TemplateTags14
