/-
  Annex D.1, package 06-props-08: the values that the callback of `$inspect(...).with(...)` receives, and the
  signals that the writes to a property change.

  * `assign_changes`, `add_changes`, `remove_changes` (inspect.deep): an assignment, an addition and a
    removal of a property change a signal of the state proxy.
  * `snapshot_copies`, `snapshot_isolated` (inspect.snapshot): the callback receives deep copies, and
    nothing that it does with them reads or changes the state.
  * `no_tojson`, `same_copy`, `new_copy` (inspect.snapshot.no-tojson).

  Clause references: sec-evaluateinspect, sec-snapshot-clone, sec-state-snapshot,
  sec-inspect-rune-client, sec-stateproxyset, sec-stateproxydelete, sec-createstateproxy.
-/
import SvelteReactivity.Pkg06Props08Snap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg14ElementDirectives06

variable {P : Type} [DecidableEq P]

/-! ### Writes change signals -/

/-- Set changes the source when the new value is another one (sec-set). -/
theorem setS_changes (E : Env P) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) (hs : s < h.nsrc) (h1 : svEq E.O v (valOf σ h s) = false)
    (h2 : v ≠ valOf σ h s) : s ∈ changes (eqs E) σ (M.setS s v h) := by
  unfold M.setS
  simp only [changes]
  have hc : ¬ (σ s = .unset ∧ M.resolve h s (σ s) = v) := fun hh => h2 hh.2.symm
  rw [ite_eq_left ⟨hs, hc⟩]
  simp only [changes]
  have h3 : svEq E.O v (σ s) = false := by
    cases hv : σ s with
    | unset => cases v <;> rfl
    | _ => have h4 : valOf σ h s = σ s := by unfold valOf; rw [hv]; rfl
           rw [← hv, ← h4]; exact h1
  simp [h3]

/-- **Adding a property changes [[Version]] (inspect.deep).** Steps 10.b of sec-stateproxyset and 5 of
  sec-stateproxydelete: the increment of [[Version]] is a change. -/
theorem add_changes (E : Env P) (σ : Nat → SV P) (h : H P) (r : PR P) (hs : r.version < h.nsrc) :
    r.version ∈ changes (eqs E) σ (bumpVersion r h) := by
  unfold bumpVersion
  simp only [M.bind_eq, M.bind, M.peekS, Prg.bind, changes]
  refine setS_changes E σ h r.version _ hs ?_ ?_
  · unfold valOf; cases M.resolve h r.version (σ r.version) <;> simp [bumpV, svEq]
  · unfold valOf; cases M.resolve h r.version (σ r.version) <;> simp [bumpV]

/-- **Adding an element at or beyond the end of a state array changes the source of its `length`
  (inspect.deep)** (step 10.a of sec-stateproxyset), which the copy of the array has read (`Sig`). `hO`:
  ToUint32 of a Number that is an index or a length gives it back (ECMA-262 7.1.7). -/
theorem extend_changes (E : Env P) (σ : Nat → SV P) (h : H P) (r : PR P) (n ls : Nat) (ha : r.isArray = true) (hl : srcOf r.sources PKey.length = some ls)
    (hs : ls < h.nsrc) (hn : lenOfSV E (valOf σ h ls) ≤ n) (hO : E.O.toU32 (E.O.ofNat (n + 1)) = n + 1) (hq : ∀ q, E.O.strictEq (E.O.ofNat (n + 1)) q = true → E.O.toU32 q = n + 1) :
    ls ∈ changes (eqs E) σ (extendLen E r (.idx n) h) := by
  unfold extendLen
  simp only [hl, ha, ↓reduceIte, M.bind_eq, M.bind, M.peekS, Prg.bind, changes]
  have hv : M.resolve h ls (σ ls) = valOf σ h ls := rfl
  rw [hv, ite_eq_left hn]
  refine setS_changes E σ h ls _ hs ?_ ?_
  · cases he : svEq E.O (.js (.prim (E.O.ofNat (n + 1)))) (valOf σ h ls) with
    | false => rfl
    | true =>
      exfalso
      cases hx : valOf σ h ls with
      | js x =>
        rw [hx] at he hn
        cases x with
        | prim q =>
          have := hq q (by simpa [svEq, xjEq] using he)
          simp only [lenOfSV, this] at hn; omega
        | _ => simp [svEq, xjEq] at he
      | _ => rw [hx] at he; simp [svEq] at he
  · intro he
    rw [← he] at hn
    simp only [lenOfSV, hO] at hn; omega

/-- CreateStateProxy adds sources after the existing ones (sec-createstateproxy). -/
theorem proxify_grows (E : Env P) (v : XJ P) (h : H P) : ∃ x h' l, proxify E v h = .ret (.ok x h') ∧ h.nsrc ≤ h'.nsrc ∧ h'.inits = h.inits ++ l ∧
    ∀ q ∈ l, h.nsrc ≤ q.1 := by
  have triv : ∃ x h' l, (M.pure v h : Prg (SV P) (Res P (XJ P))) = .ret (.ok x h') ∧ h.nsrc ≤ h'.nsrc ∧ h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1 :=
    ⟨v, h, [], rfl, Nat.le_refl _, by simp, by simp⟩
  unfold proxify proxifyO
  split
  · exact triv
  · split
    · refine ⟨_, _, _, by simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure, Bool.false_eq_true, ↓reduceIte]; rfl, Nat.le_succ _, rfl, by simp⟩
    · refine ⟨_, _, [_, _], by simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure, Bool.false_eq_true, ↓reduceIte]; rfl, by dsimp only; omega, by simp only [List.append_assoc]; rfl, by simp⟩
    · exact triv

/-- **Assigning a property that has a source changes that source (inspect.deep)**, when the stored value
  `x` (CreateStateProxy(v)) is another one (step 7 of sec-stateproxyset). -/
theorem assign_changes (E : Env P) (σ : Nat → SV P) (h : H P) (i : Nat) (r : PR P) (key : PKey) (v : XJ P) (has0 : Bool) (s : Nat)
    (hr : prxAt h i = some r) (hk : srcOf r.sources key = some s) (hs : s < h.nsrc) :
    ∃ x h', proxify E v h = .ret (.ok x h') ∧ (svEq E.O (.js x) (valOf σ h s) = false → .js x ≠ valOf σ h s →
      s ∈ changes (eqs E) σ (propStore E i key v has0 h)) := by
  obtain ⟨x, h', l, h1, h2, h3, h4⟩ := proxify_grows E v h
  refine ⟨x, h', h1, fun h5 h6 => ?_⟩
  have hv : valOf σ h' s = valOf σ h s := valOf_append h4 hs h3
  have key2 := setS_changes E σ h' s (.js x) (Nat.lt_of_lt_of_le hs h2) (by rw [hv]; exact h5) (by rw [hv]; exact h6)
  have cb : ∀ {α β : Type} (p : Prg (SV P) α) (f : α → Prg (SV P) β) (σ : Nat → SV P), ∀ a ∈ changes (eqs E) σ p, a ∈ changes (eqs E) σ (p.bind f) := by
    intro α β p f
    induction p with
    | ret a => intro σ a ha; cases ha
    | get t k ih => exact fun σ a ha => ih _ σ a ha
    | peek t k ih => exact fun σ a ha => ih _ σ a ha
    | set t u k ih =>
      intro σ a ha
      simp only [Prg.bind, changes] at ha ⊢
      split at ha
      · rename_i hh; rw [ite_eq_left hh]; exact ih σ a ha
      · rename_i hh; rw [ite_eq_right hh]
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ a ha)
  unfold propStore withRec
  simp only [hr, hk, M.bind, M.peekS, Prg.bind, changes, h1]
  exact cb _ _ σ s key2

/-- **Removing a property changes its source (inspect.deep).** The first operation of `delete o[key]`, when the
  property has a source and is present and CheckMutation allows the write (steps 2 to 4 of
  sec-stateproxydelete). -/
theorem remove_changes (E : Env P) (σ : Nat → SV P) (h : H P) (i : Nat) (r : PR P) (key : PKey) (s : Nat) (k : Except Err Unit → Code P)
    (hr : prxAt h i = some r) (hk : srcOf r.sources key = some s) (hs : s < h.nsrc) (hv : valOf σ h s ≠ .missing)
    (hc : checkMutation r.version h = .ret (.ok () h)) :
    ∃ (m : M P Bool) (k' : Except Err Bool → Code P), deleteProp E i key k = .op m k' ∧ s ∈ changes (eqs E) σ (m h) := by
  refine ⟨_, _, rfl, ?_⟩
  have h1 : svEq E.O .missing (valOf σ h s) = false := by
    revert hv; cases valOf σ h s <;> simp [svEq]
  have key2 := setS_changes E σ h s .missing hs h1 hv.symm
  unfold withRec
  simp only [hr, hk, M.bind, hc, Prg.bind]
  unfold M.setS at key2 ⊢
  simp only [changes, Prg.bind] at key2 ⊢
  split at key2
  · rename_i hh; rw [ite_eq_left hh]
    simp only [changes, Prg.bind] at key2 ⊢
    split at key2
    · cases key2
    · rename_i h3; rw [ite_eq_right h3]; exact List.mem_cons_self
  · cases key2

/-! ### The memory of the copies stays well formed -/

section good
variable {E : Env P} {it : List (HObj P) → XJ P → List Nat} (hE : EnvGood E)
include hE

theorem good_cloneIdxC (rc : XJ P → CS P → M P (CV P × CS P)) (hrc : ∀ x st, StateExt.Good E (rc x st)) (v : XJ P) :
    ∀ ns st, StateExt.Good E (cloneIdxC E rc v ns st)
  | [], _ => StateExt.Good.pure _
  | n :: ns, st => by
    unfold cloneIdxC
    refine StateExt.Good.bind (good_vHas hE v _) (fun b => ?_)
    split
    · exact StateExt.Good.bind (good_vGet hE v _) (fun x => StateExt.Good.bind (hrc x st) (fun r => StateExt.Good.bind (good_cloneIdxC rc hrc v ns r.2) (fun _ => StateExt.Good.pure _)))
    · exact good_cloneIdxC rc hrc v ns st

theorem good_cloneKeysC (rc : XJ P → CS P → M P (CV P × CS P)) (hrc : ∀ x st, StateExt.Good E (rc x st)) (v : XJ P) :
    ∀ ks st, StateExt.Good E (cloneKeysC E rc v ks st)
  | [], _ => StateExt.Good.pure _
  | k :: ks, st => StateExt.Good.bind (good_vGet hE v k) (fun x => StateExt.Good.bind (hrc x st) (fun r => StateExt.Good.bind (good_cloneKeysC rc hrc v ks r.2) (fun _ => StateExt.Good.pure _)))

theorem good_readAll : ∀ l, StateExt.Good E (readAll l : M P Unit)
  | [] => StateExt.Good.pure _
  | s :: l => StateExt.Good.bind (StateExt.Good.getS s) (fun _ => good_readAll l)

theorem good_cloneC : ∀ (n : Nat) (v : XJ P) (st : CS P), StateExt.Good E (cloneC E it n v st)
  | 0, _, _ => StateExt.Good.throw _
  | n + 1, v, st => by
    intro h hw
    have ih := good_cloneC n
    have p : ∀ x : CV P × CS P, (M.pure x h : Prg (SV P) (Res P (CV P × CS P))).All (fun r => WF E r.mem ∧ Mono E h r.mem) := fun x => StateExt.Good.pure x h hw
    have a := fun l => (StateExt.Good.bind (good_cloneIdxC hE _ ih v (List.range (lenJ E l)) ((v, .node st.2.length) :: st.1, st.2 ++ [.ord true [] (lenJ E l)]))
      (fun q => StateExt.Good.pure ((CV.node st.2.length : CV P), (q.2.1, lset q.2.2 st.2.length (.ord true q.1 (lenJ E l))))))
    have b := fun ks => (StateExt.Good.bind (good_cloneKeysC hE _ ih v ks ((v, .node st.2.length) :: st.1, st.2 ++ [.ord false [] 0]))
      (fun q => StateExt.Good.pure ((CV.node st.2.length : CV P), (q.2.1, lset q.2.2 st.2.length (.ord false q.1 0)))))
    unfold cloneC
    split
    · exact p _
    · exact p _
    · split
      · exact p _
      · dsimp only
        split
        · exact StateExt.Good.bind (good_readAll hE _) (fun _ => StateExt.Good.pure _) h hw
        · exact StateExt.Good.bind (good_readAll hE _) (fun _ => StateExt.Good.pure _) h hw
        · exact StateExt.Good.bind (good_vGet hE v _) a h hw
        · exact StateExt.Good.bind (good_vKeys hE v) b h hw
        · exact StateExt.Good.bind (good_readAll hE _) (fun _ => StateExt.Good.pure _) h hw
        · exact p _
        · exact p _

theorem good_cloneL (n : Nat) : ∀ vs st, StateExt.Good E (cloneL E it n vs st)
  | [], _ => StateExt.Good.pure _
  | v :: vs, st => StateExt.Good.bind (good_cloneC hE n v st) (fun r => StateExt.Good.bind (good_cloneL n vs r.2) (fun _ => StateExt.Good.pure _))

theorem Snapped.wf {fuel : Nat} {σ : Nat → SV P} {h1 : H P} {vals : List (XJ P)} {T : List Nat} {q : List (CV P) × CS P} {h' : H P}
    (s : Snapped E it fuel σ h1 vals T q h') (hw : WF E h1) : WF E h' := by
  have := (Prg.All.exec (eqs E) σ _ (good_cloneL (it := it) hE fuel vals ([], []) h1 hw)).1
  rw [s.run] at this; exact this

end good

/-! ### The callback cannot reach the state (inspect.snapshot) -/

/-- The value is not a state proxy and forwards to none, and it is none of the objects with a number below
  `base`: the objects that existed before the copy (inspect.snapshot). -/
def Free (E : Env P) (base : Nat) (x : XJ P) : Prop := proxyOf E x = none ∧ ∀ n, x = .ho n → base ≤ n

/-- The properties of the objects from `base` on hold such values. -/
def Clean (E : Env P) (base : Nat) (os : List (HObj P)) : Prop :=
  ∀ (n : Nat) arr ps len, base ≤ n → os[n]? = some (.ord arr ps len) → ∀ q ∈ ps, Free E base q.2

variable {E : Env P} {it : List (HObj P) → XJ P → List Nat} {σ : Nat → SV P}

/-- A value that Clone returns as it is (step 2 and step 4 of sec-snapshot-clone) is a primitive value or
  an object outside the runtime, never a state proxy. -/
theorem keep_free {h : H P} (hw : WF E h) {v : XJ P} (hv : Here E h v) (hc : cls E h v = .keep) : proxyOf E v = none ∧ ∀ n, v ≠ .ho n := by
  constructor
  · cases hi : proxyOf E v with
    | none => rfl
    | some i =>
      exfalso
      obtain ⟨r, hr⟩ := hv i hi
      have hk := hw.prx i r hr
      have : vKind E h v = some (if r.isArray then .array else .plain) := by unfold vKind; simp only [hi, hr, hk]
      unfold cls at hc
      rw [this] at hc
      cases ha : r.isArray <;> simp [ha] at hc
  · rintro n rfl
    unfold cls at hc
    split at hc <;> cases hc

theorem out_free {h : H P} (hw : WF E h) {T : List Nat} {st : CS P} (a : Acc E it σ h T ([], []) st) (at_ : Nat → Nat → Nat)
    (hat : ∀ a n i, E.T.kind (at_ a n) ≠ .wrapper i) {v : XJ P} (hv : Here E h v) {c : CV P} (i : Img E it h T st.1 st.2 v c) (base : Nat) :
    Free E base (c.out at_ base st.2) := by
  have node : ∀ j, c = .node j → Free E base (c.out at_ base st.2) := by
    rintro j rfl
    simp only [CV.out]
    split
    · refine ⟨?_, fun n hn => by cases hn⟩
      simp only [proxyOf]
      split
      · rename_i hk; exact absurd hk (hat _ _ _)
      · rfl
    · exact ⟨rfl, fun n hn => by cases hn; exact Nat.le_add_right _ _⟩
  cases i with
  | keep hc => obtain ⟨h1, h2⟩ := keep_free hw hv hc; exact ⟨h1, fun n hn => absurd hn (h2 n)⟩
  | map j _ _ _ => exact node j rfl
  | set j _ _ _ => exact node j rfl
  | date j _ _ _ => exact node j rfl
  | inst _ j _ _ => exact node j rfl
  | shared _ hs => obtain ⟨_, j, h1, _⟩ := a.range hs; exact node j h1

theorem commit_get (at_ : Nat → Nat → Nat) (ns : List (Node P)) (h : H P) (n : Nat) :
    (commit at_ ns h).objs[n]? = if n < h.objs.length then h.objs[n]? else (ns[n - h.objs.length]?).map (Node.out at_ h.objs.length ns) := by
  unfold commit; dsimp only
  split
  · rename_i hn; exact List.getElem?_append_left hn
  · rename_i hn; rw [List.getElem?_append_right (Nat.le_of_not_lt hn), List.getElem?_map]

/-- What a function can do with the values that it has (`regs`, by position): read an own property of an
  object that the runtime or the program created, assign one, and make a primitive value
  (inspect.snapshot). The objects that Clone returns as they are, and structured clones, are not
  described here: their properties are those of the oracle. -/
inductive Poke (P : Type) where
  | get (r : Nat) (k : PKey)
  | put (r : Nat) (k : PKey) (q : Nat)
  | value (p : P)

/-- Performs these steps; the result is the values that the function has at the end (inspect.snapshot). -/
def Poke.run (E : Env P) : List (Poke P) → List (XJ P) → M P (List (XJ P))
  | [], regs => M.pure regs
  | .get r k :: ps, regs => fun h =>
    match regs[r]? with
    | some (.ho n) => match tGop E h.objs (.ho n) k with
      | some (.data v _ _ _) => Poke.run E ps (regs ++ [v]) h
      | _ => Poke.run E ps (regs ++ [.undef]) h
    | _ => Poke.run E ps regs h
  | .put r k q :: ps, regs => fun h =>
    match regs[r]?, regs[q]? with
    | some x, some y => M.bind (putOrd x k y) (fun _ => Poke.run E ps regs) h
    | _, _ => Poke.run E ps regs h
  | .value p :: ps, regs => Poke.run E ps (regs ++ [.prim p])

theorem poke_run (base : Nat) : ∀ (ps : List (Poke P)) (regs : List (XJ P)) (h : H P), (∀ x ∈ regs, Free E base x) → Clean E base h.objs →
    ∃ regs' os, Poke.run E ps regs h = .ret (.ok regs' { h with objs := os }) ∧ (∀ x ∈ regs', Free E base x) ∧
      ∀ n, n < base → os[n]? = h.objs[n]?
  | [], regs, h, hr, _ => ⟨regs, h.objs, by unfold Poke.run; cases h; rfl, hr, fun _ _ => rfl⟩
  | .value p :: ps, regs, h, hr, hc => by
    unfold Poke.run
    exact poke_run base ps (regs ++ [.prim p]) h (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hr x hx
      · rw [List.mem_singleton] at hx; subst hx; exact ⟨rfl, fun n hn => by cases hn⟩) hc
  | .get r k :: ps, regs, h, hr, hc => by
    have add : ∀ v, Free E base v → ∀ x ∈ regs ++ [v], Free E base x := fun v hv x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hr x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hv
    have und : Free E base .undef := ⟨rfl, fun n hn => by cases hn⟩
    unfold Poke.run
    split
    · rename_i n hn
      have hb := (hr _ (List.mem_of_getElem? hn)).2 n rfl
      split
      · rename_i v w e c hv
        refine poke_run base ps _ h (add v ?_) hc
        simp only [tGop] at hv
        split at hv
        · rename_i arr props len ho
          split at hv
          · cases hv; exact ⟨rfl, fun n hn => by cases hn⟩
          · obtain ⟨v', h1, h2⟩ := Option.map_eq_some_iff.mp hv
            cases h2
            exact hc n arr props len hb ho _ (propOf_mem _ _ _ h1)
        · cases hv
      · exact poke_run base ps _ h (add _ und) hc
    · exact poke_run base ps regs h hr hc
  | .put r k q :: ps, regs, h, hr, hc => by
    unfold Poke.run
    split
    · rename_i x y hx hy
      have fx := hr _ (List.mem_of_getElem? hx)
      have fy := hr _ (List.mem_of_getElem? hy)
      have skip : putOrd x k y h = .ret (.ok () h) → ∃ regs' os, M.bind (putOrd x k y) (fun _ => Poke.run E ps regs) h = .ret (.ok regs' { h with objs := os }) ∧
          (∀ x ∈ regs', Free E base x) ∧ ∀ n, n < base → os[n]? = h.objs[n]? := fun he => by
        obtain ⟨regs', os, h1, h2⟩ := poke_run base ps regs h hr hc
        exact ⟨regs', os, by simp only [M.bind, he, Prg.bind]; exact h1, h2⟩
      cases x with
      | ho j =>
        cases ho : h.objs[j]? with
        | none => exact skip (by simp only [putOrd, ho])
        | some ob =>
          cases ob with
          | ord arr props len =>
            have hb := fx.2 j rfl
            have hlt := lt_of_some ho
            generalize hp : (if props.any (fun q => q.1 = k) then props.map (fun q => if q.1 = k then (k, y) else q) else props ++ [(k, y)]) = props'
            generalize hl : (match k with | .idx n => if arr then max len (n + 1) else len | _ => len) = len'
            have hput : putOrd (.ho j) k y h = .ret (.ok () { h with objs := lset h.objs j (.ord arr props' len') }) := by
              simp only [putOrd, ho]; rw [← hp, ← hl]; rfl
            have hfr : ∀ q ∈ props', Free E base q.2 := by
              intro q hq
              rw [← hp] at hq
              split at hq
              · obtain ⟨q0, h1, h2⟩ := List.mem_map.mp hq
                split at h2
                · subst h2; exact fy
                · subst h2; exact hc j arr props len hb ho _ h1
              · rcases List.mem_append.mp hq with hq | hq
                · exact hc j arr props len hb ho _ hq
                · rw [List.mem_singleton] at hq; subst hq; exact fy
            have hc' : Clean E base (lset h.objs j (.ord arr props' len')) := by
              intro n arr2 ps2 len2 hn hg
              rw [lset_get _ _ _ _ hlt] at hg
              split at hg
              · cases hg; exact hfr
              · exact hc n arr2 ps2 len2 hn hg
            obtain ⟨regs', os, h1, h2, h3⟩ := poke_run base ps regs { h with objs := lset h.objs j (.ord arr props' len') } hr hc'
            refine ⟨regs', os, by simp only [M.bind, hput, Prg.bind]; exact h1, h2, fun n hn => ?_⟩
            rw [h3 n hn]; dsimp only
            rw [lset_get _ _ _ _ hlt, ite_eq_right (by omega)]
          | _ => exact skip (by simp only [putOrd, ho])
      | _ => exact skip rfl
    · exact poke_run base ps regs h hr hc

/-- **The callback cannot observe or modify the state through its arguments (inspect.snapshot).** The copies
  `cs` that a run passes, in the memory `h2`: none is a state proxy, or an object that existed before the
  copy; and whatever a function does with them, reading and assigning properties at any depth
  (`ps`, any sequence of steps), it performs no operation on a source (the program is a bare
  result: no Get, so it depends on nothing and sees no signal, and no Set), it changes nothing in the
  memory but objects, no object that existed before the copy is changed, and every value that it
  obtains is again no state proxy and no earlier object. `hat`: StructuredClone never returns a
  Proxy object. -/
theorem snapshot_isolated (C : Ctx P) (hT : TLaws C.E.T) (hG : EnvGood C.E) (hat : ∀ a n i, C.E.T.kind (C.at_ a n) ≠ .wrapper i)
    {vals : List (XJ P)} {h1 : H P} {σ : Nat → SV P} (hF : GettersRead C.E h1.objs) (o : Ok C.E σ h1) (hw : WF C.E h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P}
    (hs : ((snapC C vals h1).exec (eqs C.E) σ).1 = .ok cs h2) :
    (∀ x ∈ cs, Free C.E h1.objs.length x) ∧ ∀ ps : List (Poke P), ∃ regs os, Poke.run C.E ps cs h2 = .ret (.ok regs { h2 with objs := os }) ∧
      (∀ x ∈ regs, Free C.E h1.objs.length x) ∧ ∀ n, n < h1.objs.length → os[n]? = h1.objs[n]? := by
  obtain ⟨_, w2⟩ := snap_reads C hT hF o hv
  obtain ⟨q, h', p, e1, e2⟩ := w2 cs h2 hs
  have hw' := p.wf hG hw
  have ho := p.later.objs
  have f1 : ∀ x ∈ cs, Free C.E h1.objs.length x := by
    intro x hx
    rw [e1] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hc
    have hlt : n < vals.length := by rw [← p.len]; exact lt_of_some hn
    obtain ⟨c', d1, d2, d3, _⟩ := p.at_ n _ (List.getElem?_eq_getElem hlt)
    rw [hn] at d1; cases d1
    rw [← ho]; exact out_free hw' p.acc C.at_ hat d2 d3 _
  have f2 : Clean C.E h1.objs.length h2.objs := by
    intro n arr ps len hn hg
    rw [e2, commit_get, ho, ite_eq_right (Nat.not_lt.mpr hn)] at hg
    obtain ⟨nd, g1, g2⟩ := Option.map_eq_some_iff.mp hg
    cases nd with
    | ord a ps' m =>
      simp only [Node.out] at g2; cases g2
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨u, d2, d3⟩ := p.acc.filled _ _ _ _ (Nat.zero_le _) g1 y hy
      exact out_free hw' p.acc C.at_ hat d2 d3 _
    | inst a => simp only [Node.out] at g2; cases g2; intro x hx; cases hx
    | _ => simp only [Node.out] at g2; cases g2
  refine ⟨f1, fun ps => ?_⟩
  obtain ⟨regs, os, g1, g2, g3⟩ := poke_run h1.objs.length ps cs h2 f1 f2
  refine ⟨regs, os, g1, g2, fun n hn => ?_⟩
  rw [g3 n hn, e2, commit_get, ho, ite_eq_left hn]

/-- `y` is a deep copy of `v` (sec-snapshot-clone), where the values that `v` holds have the copies that `R`
  gives: `v` itself, if Clone returns it as it is; a new array with the length of `v` and the copies
  of its elements, where a hole stays a hole; a new object with the copies of its enumerable String
  properties, and no other property; a new Map, Set or Date with the contents of `v`; or a structured clone of `v`. `h` is the memory of
  the state, `h2` that of the copies. -/
structure IsCopy (E : Env P) (at_ : Nat → Nat → Nat) (σ : Nat → SV P) (h h2 : H P) (R : XJ P → XJ P → Prop) (v y : XJ P) : Prop where
  same : cls E h v = .keep → y = v
  array : cls E h v = .array → ∃ n ps len, y = .ho n ∧ h.objs.length ≤ n ∧ h2.objs[n]? = some (.ord true ps len) ∧
    (∀ l, Holds E σ h v PKey.length l → len = lenJ E l) ∧ (∀ m x, m < len → Holds E σ h v (.idx m) x → ∃ z, (PKey.idx m, z) ∈ ps ∧ R x z) ∧
    ∀ q ∈ ps, (∃ m, m < len ∧ q.1 = .idx m) ∧ Present E σ h v q.1 ∧ ∀ x, Holds E σ h v q.1 x → R x q.2
  plain : cls E h v = .plain → ∃ n ps len, y = .ho n ∧ h.objs.length ≤ n ∧ h2.objs[n]? = some (.ord false ps len) ∧
    (∀ k x, EnumProp E σ h v k → Holds E σ h v k x → ∃ z, (k, z) ∈ ps ∧ R x z) ∧
    ∀ q ∈ ps, EnumProp E σ h v q.1 ∧ ∀ x, Holds E σ h v q.1 x → R x q.2
  map : cls E h v = .map → ∃ n, y = .ho n ∧ h.objs.length ≤ n ∧ h2.objs[n]? = some (.mapOf v)
  set : cls E h v = .set → ∃ n, y = .ho n ∧ h.objs.length ≤ n ∧ h2.objs[n]? = some (.setOf v)
  date : cls E h v = .date → ∃ n, y = .ho n ∧ h.objs.length ≤ n ∧ h2.objs[n]? = some (.dateOf (dateAddr h v))
  inst : ∀ a, cls E h v = .inst a → ∃ n, y = .ext (at_ a n) ∧ h.objs.length ≤ n

/-- **The callback receives deep copies (inspect.snapshot).** Each argument is a deep copy of the inspected
  value at its position: there is a relation `R` between values and copies that relates the two, and
  every value that it relates to a copy is copied as `IsCopy` says, with the values that its properties
  hold related again, so to any depth. -/
theorem snapshot_copies (C : Ctx P) (hT : TLaws C.E.T) {vals : List (XJ P)} {h1 : H P} {σ : Nat → SV P}
    (hF : GettersRead C.E h1.objs) (o : Ok C.E σ h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P} (hs : ((snapC C vals h1).exec (eqs C.E) σ).1 = .ok cs h2) :
    ∃ h' ns, h2 = commit C.at_ ns h' ∧ Later C.E σ h1 h' ∧ cs.length = vals.length ∧ ∃ R : XJ P → XJ P → Prop,
      (∀ (p : Nat) v, vals[p]? = some v → ∃ y, cs[p]? = some y ∧ R v y) ∧ ∀ v y, R v y → IsCopy C.E C.at_ σ h' h2 R v y := by
  obtain ⟨_, w2⟩ := snap_reads C hT hF o hv
  obtain ⟨q, h', p, e1, e2⟩ := w2 cs h2 hs
  refine ⟨h', q.2.2, e2, p.later, by rw [e1, List.length_map, p.len], fun v y => ∃ c, Img C.E C.iter h' (gets ((snapC C vals h1).exec (eqs C.E) σ).2.1) q.2.1 q.2.2 v c ∧ y = c.out C.at_ h'.objs.length q.2.2, fun n v hn => ?_, ?_⟩
  · obtain ⟨c, d1, _, d3, _⟩ := p.at_ n v hn
    exact ⟨_, by rw [e1, List.getElem?_map, d1]; rfl, c, d3, rfl⟩
  · rintro v _ ⟨c, i, rfl⟩
    have ord : ∀ (j : Nat) arr ps n, q.2.2[j]? = some (.ord arr ps n) → (CV.node j : CV P).out C.at_ h'.objs.length q.2.2 = .ho (h'.objs.length + j) ∧
        h2.objs[h'.objs.length + j]? = some (.ord arr (ps.map (fun u => (u.1, u.2.out C.at_ h'.objs.length q.2.2))) n) := by
      intro j arr ps n hj
      refine ⟨by simp only [CV.out, hj], ?_⟩
      rw [e2, commit_get, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, hj]; rfl
    have mem : ∀ {ps : List (PKey × CV P)} {k : PKey} {c : CV P}, (k, c) ∈ ps → (k, c.out C.at_ h'.objs.length q.2.2) ∈ ps.map (fun u => (u.1, u.2.out C.at_ h'.objs.length q.2.2)) :=
      fun h => List.mem_map.mpr ⟨_, h, rfl⟩
    have oth : ∀ (j : Nat) nd ob, q.2.2[j]? = some nd → (∀ a, nd ≠ .inst a) → nd.out C.at_ h'.objs.length q.2.2 = ob →
        ∃ n, (CV.node j : CV P).out C.at_ h'.objs.length q.2.2 = .ho n ∧ h'.objs.length ≤ n ∧ h2.objs[n]? = some ob := by
      intro j nd ob hj hn ho
      refine ⟨h'.objs.length + j, ?_, Nat.le_add_right _ _, ?_⟩
      · simp only [CV.out, hj]
        split
        · rename_i a he; cases he; exact absurd rfl (hn _)
        · rfl
      · rw [e2, commit_get, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, hj, ← ho]; rfl
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun a hc => ?_⟩
    · cases i with
      | keep _ => rfl
      | map _ hk _ _ => rw [hc] at hk; cases hk
      | set _ hk _ _ => rw [hc] at hk; cases hk
      | date _ hk _ _ => rw [hc] at hk; cases hk
      | inst _ _ hk _ => rw [hc] at hk; cases hk
      | shared _ hs => obtain ⟨hk, _⟩ := p.acc.range hs; rw [hc] at hk; rcases hk with hk | hk <;> cases hk
    · obtain ⟨_, j, arr, ps, n, rfl, h4, f⟩ := i.ent p.acc (Or.inl hc)
      rcases f with ⟨_, rfl, _, f2, f3, f4⟩ | ⟨f1, _⟩
      · obtain ⟨g1, g2⟩ := ord j _ _ _ h4
        refine ⟨_, _, n, g1, Nat.le_add_right _ _, g2, f2, fun m x hm hx => ?_, fun u hu => ?_⟩
        · obtain ⟨_, c, h6, h7⟩ := (f3 m hm).2.val x hx
          exact ⟨_, mem h6, c, h7, rfl⟩
        · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
          obtain ⟨k1, k2, k3⟩ := f4 u0 hu0
          exact ⟨k1, k2, fun x hx => ⟨_, (k3.val x hx).2, rfl⟩⟩
      · rw [hc] at f1; cases f1
    · obtain ⟨_, j, arr, ps, n, rfl, h4, f⟩ := i.ent p.acc (Or.inr hc)
      rcases f with ⟨f1, _⟩ | ⟨_, rfl, _, f3, f4⟩
      · rw [hc] at f1; cases f1
      · obtain ⟨g1, g2⟩ := ord j _ _ _ h4
        refine ⟨_, _, n, g1, Nat.le_add_right _ _, g2, fun k x hk hx => ?_, fun u hu => ?_⟩
        · obtain ⟨_, c, h6, h7⟩ := (f3 k hk).val x hx
          exact ⟨_, mem h6, c, h7, rfl⟩
        · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
          obtain ⟨k1, k3⟩ := f4 u0 hu0
          exact ⟨k1, fun x hx => ⟨_, (k3.val x hx).2, rfl⟩⟩
    · cases i with
      | map j hk _ hj => exact oth j _ _ hj (by intro a ha; cases ha) rfl
      | keep hk => rw [hc] at hk; cases hk
      | set _ hk _ _ => rw [hc] at hk; cases hk
      | date _ hk _ _ => rw [hc] at hk; cases hk
      | inst _ _ hk _ => rw [hc] at hk; cases hk
      | shared _ hs => obtain ⟨hk, _⟩ := p.acc.range hs; rw [hc] at hk; rcases hk with hk | hk <;> cases hk
    · cases i with
      | set j hk _ hj => exact oth j _ _ hj (by intro a ha; cases ha) rfl
      | keep hk => rw [hc] at hk; cases hk
      | map _ hk _ _ => rw [hc] at hk; cases hk
      | date _ hk _ _ => rw [hc] at hk; cases hk
      | inst _ _ hk _ => rw [hc] at hk; cases hk
      | shared _ hs => obtain ⟨hk, _⟩ := p.acc.range hs; rw [hc] at hk; rcases hk with hk | hk <;> cases hk
    · cases i with
      | date j hk _ hj => exact oth j _ _ hj (by intro a ha; cases ha) rfl
      | keep hk => rw [hc] at hk; cases hk
      | map _ hk _ _ => rw [hc] at hk; cases hk
      | set _ hk _ _ => rw [hc] at hk; cases hk
      | inst _ _ hk _ => rw [hc] at hk; cases hk
      | shared _ hs => obtain ⟨hk, _⟩ := p.acc.range hs; rw [hc] at hk; rcases hk with hk | hk <;> cases hk
    · cases i with
      | inst _ j hk hj =>
        rw [hc] at hk; cases hk
        exact ⟨h'.objs.length + j, by simp only [CV.out, hj], Nat.le_add_right _ _⟩
      | keep hk => rw [hc] at hk; cases hk
      | map _ hk _ _ => rw [hc] at hk; cases hk
      | set _ hk _ _ => rw [hc] at hk; cases hk
      | date _ hk _ _ => rw [hc] at hk; cases hk
      | shared _ hs => obtain ⟨hk, _⟩ := p.acc.range hs; rw [hc] at hk; rcases hk with hk | hk <;> cases hk

/-! ### No `toJSON` (inspect.snapshot.no-tojson) -/

/-- The environment `E` where the objects have other `toJSON` methods (step 1.g of sec-snapshot-clone). -/
def withToJSON (E : Env P) (t : Nat → Option Nat) : Env P := { E with T := { E.T with toJSON := t } }

theorem vKeysGo_toJSON (E : Env P) (t : Nat → Option Nat) (v : XJ P) : ∀ ks, vKeys.go (withToJSON E t) v ks = vKeys.go E v ks
  | [] => rfl
  | k :: ks => by unfold vKeys.go; rw [vKeysGo_toJSON E t v ks]; rfl

theorem vGet_toJSON (E : Env P) (t : Nat → Option Nat) (v : XJ P) (k : PKey) : vGet (withToJSON E t) v k = vGet E v k := rfl
theorem vHas_toJSON (E : Env P) (t : Nat → Option Nat) (v : XJ P) (k : PKey) : vHas (withToJSON E t) v k = vHas E v k := rfl
theorem cls_toJSON (E : Env P) (t : Nat → Option Nat) (h : H P) (v : XJ P) : cls (withToJSON E t) h v = cls E h v := rfl

theorem cloneIdxC_toJSON (E : Env P) (t : Nat → Option Nat) (rc : XJ P → CS P → M P (CV P × CS P)) (v : XJ P) :
    ∀ ns st, cloneIdxC (withToJSON E t) rc v ns st = cloneIdxC E rc v ns st
  | [], _ => rfl
  | n :: ns, st => by
    have ih := cloneIdxC_toJSON E t rc v ns
    simp only [cloneIdxC, vHas_toJSON, vGet_toJSON, ih]

theorem cloneKeysC_toJSON (E : Env P) (t : Nat → Option Nat) (rc : XJ P → CS P → M P (CV P × CS P)) (v : XJ P) :
    ∀ ks st, cloneKeysC (withToJSON E t) rc v ks st = cloneKeysC E rc v ks st
  | [], _ => rfl
  | k :: ks, st => by
    have ih := cloneKeysC_toJSON E t rc v ks
    simp only [cloneKeysC, vGet_toJSON, ih]

theorem addedKeys_toJSON (E : Env P) (t : Nat → Option Nat) (h : H P) (x : XJ P) : ∀ l, addedKeys (withToJSON E t) h x l = addedKeys E h x l
  | [] => rfl
  | (k, s) :: l => by unfold addedKeys; rw [addedKeys_toJSON E t h x l]; rfl

theorem vOwnKeys_toJSON (E : Env P) (t : Nat → Option Nat) (v : XJ P) : vOwnKeys (withToJSON E t) v = vOwnKeys E v := by
  have h1 : ∀ i, pownKeys (withToJSON E t) i = pownKeys E i := fun i => by
    unfold pownKeys; simp only [addedKeys_toJSON]; rfl
  unfold vOwnKeys
  simp only [h1]; rfl

theorem vKeys_toJSON (E : Env P) (t : Nat → Option Nat) (v : XJ P) : vKeys (withToJSON E t) v = vKeys E v := by
  unfold vKeys
  rw [funext (vKeysGo_toJSON E t v), vOwnKeys_toJSON]

theorem lenJ_toJSON (E : Env P) (t : Nat → Option Nat) (x : XJ P) : lenJ (withToJSON E t) x = lenJ E x := by cases x <;> rfl

theorem cloneC_toJSON (E : Env P) (it : List (HObj P) → XJ P → List Nat) (t : Nat → Option Nat) : ∀ (n : Nat) (v : XJ P) (st : CS P), cloneC (withToJSON E t) it n v st = cloneC E it n v st
  | 0, _, _ => rfl
  | n + 1, v, st => by
    have ih : cloneC (withToJSON E t) it n = cloneC E it n := funext (fun v => funext (fun st => cloneC_toJSON E it t n v st))
    funext h
    unfold cloneC
    simp only [ih, cls_toJSON, vKeys_toJSON, vGet_toJSON, cloneIdxC_toJSON, cloneKeysC_toJSON, lenJ_toJSON]

theorem cloneL_toJSON (E : Env P) (it : List (HObj P) → XJ P → List Nat) (t : Nat → Option Nat) (n : Nat) : ∀ vs st, cloneL (withToJSON E t) it n vs st = cloneL E it n vs st
  | [], _ => rfl
  | v :: vs, st => by
    have ih := cloneL_toJSON E it t n vs
    simp only [cloneL, cloneC_toJSON, ih]

/-- **The copy does not call `toJSON` (inspect.snapshot.no-tojson).** Whatever `toJSON` methods the objects
  have, InspectSnapshot is the same program: the same reads, calls, result and memory as when none
  has one. `Clone` with step 1.g calls them (`clone_tojson` in `StateIntClone.lean`). -/
theorem no_tojson (C : Ctx P) (t : Nat → Option Nat) (vals : List (XJ P)) :
    snapC { C with E := withToJSON C.E t } vals = snapC C vals := by
  unfold snapC
  simp only [cloneL_toJSON]

/-- **An instance is passed as its structured clone (inspect.snapshot.no-tojson)**: the argument for an
  object `a` that StructuredClone copies (`cls`: none of the kinds of step 1, not an EventTarget), with
  or without a `toJSON` method, is a new object that StructuredClone returned for `a`. -/
theorem instance_copy (C : Ctx P) (hT : TLaws C.E.T) {vals : List (XJ P)} {h1 : H P} {σ : Nat → SV P}
    (hF : GettersRead C.E h1.objs) (o : Ok C.E σ h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P} (hs : ((snapC C vals h1).exec (eqs C.E) σ).1 = .ok cs h2)
    (p : Nat) (v : XJ P) (a : Nat) (hp : vals[p]? = some v) (hc : cls C.E h1 v = .inst a) :
    ∃ n, h1.objs.length ≤ n ∧ cs[p]? = some (.ext (C.at_ a n)) := by
  obtain ⟨_, w2⟩ := snap_reads C hT hF o hv
  obtain ⟨q, h', s, e1, _⟩ := w2 cs h2 hs
  obtain ⟨c, d1, _, d3, _⟩ := s.at_ p v hp
  have hc' := (cls_later s.later (hv v (List.mem_of_getElem? hp))).1.trans hc
  cases d3 with
  | inst _ j hk hj =>
    rw [hc'] at hk; cases hk
    exact ⟨h'.objs.length + j, by rw [s.later.objs]; exact Nat.le_add_right _ _, by rw [e1, List.getElem?_map, d1]; simp only [Option.map_some, CV.out, hj]⟩
  | keep hk => rw [hc'] at hk; cases hk
  | map _ hk _ _ => rw [hc'] at hk; cases hk
  | set _ hk _ _ => rw [hc'] at hk; cases hk
  | date _ hk _ _ => rw [hc'] at hk; cases hk
  | shared _ hs => obtain ⟨hk, _⟩ := s.acc.range hs; rw [hc'] at hk; rcases hk with hk | hk <;> cases hk

/-- **The same array or plain object is passed as the same copy (inspect.snapshot.no-tojson).** -/
theorem same_copy (C : Ctx P) (hT : TLaws C.E.T) {vals : List (XJ P)} {h1 : H P} {σ : Nat → SV P}
    (hF : GettersRead C.E h1.objs) (o : Ok C.E σ h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P} (hs : ((snapC C vals h1).exec (eqs C.E) σ).1 = .ok cs h2)
    (p p' : Nat) (v : XJ P) (hp : vals[p]? = some v) (hp' : vals[p']? = some v) (hc : cls C.E h1 v = .array ∨ cls C.E h1 v = .plain) :
    ∃ n, h1.objs.length ≤ n ∧ cs[p]? = some (.ho n) ∧ cs[p']? = some (.ho n) := by
  obtain ⟨_, w2⟩ := snap_reads C hT hF o hv
  obtain ⟨q, h', s, e1, _⟩ := w2 cs h2 hs
  obtain ⟨c, d1, _, d3, _⟩ := s.at_ p v hp
  obtain ⟨c', f1, _, f3, _⟩ := s.at_ p' v hp'
  have hc' : cls C.E h' v = .array ∨ cls C.E h' v = .plain := by
    rw [(cls_later s.later (hv v (List.mem_of_getElem? hp))).1]; exact hc
  obtain ⟨g1, j, _, _, _, g2, g3, _⟩ := d3.ent s.acc hc'
  obtain ⟨g4, _⟩ := f3.ent s.acc hc'
  rw [g1] at g4; cases g4
  subst g2
  have ho : (CV.node j : CV P).out C.at_ h'.objs.length q.2.2 = .ho (h'.objs.length + j) := by simp only [CV.out, g3]
  exact ⟨h'.objs.length + j, by rw [s.later.objs]; exact Nat.le_add_right _ _, by rw [e1, List.getElem?_map, d1, Option.map_some, ho],
    by rw [e1, List.getElem?_map, f1, Option.map_some, ho]⟩

/-- **Another object is passed as a new copy for each occurrence (inspect.snapshot.no-tojson)**: a Map, a Set, a
  Date and an object that StructuredClone copies (`Anew`), at two positions, has two different copies. `hat`:
  StructuredClone returns a new object each time. -/
theorem new_copy (C : Ctx P) (hT : TLaws C.E.T) (hat : ∀ a b m n, C.at_ a m = C.at_ b n → m = n) {vals : List (XJ P)} {h1 : H P} {σ : Nat → SV P}
    (hF : GettersRead C.E h1.objs) (o : Ok C.E σ h1) (hv : ∀ v ∈ vals, Here C.E h1 v) {cs : List (XJ P)} {h2 : H P} (hs : ((snapC C vals h1).exec (eqs C.E) σ).1 = .ok cs h2)
    (p p' : Nat) (hlt : p' < p) (v : XJ P) (hp : vals[p]? = some v) (hp' : vals[p']? = some v) (hc : Anew C.E h1 v) :
    ∃ y y', cs[p]? = some y ∧ cs[p']? = some y' ∧ y ≠ y' := by
  obtain ⟨_, w2⟩ := snap_reads C hT hF o hv
  obtain ⟨q, h', s, e1, _⟩ := w2 cs h2 hs
  obtain ⟨c, d1, _, _, d4⟩ := s.at_ p v hp
  obtain ⟨c', f1, _, _, f4⟩ := s.at_ p' v hp'
  obtain ⟨j, rfl, g2⟩ := d4 hc
  obtain ⟨j', rfl, _⟩ := f4 hc
  have hj := g2 p' j' hlt f1
  refine ⟨_, _, by rw [e1, List.getElem?_map, d1]; rfl, by rw [e1, List.getElem?_map, f1]; rfl, fun he => ?_⟩
  simp only [CV.out] at he
  split at he <;> split at he
  · have h3 := hat _ _ _ _ (XJ.ext.inj he); omega
  · cases he
  · cases he
  · have h3 := XJ.ho.inj he; omega

end SvelteReactivity.Pkg06Props08
