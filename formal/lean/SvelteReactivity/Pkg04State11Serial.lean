/-
  Annex D.1, package 04-state-11: what structured cloning gives (HTML 2.7.3 and 2.7.6, step 3 of sec-snapshot-clone).

  * `keys_of`: the keys that EnumerableOwnProperties gives for an object that is no proxy are its own enumerable String keys.
  * `SVal`, `SEnt`, `serial_post`: a completed structured clone consists of new objects only. An object that is no Date, Map, Set, typed array or error becomes an array, if it is one, or a plain object, whatever its
    prototype is, with one data property for each own enumerable String key.
  * `Un`, `un_fails`: functions, symbols, state proxies, and the objects that contain one, cannot be cloned.

  Clause references: sec-snapshot-clone.
-/
import SvelteReactivity.Pkg04State11Kept

namespace SvelteReactivity.Pkg04State11

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07
open SvelteReactivity.Pkg06Props08 (CV seen lenJ)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### The keys of an object -/

/-- Whether `k` is an own enumerable property of `v` with a String key. -/
def enumK (E : Env P) (os : List (HObj P)) (v : XJ P) (k : PKey) : Bool :=
  k.isStr && match tGop E os v k with
    | some (.data _ _ e _) => e
    | some (.acc _ _ e _) => e
    | none => false

theorem keysGo_of {E : Env P} {v : XJ P} (hv : proxyOf E v = none) (h : H P) : ∀ ks : List PKey, vKeys.go E v ks h = .ret (.ok (ks.filter (enumK E h.objs v)) h)
  | [] => rfl
  | k :: ks => by
    have ih := keysGo_of hv h ks
    unfold vKeys.go
    cases hs : k.isStr with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.filter_cons, enumK, hs, Bool.false_and]
      exact ih
    | true =>
      simp only [ite_true, M.bind_eq, M.bind, vGop, hv, M.pure, Prg.bind, ih, M.pure_eq, List.filter_cons, enumK, hs, Bool.true_and]
      rcases tGop E h.objs v k with _ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · rfl
      · cases c <;> rfl
      · cases c <;> rfl

/-- `Object.keys(v)` for an object that is no proxy: its own enumerable String keys, in the order of [[OwnPropertyKeys]]. Nothing else happens. -/
theorem keys_of {E : Env P} {v : XJ P} (hv : proxyOf E v = none) (h : H P) : vKeys E v h = .ret (.ok ((tKeys E h.objs v).filter (enumK E h.objs v)) h) := by
  simp only [vKeys, M.bind_eq, M.bind, vOwnKeys, hv, M.pure, Prg.bind]
  exact keysGo_of hv h _

theorem Run.of_ret {α : Type} {eq : Nat → SV P → SV P → Bool} {m : M P α} {s s' : Cf P} {a b : α} {B : Acts P} (hm : m s.h = .ret (.ok a s.h)) (r : Run eq m s b B s') : b = a ∧ B = [] ∧ s' = s :=
  Run.ret (Run.congr (m' := M.pure a) hm r)

/-- The keys that Clone or structured cloning reads of an object outside the runtime. -/
theorem ext_keys {C : Ctx P} (hT : C.E.T = C.K.toT) {eq : Nat → SV P → SV P → Bool} {a : Nat} (ha : proxyOf C.E (.ext a) = none) {s s' : Cf P} {ks : List PKey} {B : Acts P}
    (r : Run eq (vKeys C.E (.ext a)) s ks B s') (k : PKey) :
    k ∈ ks ↔ k.isStr = true ∧ ∃ d, C.K.gop a k = some d ∧ (match d with | .data _ _ e _ => e | .acc _ _ e _ => e) = true := by
  obtain ⟨rfl, _, _⟩ := Run.of_ret (keys_of ha _) r
  have h1 : k ∈ tKeys C.E s.h.objs (.ext a) ↔ (C.K.gop a k).isSome = true := by
    show k ∈ C.E.T.keys a ↔ _
    rw [hT]; exact (Heap.laws C.K).keys_iff a k
  have h2 : tGop C.E s.h.objs (.ext a) k = C.K.gop a k := by show C.E.T.gop a k = _; rw [hT]; rfl
  rw [List.mem_filter, h1]
  simp only [enumK, h2, Bool.and_eq_true]
  cases C.K.gop a k with
  | none => simp
  | some d => cases d <;> simp

/-! ### What structured cloning has done -/

variable (C : Ctx P) (eq : Nat → SV P → SV P → Bool)

/-- `c` is the clone of `x`: the same primitive, unless it is a Symbol, or the new object that `memory` has for `x`. -/
inductive SVal (W : Whole P) : XJ P → CV P → Prop
  | undef : SVal W .undef (.val .undef)
  | prim {p : P} : C.E.O.isSymbol p = false → SVal W (.prim p) (.val (.prim p))
  | obj {x : XJ P} {c : CV P} : isObj x = true → seen W.st.cl x = some c → SVal W x c

/-- The clones of a list of values. -/
inductive SVals (W : Whole P) : List (XJ P) → List (CV P) → Prop
  | nil : SVals W [] []
  | cons {x : XJ P} {c : CV P} {xs : List (XJ P)} {cs : List (CV P)} : SVal C W x c → SVals W xs cs → SVals W (x :: xs) (c :: cs)

/-- The clones of the values of the properties `ks` of `x`. -/
inductive SProps (W : Whole P) (x : XJ P) : List PKey → List (PKey × CV P) → Prop
  | nil : SProps W x [] []
  | cons {k : PKey} {y : XJ P} {c : CV P} {ks : List PKey} {ps : List (PKey × CV P)} : Did C eq W (vGet C.E x k) y → SVal C W y c → SProps W x ks ps → SProps W x (k :: ks) ((k, c) :: ps)

/-- An entry of `memory`, with what the new object is, by the internal slots of `x`. The numbers of the new objects start at `b`. -/
inductive SEnt (b : Nat) (W : Whole P) : XJ P → CV P → Prop
  | date {x t : XJ P} {j : Nat} : During C eq W (fun h => shape C h x = .date) → Did C eq W (dateValue C x) t → W.st.ns[j]? = some (.date t) → SEnt b W x (.node (b + j))
  | blob {x : XJ P} {a j : Nat} : During C eq W (fun h => shape C h x = .blob a) → W.st.ns[j]? = some (.host a) → SEnt b W x (.node (b + j))
  | map {x : XJ P} {l : List (XJ P × XJ P)} {cs : List (CV P)} {j : Nat} : During C eq W (fun h => shape C h x = .map l) → SVals C W (flat l) cs → W.st.ns[j]? = some (.map (pairs cs)) → SEnt b W x (.node (b + j))
  | set {x : XJ P} {l : List (XJ P)} {cs : List (CV P)} {j : Nat} : During C eq W (fun h => shape C h x = .set l) → SVals C W l cs → W.st.ns[j]? = some (.set cs) → SEnt b W x (.node (b + j))
  | ord {x : XJ P} {n : Nat} {arr : Bool} {ks : List PKey} {ps : List (PKey × CV P)} {j : Nat} : During C eq W (fun h => shape C h x = .ord arr) → Did C eq W (lenOf C arr x) n →
      Did C eq W (vKeys C.E x) ks → SProps C eq W x ks ps → W.st.ns[j]? = some (.ord arr ps n) → SEnt b W x (.node (b + j))

variable {C} {eq}

/-- The memory of structured cloning as a state of Clone. -/
abbrev cst (st : SSt P) : CSt P := ⟨st.1, st.2, []⟩

theorem open_keep {st : CSt P} {v : XJ P} {c : CV P} (hs : seen st.cl v = none) : Keep st ⟨(v, c) :: st.cl, st.ns ++ [.open], st.unc⟩ := by
  refine ⟨fun x d h => ?_, fun _ _ h => getElem?_app _ _ h, fun _ h => h⟩
  have : v ≠ x := fun e => by rw [e, h] at hs; cases hs
  simp only [seen_cons, this, ite_false]; exact h

theorem fill_keep {st st2 : CSt P} {v : XJ P} {c : CV P} (hs : seen st.cl v = none) (k : Keep ⟨(v, c) :: st.cl, st.ns ++ [.open], st.unc⟩ st2) (nd : Nd P) :
    Keep st { st2 with ns := lset st2.ns st.ns.length nd } := by
  refine ⟨fun x c h => k.cl x c ((open_keep hs).cl x c h), fun j nd' h => ?_, k.unc⟩
  rw [lset_getElem?_ne _ _ _ _ (Nat.ne_of_lt (some_lt h))]
  exact k.ns j nd' (getElem?_app _ _ h)

theorem fill_fut {st st2 st3 : CSt P} {v : XJ P} {c : CV P} {nd : Nd P} {O : Nat → Prop} (k : Keep ⟨(v, c) :: st.cl, st.ns ++ [.open], st.unc⟩ st2) (hO : ∀ j, O j → j < st.ns.length)
    (hf : Fut O { st2 with ns := lset st2.ns st.ns.length nd } st3) :
    Fut (fun j => O j ∨ j = st.ns.length) st2 st3 ∧ (∀ j, (O j ∨ j = st.ns.length) → j < (st.ns ++ [Nd.open]).length) ∧ st3.ns[st.ns.length]? = some nd ∧ seen st3.cl v = some c := by
  refine ⟨⟨hf.cl, fun j nd' hn h => hf.ns j nd' (fun h => hn (.inl h)) ?_, hf.unc⟩, fun j hj => ?_, hf.ns _ _ (fun h => Nat.lt_irrefl _ (hO _ h)) ?_, hf.cl v _ (k.cl v _ (by simp [seen_cons]))⟩
  · rw [lset_getElem?_ne _ _ _ _ (fun h => hn (.inr h))]; exact h
  · simp only [List.length_append, List.length_cons, List.length_nil]
    rcases hj with hj | hj
    · exact Nat.lt_succ_of_lt (hO j hj)
    · omega
  · exact lset_at _ _ _ (Nat.lt_of_lt_of_le (by simp) k.len)

/-- The new entries of `memory` are described. -/
def SNew (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (b : Nat) (W : Whole P) (st st' : SSt P) : Prop := ∀ x c, seen st'.1 x = some c → seen st.1 x = some c ∨ SEnt C eq b W x c

/-- What is proved of a structured clone that completes. -/
def SerOk (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (b : Nat) (rc : XJ P → SSt P → M P (Option (CV P × SSt P))) : Prop :=
  ∀ (v : XJ P) (st : SSt P) (s : Cf P) (q : CV P × SSt P) (B : Acts P) (s' : Cf P), Run eq (rc v st) s (some q) B s' →
    Goes C eq s B s' ∧ Keep (cst st) (cst q.2) ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.2.length) → Fut O (cst q.2) W.st → SNew C eq b W st q.2 ∧ SVal C W v q.1

section loops
variable {b : Nat} {rc : XJ P → SSt P → M P (Option (CV P × SSt P))}

theorem list_post (hrc : SerOk C eq b rc) : ∀ (l : List (XJ P)) (st : SSt P) (s : Cf P) (q : List (CV P) × SSt P) (B : Acts P) (s' : Cf P), Run eq (serList rc l st) s (some q) B s' →
    Goes C eq s B s' ∧ Keep (cst st) (cst q.2) ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.2.length) → Fut O (cst q.2) W.st → SNew C eq b W st q.2 ∧ SVals C W l q.1
  | [], st, s, q, B, s', r => by
    obtain ⟨h, rfl, rfl⟩ := Run.ret r
    cases h
    exact ⟨.refl _, .refl _, fun W O _ _ _ => ⟨fun _ _ h => .inl h, .nil⟩⟩
  | x :: xs, st, s, q, B, s', r => by
    unfold serList at r
    obtain ⟨a, B1, s1, B2, r1, r2, rfl⟩ := r.bind
    cases a with
    | none => exact absurd (Run.ret r2).1 (by simp)
    | some c =>
      obtain ⟨a, B3, s2, B4, r3, r4, rfl⟩ := r2.bind
      cases a with
      | none => exact absurd (Run.ret r4).1 (by simp)
      | some q' =>
        obtain ⟨h, rfl, rfl⟩ := Run.ret r4
        cases h
        obtain ⟨g1, k1, p1⟩ := hrc x st s c B1 s1 r1
        obtain ⟨g2, k2, p2⟩ := list_post hrc xs c.2 s1 q' B3 s' r3
        rw [List.append_nil]
        refine ⟨g1.trans g2, k1.trans k2, fun W O hp hO hf => ?_⟩
        obtain ⟨n1, i1⟩ := p1 W O (hp.left g2) hO (k2.fut hf)
        obtain ⟨n2, i2⟩ := p2 W O (hp.right g1) (fun j hj => Nat.lt_of_lt_of_le (hO j hj) k1.len) hf
        exact ⟨fun x c h => (n2 x c h).elim (n1 x c) .inr, .cons i1 i2⟩

theorem run_attempt {α : Type} {m : M P α} {s s' : Cf P} {a : α} {B : Acts P} (r : Run eq (attempt m) s (some a) B s') : Run eq m s a B s' := by
  unfold Run attempt at r
  unfold Run
  rw [Prg.exec_bind] at r
  generalize (m s.h).exec eq s.σ = q at r ⊢
  obtain ⟨res, B1, σ1⟩ := q
  cases res <;> simp_all [Prg.exec]

theorem sprops_post (hrc : SerOk C eq b rc) (v : XJ P) : ∀ (l : List PKey) (st : SSt P) (s : Cf P) (q : List (PKey × CV P) × SSt P) (B : Acts P) (s' : Cf P), Run eq (serKeys C rc v l st) s (some q) B s' →
    Goes C eq s B s' ∧ Keep (cst st) (cst q.2) ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.2.length) → Fut O (cst q.2) W.st → SNew C eq b W st q.2 ∧ SProps C eq W v l q.1
  | [], st, s, q, B, s', r => by
    obtain ⟨h, rfl, rfl⟩ := Run.ret r
    cases h
    exact ⟨.refl _, .refl _, fun W O _ _ _ => ⟨fun _ _ h => .inl h, .nil⟩⟩
  | k :: ks, st, s, q, B, s', r => by
    unfold serKeys at r
    obtain ⟨y, B0, s0, B0', r0, r, rfl⟩ := r.bind
    cases y with
    | none => exact absurd (Run.ret r).1 (by simp)
    | some y =>
    obtain ⟨a, B1, s1, B2, r1, r2, rfl⟩ := r.bind
    cases a with
    | none => exact absurd (Run.ret r2).1 (by simp)
    | some c =>
      obtain ⟨a, B3, s2, B4, r3, r4, rfl⟩ := r2.bind
      cases a with
      | none => exact absurd (Run.ret r4).1 (by simp)
      | some q' =>
        obtain ⟨h, rfl, rfl⟩ := Run.ret r4
        cases h
        have g0 : Goes C eq s B0 s0 := .one (.get v k) (run_attempt r0)
        obtain ⟨g1, k1, p1⟩ := hrc y st s0 c B1 s1 r1
        obtain ⟨g2, k2, p2⟩ := sprops_post hrc v ks c.2 s1 q' B3 s' r3
        rw [List.append_nil]
        refine ⟨g0.trans (g1.trans g2), k1.trans k2, fun W O hp hO hf => ?_⟩
        have hp' := hp.right g0
        obtain ⟨n1, i1⟩ := p1 W O (hp'.left g2) hO (k2.fut hf)
        obtain ⟨n2, i2⟩ := p2 W O (hp'.right g1) (fun j hj => Nat.lt_of_lt_of_le (hO j hj) k1.len) hf
        exact ⟨fun x c h => (n2 x c h).elim (n1 x c) .inr, .cons ((hp.left (g1.trans g2)).did (run_attempt r0)) i1 i2⟩

end loops

theorem snew_fill {b : Nat} {W : Whole P} {st st2 : SSt P} {v : XJ P} {c : CV P} {l : List (Nd P)} (h : SNew C eq b W ((v, c) :: st.1, st.2 ++ [.open]) st2) (e : SEnt C eq b W v c) : SNew C eq b W st (st2.1, l) := by
  intro x d hx
  rcases h x d hx with h | h
  · simp only [seen_cons] at h
    split at h
    · rename_i e'; cases h; rw [← e']; exact .inr e
    · exact .inl h
  · exact .inr h

/-- **What a completed structured clone has done**, at every depth. -/
theorem serial_post (b : Nat) : ∀ n : Nat, SerOk C eq b (serial C b n)
  | 0 => fun v st s q B s' r => by simp [Run, serial, M.throw, Prg.exec] at r
  | n + 1 => by
    intro v st s q B s' r
    have ih := serial_post b n
    unfold serial at r
    have flatC : ∀ (c : CV P), Run eq (M.pure (some (c, st))) s (some q) B s' → (∀ W : Whole P, Fut (fun _ => True) (cst st) W.st → SVal C W v c) →
        Goes C eq s B s' ∧ Keep (cst st) (cst q.2) ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.2.length) → Fut O (cst q.2) W.st → SNew C eq b W st q.2 ∧ SVal C W v q.1 := by
      intro c r hc
      obtain ⟨h, rfl, rfl⟩ := Run.ret r
      cases h
      exact ⟨.refl _, .refl _, fun W O _ _ hf => ⟨fun _ _ h => .inl h, hc W ⟨hf.cl, fun _ _ h => absurd trivial h, hf.unc⟩⟩⟩
    -- the objects
    have main : isObj v = true → Run eq (fun h => match seen st.1 v with
        | some c => M.pure (some (c, st)) h
        | none =>
          let j := b + st.2.length
          let st1 : SSt P := ((v, .node j) :: st.1, st.2 ++ [.open])
          match shape C h v with
          | .bad => M.pure none h
          | .date => M.bind (dateValue C v) (fun t => M.pure (some (.node j, (st1.1, st.2 ++ [.date t])))) h
          | .blob a => M.pure (some (.node j, (st1.1, st.2 ++ [.host a]))) h
          | .map l => M.bind (serList (serial C b n) (flat l) st1) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (.node j, (q.2.1, lset q.2.2 st.2.length (.map (pairs q.1)))))) h
          | .set l => M.bind (serList (serial C b n) l st1) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (.node j, (q.2.1, lset q.2.2 st.2.length (.set q.1))))) h
          | .ord arr => M.bind (lenOf C arr v) (fun nn => M.bind (vKeys C.E v) (fun ks =>
              M.bind (serKeys C (serial C b n) v ks st1) (fun r => match r with
                | none => M.pure none
                | some q => M.pure (some (.node j, (q.2.1, lset q.2.2 st.2.length (.ord arr q.1 nn))))))) h) s (some q) B s' →
        Goes C eq s B s' ∧ Keep (cst st) (cst q.2) ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.2.length) → Fut O (cst q.2) W.st → SNew C eq b W st q.2 ∧ SVal C W v q.1 := by
      intro ho r
      cases hs : seen st.1 v with
      | some c =>
        have r := Run.congr (m' := M.pure (some (c, st))) (by simp only [hs]) r
        exact flatC c r (fun W hf => .obj ho (hf.cl v c hs))
      | none =>
        have hs' : seen (cst st).cl v = none := hs
        -- one new object without others
        have leaf : ∀ {nd : Nd P} {B : Acts P}, Goes C eq s B s' → q = (.node (b + st.2.length), ((v, .node (b + st.2.length)) :: st.1, st.2 ++ [nd])) →
            (∀ W : Whole P, Part C eq W s B s' → W.st.ns[st.2.length]? = some nd → SEnt C eq b W v (.node (b + st.2.length))) →
            Goes C eq s B s' ∧ Keep (cst st) (cst q.2) ∧ ∀ (W : Whole P) (O : Nat → Prop), Part C eq W s B s' → (∀ j, O j → j < st.2.length) → Fut O (cst q.2) W.st → SNew C eq b W st q.2 ∧ SVal C W v q.1 := by
          intro nd B g e he
          subst e
          refine ⟨g, ⟨(open_keep (c := .node (b + st.2.length)) hs').cl, fun _ _ h => getElem?_app _ _ h, fun _ h => h⟩, fun W O hp hO hf => ?_⟩
          have e1 := he W hp (hf.ns _ _ (fun h => Nat.lt_irrefl _ (hO _ h)) (by simp))
          refine ⟨fun x c h => ?_, .obj ho (hf.cl v _ (by simp [seen_cons]))⟩
          simp only [seen_cons] at h
          split at h
          · rename_i e; cases h; rw [← e]; exact .inr e1
          · exact .inl h
        cases hc : shape C s.h v with
        | bad =>
          have r := Run.congr (m' := M.pure none) (by simp only [hs, hc]) r
          exact absurd (Run.ret r).1 (by simp)
        | blob a =>
          have r := Run.congr (m' := M.pure (some (CV.node (b + st.2.length), ((v, CV.node (b + st.2.length)) :: st.1, st.2 ++ [Nd.host a])))) (by simp only [hs, hc]) r
          obtain ⟨h, rfl, rfl⟩ := Run.ret r
          exact leaf (.refl _) (Option.some.inj h) (fun W hp hn => .blob (hp.start (Q := fun h => shape C h v = .blob a) (.refl _) hc) hn)
        | date =>
          have r := Run.congr (m' := M.bind (dateValue C v) (fun t => M.pure (some (CV.node (b + st.2.length), ((v, CV.node (b + st.2.length)) :: st.1, st.2 ++ [Nd.date t]))))) (by simp only [hs, hc]) r
          obtain ⟨t, B1, s1, B2, r1, r2, rfl⟩ := r.bind
          obtain ⟨h, rfl, rfl⟩ := Run.ret r2
          rw [List.append_nil]
          have g : Goes C eq s B1 s' := .one (.dval v) r1
          exact leaf g (Option.some.inj h) (fun W hp hn => .date (hp.start (Q := fun h => shape C h v = .date) g hc) (hp.did r1) hn)
        | map l =>
          have r := Run.congr (m' := M.bind (serList (serial C b n) (flat l) ((v, CV.node (b + st.2.length)) :: st.1, st.2 ++ [.open])) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (CV.node (b + st.2.length), (q.2.1, lset q.2.2 st.2.length (.map (pairs q.1))))))) (by simp only [hs, hc]) r
          obtain ⟨t, B1, s1, B2, r1, r2, rfl⟩ := r.bind
          cases t with
          | none => exact absurd (Run.ret r2).1 (by simp)
          | some t =>
          obtain ⟨h, rfl, rfl⟩ := Run.ret r2
          cases h
          obtain ⟨g, k, p⟩ := list_post ih _ _ _ _ _ _ r1
          rw [List.append_nil]
          refine ⟨g, fill_keep hs' k _, fun W O hp hO hf => ?_⟩
          obtain ⟨f1, f2, f3, f4⟩ := fill_fut (st := cst st) k hO hf
          obtain ⟨n1, e1⟩ := p W _ hp f2 f1
          exact ⟨snew_fill n1 (.map (hp.start (Q := fun h => shape C h v = .map l) g hc) e1 f3), .obj ho f4⟩
        | set l =>
          have r := Run.congr (m' := M.bind (serList (serial C b n) l ((v, CV.node (b + st.2.length)) :: st.1, st.2 ++ [.open])) (fun r => match r with
              | none => M.pure none
              | some q => M.pure (some (CV.node (b + st.2.length), (q.2.1, lset q.2.2 st.2.length (.set q.1)))))) (by simp only [hs, hc]) r
          obtain ⟨t, B1, s1, B2, r1, r2, rfl⟩ := r.bind
          cases t with
          | none => exact absurd (Run.ret r2).1 (by simp)
          | some t =>
          obtain ⟨h, rfl, rfl⟩ := Run.ret r2
          cases h
          obtain ⟨g, k, p⟩ := list_post ih _ _ _ _ _ _ r1
          rw [List.append_nil]
          refine ⟨g, fill_keep hs' k _, fun W O hp hO hf => ?_⟩
          obtain ⟨f1, f2, f3, f4⟩ := fill_fut (st := cst st) k hO hf
          obtain ⟨n1, e1⟩ := p W _ hp f2 f1
          exact ⟨snew_fill n1 (.set (hp.start (Q := fun h => shape C h v = .set l) g hc) e1 f3), .obj ho f4⟩
        | ord arr =>
          have r := Run.congr (m' := M.bind (lenOf C arr v) (fun nn => M.bind (vKeys C.E v) (fun ks =>
              M.bind (serKeys C (serial C b n) v ks ((v, CV.node (b + st.2.length)) :: st.1, st.2 ++ [.open])) (fun r => match r with
                | none => M.pure none
                | some q => M.pure (some (CV.node (b + st.2.length), (q.2.1, lset q.2.2 st.2.length (.ord arr q.1 nn)))))))) (by simp only [hs, hc]) r
          obtain ⟨nn, B1, s1, B2, r1, r2, rfl⟩ := r.bind
          obtain ⟨ks, B3, s2, B4, r3, r4, rfl⟩ := r2.bind
          obtain ⟨t, B5, s3, B6, r5, r6, rfl⟩ := r4.bind
          cases t with
          | none => exact absurd (Run.ret r6).1 (by simp)
          | some t =>
          obtain ⟨h, rfl, rfl⟩ := Run.ret r6
          cases h
          obtain ⟨g, k, p⟩ := sprops_post ih _ _ _ _ _ _ _ r5
          rw [List.append_nil]
          have g1 : Goes C eq s B1 s1 := .one (.len _ _) r1
          have g2 : Goes C eq s1 B3 s2 := .one (.keys _) r3
          refine ⟨g1.trans (g2.trans g), fill_keep hs' k _, fun W O hp hO hf => ?_⟩
          obtain ⟨f1, f2, f3, f4⟩ := fill_fut (st := cst st) k hO hf
          have hp1 := hp.right g1
          obtain ⟨n1, e1⟩ := p W _ (hp1.right g2) f2 f1
          exact ⟨snew_fill n1 (.ord (hp.start (Q := fun h => shape C h v = .ord arr) (g1.trans (g2.trans g)) hc) ((hp.left (g2.trans g)).did r1) ((hp1.left g).did r3) e1 f3), .obj ho f4⟩
    cases v with
    | undef => exact flatC _ r (fun _ _ => .undef)
    | prim p =>
      cases hp : C.E.O.isSymbol p with
      | true =>
        have r := Run.congr (m' := M.pure none) (by simp only [hp, ite_true]) r
        exact absurd (Run.ret r).1 (by simp)
      | false =>
        have r := Run.congr (m' := M.pure (some (CV.val (.prim p), st))) (by simp only [hp, Bool.false_eq_true, ite_false]) r
        exact flatC _ r (fun _ _ => .prim hp)
    | ext a => exact main rfl r
    | prx a => exact main rfl r
    | ho a => exact main rfl r

/-- **The result of a completed structured clone**: `c` is the clone of `x`, the entries of `memory` are described, and the new objects are `l`. -/
theorem structured_post {b n : Nat} {x : XJ P} {s s' : Cf P} {c : CV P} {l : List (Nd P)} {B : Acts P} (r : Run eq (structured C b n x) s (some (c, l)) B s') :
    ∃ W : Whole P, W.s0 = s ∧ W.A = B ∧ W.s1 = s' ∧ W.st.ns = l ∧ SVal C W x c ∧ ∀ y d, seen W.st.cl y = some d → SEnt C eq b W y d := by
  unfold structured at r
  obtain ⟨a, B1, s1, B2, r1, r2, rfl⟩ := r.bind
  obtain ⟨h, rfl, rfl⟩ := Run.ret r2
  cases a with
  | none => cases h
  | some q =>
    cases h
    obtain ⟨g, k, p⟩ := serial_post (C := C) (eq := eq) b n x _ _ _ _ _ r1
    have hp : Part C eq ⟨x, s, B1, s', cst q.2⟩ s B1 s' := ⟨[], [], .refl _, .refl _, by simp⟩
    obtain ⟨n1, i1⟩ := p ⟨x, s, B1, s', cst q.2⟩ (fun _ => False) hp (fun _ h => h.elim) (.refl _ _)
    exact ⟨_, rfl, by rw [List.append_nil], rfl, rfl, i1, fun y d h => (n1 y d h).resolve_left (by simp [seen])⟩

/-! ### What cannot be cloned -/

/-- The values that structured cloning cannot clone (HTML 2.7.3): a Symbol, a function, a state proxy or another Proxy object, a platform object that is not serializable, and an object, Map or Set of the
  program that contains one, as the value of an own enumerable property with a String key, as an entry, or as an element. -/
inductive Un (C : Ctx P) : XJ P → Prop
  | sym {p : P} : C.E.O.isSymbol p = true → Un C (.prim p)
  | func {a : Nat} : C.K.call a = true → Un C (.ext a)
  | proxy {i : Nat} : Un C (.prx i)
  | wrapper {a : Nat} : (C.K a).pxy.isSome = true → Un C (.ext a)
  | closed {a : Nat} : C.S.slot a = .closed → Un C (.ext a)
  | prop {a : Nat} {k : PKey} {y : XJ P} {w c : Bool} : proxyOf C.E (.ext a) = none → C.S.slot a = .none → k.isStr = true → C.K.gop a k = some (.data y w true c) → Un C y → Un C (.ext a)
  | entry {a : Nat} {l : List (XJ P × XJ P)} {y : XJ P} : C.S.slot a = .map l → y ∈ flat l → Un C y → Un C (.ext a)
  | elem {a : Nat} {l : List (XJ P)} {y : XJ P} : C.S.slot a = .set l → y ∈ l → Un C y → Un C (.ext a)

theorem SVals.mem {W : Whole P} : ∀ {l : List (XJ P)} {cs : List (CV P)}, SVals C W l cs → ∀ {y}, y ∈ l → ∃ c, SVal C W y c
  | _, _, .nil, _, h => (by cases h)
  | _, _, .cons h1 h2, _, h => (List.mem_cons.1 h).elim (fun e => ⟨_, e ▸ h1⟩) (h2.mem)

theorem SProps.mem {W : Whole P} {x : XJ P} : ∀ {ks : List PKey} {ps : List (PKey × CV P)}, SProps C eq W x ks ps → ∀ {k}, k ∈ ks → ∃ y c, (k, c) ∈ ps ∧ Did C eq W (vGet C.E x k) y ∧ SVal C W y c
  | _, _, .nil, _, h => (by cases h)
  | _, _, .cons h1 h2 h3, k, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact ⟨_, _, List.mem_cons_self, h1, h2⟩
    · obtain ⟨y, c, a, b⟩ := h3.mem h; exact ⟨y, c, List.mem_cons_of_mem _ a, b⟩

/-- Reading a data property of an object outside the runtime gives its value. -/
theorem ext_data (hT : C.E.T = C.K.toT) {a : Nat} (ha : proxyOf C.E (.ext a) = none) {k : PKey} {y : XJ P} {w e c : Bool} (hg : C.K.gop a k = some (.data y w e c)) (h : H P) :
    vGet C.E (.ext a) k h = .ret (.ok y h) := by
  have : tGop C.E h.objs (.ext a) k = some (.data y w e c) := by show C.E.T.gop a k = _; rw [hT]; exact hg
  simp only [vGet, ha, tGet, this]; rfl

theorem un_val (hT : C.E.T = C.K.toT) {b : Nat} {W : Whole P} (he : ∀ y d, seen W.st.cl y = some d → SEnt C eq b W y d) {x : XJ P} (hx : Un C x) : ∀ c, ¬ SVal C W x c := by
  -- the shape of an object outside the runtime does not depend on the memory
  have sh : ∀ {a : Nat} {Q : Shape P → Prop}, During C eq W (fun h => Q (shape C h (.ext a))) → ∀ h, Q (shape C h (.ext a)) := fun ⟨_, _, _, _, _, q⟩ h => q
  have bad : ∀ {a : Nat} {c : CV P}, (∀ h, shape C h (.ext a) = .bad) → ¬ SVal C W (.ext a) c := by
    intro a c hb hv
    cases hv with
    | obj _ hs =>
      have hb := hb W.s0.h
      cases he _ _ hs with
      | date h => have := sh (Q := (· = .date)) h W.s0.h; rw [hb] at this; cases this
      | blob h => have := sh (Q := (· = .blob _)) h W.s0.h; rw [hb] at this; cases this
      | map h => have := sh (Q := (· = .map _)) h W.s0.h; rw [hb] at this; cases this
      | set h => have := sh (Q := (· = .set _)) h W.s0.h; rw [hb] at this; cases this
      | ord h => have := sh (Q := (· = .ord _)) h W.s0.h; rw [hb] at this; cases this
  induction hx with
  | sym hp => intro c h; cases h with | prim h' => rw [hp] at h'; cases h' | obj h _ => cases h
  | func ha => intro c; exact bad (fun h => by simp [shape, ha])
  | proxy =>
    intro c h
    cases h with
    | obj _ hs =>
      cases he _ _ hs with
      | date h => obtain ⟨_, _, _, _, _, q⟩ := h; cases q
      | blob h => obtain ⟨_, _, _, _, _, q⟩ := h; cases q
      | map h => obtain ⟨_, _, _, _, _, q⟩ := h; cases q
      | set h => obtain ⟨_, _, _, _, _, q⟩ := h; cases q
      | ord h => obtain ⟨_, _, _, _, _, q⟩ := h; cases q
  | wrapper ha => intro c; exact bad (fun h => by simp [shape, ha])
  | closed ha => intro c; exact bad (fun h => by simp [shape, ha])
  | @prop a k y w cf h1 h2 h3 h4 _ ih =>
    intro c h
    by_cases hb : (C.K a).pxy.isSome = true ∨ C.K.call a = true
    · exact bad (fun h => by simp [shape, hb]) h
    have hsh : ∀ h, shape C h (.ext a) = .ord (C.K a).arr := fun h => by simp [shape, hb, h2]
    cases h with
    | obj _ hs =>
      cases he _ _ hs with
      | date h => have := sh (Q := (· = .date)) h W.s0.h; rw [hsh] at this; cases this
      | blob h => have := sh (Q := (· = .blob _)) h W.s0.h; rw [hsh] at this; cases this
      | map h => have := sh (Q := (· = .map _)) h W.s0.h; rw [hsh] at this; cases this
      | set h => have := sh (Q := (· = .set _)) h W.s0.h; rw [hsh] at this; cases this
      | ord _ _ hk hp _ =>
        obtain ⟨_, _, _, _, _, _, rk, _⟩ := hk
        obtain ⟨y', c', _, ⟨_, _, _, _, _, _, rg, _⟩, hv⟩ := hp.mem ((ext_keys hT h1 rk k).2 ⟨h3, _, h4, rfl⟩)
        have := (Run.of_ret (ext_data hT h1 h4 _) rg).1
        subst this
        exact ih c' hv
  | @entry a l y h1 h2 _ ih =>
    intro c h
    by_cases hb : (C.K a).pxy.isSome = true ∨ C.K.call a = true
    · exact bad (fun h => by simp [shape, hb]) h
    have hsh : ∀ h, shape C h (.ext a) = .map l := fun h => by simp [shape, hb, h1]
    cases h with
    | obj _ hs =>
      cases he _ _ hs with
      | date h => have := sh (Q := (· = .date)) h W.s0.h; rw [hsh] at this; cases this
      | blob h => have := sh (Q := (· = .blob _)) h W.s0.h; rw [hsh] at this; cases this
      | map h hv =>
        have := sh (Q := (· = .map _)) h W.s0.h
        rw [hsh] at this; cases this
        obtain ⟨c', h'⟩ := hv.mem h2
        exact ih c' h'
      | set h => have := sh (Q := (· = .set _)) h W.s0.h; rw [hsh] at this; cases this
      | ord h => have := sh (Q := (· = .ord _)) h W.s0.h; rw [hsh] at this; cases this
  | @elem a l y h1 h2 _ ih =>
    intro c h
    by_cases hb : (C.K a).pxy.isSome = true ∨ C.K.call a = true
    · exact bad (fun h => by simp [shape, hb]) h
    have hsh : ∀ h, shape C h (.ext a) = .set l := fun h => by simp [shape, hb, h1]
    cases h with
    | obj _ hs =>
      cases he _ _ hs with
      | date h => have := sh (Q := (· = .date)) h W.s0.h; rw [hsh] at this; cases this
      | blob h => have := sh (Q := (· = .blob _)) h W.s0.h; rw [hsh] at this; cases this
      | map h => have := sh (Q := (· = .map _)) h W.s0.h; rw [hsh] at this; cases this
      | set h hv =>
        have := sh (Q := (· = .set _)) h W.s0.h
        rw [hsh] at this; cases this
        obtain ⟨c', h'⟩ := hv.mem h2
        exact ih c' h'
      | ord h => have := sh (Q := (· = .ord _)) h W.s0.h; rw [hsh] at this; cases this

/-- **Structured cloning of such a value does not give a clone**: when it completes, it has thrown an exception that step 4 catches. -/
theorem un_fails (hT : C.E.T = C.K.toT) {b n : Nat} {x : XJ P} (hx : Un C x) {s s' : Cf P} {r : Option (CV P × List (Nd P))} {B : Acts P} (h : Run eq (structured C b n x) s r B s') : r = none := by
  cases r with
  | none => rfl
  | some q =>
    obtain ⟨W, _, _, _, _, h1, h2⟩ := structured_post h
    exact absurd h1 (un_val hT h2 hx _)

end SvelteReactivity.Pkg04State11
