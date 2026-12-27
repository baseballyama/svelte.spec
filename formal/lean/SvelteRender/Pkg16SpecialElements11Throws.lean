/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: where an exception comes from.

  * `create_*`, `rerun_*`, `effect_fails`: an exception of a template expression, of the condition of a block, of the script of a
    component, of an `$effect.pre` or of an `$effect` ends the creation of its node, or the walk at its node, with `up x`.
  * `visit_*`: the same for a visit that ends with any exception, also one that is thrown to the check.
  * `react_owner`: an exception that is thrown to the check of a reaction is that of a derived; it goes to the first able
    boundary around the owner of the derived, or to no boundary.
  * `step_ends`: what an operation of a run records fits its outcome.
-/
import SvelteRender.Pkg16SpecialElements11Paths
import SvelteRender.Pkg16SpecialElements11Walks

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type} [Vals V] (cfg : Cfg V X) (env : Env V)

/-! ## Functions that throw -/

/-- A function that throws `x`, itself or by reading a derived that throws it. -/
def Throws (ds : List (D V X)) (e : Ex V X) (s s1 : St V X) (x : X) : Prop := ∃ seen, call env ds e s = (s1, seen, .error (.up x))

variable {env}

theorem Throws.runR {ds : List (D V X)} {e : Ex V X} {s s1 : St V X} {x : X} (h : Throws env ds e s s1 x) (k : Kind) (S : List (B V)) :
    runR env k ds S e s = (s1.emit (.threw k x S), .error (.up x)) := by
  obtain ⟨seen, h⟩ := h
  simp only [Pkg16SpecialElements11.runR, h]

/-- A reaction runs again when it is new, or when its check says that it is dirty. -/
def Reruns (env : Env V) (ds : List (D V X)) (l : Option (Seen V)) (s s1 : St V X) : Prop :=
  (l = none ∧ s1 = s) ∨ ∃ l', l = some l' ∧ dirty env (touch env ds) l' s = (s1, .ok true)

theorem Throws.react {ds : List (D V X)} {e : Ex V X} {l : Option (Seen V)} {s s1 s2 : St V X} {x : X} (hr : Reruns env ds l s s1)
    (h : Throws env ds e s1 s2 x) (k : Kind) (S : List (B V)) :
    react env k ds S e l s = (s2.emit (.threw k x S), .error (.up x)) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨l', rfl, h1⟩
  · simp only [Pkg16SpecialElements11.react, h.runR]
  · simp only [Pkg16SpecialElements11.react, h1, h.runR]

/-! ## Creation -/

theorem create_text {ds : List (D V X)} {e : Ex V X} {s s1 : St V X} {x : X} (h : Throws env ds e s s1 x) (S : List (B V)) (ev : Option X) :
    mkN cfg env (.text e) ds S ev s = (s1.emit (.threw .text x S), .error (.up x)) := by
  simp only [mkN, h.runR]

theorem create_block {ds : List (D V X)} {e : Ex V X} {s s1 : St V X} {x : X} (h : Throws env ds e s s1 x) (a b : List (Cm V X))
    (S : List (B V)) (ev : Option X) :
    mkN cfg env (.ife e a b) ds S ev s = (s1.emit (.threw .block x S), .error (.up x)) := by
  simp only [mkN, h.runR]

/-- The statement of a script that throws comes after others that ran. -/
theorem mkS_split {S : List (B V)} {pre post : List (Decl V X)} {ds ds1 : List (D V X)} {s s1 s2 : St V X} {its : List (Item V X)} {e : Exn X}
    (h : mkS env S pre ds s = (s1, .ok (its, ds1))) (h' : mkS env S post ds1 s1 = (s2, .error e)) :
    mkS env S (pre ++ post) ds s = (s2, .error e) := by
  induction pre generalizing ds s its with
  | nil =>
    simp only [mkS, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, _, rfl⟩ := h
    exact h'
  | cons d pre ih =>
    cases d with
    | derived f | effect f | later f =>
      simp only [mkS] at h
      simp only [List.cons_append, mkS]
      split at h
      · rename_i h1
        simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨rfl, _, rfl⟩ := h
        rw [ih h1]
      · simp at h
    | run f =>
      simp only [mkS] at h
      simp only [List.cons_append, mkS]
      split at h
      · exact ih h
      · simp at h
    | pre f =>
      simp only [mkS] at h
      simp only [List.cons_append, mkS]
      split at h
      · split at h
        · rename_i h1
          simp only [Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨rfl, _, rfl⟩ := h
          rw [ih h1]
        · simp at h
      · simp at h

theorem create_script {S : List (B V)} {pre post : List (Decl V X)} {ds ds1 : List (D V X)} {s s1 s2 : St V X} {its : List (Item V X)}
    {e : Ex V X} {x : X} (h : mkS env S pre ds s = (s1, .ok (its, ds1))) (h' : Throws env ds1 e s1 s2 x) (cs : List (Cm V X)) (ev : Option X) :
    mkN cfg env (.comp (pre ++ .run e :: post) cs) ds S ev s = (s2.emit (.threw .script x S), .error (.up x)) := by
  have h1 : mkS env S (.run e :: post) ds1 s1 = (s2.emit (.threw .script x S), .error (.up x)) := by simp only [mkS, h'.runR]
  simp only [mkN, mkS_split h h1]

theorem create_pre {S : List (B V)} {pre post : List (Decl V X)} {ds ds1 : List (D V X)} {s s1 s2 : St V X} {its : List (Item V X)}
    {e : Ex V X} {x : X} (h : mkS env S pre ds s = (s1, .ok (its, ds1))) (h' : Throws env ds1 e s1 s2 x) (cs : List (Cm V X)) (ev : Option X) :
    mkN cfg env (.comp (pre ++ .pre e :: post) cs) ds S ev s = (s2.emit (.threw .pre x S), .error (.up x)) := by
  have h1 : mkS env S (.pre e :: post) ds1 s1 = (s2.emit (.threw .pre x S), .error (.up x)) := by simp only [mkS, h'.runR]
  simp only [mkN, mkS_split h h1]

/-! ## Updates and effects -/

theorem rerun_text {ds : List (D V X)} {e : Ex V X} {l : Seen V} {s s1 s2 : St V X} {x : X} (hr : Reruns env ds (some l) s s1)
    (h : Throws env ds e s1 s2 x) (id : Nat) (v : V) (S : List (B V)) :
    Fails cfg env .render (.up x) ⟨.text id e l v, ds, S, s⟩ (s2.emit (.threw .text x S)) :=
  ⟨_, by simp only [stepN, ite_true, h.react hr]; rfl⟩

theorem rerun_block {ds : List (D V X)} {e : Ex V X} {l : Seen V} {s s1 s2 : St V X} {x : X} (hr : Reruns env ds (some l) s s1)
    (h : Throws env ds e s1 s2 x) (c : Bool) (a b : List (Cm V X)) (ev : Option X) (ks : List (Inst V X)) (S : List (B V)) :
    Fails cfg env .render (.up x) ⟨.ife e l c a b ev ks, ds, S, s⟩ (s2.emit (.threw .block x S)) :=
  ⟨_, by simp only [stepN, ite_true, h.react hr]; rfl⟩

/-- A block that changes its branch, whose creation throws. -/
theorem switch_block {ds : List (D V X)} {f : Ex V X} {l seen : Seen V} {s s1 s2 : St V X} {v : V} {e : Exn X} {c : Bool}
    {a b : List (Cm V X)} {ev : Option X} {S : List (B V)} (hr : react env .block ds S f (some l) s = (s1, .ok (some (v, seen))))
    (hv : cfg.truthy v ≠ c) (h : mkL cfg env (if cfg.truthy v then a else b) ds S ev s1 = (s2, .error e)) (ks : List (Inst V X)) :
    Fails cfg env .render e ⟨.ife f l c a b ev ks, ds, S, s⟩ s2 :=
  ⟨_, by simp only [stepN, ite_true, hr, ite_eq_right hv, h]; rfl⟩

theorem stepS_split {p : Phase} {S : List (B V)} {pre pre' post : List (Item V X)} {ds : List (D V X)} {s s1 s2 : St V X} {e : Exn X}
    (h : stepS env p S pre ds s = (pre', s1, none)) (h' : ∃ q, stepS env p S post (scopeOf S pre ds) s1 = (q, s2, some e)) :
    ∃ q, stepS env p S (pre ++ post) ds s = (q, s2, some e) := by
  induction pre generalizing ds s pre' with
  | nil =>
    simp only [stepS, Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    exact h'
  | cons i pre ih =>
    cases i with
    | derived id f =>
      simp only [stepS, Prod.mk.injEq] at h
      obtain ⟨q, h1⟩ := ih (Prod.ext rfl h.2) h'
      exact ⟨_, by simp only [List.cons_append, stepS, h1]; rfl⟩
    | pre f seen | effect f seen | later id f =>
      simp only [stepS] at h
      split at h
      · simp at h
      · rename_i h0
        simp only [Prod.mk.injEq] at h
        obtain ⟨q, h1⟩ := ih (Prod.ext rfl h.2) h'
        exact ⟨_, by simp only [List.cons_append, stepS, h0, h1]; rfl⟩

/-- A later run of an `$effect.pre` that throws. -/
theorem rerun_pre {S : List (B V)} {pre pre' post : List (Item V X)} {ds : List (D V X)} {s s1 s2 s3 : St V X} {e : Ex V X} {l : Seen V} {x : X}
    (h : stepS env .render S pre ds s = (pre', s1, none)) (hr : Reruns env (scopeOf S pre ds) (some l) s1 s2)
    (h' : Throws env (scopeOf S pre ds) e s2 s3 x) (ks : List (Inst V X)) :
    Fails cfg env .render (.up x) ⟨.comp (pre ++ .pre e l :: post) ks, ds, S, s⟩ (s3.emit (.threw .pre x S)) := by
  obtain ⟨q, h1⟩ := stepS_split (post := .pre e l :: post) h
    ⟨_, by simp only [stepS, ite_true, visit, h'.react hr]; rfl⟩
  exact ⟨_, by simp only [stepN, reduceCtorEq, ite_false, h1]; rfl⟩

/-- A run of an `$effect`, the first or a later one, that throws. -/
theorem effect_fails {S : List (B V)} {pre pre' post : List (Item V X)} {ds : List (D V X)} {s s0 s1 s2 s3 : St V X} {e : Ex V X}
    {l : Option (Seen V)} {x : X} {ks ks' : List (Inst V X)}
    (h0 : stepL cfg env .effects ks (scopeOf S (pre ++ .effect e l :: post) ds) S s = (ks', s0, none))
    (h : stepS env .effects S pre ds s0 = (pre', s1, none)) (hr : Reruns env (scopeOf S pre ds) l s1 s2)
    (h' : Throws env (scopeOf S pre ds) e s2 s3 x) :
    Fails cfg env .effects (.up x) ⟨.comp (pre ++ .effect e l :: post) ks, ds, S, s⟩ (s3.emit (.threw .effect x S)) := by
  obtain ⟨q, h1⟩ := stepS_split (post := .effect e l :: post) h
    ⟨_, by simp only [stepS, ite_true, visit, h'.react hr]; rfl⟩
  exact ⟨_, by simp only [stepN, ite_true, h0, h1]; rfl⟩

/-! ## A visit that ends with any exception, also one thrown to the check -/

theorem visit_text {ds : List (D V X)} {e : Ex V X} {l : Seen V} {s s1 : St V X} {S : List (B V)} {q : Exn X}
    (h : react env .text ds S e (some l) s = (s1, .error q)) (id : Nat) (v : V) : Fails cfg env .render q ⟨.text id e l v, ds, S, s⟩ s1 :=
  ⟨_, by simp only [stepN, ite_true, h]; rfl⟩

theorem visit_block {ds : List (D V X)} {e : Ex V X} {l : Seen V} {s s1 : St V X} {S : List (B V)} {q : Exn X}
    (h : react env .block ds S e (some l) s = (s1, .error q)) (c : Bool) (a b : List (Cm V X)) (ev : Option X) (ks : List (Inst V X)) :
    Fails cfg env .render q ⟨.ife e l c a b ev ks, ds, S, s⟩ s1 :=
  ⟨_, by simp only [stepN, ite_true, h]; rfl⟩

theorem visit_pre {S : List (B V)} {pre pre' post : List (Item V X)} {ds : List (D V X)} {s s1 s2 : St V X} {e : Ex V X} {l : Seen V} {q : Exn X}
    (h : stepS env .render S pre ds s = (pre', s1, none)) (h' : react env .pre (scopeOf S pre ds) S e (some l) s1 = (s2, .error q))
    (ks : List (Inst V X)) : Fails cfg env .render q ⟨.comp (pre ++ .pre e l :: post) ks, ds, S, s⟩ s2 := by
  obtain ⟨q, h1⟩ := stepS_split (post := .pre e l :: post) h ⟨_, by simp only [stepS, ite_true, visit, h']; rfl⟩
  exact ⟨_, by simp only [stepN, reduceCtorEq, ite_false, h1]; rfl⟩

theorem visit_effect {S : List (B V)} {pre pre' post : List (Item V X)} {ds : List (D V X)} {s s0 s1 s2 : St V X} {e : Ex V X} {l : Seen V}
    {q : Exn X} {ks ks' : List (Inst V X)}
    (h0 : stepL cfg env .effects ks (scopeOf S (pre ++ .effect e (some l) :: post) ds) S s = (ks', s0, none))
    (h : stepS env .effects S pre ds s0 = (pre', s1, none)) (h' : react env .effect (scopeOf S pre ds) S e (some l) s1 = (s2, .error q)) :
    Fails cfg env .effects q ⟨.comp (pre ++ .effect e (some l) :: post) ks, ds, S, s⟩ s2 := by
  obtain ⟨q, h1⟩ := stepS_split (post := .effect e (some l) :: post) h ⟨_, by simp only [stepS, ite_true, visit, h']; rfl⟩
  exact ⟨_, by simp only [stepN, ite_true, h0, h1]; rfl⟩

theorem chk_append {t : Touch V X} {l0 r : Seen V} {s s0 : St V X} (h : chk t l0 s = (s0, .ok false)) : chk t (l0 ++ r) s = chk t r s0 := by
  induction l0 generalizing s with
  | nil => simp only [chk, Prod.mk.injEq] at h; rw [h.1]; rfl
  | cons p l0 ih =>
    obtain ⟨g, v⟩ := p
    cases g with
    | src i => exact ih h
    | der n =>
      simp only [chk] at h
      simp only [List.cons_append, chk]
      rcases hr : t n s with ⟨s1, r1⟩
      rw [hr] at h
      rcases r1 with q | w | w
      · simp at h
      · simp at h
      · dsimp only at h ⊢
        by_cases hv : v = some w
        · simp only [hv, ite_true] at h ⊢; exact ih h
        · simp [hv] at h

/-! ## Code outside the rendering process -/

theorem handler_fails {ds : List (D V X)} {e : Ex V X} {s s1 : St V X} {x : X} (h : Throws env ds e s s1 x) (id : Nat) (t : String)
    (ks : List (Inst V X)) (S : List (B V)) :
    Fails cfg env (.code (.node id)) (.out x) ⟨.elem id t (some e) ks, ds, S, s⟩ s1 := by
  obtain ⟨seen, h⟩ := h
  exact ⟨_, by simp only [stepN, handlerAt, codeAt, ite_true, h]; rfl⟩

theorem timer_fails {S : List (B V)} {pre pre' post : List (Item V X)} {ds : List (D V X)} {s s1 s2 : St V X} {e : Ex V X} {id : Nat} {x : X}
    (h : stepS env (.code (.timer id)) S pre ds s = (pre', s1, none)) (h' : Throws env (scopeOf S pre ds) e s1 s2 x) (ks : List (Inst V X)) :
    Fails cfg env (.code (.timer id)) (.out x) ⟨.comp (pre ++ .later id e :: post) ks, ds, S, s⟩ s2 := by
  obtain ⟨seen, h'⟩ := h'
  obtain ⟨q, h1⟩ := stepS_split (post := .later id e :: post) h ⟨_, by simp only [stepS, codeAt, ite_true, h']; rfl⟩
  exact ⟨_, by simp only [stepN, reduceCtorEq, ite_false, h1]; rfl⟩

/-! ## Deriveds and the boundaries around their owners -/

variable (env)

/-- The exception goes, if to a boundary whose place is fixed, to the first able one around the owner of a derived of `ds`. -/
def Owned (ds : List (D V X)) (e : Option (Exn X)) : Prop :=
  (∀ x, e ≠ some (.out x)) ∧
  ∀ n x, e = some (.to n x) → ∃ d ∈ ds, d.ran = true ∧ ∃ b, firstAble env d.stk = some (b, n)

variable {env}

omit [Vals V] in
theorem Owned.cons {ds : List (D V X)} {e : Option (Exn X)} (d : D V X) (h : Owned env ds e) : Owned env (d :: ds) e :=
  ⟨h.1, fun n x hn => let ⟨c, hc, h'⟩ := h.2 n x hn; ⟨c, List.mem_cons_of_mem _ hc, h'⟩⟩

omit [Vals V] in
theorem Owned.none {ds : List (D V X)} : Owned env ds (none : Option (Exn X)) := ⟨by simp, by simp⟩

omit [Vals V] in
theorem Owned.up {ds : List (D V X)} {x : X} : Owned env ds (some (.up x)) := ⟨by simp, by simp⟩

omit [Vals V] in
theorem runEx_owned {ds : List (D V X)} {rd : Sig → St V X → St V X × Except (Exn X) V} (h : ∀ g s, Owned env ds (exn (rd g s).2)) (e : Ex V X)
    (s : St V X) : Owned env ds (exn (runEx rd e s).2.2) := by
  induction e generalizing s with
  | ret v => exact .none
  | throw x => exact .up
  | read g k ih =>
    have h1 := h g s
    simp only [runEx]
    rcases hr : rd g s with ⟨s1, r⟩
    rw [hr] at h1
    cases r with
    | error e => exact h1
    | ok v => exact ih v s1

omit [Vals V] in
theorem readSig_owned {ds : List (D V X)} {t : Touch V X} (h : ∀ n s, Owned env ds (exn (t n s).2)) (g : Sig) (s : St V X) :
    Owned env ds (exn (readSig env t g s).2) := by
  cases g with
  | src i => exact .none
  | der n =>
    have h1 := h n s
    simp only [readSig]
    rcases hr : t n s with ⟨s1, r⟩
    rw [hr] at h1
    rcases r with e | r
    · exact h1
    · cases r with
      | ok v => exact .none
      | error x => exact .up

omit [Vals V] in
theorem evalD_owned {ds : List (D V X)} {rd : Sig → St V X → St V X × Except (Exn X) V} (h : ∀ g s, Owned env ds (exn (rd g s).2)) (d : D V X)
    (s : St V X) : Owned env (d :: ds) (exn (evalD env rd d s).2) := by
  have h1 := runEx_owned h d.body s
  unfold evalD
  rcases hr : runEx rd d.body s with ⟨s1, seen, r⟩
  rw [hr] at h1
  match r, h1 with
  | .ok v, h1 => exact .none
  | .error (.to n x), h1 => exact h1.cons d
  | .error (.out x), h1 => exact h1.cons d
  | .error (.up x), h1 =>
    dsimp only
    split
    · rename_i hd
      split
      · rename_i b n hf
        refine ⟨by simp [exn], fun m y hm => ⟨d, List.mem_cons_self .., hd, b, ?_⟩⟩
        simp only [exn, Option.some.injEq, Exn.to.injEq] at hm
        rw [← hm.1]; exact hf
      · exact .up
    · exact .up

theorem chk_owned {ds : List (D V X)} {t : Touch V X} (h : ∀ n s, Owned env ds (exn (t n s).2)) (l : Seen V) (s : St V X) :
    Owned env ds (exn (chk t l s).2) := by
  induction l generalizing s with
  | nil => exact .none
  | cons p l ih =>
    obtain ⟨g, v⟩ := p
    cases g with
    | src i => exact ih s
    | der n =>
      have h1 := h n s
      simp only [chk]
      rcases hr : t n s with ⟨s1, r⟩
      rw [hr] at h1
      rcases r with e | r
      · exact h1
      · cases r with
        | error x => exact .none
        | ok w =>
          dsimp only
          split
          · exact ih s1
          · exact .none

theorem dirty_owned {ds : List (D V X)} {t : Touch V X} (h : ∀ n s, Owned env ds (exn (t n s).2)) (l : Seen V) (s : St V X) :
    Owned env ds (exn (dirty env t l s).2) := by
  unfold dirty
  split
  · exact .none
  · exact chk_owned h l s

theorem touch_owned (ds : List (D V X)) (n : Nat) (s : St V X) : Owned env ds (exn (touch env ds n s).2) := by
  induction ds generalizing n s with
  | nil => exact .none
  | cons d ds ih =>
    cases n with
    | succ n => exact (ih n s).cons d
    | zero =>
      simp only [touch]
      split
      · exact evalD_owned (readSig_owned ih) d s
      · rename_i m _
        have h1 := dirty_owned ih m.seen s
        rcases hr : dirty env (touch env ds) m.seen s with ⟨s1, r⟩
        rw [hr] at h1
        rcases r with e | b
        · exact h1.cons d
        · cases b with
          | false => exact .none
          | true => exact evalD_owned (readSig_owned ih) d s1

/-- The check of a reaction throws: the exception goes to the first able boundary around the owner of a derived in scope, or it
    is one that no boundary catches. -/
theorem react_owner {ds : List (D V X)} {l : Seen V} {s s1 : St V X} {e' : Exn X} (h : dirty env (touch env ds) l s = (s1, .error e'))
    (k : Kind) (S : List (B V)) (e : Ex V X) :
    react env k ds S e (some l) s = (s1, .error (.out e'.val)) ∨
      ∃ d ∈ ds, d.ran = true ∧ ∃ b n, firstAble env d.stk = some (b, n) ∧ react env k ds S e (some l) s = (s1, .error (.to n e'.val)) := by
  have h1 := dirty_owned (touch_owned (env := env) ds) l s
  rw [h] at h1
  match e' with
  | .up x => exact .inl (by simp only [react, h, Exn.val])
  | .out x => exact absurd rfl (h1.1 x)
  | .to n x =>
    obtain ⟨d, hd, hr, b, hb⟩ := h1.2 n x rfl
    exact .inr ⟨d, hd, hr, b, n, hb, by simp only [react, h, Exn.val]⟩

/-! ## What an operation records -/

/-- The events of an operation fit its outcome. -/
theorem step_ends (n : Nat) (p : Page V X) (o : Op V) (h : p.over = false) :
    ∃ L out, (p.step cfg n o).st.log = p.st.log ++ L ∧ (p.step cfg n o).outs = out :: p.outs ∧ Ends (p.step cfg n o).env L out := by
  unfold Page.step
  simp only [h, Bool.false_eq_true, ite_false]
  cases o with
  | set env =>
    obtain ⟨L, h1, h2⟩ := settle_fits cfg env n p.kids p.st
    exact ⟨L, _, h1, rfl, h2⟩
  | code c =>
    have h1 := stepL_fits (O := True) trivial cfg p.env (.code c) p.kids [] [] p.st .nil
    obtain ⟨_, _, _, _, h2⟩ := stepL_outer cfg p.env c p.kids [] [] p.st
    dsimp only
    rcases hr : stepL cfg p.env (.code c) p.kids [] [] p.st with ⟨k, s, r⟩
    rw [hr] at h1 h2
    cases r with
    | some e =>
      match e, h1, h2 with
      | .up x, _, h2 => exact absurd rfl (h2 x)
      | .to n x, h1, _ =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h6⟩ := h1
        have := h6.length_le
        simp at this
      | .out x, h1, _ =>
        obtain ⟨L, h3, _, h4⟩ := h1
        exact ⟨L, _, h3, rfl, .closed h4 (by simp)⟩
    | none =>
      obtain ⟨L, h3, h4⟩ := h1
      obtain ⟨M, h5, h6⟩ := settle_fits cfg p.env n k s
      exact ⟨L ++ M, _, by dsimp only at h3 ⊢; rw [h5, h3, List.append_assoc], rfl, h6.pre h4⟩

end SvelteRender.Pkg16SpecialElements11
