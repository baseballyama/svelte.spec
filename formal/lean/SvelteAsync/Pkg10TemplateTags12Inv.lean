/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: the invariant of the machine of asynchronous declaration tags.

  * `Path c as p`: `as` are the actions of an evaluation of the code `c` from its start, which is now at `p`. It is defined
    by the code alone, for any values of what it reads;
  * `proj o log`: what the evaluation `o` has done, from the log;
  * `InstOk`, `DerOk`, `Inv`: the invariant; `reach_inv`: it holds after any events in any order.
-/
import SvelteAsync.Pkg10TemplateTags12

namespace SvelteAsync.Pkg10TemplateTags12

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {V : Type} [DecidableEq V]

/-- The evaluation of the code `c`, from its start, has done `as` and is now at the given position. -/
inductive Path (c : Ini V) : List (Act V) → Pos V → Prop
  | nil : Path c [] (.at c)
  | sig {as : List (Act V)} {i : Nat} {k : V → Ini V} (v : V) : Path c as (.at (.sig i k)) → Path c (as ++ [.sig i v]) (.at (k v))
  | var {as : List (Act V)} {x : Nat} {k : V → Ini V} (v : V) : Path c as (.at (.var x k)) → Path c (as ++ [.var x v]) (.at (k v))
  | ctx {as : List (Act V)} {key : Nat} {k : Option V → Ini V} (r : Option V) : Path c as (.at (.ctx key k)) →
      Path c (as ++ [.ctx key r]) (.at (k r))
  | start {as : List (Act V)} {q : V} {k : V → Ini V} : Path c as (.at (.await q k)) → Path c (as ++ [.start q]) (.wait q k)
  | got {as : List (Act V)} {q : V} {k : V → Ini V} (v : V) : Path c as (.wait q k) → Path c (as ++ [.got q v]) (.at (k v))

/-- What a synchronous execution does is right for the state in which it runs. -/
def Holds (S : Nat → V) (B : Nat → Option V) (G : Option (Nat → Option V)) : Act V → Prop
  | .begin => False
  | .sig i v => S i = v
  | .var x v => B x = some v
  | .ctx key r => ∃ m, G = some m ∧ r = m key
  | .start _ => True
  | .got _ _ => False

/-- The position at the end of a synchronous execution. It fails only at the read of a binding that is not initialized, or at
    a `getContext` without a component context. -/
def End.At (c : Ini V) (as : List (Act V)) (B : Nat → Option V) (G : Option (Nat → Option V)) : End V → Prop
  | .ret v => Path c as (.at (.ret v))
  | .wait q k => Path c as (.wait q k)
  | .fail e => (e = .tdz ∧ ∃ y k, Path c as (.at (.var y k)) ∧ B y = none) ∨ (e = .outside ∧ G = none)

theorem exec_spec (S : Nat → V) (B : Nat → Option V) (G : Option (Nat → Option V)) (c : Ini V) : ∀ (c' : Ini V)
    (as : List (Act V)), Path c as (.at c') → (∀ a ∈ (exec S B G c').1, Holds S B G a) ∧
      (exec S B G c').2.At c (as ++ (exec S B G c').1) B G
  | .ret v, as, h => ⟨by simp [exec], by simpa [exec, End.At] using h⟩
  | .sig i k, as, h => by
    have ih := exec_spec S B G c (k (S i)) _ (h.sig (S i))
    simp only [exec, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨rfl, ih.1⟩, by simpa using ih.2⟩
  | .var x k, as, h => by
    simp only [exec]
    split
    · next hv => exact ⟨by simp, .inl ⟨rfl, x, k, by simpa using h, hv⟩⟩
    · next v hv =>
      have ih := exec_spec S B G c (k v) _ (h.var v)
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨hv, ih.1⟩, by simpa using ih.2⟩
  | .ctx key k, as, h => by
    cases G with
    | none => exact ⟨by simp [exec], .inr ⟨rfl, rfl⟩⟩
    | some m =>
      simp only [exec]
      have ih := exec_spec S B (some m) c (k (m key)) _ (h.ctx (m key))
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨⟨m, rfl, rfl⟩, ih.1⟩, by simpa using ih.2⟩
  | .await q k, as, h => ⟨by simp [exec, Holds], by simpa [exec, End.At] using h.start⟩

theorem Path.no_begin {c : Ini V} {as : List (Act V)} {p : Pos V} (h : Path c as p) : .begin ∉ as := by
  induction h <;> simp_all

/-- What the evaluation `o` has done. -/
def proj (o : Who) (l : List (Who × Act V)) : List (Act V) := (l.filter fun e => e.1 = o).map (·.2)

theorem proj_append (o : Who) (l m : List (Who × Act V)) : proj o (l ++ m) = proj o l ++ proj o m := by simp [proj]

theorem proj_acts (w : W V) (o o' : Who) (as : List (Act V)) :
    proj o' (w.acts o as).log = proj o' w.log ++ if o = o' then as else [] := by
  show proj o' (w.log ++ as.map (o, ·)) = _
  rw [proj_append]
  congr 1
  split
  · next h => subst h; simp [proj, List.filter_map, Function.comp_def]
  · next h => simp [proj, List.filter_map, Function.comp_def, h]

/-- Every `getContext` of the evaluation gave the context of the component. -/
def CtxOk (m : Nat → Option V) (as : List (Act V)) : Prop := ∀ key r, .ctx key r ∈ as → r = m key

theorem CtxOk.append {m : Nat → Option V} {as bs : List (Act V)} (h : CtxOk m as) (k : CtxOk m bs) : CtxOk m (as ++ bs) :=
  fun key r hr => (List.mem_append.1 hr).elim (h key r) (k key r)

theorem CtxOk.holds {S : Nat → V} {B : Nat → Option V} {m : Nat → Option V} {as : List (Act V)}
    (h : ∀ a ∈ as, Holds S B (some m) a) : CtxOk m as := fun key r hr => by
  obtain ⟨m', e, h⟩ := h _ hr
  cases e; exact h

/-- A binding: that of a declarator without a rune is the value of the only evaluation of its initializer, and that of a
    `$derived` declarator is the derived that it created. The document shows its value. -/
def BindOk (w : W V) (i : Nat) (I : Inst V) (x : Nat) : Decl V → Bnd V → Prop
  | .plain c, .val v => I.dom[x]? = some v ∧
      ∃ as, proj (.ini i x) w.log = .begin :: as ∧ Path c as (.at (.ret v)) ∧ CtxOk I.map as
  | .derived c, .der j => proj (.ini i x) w.log = [] ∧ ∃ D v, w.ders j = some D ∧ D.own = i ∧ D.inst = i ∧ (D.code = c ∧ D.idx = x) ∧
      D.val = some v ∧
      I.dom[x]? = some v
  | _, _ => False

/-- The code of a declarator. -/
def Decl.code : Decl V → Ini V
  | .plain c => c
  | .derived c => c

/-- An evaluation of the code `c` of the declarator number `x`, with the actions `as`, comes to the read of the binding of
    this declarator or of a later one. -/
def Forward (c : Ini V) (x : Nat) (as : List (Act V)) : Prop := ∃ y k, Path c as (.at (.var y k)) ∧ x ≤ y

/-- What an instance is doing. -/
def CurOk (w : W V) (i : Nat) (I : Inst V) : Cur V → Prop
  | .wait q k saved => saved = some i ∧ ∃ c as, I.decls[I.binds.length]? = some (.plain c) ∧
      proj (.ini i I.binds.length) w.log = .begin :: as ∧ Path c as (.wait q k) ∧ CtxOk I.map as
  | .waitD j saved => saved = some i ∧ proj (.ini i I.binds.length) w.log = [] ∧
      ∃ c D, I.decls[I.binds.length]? = some (.derived c) ∧ w.ders j = some D ∧ D.own = i ∧ D.inst = i ∧
        (D.code = c ∧ D.idx = I.binds.length)
  | .fin => I.binds.length = I.decls.length ∧ proj (.ini i I.binds.length) w.log = []
  | .stop => I.alive = false ∧ proj (.ini i I.binds.length) w.log = []
  | .fail e => e = .tdz ∧ (∃ d as, I.decls[I.binds.length]? = some d ∧ Forward d.code I.binds.length as) ∧
      (proj (.ini i I.binds.length) w.log = [] ∨ ∃ as, proj (.ini i I.binds.length) w.log = .begin :: as ∧
      .begin ∉ as ∧ CtxOk I.map as)

/-- The invariant of the instance `i`; with `busy`, its declarators are being evaluated. -/
structure InstOk (busy : Bool) (w : W V) (i : Nat) (I : Inst V) : Prop where
  dom : I.dom.length = I.binds.length
  binds : ∀ x b, I.binds[x]? = some b → ∃ d, I.decls[x]? = some d ∧ BindOk w i I x d b
  cur : busy = false → CurOk w i I I.cur
  idle : busy = true → proj (.ini i I.binds.length) w.log = []
  later : ∀ x, I.binds.length < x → proj (.ini i x) w.log = []

/-- What a derived has read is what is there now. -/
def Current (w : W V) (i : Nat) : Act V → Prop
  | .begin => False
  | .sig s v => w.src s = v
  | .var x v => w.bindVal i x = some v
  | .ctx _ _ => True
  | .start _ => True
  | .got q v => w.tbl q = some v

/-- The latest evaluation of a derived. -/
def StageOk (D : Der V) : Stage V → Prop
  | .ready => D.acts = []
  | .wait q k => Path D.code D.acts (.wait q k)
  | .done v => Path D.code D.acts (.at (.ret v)) ∧ D.val = some v
  | .fail e => e = .tdz ∧ Forward D.code D.idx D.acts

/-- The invariant of a derived: its effect and its scope are those of the instance that created it; its latest evaluation is
    a run of its code, for the values that everything that it has read has now. -/
structure DerOk (w : W V) (D : Der V) : Prop where
  own : D.own = D.inst
  inst : ∃ I, w.insts D.inst = some I ∧ CtxOk I.map D.acts ∧ D.idx ≤ I.binds.length
  stage : StageOk D D.stage
  now : ∀ a ∈ D.acts, Current w D.inst a

/-- The invariant of the machine, where the declarators of the instance `b` are being evaluated. -/
structure Inv (b : Option Nat) (w : W V) : Prop where
  insts : ∀ i I, w.insts i = some I → InstOk (decide (b = some i)) w i I
  ders : ∀ j D, w.ders j = some D → DerOk w D
  ni : ∀ i, w.ni ≤ i → w.insts i = none
  nd : ∀ j, w.nd ≤ j → w.ders j = none
  none : ∀ i, w.insts i = none → ∀ x, proj (.ini i x) w.log = []

/-! ## Changes that keep the invariant -/

/-- The deriveds of `w` are those of `w'`, up to their latest evaluations. -/
def SameD (w w' : W V) : Prop := ∀ j D, w.ders j = some D → ∃ D', w'.ders j = some D' ∧ D'.own = D.own ∧
  D'.inst = D.inst ∧ (D'.code = D.code ∧ D'.idx = D.idx) ∧ D'.val = D.val

theorem tr2 {A B : Type} {a b c : A} {x y z : B} (h : a = b ∧ x = y) (k : b = c ∧ y = z) : a = c ∧ x = z :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem BindOk.mono {w w' : W V} {i : Nat} {I : Inst V} {x : Nat} {d : Decl V} {b : Bnd V} (h : BindOk w i I x d b)
    (hl : proj (.ini i x) w'.log = proj (.ini i x) w.log) (hd : SameD w w') : BindOk w' i I x d b := by
  cases d <;> cases b
  · obtain ⟨h0, as, h1, h2, h3⟩ := h; exact ⟨h0, as, hl.trans h1, h2, h3⟩
  · exact h
  · exact h
  · obtain ⟨h0, D, v, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨D', k1, k2, k3, k4, k5⟩ := hd _ _ h1
    exact ⟨hl.trans h0, D', v, k1, k2.trans h2, k3.trans h3, tr2 k4 h4, k5.trans h5, h6⟩

theorem CurOk.mono {w w' : W V} {i : Nat} {I : Inst V} {c : Cur V} (h : CurOk w i I c)
    (hl : proj (.ini i I.binds.length) w'.log = proj (.ini i I.binds.length) w.log) (hd : SameD w w') : CurOk w' i I c := by
  cases c with
  | wait q k s => unfold CurOk at h ⊢; rw [hl]; exact h
  | waitD j s =>
    unfold CurOk at h ⊢
    obtain ⟨h1, h2, c, D, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨D', k1, k2, k3, k4, k5⟩ := hd _ _ h4
    exact ⟨h1, hl.trans h2, c, D', h3, k1, k2.trans h5, k3.trans h6, tr2 k4 h7⟩
  | fin => unfold CurOk at h ⊢; rw [hl]; exact h
  | stop => unfold CurOk at h ⊢; rw [hl]; exact h
  | fail e => unfold CurOk at h ⊢; rw [hl]; exact h

theorem InstOk.mono {b : Bool} {w w' : W V} {i : Nat} {I : Inst V} (h : InstOk b w i I)
    (hl : ∀ x, proj (.ini i x) w'.log = proj (.ini i x) w.log) (hd : SameD w w') : InstOk b w' i I where
  dom := h.dom
  binds x b hb := by
    obtain ⟨d, h1, h2⟩ := h.binds x b hb
    exact ⟨d, h1, h2.mono (hl x) hd⟩
  cur hb := (h.cur hb).mono (hl _) hd
  idle hb := (hl _).trans (h.idle hb)
  later x hx := (hl x).trans (h.later x hx)

theorem DerOk.mono {w w' : W V} {D : Der V} (h : DerOk w D)
    (hi : ∀ I, w.insts D.inst = some I → ∃ I', w'.insts D.inst = some I' ∧ I'.map = I.map ∧
      I.binds.length ≤ I'.binds.length)
    (hn : ∀ a ∈ D.acts, Current w D.inst a → Current w' D.inst a) : DerOk w' D where
  own := h.own
  inst := by
    obtain ⟨I, h1, h2, h3⟩ := h.inst
    obtain ⟨I', k1, k2, k3⟩ := hi I h1
    exact ⟨I', k1, by rw [k2]; exact h2, Nat.le_trans h3 k3⟩
  stage := h.stage
  now a ha := hn a ha (h.now a ha)

theorem SameD.refl (w : W V) : SameD w w := fun _ D h => ⟨D, h, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

theorem inv_enter {b : Option Nat} {w : W V} (h : Inv b w) (a : Option Nat) : Inv b (w.enter a) :=
  ⟨fun i I hi => (h.insts i I hi).mono (fun _ => rfl) (.refl w), fun j D hj =>
    (h.ders j D hj).mono (fun I hI => ⟨I, hI, rfl, Nat.le_refl _⟩) (fun a _ hc => by cases a <;> exact hc), h.ni, h.nd, h.none⟩

theorem upd_get {w : W V} {i i' : Nat} {f : Inst V → Inst V} :
    (w.upd i f).insts i' = if i' = i then (w.insts i').map f else w.insts i' := rfl

/-- What a binding has as value. -/
def Shows (w : W V) (u : V) : Bnd V → Prop
  | .val v => v = u
  | .der j => ∃ D, w.ders j = some D ∧ D.val = some u

theorem bindVal_iff {w : W V} {i x : Nat} {u : V} : w.bindVal i x = some u ↔
    ∃ I b, w.insts i = some I ∧ I.binds[x]? = some b ∧ Shows w u b := by
  unfold W.bindVal
  cases hI : w.insts i with
  | none => simp
  | some I =>
    simp only [Option.bind_some, Option.some.injEq]
    cases hb : I.binds[x]? with
    | none => simp [hb]
    | some b =>
      cases b with
      | val v => simp [hb, Shows]
      | der j => cases hj : w.ders j <;> simp [hb, Shows, hj]

/-- A binding without a value is that of the declarator that is being evaluated, or of a later one. -/
theorem bindVal_none {b : Option Nat} {w : W V} (h : Inv b w) {i x : Nat} {I : Inst V} (hI : w.insts i = some I)
    (hn : w.bindVal i x = none) : I.binds.length ≤ x := by
  refine Nat.le_of_not_lt fun q => ?_
  have e := List.getElem?_eq_getElem q
  generalize I.binds[x] = b' at e
  have : ∃ u, w.bindVal i x = some u := by
    obtain ⟨d, _, h2⟩ := (h.insts i I hI).binds x b' e
    cases b' with
    | val v => exact ⟨v, bindVal_iff.2 ⟨I, _, hI, e, rfl⟩⟩
    | der j =>
      cases d with
      | plain c => exact h2.elim
      | derived c =>
        obtain ⟨_, D, v, k1, _, _, _, k5, _⟩ := h2
        exact ⟨v, bindVal_iff.2 ⟨I, _, hI, e, D, k1, k5⟩⟩
  obtain ⟨u, hu⟩ := this
  rw [hn] at hu; cases hu

/-- A binding keeps its value if the instance keeps the binding and the derived its value. -/
theorem bindVal_mono {w w' : W V} {i x : Nat} {u : V} (h : w.bindVal i x = some u)
    (hi : ∀ I b, w.insts i = some I → I.binds[x]? = some b → ∃ I', w'.insts i = some I' ∧ I'.binds[x]? = some b)
    (hd : ∀ j D, w.ders j = some D → D.val = some u → ∃ D', w'.ders j = some D' ∧ D'.val = some u) :
    w'.bindVal i x = some u := by
  obtain ⟨I, b, h1, h2, h3⟩ := bindVal_iff.1 h
  obtain ⟨I', k1, k2⟩ := hi I b h1 h2
  refine bindVal_iff.2 ⟨I', b, k1, k2, ?_⟩
  cases b with
  | val v => exact h3
  | der j => obtain ⟨D, m1, m2⟩ := h3; exact hd j D m1 m2

theorem bindVal_bindNext {w : W V} {i i' x : Nat} {b : Bnd V} {v u : V} (h : w.bindVal i' x = some u) :
    (w.bindNext i b v).bindVal i' x = some u := by
  unfold W.bindVal at h ⊢
  unfold W.bindNext
  rw [upd_get]
  by_cases hi : i' = i
  · subst hi
    rw [ite_eq_left rfl]
    cases hI : w.insts i' with
    | none => rw [hI] at h; cases h
    | some I =>
      rw [hI] at h
      simp only [Option.map_some, Option.bind_some] at h ⊢
      have : ∃ b', I.binds[x]? = some b' := by
        cases e : I.binds[x]? with
        | none => rw [e] at h; cases h
        | some b' => exact ⟨b', rfl⟩
      obtain ⟨b', e⟩ := this
      rw [List.getElem?_append_left (by
        rcases Nat.lt_or_ge x I.binds.length with q | q
        · exact q
        · rw [List.getElem?_eq_none q] at e; cases e)]
      exact h
  · rw [ite_eq_right hi]; exact h

/-- The end of the evaluation of a declarator without a rune, with its actions `as` (after `pre`, which the log has) and
    its value, or of a declarator with `$derived`: the next binding is initialized. -/
theorem inv_bindNext {w : W V} {i : Nat} {I : Inst V} {b : Bnd V} {v : V} {o : Who} {as : List (Act V)} {bb : Option Nat}
    (h : Inv bb w) (hb : ∀ i', i' ≠ i → decide (some i = some i') = decide (bb = some i')) (hI : w.insts i = some I)
    (ho : ∀ i' x, o = .ini i' x → i' = i ∧ x = I.binds.length)
    (hd : ∃ d, I.decls[I.binds.length]? = some d ∧
      BindOk (w.acts o as) i { I with binds := I.binds ++ [b], dom := I.dom ++ [v] } I.binds.length d b) :
    Inv (some i) ((w.acts o as).bindNext i b v) := by
  have hlog : ∀ i' x, (i' ≠ i ∨ x ≠ I.binds.length) → proj (.ini i' x) (w.acts o as).log = proj (.ini i' x) w.log := by
    intro i' x hne
    rw [proj_acts]
    split
    · next e => obtain ⟨h1, h2⟩ := ho i' x e; exact (hne.elim (absurd h1) (absurd h2))
    · exact List.append_nil _
  have ok := h.insts i I hI
  refine ⟨fun i' I' hi' => ?_, fun j D hj => ?_, fun i' hi' => ?_, h.nd, fun i' hi' x => ?_⟩
  · simp only [W.bindNext, upd_get, W.acts] at hi'
    split at hi'
    · next e =>
      subst e
      rw [hI] at hi'
      cases hi'
      refine ⟨by simp [ok.dom], fun x b' hx => ?_, fun q => by simp at q, fun _ => ?_, fun x hx => ?_⟩
      · rcases Nat.lt_trichotomy x I.binds.length with q | q | q
        · simp only [List.getElem?_append_left q] at hx
          obtain ⟨d, h1, h2⟩ := ok.binds x b' hx
          refine ⟨d, h1, ?_⟩
          have h2 := h2.mono (w' := (w.acts o as).bindNext i' b v) (hlog i' x (.inr (by omega))) (.refl w)
          have hdom : (I.dom ++ [v])[x]? = I.dom[x]? := List.getElem?_append_left (by rw [ok.dom]; exact q)
          cases d <;> cases b'
          · obtain ⟨m0, m⟩ := h2; exact ⟨hdom.trans m0, m⟩
          · exact h2
          · exact h2
          · obtain ⟨m0, D, u, m1, m2, m3, m4, m5, m6⟩ := h2; exact ⟨m0, D, u, m1, m2, m3, m4, m5, hdom.trans m6⟩
        · subst q
          simp only [List.getElem?_concat_length, Option.some.injEq] at hx
          subst hx; exact hd
        · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)] at hx; cases hx
      · simp only [List.length_append, List.length_singleton]
        exact (hlog i' _ (.inr (by omega))).trans (ok.later _ (by omega))
      · simp only [List.length_append, List.length_singleton] at hx
        exact (hlog i' _ (.inr (by omega))).trans (ok.later _ (by omega))
    · next e =>
      rw [hb i' e]
      exact (h.insts i' I' hi').mono (fun x => hlog i' x (.inl e)) (.refl w)
  · refine (h.ders j D hj).mono (fun I' hI' => ?_) (fun a _ hc => ?_)
    · simp only [W.bindNext, upd_get, W.acts]
      split
      · next e => rw [hI']; exact ⟨_, rfl, rfl, by simp⟩
      · exact ⟨I', hI', rfl, Nat.le_refl _⟩
    · cases a with
      | var x u => exact bindVal_bindNext (w := w.acts o as) hc
      | _ => exact hc
  · simp only [W.bindNext, upd_get, W.acts, h.ni i' hi', Option.map_none, ite_self]
  · simp only [W.bindNext, upd_get, W.acts] at hi'
    split at hi'
    · next e => subst e; rw [hI] at hi'; cases hi'
    · next e => exact (hlog i' x (.inl e)).trans (h.none i' hi' x)

/-- The evaluation of the declarators of `i` stops: it suspends, throws, or has ended. -/
theorem inv_stop {w : W V} {i : Nat} {I : Inst V} {o : Who} {as : List (Act V)} {cur : Cur V} {bb : Option Nat}
    (h : Inv bb w) (hb : ∀ i', i' ≠ i → decide (bb = some i') = false) (hI : w.insts i = some I)
    (ho : ∀ i' x, o = .ini i' x → i' = i ∧ x = I.binds.length)
    (hc : CurOk (w.acts o as) i I cur) : Inv none ((w.acts o as).upd i ({ · with cur := cur })) := by
  have hlog : ∀ i' x, (i' ≠ i ∨ x ≠ I.binds.length) → proj (.ini i' x) (w.acts o as).log = proj (.ini i' x) w.log := by
    intro i' x hne
    rw [proj_acts]
    split
    · next e => obtain ⟨h1, h2⟩ := ho i' x e; exact (hne.elim (absurd h1) (absurd h2))
    · exact List.append_nil _
  have ok := h.insts i I hI
  refine ⟨fun i' I' hi' => ?_, fun j D hj => ?_, fun i' hi' => ?_, h.nd, fun i' hi' x => ?_⟩
  · simp only [upd_get, W.acts] at hi'
    split at hi'
    · next e =>
      subst e
      rw [hI] at hi'
      cases hi'
      refine ⟨ok.dom, fun x b' hx => ?_, fun _ => ?_, fun q => by simp at q, fun x hx => ?_⟩
      · obtain ⟨d, h1, h2⟩ := ok.binds x b' hx
        have q : x < I.binds.length := by
          rcases Nat.lt_or_ge x I.binds.length with q | q
          · exact q
          · rw [List.getElem?_eq_none q] at hx; cases hx
        have h2 := h2.mono (w' := (w.acts o as).upd i' ({ · with cur := cur })) (hlog i' x (.inr (by omega))) (.refl w)
        refine ⟨d, h1, ?_⟩
        cases d <;> cases b' <;> exact h2
      · cases cur <;> exact hc
      · exact (hlog i' x (.inr (by simp only at hx; omega))).trans (ok.later x hx)
    · next e =>
      have k := h.insts i' I' hi'
      rw [hb i' e] at k
      simp only [reduceCtorEq, decide_false]
      exact k.mono (fun x => hlog i' x (.inl e)) (.refl w)
  · refine (h.ders j D hj).mono (fun I' hI' => ?_) (fun a _ hc => ?_)
    · simp only [upd_get, W.acts]
      split
      · next e => rw [hI']; exact ⟨_, rfl, rfl, by simp⟩
      · exact ⟨I', hI', rfl, Nat.le_refl _⟩
    · cases a with
      | var x u =>
        show ((w.acts o as).upd i ({ · with cur := cur })).bindVal D.inst x = some u
        have hc : w.bindVal D.inst x = some u := hc
        refine bindVal_mono hc (fun I' b' m1 m2 => ?_) (fun j D m1 m2 => ⟨D, m1, m2⟩)
        rw [upd_get]
        split
        · refine ⟨{ I' with cur := cur }, ?_, m2⟩
          rw [show (w.acts o as).insts D.inst = _ from m1]; rfl
        · exact ⟨I', m1, m2⟩
      | _ => exact hc
  · simp only [upd_get, W.acts, h.ni i' hi', Option.map_none, ite_self]
  · simp only [upd_get, W.acts] at hi'
    split at hi'
    · next e => subst e; rw [hI] at hi'; cases hi'
    · next e => exact (hlog i' x (.inl e)).trans (h.none i' hi' x)

/-- A derived is created, or its evaluation goes on, without a new value of a derived that exists. -/
theorem inv_putD {b : Option Nat} {w w' : W V} {j : Nat} {D : Der V} {as : List (Act V)} (h : Inv b w)
    (hs : w'.src = w.src) (ht : w'.tbl = w.tbl) (hi : w'.insts = w.insts) (hn : w'.ni = w.ni)
    (hl : w'.log = (w.acts (.der j) as).log) (hd : ∀ a, w'.ders a = if a = j then some D else w.ders a)
    (hnd : w.nd ≤ w'.nd ∧ j < w'.nd) (hold : ∀ D0, w.ders j = some D0 → D.own = D0.own ∧ D.inst = D0.inst ∧ (D.code = D0.code ∧ D.idx = D0.idx) ∧
      D.val = D0.val) (hD : DerOk w D) : Inv b w' := by
  have hp : ∀ i x, proj (.ini i x) w'.log = proj (.ini i x) w.log := fun i x => by
    rw [hl, proj_acts, ite_eq_right (by simp)]; simp
  have hsd : SameD w w' := fun a D0 h0 => by
    rw [hd a]
    split
    · next e => subst e; exact ⟨D, rfl, hold D0 h0⟩
    · exact ⟨D0, h0, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  have hbv : ∀ i x u, w.bindVal i x = some u → w'.bindVal i x = some u := by
    intro i x u hu
    refine bindVal_mono hu (fun I' b' m1 m2 => ⟨I', by rw [hi]; exact m1, m2⟩) (fun a D0 m1 m2 => ?_)
    obtain ⟨D', k1, _, _, _, k5⟩ := hsd a D0 m1
    exact ⟨D', k1, k5.trans m2⟩
  have hcur : ∀ i a, Current w i a → Current w' i a := by
    intro i a ha
    cases a with
    | var x u => exact hbv i x u ha
    | sig s v => show w'.src s = v; rw [hs]; exact ha
    | got q v => show w'.tbl q = some v; rw [ht]; exact ha
    | _ => exact ha
  refine ⟨fun i I hI => ?_, fun a D' hD' => ?_, fun i hi' => ?_, fun a ha => ?_, fun i hi' x => ?_⟩
  · rw [hi] at hI; exact (h.insts i I hI).mono (hp i) hsd
  · rw [hd a] at hD'
    split at hD'
    · cases hD'; exact hD.mono (fun I hI => ⟨I, by rw [hi]; exact hI, rfl, Nat.le_refl _⟩) (fun a _ => hcur _ a)
    · exact (h.ders a D' hD').mono (fun I hI => ⟨I, by rw [hi]; exact hI, rfl, Nat.le_refl _⟩) (fun a _ => hcur _ a)
  · rw [hi]; rw [hn] at hi'; exact h.ni i hi'
  · rw [hd a, ite_eq_right (by omega)]; exact h.nd a (by omega)
  · rw [hi] at hi'; exact (hp i x).trans (h.none i hi' x)

end

end SvelteAsync.Pkg10TemplateTags12
