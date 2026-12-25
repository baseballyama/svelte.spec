/-
  Annex D.1, package 05-derived-effects-05: what the theorems of `Pkg05DerivedEffects05Destructure.lean` and
  `Pkg05DerivedEffects05Fields.lean` leave open:

  * default values that call functions or read ordinary variables: `source_evaluated`, `elem_evaluated`,
    `prop_evaluated` give the exact completion of every evaluation of a variable;
  * every variable of an array pattern over a one-shot iterator, the rest element and the default values included:
    `iterated_binds`, `tail_value`;
  * null and undefined with an object pattern: `nullish_throws`;
  * an assignment to one variable when others hold assigned values too: `override_siblings`;
  * whole flushes: `flush_settled`, `changed_value_new_version`;
  * the initialization of a derived field: `field_init_is_lazy`.

  Clause references: sec-desugarderiveddestructuring, sec-derived-override, sec-derived-fields, sec-flushbatch,
  sec-initializederiveddeclarator.
-/
import SvelteReactivity.Pkg05DerivedEffects05Fields

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-! ### The exact completion of a variable -/

/-- **Every evaluation of a derived of the desugaring** (sec-desugarderiveddestructuring): derived `k` performs
  Get(`src`) and then `f`. When a read evaluates it and `src` has the value `v`, the read completes as `f v` does,
  run in the state `s` of the read, in which `src` is up to date; the host state after it is the one that `f v`
  leaves. -/
theorem source_evaluated {st : St} (hi : Inv st) {k src : Nat} {f : Val → Code} (hk : st.fn k = (getDer src).then f) (hs : src < k)
    (hrun : (readSt k st).d.runs k ≠ st.d.runs k) {v : Val} (hv : (readSt k st).d.cur (.der src) = .ok v) :
    ∃ s acc, Eval k st s ∧ XM.fresh s.d (.der src) ∧ s.d.cur (.der src) = .ok v ∧
      (readSt k st).d.cur (.der k) = (exec (upBelow k) (.derived k) (f v) s acc).res ∧
      (readSt k st).host = (exec (upBelow k) (.derived k) (f v) s acc).st.host := by
  obtain ⟨_, _, _, ho⟩ := read_ok k hi
  cases ho with
  | kept h _ _ => exact absurd h.runs hrun
  | evaluated s h1 h2 h3 _ h4 h5 =>
    have h4 : Stored k _ (readSt k st) (exec (upBelow k) (.derived k) (st.fn k) s []) := h4
    have h5 : Eval (k + 1) (exec (upBelow k) (.derived k) (st.fn k) s []).st (readSt k st) := h5
    rw [hk] at h4 h5
    have hup : ∀ j, (Mode.derived k).below j = true → UpOK (upBelow k) j := fun j h => upBelow_ok (below_lt h)
    have hbl : (Mode.derived k).below src = true := by simpa [Mode.below] using hs
    have p1 := exec_ok hup (getDer src) s [] (Pre.start h2)
    have hs1 : upBelow k src { s with rd := fset s.rd src (s.rd src + 1) } = readSt src s := by simp [upBelow, hs, readSt]
    have hget : (exec (upBelow k) (.derived k) (getDer src) s []).st = readSt src s ∧
        (exec (upBelow k) (.derived k) (getDer src) s []).res = (readSt src s).d.cur (.der src) := by
      simp only [getDer, exec, readSig, hbl, ite_true, hs1]
      cases (readSt src s).d.cur (.der src) <;> exact ⟨rfl, rfl⟩
    have hf1 : XM.fresh (readSt src s).d (.der src) := (read_ok src h2).2.2.1
    have hE2 : Eval k (readSt src s) (exec (upBelow k) (.derived k) ((getDer src).then f) s []).st := by
      unfold Code.then
      rw [exec_bind, ← hget.1]
      exact ((exec_ok hup _ _ _ p1.pre).der k rfl).1
    have hf2 := fresh_sig hE2 hf1
    have hf3 := fresh_sig h5 hf2.1
    have hcur : (readSt src s).d.cur (.der src) = .ok v := by rw [← hf2.2.2, ← hf3.2.2]; exact hv
    have hex := exec_then_ok (up := upBelow k) (m := .derived k) (f := f) (acc := []) (st := s) (hget.2.trans hcur)
    rw [hget.1] at hex
    refine ⟨readSt src s, (exec (upBelow k) (.derived k) (getDer src) s []).acc, ?_, hf1, hcur, ?_, ?_⟩
    · rw [← hget.1]; exact ((count_eval k st k).trans h1).trans (p1.der k rfl).1
    · simp only [XM.DS.cur]; rw [h4.dval, hex]; rfl
    · rw [h4.host, hex]

/-- **The default value of an element** (step 1.b.ii of BindDerivedPattern), for any default value, also one that calls
  a function or reads an ordinary variable: when a read evaluates the variable and the list has the value `v`, the
  read returns the value at the index and leaves the host state `s.host` as it is if that value is not undefined;
  otherwise it completes as the evaluation of the default value in the state of the read. -/
theorem elem_evaluated {st : St} (hi : Inv st) {k l i : Nat} {c : Code} (hk : st.fn k = elemCode l i (some c)) (hs : l < k)
    (hrun : (readSt k st).d.runs k ≠ st.d.runs k) {v : Val} (hv : (readSt k st).d.cur (.der l) = .ok v) :
    ∃ s acc, Eval k st s ∧ XM.fresh s.d (.der l) ∧
      (listAt v i ≠ .undef → (readSt k st).d.cur (.der k) = .ok (listAt v i) ∧ (readSt k st).host = s.host) ∧
      (listAt v i = .undef → (readSt k st).d.cur (.der k) = (exec (upBelow k) (.derived k) c s acc).res ∧
        (readSt k st).host = (exec (upBelow k) (.derived k) c s acc).st.host) := by
  obtain ⟨s, acc, h1, h2, _, h4, h5⟩ := source_evaluated hi hk hs hrun hv
  refine ⟨s, acc, h1, h2, fun h => ?_, fun h => ?_⟩
  · simp only [withDefault, ite_eq_right h, exec] at h4 h5; exact ⟨h4, h5⟩
  · simp only [withDefault, ite_eq_left h] at h4 h5; exact ⟨h4, h5⟩

/-- **The default value of a property** (step 2.a.i of BindDerivedPattern), for any default value: when a read
  evaluates the variable and the source has the value `v`, the property `key` of `v` is read; if that completes with
  a value `u`, the read returns `u` if it is not undefined, and otherwise completes as the evaluation of the default
  value in the state after the property was read. -/
theorem prop_evaluated {st : St} (hi : Inv st) {k src : Nat} {key : String} {c : Code} (hk : st.fn k = propCode src key (some c)) (hs : src < k)
    (hrun : (readSt k st).d.runs k ≠ st.d.runs k) {v : Val} (hv : (readSt k st).d.cur (.der src) = .ok v) :
    ∃ s acc, Eval k st s ∧ XM.fresh s.d (.der src) ∧
      let g := exec (upBelow k) (.derived k) (getMem v key) s acc
      (∀ u, g.res = .ok u → u ≠ .undef → (readSt k st).d.cur (.der k) = .ok u ∧ (readSt k st).host = g.st.host) ∧
      (g.res = .ok .undef → (readSt k st).d.cur (.der k) = (exec (upBelow k) (.derived k) c g.st g.acc).res ∧
        (readSt k st).host = (exec (upBelow k) (.derived k) c g.st g.acc).st.host) ∧
      (∀ x, g.res = .error x → (readSt k st).d.cur (.der k) = .error x) := by
  obtain ⟨s, acc, h1, h2, _, h4, h5⟩ := source_evaluated hi hk hs hrun hv
  refine ⟨s, acc, h1, h2, fun u hu h => ?_, fun hu => ?_, fun x hx => ?_⟩
  · rw [exec_then_ok hu] at h4 h5
    simp only [withDefault, ite_eq_right h, exec] at h4 h5; exact ⟨h4, h5⟩
  · rw [exec_then_ok hu] at h4 h5
    simp only [withDefault, ite_true] at h4 h5; exact ⟨h4, h5⟩
  · rw [exec_then_error hx] at h4; exact h4

/-! ### All variables of an iterated value -/

/-- The number of values that an iteration gives to a pattern without a rest element. -/
theorem iterate_length (id : Nat) (once : Bool) (name : String) (items : List Slot) (es : PElems) (h : Host) :
    es.hasRest = true ∨ (iterate id once name items es.count es.hasRest h).2.length ≤ es.count := by
  cases hr : es.hasRest with
  | true => exact .inl rfl
  | false => right; rw [iterate_vals]; simp; omega

/-- **Every variable of an array pattern takes its value from the one iteration** (derived.destructure.iterable). Let the
  list of the pattern `es` hold the values that one iteration gave (`iterated_once`), also that of a one-shot
  iterator, from the host state `h`. If IteratorBindingInitialization (`esElems`), with an iterator that gives
  exactly these values, binds `env`, then every variable, of an element, a nested pattern or the rest element,
  has the value of `env` when it is up to date and not assigned (or throws the exception of a default value). -/
theorem iterated_binds {st : St} (hi : Inv st) (hb : st.bad = false) (D : Code → Cmp) {es : PElems} {f : Code} {b : Nat}
    (hin : Inst st (dTgt (.arr es) f b)) (hd : ∀ c ∈ es.defs, IsDefault st D c) {id id' : Nat} {once : Bool} {name : String}
    {items : List Slot} {h : Host} {env : Binds}
    (hl : st.d.cur (.der (b + 1)) = .ok (.arr id' (.ofList ((iterate id once name items es.count es.hasRest h).2.map .data))))
    (he : esElems st.d.cur D es ((iterate id once name items es.count es.hasRest h).2.map .data) = .ok env)
    {x : String} {k : Nat} (hx : (x, k) ∈ binds (dTgt (.arr es) f b)) (hf : XM.fresh st.d (.der k)) (ha : st.d.asg k = false) :
    ∃ a, (x, a) ∈ env ∧ Fits st es.defs a (st.d.cur (.der k)) := by
  have hlen := iterate_length id once name items es h
  generalize (iterate id once name items es.count es.hasRest h).2 = vs at hl he hlen
  have hsel : es.sel (vs.map .data) = vs.map .data := by
    unfold PElems.sel
    rcases hlen with h | h
    · rw [ite_eq_left h]
    · split
      · rfl
      · exact List.take_of_length_le (by simpa using h)
  have := elems_binds hi hb D es.defs es (b + 1) 0 (b + 2) (vs.map .data) vs env (fun c hc => ⟨hc, hd c hc⟩)
    (fun d hd => hin d (by simp [dTgt, hd])) ((hin ⟨b + 1, listCode b es.count es.hasRest, none⟩ (by simp [dTgt])).2 rfl)
    (fun _ _ => .inl ⟨_, hl, arr_like rfl 0 id'⟩) (by rw [hsel, mapV_data]; rfl) he
  obtain ⟨a, h1, h2⟩ := this.mem (by simpa [dTgt, binds] using hx)
  exact ⟨a, h1, h2 hf ha⟩

/-- **The rest element takes the remaining values of the same iteration** (derived.destructure.iterable): the derived of a
  rest element at index `i` holds a new array of the values of the list from index `i` on. No property of these
  values is needed, so they can be one-shot iterators themselves. -/
theorem tail_value {st : St} (hi : Inv st) (hb : st.bad = false) {k l i : Nat} (hk : st.fn k = tailCode l i)
    (hf : XM.fresh st.d (.der k)) (ha : st.d.asg k = false) {id : Nat} {vs : List Val}
    (hl : st.d.cur (.der l) = .ok (.arr id (.ofList (vs.map .data)))) :
    XM.fresh st.d (.der l) ∧ ∃ id', st.d.cur (.der k) = .ok (.arr id' (.ofList ((vs.drop i).map .data))) := by
  obtain ⟨r, h1, h2⟩ := consistent hi hf ha hb
  rw [hk] at h2
  obtain ⟨x, h3, h4⟩ := poss_then h2
  obtain ⟨hfl, rfl⟩ := poss_getDer h3
  refine ⟨hfl.2, ?_⟩
  rw [fresh_cur hf] at h1
  rcases h4 with ⟨v, h4, h5⟩ | ⟨e, h4, _⟩
  · rw [hl] at h4; cases h4
    dsimp only at h5
    rw [slots_ofList, List.map_drop, itemVal_data] at h5
    obtain ⟨id', h5⟩ := poss_newArr h5
    exact ⟨id', (Option.some.inj h1).trans h5⟩
  · rw [hl] at h4; cases h4

/-- The index of the rest element of an array pattern, and its target. -/
def PElems.restAt : PElems → Option (Nat × Pat)
  | .nil => none
  | .rest p => some (0, p)
  | .hole es => es.restAt.map (fun q => (q.1 + 1, q.2))
  | .cons _ _ es => es.restAt.map (fun q => (q.1 + 1, q.2))

/-- The derived of the rest element reads the derived of the list from the index of the rest element. -/
theorem rest_decl : ∀ (es : PElems) (l i b j : Nat) (p : Pat), es.restAt = some (j, p) →
    ∃ b' nm, (⟨b', tailCode l (i + j), nm⟩ : DDecl) ∈ dElems es l i b
  | .nil, _, _, _, _, _, h => by cases h
  | .rest q, l, i, b, j, p, h => by
    cases h
    obtain ⟨nm, hm⟩ := dTgt_head q (tailCode l i) b
    exact ⟨b, nm, by simp only [dElems, Nat.add_zero]; exact hm⟩
  | .hole es, l, i, b, j, p, h => by
    simp only [PElems.restAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨j', p'⟩, h1, h2⟩ := h
    cases h2
    obtain ⟨b', nm, h⟩ := rest_decl es l (i + 1) b j' p' h1
    exact ⟨b', nm, by simp only [dElems]; rwa [show i + (j' + 1) = i + 1 + j' by omega]⟩
  | .cons d q es, l, i, b, j, p, h => by
    simp only [PElems.restAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨j', p'⟩, h1, h2⟩ := h
    cases h2
    obtain ⟨b', nm, h⟩ := rest_decl es l (i + 1) (b + (dTgt q (elemCode l i d) b).length) j' p' h1
    exact ⟨b', nm, by simp only [dElems]; rw [show i + (j' + 1) = i + 1 + j' by omega]; exact List.mem_append_right _ h⟩

/-! ### null and undefined -/

theorem holds_error {st : St} (hi : Inv st) (hb : st.bad = false) {k src : Nat} {f : Val → Code} (hc : st.fn k = (getDer src).then f)
    {v : Val} (hv : st.d.cur (.der src) = .ok v) {x : Val} (hx : ∀ r, Poss st.d.cur (Fresh st) (f v) r → r = .error x)
    (hf : XM.fresh st.d (.der k)) (ha : st.d.asg k = false) : st.d.cur (.der k) = .error x := by
  obtain ⟨r, h1, h2⟩ := consistent hi hf ha hb
  rw [hc] at h2
  have h3 := poss_then_ok (h2.mono (R' := Fresh st) (fun s hs => ⟨hs.2, rfl⟩)) (v := v) (fun x hx => (poss_getDer hx).2.trans hv)
  rw [fresh_cur hf] at h1
  exact (Option.some.inj h1).trans (hx r h3)

theorem props_nullish {st : St} (hi : Inv st) (hb : st.bad = false) {src : Nat} {v : Val} (hv : st.d.cur (.der src) = .ok v)
    (hn : v.nullish = true) (hs : st.d.asg src = false) : ∀ (ps : PProps) (excl : List String) (b : Nat), Inst st (dProps ps src excl b) →
    ∀ x k, (x, k) ∈ binds (dProps ps src excl b) → XM.fresh st.d (.der k) → st.d.asg k = false →
      st.d.cur (.der k) = .error (.err "TypeError")
  | .nil, _, _, _, _, _, h => by simp [dProps, binds] at h
  | .rest y, excl, b, hin, x, k, h => by
    simp [dProps, binds] at h
    rw [h.2]
    exact holds_error hi hb (hin ⟨b, restCode src excl, some y⟩ (by simp [dProps])).1 hv
      (fun r hr => by simp only [hn, ite_true] at hr; exact hr)
  | .cons key d p ps, excl, b, hin, x, k, h => by
    simp only [dProps] at hin h
    rw [binds_append, List.mem_append] at h
    rcases h with h | h
    · intro hf ha
      obtain ⟨nm, hm⟩ := dTgt_head p (propCode src key d) b
      obtain ⟨h1, h2, h3⟩ := tgt_from hi hb p _ b hin.left x k h hf ha
      exact h3 _ (holds_error hi hb (hin.left _ hm).1 hv (fun r hr => poss_then_error hr (fun x hx => by
        simp only [getMem, hn, ite_true] at hx; exact hx)) h1 h2)
    · exact props_nullish hi hb hv hn hs ps _ _ hin.right x k h

/-- **Destructuring null or undefined with an object pattern throws a TypeError** (derived.destructure; ECMA-262
  RequireObjectCoercible): if the derived expression has such a value, the read of every variable throws it. -/
theorem nullish_throws {st : St} (hi : Inv st) {isLet : Bool} {ps : PProps} {f : Code} {w : Nat} (hin : Installed isLet st (dTgt (.obj ps) f w))
    {x : String} {k : Nat} (hx : (x, k) ∈ binds (dTgt (.obj ps) f w)) :
    let s := readSt k st
    s.bad = false → s.d.asg k = false → ∀ v, s.d.cur (.der w) = .ok v → v.nullish = true →
      s.d.cur (.der k) = .error (.err "TypeError") := by
  intro s hb ha v hv hn
  obtain ⟨hE, hs, hf, _⟩ := read_ok k hi
  have hin' : Inst s (dTgt (.obj ps) f w) := (hin.mono hE.toGrows).inst hs
  exact props_nullish hs hb hv hn ((hin' ⟨w, f, none⟩ (by simp [dTgt])).2 rfl) ps [] (w + 1)
    (fun d hd => hin' d (by simp [dTgt, hd])) x k (by simpa [dTgt, binds] using hx) hf ha

/-! ### Assignments to several variables -/

/-- **The variables of a pattern do not depend on each other**: let `k` be the derived of a variable of a `let`
  declaration. If the deriveds of the pattern depend only on unnamed deriveds of the pattern (their sources) and on
  deriveds that are older than the declaration, then no other derived of the pattern depends on `k`. The
  hypothesis fails exactly for a pattern whose default value (or a getter of the value) read a derived that is
  declared by the pattern or after it. -/
theorem siblings_independent {st : St} (hi : Inv st) {p : Pat} {f : Code} {w : Nat} (hin : Installed true st (dTgt p f w))
    {k : Nat} (hl : st.lets k = true) (hwk : w < k)
    (hdep : ∀ d ∈ dTgt p f w, ∀ e ∈ st.d.deps d.num, ∀ m, e.sig = .der m → m < w ∨ ∃ d' ∈ dTgt p f w, d'.num = m ∧ d'.name = none) :
    ∀ d ∈ dTgt p f w, d.num ≠ k → ¬ Reach st k d.num := by
  have key : ∀ j, Reach st k j → ∀ d ∈ dTgt p f w, d.num = j → j ≠ k → False := by
    intro j h
    induction h with
    | self => exact fun _ _ _ h => h rfl
    | step e he hs hr ih =>
      intro d hd hj _
      subst hj
      rcases hdep d hd e he _ hs with h | ⟨d', hd', rfl, hn⟩
      · have := reach_le hi hr; omega
      · refine ih d' hd' rfl (fun h => ?_)
        have := (hin d' hd').2.2
        rw [h, hl, hn] at this; cases this
  exact fun d hd hne h => key _ h d hd rfl hne

/-- **An assignment leaves every other variable as it is, also one that holds an assigned value**
  (derived.destructure.override). Assign `v` to `x`. If no default value or getter read a derived declared by the
  pattern or after it (`siblings_independent`), then every other variable `y` that is up to date keeps its value,
  its dependencies, its assigned-value mark and its version (so no reaction that reads `y` is notified), and a read
  of `y` returns its value without any evaluation. -/
theorem override_siblings {st : St} (hi : Inv st) {p : Pat} {f : Code} {w : Nat} (hin : Installed true st (dTgt p f w))
    {x y : String} {k j : Nat} (hx : (x, k) ∈ binds (dTgt p f w)) (hy : (y, j) ∈ binds (dTgt p f w)) (hjk : j ≠ k) (hwk : w < k) (v : Val)
    (hdep : ∀ d ∈ dTgt p f w, ∀ e ∈ st.d.deps d.num, ∀ m, e.sig = .der m → m < w ∨ ∃ d' ∈ dTgt p f w, d'.num = m ∧ d'.name = none)
    (hf : XM.fresh st.d (.der j)) :
    Eq1 j st (assignSt k v st) ∧ (readSt j (assignSt k v st)).d = (assignSt k v st).d ∧
      (readSt j (assignSt k v st)).d.cur (.der j) = st.d.cur (.der j) := by
  have mem : ∀ {z : String} {i : Nat}, (z, i) ∈ binds (dTgt p f w) → ∃ d ∈ dTgt p f w, d.num = i ∧ d.name = some z := by
    intro z i h
    obtain ⟨d, hd, hdx⟩ := List.mem_filterMap.mp h
    cases hn : d.name with
    | none => rw [hn] at hdx; cases hdx
    | some y => rw [hn] at hdx; cases hdx; exact ⟨d, hd, rfl, hn⟩
  obtain ⟨dx, hdx, rfl, hnx⟩ := mem hx
  obtain ⟨dy, hdy, rfl, _⟩ := mem hy
  have hl : st.lets dx.num = true := by rw [(hin dx hdx).2.2, hnx]; rfl
  obtain ⟨h1, h2⟩ := assign_frame hi hl v hf (siblings_independent hi hin hl hwk hdep dy hdy hjk)
  have h3 : readSt dy.num (assignSt dx.num v st) = _ := upd_fresh dy.num _ (fresh_sig (count_eval 0 _ dy.num) h2).1
  refine ⟨h1, by rw [h3], ?_⟩
  rw [h3]; simp only [XM.DS.cur]; rw [h1.dval]

/-- An element without a default value, and a rest element, read nothing but the derived of the list. -/
theorem elem_mentions {l i : Nat} {s : Sig} : (Mentions (elemCode l i none) s → s = .der l) ∧ (Mentions (tailCode l i) s → s = .der l) := by
  constructor
  · rintro (⟨_, h⟩ | ⟨a, h⟩)
    · exact h
    · cases a <;> exact absurd h id
  · rintro (⟨_, h⟩ | ⟨a, h⟩)
    · exact h
    · cases a with
      | error x => exact absurd h id
      | ok v => cases v with
        | arr i xs => obtain ⟨_, h⟩ := h; exact absurd h _root_.id
        | _ => exact absurd h id

/-! ### Flushes -/

/-- **Another value is another version** (sec-setderivedvalue, sec-internalset): between any two states of a history, a
  signal whose value changed has another version, so that every reaction that read it is dirty
  (`effect_reruns_iff`). -/
theorem changed_value_new_version {a b : St} (hg : Grows a b) {s : Sig} (h : b.d.cur s ≠ a.d.cur s) : b.d.curVer s ≠ a.d.curVer s :=
  fun h' => h (hg.val s h')

/-- The last run of effect `e` read the values that the signals have now, all of which are up to date. -/
def Current (w : W) (e : Nat) : Prop :=
  ∀ d ∈ w.edeps e, XM.fresh w.st.d d.sig ∧ w.st.d.curVer d.sig = d.ver ∧ w.st.d.cur d.sig = d.val

theorem visit_runs_le (eff : Nat → Code) (w : W) (e i : Nat) : w.eruns i ≤ (visit eff w e).eruns i := by
  unfold visit
  generalize (if w.eran e then checkDeps upd (w.edeps e) w.st else (true, w.st)) = q
  dsimp only; split
  · simp only [runE, fset]; split <;> simp_all
  · exact Nat.le_refl _

theorem visits_runs_le (eff : Nat → Code) (i : Nat) : ∀ (l : List Nat) (w : W), w.eruns i ≤ (l.foldl (visit eff) w).eruns i
  | [], _ => Nat.le_refl _
  | e :: l, w => Nat.le_trans (visit_runs_le eff w e i) (visits_runs_le eff i l _)

/-- A visit that does not run the effect finds that its last run is current. -/
theorem visit_quiet (eff : Nat → Code) {w : W} (hw : WInv w) (e : Nat) (h : (visit eff w e).eruns e = w.eruns e) :
    (visit eff w e).edeps = w.edeps ∧ (visit eff w e).eran = w.eran ∧ w.eran e = true ∧ (∃ k, Eval k w.st (visit eff w e).st) ∧
      Current (visit eff w e) e := by
  obtain ⟨⟨k, a⟩, b, c, _⟩ := effect_check hw e
  unfold visit at h ⊢
  cases hr : w.eran e with
  | false => simp [hr, runE] at h
  | true =>
    simp only [hr, ite_true] at h ⊢
    cases hq : (checkDeps upd (w.edeps e) w.st).1 with
    | true => simp [hq, runE] at h
    | false =>
      simp only [hq, Bool.false_eq_true, ite_false]
      refine ⟨trivial, trivial, trivial, ⟨k, a⟩, fun d hd => ?_⟩
      obtain ⟨h1, h2⟩ := c hq d hd
      exact ⟨h1, h2, ((hw.recs e).mono a.toGrows d hd).1.2 h2⟩

theorem visits_quiet (eff : Nat → Code) : ∀ (l : List Nat) {w : W}, WInv w → (∀ e ∈ l, (l.foldl (visit eff) w).eruns e = w.eruns e) →
    (l.foldl (visit eff) w).edeps = w.edeps ∧ (l.foldl (visit eff) w).eran = w.eran ∧ (∃ k, Eval k w.st (l.foldl (visit eff) w).st) ∧
      ∀ e ∈ l, w.eran e = true ∧ Current (l.foldl (visit eff) w) e
  | [], w, _, _ => ⟨rfl, rfl, ⟨0, Eval.refl 0 _⟩, fun _ h => absurd h List.not_mem_nil⟩
  | e :: l, w, hw, h => by
    simp only [List.foldl_cons] at h ⊢
    have hv : ∀ i ∈ e :: l, (visit eff w e).eruns i = w.eruns i := fun i hi =>
      Nat.le_antisymm (Nat.le_trans (visits_runs_le eff i l _) (Nat.le_of_eq (h i hi))) (visit_runs_le eff w e i)
    obtain ⟨a1, a2, a3, ⟨k1, a4⟩, a5⟩ := visit_quiet eff hw e (hv e (List.mem_cons_self ..))
    obtain ⟨b1, b2, ⟨k2, b3⟩, b4⟩ := visits_quiet eff l (visit_ok eff hw e).1
      (fun i hi => (h i (List.mem_cons_of_mem _ hi)).trans (hv i (List.mem_cons_of_mem _ hi)).symm)
    refine ⟨b1.trans a1, b2.trans a2, ⟨max k1 k2, (a4.weaken (Nat.le_max_left ..)).trans (b3.weaken (Nat.le_max_right ..))⟩, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · refine ⟨a3, fun d hd => ?_⟩
      rw [b1] at hd
      obtain ⟨h1, h2, h3⟩ := a5 d hd
      obtain ⟨h1', h2', h3'⟩ := fresh_sig b3 h1
      exact ⟨h1', h2'.trans h2, h3'.trans h3⟩
    · rw [← a2]; exact b4 i hi

/-- One round of a flush. -/
def round (eff : Nat → Code) (n : Nat) (w : W) : W := (List.range n).foldl (visit eff) w

/-- The state after `i` rounds. -/
def rounds (eff : Nat → Code) (n : Nat) : Nat → W → W
  | 0, w => w
  | i + 1, w => rounds eff n i (round eff n w)

/-- **After a flush every effect has seen the current values** (sec-flushbatch; derived.destructure, derived.class-field):
  if one of the at most `r` rounds of a flush runs no effect (the effects do not write state forever), then after
  the flush each of the effects ran, every signal that its last run read, a destructured variable or a derived
  field as well, is up to date, and that run read the value that the signal has now. -/
theorem flush_settled (eff : Nat → Code) (n : Nat) : ∀ (r : Nat) {w : W}, WInv w →
    (∃ i, i < r ∧ ∀ e, e < n → (rounds eff n (i + 1) w).eruns e = (rounds eff n i w).eruns e) →
    ∀ e, e < n → (flush eff n r w).eran e = true ∧ Current (flush eff n r w) e
  | 0, _, _, ⟨i, hi, _⟩, _, _ => absurd hi (Nat.not_lt_zero i)
  | r + 1, w, hw, ⟨i, hi, hq⟩, e, he => by
    unfold flush
    dsimp only
    split
    · rename_i h
      simp only [List.all_eq_true, beq_iff_eq] at h
      obtain ⟨_, a2, _, a4⟩ := visits_quiet eff (List.range n) hw h
      obtain ⟨b1, b2⟩ := a4 e (List.mem_range.mpr he)
      exact ⟨by rw [a2]; exact b1, b2⟩
    · rename_i h
      cases i with
      | zero =>
        refine absurd (List.all_eq_true.mpr (fun e he => ?_)) h
        exact beq_iff_eq.mpr (hq e (List.mem_range.mp he))
      | succ i => exact flush_settled eff n r (visits_ok eff (List.range n) hw).1 ⟨i, by omega, hq⟩ e he

/-! ### The initialization of a derived field -/

/-- **The initialization of a `$derived` field evaluates no part of its expression** (derived.class-field,
  derived.lazy.expression): for any expression, also one that throws or names something that is not initialized, the
  field definition or constructor assignment only creates a derived, whose function is the evaluation of the whole
  expression with `this` bound to the instance, and the next member is initialized. -/
theorem field_init_is_lazy (F : Nat → FnDef) (n b c : Nat) (ρ ρc : Scope) (t : Val) (j : Nat) (m : Member) (ms : List Member)
    (hk : m.kind = .derived) (up : Nat → St → St) {st : St} (hnew : st.made (b + j) = false ∧ st.d.runs (b + j) = 0) (acc : List (Dep Cmp)) :
    exec up .none (initMembers F n b c ρ ρc t j (m :: ms)) st acc =
      exec up .none (initMembers F n b c ρ ρc t (j + 1) ms) (newDer (b + j) true (evalE F n m.e (if m.ctor then ρc else ρ) t) st) acc := by
  rw [initMembers]
  simp only [hk, exec, hnew.1, hnew.2, Mode.isDer, Bool.false_or, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false]

end SvelteReactivity.Pkg05DerivedEffects05
