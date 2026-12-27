/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): theorems on component elements,
  `svelte:component` and `svelte:self` (`Pkg91AnnexBLegacy13Dyn`).

  `Current` is what a template must show for the current values of the variables: for
  `svelte:component` an instance of the component that is the value of its expression, with the props of
  its attributes, or nothing for a falsy value (legacy.svelte-component.render,
  legacy.svelte-component.falsy). `Keeps` relates what a template shows before and after an update: a
  static component element shows the same instance (legacy.svelte-component.static-elements).

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Dyn

namespace SvelteLegacy.Pkg91AnnexBLegacy13.Dyn

/-! ## What a template must show -/

/-- `Current mods s l t v`: `v` is what the template `t` of component `s` must show for the values `l`.
    The instance of a static component element whose name is a variable is of a component that the variable
    had when the element was instantiated; an import names one component, and `svelte:self` the containing
    component. The props are current in every case. -/
inductive Current (mods : Mods) : Nat → Look → Tpl → View → Prop where
  | nil {s l} : Current mods s l .nil .nil
  | text {s l e nx w} : Current mods s l nx w → Current mods s l (.text e nx) (.text (eval l e) w)
  | elem {s l ks nx v w} : Current mods s l ks v → Current mods s l nx w →
      Current mods s l (.elem ks nx) (.elem v w)
  | ifOn {s l e y nx v w} : toBool (eval l e) = true → Current mods s l y v → Current mods s l nx w →
      Current mods s l (.ifb e y nx) (.ifb true v w)
  | ifOff {s l e y nx w} : toBool (eval l e) = false → Current mods s l nx w →
      Current mods s l (.ifb e y nx) (.ifb false .nil w)
  | nothing {s l t as nx w} : isDynamic (compAt mods s) t = true → toBool (targetVal s l t) = false →
      Current mods s l nx w → Current mods s l (.comp t as nx) (.none (targetVal s l t) w)
  | dynamic {s l t as nx n k vars body w} : isDynamic (compAt mods s) t = true →
      targetVal s l t = .comp k →
      Current mods k (lookOf vars (propsOf l as)) (compAt mods k).tpl body → Current mods s l nx w →
      Current mods s l (.comp t as nx) (.inst (.comp k) n k (propsOf l as) vars body w)
  | static {s l t as nx n k vars body w} : isDynamic (compAt mods s) t = false →
      ((∀ x, t ≠ .name x) → targetVal s l t = .comp k) →
      Current mods k (lookOf vars (propsOf l as)) (compAt mods k).tpl body → Current mods s l nx w →
      Current mods s l (.comp t as nx) (.inst (.comp k) n k (propsOf l as) vars body w)

/-- An instance shows what it must show. -/
def InstOk (mods : Mods) (k : Nat) (props : Rec) (i : Inst) : Prop :=
  i.props = props ∧ Current mods k (lookOf i.vars i.props) (compAt mods k).tpl i.body

/-- Instantiation functions whose instances show what they must show. -/
def MkOk (mods : Mods) (mk : Mk) : Prop :=
  ∀ k props n i m, mk k props n = some (i, m) → InstOk mods k props i

theorem mkComp_ok {mk : Mk} {v props n g m} (h : mkComp mk v props n = some (g, m)) :
    ∃ k i, v = .comp k ∧ mk k props (n + 1) = some (i, m) ∧
      g = fun w => View.inst (.comp k) n k i.props i.vars i.body w := by
  unfold mkComp at h
  split at h
  · rename_i k
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨i, m', h1, h2, h3⟩ := h
    subst h3
    exact ⟨k, i, rfl, h1, h2.symm⟩
  · cases h

theorem mkBlock_ok {mk : Mk} {v props n g m} (h : mkBlock mk v props n = some (g, m)) :
    (toBool v = false ∧ g = View.none v ∧ m = n) ∨ mkComp mk v props n = some (g, m) := by
  unfold mkBlock at h
  split at h
  · exact Or.inr h
  · rename_i hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨by simpa using hv, h.1.symm, h.2.symm⟩

/-- The first run of a block or of a static element shows what the element must show. -/
theorem slot_current {mods : Mods} {mk : Mk} (hmk : MkOk mods mk) {s l t as nx n g m w}
    (h : (if isDynamic (compAt mods s) t then mkBlock else mkComp) mk (targetVal s l t) (propsOf l as) n =
      some (g, m)) (hw : Current mods s l nx w) : Current mods s l (.comp t as nx) (g w) := by
  cases hd : isDynamic (compAt mods s) t <;> rw [hd] at h
  · obtain ⟨k, i, hv, hi, rfl⟩ := mkComp_ok h
    obtain ⟨hp, hc⟩ := hmk _ _ _ _ _ hi
    rw [hp] at hc
    simp only [hp]
    exact .static hd (fun _ => hv) hc hw
  · rcases mkBlock_ok h with ⟨hf, rfl, rfl⟩ | h
    · exact .nothing hd hf hw
    · obtain ⟨k, i, hv, hi, rfl⟩ := mkComp_ok h
      obtain ⟨hp, hc⟩ := hmk _ _ _ _ _ hi
      rw [hp] at hc
      simp only [hp]
      exact .dynamic hd hv hc hw

theorem mkView_current {mods : Mods} {mk : Mk} (hmk : MkOk mods mk) {s l} :
    ∀ {t n v m}, mkView mk (compAt mods s) s l t n = some (v, m) → Current mods s l t v
  | .nil, _, _, _, h => by simp only [mkView, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ .nil
  | .text e nx, _, _, _, h => by
    simp only [mkView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨w, m, h1, rfl, _⟩ := h
    exact .text (mkView_current hmk h1)
  | .elem ks nx, _, _, _, h => by
    simp only [mkView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
    exact .elem (mkView_current hmk h1) (mkView_current hmk h2)
  | .ifb e y nx, _, _, _, h => by
    simp only [mkView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
    cases hc : toBool (eval l e) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rw [← h1.1]
      exact .ifOff hc (mkView_current hmk h2)
    · exact .ifOn hc (mkView_current hmk h1) (mkView_current hmk h2)
  | .comp t as nx, _, _, _, h => by
    simp only [mkView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨g, m, h1, w, m', h2, rfl, _⟩ := h
    exact slot_current hmk h1 (mkView_current hmk h2)

theorem mkInst_ok (mods : Mods) : ∀ f, MkOk mods (mkInst mods f)
  | 0 => by intro k props n i m h; simp [mkInst] at h
  | f + 1 => by
    intro k props n i m h
    simp only [mkInst, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨v, m', h1, rfl, _⟩ := h
    exact ⟨rfl, mkView_current (mkInst_ok mods f) h1⟩

/-- Update functions that keep the invariant: an instance that showed what it had to show for some
    values shows what it must show for the current ones. -/
def UpOk (mods : Mods) (up : Up) : Prop :=
  ∀ i k props vars body n j m l, Current mods k l (compAt mods k).tpl body →
    up i k props vars body n = some (j, m) → InstOk mods k props j

theorem upComp_current {mods : Mods} {mk : Mk} {up : Up} (hmk : MkOk mods mk) (hup : UpOk mods up)
    {s l l0 t as nx n g m old w} (h0 : Current mods s l0 (.comp t as nx) old)
    (h : upComp mk up (isDynamic (compAt mods s) t) (targetVal s l t) (propsOf l as) old n = some (g, m))
    (hw : Current mods s l nx w) : Current mods s l (.comp t as nx) (g w) := by
  have fresh : isDynamic (compAt mods s) t = true →
      mkBlock mk (targetVal s l t) (propsOf l as) n = some (g, m) →
      Current mods s l (.comp t as nx) (g w) := fun hd h => slot_current hmk (by rw [hd]; exact h) hw
  cases h0 with
  | nothing hd hv hn =>
    simp only [upComp, hd, Bool.true_and] at h
    split at h
    · exact fresh hd h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simp only [sameValue, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        Decidable.not_not] at hs
      rw [← hs]
      exact .nothing hd (hs ▸ hv) hw
  | dynamic hd hv hc hn =>
    simp only [upComp, hd, Bool.true_and] at h
    split at h
    · exact fresh hd h
    · rename_i hs
      simp only [sameValue, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        Decidable.not_not] at hs
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨j, m', h1, rfl, _⟩ := h
      obtain ⟨hp, hc'⟩ := hup _ _ _ _ _ _ _ _ _ hc h1
      rw [hp] at hc'
      simp only [hp]
      exact .dynamic hd hs hc' hw
  | static hd ht hc hn =>
    simp only [upComp, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨j, m', h1, rfl, _⟩ := h
    obtain ⟨hp, hc'⟩ := hup _ _ _ _ _ _ _ _ _ hc h1
    rw [hp] at hc'
    simp only [hp]
    refine .static hd (fun hx => ?_) hc' hw
    cases t with
    | name x => exact absurd rfl (hx x)
    | dyn e => cases hd
    | imp _ => exact ht hx
    | self => exact ht hx

theorem next_current {mods s l t as nx v} (h : Current mods s l (.comp t as nx) v) :
    Current mods s l nx v.next := by
  cases h <;> assumption

theorem upView_current {mods : Mods} {mk : Mk} {up : Up} (hmk : MkOk mods mk) (hup : UpOk mods up)
    {s l l0} : ∀ {t old n v m}, Current mods s l0 t old →
      upView mk up (compAt mods s) s l t old n = some (v, m) → Current mods s l t v
  | .nil, _, _, _, _, _, h => by
    simp only [upView, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ .nil
  | .text e nx, _, _, _, _, h0, h => by
    simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨w, m, h1, rfl, _⟩ := h
    cases h0 with
    | text h0 => exact .text (upView_current hmk hup h0 h1)
  | .elem ks nx, _, _, _, _, h0, h => by
    cases h0 with
    | elem h01 h02 =>
      simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
      exact .elem (upView_current hmk hup h01 h1) (upView_current hmk hup h02 h2)
  | .ifb e y nx, _, _, _, _, h0, h => by
    cases h0 with
    | ifOn _ h01 h02 =>
      simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
      cases hc : toBool (eval l e) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rw [← h1.1]
        exact .ifOff hc (upView_current hmk hup h02 h2)
      · exact .ifOn hc (upView_current hmk hup h01 h1) (upView_current hmk hup h02 h2)
    | ifOff _ h02 =>
      simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
      cases hc : toBool (eval l e) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h1
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rw [← h1.1]
        exact .ifOff hc (upView_current hmk hup h02 h2)
      · exact .ifOn hc (mkView_current hmk h1) (upView_current hmk hup h02 h2)
  | .comp t as nx, _, _, _, _, h0, h => by
    simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨g, m, h1, w, m', h2, rfl, _⟩ := h
    exact upComp_current hmk hup h0 h1 (upView_current hmk hup (next_current h0) h2)

theorem upInst_ok (mods : Mods) (ev : Ev) : ∀ f, UpOk mods (upInst mods ev f)
  | 0 => by intro i k props vars body n j m l _ h; simp [upInst] at h
  | f + 1 => by
    intro i k props vars body n j m l h0 h
    simp only [upInst, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨v, m', h1, rfl, _⟩ := h
    exact ⟨rfl, upView_current (mkInst_ok mods f) (upInst_ok mods ev f) h0 h1⟩

/-- The states of the executions of a program with at most `f` nested instances: after `mount`, and
    after each event and the flush after it. -/
inductive Run (mods : Mods) (f : Nat) : Root → Prop where
  | mount {r} : mount mods f = some r → Run mods f r
  | step {r r' ev} : Run mods f r → step mods f r ev = some r' → Run mods f r'

/-- **What a program shows** (legacy.svelte-component.render, legacy.svelte-component.falsy,
    legacy.svelte-self.render). After `mount` and after every sequence of assignments in any
    instances, every template of every live instance shows what it must show (`Current`) for the current
    values: in particular a `svelte:component` element shows an instance of the component that is the
    value of its expression, with the props that its attributes give for the current values, and
    nothing while the value is falsy. -/
theorem run_current {mods : Mods} {f : Nat} {r : Root} (h : Run mods f r) : InstOk mods 0 [] r.1 := by
  induction h with
  | mount h => exact mkInst_ok mods f _ _ _ _ _ h
  | @step r r' ev _ h ih =>
    unfold step at h
    obtain ⟨hp, hc⟩ := ih
    have := upInst_ok mods ev f _ _ _ _ _ _ _ _ _ hc h
    rwa [hp] at this

/-! ## svelte:component -/

/-- **svelte:component** (legacy.svelte-component.render, legacy.svelte-component.falsy): what
    `Current` means for the element. If its value is falsy, it shows nothing. Otherwise the value is a
    component `k`, and the element shows an instance of `k` whose props are those of the attributes for
    the current values and which itself shows what it must show. -/
theorem dyn_current {mods s l e as nx v} (h : Current mods s l (.comp (.dyn e) as nx) v) :
    ∃ w, Current mods s l nx w ∧
      ((toBool (eval l e) = false ∧ v = .none (eval l e) w ∧ html v = html w) ∨
        ∃ k n vars body, toBool (eval l e) = true ∧ eval l e = .comp k ∧
          v = .inst (.comp k) n k (propsOf l as) vars body w ∧
          Current mods k (lookOf vars (propsOf l as)) (compAt mods k).tpl body) := by
  cases h with
  | nothing hd hv hw => exact ⟨_, hw, Or.inl ⟨hv, rfl, rfl⟩⟩
  | dynamic hd hv hc hw => exact ⟨_, hw, Or.inr ⟨_, _, _, _, by rw [show eval l e = _ from hv]; rfl, hv, rfl, hc⟩⟩
  | static hd _ _ _ => simp [isDynamic] at hd

/-- **The falsy values** (legacy.svelte-component.falsy): the values of the model for which ToBoolean is
    false. -/
theorem toBool_false_iff (v : Val) : toBool v = false ↔
    v = .undef ∨ v = .null ∨ v = .bool false ∨ v = .num 0 ∨ v = .nan ∨ v = .str "" := by
  cases v <;> simp [toBool]

/-- **A falsy value on the server** (legacy.svelte-component.falsy): the element renders nothing: the
    output is the one of the nodes after it, and no instance is created. -/
theorem ssr_falsy (sr : Ssr) (c : Comp) (s : Nat) (l : Look) (e : Expr) (as : List Attr) (nx : Tpl) (n : Nat)
    (h : toBool (eval l e) = false) :
    ssrTpl sr c s l (.comp (.dyn e) as nx) n = ssrTpl sr c s l nx n := by
  simp only [ssrTpl, isDynamic, targetVal, h, Bool.not_false, Bool.and_self, ↓reduceIte, bind, pure,
    Option.bind_some, String.empty_append]
  cases ssrTpl sr c s l nx n <;> rfl

/-- **svelte:component instantiates like a component element** (legacy.svelte-component.render,
    sec-instantiatecomponentelement): when the value of the expression is the component `k`, the element
    creates the same instance, with the same props, as a component element that names `k` with the same
    attributes, on the client and on the server. -/
theorem dyn_as_component (mk : Mk) (sr : Ssr) (c : Comp) (s : Nat) (l : Look) (e : Expr) (as : List Attr)
    (nx : Tpl) (n k : Nat) (h : eval l e = .comp k) :
    mkView mk c s l (.comp (.dyn e) as nx) n = mkView mk c s l (.comp (.imp k) as nx) n ∧
      ssrTpl sr c s l (.comp (.dyn e) as nx) n = ssrTpl sr c s l (.comp (.imp k) as nx) n := by
  constructor
  · simp [mkView, isDynamic, targetVal, h, mkBlock, toBool]
  · simp [ssrTpl, isDynamic, targetVal, h, toBool]

/-! ## The server -/

/-- **Server and client show the same** (legacy.svelte-component.render,
    legacy.svelte-component.falsy, legacy.svelte-self.render, component.dynamic.server). For every
    program, server rendering gives the HTML of the first client render, and fails when it fails. The
    two are separate definitions: the server has no blocks and no instances to keep. -/
theorem mkView_html {mk : Mk} {sr : Ssr}
    (hs : ∀ k props n, sr k props n = (mk k props n).map fun r => (html r.1.body, r.2)) (c : Comp) (s : Nat)
    (l : Look) : ∀ t n, ssrTpl sr c s l t n = (mkView mk c s l t n).map fun r => (html r.1, r.2)
  | .nil, _ => rfl
  | .text e nx, n => by
    simp only [ssrTpl, mkView, mkView_html hs c s l nx n]
    cases mkView mk c s l nx n <;> rfl
  | .elem ks nx, n => by
    simp only [ssrTpl, mkView, mkView_html hs c s l ks n]
    cases mkView mk c s l ks n with
    | none => rfl
    | some r =>
      simp only [bind, Option.map_some, Option.bind_some, mkView_html hs c s l nx r.2]
      cases mkView mk c s l nx r.2 <;> rfl
  | .ifb e y nx, n => by
    simp only [ssrTpl, mkView]
    cases hc : toBool (eval l e)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some, mkView_html hs c s l nx n]
      cases mkView mk c s l nx n <;> rfl
    · simp only [↓reduceIte, mkView_html hs c s l y n]
      cases mkView mk c s l y n with
      | none => rfl
      | some r =>
        simp only [bind, Option.map_some, Option.bind_some, mkView_html hs c s l nx r.2]
        cases mkView mk c s l nx r.2 <;> rfl
  | .comp t as nx, n => by
    have key : ssrComp sr (targetVal s l t) (propsOf l as) n =
        (mkComp mk (targetVal s l t) (propsOf l as) n).map fun r => (html (r.1 .nil), r.2) := by
      unfold ssrComp mkComp
      split
      · rename_i k _
        rw [hs]
        cases mk k (propsOf l as) (n + 1) with
        | none => rfl
        | some r => simp only [Option.map_some, html, String.append_empty]
      · rfl
    have fr : ∀ g m, mkComp mk (targetVal s l t) (propsOf l as) n = some (g, m) →
        ∀ w, html (g w) = html (g .nil) ++ html w := by
      intro g m h w
      obtain ⟨k, i, _, _, rfl⟩ := mkComp_ok h
      simp only [html, String.append_empty]
    have rest : (do
          let (a, m) ← ssrComp sr (targetVal s l t) (propsOf l as) n
          let (b, m) ← ssrTpl sr c s l nx m
          pure (a ++ b, m)) =
        ((do
          let (v, m) ← mkComp mk (targetVal s l t) (propsOf l as) n
          let (w, m) ← mkView mk c s l nx m
          pure (v w, m) : Option (View × Nat))).map fun r => (html r.1, r.2) := by
      rw [key]
      cases hm : mkComp mk (targetVal s l t) (propsOf l as) n with
      | none => rfl
      | some r =>
        simp only [bind, Option.map_some, Option.bind_some, mkView_html hs c s l nx r.2]
        cases mkView mk c s l nx r.2 with
        | none => rfl
        | some q => simp only [Option.bind_some, pure, Option.map_some, fr r.1 r.2 hm q.1]
    simp only [ssrTpl, mkView]
    cases hd : isDynamic c t
    · simpa using rest
    · cases hb : toBool (targetVal s l t)
      · simp only [mkBlock, hb, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, bind,
          Option.bind_some, mkView_html hs c s l nx n]
        cases mkView mk c s l nx n <;> simp [pure, html]
      · simpa [mkBlock, hb] using rest

theorem ssrInst_eq (mods : Mods) : ∀ f k props n,
    ssrInst mods f k props n = (mkInst mods f k props n).map fun r => (html r.1.body, r.2)
  | 0, _, _, _ => rfl
  | f + 1, k, props, n => by
    simp only [ssrInst, mkInst, mkView_html (ssrInst_eq mods f)]
    cases mkView (mkInst mods f) (compAt mods k) k (lookOf (initVars props (compAt mods k).vars) props)
      (compAt mods k).tpl n <;> rfl

theorem ssr_eq_mount (mods : Mods) (f : Nat) : ssr mods f = (mount mods f).map Root.html := by
  simp only [ssr, mount, ssrInst_eq]
  cases mkInst mods f 0 [] 1 <;> rfl

/-! ## Static component elements -/

/-- In a legacy component every component element is static, except `svelte:component`
    (sec-isdynamiccomponentelement step 1, component.dynamic.legacy). -/
theorem legacy_static {c : Comp} (h : c.runes = false) (t : Target) :
    isDynamic c t = false ↔ ∀ e, t ≠ .dyn e := by
  cases t <;> simp [isDynamic, h]

/-- **The component of a static element** (legacy.svelte-component.static-elements): a component element
    of a legacy component whose name is a variable instantiates the component that is the value of the
    variable when the element is instantiated, with the next instance number. -/
theorem static_instantiated {mk : Mk} {c : Comp} (hc : c.runes = false) {s : Nat} {l : Look} {x : String}
    {as : List Attr} {nx : Tpl} {n : Nat} {v : View} {m : Nat}
    (h : mkView mk c s l (.comp (.name x) as nx) n = some (v, m)) :
    ∃ k i w m', l x = .comp k ∧ mk k (propsOf l as) (n + 1) = some (i, m') ∧
      v = .inst (.comp k) n k i.props i.vars i.body w := by
  simp only [mkView, isDynamic, hc, targetVal, bind, Option.bind_eq_some_iff, pure, Prod.exists,
    Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨g, m1, h1, w, m2, _, rfl, _⟩ := h
  obtain ⟨k, i, hv, hi, rfl⟩ := mkComp_ok h1
  exact ⟨k, i, w, m1, hv, hi, rfl⟩

/-- The value that a component element last used. -/
def slotVal : View → Option Val
  | .none v _ => some v
  | .inst v _ _ _ _ _ _ => some v
  | _ => .none

/-- `Keeps mods s t v v'`: going from `v` to `v'`, the template `t` of component `s` keeps its instances:
    a static component element shows the same instance (number and component), and that instance keeps
    its own; a dynamic one does so if its value is the same. Only the content of an if block that is
    shown both before and after is kept. -/
inductive Keeps (mods : Mods) : Nat → Tpl → View → View → Prop where
  | nil {s v v'} : Keeps mods s .nil v v'
  | text {s e nx a b w w'} : Keeps mods s nx w w' → Keeps mods s (.text e nx) (.text a w) (.text b w')
  | elem {s ks nx v v' w w'} : Keeps mods s ks v v' → Keeps mods s nx w w' →
      Keeps mods s (.elem ks nx) (.elem v w) (.elem v' w')
  | ifKept {s e y nx v v' w w'} : Keeps mods s y v v' → Keeps mods s nx w w' →
      Keeps mods s (.ifb e y nx) (.ifb true v w) (.ifb true v' w')
  | ifOther {s e y nx a b v v' w w'} : (a && b) = false → Keeps mods s nx w w' →
      Keeps mods s (.ifb e y nx) (.ifb a v w) (.ifb b v' w')
  | static {s t as nx val n k p p' vs vs' b b' w w'} : isDynamic (compAt mods s) t = false →
      Keeps mods k (compAt mods k).tpl b b' → Keeps mods s nx w w' →
      Keeps mods s (.comp t as nx) (.inst val n k p vs b w) (.inst val n k p' vs' b' w')
  | same {s t as nx val n k p p' vs vs' b b' w w'} : isDynamic (compAt mods s) t = true →
      Keeps mods k (compAt mods k).tpl b b' → Keeps mods s nx w w' →
      Keeps mods s (.comp t as nx) (.inst val n k p vs b w) (.inst val n k p' vs' b' w')
  | nothing {s t as nx val w w'} : Keeps mods s nx w w' →
      Keeps mods s (.comp t as nx) (.none val w) (.none val w')
  | switched {s t as nx v v'} : isDynamic (compAt mods s) t = true → slotVal v ≠ slotVal v' →
      Keeps mods s nx v.next v'.next → Keeps mods s (.comp t as nx) v v'

theorem slotVal_block {mk : Mk} {v props n g m} (h : mkBlock mk v props n = some (g, m)) (w : View) :
    slotVal (g w) = some v ∧ (g w).next = w := by
  rcases mkBlock_ok h with ⟨_, rfl, _⟩ | h
  · exact ⟨rfl, rfl⟩
  · obtain ⟨k, i, rfl, _, rfl⟩ := mkComp_ok h; exact ⟨rfl, rfl⟩

/-- Update functions that keep instances. -/
def UpKeeps (mods : Mods) (up : Up) : Prop :=
  ∀ i k props vars body n j m l, Current mods k l (compAt mods k).tpl body →
    up i k props vars body n = some (j, m) → Keeps mods k (compAt mods k).tpl body j.body

theorem upComp_keeps {mods : Mods} {mk : Mk} {up : Up} (hup : UpKeeps mods up) {s l l0 t as nx n g m old w}
    (h0 : Current mods s l0 (.comp t as nx) old)
    (h : upComp mk up (isDynamic (compAt mods s) t) (targetVal s l t) (propsOf l as) old n = some (g, m))
    (hw : Keeps mods s nx old.next w) : Keeps mods s (.comp t as nx) old (g w) := by
  have fresh : isDynamic (compAt mods s) t = true → slotVal old ≠ some (targetVal s l t) →
      mkBlock mk (targetVal s l t) (propsOf l as) n = some (g, m) → Keeps mods s (.comp t as nx) old (g w) := by
    intro hd hne h
    obtain ⟨h1, h2⟩ := slotVal_block h w
    exact .switched hd (by rw [h1]; exact hne) (by rw [h2]; exact hw)
  cases h0 with
  | nothing hd hv hn =>
    simp only [upComp, hd, Bool.true_and] at h
    split at h
    · rename_i hs
      refine fresh hd ?_ h
      simp only [sameValue, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hs
      simp only [slotVal, ne_eq, Option.some.injEq]
      exact fun e => hs e.symm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact .nothing hw
  | dynamic hd hv hc hn =>
    simp only [upComp, hd, Bool.true_and] at h
    split at h
    · rename_i hs
      refine fresh hd ?_ h
      simp only [sameValue, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hs
      simp only [slotVal, ne_eq, Option.some.injEq]
      exact fun e => hs e.symm
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨j, m', h1, rfl, _⟩ := h
      exact .same hd (hup _ _ _ _ _ _ _ _ _ hc h1) hw
  | static hd _ hc hn =>
    simp only [upComp, hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨j, m', h1, rfl, _⟩ := h
    exact .static hd (hup _ _ _ _ _ _ _ _ _ hc h1) hw

theorem upView_keeps {mods : Mods} {mk : Mk} {up : Up} (hup : UpKeeps mods up) {s l l0} :
    ∀ {t old n v m}, Current mods s l0 t old →
      upView mk up (compAt mods s) s l t old n = some (v, m) → Keeps mods s t old v
  | .nil, _, _, _, _, _, _ => .nil
  | .text e nx, _, _, _, _, h0, h => by
    simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨w, m, h1, rfl, _⟩ := h
    cases h0 with
    | text h0 => exact .text (upView_keeps hup h0 h1)
  | .elem ks nx, _, _, _, _, h0, h => by
    cases h0 with
    | elem h01 h02 =>
      simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
      exact .elem (upView_keeps hup h01 h1) (upView_keeps hup h02 h2)
  | .ifb e y nx, _, _, _, _, h0, h => by
    cases h0 with
    | ifOn _ h01 h02 =>
      simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
      cases hc : toBool (eval l e) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h1
      · exact .ifOther rfl (upView_keeps hup h02 h2)
      · exact .ifKept (upView_keeps hup h01 h1) (upView_keeps hup h02 h2)
    | ifOff _ h02 =>
      simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨v, m, h1, w, m', h2, rfl, _⟩ := h
      exact .ifOther (by simp) (upView_keeps hup h02 h2)
  | .comp t as nx, _, _, _, _, h0, h => by
    simp only [upView, bind, Option.bind_eq_some_iff, pure, Prod.exists, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨g, m, h1, w, m', h2, rfl, _⟩ := h
    exact upComp_keeps hup h0 h1 (upView_keeps hup (next_current h0) h2)

theorem upInst_keeps (mods : Mods) (ev : Ev) : ∀ f, UpKeeps mods (upInst mods ev f)
  | 0 => by intro i k props vars body n j m l _ h; simp [upInst] at h
  | f + 1 => by
    intro i k props vars body n j m l h0 h
    simp only [upInst, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨v, m', h1, rfl, _⟩ := h
    exact upView_keeps (upInst_keeps mods ev f) h0 h1

/-- **An assignment replaces no instance of a static element** (legacy.svelte-component.static-elements,
    component.dynamic.static). In every state of an execution and for every assignment, to any variable
    of any instance: every component element that is static shows the instance that it showed before,
    with the same number and component, at every depth, unless an if block or a `svelte:component`
    around it removed it. -/
theorem step_keeps {mods : Mods} {f : Nat} {r r' : Root} {ev : Ev} (h : Run mods f r)
    (hs : step mods f r ev = some r') : Keeps mods 0 (compAt mods 0).tpl r.1.body r'.1.body :=
  upInst_keeps mods ev f _ _ _ _ _ _ _ _ _ (run_current h).2 hs

/-- `Fixed s t v v'`: the static component elements of the template `t` that are in no if block show the
    same instances in `v` and `v'`, and so do the templates of those instances. -/
inductive Fixed (mods : Mods) : Nat → Tpl → View → View → Prop where
  | nil {s v v'} : Fixed mods s .nil v v'
  | text {s e nx a b w w'} : Fixed mods s nx w w' → Fixed mods s (.text e nx) (.text a w) (.text b w')
  | elem {s ks nx v v' w w'} : Fixed mods s ks v v' → Fixed mods s nx w w' →
      Fixed mods s (.elem ks nx) (.elem v w) (.elem v' w')
  | ifb {s e y nx v v'} : Fixed mods s nx v.next v'.next → Fixed mods s (.ifb e y nx) v v'
  | dynamic {s t as nx v v'} : isDynamic (compAt mods s) t = true → Fixed mods s nx v.next v'.next →
      Fixed mods s (.comp t as nx) v v'
  | static {s t as nx val n k p p' vs vs' b b' w w'} : isDynamic (compAt mods s) t = false →
      Fixed mods k (compAt mods k).tpl b b' → Fixed mods s nx w w' →
      Fixed mods s (.comp t as nx) (.inst val n k p vs b w) (.inst val n k p' vs' b' w')

theorem Fixed.trans {mods s t v v'} (h : Fixed mods s t v v') :
    ∀ {v''}, Fixed mods s t v' v'' → Fixed mods s t v v'' := by
  induction h with
  | nil => intro _ _; exact .nil
  | text _ ih => intro _ h; cases h with | text h => exact .text (ih h)
  | elem _ _ i1 i2 => intro _ h; cases h with | elem h1 h2 => exact .elem (i1 h1) (i2 h2)
  | ifb _ ih => intro _ h; cases h with | ifb h => exact .ifb (ih h)
  | dynamic hd _ ih =>
    intro _ h
    cases h with
    | dynamic _ h => exact .dynamic hd (ih h)
    | static hd' _ _ => rw [hd] at hd'; cases hd'
  | static hd _ _ i1 i2 =>
    intro _ h
    cases h with
    | dynamic hd' _ => rw [hd] at hd'; cases hd'
    | static _ h1 h2 => exact .static hd (i1 h1) (i2 h2)

theorem Current.fixed {mods s l t v} (h : Current mods s l t v) : Fixed mods s t v v := by
  induction h with
  | nil => exact .nil
  | text _ ih => exact .text ih
  | elem _ _ i1 i2 => exact .elem i1 i2
  | ifOn _ _ _ _ i2 => exact .ifb i2
  | ifOff _ _ i2 => exact .ifb i2
  | nothing hd _ _ ih => exact .dynamic hd ih
  | dynamic hd _ _ _ _ ih => exact .dynamic hd ih
  | static hd _ _ _ i1 i2 => exact .static hd i1 i2

theorem Keeps.fixed {mods s t v v'} (h : Keeps mods s t v v') : ∀ {l}, Current mods s l t v →
    Fixed mods s t v v' := by
  induction h with
  | nil => intro _ _; exact .nil
  | text _ ih => intro _ c; cases c with | text c => exact .text (ih c)
  | elem _ _ i1 i2 => intro _ c; cases c with | elem c1 c2 => exact .elem (i1 c1) (i2 c2)
  | ifKept _ _ _ i2 => intro _ c; cases c with | ifOn _ _ c2 => exact .ifb (i2 c2)
  | ifOther _ _ i2 =>
    intro _ c
    cases c with
    | ifOn _ _ c2 => exact .ifb (i2 c2)
    | ifOff _ c2 => exact .ifb (i2 c2)
  | static hd _ _ i1 i2 =>
    intro _ c
    cases c with
    | dynamic hd' _ _ _ => rw [hd] at hd'; cases hd'
    | static _ _ c1 c2 => exact .static hd (i1 c1) (i2 c2)
  | same hd _ _ i1 i2 => intro _ c; exact .dynamic hd (i2 (next_current c))
  | nothing _ i2 =>
    intro _ c
    cases c with
    | nothing hd _ c2 => exact .dynamic hd (i2 c2)
  | switched hd _ _ i2 => intro _ c; exact .dynamic hd (i2 (next_current c))

theorem steps_run {mods : Mods} {f : Nat} : ∀ {evs : List Ev} {r r' : Root}, Run mods f r →
    steps mods f r evs = some r' → Run mods f r' ∧ Fixed mods 0 (compAt mods 0).tpl r.1.body r'.1.body
  | [], r, r', h, hs => by
    simp only [steps, Option.some.injEq] at hs
    subst hs
    exact ⟨h, (run_current h).2.fixed⟩
  | ev :: evs, r, r', h, hs => by
    simp only [steps, Option.bind_eq_some_iff] at hs
    obtain ⟨r1, h1, h2⟩ := hs
    obtain ⟨h3, h4⟩ := steps_run (evs := evs) (.step h h1) h2
    exact ⟨h3, ((step_keeps h h1).fixed (run_current h).2).trans h4⟩

/-- **A static element is never replaced** (legacy.svelte-component.static-elements). After any number of
    assignments, every static component element outside of the if blocks and `svelte:component` elements
    shows the instance with which it was created, of the component that the variable had then. -/
theorem static_never_replaced {mods : Mods} {f : Nat} {evs : List Ev} {r r' : Root}
    (h : mount mods f = some r) (hs : steps mods f r evs = some r') :
    Fixed mods 0 (compAt mods 0).tpl r.1.body r'.1.body :=
  (steps_run (.mount h) hs).2

/-- The case of one element at the start of the template of a legacy component. -/
theorem static_first {mods : Mods} {f : Nat} {evs : List Ev} {r r' : Root} {x : String} {as : List Attr}
    {nx : Tpl} (hl : (compAt mods 0).runes = false) (ht : (compAt mods 0).tpl = .comp (.name x) as nx)
    (h : mount mods f = some r) (hs : steps mods f r evs = some r') :
    ∃ k n p vs b w p' vs' b' w', lookOf r.1.vars r.1.props x = .comp k ∧
      r.1.body = .inst (.comp k) n k p vs b w ∧ r'.1.body = .inst (.comp k) n k p' vs' b' w' := by
  have h1 := static_never_replaced h hs
  rw [ht] at h1
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := by
    cases f with
    | zero => simp [mount, mkInst] at h
    | succ f => exact ⟨f, rfl⟩
  simp only [mount, mkInst, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨v, m, hv, rfl⟩ := h
  rw [ht] at hv
  obtain ⟨k, i, w, m', hk, _, rfl⟩ := static_instantiated hl hv
  generalize hb : r'.1.body = b' at h1
  cases h1 with
  | dynamic hd _ => simp [isDynamic, hl] at hd
  | static _ _ _ => exact ⟨k, _, _, _, _, _, _, _, _, _, hk, rfl, rfl⟩

/-! ## svelte:self -/

/-- The template of component `k` with a component element that imports component `k` in place of each
    `svelte:self`. -/
def noSelfT (k : Nat) : Tpl → Tpl
  | .nil => .nil
  | .text e nx => .text e (noSelfT k nx)
  | .elem ks nx => .elem (noSelfT k ks) (noSelfT k nx)
  | .ifb e y nx => .ifb e (noSelfT k y) (noSelfT k nx)
  | .comp .self as nx => .comp (.imp k) as (noSelfT k nx)
  | .comp t as nx => .comp t as (noSelfT k nx)

/-- The program without `svelte:self`. -/
def noSelf (mods : Mods) : Mods := mods.mapIdx fun k c => { c with tpl := noSelfT k c.tpl }

theorem compAt_noSelf (mods : Mods) (k : Nat) :
    compAt (noSelf mods) k = { compAt mods k with tpl := noSelfT k (compAt mods k).tpl } := by
  unfold compAt noSelf
  rw [List.getElem?_mapIdx]
  cases mods[k]? with
  | none => rfl
  | some c => rfl

theorem isDynamic_tpl (c : Comp) (T : Tpl) (t : Target) : isDynamic { c with tpl := T } t = isDynamic c t := by
  cases t <;> rfl

theorem mkView_noSelf (mk : Mk) (c : Comp) (T : Tpl) (s : Nat) (l : Look) :
    ∀ t n, mkView mk { c with tpl := T } s l (noSelfT s t) n = mkView mk c s l t n
  | .nil, _ => rfl
  | .text e nx, n => by simp only [noSelfT, mkView, mkView_noSelf mk c T s l nx]
  | .elem ks nx, n => by simp only [noSelfT, mkView, mkView_noSelf mk c T s l ks, mkView_noSelf mk c T s l nx]
  | .ifb e y nx, n => by simp only [noSelfT, mkView, mkView_noSelf mk c T s l y, mkView_noSelf mk c T s l nx]
  | .comp t as nx, n => by
    cases t <;> simp only [noSelfT, mkView, mkView_noSelf mk c T s l nx, isDynamic, targetVal] <;> rfl

theorem upView_noSelf (mk : Mk) (up : Up) (c : Comp) (T : Tpl) (s : Nat) (l : Look) :
    ∀ t v n, upView mk up { c with tpl := T } s l (noSelfT s t) v n = upView mk up c s l t v n
  | .nil, _, _ => rfl
  | .text e nx, _, n => by simp only [noSelfT, upView, upView_noSelf mk up c T s l nx]
  | .elem ks nx, v, n => by
    cases v <;> simp only [noSelfT, upView, upView_noSelf mk up c T s l ks, upView_noSelf mk up c T s l nx]
  | .ifb e y nx, v, n => by
    cases v <;> simp only [noSelfT, upView, upView_noSelf mk up c T s l y, upView_noSelf mk up c T s l nx,
      mkView_noSelf mk c T s l y]
  | .comp t as nx, v, n => by
    cases t <;> simp only [noSelfT, upView, upView_noSelf mk up c T s l nx, isDynamic, targetVal]

theorem ssrTpl_noSelf (sr : Ssr) (c : Comp) (T : Tpl) (s : Nat) (l : Look) :
    ∀ t n, ssrTpl sr { c with tpl := T } s l (noSelfT s t) n = ssrTpl sr c s l t n
  | .nil, _ => rfl
  | .text e nx, n => by simp only [noSelfT, ssrTpl, ssrTpl_noSelf sr c T s l nx]
  | .elem ks nx, n => by simp only [noSelfT, ssrTpl, ssrTpl_noSelf sr c T s l ks, ssrTpl_noSelf sr c T s l nx]
  | .ifb e y nx, n => by simp only [noSelfT, ssrTpl, ssrTpl_noSelf sr c T s l y, ssrTpl_noSelf sr c T s l nx]
  | .comp t as nx, n => by
    cases t <;> simp only [noSelfT, ssrTpl, ssrTpl_noSelf sr c T s l nx, isDynamic, targetVal] <;> rfl

theorem mkInst_noSelf (mods : Mods) : ∀ f, mkInst (noSelf mods) f = mkInst mods f
  | 0 => rfl
  | f + 1 => by
    funext k props n
    simp only [mkInst, compAt_noSelf, mkInst_noSelf mods f, mkView_noSelf]

theorem upInst_noSelf (mods : Mods) (ev : Ev) : ∀ f, upInst (noSelf mods) ev f = upInst mods ev f
  | 0 => rfl
  | f + 1 => by
    funext i k props vars body n
    simp only [upInst, compAt_noSelf, mkInst_noSelf mods f, upInst_noSelf mods ev f, upView_noSelf]

theorem ssrInst_noSelf (mods : Mods) : ∀ f, ssrInst (noSelf mods) f = ssrInst mods f
  | 0 => rfl
  | f + 1 => by
    funext k props n
    simp only [ssrInst, compAt_noSelf, ssrInst_noSelf mods f, ssrTpl_noSelf]

theorem noSelf_no_self (k : Nat) : ∀ t : Tpl, ∀ as nx, noSelfT k t ≠ .comp .self as nx := by
  intro t as nx
  cases t with
  | comp t _ _ => cases t <;> simp [noSelfT]
  | _ => simp [noSelfT]

/-- **svelte:self is a component element that names the containing component** (legacy.svelte-self.render).
    For every program, replacing each `svelte:self` by a component element that imports the component in
    which it is written, with the same attributes, changes nothing: `mount`, every later state after any
    sequence of assignments, and server rendering are the same (the same instances, props, variables and
    HTML). -/
theorem self_eq_component (mods : Mods) (f : Nat) :
    mount (noSelf mods) f = mount mods f ∧
      (∀ r evs, steps (noSelf mods) f r evs = steps mods f r evs) ∧ ssr (noSelf mods) f = ssr mods f := by
  refine ⟨by simp only [mount, mkInst_noSelf], ?_, by simp only [ssr, ssrInst_noSelf]⟩
  intro r evs
  induction evs generalizing r with
  | nil => rfl
  | cons ev evs ih => simp only [steps, step, upInst_noSelf, ih]

/-- **The instance of svelte:self** (legacy.svelte-self.render): in every template that shows what it must
    show, so in every live instance after `mount` and after every sequence of assignments (`run_current`), a
    `svelte:self` element of component `s` shows an instance of `s` itself, with the props that its
    attributes give for the current values. -/
theorem self_current {mods s l as nx v} (h : Current mods s l (.comp .self as nx) v) :
    ∃ n vars body w, v = .inst (.comp s) n s (propsOf l as) vars body w ∧
      Current mods s (lookOf vars (propsOf l as)) (compAt mods s).tpl body := by
  cases h with
  | nothing hd _ _ => cases hd
  | dynamic hd _ _ _ => cases hd
  | static _ ht hc _ =>
    have := ht (fun x h => by cases h)
    simp only [targetVal, Val.comp.injEq] at this
    subst this
    exact ⟨_, _, _, _, rfl, hc⟩

/-- `svelte:self` instantiates the containing component with the props of its attributes. -/
theorem self_created {mk : Mk} {c : Comp} {s : Nat} {l : Look} {as : List Attr} {nx : Tpl} {n : Nat}
    {v : View} {m : Nat} (h : mkView mk c s l (.comp .self as nx) n = some (v, m)) :
    ∃ i w m', mk s (propsOf l as) (n + 1) = some (i, m') ∧
      v = .inst (.comp s) n s i.props i.vars i.body w := by
  simp only [mkView, isDynamic, targetVal, bind, Option.bind_eq_some_iff, pure, Prod.exists,
    Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨g, m1, h1, w, m2, _, rfl, _⟩ := h
  obtain ⟨k, i, hv, hi, rfl⟩ := mkComp_ok h1
  cases hv
  exact ⟨i, w, m1, hi, rfl⟩

end SvelteLegacy.Pkg91AnnexBLegacy13.Dyn
