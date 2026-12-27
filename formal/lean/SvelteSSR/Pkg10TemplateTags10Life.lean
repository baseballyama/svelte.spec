/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: the life of a rendered raw snippet.

  * `Made`, `rawNew_ok`: what RenderRawSnippet creates, and the events `births` that it causes, in order;
  * `Led`: a step of a run destroys some rendered raw snippets and creates others; its events are exactly the
    `births` of the new ones and the `deaths` of the others;
  * `mount_led`, `update_led`: instantiation, hydration and the block effects of a flush are such steps;
  * `pL_ok`: the user effects of a flush call neither the function, nor `render`, nor `setup`;
  * `Inv`, `reach_inv`: over a whole run, the events of every rendered raw snippet are its births, and after
    them its deaths exactly when it has been destroyed.

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg10TemplateTags10

namespace SvelteSSR.Pkg10TemplateTags10

open SvelteRender (R Err)
open SvelteRender.Pkg10TemplateTags06 (Rd Sg Res Bnd Env Ops bndVal envLook eval Param paramScope itemEnvs lift
  lift_ok)
open SvelteStatic.Pkg00Front09 (rawInsert trim SingleElement raw_new)

set_option autoImplicit false

variable {V : Type}

/-! ## The creation of a rendered raw snippet -/

/-- What the creation of a rendered raw snippet does, in order: the call of the function with its getters;
    `render`, the warning if there is one and the insertion, or when hydrating the adoption; and the call of
    `setup`, when the object has one. (sec-renderrawsnippet) -/
def births (b : Born V) : List (Ev V) :=
  .call b.id b.n ::
    (if b.hyd then [.adopt b.id b.el]
      else .render b.id :: ((if b.warned then [.warn b.id] else []) ++
        (if b.first.isSome then [.insert b.id b.anchor] else []))) ++
    (match b.su with
      | some s => [.setup b.id ⟨b.el, b.first, if b.hyd || b.first.isSome then some b.anchor else none⟩ s.say]
      | none => [])

/-- What its destruction does: the teardown functions of its effects, and the one that `setup` returned. -/
def deaths (r : RawIn V) : List (Ev V) := halts r.b.id 0 r.effs ++ stopOf r.b

section
variable (O : Ops V) (P : Prog V)

/-- `r` is what RenderRawSnippet creates with the values `σ` of the state cells, for the arguments `args` of a
    render tag in the scope `tag`, with the anchor `a` (sec-renderrawsnippet). `srv` are the nodes of the
    server-rendered DOM when hydrating. -/
structure Made (σ : List V) (tag : Env V) (a : Nat) (args : List (Rd V V)) (fn : RawFn V)
    (srv : Option (Nat × List Hn)) (r : RawIn V) : Prop where
  anchor : r.b.anchor = a
  env : r.b.env = getterScope tag args P.root
  n : r.b.n = args.length
  hyd : r.b.hyd = srv.isSome
  obj : ∃ obj, (eval O σ r.b.env (fn (getters args.length))).2 = .ok obj ∧
    (match (srv : Option (Nat × List Hn)) with
      | some (e, ns) => r.b.el = e ∧ r.b.first = ns.head? ∧ r.b.warned = false
      | none => r.b.el = r.b.id ∧ ∃ html, (eval O σ r.b.env obj.render).2 = .ok html ∧
          r.b.first = (parseHtml (trim html)).head? ∧
          (r.b.warned = true ↔ P.dev = true ∧ ¬ SingleElement html)) ∧
    (match obj.setup with
      | none => r.b.su = none ∧ r.node = r.b.first ∧ r.effs = []
      | some f => ∃ su, r.b.su = some su ∧
          (eval O σ r.b.env (f ⟨r.b.el, r.b.first,
            if r.b.hyd || r.b.first.isSome then some r.b.anchor else none⟩)).2 = .ok su ∧
          r.node = r.b.first.map su.edit ∧ r.effs = su.effs.map (·, none))

end

variable {O : Ops V} {P : Prog V}

theorem rawInsert_first (dev : Bool) (html : Str) : (rawInsert dev html).1 = (parseHtml (trim html)).head? := by
  unfold rawInsert; split <;> rename_i h <;> simp [h]

theorem rawInsert_warns (dev : Bool) (html : Str) :
    ((rawInsert dev html).2 = [] ∧ ¬ (dev = true ∧ ¬ SingleElement html)) ∨
      ((rawInsert dev html).2 = ["invalid_raw_snippet_render"] ∧ dev = true ∧ ¬ SingleElement html) := by
  by_cases h : dev = true ∧ ¬ SingleElement html
  · exact .inr ⟨(raw_new dev html).1 h, h⟩
  · exact .inl ⟨(raw_new dev html).2 h, h⟩

theorem rawNew_ok {σ : List V} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V}
    {srv : Option (Nat × List Hn)} {st st' : St V} {r : RawIn V}
    (h : rawNew O σ P tag a args fn srv st = .ok (r, st')) :
    Made O P σ tag a args fn srv r ∧ r.b.id = st.next ∧ st'.next = st.next + 1 ∧
      st'.log = st.log ++ births r.b := by
  simp only [rawNew] at h
  obtain ⟨obj, h1, h⟩ := SvelteRender.E.bind_ok h
  have h1 := lift_ok h1
  obtain ⟨⟨e, first, warned, par, evs⟩, h2, h⟩ := SvelteRender.E.bind_ok h
  -- the element
  have key : evs = (if srv.isSome then [.adopt st.next e] else .render st.next ::
        ((if warned then [.warn st.next] else []) ++ (if first.isSome then [.insert st.next a] else []))) ∧
      nextOf e par = (if srv.isSome || first.isSome then some a else none) ∧
      (match (srv : Option (Nat × List Hn)) with
        | some (e', ns) => e = e' ∧ first = ns.head? ∧ warned = false
        | none => e = st.next ∧ ∃ html, (eval O σ (getterScope tag args P.root) obj.render).2 = .ok html ∧
            first = (parseHtml (trim html)).head? ∧ (warned = true ↔ P.dev = true ∧ ¬ SingleElement html)) := by
    cases srv with
    | some s =>
      obtain ⟨e', ns⟩ := s
      simp only [element, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
      simp [nextOf]
    | none =>
      simp only [element] at h2
      obtain ⟨html, h3, h2⟩ := SvelteRender.E.bind_ok h2
      have h3 := lift_ok h3
      have h2 := SvelteRender.E.pure_ok h2
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
      have hf := rawInsert_first P.dev html
      refine ⟨?_, ?_, rfl, html, h3, hf, ?_⟩
      · rcases rawInsert_warns P.dev html with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
          cases hr : (rawInsert P.dev html).1 <;> simp [h4]
      · cases hr : (rawInsert P.dev html).1 <;> simp [insertBefore, nextOf]
      · rcases rawInsert_warns P.dev html with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · simp only [h4, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff]; exact h5
        · simp only [h4, List.isEmpty_cons, Bool.not_false, true_iff]; exact h5
  obtain ⟨k1, k2, k3⟩ := key
  cases hs : obj.setup with
  | none =>
    simp only [hs] at h
    cases SvelteRender.E.pure_ok h
    refine ⟨⟨rfl, rfl, rfl, rfl, obj, h1, ?_, ?_⟩, rfl, rfl, ?_⟩
    · cases srv <;> exact k3
    · simp [hs]
    · simp only [births, k1]; simp
  | some f =>
    simp only [hs] at h
    obtain ⟨su, h4, h⟩ := SvelteRender.E.bind_ok h
    have h4 := lift_ok h4
    cases SvelteRender.E.pure_ok h
    refine ⟨⟨rfl, rfl, rfl, rfl, obj, h1, ?_, ?_⟩, rfl, rfl, ?_⟩
    · cases srv <;> exact k3
    · simp only [hs]
      exact ⟨su, rfl, by rw [← k2]; exact h4, rfl, rfl⟩
    · simp only [births, k1, k2]; simp

/-! ## Steps -/

/-- A step creates or destroys a rendered raw snippet. -/
inductive Act (V : Type) where
  | born (r : RawIn V)
  | dead (r : RawIn V)

/-- The rendered raw snippet of an act. -/
def Act.r : Act V → RawIn V
  | .born r | .dead r => r
/-- The events of an act. -/
def Act.evs : Act V → List (Ev V)
  | .born r => births r.b
  | .dead r => deaths r

/-- The rendered raw snippets that the acts create. -/
def borns : List (Act V) → List (RawIn V)
  | [] => []
  | .born r :: as => r :: borns as
  | .dead _ :: as => borns as
/-- The rendered raw snippets that the acts destroy. -/
def deads : List (Act V) → List (RawIn V)
  | [] => []
  | .born _ :: as => deads as
  | .dead r :: as => r :: deads as

theorem borns_append : ∀ a b : List (Act V), borns (a ++ b) = borns a ++ borns b
  | [], _ => rfl
  | .born r :: as, b => by simp [borns, borns_append as b]
  | .dead r :: as, b => by simp [borns, borns_append as b]
theorem deads_append : ∀ a b : List (Act V), deads (a ++ b) = deads a ++ deads b
  | [], _ => rfl
  | .born r :: as, b => by simp [deads, deads_append as b]
  | .dead r :: as, b => by simp [deads, deads_append as b]

/-- Different numbers, all from `a` up to `b`. -/
def Fresh (a b : Nat) (l : List (RawIn V)) : Prop :=
  a ≤ b ∧ (l.map (·.b.id)).Nodup ∧ ∀ r ∈ l, a ≤ r.b.id ∧ r.b.id < b

/-- From `st` to `st'`, the rendered raw snippets `xs` became `xs'`: some of `xs` were destroyed, and new ones,
    which satisfy `B`, were created; the events are exactly those of these acts. -/
def Led (B : RawIn V → Prop) (st st' : St V) (xs xs' : List (RawIn V)) : Prop :=
  ∃ acts : List (Act V), st'.log = st.log ++ acts.flatMap Act.evs ∧
    (xs' ++ deads acts).Perm (xs ++ borns acts) ∧ (∀ r ∈ deads acts, r ∈ xs) ∧
    Fresh st.next st'.next (borns acts) ∧ ∀ r ∈ borns acts, B r

theorem Led.same {B : RawIn V → Prop} {st st' : St V} (h : st'.log = st.log) (hn : st.next ≤ st'.next)
    (xs : List (RawIn V)) : Led B st st' xs xs :=
  ⟨[], by simp [h], .refl _, by simp [deads], ⟨hn, by simp [borns], by simp [borns]⟩, by simp [borns]⟩

theorem Led.seq {B : RawIn V → Prop} {st st1 st2 : St V} {a a' b b' : List (RawIn V)}
    (h1 : Led B st st1 a a') (h2 : Led B st1 st2 b b') : Led B st st2 (a ++ b) (a' ++ b') := by
  obtain ⟨l1, a1, a2, a3, ⟨a4, a5, a6⟩, a7⟩ := h1
  obtain ⟨l2, b1, b2, b3, ⟨b4, b5, b6⟩, b7⟩ := h2
  refine ⟨l1 ++ l2, by simp [b1, a1], ?_, ?_, ⟨Nat.le_trans a4 b4, ?_, ?_⟩, ?_⟩
  · rw [borns_append, deads_append]
    have h := a2.append b2
    refine (List.Perm.trans ?_ h).trans ?_
    · simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  · intro r hr
    rw [deads_append] at hr
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ (a3 r h)
    · exact List.mem_append_right _ (b3 r h)
  · rw [borns_append, List.map_append, List.nodup_append]
    refine ⟨a5, b5, ?_⟩
    intro x hx y hy hxy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    have := (a6 r hr).2; have := (b6 s hs).1; omega
  · intro r hr
    rw [borns_append] at hr
    rcases List.mem_append.mp hr with h | h
    · have := a6 r h; omega
    · have := b6 r h; omega
  · intro r hr
    rw [borns_append] at hr
    exact (List.mem_append.mp hr).elim (a7 r) (b7 r)

/-- Something is created, and then something else, which it replaces, is destroyed. -/
theorem Led.swap {B : RawIn V → Prop} {st st1 st2 : St V} {a b : List (RawIn V)}
    (h1 : Led B st st1 [] b) (h2 : Led B st1 st2 a []) : Led B st st2 a b := by
  simpa using h1.seq h2

theorem Led.new {B : RawIn V → Prop} {st st' : St V} {r : RawIn V} (h1 : r.b.id = st.next)
    (h2 : st'.next = st.next + 1) (h3 : st'.log = st.log ++ births r.b) (h4 : B r) : Led B st st' [] [r] :=
  ⟨[.born r], by simp [h3, Act.evs], by simp [borns, deads], by simp [deads],
    ⟨by omega, by simp [borns], by simp [borns]; omega⟩, by simpa [borns] using h4⟩

/-- A later first number. -/
theorem Led.from {B : RawIn V → Prop} {st0 st st' : St V} {xs xs' : List (RawIn V)} (hl : st.log = st0.log)
    (hn : st0.next ≤ st.next) (h : Led B st st' xs xs') : Led B st0 st' xs xs' := by
  obtain ⟨l1, a1, a2, a3, ⟨a4, a5, a6⟩, a7⟩ := h
  exact ⟨l1, by rw [a1, hl], a2, a3, ⟨Nat.le_trans hn a4, a5, fun r hr => by have := a6 r hr; omega⟩, a7⟩

theorem rawsL_append : ∀ a b : List (In V), rawsL (a ++ b) = rawsL a ++ rawsL b
  | [], _ => rfl
  | x :: a, b => by simp [rawsL, rawsL_append a b]

mutual
theorem stops_deaths : ∀ x : In V, stops x = (raws x).flatMap deaths
  | .text _ _ => rfl
  | .el _ _ _ _ ks => by rw [stops, raws, stopsL_deaths ks]
  | .blk _ ks => by rw [stops, raws, stopsL_deaths ks]
  | .tag _ _ ks => by rw [stops, raws, stopsL_deaths ks]
  | .fr _ ks => by rw [stops, raws, stopsL_deaths ks]
  | .raw r => by simp [stops, raws, deaths]
theorem stopsL_deaths : ∀ xs : List (In V), stopsL xs = (rawsL xs).flatMap deaths
  | [] => rfl
  | x :: xs => by rw [stopsL, rawsL, stops_deaths x, stopsL_deaths xs, List.flatMap_append]
end

/-- The destruction of instances: exactly the deaths of the raw snippets in them. -/
theorem Led.destroy {B : RawIn V → Prop} (st : St V) (xs : List (In V)) :
    Led B st (st.destroy xs) (rawsL xs) [] := by
  have hd : ∀ l : List (RawIn V), deads (l.map Act.dead) = l ∧ borns (l.map Act.dead) = [] ∧
      (l.map Act.dead).flatMap Act.evs = l.flatMap deaths := by
    intro l; induction l with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons r l ih => exact ⟨by simp [deads, ih.1], by simp [borns, ih.2.1], by simp [Act.evs, ih.2.2]⟩
  obtain ⟨h1, h2, h3⟩ := hd (rawsL xs)
  exact ⟨(rawsL xs).map .dead, by rw [h3, ← stopsL_deaths]; rfl, by simp [h1, h2], by simp [h1],
    ⟨Nat.le_refl _, by simp [h2], by simp [h2]⟩, by simp [h2]⟩

/-! ## Instantiation and hydration -/

theorem uncons_some {ds : Option (List Sv)} {d : Option Sv} {ds' : Option (List Sv)}
    (h : uncons (V := V) ds = .ok (d, ds')) : d.isSome = ds.isSome ∧ ds'.isSome = ds.isSome := by
  unfold uncons at h; split at h <;> cases h <;> exact ⟨rfl, rfl⟩
theorem takeText_ok {d : Option Sv} {st st' : St V} {id : Nat} (h : takeText d st = .ok (id, st')) :
    st'.log = st.log ∧ st.next ≤ st'.next := by
  unfold takeText at h; split at h <;> cases h
  · exact ⟨rfl, Nat.le_succ _⟩
  · exact ⟨rfl, Nat.le_refl _⟩
theorem takeEl_ok {tag : String} {d : Option Sv} {st st' : St V} {id : Nat} {ds : Option (List Sv)}
    (h : takeEl tag d st = .ok (id, ds, st')) :
    st'.log = st.log ∧ st.next ≤ st'.next ∧ ds.isSome = d.isSome := by
  unfold takeEl at h; split at h
  · cases h; exact ⟨rfl, Nat.le_succ _, rfl⟩
  · split at h <;> cases h; exact ⟨rfl, Nat.le_refl _, rfl⟩
  · cases h
theorem takeGrp_some {d : Option Sv} {ds : Option (List Sv)} (h : takeGrp (V := V) d = .ok ds) :
    ds.isSome = d.isSome := by
  unfold takeGrp at h; split at h <;> cases h <;> rfl
theorem takeRaw_some {ds : Option (List Sv)} {s : Option (Nat × List Hn)} (h : takeRaw (V := V) ds = .ok s) :
    s.isSome = ds.isSome := by
  unfold takeRaw at h; split at h <;> cases h <;> rfl

/-- The rendered raw snippets that a step creates with the values `σ` of the state cells; `h` says whether it is a
    hydration. -/
def New (O : Ops V) (P : Prog V) (σ : List V) (h : Bool) (r : RawIn V) : Prop :=
  r.b.hyd = h ∧ ∃ tag a args fn srv, Made O P σ tag a args fn srv r

theorem mount_led (σ : List V) (hb : Bool) (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (ds : Option (List Sv)) (st st' : St V) (xs : List (In V)),
      ds.isSome = hb → mL O σ P n env ns ds st = .ok (xs, st') → Led (New O P σ hb) st st' [] (rawsL xs)) ∧
    (∀ (env : Env V) (nd : Nd V) (d : Option Sv) (st st' : St V) (x : In V),
      d.isSome = hb → mN O σ P n env nd d st = .ok (x, st') → Led (New O P σ hb) st st' [] (raws x)) ∧
    (∀ (env : Env V) (a : Nat) (s : Def V (Nd V)) (args : List (Rd V V)) (ds : Option (List Sv)) (st st' : St V)
      (xs : List (In V)), ds.isSome = hb → mT O σ P n env a s args ds st = .ok (xs, st') →
      Led (New O P σ hb) st st' [] (rawsL xs)) ∧
    (∀ (es : List (Env V)) (ns : List (Nd V)) (ds : Option (List Sv)) (st st' : St V) (xs : List (In V)),
      ds.isSome = hb → mFs O σ P n es ns ds st = .ok (xs, st') → Led (New O P σ hb) st st' [] (rawsL xs)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mT, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns ds st st' xs hd h => ?_, fun env nd d st st' x hd h => ?_,
      fun env a s args ds st st' xs hd h => ?_, fun es ns ds st st' xs hd h => ?_⟩
    · cases ns with
      | nil =>
        simp only [mL] at h
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact .same rfl (Nat.le_refl _) _
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨d, ds'⟩, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        obtain ⟨k1, k2⟩ := uncons_some h0
        exact (i2 _ _ _ _ _ _ (k1.trans hd) h1).seq (i1 _ _ _ _ _ _ (k2.trans hd) h2)
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨id, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .same (takeText_ok h1).1 (takeText_ok h1).2 _
      | el tag acts kids =>
        simp only [mN] at h
        obtain ⟨⟨id, ds, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        obtain ⟨k1, k2, k3⟩ := takeEl_ok h1
        exact .from k1 k2 (i1 _ _ _ _ _ _ (k3.trans hd) h2)
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨ds, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simpa [raws, rawsL] using i1 _ _ _ _ _ _ ((takeGrp_some h1).trans hd) h2
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨ds, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact i4 _ _ _ _ _ _ ((takeGrp_some h1).trans hd) h2
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨ds, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨r, _, h⟩ := SvelteRender.E.bind_ok h
        cases r with
        | none =>
          obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h; exact Led.same (st := st) (st' := st.anchor) rfl (Nat.le_succ _) _
        | some r =>
          obtain ⟨i, s⟩ := r
          obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          exact Led.from (st0 := st) (st := st.anchor) rfl (Nat.le_succ _) (i3 _ _ _ _ _ _ _ _ ((takeGrp_some h1).trans hd) h2)
    · cases s with
      | block ps body =>
        simp only [mT] at h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        simpa [raws, rawsL] using i1 _ _ _ _ _ _ hd h2
      | raw fn =>
        simp only [mT] at h
        obtain ⟨srv, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨r, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        obtain ⟨k1, k2, k3, k4⟩ := rawNew_ok h2
        exact .new k2 k3 k4 ⟨k1.hyd.trans ((takeRaw_some h1).trans hd), _, _, _, _, _, k1⟩
    · cases es with
      | nil =>
        simp only [mFs] at h
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact .same rfl (Nat.le_refl _) _
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨d, ds'⟩, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨g, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        obtain ⟨k1, k2⟩ := uncons_some h0
        exact (i1 _ _ _ _ _ _ ((takeGrp_some h1).trans (k1.trans hd)) h2).seq (i4 _ _ _ _ _ _ (k2.trans hd) h3)

/-! ## The block effects of a flush -/

theorem uB_ok {σ : List V} {n : Nat} {ns : List (Nd V)} {xs xs' : List (In V)} {st st' : St V}
    (h : uB O σ P (n + 1) ns xs st = .ok (xs', st')) : ∃ env ks, xs = [.fr env ks] ∧
      ∃ ks', uL O σ P n env ns ks st = .ok (ks', st') ∧ xs' = [.fr env ks'] := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp only [uB] at h; cases h
  · cases x <;> simp only [uB] at h <;> try cases h
    obtain ⟨⟨ks', st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact ⟨_, _, rfl, _, h1, rfl⟩
  · cases x <;> (unfold uB at h; cases h)

theorem update_led (σ : List V) (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uL O σ P n env ns xs st = .ok (xs', st') → Led (New O P σ false) st st' (rawsL xs) (rawsL xs')) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V),
      uN O σ P n env nd x st = .ok (x', st') → Led (New O P σ false) st st' (raws x) (raws x')) ∧
    (∀ (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uB O σ P n ns xs st = .ok (xs', st') → Led (New O P σ false) st st' (rawsL xs) (rawsL xs')) ∧
    (∀ (es : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      uFs O σ P n es ns xs st = .ok (xs', st') → Led (New O P σ false) st st' (rawsL xs) (rawsL xs')) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [uL, uN, uB, uFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns xs xs' st st' h => ?_, fun env nd x x' st st' h => ?_,
      fun ns xs xs' st st' h => ?_, fun es ns xs xs' st st' h => ?_⟩
    · cases ns <;> cases xs <;> simp only [uL] at h
      · cases h; exact .same rfl (Nat.le_refl _) _
      · cases h
      · cases h
      · obtain ⟨⟨x, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact (i2 _ _ _ _ _ _ h1).seq (i1 _ _ _ _ _ _ h2)
    · unfold uN at h
      split at h
      · obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .same rfl (Nat.le_refl _) _
      · obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact i1 _ _ _ _ _ _ h1
      · obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        generalize (if O.truthy v then 1 else 0) = key' at h
        split at h
        · obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          exact i3 _ _ _ _ _ h1
        · obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          simp only [raws, rawsL, List.append_nil]
          exact ((mount_led σ false n).1 _ _ _ _ _ _ rfl h1).swap (Led.destroy st1 _)
      · obtain ⟨v, _, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact i4 _ _ _ _ _ _ h1
      · obtain ⟨r, _, h⟩ := SvelteRender.E.bind_ok h
        cases r with
        | none =>
          cases SvelteRender.E.pure_ok h
          exact .destroy _ _
        | some r =>
          obtain ⟨i, s⟩ := r
          simp only at h
          split at h
          · cases s with
            | block ps body =>
              obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
              cases SvelteRender.E.pure_ok h
              exact i3 _ _ _ _ _ h1
            | raw fn => cases SvelteRender.E.pure_ok h; exact .same rfl (Nat.le_refl _) _
          · obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
            cases SvelteRender.E.pure_ok h
            exact ((mount_led σ false n).2.2.1 _ _ _ _ _ _ _ _ rfl h1).swap (Led.destroy st1 _)
      · cases h
    · obtain ⟨env, ks, rfl, ks', h1, rfl⟩ := uB_ok h
      simpa [raws, rawsL] using i1 _ _ _ _ _ _ h1
    · cases es with
      | nil => simp only [uFs] at h; cases h; exact .destroy _ _
      | cons e es =>
        cases xs with
        | nil => simp only [uFs] at h; exact (mount_led σ false n).2.2.2 _ _ _ _ _ _ rfl h
        | cons x xs =>
          cases x <;> simp only [uFs] at h <;> try cases h
          obtain ⟨⟨ks, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          exact (i1 _ _ _ _ _ _ h1).seq (i4 _ _ _ _ _ _ h2)

/-! ## The user effects of a flush -/

/-- The number of the rendered raw snippet that an event is about. -/
def Ev.id : Ev V → Nat
  | .call i _ | .render i | .warn i | .insert i _ | .adopt i _ | .setup i _ _ | .stop i _ | .run i _ _
  | .halt i _ _ => i

/-- The events that are not about an effect that `setup` created. -/
def Ev.life : Ev V → Bool
  | .run .. | .halt .. => false
  | _ => true

section
variable [DecidableEq V]

theorem runEff_ok {σ : List V} {id k : Nat} {env : Env V} {node node' : Option Hn}
    {e e' : Rd V (Op V) × Option (List (Sg V) × Op V)} {l : List (Ev V)}
    (h : runEff O σ id k env node e = .ok (e', node', l)) : ∀ x ∈ l, x.id = id ∧ x.life = false := by
  obtain ⟨e, s⟩ := e
  cases s with
  | none =>
    simp only [runEff] at h
    obtain ⟨o, _, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    simp [Ev.id, Ev.life]
  | some s =>
    obtain ⟨t, w⟩ := s
    simp only [runEff] at h
    split at h
    · cases h; simp
    · obtain ⟨o, _, h⟩ := SvelteRender.E.bind_ok h
      cases SvelteRender.E.pure_ok h
      cases w.stop <;> simp [Ev.id, Ev.life]

theorem runEffs_ok {σ : List V} {id : Nat} {env : Env V} : ∀ {es es' : List (Rd V (Op V) × Option (List (Sg V) × Op V))}
    {k : Nat} {node node' : Option Hn} {l : List (Ev V)},
    runEffs O σ id env k node es = .ok (es', node', l) → ∀ x ∈ l, x.id = id ∧ x.life = false
  | [], _, _, _, _, _, h => by simp only [runEffs] at h; cases h; simp
  | e :: es, _, k, node, _, _, h => by
    simp only [runEffs] at h
    obtain ⟨⟨e1, node1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨es1, node2, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact runEff_ok h1 x hx
    · exact runEffs_ok h2 x hx

/-- What the user effects of a flush do: nothing is created or destroyed, and every event is about an effect
    of a rendered raw snippet of the instance. -/
def OnlyEffects (rs rs' : List (RawIn V)) (l : List (Ev V)) : Prop :=
  rs'.map (·.b) = rs.map (·.b) ∧ ∀ x ∈ l, x.life = false ∧ ∃ r ∈ rs, x.id = r.b.id

mutual
theorem pN_ok {σ : List V} : ∀ {x x' : In V} {l : List (Ev V)}, pN O σ x = .ok (x', l) →
    OnlyEffects (raws x) (raws x') l
  | .text _ _, _, _, h => by simp only [pN] at h; cases h; exact ⟨rfl, by simp⟩
  | .el _ _ _ _ ks, _, _, h | .blk _ ks, _, _, h | .tag _ _ ks, _, _, h | .fr _ ks, _, _, h => by
    simp only [pN] at h
    obtain ⟨⟨ks', l'⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact pL_ok h1
  | .raw r, _, _, h => by
    simp only [pN] at h
    obtain ⟨⟨es, node, l'⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact ⟨by simp [raws], fun x hx => ⟨(runEffs_ok h1 x hx).2, r, by simp [raws], (runEffs_ok h1 x hx).1⟩⟩
theorem pL_ok {σ : List V} : ∀ {xs xs' : List (In V)} {l : List (Ev V)}, pL O σ xs = .ok (xs', l) →
    OnlyEffects (rawsL xs) (rawsL xs') l
  | [], _, _, h => by simp only [pL] at h; cases h; exact ⟨rfl, by simp⟩
  | x :: xs, _, _, h => by
    simp only [pL] at h
    obtain ⟨⟨x1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨xs1, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨a1, a2⟩ := pN_ok h1
    obtain ⟨b1, b2⟩ := pL_ok h2
    refine ⟨by simp [rawsL, a1, b1], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · obtain ⟨c1, r, c2, c3⟩ := a2 e he
      exact ⟨c1, r, by simp [rawsL, c2], c3⟩
    · obtain ⟨c1, r, c2, c3⟩ := b2 e he
      exact ⟨c1, r, by simp [rawsL, c2], c3⟩
end

end

/-! ## Whole runs -/

/-- The events of a log about the rendered raw snippet number `i`. -/
def about (i : Nat) (l : List (Ev V)) : List (Ev V) := l.filter fun e => e.id == i
/-- Those that are not about its effects. -/
def lifeOf (i : Nat) (l : List (Ev V)) : List (Ev V) := (about i l).filter Ev.life

theorem about_append (i : Nat) (a b : List (Ev V)) : about i (a ++ b) = about i a ++ about i b := by simp [about]
theorem lifeOf_append (i : Nat) (a b : List (Ev V)) : lifeOf i (a ++ b) = lifeOf i a ++ lifeOf i b := by
  simp [lifeOf, about]

theorem births_id (b : Born V) : ∀ e ∈ births b, e.id = b.id ∧ e.life = true := by
  intro e he
  simp only [births, List.mem_append, List.mem_cons] at he
  rcases he with (rfl | he) | he
  · exact ⟨rfl, rfl⟩
  · split at he
    · simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩
    · simp only [List.mem_append, List.mem_cons] at he
      rcases he with rfl | he | he
      · exact ⟨rfl, rfl⟩
      · split at he <;> simp at he
        subst he; exact ⟨rfl, rfl⟩
      · split at he <;> simp at he
        subst he; exact ⟨rfl, rfl⟩
  · split at he <;> simp at he
    subst he; exact ⟨rfl, rfl⟩

theorem halts_id (id : Nat) : ∀ (es : List (Rd V (Op V) × Option (List (Sg V) × Op V))) (k : Nat),
    ∀ e ∈ halts id k es, e.id = id ∧ e.life = false
  | [], _ => by simp [halts]
  | (_, s) :: es, k => by
    intro e he
    simp only [halts, List.mem_append] at he
    rcases he with he | he
    · split at he <;> simp at he
      subst he; exact ⟨rfl, rfl⟩
    · exact halts_id id es _ e he

theorem stopOf_id (b : Born V) : ∀ e ∈ stopOf b, e.id = b.id ∧ e.life = true := by
  intro e he; unfold stopOf at he; split at he <;> simp at he; subst he; exact ⟨rfl, rfl⟩

theorem act_id (a : Act V) : ∀ e ∈ a.evs, e.id = a.r.b.id := by
  intro e he
  cases a with
  | born r => exact (births_id r.b e he).1
  | dead r =>
    simp only [Act.evs, deaths, List.mem_append] at he
    exact he.elim (fun h => (halts_id _ _ _ e h).1) (fun h => (stopOf_id _ e h).1)

theorem about_all {i : Nat} {l : List (Ev V)} (h : ∀ e ∈ l, e.id = i) : about i l = l :=
  List.filter_eq_self.mpr fun e he => by simp [h e he]
theorem about_none {i : Nat} {l : List (Ev V)} (h : ∀ e ∈ l, e.id ≠ i) : about i l = [] :=
  List.filter_eq_nil_iff.mpr fun e he => by simp [h e he]

theorem lifeOf_births (b : Born V) : lifeOf b.id (births b) = births b := by
  rw [lifeOf, about_all fun e he => (births_id b e he).1]
  exact List.filter_eq_self.mpr fun e he => (births_id b e he).2
theorem about_deaths (r : RawIn V) : about r.b.id (deaths r) = deaths r :=
  about_all fun e he => act_id (.dead r) e he
theorem lifeOf_deaths (r : RawIn V) : lifeOf r.b.id (deaths r) = stopOf r.b := by
  rw [lifeOf, about_deaths, deaths, List.filter_append,
    List.filter_eq_nil_iff.mpr fun e he => by simp [(halts_id _ _ _ e he).2], List.nil_append]
  exact List.filter_eq_self.mpr fun e he => (stopOf_id r.b e he).2

/-- With different numbers, the events about one act are its own. -/
theorem about_acts : ∀ {acts : List (Act V)}, (acts.map (·.r.b.id)).Nodup →
    (∀ a ∈ acts, about a.r.b.id (acts.flatMap Act.evs) = a.evs) ∧
      ∀ i, i ∉ acts.map (·.r.b.id) → about i (acts.flatMap Act.evs) = []
  | [], _ => ⟨by simp, by simp [about]⟩
  | a :: as, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := about_acts h.2
    constructor
    · intro x hx
      rw [List.flatMap_cons, about_append]
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [h2 _ h.1, about_all (act_id x), List.append_nil]
      · rw [h1 x hx, about_none, List.nil_append]
        intro e he heq
        rw [act_id a e he] at heq
        exact h.1 (heq ▸ List.mem_map_of_mem hx)
    · intro i hi
      simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [List.flatMap_cons, about_append, h2 i hi.2, about_none, List.nil_append]
      intro e he heq
      rw [act_id a e he] at heq
      exact hi.1 heq.symm

theorem acts_perm : ∀ acts : List (Act V), (acts.map (·.r)).Perm (borns acts ++ deads acts)
  | [] => .refl _
  | .born r :: as => by simpa [borns, deads, Act.r] using acts_perm as
  | .dead r :: as => by
    have h := acts_perm as
    simp only [borns, deads, List.map_cons, Act.r]
    exact (h.cons r).trans List.perm_middle.symm

theorem mem_borns {r : RawIn V} : ∀ {acts : List (Act V)}, r ∈ borns acts → .born r ∈ acts
  | .born s :: as, h => by
    simp only [borns, List.mem_cons] at h
    exact h.elim (fun h => h ▸ .head _) (fun h => .tail _ (mem_borns h))
  | .dead s :: as, h => by simp only [borns] at h; exact .tail _ (mem_borns h)
theorem mem_deads {r : RawIn V} : ∀ {acts : List (Act V)}, r ∈ deads acts → .dead r ∈ acts
  | .dead s :: as, h => by
    simp only [deads, List.mem_cons] at h
    exact h.elim (fun h => h ▸ .head _) (fun h => .tail _ (mem_deads h))
  | .born s :: as, h => by simp only [deads] at h; exact .tail _ (mem_deads h)

/-- Different numbers, all used already. -/
def Ids (st : St V) (rs : List (RawIn V)) : Prop :=
  (rs.map (·.b.id)).Nodup ∧ ∀ r ∈ rs, r.b.id < st.next

/-- What a step does to each rendered raw snippet: one that was there is still there and nothing happened to
    it, or it is destroyed with exactly its deaths; one that is there now was there before, or it is new, with
    exactly its births; and there is no event about any other number. -/
theorem Led.each {B : RawIn V → Prop} {st st' : St V} {xs xs' : List (RawIn V)} (h : Led B st st' xs xs')
    (hi : Ids st xs) : ∃ d, st'.log = st.log ++ d ∧ st.next ≤ st'.next ∧ Ids st' xs' ∧
      (∀ r ∈ xs, (r ∈ xs' ∧ about r.b.id d = []) ∨
        (r.b.id ∉ xs'.map (·.b.id) ∧ about r.b.id d = deaths r)) ∧
      (∀ r ∈ xs', r ∈ xs ∨ (st.next ≤ r.b.id ∧ B r ∧ about r.b.id d = births r.b)) ∧
      ∀ i, i ∉ xs.map (·.b.id) → i ∉ xs'.map (·.b.id) → about i d = [] := by
  obtain ⟨acts, h1, h2, h3, ⟨h4, h5, h6⟩, h7⟩ := h
  have h2' := h2.map (·.b.id)
  simp only [List.map_append] at h2'
  have hn : (xs.map (·.b.id) ++ (borns acts).map (·.b.id)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hi.1, h5, fun a ha b hb hab => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    have := hi.2 r hr; have := (h6 s hs).1; omega
  have hn' := h2'.nodup_iff.mpr hn
  have hd := (List.nodup_append.mp hn')
  have ha : (acts.map (·.r.b.id)).Nodup := by
    have hp := (acts_perm acts).map (·.b.id)
    simp only [List.map_append, List.map_map] at hp
    refine (hp.nodup_iff (l₁ := acts.map (·.r.b.id))).mpr ?_
    rw [List.nodup_append]
    refine ⟨h5, hd.2.1, fun a ha b hb hab => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    have := hi.2 s (h3 s hs); have := (h6 r hr).1; omega
  obtain ⟨a1, a2⟩ := about_acts ha
  have amem : ∀ i, i ∈ acts.map (·.r.b.id) → i ∈ (borns acts).map (·.b.id) ∨ i ∈ (deads acts).map (·.b.id) := by
    intro i hm
    have hp := (acts_perm acts).map (·.b.id)
    simp only [List.map_append, List.map_map] at hp
    exact List.mem_append.mp (hp.mem_iff.mp hm)
  refine ⟨acts.flatMap Act.evs, h1, h4, ⟨hd.1, fun r hr => ?_⟩, fun r hr => ?_, fun r hr => ?_, fun i hx hx' => ?_⟩
  · rcases List.mem_append.mp (h2.mem_iff.mp (List.mem_append_left _ hr)) with h | h
    · have := hi.2 r h; omega
    · exact (h6 r h).2
  · rcases List.mem_append.mp (h2.mem_iff.mpr (List.mem_append_left _ hr)) with h | h
    · refine .inl ⟨h, a2 _ fun hm => ?_⟩
      rcases amem _ hm with hm | hm
      · obtain ⟨s, hs, he⟩ := List.mem_map.mp hm
        have := hi.2 r hr; have := (h6 s hs).1; omega
      · exact hd.2.2 _ (List.mem_map_of_mem h) _ hm rfl
    · refine .inr ⟨fun hm => hd.2.2 _ hm _ (List.mem_map_of_mem h) rfl, a1 _ (mem_deads h)⟩
  · rcases List.mem_append.mp (h2.mem_iff.mp (List.mem_append_left _ hr)) with h | h
    · exact .inl h
    · exact .inr ⟨(h6 r h).1, h7 r h, a1 _ (mem_borns h)⟩
  · refine a2 _ fun hm => ?_
    rcases amem _ hm with hm | hm
    · have := h2'.mem_iff.mpr (List.mem_append_right _ hm)
      rcases List.mem_append.mp this with h | h
      · exact hx' h
      · obtain ⟨s, hs, he⟩ := List.mem_map.mp h
        exact hx (List.mem_map.mpr ⟨s, h3 s hs, he⟩)
    · obtain ⟨s, hs, he⟩ := List.mem_map.mp hm
      exact hx (List.mem_map.mpr ⟨s, h3 s hs, he⟩)

/-- The log of a run and the rendered raw snippets of the instance: for each of them the log has exactly its
    births, and for every other number nothing, or the births and then the call of the teardown function of one
    that has been destroyed. (Events of effects are not counted: `lifeOf`.) -/
structure Inv (xs : List (In V)) (st : St V) : Prop where
  ids : Ids st (rawsL xs)
  alive : ∀ r ∈ rawsL xs, lifeOf r.b.id st.log = births r.b
  gone : ∀ i, i ∉ (rawsL xs).map (·.b.id) → about i st.log = [] ∨
    ∃ b : Born V, b.id = i ∧ lifeOf i st.log = births b ++ stopOf b
  next : ∀ e ∈ st.log, e.id < st.next

theorem ids_next {i : Nat} {l : List (Ev V)} (h : about i l = []) : lifeOf i l = [] := by rw [lifeOf, h]; rfl

theorem Led.inv {B : RawIn V → Prop} {st st' : St V} {xs xs' : List (In V)}
    (h : Led B st st' (rawsL xs) (rawsL xs')) (hi : Inv xs st) : Inv xs' st' := by
  obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := h.each hi.ids
  have fresh : ∀ i, st.next ≤ i → about i st.log = [] := fun i hn =>
    about_none fun e he => by have := hi.next e he; omega
  refine ⟨h3, fun r hr => ?_, fun i hn => ?_, fun e he => ?_⟩
  · rw [h1, lifeOf_append]
    rcases h5 r hr with h | ⟨h, _, h'⟩
    · rcases h4 r h with ⟨_, h7⟩ | ⟨h7, _⟩
      · rw [hi.alive r h, ids_next h7, List.append_nil]
      · exact absurd (List.mem_map_of_mem hr) h7
    · rw [ids_next (fresh _ h), List.nil_append, lifeOf, h',
        List.filter_eq_self.mpr fun e he => (births_id r.b e he).2]
  · rw [h1, about_append, lifeOf_append]
    by_cases hx : i ∈ (rawsL xs).map (·.b.id)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rcases h4 r hr with ⟨h7, _⟩ | ⟨_, h7⟩
      · exact absurd (List.mem_map_of_mem h7) hn
      · refine .inr ⟨r.b, rfl, ?_⟩
        have h8 : lifeOf r.b.id d = stopOf r.b := by
          rw [← lifeOf_deaths r]; simp only [lifeOf, h7, about_deaths]
        rw [hi.alive r hr, h8]
    · have h7 := h6 i hx hn
      rw [h7, ids_next h7, List.append_nil, List.append_nil]
      exact hi.gone i hx
  · rw [h1] at he
    rcases List.mem_append.mp he with he | he
    · have := hi.next e he; omega
    · apply Nat.lt_of_not_le
      intro hle
      have hne : about e.id d ≠ [] := by
        intro h0
        have : e ∈ about e.id d := List.mem_filter.mpr ⟨he, by simp⟩
        rw [h0] at this; cases this
      by_cases hx : e.id ∈ (rawsL xs).map (·.b.id)
      · obtain ⟨r, hr, h7⟩ := List.mem_map.mp hx
        have := hi.ids.2 r hr; omega
      · by_cases hx' : e.id ∈ (rawsL xs').map (·.b.id)
        · obtain ⟨r, hr, h7⟩ := List.mem_map.mp hx'
          have := h3.2 r hr; omega
        · exact hne (h6 _ hx hx')

section
variable [DecidableEq V]

theorem effects_inv {σ : List V} {xs xs' : List (In V)} {st : St V} {l : List (Ev V)}
    (h : pL O σ xs = .ok (xs', l)) (hi : Inv xs st) : Inv xs' { st with log := st.log ++ l } := by
  obtain ⟨h1, h2⟩ := pL_ok h
  have hids : (rawsL xs').map (·.b.id) = (rawsL xs).map (·.b.id) := by
    have := congrArg (List.map Born.id) h1; simpa [Function.comp_def] using this
  have hl : ∀ i, lifeOf i l = [] := fun i => by
    rw [lifeOf]
    exact List.filter_eq_nil_iff.mpr fun e he => by simp [(h2 e (List.mem_filter.mp he).1).1]
  have hb : ∀ r ∈ rawsL xs', ∃ s ∈ rawsL xs, s.b = r.b := fun r hr => by
    have : r.b ∈ (rawsL xs).map (·.b) := h1 ▸ List.mem_map_of_mem hr
    exact List.mem_map.mp this
  refine ⟨⟨hids ▸ hi.ids.1, fun r hr => ?_⟩, fun r hr => ?_, fun i hn => ?_, fun e he => ?_⟩
  · obtain ⟨s, hs, he⟩ := hb r hr; rw [← he]; exact hi.ids.2 s hs
  · obtain ⟨s, hs, he⟩ := hb r hr
    simp only [lifeOf_append, hl, List.append_nil, ← he]; exact hi.alive s hs
  · rw [hids] at hn
    simp only [about_append, lifeOf_append, hl, List.append_nil]
    have : about i l = [] := about_none fun e he heq => by
      obtain ⟨_, r, hr, h3⟩ := h2 e he
      exact hn (heq ▸ h3 ▸ List.mem_map_of_mem hr)
    rw [this, List.append_nil]; exact hi.gone i hn
  · rcases List.mem_append.mp he with he | he
    · exact hi.next e he
    · obtain ⟨_, r, hr, h3⟩ := h2 e he; rw [h3]; exact hi.ids.2 r hr

theorem mountC_ok {σ : List V} {n : Nat} {ns : List (Nd V)} {ds : Option (List Sv)} {st st' : St V}
    {xs : List (In V)} (h : mountC O σ P n ns ds st = .ok (xs, st')) : ∃ xs1 st1 l,
      mL O σ P n P.root ns ds st = .ok (xs1, st1) ∧ pL O σ xs1 = .ok (xs, l) ∧
      st' = { st1 with log := st1.log ++ l } := by
  simp only [mountC] at h
  obtain ⟨⟨xs1, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨⟨xs2, l⟩, h2, h⟩ := SvelteRender.E.bind_ok h
  cases SvelteRender.E.pure_ok h
  exact ⟨xs1, st1, l, h1, h2, rfl⟩

theorem flushC_ok {σ : List V} {n : Nat} {ns : List (Nd V)} {st st' : St V}
    {xs xs' : List (In V)} (h : flushC O σ P n ns xs st = .ok (xs', st')) : ∃ xs1 st1 l,
      uL O σ P n P.root ns xs st = .ok (xs1, st1) ∧ pL O σ xs1 = .ok (xs', l) ∧
      st' = { st1 with log := st1.log ++ l } := by
  simp only [flushC] at h
  obtain ⟨⟨xs1, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨⟨xs2, l⟩, h2, h⟩ := SvelteRender.E.bind_ok h
  cases SvelteRender.E.pure_ok h
  exact ⟨xs1, st1, l, h1, h2, rfl⟩

theorem flush_inv {σ : List V} {n : Nat} {ns : List (Nd V)} {st st' : St V} {xs xs' : List (In V)}
    (h : flushC O σ P n ns xs st = .ok (xs', st')) (hi : Inv xs st) : Inv xs' st' := by
  obtain ⟨xs1, st1, l, h1, h2, rfl⟩ := flushC_ok h
  exact effects_inv h2 (((update_led σ n).1 _ _ _ _ _ _ h1).inv hi)

/-- The ledger of every reachable instance. -/
theorem reach_inv {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (h : Reach O P ns ds σ xs st) : Inv xs st := by
  induction h with
  | mount h =>
    obtain ⟨xs1, st1, l, h1, h2, rfl⟩ := mountC_ok h
    exact effects_inv h2 (Led.inv (xs := []) ((mount_led _ _ _).1 _ _ _ _ _ _ rfl h1)
      ⟨⟨by simp [rawsL], by simp [rawsL]⟩, by simp [rawsL], fun i _ => .inl rfl, by simp⟩)
  | flush _ h ih => exact flush_inv h ih

end

end SvelteSSR.Pkg10TemplateTags10
