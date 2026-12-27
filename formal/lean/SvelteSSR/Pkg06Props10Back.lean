/-
  Annex D.7 (SvelteSSR), package 06-props-10: the values that a child component gives to the bindings of its
  parent during server rendering (bindable.server.writeback, sec-bindable-rune-server,
  sec-server-bind-rerender).
-/
import SvelteSSR.Pkg06Props10Ids

namespace SvelteSSR.Pkg06Props10

/-! ## The final values of the child -/

theorem rParams_vars {P : PObj} : ∀ (ds : List Param) {env env' : Env} {i : Nat} {s s' : St}, rParams P env i ds s = (.ok env', s') →
    ∃ l, env'.vars = env.vars ++ l ∧ l.length = ds.length
  | [], env, env', i, s, s', h => by rw [rParams_nil] at h; cases h; exact ⟨[], by simp, rfl⟩
  | d :: ds, env, env', i, s, s', h => by
    obtain ⟨w, s1, _, h2⟩ := rParams_cons h
    obtain ⟨l, e, hl⟩ := rParams_vars ds h2
    exact ⟨s1.cells.length :: l, by rw [e]; simp [Env.add], by simp [hl]⟩

/-- The addresses that the declaration keeps are those of the local bindings of the pattern. -/
theorem rDecl_locals {C : Cfg} {P : PObj} {env env' : Env} {ps : List Param} {rest : Bool} {locals : List Nat} {s s' : St}
    (h : rDecl C P env (.pattern ps rest) s = (.ok (env', locals), s')) :
    locals.length = ps.length ∧ ∀ i, i < ps.length → env'.vars[env.vars.length + i]? = locals[i]? := by
  unfold rDecl at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨env1, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨l, e, hl⟩ := rParams_vars ps h1
  have hd : env1.vars.drop env.vars.length = l := by rw [e]; simp
  cases rest
  · simp only [Bool.false_eq_true, ite_false, pure_apply, hd] at h
    cases h
    exact ⟨hl, fun i _ => by rw [e, List.getElem?_append_right (by omega)]; congr 1; omega⟩
  · simp only [ite_true, hd] at h
    obtain ⟨env2, s2, h2, h⟩ := bind_ok_inv h
    rw [pure_apply] at h
    cases h
    obtain ⟨o, s3, _, rfl, _⟩ := rRest_ok h2
    refine ⟨hl, fun i hi => ?_⟩
    rw [show (env1.add s3.cells.length).vars = env1.vars ++ [s3.cells.length] from rfl, e, List.append_assoc,
      List.getElem?_append_right (by omega), show env.vars.length + i - env.vars.length = i by omega,
      List.getElem?_append_left (by omega)]

theorem finals_cons (d : Param) (ds : List Param) (a : Nat) (as : List Nat) (s : St) : finals (d :: ds) (a :: as) s =
    if d.bindable then (d.name, (s.cells[a]?).getD .undef) :: finals ds as s else finals ds as s := rfl

theorem mem_finals : ∀ (ps : List Param) (ls : List Nat) (s : St), ls.length = ps.length → ∀ k v,
    (k, v) ∈ finals ps ls s ↔ ∃ (i : Nat) (d : Param) (a : Nat), ps[i]? = some d ∧ ls[i]? = some a ∧ d.bindable = true ∧
      k = d.name ∧ v = (s.cells[a]?).getD .undef
  | [], [], _, _, _, _ => by simp [finals]
  | d :: ds, a :: as, s, h, k, v => by
    have ih := mem_finals ds as s (by simpa using h) k v
    have key : (∃ (i : Nat) (d' : Param) (a' : Nat), (d :: ds)[i]? = some d' ∧ (a :: as)[i]? = some a' ∧ d'.bindable = true ∧
        k = d'.name ∧ v = (s.cells[a']?).getD .undef) ↔
        (d.bindable = true ∧ k = d.name ∧ v = (s.cells[a]?).getD .undef) ∨ (k, v) ∈ finals ds as s := by
      rw [ih]
      constructor
      · rintro ⟨i, d', a', h1, h2, h3⟩
        cases i with
        | zero => simp at h1 h2; subst h1; subst h2; exact .inl h3
        | succ i => exact .inr ⟨i, d', a', by simpa using h1, by simpa using h2, h3⟩
      · rintro (h | ⟨i, d', a', h1, h2, h3⟩)
        · exact ⟨0, d, a, rfl, rfl, h⟩
        · exact ⟨i + 1, d', a', by simpa using h1, by simpa using h2, h3⟩
    rw [key, finals_cons]
    cases d.bindable <;> simp

/-- **The final values (bindable.server.writeback)**: what an instance gives to its parent is, for each prop
    of its pattern that is declared with `$bindable`, its name with the value that its local binding has when
    the script and the template of the instance have completed. -/
theorem final_values {C : Cfg} {path : IPath} {P : PObj} {usesId : Bool} {ps : List Param} {rest : Bool} {script : List Stmt} {body : Frag}
    {s s' : St} {o : OT} {fs : List (String × Val)} (ph : Phases C path P usesId (.pattern ps rest) script body s o fs s') (k : String) (v : Val) :
    (k, v) ∈ fs ↔ ∃ (i : Nat) (d : Param) (a : Nat), ps[i]? = some d ∧ d.bindable = true ∧ k = d.name ∧
      ph.env1.vars[ph.env0.vars.length + i]? = some a ∧ v = (s'.cells[a]?).getD .undef := by
  obtain ⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, e, h5, rfl⟩ := ph
  dsimp only
  obtain ⟨k1, k2⟩ := rDecl_locals h2
  have e5 : fs = finals ps locals s4 := by simp only [readFinals, Except.ok.injEq] at h5; exact h5.symm
  rw [e5, mem_finals _ _ _ k1]
  constructor
  · rintro ⟨i, d, a, a1, a2, a3, a4, a5⟩
    exact ⟨i, d, a, a1, a3, a4, by rw [k2 i (List.getElem?_eq_some_iff.mp a1).1]; exact a2, a5⟩
  · rintro ⟨i, d, a, a1, a3, a4, a2, a5⟩
    exact ⟨i, d, a, a1, by rw [← k2 i (List.getElem?_eq_some_iff.mp a1).1]; exact a2, a3, a4, a5⟩

/-! ## One bound prop -/

theorem lookup_unique {α : Type} {k : String} {x : α} : ∀ (l : List (String × α)), (k, x) ∈ l → (∀ y, (k, y) ∈ l → y = x) → l.lookup k = some x
  | [], h, _ => by cases h
  | (j, y) :: l, h, hu => by
    by_cases e : k = j
    · subst e; simp [List.lookup, hu y (List.mem_cons_self ..)]
    · have : (k == j) = false := by simpa using e
      simp only [List.lookup, this]
      refine lookup_unique l ?_ fun y h => hu y (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl e
      · exact h

theorem lookup_none {α : Type} {k : String} : ∀ (l : List (String × α)), k ∉ l.map (·.1) → l.lookup k = none
  | [], _ => rfl
  | (j, y) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == j) = false := by simpa using h.1
    simp only [List.lookup, this]
    exact lookup_none l h.2

theorem mem_bindSlots {env : Env} {k : String} {x : Slot} : ∀ (args : List Arg), (k, x) ∈ bindSlots env args ↔ ∃ b, x = .acc env b ∧ .bind k b ∈ args
  | [] => by simp [bindSlots]
  | .bind n b :: as => by
    simp only [bindSlots, List.mem_cons, mem_bindSlots as, Prod.mk.injEq, Arg.bind.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨b', rfl, h⟩)
      · exact ⟨b, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨b', rfl, .inr h⟩
    · rintro ⟨b', rfl, ⟨rfl, rfl⟩ | h⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨b', rfl, h⟩
  | .prop n e :: as => by simp [bindSlots, mem_bindSlots as]
  | .spread e :: as => by simp [bindSlots, mem_bindSlots as]

/-- The prop `k` of a component element with `bind:k={b}` has the accessors of `b`, whatever attributes and
    spread attributes the element has (bind.component.precedence): it is bound. -/
theorem bound_slot (C : Cfg) (env : Env) {args : List Arg} (content : Bool) (r : PObj) {k : String} {b : Bnd} (h : .bind k b ∈ args)
    (hu : ∀ b', .bind k b' ∈ args → b' = b) (hc : content = true → k ≠ "children") (hr : k ∉ C.reserved) :
    slotOf (propsOf C env args content r) k = some (.acc env b) := by
  unfold slotOf propsOf
  simp only [List.reverse_append, List.lookup_append]
  rw [lookup_none (List.reverse (C.reserved.map _)) (by simpa using hr), Option.none_or,
    lookup_none (List.reverse (if content = true then _ else _)) (by cases content <;> simp_all), Option.none_or,
    lookup_unique (List.reverse (bindSlots env args)) (x := .acc env b) (List.mem_reverse.mpr ((mem_bindSlots _).mpr ⟨b, rfl, h⟩)) ?_]
  · rfl
  · intro y hy
    obtain ⟨b', rfl, h'⟩ := (mem_bindSlots _).mp (List.mem_reverse.mp hy)
    rw [hu b' h']

/-- What the write-back of one bindable prop `k` with the final value `v` does, from the state `s` to the
    state `s'` (bindable.server.writeback). -/
inductive Wrote (C : Cfg) (p : IPath) (P : PObj) (k : String) (v : Val) (s s' : St) : Prop
  /-- The parent did not bind the prop: nothing happens. -/
  | unbound (h : ∀ env b, slotOf P k ≠ some (.acc env b)) (e : s' = s)
  /-- The value of the binding is not `undefined`, or the final value is: nothing is assigned. -/
  | kept {env : Env} {b : Bnd} {u : Val} (h : slotOf P k = some (.acc env b)) (get : getB env b s = (.ok u, s'))
      (hu : u ≠ .undef ∨ v = .undef)
  /-- The value of the binding is `undefined` and the final value is not: it is assigned to the binding, and
      the rendering of the parent's template that is in progress is marked as stale. -/
  | assigned {env : Env} {b : Bnd} {s1 : St} (h : slotOf P k = some (.acc env b)) (get : getB env b s = (.ok .undef, s1)) (hv : v ≠ .undef)
      (set : setB env b v { s1 with settled := s1.settled && !C.again b, trace := s1.trace ++ [.wb p k v (C.again b)] } = (.ok (), s'))

theorem writeBack1_ok {C : Cfg} {p : IPath} {P : PObj} {k : String} {v : Val} {s s' : St} (h : writeBack1 C p P k v s = (.ok (), s')) :
    Wrote C p P k v s s' := by
  unfold writeBack1 at h
  cases hs : slotOf P k with
  | none =>
    rw [hs] at h
    dsimp only at h
    rw [pure_eq, pure_apply] at h; cases h
    exact .unbound (fun env b e => by rw [hs] at e; cases e) rfl
  | some x =>
    rw [hs] at h
    cases x with
    | val w =>
      dsimp only at h
      rw [pure_eq, pure_apply] at h; cases h
      exact .unbound (fun env b e => by rw [hs] at e; cases e) rfl
    | acc env b =>
      simp only [bind_eq, pure_eq] at h
      obtain ⟨u, s1, h1, h⟩ := bind_ok_inv h
      by_cases hc : u = .undef ∧ v ≠ .undef
      · rw [ite_eq_left hc] at h
        obtain ⟨rfl, hv⟩ := hc
        rw [bind_ok (m := assigned p k v (C.again b)) rfl] at h
        exact .assigned hs h1 hv h
      · rw [ite_eq_right hc, pure_apply] at h; cases h
        exact .kept hs h1 (by by_cases e : u = .undef <;> by_cases e' : v = .undef <;> simp_all)

/-- The write-back handles the props one after another. -/
theorem writeBack_split {C : Cfg} {p : IPath} {P : PObj} : ∀ (fs1 : List (String × Val)) {fs : List (String × Val)} {k : String} {v : Val}
    {fs2 : List (String × Val)} {s s' : St}, fs = fs1 ++ (k, v) :: fs2 → writeBack C p P fs s = (.ok (), s') →
    ∃ sa sb, writeBack C p P fs1 s = (.ok (), sa) ∧ Wrote C p P k v sa sb ∧ writeBack C p P fs2 sb = (.ok (), s')
  | [], _, k, v, fs2, s, s', rfl, h => by
    unfold writeBack at h
    simp only [List.nil_append, bind_eq] at h
    obtain ⟨_, sb, k1, k2⟩ := bind_ok_inv h
    exact ⟨s, sb, by unfold writeBack; exact pure_apply _ _, writeBack1_ok k1, k2⟩
  | f :: fs1, _, k, v, fs2, s, s', rfl, h => by
    unfold writeBack at h
    simp only [List.cons_append, bind_eq] at h
    obtain ⟨_, sb, k1, k2⟩ := bind_ok_inv h
    obtain ⟨sc, sd, k3, k4, k5⟩ := writeBack_split fs1 rfl k2
    refine ⟨sc, sd, ?_, k4, k5⟩
    unfold writeBack
    simp only [bind_eq]
    rw [bind_ok k1]; exact k3

/-- **bindable.server.writeback, every binding**: after the child of a component element has been rendered
    (`h2`; its instance gives the final values `fs` of its bindable props, `final_values`), each of them, in
    turn, is written back (`Wrote`): for a variable, a member expression and a function binding alike, the
    value of the binding is read, and it is assigned exactly if it is `undefined` and the final value is
    not. Nothing else happens before the next node of the template. -/
theorem server_writeback {C : Cfg} {env : Env} {args : List Arg} {content : Bool} {c : Comp} {s s' : St} {o : List OT}
    (h : rNode C env (.comp args content c) s = (.ok o, s')) :
    ∃ r s1 x fs s2, rArgs env args s = (.ok r, s1) ∧ rComp C env.path (propsOf C env args content r) c s1 = (.ok (x, fs), s2) ∧ o = [x] ∧
      writeBack C env.path (propsOf C env args content r) fs s2 = (.ok (), s') ∧
      ∀ fs1 k v fs2, fs = fs1 ++ (k, v) :: fs2 → ∃ sa sb, writeBack C env.path (propsOf C env args content r) fs1 s2 = (.ok (), sa) ∧
        Wrote C env.path (propsOf C env args content r) k v sa sb ∧ writeBack C env.path (propsOf C env args content r) fs2 sb = (.ok (), s') := by
  unfold rNode at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨r, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨⟨x, fs⟩, s2, h2, h⟩ := bind_ok_inv h
  obtain ⟨_, s3, h3, h⟩ := bind_ok_inv h
  rw [pure_apply] at h; cases h
  exact ⟨r, s1, x, fs, s2, h1, h2, rfl, h3, fun fs1 k v fs2 e => writeBack_split fs1 e h3⟩

/-! ## Bindings of variables -/

/-- Every binding is a variable: `bind:k={x}`. -/
def VarBinds (args : List Arg) : Prop := ∀ k b, .bind k b ∈ args → ∃ i, b = .var i

/-- The value that the variable at the address `a` receives if it is `undefined`: the first final value that is
    not `undefined` of a prop that is bound to it. -/
def firstFinal (P : PObj) (a : Nat) : List (String × Val) → Option Val
  | [] => none
  | (k, v) :: fs =>
    match slotOf P k with
    | some (.acc env (.var i)) => if env.vars[i]? = some a ∧ v ≠ .undef then some v else firstFinal P a fs
    | _ => firstFinal P a fs

theorem firstFinal_cons (P : PObj) (a : Nat) (k : String) (v : Val) (fs : List (String × Val)) : firstFinal P a ((k, v) :: fs) =
    match slotOf P k with
    | some (.acc env (.var i)) => if env.vars[i]? = some a ∧ v ≠ .undef then some v else firstFinal P a fs
    | _ => firstFinal P a fs := rfl

theorem setB_var (env : Env) (i : Nat) (v : Val) (s : St) : setB env (.var i) v s = match env.vars[i]? with
    | some a => (.ok (), { s with cells := s.cells.set a v, trace := s.trace ++ [.write env.path a v] })
    | none => (.error .refErr, s) := rfl

/-- The value of a variable. -/
def St.val (s : St) (a : Nat) : Val := (s.cells[a]?).getD .undef

theorem writeBack_vars {C : Cfg} {p : IPath} {P : PObj} (hP : ∀ k env b, (k, .acc env b) ∈ P → ∃ i, b = .var i) :
    ∀ (fs : List (String × Val)) (s s' : St), writeBack C p P fs s = (.ok (), s') → s'.cells.length = s.cells.length ∧
      (∀ a, a < s.cells.length → s'.val a = if s.val a = .undef then (firstFinal P a fs).getD .undef else s.val a) ∧
      (s'.cells = s.cells ∧ s'.settled = s.settled ∨ s'.settled = false)
  | [], s, s', h => by
    unfold writeBack at h; rw [pure_eq, pure_apply] at h; cases h
    exact ⟨rfl, fun a _ => by simp [firstFinal], .inl ⟨rfl, rfl⟩⟩
  | (k, v) :: fs, s, s', h => by
    unfold writeBack at h
    simp only [bind_eq] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨l2, ih, ih2⟩ := writeBack_vars hP fs s1 s' h
    have hget : ∀ (env : Env) (i : Nat) (s s' : St) (u : Val), getB env (.var i) s = (.ok u, s') →
        (env.vars[i]?.bind (s.cells[·]?)).getD .undef = u ∧ s = s' := by
      intro env i s s' u h
      rw [show getB env (.var i) s = readCell env.vars[i]? s by unfold getB ev; rfl] at h
      unfold readCell at h
      cases e : env.vars[i]? with
      | none => rw [e] at h; cases h
      | some a => rw [e] at h; cases h; exact ⟨rfl, rfl⟩
    rcases writeBack1_ok h1 with ⟨hu, rfl⟩ | ⟨hs, get, hu⟩ | ⟨hs, get, hv, set⟩
    · refine ⟨l2, fun a ha => ?_, ih2⟩
      rw [ih a ha]
      have : firstFinal P a ((k, v) :: fs) = firstFinal P a fs := by
        rw [firstFinal_cons]
        split
        · rename_i env i hs; exact absurd hs (hu _ _)
        · rfl
      rw [this]
    · rename_i env b u
      obtain ⟨i, rfl⟩ := hP k env b (slotOf_mem hs)
      obtain ⟨rfl, rfl⟩ := hget _ _ _ _ _ get
      refine ⟨l2, fun a ha => ?_, ih2⟩
      rw [ih a ha]
      by_cases e : s.val a = .undef
      · have : firstFinal P a ((k, v) :: fs) = firstFinal P a fs := by
          rw [firstFinal_cons, hs]
          dsimp only
          rw [ite_eq_right]
          rintro ⟨e1, e2⟩
          rw [e1] at hu
          rcases hu with hu | hu
          · exact hu e
          · exact e2 hu
        rw [this]
      · rw [ite_eq_right e, ite_eq_right e]
    · rename_i env b sx
      obtain ⟨i, rfl⟩ := hP k env b (slotOf_mem hs)
      obtain ⟨hu, rfl⟩ := hget _ _ _ _ _ get
      have hset : s1.settled = false := by
        rw [setB_var] at set
        cases hi : env.vars[i]? <;> rw [hi] at set <;> cases set <;> simp [Cfg.again]
      have h2 : s'.settled = false := by
        rcases ih2 with ⟨_, e⟩ | e
        · rw [e, hset]
        · exact e
      rw [setB_var] at set
      cases hi : env.vars[i]? with
      | none =>
        rw [hi] at set
        cases set
      | some j =>
        rw [hi] at set hu
        simp only [Prod.mk.injEq] at set
        have ht : s1.cells = s.cells.set j v := by rw [← set.2]
        rw [ht, List.length_set] at l2
        refine ⟨l2, fun a ha => ?_, .inr h2⟩
        rw [ih a (by rw [ht]; simpa using ha), firstFinal_cons, hs]
        by_cases e : a = j
        · subst e
          have e1 : s1.val a = v := by simp [St.val, ht, ha]
          rw [e1, ite_eq_right hv, ite_eq_left (show s.val a = .undef from hu)]
          simp [hi, hv]
        · have e1 : s1.val a = s.val a := by simp only [St.val, ht, List.getElem?_set_ne (Ne.symm e)]
          rw [e1]
          simp [hi, Ne.symm e]

/-- What an instance can do to variables that existed before it, if reading the bindings of its props has no
    effect: nothing. The assignments of the child, to bound props too, change its own variables only
    (sec-props-rune-server). -/
theorem child_keeps {C : Cfg} {path : IPath} {P : PObj} {c : Comp} {s s' : St} {x : OT × List (String × Val)}
    (hP : ∀ k env b, (k, .acc env b) ∈ P → b.quiet = true) (h : rComp C path P c s = (.ok x, s')) :
    s.cells.length ≤ s'.cells.length ∧ ∀ a, a < s.cells.length → s'.val a = s.val a := by
  let X : Ev → Prop := fun e => ∀ q a v, e = .write q a v → s.cells.length ≤ a
  have hs : Sub C s.cells.length path X := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro e he q a v rfl; exact he.elim
    · rintro n q a v _ ha q' a' v' h; cases h; exact ha
    · rintro n q k v b _ q' a' v' h; cases h
    · rintro n q _ q' a' v' h; cases h
  obtain ⟨Δ, g, _⟩ := (runs_comp C c path P hs fun k env b hm => .inl (hP k env b hm)).at (Nat.le_refl _) h
  refine ⟨g.length, fun a ha => ?_⟩
  unfold St.val
  rw [g.cells, replay_get Δ _ ha fun q v hm => absurd (g.ok _ hm q a v rfl) (by omega)]

/-- **bindable.server.writeback, bindings of variables**: a component element with bindings of variables. Let
    `s1` be the state after its attributes and `fs` the final values of the bindable props of the child. Then,
    after the element, for every variable that existed (those of the parent and of every other instance):

    * if its value was `undefined`, it is the first final value that is not `undefined` of a prop bound to
      it, and still `undefined` if there is none, in particular if the variable is not bound;
    * otherwise it is unchanged, whatever the child assigned to its local bindings: the assignment is not
      propagated;
    * if such a value was assigned, the rendering in progress is not the last one of the parent's template
      (`settled` is false, `rerender`). -/
theorem server_writeback_vars {C : Cfg} {env : Env} {args : List Arg} {content : Bool} {c : Comp} {s s' : St} {o : List OT}
    (hv : VarBinds args) (h : rNode C env (.comp args content c) s = (.ok o, s')) :
    ∃ r s1 x fs s2, rArgs env args s = (.ok r, s1) ∧ rComp C env.path (propsOf C env args content r) c s1 = (.ok (x, fs), s2) ∧ o = [x] ∧
      (∀ a, a < s1.cells.length → s'.val a =
        if s1.val a = .undef then (firstFinal (propsOf C env args content r) a fs).getD .undef else s1.val a) ∧
      ∀ a v, a < s1.cells.length → s1.val a = .undef → firstFinal (propsOf C env args content r) a fs = some v → v ≠ .undef ∧ s'.settled = false := by
  obtain ⟨r, s1, x, fs, s2, h1, h2, e, h3, _⟩ := server_writeback h
  obtain ⟨_, _, hr⟩ := (runs_rArgs (pre := C.pre) (p := []) (code_any 0 env) args).at (Nat.zero_le _) h1
  have hP : ∀ k env' b, (k, .acc env' b) ∈ propsOf C env args content r → ∃ i, b = .var i :=
    fun k env' b hm => hv k b (propsOf_acc (hr _ rfl) hm).2
  obtain ⟨hl, hk⟩ := child_keeps (fun k env' b hm => by obtain ⟨i, rfl⟩ := hP k env' b hm; rfl) h2
  obtain ⟨_, w1, w2⟩ := writeBack_vars hP fs s2 s' h3
  have w3 : ∀ a, a < s1.cells.length → s'.val a =
      if s1.val a = .undef then (firstFinal (propsOf C env args content r) a fs).getD .undef else s1.val a := by
    intro a ha; rw [w1 a (by omega), hk a ha]
  refine ⟨r, s1, x, fs, s2, h1, h2, e, w3, fun a v ha hu hf => ?_⟩
  have hv : v ≠ .undef := by
    have : ∀ fs, firstFinal (propsOf C env args content r) a fs = some v → v ≠ .undef := by
      intro fs
      induction fs with
      | nil => intro h; cases h
      | cons f fs ih =>
        intro h
        rw [firstFinal_cons] at h
        split at h
        · split at h
          · rename_i hc; cases h; exact hc.2
          · exact ih h
        · exact ih h
    exact this fs hf
  refine ⟨hv, ?_⟩
  rcases w2 with ⟨e1, _⟩ | e1
  · have h4 := w3 a ha
    rw [ite_eq_left hu, hf] at h4
    have h5 : s'.val a = s2.val a := by unfold St.val; rw [e1]
    rw [h5, hk a ha, hu] at h4
    exact absurd h4.symm hv
  · exact e1

/-! ## The parent renders again -/

/-- **bindable.server.writeback, the rendering of the parent** (sec-server-bind-rerender): for every instance
    that completes, its output is that of a last rendering of its template, from a state `s0`, during which
    nothing is assigned to a binding of the instance (`hw`), however it is written (`fnAgain`: also for
    function bindings). So every assignment to a binding of the instance happened before (`Δ0`), and caused
    this rendering, which starts with the assigned values (`kept`) also for the content that precedes the
    component element. -/
theorem rerender {C : Cfg} (hC : C.fnAgain = true) {path : IPath} {P : PObj} {usesId : Bool} {decl : Decl} {script : List Stmt} {body : Frag}
    {s s' : St} {o : OT} {fs : List (String × Val)} (ph : Phases C path P usesId decl script body s o fs s') :
    ∃ s0 Δ0 Δ1, s0.trace = ph.s3.trace ++ Δ0 ++ [.render (s.nInst :: path)] ∧ s0.cells = replay ph.s3.cells Δ0 ∧
      rFrag C ph.env2 body s0 = (.ok ph.kids, ph.s4) ∧ s'.trace = s0.trace ++ Δ1 ∧ s'.cells = ph.s4.cells ∧
      ∀ k v r, .wb (s.nInst :: path) k v r ∉ Δ1 := by
  obtain ⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, e, h5, rfl⟩ := ph
  dsimp only
  have hp : env2.path = s.nInst :: path := by
    have p0 : env0.path = s.nInst :: path := by
      rcases rId_ok h1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
    obtain ⟨_, _, q1⟩ := (runs_rDecl (pre := C.pre) (p := env0.path) C (slots_any 0 P) (code_any 0 env0) decl).at (Nat.zero_le _) h2
    obtain ⟨_, _, q2⟩ := (runs_rScript (pre := C.pre) (p := env1.path) script env1 (code_any 0 env1)).at (Nat.zero_le _) h3
    rw [(q2 _ rfl).path, (q1 _ rfl).path, p0]
  let X : Ev → Prop := fun e => ∀ q k v r, e = .wb q k v r → r = true
  have ha : ∀ b, C.again b = true := by intro b; cases b <;> simp [Cfg.again, hC]
  have ht : Tpl C 0 env2 (fun e => X e ∧ e ≠ .render env2.path) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun e he => ⟨(by rintro q k v r rfl; exact he.elim), by rintro rfl; exact he.elim⟩
    · exact fun a v _ => ⟨(by rintro q k v r h; cases h), by simp⟩
    · exact fun e he => ⟨(by rintro q k v r rfl; exact he.elim), by rintro rfl; exact he.elim⟩
    · exact fun n q a v _ _ => ⟨(by rintro q k v r h; cases h), by simp⟩
    · exact fun n q k v b _ => ⟨(by rintro q k v r h; cases h; exact ha b), by simp⟩
    · refine fun n q hq => ⟨(by rintro q k v r h; cases h), ?_⟩
      intro h; cases h; exact not_suffix_cons _ _ hq
    · exact fun k v b => ⟨(by rintro q k v r h; cases h; exact ha b), by simp⟩
  obtain ⟨s0, Δ0, Δ1, g0, _, hb, g1, hw⟩ := settle_last (runs_frag C body env2 ht) (fun q k v r h => by cases h) C.fuel s3 s4 kids
    (Nat.zero_le _) (hp ▸ h4)
  rw [hp] at g0 hw
  refine ⟨s0, Δ0, Δ1, by rw [g0.trace, List.append_assoc], ?_, hb, g1.trace, rfl, fun k v r hm => ?_⟩
  · rw [g0.cells, replay_append]; rfl
  · have hr : r = true := (g1.ok _ hm).1 _ _ _ _ rfl
    have := List.any_eq_false.mp hw _ hm
    simp [again, hr] at this

/-- **The assigned value stays** until code assigns the variable again: if the variable at `a` has the value
    `v` in a state (as after `server_writeback_vars`), it has it after any events without an assignment of
    `a`, in particular at the start of the next rendering of the parent. -/
theorem kept {c : List Val} {Δ : List Ev} {a : Nat} {v : Val} (h : c[a]? = some v) (hw : ∀ q w, .write q a w ∉ Δ) :
    (replay c Δ)[a]? = some v := by
  rw [replay_get Δ c (List.getElem?_eq_some_iff.mp h).1 hw, h]

/-- In the last rendering of a template, the variables have the values of the children already: a component
    element that is rendered without an assignment (the rendering remains `settled`) binds no variable that
    is `undefined` to a prop with a final value. -/
theorem last_consistent {C : Cfg} {env : Env} {args : List Arg} {content : Bool} {c : Comp} {s s' : St} {o : List OT}
    (hv : VarBinds args) (h : rNode C env (.comp args content c) s = (.ok o, s')) (hs : s'.settled = true) :
    ∃ r s1 x fs s2, rArgs env args s = (.ok r, s1) ∧ rComp C env.path (propsOf C env args content r) c s1 = (.ok (x, fs), s2) ∧ o = [x] ∧
      ∀ a, a < s1.cells.length → s'.val a = s1.val a ∧ (s1.val a = .undef → firstFinal (propsOf C env args content r) a fs = none) := by
  obtain ⟨r, s1, x, fs, s2, h1, h2, e, h3, h4⟩ := server_writeback_vars hv h
  refine ⟨r, s1, x, fs, s2, h1, h2, e, fun a ha => ?_⟩
  have key : s1.val a = .undef → firstFinal (propsOf C env args content r) a fs = none := by
    intro hu
    cases hf : firstFinal (propsOf C env args content r) a fs with
    | none => rfl
    | some v => have := (h4 a v ha hu hf).2; rw [hs] at this; cases this
  refine ⟨?_, key⟩
  rw [h3 a ha]
  split
  · rename_i hu; rw [key hu, hu]; rfl
  · rfl

/-! ## Assignments of the child, and the forms of a binding -/

/-- **An assignment by the child is local (bindable.server.writeback)**: for every props object `P`, so also if
    the prop is bound to a member or has a getter and a setter, the local binding of a prop of the pattern has
    an address `a` that no variable had before the instance; and an assignment to it, by any code of the
    render that names it, does nothing after its right side but change that variable: no object changes, no
    setter is called, and the parent is not marked as stale. What reaches the parent is the write-back alone
    (`server_writeback`). -/
theorem local_assign {C : Cfg} {path : IPath} {P : PObj} {usesId : Bool} {ps : List Param} {rest : Bool} {script : List Stmt} {body : Frag}
    {s s' : St} {o : OT} {fs : List (String × Val)} (ph : Phases C path P usesId (.pattern ps rest) script body s o fs s') {i a : Nat}
    (ha : ph.env1.vars[ph.env0.vars.length + i]? = some a) :
    s.cells.length ≤ a ∧ ∀ (env : Env) (j : Nat) (e : Expr) (t t1 : St) (v : Val), env.vars[j]? = some a → ev env e t = (.ok v, t1) →
      ev env (.set j e) t = (.ok v, { t1 with cells := t1.cells.set a v, trace := t1.trace ++ [.write env.path a v] }) := by
  obtain ⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, e, h5, rfl⟩ := ph
  dsimp only at ha
  constructor
  · obtain ⟨Δ, g, q0⟩ := (runs_rId (b0 := s.cells.length) (p := []) C (code_any _ _) usesId).at
      (show s.cells.length ≤ ({ s with nInst := s.nInst + 1, settled := true } : St).cells.length from Nat.le_refl _) h1
    have hP : SlotsOK s.cells.length AnyEv P := fun _ _ _ _ => .inr (code_any _ _)
    obtain ⟨_, _, q1⟩ := (runs_rDecl (pre := C.pre) (b0 := s.cells.length) (p := []) C hP (code_any _ env0) (.pattern ps rest)).at g.length h2
    obtain ⟨_, _, l, hl, k⟩ := q1 _ rfl
    rw [show (env1, locals).1 = env1 from rfl] at hl
    rw [hl, List.getElem?_append_right (Nat.le_add_right _ _)] at ha
    exact k a (List.mem_of_getElem? ha)
  · intro env j e t t1 v hj he
    unfold ev
    simp only [bind_eq, pure_eq]
    rw [bind_ok he, hj, bind_ok (m := writeCell env.path (some a) v) rfl, pure_apply]

/-- **The assigned value, for a member (bindable.server.writeback)**: `Wrote.assigned` for `bind:k={e.j}` sets
    the property `j` of the object that `e` gives, and nothing else: the binding then reads as `v`, and the
    other properties, objects and variables are as before. -/
theorem assigned_member {env : Env} {e : Expr} {j : String} {v : Val} {s s1 : St} {a : Nat} (he : ev env e s = (.ok (.ref a), s1))
    (ha : a < s1.heap.length) :
    ∃ s2, setB env (.mem e j) v s = (.ok (), s2) ∧ getProp (.ref a) j s2 = (.ok v, s2) ∧ s2.cells = s1.cells ∧
      (∀ b, b ≠ a → s2.heap[b]? = s1.heap[b]?) ∧ ∀ k, k ≠ j → (getProp (.ref a) k s2).1 = (getProp (.ref a) k s1).1 := by
  obtain ⟨o, ho⟩ : ∃ o, s1.heap[a]? = some o := ⟨_, List.getElem?_eq_getElem ha⟩
  obtain ⟨s2, h1, h2, h3, h4⟩ := rest_ordinary ho j v
  refine ⟨s2, ?_, by rw [h4]; simp, h2, h3, fun k hk => ?_⟩
  · unfold setB
    simp only [bind_eq]
    rw [bind_ok he]; exact h1
  · rw [h4]
    unfold getProp
    simp only [bind_eq, pure_eq]
    rw [bind_ok (a := o) (s' := s1) (by simp [fields, ho]), pure_apply]
    simp [hk]

/-- **The assigned value, for a function binding (bindable.server.writeback)**: `Wrote.assigned` for
    `bind:k={get, set}` is one call of the setter: its body is evaluated once, in the scope of the element
    with one new variable, the parameter, which has the value `v`. -/
theorem assigned_function {env : Env} {g body : Expr} {v : Val} {s s' : St} (h : setB env (.fn g body) v s = (.ok (), s')) :
    (∃ w, ev (env.add s.cells.length) body (s.push v) = (.ok w, s')) ∧
      ev (env.add s.cells.length) (.var env.vars.length) (s.push v) = (.ok v, s.push v) := by
  constructor
  · unfold setB at h
    simp only [bind_eq, pure_eq] at h
    rw [alloc_bind] at h
    obtain ⟨w, s1, h1, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    exact ⟨w, h1⟩
  · unfold ev readCell
    simp [Env.add, St.push]

end SvelteSSR.Pkg06Props10
