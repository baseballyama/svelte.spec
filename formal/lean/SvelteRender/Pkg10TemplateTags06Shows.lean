/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: what an instance shows.

  `ShF O h env ns x`: `x` is an instance of the fragment `ns` in the scope `env` that shows the values that
  the state cells have in the store `h`: every text is that of its expression, every block shows the branch
  of its present test and one item for each element of its present collection, every attachment ran with
  the present value of its expression, and every render tag shows an instance of the body of the snippet that
  its callee evaluates to now, in the snippet scope of its arguments.

  * `mF_shows`: an instantiation gives such an instance;
  * `uF_shows`: so does a flush, whatever the state cells were before;
  * `reach_shows`: so every reachable instance is one.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Scopes

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} (O : Ops V)

/-- An attachment that ran last with the present value of its expression (sec-runeffect). -/
def ShA (h : Hp V) (env : Env V) : Option (Rd V V) → Option (Nat × List (Sg V) × V) → Prop
  | none, none => True
  | some e, some (_, t, v) => eval O h.cells env e = (t, .ok v)
  | _, _ => False

mutual
/-- `x` is an instance of the node in the scope `env` that shows the values of the store `h`
    (sec-annex-d-render-dom). -/
inductive ShN (O : Ops V) (h : Hp V) : Env V → Nd V → In V → Prop
  | text {env : Env V} {e : Rd V V} {id : Nat} {v : V} : (eval O h.cells env e).2 = .ok v →
      ShN O h env (.text e) (.text id (O.text v))
  | el {env : Env V} {tag : String} {att : Option (Rd V V)} {acts : List (String × Rd V V)}
      {kids : List (Nd V)} {id : Nat} {a : Option (Nat × List (Sg V) × V)} {k : In V} :
      ShA O h env att a → ShF O h env kids k → ShN O h env (.el tag att acts kids) (.el id tag a env acts k)
  | ifb {env : Env V} {t : Rd V V} {c a : List (Nd V)} {v : V} {k : In V} :
      (eval O h.cells env t).2 = .ok v → ShF O h env (if O.truthy v then c else a) k →
      ShN O h env (.ifb t c a) (.blk (if O.truthy v then 1 else 0) [k])
  | each {env : Env V} {coll : Rd V V} {ctx : String} {idx : Option String} {body : List (Nd V)} {v : V}
      {ks : List (In V)} : (eval O h.cells env coll).2 = .ok v →
      ShFs O h (itemEnvs O env coll ctx idx (O.list v).length) body ks →
      ShN O h env (.each coll ctx idx body) (.blk 0 ks)
  | render {env : Env V} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {i : Nat} {s : Sn V}
      {k : In V} : target O h env callee opt = .ok (some (i, s)) →
      ShF O h (paramScope O env s.params args s.env) s.body k →
      ShN O h env (.render callee opt args) (.blk (i + 1) [k])
  | empty {env : Env V} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} :
      target O h env callee opt = .ok none → ShN O h env (.render callee opt args) (.blk 0 [])
  | snippet {env : Env V} {x : String} {ps : List (Param V)} {b : List (Nd V)} :
      ShN O h env (.snippet x ps b) .none
  | const {env : Env V} {x : String} {e : Rd V V} : ShN O h env (.const x e) .none
  | state {env : Env V} {x : String} {e : Rd V V} : ShN O h env (.state x e) .none
/-- `ShN` for the nodes of a fragment in its scope. -/
inductive ShL (O : Ops V) (h : Hp V) : Env V → List (Nd V) → List (In V) → Prop
  | nil {env : Env V} : ShL O h env [] []
  | cons {env : Env V} {nd : Nd V} {ns : List (Nd V)} {x : In V} {xs : List (In V)} :
      ShN O h env nd x → ShL O h env ns xs → ShL O h env (nd :: ns) (x :: xs)
/-- The same for a fragment in the scope `env` around it: it has a scope of its own (`Opened`). -/
inductive ShF (O : Ops V) (h : Hp V) : Env V → List (Nd V) → In V → Prop
  | mk {env env' : Env V} {ns : List (Nd V)} {own : List Nat} {ks : List (In V)} :
      Opened env ns env' own h → ShL O h env' ns ks → ShF O h env ns (.fr env' own ks)
/-- One instance of the fragment in each of the scopes. -/
inductive ShFs (O : Ops V) (h : Hp V) : List (Env V) → List (Nd V) → List (In V) → Prop
  | nil {ns : List (Nd V)} : ShFs O h [] ns []
  | cons {env : Env V} {envs : List (Env V)} {ns : List (Nd V)} {x : In V} {xs : List (In V)} :
      ShF O h env ns x → ShFs O h envs ns xs → ShFs O h (env :: envs) ns (x :: xs)
end

/-! ## Later stores -/

variable {O}

theorem Ext.eval {h h' : Hp V} (he : Ext h h') {env : Env V} (hb : Below h env) {α : Type} (e : Rd V α) :
    eval O h'.cells env e = eval O h.cells env e :=
  (eval_congr O (fun c hc => he.cell (hb c hc)) e).symm

theorem target_some {h : Hp V} {env : Env V} {callee : Rd V V} {opt : Bool} {i : Nat} {s : Sn V}
    (ht : target O h env callee opt = .ok (some (i, s))) :
    h.snips[i]? = some s ∧ ∃ v, (eval O h.cells env callee).2 = .ok v ∧ O.snip? v = some i := by
  unfold target at ht
  split at ht
  · cases ht
  · rename_i v hv
    split at ht
    · rename_i n hn
      split at ht
      · rename_i s' hs; cases ht; exact ⟨hs, v, hv, hn⟩
      · cases ht
    · split at ht <;> cases ht

theorem target_none {h : Hp V} {env : Env V} {callee : Rd V V} {opt : Bool}
    (ht : target O h env callee opt = .ok none) :
    ∃ v, (eval O h.cells env callee).2 = .ok v ∧ O.snip? v = none ∧ opt = true ∧ O.nullish v = true := by
  unfold target at ht
  split at ht
  · cases ht
  · rename_i v hv
    split at ht
    · split at ht <;> cases ht
    · rename_i hn
      split at ht
      · rename_i hc; rw [Bool.and_eq_true] at hc; exact ⟨v, hv, hn, hc.1, hc.2⟩
      · cases ht

theorem Ext.target {h h' : Hp V} (he : Ext h h') {env : Env V} (hb : Below h env) {callee : Rd V V}
    {opt : Bool} {r : Option (Nat × Sn V)} (ht : target O h env callee opt = .ok r) :
    target O h' env callee opt = .ok r := by
  cases r with
  | none =>
    obtain ⟨v, h1, h2, h3, h4⟩ := target_none ht
    unfold Pkg10TemplateTags06.target; rw [he.eval hb, h1]; simp [h2, h3, h4]
  | some r =>
    obtain ⟨i, s⟩ := r
    obtain ⟨h1, v, h2, h3⟩ := target_some ht
    unfold Pkg10TemplateTags06.target; rw [he.eval hb, h2]; simp [h3, he.snip h1]

theorem below_param {h : Hp V} (hw : Wf h) {env : Env V} (hb : Below h env) {i : Nat} {s : Sn V}
    (hs : h.snips[i]? = some s) (args : List (Rd V V)) :
    Below h (paramScope O env s.params args s.env) := fun c hc =>
  (paramScope_cells O env _ _ _ c hc).elim (hb c) (hw s (List.mem_of_getElem? hs) c)

theorem below_items {h : Hp V} {env : Env V} (hb : Below h env) {coll : Rd V V} {ctx : String}
    {idx : Option String} {n : Nat} : ∀ e ∈ itemEnvs O env coll ctx idx n, Below h e :=
  fun _ he c hc => hb c (itemEnvs_cells O he c hc)

theorem ShA.ext {h h' : Hp V} (he : Ext h h') {env : Env V} (hb : Below h env) {att : Option (Rd V V)}
    {a : Option (Nat × List (Sg V) × V)} (hs : ShA O h env att a) : ShA O h' env att a := by
  cases att <;> cases a <;> simp only [ShA] at hs ⊢
  rw [he.eval hb]; exact hs

mutual
theorem ShN.ext {h h' : Hp V} (he : Ext h h') (hw : Wf h) : ∀ {env : Env V} {nd : Nd V} {x : In V},
    ShN O h env nd x → Below h env → ShN O h' env nd x
  | _, _, _, .text h1, hb => .text (by rw [he.eval hb]; exact h1)
  | _, _, _, .el h1 h2, hb => .el (h1.ext he hb) (h2.ext he hw hb)
  | _, _, _, .ifb h1 h2, hb => .ifb (by rw [he.eval hb]; exact h1) (h2.ext he hw hb)
  | _, _, _, .each h1 h2, hb => .each (by rw [he.eval hb]; exact h1) (h2.ext he hw (below_items hb))
  | _, _, _, .render h1 h2, hb =>
    .render (he.target hb h1) (h2.ext he hw (below_param hw hb (target_some h1).1 _))
  | _, _, _, .empty h1, hb => .empty (he.target hb h1)
  | _, _, _, .snippet, _ => .snippet
  | _, _, _, .const, _ => .const
  | _, _, _, .state, _ => .state
theorem ShL.ext {h h' : Hp V} (he : Ext h h') (hw : Wf h) : ∀ {env : Env V} {ns : List (Nd V)}
    {xs : List (In V)}, ShL O h env ns xs → Below h env → ShL O h' env ns xs
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h1 h2, hb => .cons (h1.ext he hw hb) (h2.ext he hw hb)
theorem ShF.ext {h h' : Hp V} (he : Ext h h') (hw : Wf h) : ∀ {env : Env V} {ns : List (Nd V)}
    {x : In V}, ShF O h env ns x → Below h env → ShF O h' env ns x
  | _, _, _, .mk h1 h2, hb => .mk (h1.ext he) (h2.ext he hw (h1.below hb))
theorem ShFs.ext {h h' : Hp V} (he : Ext h h') (hw : Wf h) : ∀ {envs : List (Env V)} {ns : List (Nd V)}
    {xs : List (In V)}, ShFs O h envs ns xs → (∀ e ∈ envs, Below h e) → ShFs O h' envs ns xs
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h1 h2, hb =>
    .cons (h1.ext he hw (hb _ (.head _))) (h2.ext he hw (fun e hm => hb e (.tail _ hm)))
end

/-! ## Instantiation -/

theorem lift_ok {α : Type} {r : Res V α} {a : α} (h : lift r = .ok a) : r.2 = .ok a := by
  unfold lift at h; split at h
  · cases h; assumption
  · cases h

theorem attach_spec {env : Env V} {att : Option (Rd V V)} {st st' : St V}
    {a : Option (Nat × List (Sg V) × V)} (h : attach O env att st = .ok (a, st')) :
    st'.toHp = st.toHp ∧ ShA O st.toHp env att a := by
  cases att with
  | none => cases h; exact ⟨rfl, trivial⟩
  | some e =>
    simp only [attach] at h
    obtain ⟨v, h1, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact ⟨rfl, Prod.ext rfl (lift_ok h1)⟩

/-- What an instantiation gives: `P` in the store after it, which extends the one before. -/
def Gives (st : St V) (st' : St V) (P : Hp V → Prop) : Prop := P st'.toHp ∧ Ext st.toHp st'.toHp ∧ Wf st'.toHp

theorem mount_shows (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)), Wf st.toHp → Below st.toHp env →
      mL O n env ns st = .ok (xs, st') → Gives st st' (fun h => ShL O h env ns xs)) ∧
    (∀ (env : Env V) (nd : Nd V) (st st' : St V) (x : In V), Wf st.toHp → Below st.toHp env →
      mN O n env nd st = .ok (x, st') → Gives st st' (fun h => ShN O h env nd x)) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (st st' : St V) (x : In V), Wf st.toHp → Below st.toHp env →
      mF O n env ns st = .ok (x, st') → Gives st st' (fun h => ShF O h env ns x)) ∧
    (∀ (envs : List (Env V)) (ns : List (Nd V)) (st st' : St V) (xs : List (In V)), Wf st.toHp →
      (∀ e ∈ envs, Below st.toHp e) → mFs O n envs ns st = .ok (xs, st') →
      Gives st st' (fun h => ShFs O h envs ns xs)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mF, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns st st' xs hw hb h => ?_, fun env nd st st' x hw hb h => ?_,
      fun env ns st st' x hw hb h => ?_, fun envs ns st st' xs hw hb h => ?_⟩
    · cases ns with
      | nil => simp only [mL] at h; cases h; exact ⟨.nil, .refl _, hw⟩
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2, a3⟩ := i2 _ _ _ _ _ hw hb h1
        obtain ⟨b1, b2, b3⟩ := i1 _ _ _ _ _ a3 (hb.ext a2) h2
        exact ⟨.cons (a1.ext b2 a3 (hb.ext a2)) b1, a2.trans b2, b3⟩
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨.text (lift_ok h1), .refl _, hw⟩
      | el tag att acts kids =>
        simp only [mN] at h
        obtain ⟨⟨a, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2⟩ := attach_spec h1
        simp only at a1
        obtain ⟨b1, b2, b3⟩ := i3 _ _ _ _ _ (a1 ▸ hw) (a1 ▸ hb) h2
        rw [a1] at b2
        exact ⟨.el (a2.ext b2 hb) b1, b2, b3⟩
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨b1, b2, b3⟩ := i3 _ _ _ _ _ hw hb h2
        exact ⟨.ifb (by rw [b2.eval hb]; exact lift_ok h1) b1, b2, b3⟩
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨b1, b2, b3⟩ := i4 _ _ _ _ _ hw (below_items hb) h2
        exact ⟨.each (by rw [b2.eval hb]; exact lift_ok h1) b1, b2, b3⟩
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨r, h1, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; exact ⟨.empty h1, .refl _, hw⟩
        | some r =>
          obtain ⟨i, s⟩ := r
          obtain ⟨⟨k, st1⟩, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨b1, b2, b3⟩ := i3 _ _ _ _ _ hw (below_param hw hb (target_some h1).1 _) h2
          exact ⟨.render (b2.target hb h1) b1, b2, b3⟩
      | snippet => simp only [mN] at h; cases E.pure_ok h; exact ⟨.snippet, .refl _, hw⟩
      | const => simp only [mN] at h; cases E.pure_ok h; exact ⟨.const, .refl _, hw⟩
      | state => simp only [mN] at h; cases E.pure_ok h; exact ⟨.state, .refl _, hw⟩
    · simp only [mF] at h
      obtain ⟨⟨env', own, h0⟩, h1, h⟩ := E.bind_ok h
      obtain ⟨⟨ks, st1⟩, h2, h⟩ := E.bind_ok h
      cases E.pure_ok h
      obtain ⟨a1, a2, _⟩ := openF_spec O h1
      obtain ⟨a3, a4⟩ := openF_wf O h1 hw hb
      obtain ⟨b1, b2, b3⟩ := i1 _ _ _ _ _ a3 a4 h2
      exact ⟨.mk (a1.ext b2) b1, a2.trans b2, b3⟩
    · cases envs with
      | nil => simp only [mFs] at h; cases h; exact ⟨.nil, .refl _, hw⟩
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2, a3⟩ := i3 _ _ _ _ _ hw (hb _ (.head _)) h1
        obtain ⟨b1, b2, b3⟩ := i4 _ _ _ _ _ a3 (fun e hm => (hb e (.tail _ hm)).ext a2) h2
        exact ⟨.cons (a1.ext b2 a3 ((hb _ (.head _)).ext a2)) b1, a2.trans b2, b3⟩

/-! ## Flushes -/

/-- `h` can come after `h0`, with other values in the state cells. -/
structure Later (h0 h : Hp V) : Prop where
  cells : h0.cells.length ≤ h.cells.length
  snips : ∃ l, h.snips = h0.snips ++ l

theorem Later.ext {a b c : Hp V} (h : Later a b) (h' : Ext b c) : Later a c := by
  obtain ⟨h1, ⟨l, h2⟩⟩ := h
  obtain ⟨l', h3⟩ := h'.snips
  exact ⟨Nat.le_trans h1 h'.le, ⟨l ++ l', by simp [h3, h2]⟩⟩

theorem Later.snip {a b : Hp V} (h : Later a b) {i : Nat} {s : Sn V} (hs : a.snips[i]? = some s) :
    b.snips[i]? = some s := by
  obtain ⟨_, ⟨l, h1⟩⟩ := h
  rw [h1, List.getElem?_append_left]
  · exact hs
  · exact (List.getElem?_eq_some_iff.mp hs).1

theorem Later.opened {a b : Hp V} (h : Later a b) {env env' : Env V} {ns : List (Nd V)} {own : List Nat}
    (ho : Opened env ns env' own a) : Opened env ns env' own b := by
  obtain ⟨⟨ds, base, h1, h2, h3⟩, h4, h5⟩ := ho
  exact ⟨⟨ds, base, h1, h2, fun j x ps b hj => h.snip (h3 j x ps b hj)⟩, h4,
    fun c hc => Nat.lt_of_lt_of_le (h5 c hc) h.cells⟩

theorem itemEnvs_get {env : Env V} {coll : Rd V V} {ctx : String} {idx : Option String} {n i : Nat}
    (h : i < n) : (itemEnvs O env coll ctx idx n)[i]? = (itemEnvs O env coll ctx idx (i + 1))[i]? := by
  simp [itemEnvs, List.getElem?_range h]

/-- The items of an each block and the instances of the present ones, up to the shorter list. -/
theorem items_prefix {env : Env V} {coll : Rd V V} {ctx : String} {idx : Option String} (n m : Nat) :
    ∃ l a b, itemEnvs O env coll ctx idx n = l ++ a ∧ itemEnvs O env coll ctx idx m = l ++ b ∧
      (a = [] ∨ b = []) := by
  rcases Nat.le_total n m with h | h
  · refine ⟨_, [], (itemEnvs O env coll ctx idx m).drop n, (List.append_nil _).symm, ?_, .inl rfl⟩
    rw [show itemEnvs O env coll ctx idx n = (itemEnvs O env coll ctx idx m).take n by
      simp [itemEnvs, ← List.map_take, List.take_range, Nat.min_eq_left h]]
    exact (List.take_append_drop _ _).symm
  · refine ⟨_, (itemEnvs O env coll ctx idx n).drop m, [], ?_, (List.append_nil _).symm, .inr rfl⟩
    rw [show itemEnvs O env coll ctx idx m = (itemEnvs O env coll ctx idx n).take m by
      simp [itemEnvs, ← List.map_take, List.take_range, Nat.min_eq_left h]]
    exact (List.take_append_drop _ _).symm

/-- The scopes `es'` are those of the instances of `es`, as far as both lists go. -/
def Agree : List (Env V) → List (Env V) → Prop
  | e :: es, e' :: es' => e = e' ∧ Agree es es'
  | _, _ => True

theorem agree_items {env : Env V} {coll : Rd V V} {ctx : String} {idx : Option String} (n m : Nat) :
    Agree (itemEnvs O env coll ctx idx n) (itemEnvs O env coll ctx idx m) := by
  obtain ⟨l, a, b, h1, h2, h3⟩ := items_prefix (O := O) (env := env) (coll := coll) (ctx := ctx) (idx := idx) n m
  rw [h1, h2]; clear h1 h2
  induction l with
  | nil => rcases h3 with rfl | rfl
           · cases b <;> trivial
           · cases a <;> trivial
  | cons x l ih => exact ⟨rfl, ih⟩

/-! ### The reads of an evaluation determine its result -/

/-- Two results whose reads start in the same way are equal, and what follows them is equal. -/
def Code {α : Type} (r r' : Res V α) : Prop := ∀ s s' : List (Sg V), r.1 ++ s = r'.1 ++ s' → r = r' ∧ s = s'

theorem run_code {ρ ρ' : String → Res V V} (h : ∀ x, Code (ρ x) (ρ' x)) {α : Type} :
    ∀ e : Rd V α, Code (e.run ρ) (e.run ρ')
  | .ret a => fun s s' hs => ⟨rfl, by simpa [Rd.run] using hs⟩
  | .err a => fun s s' hs => ⟨rfl, by simpa [Rd.run] using hs⟩
  | .read x k => fun s s' hs => by
    simp only [Rd.run] at hs ⊢
    have hx := h x
    generalize ρ x = r at hs hx ⊢
    generalize ρ' x = r' at hs hx ⊢
    obtain ⟨t, r | v⟩ := r <;> obtain ⟨t', r' | v'⟩ := r'
    · obtain ⟨h1, h2⟩ := hx _ _ hs; cases h1; exact ⟨rfl, h2⟩
    · simp only [List.append_assoc] at hs
      obtain ⟨h1, _⟩ := hx _ _ hs; cases h1
    · simp only [List.append_assoc] at hs
      obtain ⟨h1, _⟩ := hx _ _ hs; cases h1
    · simp only [List.append_assoc] at hs
      obtain ⟨h1, h2⟩ := hx _ _ hs
      cases h1
      obtain ⟨h3, h4⟩ := run_code h (k v) _ _ h2
      exact ⟨by simp only [h3], h4⟩

mutual
theorem bnd_code (σ σ' : List V) : ∀ b : Bnd V, Code (bndVal O σ b) (bndVal O σ' b)
  | .cell n => fun s s' hs => by
    simp only [bndVal, List.cons_append, List.nil_append, List.cons.injEq, Except.ok.injEq] at hs ⊢
    exact ⟨by rw [hs.1], hs.2⟩
  | .snip n => fun s s' hs => ⟨rfl, by simpa [bndVal] using hs⟩
  | .thunk memo e env => fun s s' hs => by
    cases memo
    · simp only [bndVal, Bool.false_eq_true, ite_false] at hs ⊢
      exact run_code (look_code σ σ' env) e s s' hs
    · simp only [bndVal, ite_true, List.cons_append, List.nil_append, List.cons.injEq] at hs ⊢
      exact ⟨by rw [hs.1], hs.2⟩
theorem look_code (σ σ' : List V) : ∀ (env : List (String × Bnd V)) (x : String),
    Code (envLook O σ env x) (envLook O σ' env x)
  | [], _ => fun s s' hs => ⟨rfl, by simpa [envLook] using hs⟩
  | (y, b) :: env, x => by
    simp only [envLook]
    split
    · exact bnd_code σ σ' b
    · exact look_code σ σ' env x
end

/-- When every signal that an evaluation reads yields what it yielded before, the evaluation has the
    result that it had before (sec-get): so an effect need not run again. -/
theorem eval_same {σ σ' : List V} {env : Env V} {α : Type} {e : Rd V α}
    (h : (eval O σ env e).1 = (eval O σ' env e).1) : eval O σ env e = eval O σ' env e :=
  (run_code (look_code σ σ' env) e [] [] (congrArg (· ++ []) h)).1

section
variable [DecidableEq V]

theorem reattach_spec {env : Env V} {att : Option (Rd V V)} {a a' : Option (Nat × List (Sg V) × V)}
    {st st' : St V} {h0 : Hp V} (hs : ShA O h0 env att a) (h : reattach O env att a st = .ok (a', st')) :
    st'.toHp = st.toHp ∧ ShA O st.toHp env att a' := by
  cases att with
  | none =>
    cases a with
    | none => simp only [reattach] at h; cases h; exact ⟨rfl, trivial⟩
    | some => cases hs
  | some e =>
    cases a with
    | none => cases hs
    | some a =>
      obtain ⟨i, t, w⟩ := a
      simp only [reattach] at h
      obtain ⟨v, h1, h⟩ := E.bind_ok h
      have h1 := lift_ok h1
      split at h
      · rename_i ht
        cases E.pure_ok h
        refine ⟨rfl, ?_⟩
        simp only [ShA] at hs ⊢
        rw [eval_same (σ' := h0.cells) (by rw [ht, hs]), hs]
      · cases E.pure_ok h
        exact ⟨rfl, Prod.ext rfl h1⟩

theorem update_shows (n : Nat) (h0 : Hp V) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V), ShL O h0 env ns xs →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → uL O n env ns xs st = .ok (xs', st') →
      Gives st st' (fun h => ShL O h env ns xs')) ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V), ShN O h0 env nd x →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → uN O n env nd x st = .ok (x', st') →
      Gives st st' (fun h => ShN O h env nd x')) ∧
    (∀ (env : Env V) (ns : List (Nd V)) (x x' : In V) (st st' : St V), ShF O h0 env ns x →
      Later h0 st.toHp → Wf st.toHp → Below st.toHp env → uF O n ns x st = .ok (x', st') →
      Gives st st' (fun h => ShF O h env ns x')) ∧
    (∀ (envs envs' : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      ShFs O h0 envs ns xs → Agree envs envs' → Later h0 st.toHp → Wf st.toHp →
      (∀ e ∈ envs', Below st.toHp e) → uFs O n envs' ns xs st = .ok (xs', st') →
      Gives st st' (fun h => ShFs O h envs' ns xs')) ∧
    (∀ (key key' : Nat) (env : Env V) (ns : List (Nd V)) (ks : List (In V)) (x' : In V) (st st' : St V),
      (key = key' → ∀ k, ks = [k] → ShF O h0 env ns k) → Later h0 st.toHp → Wf st.toHp → Below st.toHp env →
      uSlot O n key ks key' env ns st = .ok (x', st') →
      ∃ k, x' = .blk key' [k] ∧ Gives st st' (fun h => ShF O h env ns k)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;>
      simp only [uL, uN, uF, uFs, uSlot] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    refine ⟨fun env ns xs xs' st st' hs hl hw hb h => ?_, fun env nd x x' st st' hs hl hw hb h => ?_,
      fun env ns x x' st st' hs hl hw hb h => ?_, fun envs envs' ns xs xs' st st' hs ha hl hw hb h => ?_,
      fun key key' env ns ks x' st st' hs hl hw hb h => ?_⟩
    · cases hs with
      | nil => simp only [uL] at h; cases h; exact ⟨.nil, .refl _, hw⟩
      | cons h1 h2 =>
        simp only [uL] at h
        obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2, a3⟩ := i2 _ _ _ _ _ _ h1 hl hw hb h3
        obtain ⟨b1, b2, b3⟩ := i1 _ _ _ _ _ _ h2 (hl.ext a2) a3 (hb.ext a2) h4
        exact ⟨.cons (a1.ext b2 a3 (hb.ext a2)) b1, a2.trans b2, b3⟩
    · cases hs with
      | text _ =>
        simp only [uN] at h
        obtain ⟨v, h1, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨.text (lift_ok h1), .refl _, hw⟩
      | el h1 h2 =>
        simp only [uN] at h
        obtain ⟨⟨a, st1⟩, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨k, st2⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨a1, a2⟩ := reattach_spec h1 h3
        obtain ⟨b1, b2, b3⟩ := i3 _ _ _ _ _ _ h2 (a1 ▸ hl) (a1 ▸ hw) (a1 ▸ hb) h4
        rw [a1] at b2
        exact ⟨.el (a2.ext b2 hb) b1, b2, b3⟩
      | @ifb _ t c a v0 k h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        obtain ⟨k', rfl, b1, b2, b3⟩ := i5 _ _ _ _ _ _ _ _ (by
          intro he k hk
          cases hk
          have : O.truthy v0 = O.truthy v := by
            cases h5 : O.truthy v0 <;> cases h6 : O.truthy v <;> simp [h5, h6] at he ⊢
          rw [← this]; exact h2) hl hw hb h
        exact ⟨.ifb (by rw [b2.eval hb]; exact lift_ok h3) b1, b2, b3⟩
      | each h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h3, h⟩ := E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h4, h⟩ := E.bind_ok h
        cases E.pure_ok h
        obtain ⟨b1, b2, b3⟩ := i4 _ _ _ _ _ _ _ h2 (agree_items _ _) hl hw (below_items hb) h4
        exact ⟨.each (by rw [b2.eval hb]; exact lift_ok h3) b1, b2, b3⟩
      | @render _ callee opt args i s k h1 h2 =>
        simp only [uN] at h
        obtain ⟨r, h3, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; refine ⟨?_, ?_, ?_⟩ <;> split <;> first | exact .empty h3 | exact .refl _ | exact hw
        | some r =>
          obtain ⟨i', s'⟩ := r
          obtain ⟨k', rfl, b1, b2, b3⟩ := i5 _ _ _ _ _ _ _ _ (by
            intro he k hk
            cases hk
            cases Nat.succ.inj he
            have h5 := hl.snip (target_some h1).1
            rw [(target_some h3).1] at h5
            cases h5; exact h2) hl hw (below_param hw hb (target_some h3).1 _) h
          exact ⟨.render (b2.target hb h3) b1, b2, b3⟩
      | empty h1 =>
        simp only [uN] at h
        obtain ⟨r, h3, h⟩ := E.bind_ok h
        cases r with
        | none => cases E.pure_ok h; exact ⟨.empty h3, .refl _, hw⟩
        | some r =>
          obtain ⟨i', s'⟩ := r
          obtain ⟨k', rfl, b1, b2, b3⟩ := i5 _ _ _ _ _ _ _ _ (fun _ _ hk => by cases hk) hl hw
            (below_param hw hb (target_some h3).1 _) h
          exact ⟨.render (b2.target hb h3) b1, b2, b3⟩
      | snippet => simp only [uN] at h; cases E.pure_ok h; exact ⟨.snippet, .refl _, hw⟩
      | const => simp only [uN] at h; cases E.pure_ok h; exact ⟨.const, .refl _, hw⟩
      | state => simp only [uN] at h; cases E.pure_ok h; exact ⟨.state, .refl _, hw⟩
    · cases hs with
      | mk h1 h2 =>
        simp only [uF] at h
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        have h4 := hl.opened h1
        obtain ⟨b1, b2, b3⟩ := i1 _ _ _ _ _ _ h2 hl hw (h4.below hb) h3
        exact ⟨.mk (h4.ext b2) b1, b2, b3⟩
    · cases envs' with
      | nil => simp only [uFs] at h; cases h; exact ⟨.nil, .refl _, hw⟩
      | cons e es =>
        cases hs with
        | nil => simp only [uFs] at h; exact (mount_shows (n + 1)).2.2.2 _ _ _ _ _ hw hb h
        | cons h1 h2 =>
          simp only [uFs] at h
          obtain ⟨rfl, ha⟩ := ha
          obtain ⟨⟨x, st1⟩, h3, h⟩ := E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨a1, a2, a3⟩ := i3 _ _ _ _ _ _ h1 hl hw (hb _ (.head _)) h3
          obtain ⟨b1, b2, b3⟩ := i4 _ _ _ _ _ _ _ h2 ha (hl.ext a2) a3
            (fun e hm => (hb e (.tail _ hm)).ext a2) h4
          exact ⟨.cons (a1.ext b2 a3 ((hb _ (.head _)).ext a2)) b1, a2.trans b2, b3⟩
    · have fresh : ∀ {x' : In V} {st' : St V}, ((do
          let (k', st) ← mF O n env ns (st.destroy ks)
          pure (.blk key' [k'], st) : R V (In V × St V)) = .ok (x', st')) →
          ∃ k, x' = .blk key' [k] ∧ Gives st st' (fun h => ShF O h env ns k) := by
        intro x' st' h
        obtain ⟨⟨k, st1⟩, h3, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨k, rfl, (mount_shows n).2.2.1 _ _ (st.destroy ks) _ _ hw hb h3⟩
      simp only [uSlot] at h
      split at h
      · rename_i k
        split at h
        · rename_i he
          obtain ⟨⟨k', st1⟩, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          exact ⟨k', rfl, i3 _ _ _ _ _ _ (hs he k rfl) hl hw hb h3⟩
        · exact fresh h
      · exact fresh h

omit [DecidableEq V] in
theorem write_length (st : St V) (ws : List (Nat × V)) :
    (st.write ws).cells.length = st.cells.length := by
  simp only [St.write]
  generalize st.cells = σ
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih => simp only [List.foldl_cons]; rw [ih]; simp

omit [DecidableEq V] in
theorem write_later (st : St V) (ws : List (Nat × V)) : Later st.toHp (st.write ws).toHp :=
  ⟨Nat.le_of_eq (write_length st ws).symm, ⟨[], by simp [St.write]⟩⟩

omit [DecidableEq V] in
theorem write_wf {st : St V} (hw : Wf st.toHp) (ws : List (Nat × V)) : Wf (st.write ws).toHp :=
  fun s hs c hc => by rw [write_length]; exact hw s hs c hc

/-- **Every reachable instance shows the present values** (sec-instantiatefragment, sec-flush): after the
    instantiation of a template, and after any sequence of assignments and flushes. -/
theorem reach_shows {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In V} {st : St V} (h : Reach O env ns st0 x st) :
    ShF O st.toHp env ns x ∧ Wf st.toHp ∧ Below st.toHp env := by
  induction h with
  | mount hm =>
    obtain ⟨h1, h2, h3⟩ := (mount_shows _).2.2.1 _ _ _ _ _ hw0 hb0 hm
    exact ⟨h1, h3, hb0.ext h2⟩
  | flush ws _ hu ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hb : Below (St.write _ ws).toHp env := fun c hc => by rw [write_length]; exact h3 c hc
    obtain ⟨a1, a2, a3⟩ := (update_shows _ _).2.2.1 _ _ _ _ _ _ h1 (write_later _ ws) (write_wf h2 ws) hb hu
    exact ⟨a1, a3, hb.ext a2⟩

end

end SvelteRender.Pkg10TemplateTags06
