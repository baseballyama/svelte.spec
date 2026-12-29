/-
  Annex D.7 (SvelteSSR), work package 00-front-28: what values an expression of a template can have on the server
  (conformance.profile.hydration).

  `Exp.abs` computes from the source which values an expression can have when the server renders it: a list of values, or any value
  without U+0000 (`clean`), or any value (`any`). A prop has the value that the component gets, a derived the values of its
  expression, an item those of the collection, a `$state` variable those of its initial value (`declT`). `run_abs`: the machine computes only such values.
-/
import SvelteSSR.Pkg00Front28Html
import SvelteSSR.Pkg00Front22Mount

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Sets of values -/

/-- What is known of a value. -/
inductive Abs where
  | any | clean
  | fin (vs : List Val)
deriving Repr, Inhabited

/-- The value is one of them. -/
def Abs.Mem (x : Val) : Abs → Prop
  | .any => True
  | .clean => x.clean = true
  | .fin vs => x ∈ vs

/-- None of the values has U+0000. -/
def Abs.isClean : Abs → Bool
  | .any => false
  | .clean => true
  | .fin vs => vs.all Val.clean

theorem Abs.clean_of {a : Abs} (h : a.isClean = true) {x : Val} (hx : a.Mem x) : x.clean = true := by
  cases a with
  | any => cases h
  | clean => exact hx
  | fin vs => exact List.all_eq_true.mp h x hx

/-- A list of values, if it is not too long. -/
def fins (vs : List Val) : Abs := if vs.length ≤ 64 then .fin vs else if vs.all Val.clean then .clean else .any

theorem fins_mem {vs : List Val} {x : Val} (h : x ∈ vs) : (fins vs).Mem x := by
  unfold fins
  split
  · exact h
  · split
    · rename_i hc; exact List.all_eq_true.mp hc x h
    · trivial

/-- One of two values. -/
def Abs.join : Abs → Abs → Abs
  | .fin a, .fin b => fins (a ++ b)
  | a, b => if a.isClean && b.isClean then .clean else .any

theorem join_mem {a b : Abs} {x : Val} (h : a.Mem x ∨ b.Mem x) : (a.join b).Mem x := by
  have key : (if a.isClean && b.isClean then Abs.clean else .any).Mem x := by
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact h.elim (Abs.clean_of hc.1) (Abs.clean_of hc.2)
    · trivial
  cases a <;> cases b <;> first | exact key | exact fins_mem (List.mem_append.mpr h)

/-! ## The functions of a template -/

theorem cut_sub : ∀ (n : Nat) (st cs : List Char), ∀ x ∈ Pkg14ElementDirectives10.cutN n st cs, ∀ c ∈ x, c ∈ cs
  | 0, _, cs, x, hx, c, hc => by
    have : x = cs := by simpa [Pkg14ElementDirectives10.cutN] using hx
    rwa [this] at hc
  | n + 1, st, cs, x, hx, c, hc => by
    unfold Pkg14ElementDirectives10.cutN at hx
    split at hx
    · have : x = [] := by simpa using hx
      rw [this] at hc; cases hc
    · rename_i ts r ok he
      obtain ⟨p, -, hp, -⟩ := Pkg14ElementDirectives10.lex1_cont he
      have ih := cut_sub n
      split at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · cases hc
        · rw [hp]; exact List.mem_append_right _ (ih _ r x hx c hc)
      · have hpre : ∀ (q : List Char) (xs : List (List Char)), x ∈ Pkg14ElementDirectives10.pre q xs → (∃ y ∈ xs, x = q ++ y) ∨ x = q ∨ x ∈ xs := by
          intro q xs h
          cases xs with
          | nil => exact .inr (.inl (by simpa [Pkg14ElementDirectives10.pre] using h))
          | cons y ys =>
            rcases List.mem_cons.mp h with h | h
            · exact .inl ⟨y, List.mem_cons_self, h⟩
            · exact .inr (.inr (List.mem_cons_of_mem _ h))
        rcases hpre _ _ hx with ⟨y, hy, rfl⟩ | rfl | hx
        · rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_of_mem_take hc
          · rw [hp]; exact List.mem_append_right _ (ih _ r y hy c hc)
        · exact List.mem_of_mem_take hc
        · rw [hp]; exact List.mem_append_right _ (ih _ r x hx c hc)

theorem noNul_kept (names : List String) {s : String} (h : noNul s.toList = true) : noNul (keptOf names s).toList = true := by
  rw [noNul_iff] at h ⊢
  simp only [keptOf, String.toList_ofList, Pkg14ElementDirectives10.semis, List.mem_flatMap, not_exists, not_and, List.mem_append, not_or]
  intro x hx
  refine ⟨fun hc => h ?_, by simp⟩
  exact cut_sub _ _ _ x (List.mem_filter.mp hx).1 _ hc

theorem noNul_decl {n : String} (hn : noNul n.toList = true) (imp : Bool) {s : String} (h : noNul s.toList = true) :
    noNul (declOfDir n imp s).toList = true := by
  rw [noNul_iff] at hn h ⊢
  unfold declOfDir
  split
  · simp
  · simp only [String.toList_ofList, Pkg14ElementDirectives10.semis, Pkg14ElementDirectives10.dirText, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨⟨hn, by decide, h⟩, ?_⟩, by decide, by simp⟩
    split
    · decide
    · simp

/-- The function gives no U+0000 that its argument does not have. -/
def keeps : Un → Bool
  | .word n | .decl n _ => noNul n.toList
  | _ => true

theorem app_keeps {f : Un} {x : Val} (hf : keeps f = true) (h : x.clean = true) : (f.app x).clean = true := by
  cases f with
  | html ns => exact noNul_text h
  | kept names => exact noNul_kept names (noNul_text h)
  | decl n imp => exact noNul_decl hf imp (noNul_text h)
  | word n => exact app_clean (f := .word n) hf h
  | _ => exact app_clean (by rfl) h

/-- The function on what is known of its argument. The key of a value may be any number. -/
def Abs.map (f : Un) : Abs → Abs
  | .any => if f = .key then .clean else .any
  | .clean => if keeps f then .clean else .any
  | .fin vs => if f = .key then .clean else .fin (vs.map f.app)

/-- Numbers and undefined. -/
def Abs.nth (i : Nat) : Abs → Abs
  | .fin vs => .fin (vs.map (·.nth i))
  | _ => .clean

/-- The values of the items of a collection. -/
def Abs.items : Abs → Abs
  | .fin vs => fins (vs.flatMap fun v => v.items.map .num)
  | _ => .clean

/-- An operation of two values. -/
def Abs.two (f : Val → Val → Val) (g : Bool) : Abs → Abs → Abs
  | .fin a, .fin b => fins (a.flatMap fun x => b.map (f x))
  | a, b => if g || a.isClean && b.isClean then .clean else .any

/-- What is known of a variable, and whether it is the number of a key, which the source of the machine contains. -/
structure AV where
  abs : Abs
  key : Bool := false
deriving Repr, Inhabited

/-- **The values of an expression**, by what is known of the variables. -/
def _root_.SvelteSSR.Pkg00Front11.Exp.abs (env : List AV) : Exp → Abs
  | .lit v => .fin [v]
  | .var i => match env[i]? with
    | some a => a.abs
    | none => .fin [.undef]
  | .add a b => (a.abs env).two Val.add true (b.abs env)
  | .cat a b => (a.abs env).two (fun x y => .str (x.text ++ y.text)) false (b.abs env)
  | .eq _ _ => .fin [.bool true, .bool false]
  | .cond c a b => match c.abs env with
    | .fin vs => if vs.all Val.truthy then a.abs env else if vs.all (!·.truthy) then b.abs env else (a.abs env).join (b.abs env)
    | _ => (a.abs env).join (b.abs env)
  | .un f e => (e.abs env).map f

/-! ## The values of an expression of the machine -/

/-- The values that an expression in a scope can have if each `$state` variable `s` has a value `x` with `D s x`. A signal may
    have no value yet. -/
def Poss (D : Src → Val → Prop) : CE → Val → Prop
  | .lit v, x => x = v
  | .get s, x => D s x
  | .memo _ e, x => x = .undef ∨ Poss D e x
  | .prop e, x => Poss D e x
  | .nth e i, x => ∃ y, Poss D e y ∧ x = y.nth i
  | .un f e, x => if f = .key then ∃ n, x = .list [n] else ∃ y, Poss D e y ∧ x = f.app y
  | .add a b, x => ∃ y z, Poss D a y ∧ Poss D b z ∧ x = y.add z
  | .cat a b, x => ∃ y z, Poss D a y ∧ Poss D b z ∧ x = .str (y.text ++ z.text)
  | .eq _ _, x => ∃ b, x = .bool b
  | .cond c a b, x => ∃ t, Poss D c t ∧ if t.truthy then Poss D a x else Poss D b x

/-- The expression is that of an `{@html}` tag. -/
def isHtmlE : CE → Bool
  | .un (.html _) _ => true
  | _ => false

variable {D : Src → Val → Prop}

/-- What is known of the variables of a scope is true. -/
structure Knows (D : Src → Val → Prop) (env : Env) (a : List AV) : Prop where
  len : env.length = a.length
  abs : ∀ (i : Nat) (e : CE) (v : AV), env[i]? = some e → a[i]? = some v → (∀ x, Poss D e x → v.abs.Mem x) ∧ (v.key = true → ∃ k, e = .lit (.num k)) ∧ isHtmlE e = false

theorem nth_cases (y : Val) (i : Nat) : y.nth i = .undef ∨ ∃ n, y.nth i = .num n := by
  unfold Val.nth; split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

theorem two_mem {f : Val → Val → Val} {g : Bool} (hf : ∀ x y, (g = true ∨ (x.clean = true ∧ y.clean = true)) → (f x y).clean = true)
    {a b : Abs} {x y : Val} (hx : a.Mem x) (hy : b.Mem y) : (a.two f g b).Mem (f x y) := by
  have key : (if g || a.isClean && b.isClean then Abs.clean else .any).Mem (f x y) := by
    split
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      exact hf x y (hc.imp id fun hc => ⟨Abs.clean_of hc.1 hx, Abs.clean_of hc.2 hy⟩)
    · trivial
  cases a <;> cases b <;> first | exact key | exact fins_mem (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)

/-- **What the source says of an expression is true** for the values that it can have in its scope. -/
theorem abs_ok {env : Env} {a : List AV} (h : Knows D env a) : ∀ (e : Exp) (x : Val), Poss D (e.close env) x → (e.abs a).Mem x
  | .lit v, x, hx => List.mem_singleton.mpr hx
  | .var i, x, hx => by
    simp only [Exp.close] at hx
    simp only [Exp.abs]
    cases he : env[i]? with
    | none =>
      have : a[i]? = none := by rw [List.getElem?_eq_none_iff] at he ⊢; have := h.len; omega
      rw [this]; rw [he] at hx; exact List.mem_singleton.mpr hx
    | some e =>
      rw [he] at hx
      have hi : i < a.length := by have := (List.getElem?_eq_some_iff.mp he).1; have := h.len; omega
      rw [List.getElem?_eq_getElem hi]
      exact (h.abs i e _ he (List.getElem?_eq_getElem hi)).1 x hx
  | .add b c, x, hx => by
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    refine two_mem (fun x y _ => ?_) (abs_ok h b y hy) (abs_ok h c z hz)
    unfold Val.add; split <;> rfl
  | .cat b c, x, hx => by
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    refine two_mem (f := fun x y => .str (x.text ++ y.text)) (fun x y hc => ?_) (abs_ok h b y hy) (abs_ok h c z hz)
    rcases hc with hc | hc
    · cases hc
    · simp only [Val.clean, String.toList_append, noNul_append, noNul_text hc.1, noNul_text hc.2, Bool.and_self]
  | .eq _ _, x, hx => by
    obtain ⟨b, rfl⟩ := hx
    cases b <;> simp [Exp.abs, Abs.Mem]
  | .cond c b d, x, hx => by
    obtain ⟨t, ht, hx⟩ := hx
    have h1 := abs_ok h c t ht
    have hj : ((b.abs a).join (d.abs a)).Mem x := join_mem (by
      split at hx
      · exact .inl (abs_ok h b x hx)
      · exact .inr (abs_ok h d x hx))
    simp only [Exp.abs]
    split
    · rename_i vs hv
      rw [hv] at h1
      split
      · rename_i ha
        rw [List.all_eq_true.mp ha t h1] at hx
        exact abs_ok h b x hx
      · split
        · rename_i ha
          have := List.all_eq_true.mp ha t h1
          simp only [Bool.not_eq_true'] at this
          rw [this] at hx
          exact abs_ok h d x hx
        · exact hj
    · exact hj
  | .un f e, x, hx => by
    simp only [Exp.close, Poss] at hx
    simp only [Exp.abs]
    split at hx
    · rename_i hf
      obtain ⟨n, rfl⟩ := hx
      subst hf
      cases e.abs a <;> exact rfl
    · rename_i hf
      obtain ⟨y, hy, rfl⟩ := hx
      have h1 := abs_ok h e y hy
      cases he : e.abs a with
      | any => simp only [Abs.map, hf, ite_false]; trivial
      | clean =>
        rw [he] at h1
        simp only [Abs.map]
        split
        · rename_i hk; exact app_keeps hk h1
        · trivial
      | fin vs =>
        rw [he] at h1
        simp only [Abs.map, hf, ite_false]
        exact List.mem_map.mpr ⟨y, h1, rfl⟩

/-! ## The machine computes only these values -/

/-- Every signal has a value that its expression can have. -/
structure Safe (D : Src → Val → Prop) (S : Sto) : Prop where
  get : ∀ s, D s (S.val (.get s)).v
  memo : ∀ s e, Poss D (.memo s e) (S.val (.memo s e)).v

theorem safe_empty (hD : ∀ s, D s .undef) : Safe D .empty := ⟨fun s => hD s, fun _ _ => .inl rfl⟩

theorem Safe.put {S : Sto} (h : Safe D S) {c : CE} {x : V} (hx : Poss D c x.v) : Safe D (S.put c x) := by
  refine ⟨fun s => ?_, fun s e => ?_⟩
  · simp only [Sto.put]; split
    · rename_i e; rw [named_v]; subst e; exact hx
    · exact h.get s
  · simp only [Sto.put]; split
    · rename_i e; rw [named_v]; subst e; exact hx
    · exact h.memo s e

/-- Bringing a signal up to date keeps this. -/
def TSafe (D : Src → Val → Prop) (T : Tbl) : Prop := ∀ p ∈ T, ∀ S, Safe D S → Safe D (p.2 S)

theorem op_safe {T : Tbl} (hT : TSafe D T) (c : CE) {S : Sto} (h : Safe D S) : Safe D (T.op c S) := by
  unfold Tbl.op
  cases hl : List.lookup c T with
  | none => exact h
  | some f => exact hT _ (Pkg00Front22.lookup_mem hl) S h

theorem unV_app {f : Un} (hf : f ≠ .key) (n : Nat) (x : V) : (unV f n x).v = f.app x.v := by
  cases f <;> first | rfl | exact absurd rfl hf

theorem ev_safe {T : Tbl} (hT : TSafe D T) : ∀ (e : CE) (S : Sto), Safe D S → Safe D (ev T e S).1 ∧ Poss D e (ev T e S).2.1.v
  | .lit _, _, h => ⟨h, rfl⟩
  | .get s, _, h => ⟨h, h.get s⟩
  | .memo s e, S, h => ⟨op_safe hT _ h, (op_safe hT _ h).memo s e⟩
  | .prop e, S, h => ev_safe hT e S h
  | .nth e i, S, h => by obtain ⟨h1, h2⟩ := ev_safe hT e S h; exact ⟨h1, _, h2, rfl⟩
  | .un f e, S, h => by
    obtain ⟨h1, h2⟩ := ev_safe hT e S h
    refine ⟨h1, ?_⟩
    simp only [Poss, ev]
    split
    · rename_i hf; subst hf; exact ⟨_, rfl⟩
    · rename_i hf; exact ⟨_, h2, unV_app hf _ _⟩
  | .add a b, S, h | .cat a b, S, h => by
    obtain ⟨h1, h2⟩ := ev_safe hT a S h
    obtain ⟨g1, g2⟩ := ev_safe hT b _ h1
    exact ⟨g1, _, _, h2, g2, rfl⟩
  | .eq a b, S, h => ⟨(ev_safe hT b _ (ev_safe hT a S h).1).1, _, rfl⟩
  | .cond c a b, S, h => by
    obtain ⟨h1, h2⟩ := ev_safe hT c S h
    simp only [ev, Poss]
    refine ⟨?_, _, h2, ?_⟩
    · split
      · exact (ev_safe hT a _ h1).1
      · exact (ev_safe hT b _ h1).1
    · split
      · exact (ev_safe hT a _ h1).2
      · exact (ev_safe hT b _ h1).2

theorem chk_safe {T : Tbl} (hT : TSafe D T) : ∀ (ds : Deps) (S : Sto), Safe D S → Safe D (chk T ds S).1
  | [], _, h => h
  | d :: ds, S, h => by
    have := op_safe hT d.1 h
    unfold chk
    dsimp only
    split
    · exact chk_safe hT ds _ this
    · exact this

theorem bring_safe {T : Tbl} (hT : TSafe D T) (s : Src) (e : CE) (S : Sto) (h : Safe D S) : Safe D (bring T (.memo s e) e S) := by
  have key : ∀ r : Sto × Bool, Safe D r.1 → Safe D (if r.2 then commit (.memo s e) (ev T e r.1) else r.1) := fun r hr => by
    split
    · obtain ⟨h1, h2⟩ := ev_safe hT e r.1 hr
      simp only [commit]
      split
      · exact ⟨h1.get, h1.memo⟩
      · have := h1.put (c := .memo s e) (x := (ev T e r.1).2.1) (.inr h2)
        exact ⟨this.get, this.memo⟩
    · exact hr
  unfold bring
  cases hd : S.dd (.memo s e) with
  | none => exact key (S, true) h
  | some ds => exact key _ (chk_safe hT ds S h)

theorem subs_safe : ∀ e : CE, TSafe D (subs e)
  | .lit _, _, h | .get _, _, h => by cases h
  | .memo s e, p, h => by
    simp only [subs] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp h with rfl | h
      · exact fun S => bring_safe (subs_safe e) s e S
      · exact subs_safe e p h
  | .prop e, p, h | .nth e _, p, h | .un _ e, p, h => subs_safe e p h
  | .add a b, p, h | .cat a b, p, h | .eq a b, p, h => (List.mem_append.mp h).elim (subs_safe a p) (subs_safe b p)
  | .cond c a b, p, h => (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (subs_safe c p) (subs_safe a p)) (subs_safe b p)

/-- **The machine computes values that the source allows.** -/
theorem run_safe (e : CE) {S : Sto} (h : Safe D S) : Safe D (Pkg00Front22.run e S).1 ∧ Poss D e (Pkg00Front22.run e S).2.1.v := ev_safe (subs_safe e) e S h

theorem run_abs {env : Env} {a : List AV} (h : Knows D env a) (e : Exp) {S : Sto} (hS : Safe D S) (nm : String) :
    Safe D (newRec nm (e.close env) S).1 ∧ (e.abs a).Mem (newRec nm (e.close env) S).2.v.v :=
  ⟨(run_safe _ hS).1, abs_ok h e _ (run_safe _ hS).2⟩

/-! ## Scopes -/

theorem Knows.nil : Knows D [] [] := ⟨rfl, fun i e v h => by simp at h⟩

theorem Knows.snoc {env : Env} {a : List AV} (h : Knows D env a) {e : CE} {v : AV} (hv : ∀ x, Poss D e x → v.abs.Mem x)
    (hk : v.key = true → ∃ k, e = .lit (.num k)) (hh : isHtmlE e = false) : Knows D (env ++ [e]) (a ++ [v]) := by
  refine ⟨by simp [h.len], fun i e' v' h1 h2 => ?_⟩
  rw [List.getElem?_append] at h1 h2
  rw [h.len] at h1
  split at h1
  · rename_i hi
    rw [ite_eq_left hi] at h2
    exact h.abs i e' v' h1 h2
  · rename_i hi
    rw [ite_eq_right hi] at h2
    cases hj : i - a.length with
    | zero =>
      rw [hj] at h1 h2; simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2; exact ⟨hv, hk, hh⟩
    | succ n => rw [hj] at h1; simp at h1

/-- The props of a component. -/
def propAbs (a : List AV) (ps : List (Exp × Bool)) : List AV := ps.map fun p => ⟨p.1.abs a, false⟩

/-- The expression is not that of an `{@html}` tag. -/
def plainE : Exp → Bool
  | .un (.html _) _ => false
  | _ => true

theorem close_html {env : Env} {a : List AV} (h : Knows D env a) {e : Exp} (he : plainE e = true) : isHtmlE (e.close env) = false := by
  cases e with
  | var i =>
    simp only [Exp.close]
    cases hi : env[i]? with
    | none => rfl
    | some c =>
      have hl : i < a.length := by have := (List.getElem?_eq_some_iff.mp hi).1; have := h.len; omega
      exact (h.abs i c _ hi (List.getElem?_eq_getElem hl)).2.2
  | un f e => cases f <;> first | rfl | cases he
  | _ => rfl

theorem Knows.props {env : Env} {a : List AV} (h : Knows D env a) {ps : List (Exp × Bool)} (hp : ps.all (fun p => !p.2 || plainE p.1) = true) :
    Knows D (propEnv env ps) (propAbs a ps) := by
  refine ⟨by simp [propEnv, propAbs], fun i e v h1 h2 => ?_⟩
  simp only [propEnv, propAbs, List.getElem?_map, Option.map_eq_some_iff] at h1 h2
  obtain ⟨p, hi, rfl⟩ := h1
  obtain ⟨q, hq, rfl⟩ := h2
  rw [hi] at hq; cases hq
  refine ⟨fun x hx => abs_ok h p.1 x ?_, by simp, ?_⟩
  · split at hx <;> exact hx
  · split
    · rename_i hb
      have := List.all_eq_true.mp hp p (List.mem_of_getElem? hi)
      simp only [hb, Bool.not_true, Bool.false_or] at this
      exact close_html h this
    · rfl

/-- What is known of a signal that has no value before it is set. -/
def Abs.orNone (a : Abs) : Abs := (Abs.fin [.undef]).join a

theorem orNone_mem {a : Abs} {x : Val} (h : x = .undef ∨ a.Mem x) : a.orNone.Mem x := join_mem (h.imp (fun e => List.mem_singleton.mpr e) id)

/-- What is known after a statement of a script. A `$state` variable has the values of its initial value: nothing assigns to it
    while the server renders (sec-ssr-invalidation). -/
def bindAbs (a : List AV) : Stmt → List AV
  | .state e => a ++ [⟨(e.abs a).orNone, false⟩]
  | .derived e => a ++ [⟨(e.abs a).orNone, false⟩]
  | _ => a

/-- What is known after a script. -/
def scriptAbs (a : List AV) (ss : List Stmt) : List AV := ss.foldl bindAbs a

/-- The values of the `$state` variable number `n` that a script declares. -/
def scriptDecl : List AV → List Stmt → Nat → Option Abs
  | _, [], _ => none
  | a, .state e :: ss, n => if n = a.length then some (e.abs a) else scriptDecl (bindAbs a (.state e)) ss n
  | a, s :: ss, n => scriptDecl (bindAbs a s) ss n

/-- `D` has for the variables of the script of the instance at `L` the values that the source says. -/
def AgreeS (D : Src → Val → Prop) (L : Path) (a : List AV) (ss : List Stmt) : Prop :=
  ∀ n x, a.length ≤ n → (D (L, n) x ↔ x = .undef ∨ ∃ v, scriptDecl a ss n = some v ∧ v.Mem x)

theorem AgreeS.head {L : Path} {a : List AV} {e : Exp} {ss : List Stmt} (h : AgreeS D L a (.state e :: ss)) (x : Val) :
    D (L, a.length) x ↔ x = .undef ∨ (e.abs a).Mem x := by
  rw [h a.length x (Nat.le_refl _)]
  simp [scriptDecl]

theorem AgreeS.tail {L : Path} {a : List AV} {s : Stmt} {ss : List Stmt} (h : AgreeS D L a (s :: ss)) : AgreeS D L (bindAbs a s) ss := by
  intro n x hn
  have hl : a.length ≤ n := by cases s <;> simp [bindAbs] at hn <;> omega
  rw [h n x hl]
  cases s with
  | state e =>
    have : n ≠ a.length := by simp [bindAbs] at hn; omega
    simp only [scriptDecl, this, ite_false]
  | _ => rfl

theorem Knows.bind {L : Path} {env : Env} {a : List AV} (h : Knows D env a) {s : Stmt} {ss : List Stmt} (hs : AgreeS D L a (s :: ss)) :
    Knows D (s.bind L env) (bindAbs a s) := by
  cases s with
  | state e => exact h.snoc (fun x hx => orNone_mem ((hs.head x).mp (by rw [← h.len]; exact hx))) (by simp) rfl
  | derived e => exact h.snoc (fun x hx => orNone_mem (hx.imp id (abs_ok h e x))) (by simp) rfl
  | log l e => exact h
  | eff k l fn td => exact h

theorem Knows.script {L : Path} : ∀ {ss : List Stmt} {env : Env} {a : List AV}, Knows D env a → AgreeS D L a ss → Knows D (scriptEnv L env ss) (scriptAbs a ss)
  | [], _, _, h, _ => h
  | s :: _, env, _, h, hs => Knows.script (env := s.bind L env) (h.bind hs) hs.tail

theorem runFn_safe (t : Option Tag) : ∀ (as : List CAct) {S : Sto}, Safe D S → Safe D (runFn t false as S).S
  | [], _, h => h
  | .log l e :: as, S, h => runFn_safe t as (run_safe e h).1
  | .set s e :: as, S, h => by simp only [runFn]; exact runFn_safe t as h
  | .skip :: as, S, h => runFn_safe t as h

theorem runSc_safe {L : Path} : ∀ {ss : List Stmt} {j : Nat} {env : Env} {a : List AV} {S : Sto}, Knows D env a → AgreeS D L a ss → Safe D S →
    Safe D (runSc L j env ss S).S
  | [], _, _, _, _, _, _, hS => hS
  | s :: ss, j, env, a, S, h, hs, hS => by
    have hn := h.bind hs
    have he := hs.tail
    cases s with
    | state e =>
      obtain ⟨h1, h2⟩ := run_abs h e hS ""
      exact runSc_safe (env := Stmt.bind L env _) hn he (h1.put (c := .get (L, env.length)) (by
        simp only [Poss]; rw [h.len]; exact (hs.head _).mpr (.inr h2)))
    | derived e => exact runSc_safe (env := Stmt.bind L env _) hn he hS
    | log l e => exact runSc_safe (env := Stmt.bind L env _) hn he (run_safe _ hS).1
    | eff k l fn td =>
      cases k with
      | pre => exact runSc_safe (env := Stmt.bind L env _) hn he (runFn_safe _ _ hS)
      | _ => exact runSc_safe (env := Stmt.bind L env _) hn he hS

/-- What is known of the item variable of an `{#each}` block. -/
def itemAbs (keyed : Bool) (e : Exp) (a : List AV) : AV :=
  if keyed then ⟨(e.abs a).items, true⟩ else ⟨(e.abs a).items.orNone, false⟩

theorem items_mem {a : Abs} {x : Val} (h : a.Mem x) {n : Nat} (hn : n ∈ x.items) : a.items.Mem (.num n) := by
  cases a with
  | any => exact rfl
  | clean => exact rfl
  | fin vs => exact fins_mem (List.mem_flatMap.mpr ⟨x, h, List.mem_map.mpr ⟨n, hn, rfl⟩⟩)

theorem Knows.item {env : Env} {a : List AV} (h : Knows D env a) (keyed : Bool) (e : Exp) (L : Path) {x : Val} (hx : Poss D (e.close env) x) {k : Nat}
    (hk : k ∈ keysOf keyed x) : Knows D (env ++ [itemOf L keyed (e.close env) k]) (a ++ [itemAbs keyed e a]) := by
  cases keyed with
  | true =>
    refine h.snoc (fun y hy => ?_) (fun _ => ⟨k, rfl⟩) rfl
    have : y = .num k := hy
    subst this
    refine items_mem (abs_ok h e x hx) ?_
    simp only [keysOf, ite_true, List.mem_eraseDups] at hk
    exact hk
  | false =>
    refine h.snoc (fun y hy => orNone_mem ?_) (by simp [itemAbs]) rfl
    rcases hy with rfl | ⟨z, hz, rfl⟩
    · exact .inl rfl
    · unfold Val.nth
      split
      · rename_i n hn; exact .inr (items_mem (abs_ok h e z hz) (List.mem_of_getElem? hn))
      · exact .inl rfl

theorem putVar_safe {keyed : Bool} {body : List Tm} {L : Path} {e : CE} {k : Nat} {x : V} (hx : Poss D e x.v) {S : Sto} (hS : Safe D S) :
    Safe D (putVar ((Blk.each keyed body).var L e k) x k S).1 := by
  cases keyed with
  | true => exact hS
  | false => exact hS.put (.inr ⟨_, hx, rfl⟩)

/-! ## The `$state` variables of a component -/

mutual
/-- The values that the `$state` variable number `n` of the instance at the place `r` in a template node has on the server: those of its
    initial value in the scope of its declaration. The places are those of the machine. -/
def declT (a : List AV) : Tm → Path → Nat → Option Abs
  | .el _ _ _ kids, i :: r, n => declL a kids i r n
  | .ifb _ x y, b :: i :: r, n => if b = 0 then declL a x i r n else declL a y i r n
  | .each keyed e body, _ :: i :: r, n => declL (a ++ [itemAbs keyed e a]) body i r n
  | .comp ps ss _, [], n => scriptDecl (propAbs a ps) ss n
  | .comp ps ss body, i :: r, n => declL (scriptAbs (propAbs a ps) ss) body i r n
  | _, _, _ => none

/-- `declT` of the node number `i` of a fragment. -/
def declL (a : List AV) : List Tm → Nat → Path → Nat → Option Abs
  | [], _, _, _ => none
  | t :: _, 0, r, n => declT a t r n
  | _ :: ts, i + 1, r, n => declL a ts i r n
end

/-- `D` has for the `$state` variables in the node at `L` the values that the source says. -/
def Agree (D : Src → Val → Prop) (L : Path) (a : List AV) (t : Tm) : Prop :=
  ∀ r n x, D (L ++ r, n) x ↔ x = .undef ∨ ∃ v, declT a t r n = some v ∧ v.Mem x

/-- `Agree` for the fragment at `L` whose first node has the number `i`. -/
def AgreeL (D : Src → Val → Prop) (L : Path) (i : Nat) (a : List AV) (ts : List Tm) : Prop :=
  ∀ j r n x, D (L ++ (i + j) :: r, n) x ↔ x = .undef ∨ ∃ v, declL a ts j r n = some v ∧ v.Mem x

theorem AgreeL.head {L : Path} {i : Nat} {a : List AV} {t : Tm} {ts : List Tm} (h : AgreeL D L i a (t :: ts)) : Agree D (L ++ [i]) a t := by
  intro r n x
  have := h 0 r n x
  simpa [declL] using this

theorem AgreeL.tail {L : Path} {i : Nat} {a : List AV} {t : Tm} {ts : List Tm} (h : AgreeL D L i a (t :: ts)) : AgreeL D L (i + 1) a ts := by
  intro j r n x
  have := h (j + 1) r n x
  rw [show i + (j + 1) = i + 1 + j by omega] at this
  simpa only [declL] using this

theorem Agree.el {L : Path} {a : List AV} {tag : TagName} {as : List (String × Exp)} {cl : List (Hnd (List Act))} {kids : List Tm}
    (h : Agree D L a (.el tag as cl kids)) : AgreeL D L 0 a kids := by
  intro j r n x
  rw [Nat.zero_add, h (j :: r) n x]; simp only [declT]

theorem Agree.ifT {L : Path} {a : List AV} {c : Exp} {u w : List Tm} (h : Agree D L a (.ifb c u w)) : AgreeL D (L ++ [0]) 0 a u := by
  intro j r n x
  have := h (0 :: j :: r) n x
  simpa [declT] using this

theorem Agree.ifF {L : Path} {a : List AV} {c : Exp} {u w : List Tm} (h : Agree D L a (.ifb c u w)) : AgreeL D (L ++ [1]) 0 a w := by
  intro j r n x
  have := h (1 :: j :: r) n x
  simpa [declT] using this

theorem Agree.each {L : Path} {a : List AV} {keyed : Bool} {e : Exp} {body : List Tm} (h : Agree D L a (.each keyed e body)) (k : Nat) :
    AgreeL D (L ++ [k]) 0 (a ++ [itemAbs keyed e a]) body := by
  intro j r n x
  have := h (k :: j :: r) n x
  simpa [declT] using this

theorem Agree.script {L : Path} {a : List AV} {ps : List (Exp × Bool)} {ss : List Stmt} {body : List Tm} (h : Agree D L a (.comp ps ss body)) :
    AgreeS D L (propAbs a ps) ss := by
  intro n x _
  have := h [] n x
  simpa [declT] using this

theorem Agree.body {L : Path} {a : List AV} {ps : List (Exp × Bool)} {ss : List Stmt} {body : List Tm} (h : Agree D L a (.comp ps ss body)) :
    AgreeL D L 0 (scriptAbs (propAbs a ps) ss) body := by
  intro j r n x
  rw [Nat.zero_add, h (j :: r) n x]; simp only [declT]

/-- **The values of the `$state` variables of a component** while the server renders it. -/
def Decl (t : Tm) (s : Src) (x : Val) : Prop := x = .undef ∨ ∃ v, declT [] t s.1 s.2 = some v ∧ v.Mem x

theorem agree_decl (t : Tm) : Agree (Decl t) [] [] t := fun _ _ _ => Iff.rfl

theorem safe_decl (t : Tm) : Safe (Decl t) .empty := safe_empty fun _ => .inl rfl

end SvelteSSR.Pkg00Front28
