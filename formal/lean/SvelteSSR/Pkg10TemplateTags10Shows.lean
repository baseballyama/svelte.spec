/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: what an instance shows.

  * `getter_read`, `script_read`: what the code of a raw snippet reads;
  * `RawS`: a rendered raw snippet belongs to its render tag: it was made for the arguments of the tag, its
    element is the first node of its HTML with the changes of `setup` and of its effects, and its effects are in
    the state `C`;
  * `ShL O P σ Q env ns xs`: `xs` is an instance of the nodes `ns` in the scope `env` that shows the values `σ`,
    and its rendered raw snippets satisfy `Q`;
  * `mount_shows`, `update_shows`, `effects_shows`, `reach_shows`: every reachable instance shows the present
    values, and every effect that a `setup` created ran last with them;
  * `Frag`: a fragment in an instance, at any depth.

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg10TemplateTags10Life

namespace SvelteSSR.Pkg10TemplateTags10

open SvelteRender (R Err)
open SvelteRender.Pkg10TemplateTags06 (Rd Sg Res Bnd Env Ops bndVal envLook eval Param paramScope itemEnvs lift
  lift_ok eval_same Agree agree_items)
open SvelteStatic.Pkg00Front09 (rawInsert trim SingleElement raw_new)

set_option autoImplicit false

variable {V : Type} {O : Ops V} {P : Prog V}

/-! ## Getters -/

theorem gname_inj {i j : Nat} (h : gname i = gname j) : i = j := by
  have h1 := congrArg (fun s : String => s.toList.length) h
  simpa [gname] using h1

theorem look_getter (σ : List V) (tag root : Env V) : ∀ (args : List (Rd V V)) (k i : Nat) (a : Rd V V),
    args[i]? = some a → envLook O σ (getterBinds tag k args ++ root) (gname (k + i)) = eval O σ tag a
  | [], _, _, _, h => by simp at h
  | b :: as, k, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [getterBinds, envLook, bndVal, eval]
  | b :: as, k, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    have hne : gname k ≠ gname (k + (i + 1)) := fun he => by have := gname_inj he; omega
    simp only [getterBinds, List.cons_append, envLook, hne, ite_false]
    rw [show k + (i + 1) = k + 1 + i by omega]
    exact look_getter σ tag root as (k + 1) i a h

/-- A getter, whenever it is called: `σ` are the values that the state cells have then. The call reads the
    signals that the argument reads, and yields what the argument evaluates to in the scope of the render tag. -/
theorem getter_read (σ : List V) (tag root : Env V) {args : List (Rd V V)} {i : Nat} {a g : Rd V V}
    (ha : args[i]? = some a) (hg : (getters args.length)[i]? = some g) :
    eval O σ (getterScope tag args root) g = eval O σ tag a := by
  have hi : i < args.length := (List.getElem?_eq_some_iff.mp ha).1
  simp only [getters, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hg
  subst hg
  have h := look_getter (O := O) σ tag root args 0 i a ha
  rw [Nat.zero_add] at h
  simp only [eval, getterScope, Rd.run]
  rw [h]
  simp only [eval]
  obtain ⟨t, v | v⟩ := Rd.run (envLook O σ tag) a <;> simp

theorem getters_length (n : Nat) : (getters (V := V) n).length = n := by simp [getters]

theorem look_script (σ : List V) (tag root : Env V) {x : String} (hx : ∀ i, x ≠ gname i) :
    ∀ (args : List (Rd V V)) (k : Nat), envLook O σ (getterBinds tag k args ++ root) x = envLook O σ root x
  | [], _ => rfl
  | a :: as, k => by
    simp only [getterBinds, List.cons_append, envLook, Ne.symm (hx k), ite_false]
    exact look_script σ tag root hx as (k + 1)

/-- Every other name that the code of a raw snippet reads is that of the instance script. -/
theorem script_read (σ : List V) (tag root : Env V) (args : List (Rd V V)) {x : String}
    (hx : x.toList.head? ≠ some '#') :
    envLook O σ (getterScope tag args root) x = envLook O σ root x :=
  look_script σ tag root (fun i h => hx (by subst h; simp [gname, List.replicate_succ])) args 0

/-! ## A rendered raw snippet of a render tag -/

/-- `f` is a change of the element that `setup` made, or that a run of one of its effects made. -/
def Edit (O : Ops V) (b : Born V) (f : Hn → Hn) : Prop :=
  ∃ su, b.su = some su ∧ (f = su.edit ∨ ∃ e ∈ su.effs, ∃ σ o, (eval O σ b.env e).2 = .ok o ∧ f = o.edit)

/-- The state of an effect that `setup` created. -/
abbrev EffS (V : Type) := Rd V (Op V) × Option (List (Sg V) × Op V)

/-- `r` is a rendering of the raw snippet `fn` for the arguments `args` of a render tag with the anchor `a` in the
    scope `tag`: it was made by RenderRawSnippet at some time (`Made`); its element is the first node of its
    HTML, or the adopted one, with the changes that `setup` and its effects made; its effects are those that
    `setup` created, each in the state `C`. -/
structure RawS (O : Ops V) (P : Prog V) (C : Env V → EffS V → Prop) (tag : Env V) (a : Nat)
    (args : List (Rd V V)) (fn : RawFn V) (r : RawIn V) : Prop where
  made : ∃ σ srv r0, Made O P σ tag a args fn srv r0 ∧ r0.b = r.b
  node : ∃ l : List (Hn → Hn), r.node = r.b.first.map (fun x => l.foldl (fun y f => f y) x) ∧ ∀ f ∈ l, Edit O r.b f
  effs : r.effs.map (·.1) = (match r.b.su with | some su => su.effs | none => [])
  state : ∀ e ∈ r.effs, C r.b.env e

/-- The effect has not run yet, or it has the reads and the result of some run. -/
def Was (O : Ops V) (env : Env V) (e : EffS V) : Prop :=
  e.2 = none ∨ ∃ σ o, e.2 = some ((eval O σ env e.1).1, o) ∧ (eval O σ env e.1).2 = .ok o
/-- The effect ran last with the values `σ` of the state cells, or its result would be the same with them. -/
def Is (O : Ops V) (σ : List V) (env : Env V) (e : EffS V) : Prop :=
  ∃ o, e.2 = some ((eval O σ env e.1).1, o) ∧ (eval O σ env e.1).2 = .ok o

theorem Made.raws {σ : List V} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V}
    {srv : Option (Nat × List Hn)} {r : RawIn V} (h : Made O P σ tag a args fn srv r) :
    RawS O P (Was O) tag a args fn r := by
  obtain ⟨obj, _, _, h3⟩ := h.obj
  cases hs : obj.setup with
  | none =>
    simp only [hs] at h3
    obtain ⟨h4, h5, h6⟩ := h3
    exact ⟨⟨σ, srv, r, h, rfl⟩, ⟨[], by simp [h5], by simp⟩, by simp [h4, h6], by simp [h6]⟩
  | some f =>
    simp only [hs] at h3
    obtain ⟨su, h4, _, h5, h6⟩ := h3
    refine ⟨⟨σ, srv, r, h, rfl⟩, ⟨[su.edit], by simp [h5], ?_⟩, by simp [h4, h6, Function.comp_def], ?_⟩
    · intro f hf; rw [List.mem_singleton.mp hf]; exact ⟨su, h4, .inl rfl⟩
    · intro e he
      rw [h6] at he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
      exact .inl rfl

/-! ## What an instance shows -/

mutual
/-- `x` is an instance of the node in the scope `env` that shows the values `σ` of the state cells; its rendered
    raw snippets satisfy `Q` for their render tags. -/
inductive ShN (O : Ops V) (P : Prog V) (σ : List V)
    (Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop) : Env V → Nd V → In V → Prop
  | text {env : Env V} {e : Rd V V} {id : Nat} {v : V} : (eval O σ env e).2 = .ok v →
      ShN O P σ Q env (.text e) (.text id (O.text v))
  | el {env : Env V} {tag : String} {acts : List (String × Rd V V)} {kids : List (Nd V)} {id : Nat}
      {ks : List (In V)} : ShL O P σ Q env kids ks → ShN O P σ Q env (.el tag acts kids) (.el id tag env acts ks)
  | ifb {env : Env V} {t : Rd V V} {c a : List (Nd V)} {v : V} {ks : List (In V)} :
      (eval O σ env t).2 = .ok v → ShL O P σ Q env (if O.truthy v then c else a) ks →
      ShN O P σ Q env (.ifb t c a) (.blk (if O.truthy v then 1 else 0) [.fr env ks])
  | each {env : Env V} {coll : Rd V V} {ctx : String} {idx : Option String} {body : List (Nd V)} {v : V}
      {ks : List (In V)} : (eval O σ env coll).2 = .ok v →
      ShFs O P σ Q (itemEnvs O env coll ctx idx (O.list v).length) body ks →
      ShN O P σ Q env (.each coll ctx idx body) (.blk 0 ks)
  | empty {env : Env V} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {a : Nat} :
      target O σ P env callee opt = .ok none → ShN O P σ Q env (.render callee opt args) (.tag a 0 [])
  | block {env : Env V} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {a i : Nat}
      {ps : List (Param V)} {body : List (Nd V)} {ks : List (In V)} :
      target O σ P env callee opt = .ok (some (i, .block ps body)) →
      ShL O P σ Q (paramScope O env ps args P.root) body ks →
      ShN O P σ Q env (.render callee opt args) (.tag a (i + 1) [.fr (paramScope O env ps args P.root) ks])
  | raw {env : Env V} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {a i : Nat} {fn : RawFn V}
      {r : RawIn V} : target O σ P env callee opt = .ok (some (i, .raw fn)) → Q env a args fn r →
      ShN O P σ Q env (.render callee opt args) (.tag a (i + 1) [.raw r])
/-- `ShN` for the nodes of a fragment in its scope. -/
inductive ShL (O : Ops V) (P : Prog V) (σ : List V)
    (Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop) : Env V → List (Nd V) → List (In V) → Prop
  | nil {env : Env V} : ShL O P σ Q env [] []
  | cons {env : Env V} {nd : Nd V} {ns : List (Nd V)} {x : In V} {xs : List (In V)} :
      ShN O P σ Q env nd x → ShL O P σ Q env ns xs → ShL O P σ Q env (nd :: ns) (x :: xs)
/-- One instance of the fragment in each of the scopes. -/
inductive ShFs (O : Ops V) (P : Prog V) (σ : List V)
    (Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop) : List (Env V) → List (Nd V) → List (In V) → Prop
  | nil {ns : List (Nd V)} : ShFs O P σ Q [] ns []
  | cons {e : Env V} {es : List (Env V)} {ns : List (Nd V)} {ks xs : List (In V)} :
      ShL O P σ Q e ns ks → ShFs O P σ Q es ns xs → ShFs O P σ Q (e :: es) ns (.fr e ks :: xs)
end

theorem target_some {σ : List V} {env : Env V} {callee : Rd V V} {opt : Bool} {i : Nat} {s : Def V (Nd V)}
    (h : target O σ P env callee opt = .ok (some (i, s))) :
    P.defs[i]? = some s ∧ ∃ v, (eval O σ env callee).2 = .ok v ∧ O.snip? v = some i := by
  unfold target at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · rename_i n hn
      split at h
      · rename_i d hd; cases h; exact ⟨hd, v, hv, hn⟩
      · cases h
    · split at h <;> cases h

theorem target_of {σ : List V} {env : Env V} {callee : Rd V V} (opt : Bool) {i : Nat} {s : Def V (Nd V)} {v : V}
    (h1 : (eval O σ env callee).2 = .ok v) (h2 : O.snip? v = some i) (h3 : P.defs[i]? = some s) :
    target O σ P env callee opt = .ok (some (i, s)) := by
  unfold target; rw [h1]; simp [h2, h3]

theorem mount_shows (σ : List V) {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop}
    (hQ : ∀ tag a args fn srv r, Made O P σ tag a args fn srv r → Q tag a args fn r) (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (ds : Option (List Sv)) (st st' : St V) (xs : List (In V)),
      mL O σ P n env ns ds st = .ok (xs, st') → ShL O P σ Q env ns xs) ∧
    (∀ (env : Env V) (nd : Nd V) (d : Option Sv) (st st' : St V) (x : In V),
      mN O σ P n env nd d st = .ok (x, st') → ShN O P σ Q env nd x) ∧
    (∀ (env : Env V) (a i : Nat) (s : Def V (Nd V)) (callee : Rd V V) (opt : Bool) (args : List (Rd V V))
      (ds : Option (List Sv)) (st st' : St V) (xs : List (In V)),
      target O σ P env callee opt = .ok (some (i, s)) → mT O σ P n env a s args ds st = .ok (xs, st') →
      ShN O P σ Q env (.render callee opt args) (.tag a (i + 1) xs)) ∧
    (∀ (es : List (Env V)) (ns : List (Nd V)) (ds : Option (List Sv)) (st st' : St V) (xs : List (In V)),
      mFs O σ P n es ns ds st = .ok (xs, st') → ShFs O P σ Q es ns xs) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [mL, mN, mT, mFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns ds st st' xs h => ?_, fun env nd d st st' x h => ?_,
      fun env a i s callee opt args ds st st' xs ht h => ?_, fun es ns ds st st' xs h => ?_⟩
    · cases ns with
      | nil =>
        simp only [mL] at h
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact .nil
      | cons nd ns =>
        simp only [mL] at h
        obtain ⟨⟨d, ds'⟩, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨x, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .cons (i2 _ _ _ _ _ _ h1) (i1 _ _ _ _ _ _ h2)
    · cases nd with
      | text e =>
        simp only [mN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨id, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .text (lift_ok h0)
      | el tag acts kids =>
        simp only [mN] at h
        obtain ⟨⟨id, ds, st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .el (i1 _ _ _ _ _ _ h2)
      | ifb t c a =>
        simp only [mN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨ds, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .ifb (lift_ok h0) (i1 _ _ _ _ _ _ h2)
      | each coll ctx idx body =>
        simp only [mN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨ds, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .each (lift_ok h0) (i4 _ _ _ _ _ _ h2)
      | render callee opt args =>
        simp only [mN] at h
        obtain ⟨ds, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨r, h0, h⟩ := SvelteRender.E.bind_ok h
        cases r with
        | none =>
          obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h; exact .empty h0
        | some r =>
          obtain ⟨i, s⟩ := r
          obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          exact i3 _ _ _ _ _ _ _ _ _ _ _ h0 h2
    · cases s with
      | block ps body =>
        simp only [mT] at h
        obtain ⟨⟨ks, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .block ht (i1 _ _ _ _ _ _ h2)
      | raw fn =>
        simp only [mT] at h
        obtain ⟨srv, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨r, st2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .raw ht (hQ _ _ _ _ _ _ (rawNew_ok h2).1)
    · cases es with
      | nil =>
        simp only [mFs] at h
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h; exact .nil
      | cons e es =>
        simp only [mFs] at h
        obtain ⟨⟨d, ds'⟩, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨g, h1, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .cons (i1 _ _ _ _ _ _ h2) (i4 _ _ _ _ _ _ h3)

theorem bit_inj {b c : Bool} (h : (if b then 1 else 0) = (if c then 1 else 0 : Nat)) : b = c := by
  cases b <;> cases c <;> simp at h ⊢

theorem pL_one [DecidableEq V] {σ : List V} {e : Env V} {ks xs' : List (In V)} {l : List (Ev V)}
    (h : pL O σ [.fr e ks] = .ok (xs', l)) : ∃ ks' l', pL O σ ks = .ok (ks', l') ∧ xs' = [.fr e ks'] := by
  simp only [pL, pN] at h
  obtain ⟨⟨x1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨⟨ks1, l2⟩, h2, h1⟩ := SvelteRender.E.bind_ok h1
  cases SvelteRender.E.pure_ok h1
  cases SvelteRender.E.pure_ok h
  exact ⟨_, _, h2, rfl⟩
theorem pL_raw [DecidableEq V] {σ : List V} {r : RawIn V} {xs' : List (In V)} {l : List (Ev V)}
    (h : pL O σ [.raw r] = .ok (xs', l)) : ∃ es node l', runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (es, node, l') ∧
      xs' = [.raw ⟨r.b, node, es⟩] := by
  simp only [pL, pN] at h
  obtain ⟨⟨x1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
  obtain ⟨⟨es, node, l2⟩, h2, h1⟩ := SvelteRender.E.bind_ok h1
  cases SvelteRender.E.pure_ok h1
  cases SvelteRender.E.pure_ok h
  exact ⟨_, _, _, h2, rfl⟩
theorem pN_fr [DecidableEq V] {σ : List V} {e : Env V} {ks : List (In V)} {x' : In V} {l : List (Ev V)}
    (h : pN O σ (.fr e ks) = .ok (x', l)) : ∃ ks', pL O σ ks = .ok (ks', l) ∧ x' = .fr e ks' := by
  simp only [pN] at h
  obtain ⟨⟨ks1, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
  cases SvelteRender.E.pure_ok h
  exact ⟨_, h2, rfl⟩

/-- The block effects of a flush: whatever values the instance showed, it shows the present ones, and the
    rendered raw snippets that are kept satisfy what they satisfied. -/
theorem update_shows (σ0 σ : List V) {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop}
    (hQ : ∀ tag a args fn srv r, Made O P σ tag a args fn srv r → Q tag a args fn r) (n : Nat) :
    (∀ (env : Env V) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V), ShL O P σ0 Q env ns xs →
      uL O σ P n env ns xs st = .ok (xs', st') → ShL O P σ Q env ns xs') ∧
    (∀ (env : Env V) (nd : Nd V) (x x' : In V) (st st' : St V), ShN O P σ0 Q env nd x →
      uN O σ P n env nd x st = .ok (x', st') → ShN O P σ Q env nd x') ∧
    (∀ (env : Env V) (ns : List (Nd V)) (ks xs' : List (In V)) (st st' : St V), ShL O P σ0 Q env ns ks →
      uB O σ P n ns [.fr env ks] st = .ok (xs', st') → ∃ ks', xs' = [.fr env ks'] ∧ ShL O P σ Q env ns ks') ∧
    (∀ (es0 es : List (Env V)) (ns : List (Nd V)) (xs xs' : List (In V)) (st st' : St V),
      ShFs O P σ0 Q es0 ns xs → Agree es es0 →
      uFs O σ P n es ns xs st = .ok (xs', st') → ShFs O P σ Q es ns xs') := by
  have m := fun n => mount_shows (O := O) (P := P) σ hQ n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> simp only [uL, uN, uB, uFs] at h <;> cases h
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun env ns xs xs' st st' hs h => ?_, fun env nd x x' st st' hs h => ?_,
      fun env ns ks xs' st st' hs h => ?_, fun es0 es ns xs xs' st st' hs ha h => ?_⟩
    · cases hs with
      | nil => simp only [uL] at h; cases h; exact .nil
      | cons h1 h2 =>
        simp only [uL] at h
        obtain ⟨⟨x, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨xs1, st2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .cons (i2 _ _ _ _ _ _ h1 h3) (i1 _ _ _ _ _ _ h2 h4)
    · -- a render tag that shows `ks` under `key`
      have tagCase : ∀ {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {a key : Nat} {ks : List (In V)},
          x = .tag a key ks → nd = .render callee opt args →
          (∀ i s ks' st1, target O σ P env callee opt = .ok (some (i, s)) → key = i + 1 →
            (match s with
              | .block _ body => uB O σ P n body ks st = .ok (ks', st1)
              | .raw _ => ks' = ks) → ShN O P σ Q env (.render callee opt args) (.tag a (i + 1) ks')) →
          ShN O P σ Q env nd x' := by
        intro callee opt args a key ks hx hnd hk
        subst hx; subst hnd
        simp only [uN] at h
        obtain ⟨r, h0, h⟩ := SvelteRender.E.bind_ok h
        cases r with
        | none => cases SvelteRender.E.pure_ok h; exact .empty h0
        | some r =>
          obtain ⟨i, s⟩ := r
          simp only at h
          split at h
          · rename_i he
            cases s with
            | block ps body =>
              obtain ⟨⟨ks', st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
              cases SvelteRender.E.pure_ok h
              subst he
              exact hk _ _ _ st1 h0 rfl h1
            | raw fn =>
              cases SvelteRender.E.pure_ok h; subst he
              exact hk _ _ _ st h0 rfl rfl
          · obtain ⟨⟨ks', st1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
            cases SvelteRender.E.pure_ok h
            exact (m n).2.2.1 _ _ _ _ _ _ _ _ _ _ _ h0 h1
      cases hs with
      | text h1 =>
        simp only [uN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .text (lift_ok h0)
      | el h1 =>
        simp only [uN] at h
        obtain ⟨⟨ks, st1⟩, h2, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .el (i1 _ _ _ _ _ _ h1 h2)
      | @ifb _ _ _ _ v0 ks0 h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        have h0 := lift_ok h0
        by_cases hk : (if O.truthy v0 then 1 else 0) = (if O.truthy v then 1 else 0 : Nat)
        · rw [ite_eq_left hk] at h
          obtain ⟨⟨ks, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          rw [bit_inj hk] at h2 ⊢
          obtain ⟨ks', rfl, h4⟩ := i3 _ _ _ _ _ _ h2 h3
          exact .ifb h0 h4
        · rw [ite_eq_right hk] at h
          obtain ⟨⟨ks, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          exact .ifb h0 ((m n).1 _ _ _ _ _ _ h3)
      | each h1 h2 =>
        simp only [uN] at h
        obtain ⟨v, h0, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ks, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        exact .each (lift_ok h0) (i4 _ _ _ _ _ _ _ h2 (agree_items _ _) h3)
      | empty h1 => exact tagCase rfl rfl fun i s ks' st1 _ he _ => by omega
      | block h1 h2 =>
        refine tagCase rfl rfl fun i s ks' st1 ht he h3 => ?_
        cases Nat.succ.inj he
        have := (target_some h1).1.symm.trans (target_some ht).1
        cases this
        obtain ⟨ks1, rfl, h4⟩ := i3 _ _ _ _ _ _ h2 h3
        exact .block ht h4
      | raw h1 h2 =>
        refine tagCase rfl rfl fun i s ks' st1 ht he h3 => ?_
        cases Nat.succ.inj he
        have := (target_some h1).1.symm.trans (target_some ht).1
        cases this
        cases h3
        exact .raw ht h2
    · obtain ⟨env', ks0, he, ks', h1, rfl⟩ := uB_ok h
      cases he
      exact ⟨ks', rfl, i1 _ _ _ _ _ _ hs h1⟩
    · cases es with
      | nil => simp only [uFs] at h; cases h; exact .nil
      | cons e es =>
        cases hs with
        | nil => simp only [uFs] at h; exact (m n).2.2.2 _ _ _ _ _ _ h
        | cons h1 h2 =>
          simp only [uFs] at h
          obtain ⟨⟨ks, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
          obtain ⟨⟨xs1, st2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
          cases SvelteRender.E.pure_ok h
          obtain ⟨rfl, ha⟩ := ha
          exact .cons (i1 _ _ _ _ _ _ h1 h3) (i4 _ _ _ _ _ _ _ h2 ha h4)

/-! ## The user effects -/

section
variable [DecidableEq V]

theorem runEff_is {σ : List V} {id k : Nat} {b : Born V} {node node' : Option Hn} {e e' : EffS V}
    {l : List (Ev V)} (hw : Was O b.env e) (h : runEff O σ id k b.env node e = .ok (e', node', l)) :
    e'.1 = e.1 ∧ Is O σ b.env e' ∧ (node' = node ∨ ∃ o, (eval O σ b.env e.1).2 = .ok o ∧ node' = node.map o.edit) := by
  obtain ⟨e, s⟩ := e
  cases s with
  | none =>
    simp only [runEff] at h
    obtain ⟨o, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact ⟨rfl, ⟨o, rfl, lift_ok h1⟩, .inr ⟨o, lift_ok h1, rfl⟩⟩
  | some s =>
    obtain ⟨t, w⟩ := s
    simp only [runEff] at h
    split at h
    · rename_i ht
      cases h
      rcases hw with hw | ⟨σ1, o, h1, h2⟩
      · cases hw
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨h3, rfl⟩ := h1
        have h4 := eval_same (ht.trans h3)
        exact ⟨rfl, ⟨w, by simp only [ht], by simp only at h2 ⊢; rw [h4]; exact h2⟩, .inl rfl⟩
    · obtain ⟨o, h1, h⟩ := SvelteRender.E.bind_ok h
      cases SvelteRender.E.pure_ok h
      exact ⟨rfl, ⟨o, rfl, lift_ok h1⟩, .inr ⟨o, lift_ok h1, rfl⟩⟩

/-- The user effects of a rendered raw snippet: the same effects, each up to date, and the element with some
    further changes that these effects made. -/
theorem runEffs_is {σ : List V} {id : Nat} {b : Born V} : ∀ {es es' : List (EffS V)} {k : Nat}
    {node node' : Option Hn} {l : List (Ev V)}, (∀ e ∈ es, Was O b.env e) →
    runEffs O σ id b.env k node es = .ok (es', node', l) →
    es'.map (·.1) = es.map (·.1) ∧ (∀ e ∈ es', Is O σ b.env e) ∧
      ∃ fs : List (Hn → Hn), node' = node.map (fun x => fs.foldl (fun y f => f y) x) ∧
        ∀ f ∈ fs, ∃ e ∈ es.map (·.1), ∃ σ o, (eval O σ b.env e).2 = .ok o ∧ f = o.edit
  | [], _, _, _, _, _, _, h => by
    simp only [runEffs] at h; cases h
    exact ⟨rfl, by simp, [], by simp, by simp⟩
  | e :: es, _, k, node, _, _, hw, h => by
    simp only [runEffs] at h
    obtain ⟨⟨e1, node1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨es1, node2, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨a1, a2, a3⟩ := runEff_is (hw e (.head _)) h1
    obtain ⟨b1, b2, fs, b3, b4⟩ := runEffs_is (fun e he => hw e (.tail _ he)) h2
    refine ⟨by simp [a1, b1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact a2
      · exact b2 x hx
    · have b4' : ∀ f ∈ fs, ∃ e' ∈ (e :: es).map (·.1), ∃ σ o, (eval O σ b.env e').2 = .ok o ∧ f = o.edit :=
        fun f hf => by obtain ⟨e', he, r⟩ := b4 f hf; exact ⟨e', List.mem_cons_of_mem _ he, r⟩
      rcases a3 with rfl | ⟨o, ho, rfl⟩
      · exact ⟨fs, b3, b4'⟩
      · refine ⟨o.edit :: fs, by rw [b3]; cases node <;> simp, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨e.1, List.mem_cons_self .., σ, o, ho, rfl⟩
        · exact b4' f hf

theorem RawS.effects {σ : List V} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V} {r : RawIn V}
    (h : RawS O P (Was O) tag a args fn r) {es : List (EffS V)} {node : Option Hn} {l : List (Ev V)}
    (hr : runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (es, node, l)) :
    RawS O P (Is O σ) tag a args fn ⟨r.b, node, es⟩ := by
  obtain ⟨fs, h1, h2⟩ := h.node
  obtain ⟨a1, a2, gs, a3, a4⟩ := runEffs_is h.state hr
  refine ⟨h.made, ⟨fs ++ gs, ?_, ?_⟩, a1.trans h.effs, a2⟩
  · simp only [a3, h1]; cases r.b.first <;> simp
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h2 f hf
    · obtain ⟨e, he, σ1, o, h3, h4⟩ := a4 f hf
      rw [h.effs] at he
      cases hs : r.b.su with
      | none => simp [hs] at he
      | some su =>
        simp only [hs] at he
        exact ⟨su, hs, .inr ⟨e, he, σ1, o, h3, h4⟩⟩

/-- What satisfied `Q` satisfies `Q'` after its effects have run. -/
def AfterEffects (O : Ops V) (σ : List V) (Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop) : Prop :=
  ∀ tag a args fn r es node l, Q tag a args fn r →
    runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (es, node, l) → Q' tag a args fn ⟨r.b, node, es⟩

mutual
theorem ShN.eff {σ : List V} {Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} (hq : AfterEffects O σ Q Q') : ∀ {env : Env V} {nd : Nd V} {x x' : In V} {l : List (Ev V)},
    ShN O P σ Q env nd x → pN O σ x = .ok (x', l) → ShN O P σ Q' env nd x'
  | _, _, _, _, _, .text h1, h => by simp only [pN] at h; cases h; exact .text h1
  | _, _, _, _, _, .el h1, h => by
    simp only [pN] at h
    obtain ⟨⟨ks, l'⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact .el (h1.eff hq h2)
  | _, _, _, _, _, .ifb h1 h2, h => by
    simp only [pN] at h
    obtain ⟨⟨ks, l'⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨ks', l1, h4, rfl⟩ := pL_one h3
    exact .ifb h1 (h2.eff hq h4)
  | _, _, _, _, _, .each h1 h2, h => by
    simp only [pN] at h
    obtain ⟨⟨ks, l'⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact .each h1 (h2.eff hq h3)
  | _, _, _, _, _, .empty h1, h => by
    simp only [pN, pL] at h
    cases h; exact .empty h1
  | _, _, _, _, _, .block h1 h2, h => by
    simp only [pN] at h
    obtain ⟨⟨ks, l'⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨ks', l1, h4, rfl⟩ := pL_one h3
    exact .block h1 (h2.eff hq h4)
  | _, _, _, _, _, .raw h1 h2, h => by
    simp only [pN] at h
    obtain ⟨⟨ks, l'⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨es, node, l1, h4, rfl⟩ := pL_raw h3
    exact .raw h1 (hq _ _ _ _ _ _ _ _ h2 h4)
theorem ShL.eff {σ : List V} {Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} (hq : AfterEffects O σ Q Q') : ∀ {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)} {l : List (Ev V)},
    ShL O P σ Q env ns xs → pL O σ xs = .ok (xs', l) → ShL O P σ Q' env ns xs'
  | _, _, _, _, _, .nil, h => by simp only [pL] at h; cases h; exact .nil
  | _, _, _, _, _, .cons h1 h2, h => by
    simp only [pL] at h
    obtain ⟨⟨x1, l1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨xs1, l2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact .cons (h1.eff hq h3) (h2.eff hq h4)
theorem ShFs.eff {σ : List V} {Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} (hq : AfterEffects O σ Q Q') : ∀ {es : List (Env V)} {ns : List (Nd V)} {xs xs' : List (In V)}
    {l : List (Ev V)}, ShFs O P σ Q es ns xs → pL O σ xs = .ok (xs', l) →
    ShFs O P σ Q' es ns xs'
  | _, _, _, _, _, .nil, h => by simp only [pL] at h; cases h; exact .nil
  | _, _, _, _, _, .cons h1 h2, h => by
    simp only [pL] at h
    obtain ⟨⟨x1, l1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨xs1, l2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    obtain ⟨ks, h5, rfl⟩ := pN_fr h3
    exact .cons (h1.eff hq h5) (h2.eff hq h4)
end

theorem ShL.effects {σ : List V} {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)} {l : List (Ev V)}
    (h : ShL O P σ (RawS O P (Was O)) env ns xs) (h1 : pL O σ xs = .ok (xs', l)) :
    ShL O P σ (RawS O P (Is O σ)) env ns xs' :=
  h.eff (fun _ _ _ _ _ _ _ _ h h1 => h.effects h1) h1

end

mutual
theorem ShN.imp {σ : List V} {Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop}
    (hq : ∀ tag a args fn r, Q tag a args fn r → Q' tag a args fn r) : ∀ {env : Env V} {nd : Nd V} {x : In V},
    ShN O P σ Q env nd x → ShN O P σ Q' env nd x
  | _, _, _, .text h1 => .text h1
  | _, _, _, .el h1 => .el (h1.imp hq)
  | _, _, _, .ifb h1 h2 => .ifb h1 (h2.imp hq)
  | _, _, _, .each h1 h2 => .each h1 (h2.imp hq)
  | _, _, _, .empty h1 => .empty h1
  | _, _, _, .block h1 h2 => .block h1 (h2.imp hq)
  | _, _, _, .raw h1 h2 => .raw h1 (hq _ _ _ _ _ h2)
theorem ShL.imp {σ : List V} {Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop}
    (hq : ∀ tag a args fn r, Q tag a args fn r → Q' tag a args fn r) : ∀ {env : Env V} {ns : List (Nd V)}
    {xs : List (In V)}, ShL O P σ Q env ns xs → ShL O P σ Q' env ns xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (h1.imp hq) (h2.imp hq)
theorem ShFs.imp {σ : List V} {Q Q' : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop}
    (hq : ∀ tag a args fn r, Q tag a args fn r → Q' tag a args fn r) : ∀ {es : List (Env V)} {ns : List (Nd V)}
    {xs : List (In V)}, ShFs O P σ Q es ns xs → ShFs O P σ Q' es ns xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (h1.imp hq) (h2.imp hq)
end

mutual
/-- Every rendered raw snippet of an instance is that of a render tag, and it satisfies `Q` for it; and `Q` can be
    joined with what is known about each of them. -/
theorem ShN.all {σ : List V} {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} {W : RawIn V → Prop} :
    ∀ {env : Env V} {nd : Nd V} {x : In V}, ShN O P σ Q env nd x →
    (∀ r ∈ raws x, ∃ tag a args fn, Q tag a args fn r) ∧
    ((∀ r ∈ raws x, W r) → ShN O P σ (fun tag a args fn r => Q tag a args fn r ∧ W r) env nd x)
  | _, _, _, .text h1 => ⟨by simp [raws], fun _ => .text h1⟩
  | _, _, _, .el h1 => ⟨by simpa only [raws] using h1.all (W := W).1, fun h => .el (h1.all.2 (by simpa only [raws] using h))⟩
  | _, _, _, .ifb h1 h2 => ⟨by simpa [raws, rawsL] using h2.all (W := W).1,
      fun h => .ifb h1 (h2.all.2 (by simpa [raws, rawsL] using h))⟩
  | _, _, _, .each h1 h2 => ⟨by simpa only [raws] using h2.all (W := W).1,
      fun h => .each h1 (h2.all.2 (by simpa only [raws] using h))⟩
  | _, _, _, .empty h1 => ⟨by simp [raws, rawsL], fun _ => .empty h1⟩
  | _, _, _, .block h1 h2 => ⟨by simpa [raws, rawsL] using h2.all (W := W).1,
      fun h => .block h1 (h2.all.2 (by simpa [raws, rawsL] using h))⟩
  | _, _, _, .raw h1 h2 => ⟨fun r hr => by simp [raws, rawsL] at hr; subst hr; exact ⟨_, _, _, _, h2⟩,
      fun h => .raw h1 ⟨h2, h _ (by simp [raws, rawsL])⟩⟩
theorem ShL.all {σ : List V} {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} {W : RawIn V → Prop} :
    ∀ {env : Env V} {ns : List (Nd V)} {xs : List (In V)}, ShL O P σ Q env ns xs →
    (∀ r ∈ rawsL xs, ∃ tag a args fn, Q tag a args fn r) ∧
    ((∀ r ∈ rawsL xs, W r) → ShL O P σ (fun tag a args fn r => Q tag a args fn r ∧ W r) env ns xs)
  | _, _, _, .nil => ⟨by simp [rawsL], fun _ => .nil⟩
  | _, _, _, .cons h1 h2 =>
    ⟨fun r hr => (List.mem_append.mp (by simpa only [rawsL] using hr)).elim (h1.all (W := W).1 r) (h2.all (W := W).1 r),
      fun h => .cons (h1.all.2 fun r hr => h r (by simp [rawsL, hr])) (h2.all.2 fun r hr => h r (by simp [rawsL, hr]))⟩
theorem ShFs.all {σ : List V} {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} {W : RawIn V → Prop} :
    ∀ {es : List (Env V)} {ns : List (Nd V)} {xs : List (In V)}, ShFs O P σ Q es ns xs →
    (∀ r ∈ rawsL xs, ∃ tag a args fn, Q tag a args fn r) ∧
    ((∀ r ∈ rawsL xs, W r) → ShFs O P σ (fun tag a args fn r => Q tag a args fn r ∧ W r) es ns xs)
  | _, _, _, .nil => ⟨by simp [rawsL], fun _ => .nil⟩
  | _, _, _, .cons h1 h2 =>
    ⟨fun r hr => (List.mem_append.mp (by simpa only [rawsL, raws] using hr)).elim (h1.all (W := W).1 r)
        (h2.all (W := W).1 r),
      fun h => .cons (h1.all.2 fun r hr => h r (by simp [rawsL, raws, hr]))
        (h2.all.2 fun r hr => h r (by simp [rawsL, hr]))⟩
end

theorem RawS.was {σ : List V} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V} {r : RawIn V}
    (h : RawS O P (Is O σ) tag a args fn r) : RawS O P (Was O) tag a args fn r :=
  ⟨h.made, h.node, h.effs, fun e he => by obtain ⟨o, h1, h2⟩ := h.state e he; exact .inr ⟨σ, o, h1, h2⟩⟩

section
variable [DecidableEq V]

/-- **Every reachable instance shows the present values of the state cells**, after the mount or the
    hydration and after each flush: its texts, branches and items, what its render tags show, and the effects
    of its raw snippets (`Is`). -/
theorem reach_shows {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (h : Reach O P ns ds σ xs st) : ShL O P σ (RawS O P (Is O σ)) P.root ns xs := by
  have hQ : ∀ (σ : List V) tag a args fn srv r, Made O P σ tag a args fn srv r → RawS O P (Was O) tag a args fn r :=
    fun _ _ _ _ _ _ _ h => h.raws
  induction h with
  | mount h =>
    obtain ⟨xs1, st1, l, h1, h2, _⟩ := mountC_ok h
    exact ((mount_shows _ (hQ _) _).1 _ _ _ _ _ _ h1).effects h2
  | flush _ h ih =>
    obtain ⟨xs1, st1, l, h1, h2, _⟩ := flushC_ok h
    exact ((update_shows _ _ (hQ _) _).1 _ _ _ _ _ _ (ih.imp fun _ _ _ _ _ h => h.was) h1).effects h2

end

/-! ## Fragments at any depth -/

/-- `xs`, an instance of the fragment `ns` in the scope `env`, contains the instance `K` of the fragment `N`, whose
    scope is `E`: itself, or a fragment in the content of an element, in the branch of an if block, in an item
    of an each block, or in the body of a snippet block that a render tag shows. -/
inductive Frag (P : Prog V) : Env V → List (Nd V) → List (In V) → Env V → List (Nd V) → List (In V) → Prop
  | here {env : Env V} {ns : List (Nd V)} {xs : List (In V)} : Frag P env ns xs env ns xs
  | el {env env0 E : Env V} {ns N kids : List (Nd V)} {xs ks K : List (In V)} {j id : Nat} {tag tag' : String}
      {acts acts' : List (String × Rd V V)} : ns[j]? = some (.el tag acts kids) →
      xs[j]? = some (.el id tag' env0 acts' ks) → Frag P env kids ks E N K → Frag P env ns xs E N K
  | ifb {env e E : Env V} {ns N c a : List (Nd V)} {xs ks K : List (In V)} {j key : Nat} {t : Rd V V} :
      ns[j]? = some (.ifb t c a) → xs[j]? = some (.blk key [.fr e ks]) →
      Frag P e (if key = 1 then c else a) ks E N K → Frag P env ns xs E N K
  | each {env e E : Env V} {ns N body : List (Nd V)} {xs fs ks K : List (In V)} {j p key : Nat} {coll : Rd V V}
      {ctx : String} {idx : Option String} : ns[j]? = some (.each coll ctx idx body) →
      xs[j]? = some (.blk key fs) → fs[p]? = some (.fr e ks) → Frag P e body ks E N K → Frag P env ns xs E N K
  | tag {env e E : Env V} {ns N body : List (Nd V)} {xs ks K : List (In V)} {j a i : Nat} {callee : Rd V V}
      {opt : Bool} {args : List (Rd V V)} {ps : List (Param V)} : ns[j]? = some (.render callee opt args) →
      xs[j]? = some (.tag a (i + 1) [.fr e ks]) → P.defs[i]? = some (.block ps body) →
      Frag P e body ks E N K → Frag P env ns xs E N K

section
variable {σ : List V} {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop}

theorem ShL.get {env : Env V} : ∀ {ns : List (Nd V)} {xs : List (In V)} {j : Nat} {nd : Nd V} {x : In V},
    ShL O P σ Q env ns xs → ns[j]? = some nd → xs[j]? = some x → ShN O P σ Q env nd x
  | _, _, _, _, _, .nil, h1, _ => by simp at h1
  | _, _, 0, _, _, .cons h _, h1, h2 => by simp at h1 h2; subst h1; subst h2; exact h
  | _, _, j + 1, _, _, .cons _ h, h1, h2 => by simp at h1 h2; exact h.get h1 h2

theorem ShFs.get : ∀ {es : List (Env V)} {ns : List (Nd V)} {xs : List (In V)} {p : Nat} {e : Env V}
    {ks : List (In V)}, ShFs O P σ Q es ns xs → xs[p]? = some (.fr e ks) → es[p]? = some e ∧ ShL O P σ Q e ns ks
  | _, _, _, _, _, _, .nil, h => by simp at h
  | _, _, _, 0, _, _, .cons h1 _, h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, h1⟩
  | _, _, _, p + 1, _, _, .cons _ h2, h => by simp at h; simpa using h2.get h

theorem ShL.split {env : Env V} : ∀ {pre post : List (Nd V)} {nd : Nd V} {xs : List (In V)},
    ShL O P σ Q env (pre ++ nd :: post) xs → ∃ as x bs, xs = as ++ x :: bs ∧ ShL O P σ Q env pre as ∧
      ShN O P σ Q env nd x ∧ ShL O P σ Q env post bs
  | [], _, _, _, hs => by cases hs with | cons h1 h2 => exact ⟨[], _, _, rfl, .nil, h1, h2⟩
  | _ :: pre, _, _, _, hs => by
    cases hs with
    | cons h1 h2 =>
      obtain ⟨as, x, bs, rfl, h3, h4, h5⟩ := h2.split
      exact ⟨_ :: as, x, bs, rfl, .cons h1 h3, h4, h5⟩

/-- Every fragment in an instance that shows the values `σ` shows them. -/
theorem frag_shows {env E : Env V} {ns N : List (Nd V)} {xs K : List (In V)} (hf : Frag P env ns xs E N K)
    (hs : ShL O P σ Q env ns xs) : ShL O P σ Q E N K := by
  induction hf with
  | here => exact hs
  | el h1 h2 _ ih => cases hs.get h1 h2 with | el h3 => exact ih h3
  | @ifb _ _ _ _ _ _ _ _ ks _ _ _ _ h1 h2 _ ih =>
    have h3 := hs.get h1 h2
    generalize hx : In.blk _ [.fr _ ks] = y at h3
    cases h3 with
    | @ifb _ _ _ _ v ks' h4 h5 =>
      injection hx with h6 h7
      cases h7
      refine ih ?_
      rw [h6]; cases hv : O.truthy v <;> simpa [hv] using h5
  | each h1 h2 h3 _ ih => cases hs.get h1 h2 with | each _ h5 => exact ih (h5.get h3).2
  | tag h1 h2 h3 _ ih =>
    cases hs.get h1 h2 with
    | block h4 h5 =>
      have := (target_some h4).1.symm.trans h3
      cases this
      exact ih h5

theorem viewL_append : ∀ a b : List (In V), viewL (a ++ b) = viewL a ++ viewL b
  | [], _ => rfl
  | x :: a, b => by simp [viewL, viewL_append a b]

end

end SvelteSSR.Pkg10TemplateTags10
