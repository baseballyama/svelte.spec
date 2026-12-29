/-
  Annex D.7 (SvelteSSR), work package 00-front-32: `document.title` when the expression of a `<title>` throws (svelte-head.title.client).
-/
import SvelteSSR.Pkg00Front32
import SvelteSSR.Pkg00Front27Batch
import SvelteSSR.Pkg00Front24Visit

namespace SvelteSSR.Pkg00Front32

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (titleIn titleLabel)
open SvelteSSR.Pkg00Front26
open SvelteSSR.Pkg00Front24 (specs_map')
open SvelteSSR.Pkg00Front27 (saw_evs)

set_option autoImplicit false

/-- The function of the effect of `<title>{e}</title>` in a component whose variables are `r`, for an instance with the variables `env`. -/
def titleFn (r : Rho) (env : Env) (e : Exp) : List CAct := (lowFn r [.log titleLabel e]).map (Act.close env)

/-- On the client the translation of `<title>{e}</title>` has the user effect with this function, and no other effect. -/
theorem title_effect (c : Cx) (r : Rho) (m n : Nat) (e : Exp) (h : c.srv = false) :
    (lowL c r m (Pkg00Front27.toEL n [.title e])).1.tail = [.comp [] [.eff .user titleLabel (lowFn r [.log titleLabel e]) false] []] := by
  simp [Pkg00Front27.toEL, Pkg00Front27.Yz.toE, lowL, low, h, withT, lowSc, lowFn, Pkg00Front25.titleTag, lateTag, Cx.params]

/-- **A title expression that throws, in the function of the effect** (svelte-head.title.client): if the exception ends the function (`h`), it has set no title. If the expression throws nothing, or
    a boundary has taken the exception of a derived so that the function goes on, it sets the title to the text of the value that is left. -/
theorem title_run (h : Val → Bool) (r : Rho) (env : Env) (e x : Exp) (t : Tag) (wr : Bool) (S : Sto) (hx : er r e = some x) :
    let q := Pkg00Front22.run (x.close env) S
    let c := cutFn h (titleFn r env e) S
    (∀ v, thrown q.2.1.v = some v → h v = true → c = ([.log guardL (x.close env)], some v) ∧ titleIn (runFn (some t) wr c.1 S).evs = none) ∧
    ((∀ v, thrown q.2.1.v = some v → h v = false) → c.2 = none ∧
      titleIn (runFn (some t) wr c.1 S).evs = some (Pkg00Front22.run ((vl r e).close env) q.1).2.1.v.text) := by
  have hf : titleFn r env e = [.log guardL (x.close env), .log titleLabel ((vl r e).close env)] := by simp [titleFn, lowFn, lowAct, hx, Act.close]
  have hl : ¬ titleLabel = guardL := by decide
  have hl' : ¬ guardL = titleLabel := by decide
  dsimp only
  rw [hf]
  constructor
  · intro v hv hh
    have h1 : cutFn h [.log guardL (x.close env), .log titleLabel ((vl r e).close env)] S = ([.log guardL (x.close env)], some v) := by
      have h2 : (some v).filter h = some v := by simp [hh]
      simp only [cutFn, ite_true, hv, h2]
    rw [h1]
    exact ⟨rfl, by simp [runFn, titleIn, hl']⟩
  · intro hn
    have h0 : (thrown (Pkg00Front22.run (x.close env) S).2.1.v).filter h = none := by
      cases hv : thrown (Pkg00Front22.run (x.close env) S).2.1.v with
      | none => rfl
      | some v => simp [hn v hv]
    have h1 : cutFn h [.log guardL (x.close env), .log titleLabel ((vl r e).close env)] S = ([.log guardL (x.close env), .log titleLabel ((vl r e).close env)], none) := by
      simp [cutFn, h0, hl]
    rw [h1]
    exact ⟨rfl, by simp [runFn, titleIn, hl']⟩

/-! ## The turn of the effect on the machine -/

theorem nearest_none {no : Option Path} {P : Path} : ∀ {bs : List Bnd}, (∀ b ∈ bs, b.able = true → under b.L P = false) → nearest no P bs = none
  | [], _ => rfl
  | b :: bs, h => by
    have h1 := nearest_none (no := no) (P := P) (bs := bs) fun b hb => h b (List.mem_cons_of_mem _ hb)
    unfold nearest
    dsimp only
    rw [h1]
    cases ha : b.able with
    | false => simp
    | true => simp [h b List.mem_cons_self ha]

theorem under_trans {A B C : Path} (h : under A B = true) (h' : under B C = true) : under A C = true :=
  List.isPrefixOf_iff_prefix.mpr ((List.isPrefixOf_iff_prefix.mp h).trans (List.isPrefixOf_iff_prefix.mp h'))

/-- No boundary around `P` is able to handle errors, so none takes an exception of `P` or of a derived whose owner is around `P`. -/
theorem free_none {w : W} {o : Nd} {P : Path} (hb : ∀ b ∈ bnds o, b.able = true → under b.L P = false) (v : Val) :
    w.owned o P v = none ∧ nearest none P (w.holders o) = none := by
  have hh : ∀ b ∈ w.holders o, b ∈ bnds o := fun b h => by
    unfold W.holders at h; split at h
    · cases h
    · exact (List.mem_filter.mp h).1
  refine ⟨?_, nearest_none fun b h => hb b (hh b h)⟩
  unfold W.owned
  refine List.findSome?_eq_none_iff.mpr fun m _ => ?_
  rw [Option.bind_eq_none_iff]
  intro s hs
  have h1 := List.find?_some hs
  simp only [Bool.and_eq_true] at h1
  refine nearest_none fun b h ha => ?_
  cases h2 : under b.L s.t.1 with
  | false => rfl
  | true => exact absurd (under_trans h2 h1.1.2) (by simp [hb b (hh b h) ha])

theorem titleIn_quiet {as bs : List Ev} (h : ∀ e ∈ bs, ∀ t l v, e ≠ .log t l v) : titleIn (as ++ bs) = titleIn as := by
  unfold titleIn
  rw [List.filterMap_append]
  refine congrArg List.getLast? ((congrArg (_ ++ ·) (List.filterMap_eq_nil_iff.mpr fun e he => ?_)).trans (List.append_nil _))
  split
  · exact absurd rfl (h _ he _ _ _)
  · rfl

theorem saw_halt (S : Sto) : ∀ (ws : List CE) (w : W), (w.saw S ws).halt = w.halt
  | [], _ => rfl
  | _ :: ws, _ => saw_halt S ws _

/-- A function whose only side effect is its own exception, which goes on to HandleError. -/
theorem tell_none (f : Nd → List Ev → W → W) (p : Phase) (s : Spec) (t : Tag) (z v : Val) (u : W) (hm : markOf (.log (some t) guardL z) = some (t, v)) :
    tell f p { s with td := false } 0 [] ([Ev.log (some t) guardL z].filter fun e => decide ((markOf e).map (·.2) ≠ some v)) u = u := by
  simp [hm, tell]

/-- **If no error boundary handles the exception of a title expression, the title is not set** (svelte-head.title.client): when the effect of a title element runs, its expression throws `v` and no
    boundary around the element is able to handle errors, the run ends with the exception, which leaves the flush, and `document.title` keeps the value that it had (`StZ.next` takes it from
    `titleIn`). -/
theorem title_unset {w : W} {s : Spec} {x : ENd} {r : Rho} {env : Env} {e y : Exp} {v : Val} (hn : w.halt = none) (hf : w.t.find s = some x) (hk : s.k = .user)
    (hl : s.l = titleLabel) (hs : s.fn = titleFn r env e) (hy : er r e = some y)
    (hq : ¬ (x.x.st = .dirty ∧ x.x.nx = some .dirty)) (hd : (dec x.e x.x w.S).2 = true) (ha : asked x w.S = none)
    (hv : thrown (Pkg00Front22.run (y.close env) ((dec x.e x.x w.S).1.sync w.t)).2.1.v = some v)
    (hb : ∀ b ∈ bnds w.t, b.able = true → under b.L s.t.1 = false) :
    (turnE w s).halt = some (.threw (plain v)) ∧ titleIn (turnE w s).evs = titleIn w.evs := by
  have hr : ¬ s.l = readL := by rw [hl]; decide
  have hp : ((prgs w.t).find? fun P => s.l = readL && P.reader = s.t) = none := List.find?_eq_none.mpr fun P _ => by simp [hr]
  have hc := ((title_run (fun v => (w.owned w.t s.t.1 v).isNone) r env e y s.t true ((dec x.e x.x w.S).1.sync w.t) hy).1 v hv (by simp [(free_none hb v).1])).1
  have hm : markOf (.log (some s.t) guardL (Pkg00Front22.run (y.close env) ((dec x.e x.x w.S).1.sync w.t)).2.1.v) = some (s.t, v) := by simp [markOf, hv]
  have hz : ∀ (n : Nat) (o : List BName) (u : W), u.halt.isSome = true → eagerE n o u = u := fun n o u hu => by
    cases n with
    | zero => rfl
    | succ n => unfold eagerE; rw [ite_eq_left hu]
  have hi : ¬ (x.x.st = .dirty && x.x.nx = some .dirty) = true := by simpa using hq
  have he : ¬ (!(dec x.e x.x w.S).2 || s.k = .destroy) = true := by simp [hd, hk]
  unfold turnE
  rw [ite_eq_right (by simp [hn])]
  simp only [hf]
  rw [ite_eq_right hi, ite_eq_right he]
  simp only [ha, hp]
  rw [hs, hc]
  generalize hu : ((w.saw ((dec x.e x.x w.S).1.sync w.t) (runFn (some s.t) true [CAct.log guardL (y.close env)] ((dec x.e x.x w.S).1.sync w.t)).ws).add
    (x.stop ++ [.run s.t s.l w.t.dom])).at ⟨(runFn (some s.t) true [CAct.log guardL (y.close env)] ((dec x.e x.x w.S).1.sync w.t)).S,
      w.t.map (markM .user ((dec x.e x.x w.S).1.sync w.t) (runFn (some s.t) true [CAct.log guardL (y.close env)] ((dec x.e x.x w.S).1.sync w.t)).ws)⟩ = u
  have hut : u.evs = w.evs ++ (x.stop ++ [.run s.t s.l w.t.dom]) := by rw [← hu]; exact congrArg (· ++ _) (saw_evs _ _ _)
  have hub : bnds u.t = bnds w.t := by rw [← hu]; exact congrArg (List.filterMap toBnd) (specs_map' (m := markM .user _ _) (fun _ => rfl) w.t)
  have hr0 : resetsOf w 0 [CAct.log guardL (y.close env)] = [] := rfl
  have h0 := tell_none (after false .user) .user s s.t _ v u hm
  have h1 : (raise (after false .user) .user u.t none [s.t] s.t.1 v u) = { u with halt := some (.threw (plain v)), left := s.t.1 } := by
    unfold raise
    rw [(free_none (w := u) (hub ▸ hb) v).1, (free_none (w := u) (hub ▸ hb) v).2]
  have hw : (if u.halt.isSome then u else raise (after false .user) .user u.t none [s.t] s.t.1 v u) = { u with halt := some (.threw (plain v)), left := s.t.1 } := by
    have : u.halt = none := by rw [← hu]; exact (saw_halt _ _ _).trans hn
    rw [this, h1]; rfl
  rw [hs] at h0
  have hee : ({ s with td := false, fn := titleFn r env e } : Spec) = { t := s.t, k := s.k, l := s.l, fn := titleFn r env e, td := false } := rfl
  have h3 : tell (after false .user) .user { t := s.t, k := s.k, l := s.l, fn := titleFn r env e, td := false } 0 (resetsOf w 0 [CAct.log guardL (y.close env)])
      ((runFn (some s.t) true [CAct.log guardL (y.close env)] ((dec x.e x.x w.S).1.sync w.t)).evs.filter fun e => decide ((markOf e).map (·.2) ≠ some v)) u = u := h0
  dsimp only
  rw [h3, hw, hz _ _ _ rfl]
  refine ⟨rfl, ?_⟩
  show titleIn u.evs = _
  rw [hut]
  refine titleIn_quiet fun a ha' t l z hc => ?_
  subst hc
  rcases List.mem_append.mp ha' with h | h
  · unfold ENd.stop at h; split at h <;> simp at h
  · simp at h

end SvelteSSR.Pkg00Front32
