/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": hydration of DOM content that contains custom renderer
  components (renderer.server.hydrate), on the machine of package 07.

  * `strip` is what the server renders of a template: a component of a custom renderer renders nothing
    (sec-custom-renderer-server-rendering);
  * `hyd` hydrates: it walks through the nodes of the server and claims them, and at the position of a custom renderer
    component it renders the component with `mk`, by which `mount` renders it, before the next node of the server;
  * `zero` forgets the numbers of the nodes, so that `zero i = zero j` says that two instances are the same content: the same
    elements, texts, blocks and items, and crossings with the same connections and the same contents.
-/
import SvelteElements.Pkg22CustomRenderers07Reqs

namespace SvelteElements.Pkg22CustomRenderers08.Hydrate

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07

set_option autoImplicit false

variable {E : Type}

/-- The content that the server renders: nothing for a component of a custom renderer. A boundary has its content; what it does with an exception is not
    here, since `Calm` excludes that its content throws. -/
def strip : Tm E → Tm E
  | .seq x y => .seq (strip x) (strip y)
  | .elem name k => .elem name (strip k)
  | .place g props k => if g = .dom then .place .dom props (strip k) else .nil
  | .cond c x y => .cond c (strip x) (strip y)
  | .each items k => .each items (strip k)
  | .bnd _ arg f p k => .bnd ⟨false, false, false⟩ arg f p (strip k)
  | t => t

/-- The templates whose hydration is modelled. The DOM part has no `await` expression, and a boundary in it has no `pending` snippet, which the server renders
    instead of the content; the content of a boundary that handles exceptions does not throw when it is rendered. The content of the custom renderer
    components can be any template. -/
def Calm (P : Answers) : Tm E → Prop
  | .seq x y => Calm P x ∧ Calm P y
  | .elem _ k => Calm P k
  | .place g _ k => g = .dom → Calm P k
  | .cond _ x y => Calm P x ∧ Calm P y
  | .each _ k => Calm P k
  | .wait _ => False
  | .bnd h _ _ _ k => h.pending = false ∧ (h.able = true → ∀ σ a w, (mk P k .dom σ a w).err = none) ∧ Calm P k
  | _ => True

/-- The result of hydration: the world, the instance, the siblings that are not claimed yet, and the exception. -/
structure HOut (E : Type) where
  w : World
  i : Inst E
  rest : List Nat
  err : Option Err

structure HOutL (E : Type) where
  w : World
  l : List (String × Inst E)
  rest : List Nat
  err : Option Err

/-- The server content is not that of the template (sec-api-hydrate). -/
def mismatch : Err := .code "hydration_mismatch"

/-- Hydrate the items of an each block, one after the other. -/
def hits (go : E → List Nat → World → HOut E) : List (String × E) → List Nat → World → HOutL E
  | [], xs, w => ⟨w, [], xs, none⟩
  | (key, σ) :: l, xs, w =>
    let o := go σ xs w
    match o.err with
    | some e => ⟨o.w, [(key, o.i)], o.rest, some e⟩
    | none =>
      let q := hits go l o.rest o.w
      ⟨q.w, (key, o.i) :: q.l, q.rest, q.err⟩

/-- Claim the marker at the end of a block. -/
def closing (o : HOut E) (C : Nat → Inst E → Inst E) : HOut E := match o.err, o.rest with
  | some e, _ => ⟨o.w, C 0 o.i, o.rest, some e⟩
  | none, m :: rest => ⟨o.w, C m o.i, rest, none⟩
  | none, [] => ⟨o.w, C 0 o.i, [], some mismatch⟩

/-- **Hydrate a template** at the siblings `xs` that are not claimed yet: a text and an element claim the next one, and the content of an
    element claims its children. A component of a custom renderer claims nothing and is rendered before the next one. -/
def hyd (P : Answers) : Tm E → E → List Nat → World → HOut E
  | .nil, _, xs, w => ⟨w, .nil, xs, none⟩
  | .seq x y, σ, xs, w =>
    let o := hyd P x σ xs w
    match o.err with
    | some e => ⟨o.w, .seq o.i .nil, o.rest, some e⟩
    | none =>
      let q := hyd P y σ o.rest o.w
      ⟨q.w, .seq o.i q.i, q.rest, q.err⟩
  | .text e, σ, xs, w => match e σ, xs with
    | .error x, _ => ⟨w, .nil, xs, some x⟩
    | .ok _, [] => ⟨w, .nil, xs, some mismatch⟩
    | .ok s, n :: xs => match w.st .dom n with
      | some ⟨.text _, _, _⟩ => ⟨w.on .dom (·.setText n s), .text n s e, xs, none⟩
      | _ => ⟨w, .nil, xs, some mismatch⟩
  | .elem name k, σ, xs, w => match xs with
    | [] => ⟨w, .nil, xs, some mismatch⟩
    | n :: xs => match w.st .dom n with
      | some ⟨.element name' _, kids, _⟩ =>
        if name' = name then
          let o := closing (hyd P k σ kids w) fun m i => .elem n m name i
          ⟨o.w, o.i, xs, o.err⟩
        else ⟨w, .nil, xs, some mismatch⟩
      | _ => ⟨w, .nil, xs, some mismatch⟩
  | .place g props k, σ, xs, w =>
    if g = .dom then
      let o := hyd P k (props σ) xs w
      ⟨o.w, .here props o.i, o.rest, o.err⟩
    else match xs with
      | [] => ⟨w, .nil, xs, some mismatch⟩
      | a :: _ =>
        let o := mk P (.place g props k) .dom σ a w
        ⟨o.w, o.i, xs, o.err⟩
  | .cond c x y, σ, xs, w => match c σ with
    | .error e => ⟨w, .nil, xs, some e⟩
    | .ok true => closing (hyd P x σ xs w) fun m i => .cond m true c x y i
    | .ok false => closing (hyd P y σ xs w) fun m i => .cond m false c x y i
  | .each items k, σ, xs, w => match items σ with
    | .error e => ⟨w, .nil, xs, some e⟩
    | .ok l =>
      if (l.map (·.1)).Nodup then
        let o := hits (hyd P k) l xs w
        closing ⟨o.w, ofL o.l, o.rest, o.err⟩ fun m i => .each m items k i
      else ⟨w, .nil, xs, some dup⟩
  | .bnd h arg f p k, σ, xs, w => closing (hyd P k σ xs w) fun m i => .bnd m h arg f p k .ok i .nil
  | .wait _, _, xs, w => ⟨w, .nil, xs, some (.code "unsupported")⟩

/-! ## The same content with other nodes -/

/-- A crossing without the numbers of its nodes. -/
def zeroC (c : Cr) : Cr := { c with node := 0, box := 0, old := List.replicate c.old.length 0, start := 0, stop := 0 }

/-- An instance without the numbers of its nodes. -/
def zero : Inst E → Inst E
  | .nil => .nil
  | .seq a b => .seq (zero a) (zero b)
  | .text _ s e => .text 0 s e
  | .wait _ s b e => .wait 0 s b e
  | .elem _ _ name k => .elem 0 0 name (zero k)
  | .here props k => .here props (zero k)
  | .cross c props k => .cross (zeroC c) props (zero k)
  | .cond _ b c x y k => .cond 0 b c x y (zero k)
  | .each _ items t its => .each 0 items t (zero its)
  | .item key a rest => .item key (zero a) (zero rest)
  | .bnd _ h arg f p t s k q => .bnd 0 h arg f p t s.norm (zero k) (zero q)

def zeroL (l : List (String × Inst E)) : List (String × Inst E) := l.map fun x => (x.1, zero x.2)

theorem zero_ofL : ∀ l : List (String × Inst E), zero (ofL l) = ofL (zeroL l)
  | [] => rfl
  | (k, a) :: l => by simp [ofL, zero, zeroL]; exact zero_ofL l

theorem zeroL_append (A B : List (String × Inst E)) : zeroL (A ++ B) = zeroL A ++ zeroL B := by simp [zeroL]

theorem busy_zero : ∀ i : Inst E, busy (zero i) = busy i := by
  intro i; induction i <;> simp_all [busy, zero]

theorem busy_eq {i j : Inst E} (h : zero i = zero j) : busy i = busy j := by rw [← busy_zero i, h, busy_zero]

theorem pull_zero (key : String) : ∀ l : List (String × Inst E), pull key (zeroL l) = (pull key l).map fun x => (zero x.1, zeroL x.2)
  | [] => rfl
  | (k, a) :: l => by
    simp only [zeroL, List.map_cons, pull]
    by_cases h : k = key
    · simp [h]
    · simp only [h, ite_false]
      have := pull_zero key l
      unfold zeroL at this; rw [this]
      cases pull key l <;> simp

/-! ## Rendering depends on the number of calls only -/

theorem drop_calls (r : Rd) : ∀ (X : List Nat) (w : World), (w.drop r X).calls = w.calls
  | [], _ => rfl
  | _ :: X, _ => (drop_calls r X _).trans rfl

theorem befs_calls (r : Rd) (a : Nat) : ∀ (X : List Nat) (w : World), (w.befs r a X).calls = w.calls
  | [], _ => rfl
  | _ :: X, _ => (befs_calls r a X _).trans rfl

theorem apps_calls (r : Rd) (a : Nat) : ∀ (X : List Nat) (w : World), (w.apps r a X).calls = w.calls
  | [], _ => rfl
  | _ :: X, _ => (apps_calls r a X _).trans rfl

theorem fin_calls : ∀ (i : Inst E) (r : Rd) (w : World), (fin i r w).calls = w.calls := by
  intro i
  induction i with
  | seq a b iha ihb | item _ a b iha ihb => intro r w; simp only [fin]; rw [ihb, iha]
  | bnd m h arg f p t s k q ihk ihq => intro r w; simp only [fin]; rw [ihq, ihk]
  | cross c props k ih => intro r w; simp only [fin, World.say]; rw [drop_calls, ih]
  | elem _ _ _ k ih | here _ k ih | cond _ _ _ _ _ k ih | each _ _ _ k ih => intro r w; simp only [fin]; exact ih _ _
  | _ => intro r w; rfl

theorem kill_calls (i : Inst E) (r : Rd) (w : World) : (kill i r w).calls = w.calls := by unfold kill; rw [fin_calls, drop_calls]

/-- Two results with the same content, the same exception and the same number of calls. -/
def Sim (o o' : Out E) : Prop := zero o.i = zero o'.i ∧ o.err = o'.err ∧ o.w.calls = o'.w.calls

theorem arr_sim {go go' : E → World → Out E} {r : Rd} {m m' : Nat} (h : ∀ σ w w', w.calls = w'.calls → Sim (go σ w) (go' σ w')) :
    ∀ (l : List (String × E)) (rem done rem' done' : List (String × Inst E)) (w w' : World), w.calls = w'.calls → zeroL rem = zeroL rem' → zeroL done = zeroL done' →
      zeroL (arr go r m l rem done w).l = zeroL (arr go' r m' l rem' done' w').l ∧ (arr go r m l rem done w).err = (arr go' r m' l rem' done' w').err ∧
        (arr go r m l rem done w).w.calls = (arr go' r m' l rem' done' w').w.calls
  | [], rem, done, rem', done', w, w', hc, h1, h2 => ⟨by simp only [arr]; rw [zeroL_append, zeroL_append, h1, h2], rfl, hc⟩
  | (key, σ) :: l, rem, done, rem', done', w, w', hc, h1, h2 => by
    have hp : (pull key rem).map (fun x => (zero x.1, zeroL x.2)) = (pull key rem').map fun x => (zero x.1, zeroL x.2) := by
      rw [← pull_zero, ← pull_zero, h1]
    unfold arr
    cases e : pull key rem with
    | some x =>
      cases e' : pull key rem' with
      | none => rw [e, e'] at hp; cases hp
      | some x' =>
        obtain ⟨a, u⟩ := x; obtain ⟨a', u'⟩ := x'
        rw [e, e'] at hp
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        exact arr_sim h l _ _ _ _ _ _ (by rw [befs_calls, befs_calls]; exact hc) hp.2 (by rw [zeroL_append, zeroL_append, h2]; simp [zeroL, hp.1])
    | none =>
      cases e' : pull key rem' with
      | some x' => rw [e, e'] at hp; cases hp
      | none =>
        obtain ⟨g1, g2, g3⟩ := h σ w w' hc
        have hd : zeroL (done ++ [(key, (go σ w).i)]) = zeroL (done' ++ [(key, (go' σ w').i)]) := by
          rw [zeroL_append, zeroL_append, h2]; simp [zeroL, g1]
        dsimp only
        rw [← g2]
        cases e2 : (go σ w).err with
        | some x => exact ⟨by dsimp only; rw [zeroL_append, h1, hd, ← zeroL_append], rfl, g3⟩
        | none => exact arr_sim h l _ _ _ _ _ _ g3 h1 hd

theorem caught_sim {go go' : E → World → Out E} {r : Rd} {m m' : Nat} (h : ∀ σ w w', w.calls = w'.calls → Sim (go σ w) (go' σ w')) (σ : E) (b : Props)
    (arg : Err → E → E) (f p t : Tm E) {s s' : Shown} {k q k' q' : Inst E} (hs : s.norm = s'.norm) (hk : zero k = zero k') (hq : zero q = zero q') (e : Err) {w w' : World}
    (hc : w.calls = w'.calls) : Sim (caught go r σ m b arg f p t s k q e w) (caught go' r σ m' b arg f p t s' k' q' e w') := by
  unfold caught
  by_cases hA : b.able = true
  · simp only [hA, ite_true]
    have hw : (if b.on = true then (kill q r (kill k r w)).say (.onerror e) else kill q r (kill k r w)).calls =
        (if b.on = true then (kill q' r (kill k' r w')).say (.onerror e) else kill q' r (kill k' r w')).calls := by
      have k1 : (kill q r (kill k r w)).calls = (kill q' r (kill k' r w')).calls := by rw [kill_calls, kill_calls, kill_calls, kill_calls]; exact hc
      split <;> exact k1
    by_cases hF : b.failed = true
    · simp only [hF, ite_true]
      obtain ⟨g1, g2, g3⟩ := h (arg e σ) _ _ hw
      exact ⟨by simp only [zero, g1], g2, g3⟩
    · simp only [hF]; exact ⟨rfl, rfl, hw⟩
  · rw [ite_eq_right hA, ite_eq_right hA]; exact ⟨by simp only [zero, hs, hk, hq], rfl, hc⟩

/-- **Rendering gives the same content in every world**, before every anchor, when the renderers get the same calls: only the numbers of
    the nodes differ. -/
theorem mk_sim (P : Answers) (t : Tm E) : ∀ (r : Rd) (σ : E) (a a' : Nat) (w w' : World), w.calls = w'.calls → Sim (mk P t r σ a w) (mk P t r σ a' w') := by
  induction t with
  | nil => intro r σ a a' w w' hc; exact ⟨rfl, rfl, hc⟩
  | seq x y ihx ihy =>
    intro r σ a a' w w' hc
    obtain ⟨g1, g2, g3⟩ := ihx r σ a a' w w' hc
    unfold mk
    dsimp only
    rw [← g2]
    cases e : (mk P x r σ a w).err with
    | some e => exact ⟨by simp only [zero, g1], rfl, g3⟩
    | none =>
      obtain ⟨k1, k2, k3⟩ := ihy r σ a a' _ _ g3
      exact ⟨by simp only [zero, g1, k1], k2, k3⟩
  | text e => intro r σ a a' w w' hc; unfold mk; cases e σ <;> exact ⟨rfl, rfl, hc⟩
  | wait e =>
    intro r σ a a' w w' hc; unfold mk
    cases e σ with
    | none => exact ⟨rfl, rfl, hc⟩
    | some x => cases x <;> exact ⟨rfl, rfl, hc⟩
  | elem name k ih =>
    intro r σ a a' w w' hc
    obtain ⟨g1, g2, g3⟩ := ih r σ (w.next + 1) (w'.next + 1) (w.openElem r name a) (w'.openElem r name a') hc
    exact ⟨by simp only [mk, zero, g1], g2, g3⟩
  | place g props k ih =>
    intro r σ a a' w w' hc
    unfold mk
    cases place r g with
    | inPlace =>
      obtain ⟨g1, g2, g3⟩ := ih r (props σ) a a' w w' hc
      exact ⟨by simp only [zero, g1], g2, g3⟩
    | cannotCross => exact ⟨rfl, rfl, hc⟩
    | embed | host =>
      dsimp only
      rw [← hc]
      cases P w.calls with
      | error m => exact ⟨rfl, rfl, rfl⟩
      | ok c =>
        obtain ⟨g1, g2, g3⟩ := ih g (props σ) (crOf w r g c).stop (crOf w' r g c).stop (w.cross r g c a) (w'.cross r g c a') (congrArg (· + 1) hc)
        have e1 : zeroC (crOf w r g c) = zeroC (crOf w' r g c) := by simp [zeroC, crOf]
        exact ⟨by simp only [zero, g1, e1], g2, g3⟩
  | cond c x y ihx ihy =>
    intro r σ a a' w w' hc
    unfold mk
    dsimp only
    cases c σ with
    | error e => exact ⟨rfl, rfl, hc⟩
    | ok b => cases b with
      | true =>
        obtain ⟨g1, g2, g3⟩ := ihx r σ w.next w'.next (w.add r cm a) (w'.add r cm a') hc
        exact ⟨by simp only [zero, g1], g2, g3⟩
      | false =>
        obtain ⟨g1, g2, g3⟩ := ihy r σ w.next w'.next (w.add r cm a) (w'.add r cm a') hc
        exact ⟨by simp only [zero, g1], g2, g3⟩
  | each items k ih =>
    intro r σ a a' w w' hc
    unfold mk
    dsimp only
    cases items σ with
    | error e => exact ⟨rfl, rfl, hc⟩
    | ok l =>
      by_cases hn : (l.map (·.1)).Nodup
      · simp only [hn, ite_true]
        obtain ⟨g1, g2, g3⟩ := arr_sim (go := fun σ w'' => mk P k r σ w.next w'') (go' := fun σ w'' => mk P k r σ w'.next w'') (r := r) (m := w.next) (m' := w'.next)
          (fun σ u u' h => ih r σ _ _ u u' h) l [] [] [] [] (w.add r cm a) (w'.add r cm a') hc rfl rfl
        exact ⟨by simp only [zero, zero_ofL, g1], g2, g3⟩
      · simp only [hn]; exact ⟨rfl, rfl, hc⟩
  | bnd h arg f p k ihf ihp ihk =>
    intro r σ a a' w w' hc
    have hf : ∀ σ u u', u.calls = u'.calls → Sim (mk P f r σ w.next u) (mk P f r σ w'.next u') := fun σ u u' h => ihf r σ _ _ u u' h
    obtain ⟨g1, g2, g3⟩ := ihk r σ w.next w'.next (w.add r cm a) (w'.add r cm a') hc
    unfold mk
    dsimp only
    rw [← g2, ← busy_eq g1]
    cases (mk P k r σ w.next (w.add r cm a)).err with
    | some e => exact caught_sim hf σ h arg f p k rfl g1 rfl e g3
    | none =>
      dsimp only
      split
      · obtain ⟨k1, k2, k3⟩ := ihp r σ w.next w'.next
          (((mk P k r σ w.next (w.add r cm a)).w.new r .fragment).apps r (mk P k r σ w.next (w.add r cm a)).w.next (tops (mk P k r σ w.next (w.add r cm a)).i))
          (((mk P k r σ w'.next (w'.add r cm a')).w.new r .fragment).apps r (mk P k r σ w'.next (w'.add r cm a')).w.next (tops (mk P k r σ w'.next (w'.add r cm a')).i))
          (by rw [apps_calls, apps_calls]; exact g3)
        rw [← k2]
        split
        · rename_i e2 _; exact caught_sim (r := r) (m := w.next) (m' := w'.next) hf σ h arg f p k (s := .wait _) (s' := .wait _) (by rfl) g1 k1 e2 k3
        · exact ⟨by simp only [zero, g1, k1, Shown.norm], rfl, k3⟩
      · exact ⟨by simp only [zero, g1], rfl, g3⟩

/-! ## Hydration is a step of a region -/

/-- The next unclaimed node `a` is a child of `p`. -/
def Hd (w : World) (p : Nat) (post : List Nat) : Prop := ∃ a l, post = a :: l ∧ Anc w .dom p a

/-- Every node of before keeps its kind and its parent. -/
def Keep (w w' : World) : Prop := ∀ q n, n < w.next → ∃ L, w'.st q n = withKids L (w.st q n)

theorem Keep.refl (w : World) : Keep w w := fun q n _ => ⟨((w.st q n).map (·.children)).getD [], by cases w.st q n <;> rfl⟩

theorem Keep.trans {w w1 w2 : World} (h : Keep w w1) (h' : Keep w1 w2) (hl : w.next ≤ w1.next) : Keep w w2 := fun q n hn => by
  obtain ⟨L, e⟩ := h q n hn
  obtain ⟨L', e'⟩ := h' q n (by omega)
  exact ⟨L', by rw [e', e]; cases w.st q n <;> rfl⟩

section
variable {w w1 w2 : World} {p : Nat} {pre post : List Nat} {i j : Inst E}

theorem step_keep (s : Step w .dom p pre post (.nil : Inst E) w1 j) : Keep w w1 := fun q n hn => by
  by_cases h : q = .dom ∧ n = p
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, s.par⟩
  · rw [s.frame q n hn (by simp [ids]) h]; exact Keep.refl w q n hn

theorem Hd.tops (h : Hd w p post) (hG : Good w.st .dom (some p) i) : Hd w p (tops i ++ post) := by
  cases e : Pkg22CustomRenderers07.tops i with
  | nil => exact h
  | cons a l =>
    obtain ⟨K, L, h1⟩ := hG.tops i .dom (some p) a (by rw [e]; simp)
    exact ⟨a, l ++ post, rfl, K, L, h1⟩

theorem Hd.step (h : Hd w p post) (g : Reg w .dom p pre post i) (s : Step w .dom p pre post i w1 j) : Hd w1 p post := by
  obtain ⟨a, l, rfl, h⟩ := h
  exact ⟨a, l, rfl, s.anc g h (by simp)⟩

/-- What hydration does in the region of `p`, where the server rendered `i0`: the region changes from `i0` to the instance, which has all
    nodes of the server, and no node of before is another node than it was; exactly the nodes of `i0` are claimed; and the content is that of a mount, `o'`. -/
structure Claims (w : World) (p : Nat) (pre post : List Nat) (i0 : Inst E) (o : HOut E) (o' : Out E) : Prop where
  step : Step w .dom p pre post i0 o.w o.i
  rest : o.rest = post
  keep : Keep w o.w
  ids : ∀ n, (ids i0).count n ≤ (ids o.i).count n
  sim : zero o.i = zero o'.i
  calls : o.w.calls = o'.w.calls

/-- The conclusion about one hydration: it throws what the mount throws; and without an exception, `Claims`. -/
def Ok (w : World) (p : Nat) (pre post : List Nat) (i0 : Inst E) (o : HOut E) (o' : Out E) : Prop :=
  o.err = o'.err ∧ (o.err = none → Claims w p pre post i0 o o')

theorem hits_ok {k : Tm E} {go : E → List Nat → World → HOut E} {go' : E → World → Out E} {m' : Nat}
    (hgo : ∀ σ (i0 : Inst E) pre post w w', Of .dom (strip k) σ i0 → Reg w .dom p pre post i0 → Hd w p post → w'.calls = w.calls →
      Ok w p pre post i0 (go σ (tops i0 ++ post) w) (go' σ w')) :
    ∀ (l : List (String × E)) (its done done' : List (String × Inst E)) (w w' : World), its.map (·.1) = l.map (·.1) → (∀ x ∈ l.zip its, Of .dom (strip k) x.1.2 x.2.2) →
      Reg w .dom p pre post (ofL (done ++ its)) → Hd w p post → w'.calls = w.calls → zeroL done = zeroL done' →
      let o := hits go l (tops (ofL its) ++ post) w
      let o' := arr go' .dom m' l [] done' w'
      o.err = o'.err ∧ (o.err = none → Step w .dom p pre post (ofL (done ++ its)) o.w (ofL (done ++ o.l)) ∧ o.rest = post ∧ Keep w o.w ∧
        (∀ n, (ids (ofL (done ++ its))).count n ≤ (ids (ofL (done ++ o.l))).count n) ∧ zeroL (done ++ o.l) = zeroL o'.l ∧ o.w.calls = o'.w.calls)
  | [], its, done, done', w, w', hk, _, g, _, hc, hz => by
    obtain rfl : its = [] := by simpa using hk
    exact ⟨rfl, fun _ => ⟨Step.refl g, rfl, .refl w, fun _ => Nat.le_refl _, by simp only [hits, arr, List.append_nil, List.nil_append]; exact hz, hc.symm⟩⟩
  | (key, σ) :: l, [], _, _, _, _, hk, _, _, _, _, _ => by simp at hk
  | (key, σ) :: l, (key', a) :: its, done, done', w, w', hk, hO, g, hh, hc, hz => by
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨rfl, hk⟩ := hk
    have hG := (good_append done ((key', a) :: its)).mp g.good
    have hI := fun (x : Inst E) => (ofL_append done ((key', x) :: its)).2.1
    have hX := fun (x : Inst E) => (ofL_append done ((key', x) :: its)).2.2
    have hT := fun (x : Inst E) => (ofL_append done ((key', x) :: its)).1
    have hI1 : ∀ (x : Inst E) n, (ids (ofL (done ++ (key', x) :: its))).count n = (ids x).count n + (ids (ofL done) ++ ids (ofL its)).count n := fun x n => by
      rw [hI]; simp only [ofL, ids, List.count_append]; omega
    have hX1 : ∀ (x : Inst E) c, (crs (ofL (done ++ (key', x) :: its))).count c = (crs x).count c + (crs (ofL done) ++ crs (ofL its)).count c := fun x n => by
      rw [hX]; simp only [ofL, crs, List.count_append]; omega
    have hU : ∀ n, (tops (ofL done)).count n + (tops (ofL its)).count n ≤ (ids (ofL done) ++ ids (ofL its)).count n := fun n => by
      have := tops_ids (ofL done) n; have := tops_ids (ofL its) n; simp only [List.count_append]; omega
    have g1 : Reg w .dom p (pre ++ tops (ofL done)) (tops (ofL its) ++ post) a := g.ctx hG.2.1 (by rw [hT]; simp [ofL, tops]) (hI1 a) hU
    obtain ⟨h1, h2⟩ := hgo σ a _ _ w w' (hO ((key', σ), (key', a)) (by simp)) g1 (hh.tops hG.2.2) hc
    have eT : tops (ofL ((key', a) :: its)) ++ post = tops a ++ (tops (ofL its) ++ post) := by simp [ofL, tops]
    rw [eT]
    unfold hits arr
    dsimp only [pull]
    rw [← h1]
    cases e : (go σ (tops a ++ (tops (ofL its) ++ post)) w).err with
    | some x => exact ⟨rfl, fun h => by cases h⟩
    | none =>
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 e
      generalize go σ (tops a ++ (tops (ofL its) ++ post)) w = o at c1 c2 c3 c4 c5 c6 ⊢
      have s1 : Step w .dom p pre post (ofL (done ++ (key', a) :: its)) o.w (ofL (done ++ (key', o.i) :: its)) :=
        Step.ctx (R := ids (ofL done) ++ ids (ofL its)) (X := crs (ofL done) ++ crs (ofL its)) g c1 (fun st' q1 q2 =>
          (good_append done ((key', o.i) :: its)).mpr ⟨hG.1.frame _ _ _ fun q n hn => q2 q n (by simp [hn]), q1, hG.2.2.frame _ _ _ fun q n hn => q2 q n (by simp [hn])⟩)
          (by rw [hT]; simp [ofL, tops]) (hI1 a) (hI1 o.i) (hX1 a) (hX1 o.i)
      have hL : ∀ x : List (String × Inst E), done ++ (key', o.i) :: x = (done ++ [(key', o.i)]) ++ x := fun x => by simp
      have g2 := s1.reg g
      have hh2 := hh.step g s1
      rw [hL] at g2
      have ih := hits_ok (m' := m') hgo l its (done ++ [(key', o.i)]) (done' ++ [(key', (go' σ w').i)]) o.w (go' σ w').w hk (fun x hx => hO x (by simp [hx])) g2 hh2 c6.symm
        (by rw [zeroL_append, zeroL_append, hz]; simp [zeroL, c5])
      dsimp only at ih ⊢
      rw [c2]
      generalize hits go l (tops (ofL its) ++ post) o.w = q at ih ⊢
      refine ⟨ih.1, fun hq => ?_⟩
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ih.2 hq
      rw [hL q.l]
      refine ⟨s1.trans g (by rw [hL its]; exact k1), k2, c3.trans k3 c1.le, fun n => ?_, k5, k6⟩
      have := k4 n; rw [← hL its] at this
      have h3 := hI1 a n; have h4 := hI1 o.i n; have := c4 n
      omega

/-- The marker at the end of a block, or of an element, is claimed after the content. -/
theorem closing_ok {o : HOut E} {m : Nat} {post : List Nat} (h : o.rest = m :: post) (he : o.err = none) (C : Nat → Inst E → Inst E) :
    closing o C = ⟨o.w, C m o.i, post, none⟩ := by
  unfold closing; rw [he, h]

/-- What an instance of a template is, by the form of the template. -/
def Form (r : Rd) (t : Tm E) (σ : E) (i : Inst E) : Prop := match t with
  | .nil => i = .nil
  | .seq x y => ∃ a b, i = .seq a b ∧ Of r x σ a ∧ Of r y σ b
  | .text e => ∃ n s, i = .text n s e ∧ e σ = .ok s
  | .elem name k => ∃ n m j, i = .elem n m name j ∧ Of r k σ j
  | .place g props k => g = r → ∃ j, i = .here props j ∧ Of r k (props σ) j
  | .cond c x y => ∃ m b j, i = .cond m b c x y j ∧ c σ = .ok b ∧ Of r (if b then x else y) σ j
  | .each items k => ∃ m l its, i = .each m items k (ofL its) ∧ items σ = .ok l ∧ (l.map (·.1)).Nodup ∧ its.map (·.1) = l.map (·.1) ∧
      ∀ x ∈ l.zip its, Of r k x.1.2 x.2.2
  | .bnd h arg f p k => h = ⟨false, false, false⟩ → ∃ m j, i = .bnd m h arg f p k .ok j .nil ∧ Of r k σ j
  | _ => True

theorem of_form {r : Rd} {t : Tm E} {σ : E} {i : Inst E} (h : Of r t σ i) : Form r t σ i := by
  cases h with
  | nil => exact rfl
  | seq _ _ _ _ a b h1 h2 => exact ⟨a, b, rfl, h1, h2⟩
  | text _ _ _ n s h => exact ⟨n, s, rfl, h⟩
  | elem _ _ _ _ n m j h => exact ⟨n, m, j, rfl, h⟩
  | here _ _ _ _ j h => exact fun _ => ⟨j, rfl, h⟩
  | cross c _ _ _ j h => exact fun e => absurd e h
  | cond _ b _ _ _ _ m j h1 h2 => exact ⟨m, b, j, rfl, h1, h2⟩
  | each _ _ _ _ m l its h1 h2 h3 h4 => exact ⟨m, l, its, rfl, h1, h2, h3, h4⟩
  | ok _ _ _ _ _ _ _ m j h => exact fun _ => ⟨m, j, rfl, h⟩
  | wait _ _ _ _ _ _ _ _ _ _ _ h => rintro rfl; cases h
  | failed _ _ _ _ _ _ _ _ _ _ h => rintro rfl; cases h
  | quiet _ _ _ _ _ _ _ _ _ _ h => rintro rfl; cases h
  | _ => trivial

/-- **Hydration** of the content that the server rendered in the region of `p`: for every template, scope and answer of the renderers. -/
theorem hyd_ok (P : Answers) (t : Tm E) : Calm P t → ∀ (σ : E) (a' : Nat) (p : Nat) (i0 : Inst E) (pre post : List Nat) (w w' : World), Of .dom (strip t) σ i0 →
    Reg w .dom p pre post i0 → Hd w p post → w'.calls = w.calls → Ok w p pre post i0 (hyd P t σ (tops i0 ++ post) w) (mk P t .dom σ a' w') := by
  induction t with
  | nil =>
    intro _ σ a' p i0 pre post w w' hO g _ hc
    obtain rfl := of_form hO
    exact ⟨rfl, fun _ => ⟨Step.refl g, rfl, .refl w, fun _ => Nat.le_refl _, rfl, hc.symm⟩⟩
  | seq x y ihx ihy =>
    intro hC σ a' p i0 pre post w w' hO g hh hc
    obtain ⟨a, b, rfl, ha, hb⟩ := of_form hO
    have hI : ∀ (u v : Inst E) n, (ids (Inst.seq u v)).count n = (ids u).count n + (ids v).count n := fun u v n => by simp only [ids, List.count_append]
    have hX : ∀ (u v : Inst E) n, (crs (Inst.seq u v)).count n = (crs u).count n + (crs v).count n := fun u v n => by simp only [crs, List.count_append]
    have g1 : Reg w .dom p (pre ++ []) (tops b ++ post) a := g.ctx (R := ids b) g.good.1 (by simp [tops]) (hI a b) (fun n => by have := tops_ids b n; simp; omega)
    obtain ⟨h1, h2⟩ := ihx hC.1 σ a' p a _ _ w w' ha g1 (hh.tops g.good.2) hc
    have eT : tops (Inst.seq a b) ++ post = tops a ++ (tops b ++ post) := by simp [tops]
    rw [eT]
    unfold hyd mk
    dsimp only
    rw [← h1]
    cases e : (hyd P x σ (tops a ++ (tops b ++ post)) w).err with
    | some e => exact ⟨rfl, fun h => by cases h⟩
    | none =>
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 e
      generalize hyd P x σ (tops a ++ (tops b ++ post)) w = o at c1 c2 c3 c4 c5 c6 ⊢
      have s1 : Step w .dom p pre post (.seq a b) o.w (.seq o.i b) := Step.ctx (R := ids b) (X := crs b) g c1
        (fun st' q1 q2 => ⟨q1, g.good.2.frame _ _ _ q2⟩) (by simp [tops]) (hI a b) (hI o.i b) (hX a b) (hX o.i b)
      have g2 := s1.reg g
      have g3 : Reg o.w .dom p (pre ++ tops o.i) ([] ++ post) b := g2.ctx (R := ids o.i) g2.good.2 (by simp [tops]) (fun n => by rw [hI]; omega) (fun n => by have := tops_ids o.i n; simp; omega)
      obtain ⟨k1, k2⟩ := ihy hC.2 σ a' p b _ _ o.w (mk P x .dom σ a' w').w hb g3 (hh.step g s1) c6.symm
      dsimp only
      rw [c2]
      refine ⟨k1, fun hq => ?_⟩
      obtain ⟨d1, d2, d3, d4, d5, d6⟩ := k2 hq
      simp only [List.nil_append] at d1 d2 d3 d4 d5 d6 ⊢
      generalize hyd P y σ (tops b ++ post) o.w = q at d1 d2 d3 d4 d5 d6 ⊢
      have s2 : Step o.w .dom p pre post (.seq o.i b) q.w (.seq o.i q.i) := Step.ctx (u := tops o.i) (v := []) (R := ids o.i) (X := crs o.i) g2 d1
        (fun st' q1 q2 => ⟨g2.good.1.frame _ _ _ q2, q1⟩) (by simp [tops]) (fun n => by rw [hI]; omega) (fun n => by rw [hI]; omega) (fun n => by rw [hX]; omega) (fun n => by rw [hX]; omega)
      exact ⟨s1.trans g s2, d2, c3.trans d3 c1.le, fun n => by have := c4 n; have := d4 n; rw [hI, hI]; omega, by simp only [zero, c5, d5], d6⟩
  | text e =>
    intro _ σ a' p i0 pre post w w' hO g _ hc
    obtain ⟨n, s, rfl, he⟩ := of_form hO
    have hG : w.st .dom n = some ⟨.text s, [], some p⟩ := g.good
    have hw : (w.on .dom (·.setText n s)).st = w.st := by
      funext q x
      rw [on_at]
      by_cases hq : q = .dom
      · subst hq
        by_cases hx : x = n
        · subst hx; simp [Store.setText, Store.upd, hG, Kind.withText]
        · simp [Store.setText, Store.upd, hx]
      · simp [hq]
    simp only [tops, List.cons_append, List.nil_append, hyd, mk, he, hG]
    exact ⟨rfl, fun _ => ⟨Step.forget g hw rfl rfl g.good rfl [] (by simp [ids]) (by simp [crs]), rfl, fun q x hx => by dsimp only; rw [hw]; exact Keep.refl w q x hx,
      fun _ => Nat.le_refl _, rfl, hc.symm⟩⟩
  | wait e => intro hC; exact hC.elim
  | elem name k ih =>
    intro hC σ a' p i0 pre post w w' hO g hh hc
    obtain ⟨n, m, i, rfl, hi⟩ := of_form hO
    obtain ⟨e1, e2, e3⟩ := g.good
    simp only [tops, List.cons_append, List.nil_append, hyd, e1]
    rw [ite_eq_left trivial]
    unfold mk
    dsimp only
    have key := fun (g : Reg w .dom n [] [m] i) (h : Anc w .dom n m) => ih hC σ (w'.next + 1) n i [] [m] w (w'.openElem .dom name a') hi g ⟨m, [], rfl, h⟩ hc
    have hs := elem_inner (w1 := (hyd P k σ (tops i ++ [m]) w).w) (j := (hyd P k σ (tops i ++ [m]) w).i) g
    have gin : Reg w .dom n [] [m] i ∧ Anc w .dom n m := by
      have hI : ∀ x, (ids (Inst.elem n m name i)).count x = (ids i).count x + ([n] ++ [m]).count x := fun x => by
        simp only [ids, show ([n, m] : List Nat) = [n] ++ [m] from rfl, List.count_append]; omega
      exact ⟨g.deep (R := [n] ++ [m]) e3 ⟨_, _, e1⟩ hI (fun x => by simp only [List.count_append, List.count_nil]; omega), _, _, e2⟩
    obtain ⟨h1, h2⟩ := key gin.1 gin.2
    rw [← h1]
    cases e : (hyd P k σ (tops i ++ [m]) w).err with
    | some x => exact ⟨by unfold closing; rw [e], fun h => by unfold closing at h; rw [e] at h; cases h⟩
    | none =>
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 e
      rw [closing_ok c2 e]
      exact ⟨rfl, fun _ => ⟨hs fun _ _ => c1, rfl, c3, fun x => by have := c4 x; simp only [ids, List.count_append]; omega, by simp only [zero, c5], c6⟩⟩
  | place gu props k ih =>
    intro hC σ a' p i0 pre post w w' hO g hh hc
    by_cases hg : gu = .dom
    · subst hg
      simp only [strip, ite_true] at hO
      obtain ⟨i, rfl, hi⟩ := of_form hO rfl
      obtain ⟨h1, h2⟩ := ih (hC rfl) (props σ) a' p i pre post w w' hi ⟨g.ex, g.good, g.cnt, g.lt⟩ hh hc
      have hp : place .dom .dom = .inPlace := (place_inPlace_iff _ _).mpr rfl
      unfold hyd mk
      rw [ite_eq_left rfl, hp]
      refine ⟨h1, fun h => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 h
      exact ⟨⟨c1.frame, c1.par, c1.good, c1.le, c1.led⟩, c2, c3, c4, by simp only [zero]; exact congrArg _ c5, c6⟩
    · simp only [strip, hg, ite_false] at hO
      obtain rfl := of_form hO
      obtain ⟨a, l, rfl, ha⟩ := hh
      have hs := mk_step P (.place gu props k) .dom p pre l a σ w g ha
      have hm := mk_sim P (.place gu props k) .dom σ a a' w w' hc.symm
      unfold hyd
      rw [ite_eq_right hg]
      simp only [tops, List.nil_append]
      exact ⟨hm.2.1, fun _ => ⟨hs, rfl, step_keep hs, fun n => by simp [ids], hm.1, hm.2.2⟩⟩
  | cond c x y ihx ihy =>
    intro hC σ a' p i0 pre post w w' hO g hh hc
    obtain ⟨m, b, i, rfl, hb, hi⟩ := of_form hO
    have hI : ∀ (x y : Tm E) (k : Inst E) n, (ids (Inst.cond m b c x y k)).count n = (ids k).count n + [m].count n := fun _ _ k n => by simp only [ids, List.count_append]; omega
    have g1 : Reg w .dom p (pre ++ []) ([m] ++ post) i := g.ctx (R := [m]) g.good.2 (by simp [tops]) (hI _ _ i) (by simp)
    rw [List.append_nil] at g1
    have hm : Hd w p ([m] ++ post) := ⟨m, post, rfl, _, _, g.good.1⟩
    have eT : tops (Inst.cond m b c (strip x) (strip y) i) ++ post = tops i ++ ([m] ++ post) := by simp [tops]
    have fin : ∀ (o : HOut E) (o' : Out E), Ok w p pre ([m] ++ post) i o o' → Ok w p pre post (.cond m b c (strip x) (strip y) i) (closing o fun m i => .cond m b c x y i)
        ⟨o'.w, .cond w'.next b c x y o'.i, o'.err⟩ := by
      intro o o' ⟨h1, h2⟩
      cases e : o.err with
      | some z => exact ⟨by unfold closing; rw [e, ← h1, e], fun h => by unfold closing at h; rw [e] at h; cases h⟩
      | none =>
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 e
        rw [closing_ok c2 e]
        refine ⟨by rw [← h1, e], fun _ => ⟨?_, rfl, c3, fun n => by have := c4 n; rw [hI, hI]; omega, by simp only [zero, c5], c6⟩⟩
        have s0 : Step w .dom p pre post (.cond m b c (strip x) (strip y) i) w (.cond m b c x y i) := Step.forget g rfl rfl rfl g.good rfl [] (by simp [ids]) (by simp [crs])
        exact s0.trans g (block_step (.cond m b c x y) (fun _ => True) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ _ a b => ⟨a, b⟩) (fun _ _ h => h) (s0.reg g) trivial fun _ _ => c1)
    rw [eT]
    unfold hyd mk
    rw [hb]
    cases b with
    | true => exact fin _ _ (ihx hC.1 σ w'.next p i pre _ w _ hi g1 hm hc)
    | false => exact fin _ _ (ihy hC.2 σ w'.next p i pre _ w _ hi g1 hm hc)
  | each items k ih =>
    intro hC σ a' p i0 pre post w w' hO g hh hc
    obtain ⟨m, l, its, rfl, hl, hn, hk, hx⟩ := of_form hO
    have hI : ∀ (t : Tm E) (k : Inst E) n, (ids (Inst.each m items t k)).count n = (ids k).count n + [m].count n := fun _ k n => by simp only [ids, List.count_append]; omega
    have g1 : Reg w .dom p (pre ++ []) ([m] ++ post) (ofL its) := g.ctx (R := [m]) g.good.2.2 (by simp [tops]) (hI _ _) (by simp)
    rw [List.append_nil] at g1
    have hm : Hd w p ([m] ++ post) := ⟨m, post, rfl, _, _, g.good.1⟩
    have eT : tops (Inst.each m items (strip k) (ofL its)) ++ post = tops (ofL its) ++ ([m] ++ post) := by simp [tops]
    obtain ⟨h1, h2⟩ := hits_ok (p := p) (pre := pre) (post := [m] ++ post) (k := k) (go := hyd P k) (go' := fun σ w'' => mk P k .dom σ w'.next w'') (m' := w'.next)
      (fun σ i0 pre post w w'' hO g hh hc => ih hC σ w'.next p i0 pre post w w'' hO g hh hc) l its [] [] w (w'.add .dom cm a') hk hx g1 hm hc rfl
    rw [eT]
    unfold hyd mk
    simp only [hl, hn, ite_true]
    generalize hits (hyd P k) l (tops (ofL its) ++ ([m] ++ post)) w = o at h1 h2 ⊢
    cases e : o.err with
    | some z => exact ⟨by unfold closing; dsimp only; rw [← h1, e], fun h => by unfold closing at h; cases h⟩
    | none =>
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 e
      rw [closing_ok (o := ⟨o.w, ofL o.l, o.rest, none⟩) c2 rfl]
      refine ⟨by rw [← h1, e], fun _ => ⟨?_, rfl, c3, fun n => by have := c4 n; simp only [List.nil_append] at this; dsimp only; rw [hI, hI]; omega,
        by simp only [zero, zero_ofL]; simp only [List.nil_append] at c5; rw [c5], c6⟩⟩
      have s0 : Step w .dom p pre post (.each m items (strip k) (ofL its)) w (.each m items k (ofL its)) := Step.forget g rfl rfl rfl g.good rfl [] (by simp [ids]) (by simp [crs])
      exact s0.trans g (block_step (.each m items k) Items (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ _ i a b => ⟨a, i, b⟩) (fun _ _ h => ⟨h.1, h.2.2⟩) (s0.reg g) (items_ofL _) fun _ _ => c1)
  | bnd h arg f pe k _ _ ih =>
    intro hC σ a' p i0 pre post w w' hO g hh hc
    obtain ⟨m, i, rfl, hi⟩ := of_form hO rfl
    obtain ⟨hp, ha, hC⟩ := hC
    have hI : ∀ (h : Props) (t j : Inst E → Tm E) (k : Inst E) n, (ids (Inst.bnd m h arg f pe (t k) .ok k .nil)).count n = (ids k).count n + [m].count n := fun _ _ _ k n => by
      simp only [ids, Shown.frag, List.count_append, List.count_nil]; omega
    have g1 : Reg w .dom p (pre ++ []) ([m] ++ post) i := g.ctx (R := [m]) g.good.2.1 (by simp [tops]) (hI _ (fun _ => strip k) (fun _ => k) i) (by simp)
    rw [List.append_nil] at g1
    have hm : Hd w p ([m] ++ post) := ⟨m, post, rfl, _, _, g.good.1⟩
    have eT : tops (Inst.bnd m ⟨false, false, false⟩ arg f pe (strip k) .ok i .nil) ++ post = tops i ++ ([m] ++ post) := by simp [tops]
    obtain ⟨h1, h2⟩ := ih hC σ w'.next p i pre _ w (w'.add .dom cm a') hi g1 hm hc
    rw [eT]
    unfold hyd mk
    dsimp only
    rw [← h1]
    cases e : (hyd P k σ (tops i ++ ([m] ++ post)) w).err with
    | some z =>
      have hn : h.able = false := by
        cases hb : h.able with
        | false => rfl
        | true => have := ha hb σ w'.next (w'.add .dom cm a'); rw [← h1, e] at this; cases this
      dsimp only
      unfold caught
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by unfold closing; rw [e], fun h => by unfold closing at h; rw [e] at h; cases h⟩
    | none =>
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 e
      rw [closing_ok c2 e]
      simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, fun _ => ⟨?_, rfl, c3, fun n => by have := c4 n; dsimp only; rw [hI _ (fun _ => strip k) (fun _ => k), hI _ (fun _ => k) (fun _ => k)]; omega,
        by simp only [zero, Shown.norm, c5], c6⟩⟩
      have s0 : Step w .dom p pre post (.bnd m ⟨false, false, false⟩ arg f pe (strip k) .ok i .nil) w (.bnd m h arg f pe k .ok i .nil) :=
        Step.forget g rfl rfl rfl g.good rfl [] (by simp [ids]) (by simp [crs])
      exact s0.trans g (block_step (fun j => .bnd m h arg f pe k .ok j .nil) (fun _ => True) (fun _ => rfl) (fun _ => by simp [ids, Shown.frag]) (fun _ => by simp [crs])
        (fun _ _ _ a b => ⟨a, b, rfl⟩) (fun _ _ h => ⟨h.1, h.2.1⟩) (s0.reg g) trivial fun _ _ => c1)

/-! ## renderer.server.hydrate -/

/-- **The server renders nothing for a custom renderer component** (renderer.server.hydrate, its premise): `strip` has no crossing. -/
theorem strip_plain {P' : Answers} (P : Answers) (t : Tm E) (hC : Calm P' t) : ∀ (σ : E) (a : Nat) (w : World), crs (mk P (strip t) .dom σ a w).i = [] := by
  induction t with
  | nil => intro σ a w; rfl
  | seq x y ihx ihy =>
    intro σ a w
    unfold strip mk
    dsimp only
    split
    · simp [crs, ihx hC.1]
    · simp [crs, ihx hC.1, ihy hC.2]
  | text e => intro σ a w; unfold strip mk; split <;> rfl
  | elem name k ih => intro σ a w; exact ih hC _ _ _
  | place g props k ih =>
    intro σ a w
    unfold strip
    by_cases hg : g = .dom
    · subst hg
      rw [ite_eq_left rfl]
      unfold mk
      rw [(place_inPlace_iff .dom .dom).mpr rfl]
      exact ih (hC rfl) _ _ _
    · rw [ite_eq_right hg]; rfl
  | cond c x y ihx ihy =>
    intro σ a w
    unfold strip mk
    dsimp only
    split
    · rfl
    · exact ihx hC.1 _ _ _
    · exact ihy hC.2 _ _ _
  | each items k ih =>
    intro σ a w
    unfold strip mk
    dsimp only
    split
    · rfl
    · split
      · have key : ∀ (l : List (String × E)) (m : Nat) (rem done : List (String × Inst E)) (w : World), (∀ x ∈ rem ++ done, crs x.2 = []) →
            ∀ x ∈ (arr (fun σ w' => mk P (strip k) .dom σ m w') .dom m l rem done w).l, crs x.2 = [] := by
          intro l m
          induction l with
          | nil => intro rem done w h; exact h
          | cons y l ihl =>
            obtain ⟨key, σ⟩ := y
            intro rem done w h
            unfold arr
            cases e : pull key rem with
            | some z =>
              obtain ⟨b, rem'⟩ := z
              obtain ⟨A, B, rfl, rfl⟩ := pull_eq key rem b rem' e
              refine ihl _ _ _ fun x hx => ?_
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (hx | hx) | hx | rfl
              · exact h x (by simp [hx])
              · exact h x (by simp [hx])
              · exact h x (by simp [hx])
              · exact h (key, b) (by simp)
            | none =>
              have h' : ∀ x ∈ rem ++ (done ++ [(key, (mk P (strip k) .dom σ m w).i)]), crs x.2 = [] := fun x hx => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with hx | hx | rfl
                · exact h x (by simp [hx])
                · exact h x (by simp [hx])
                · exact ih hC σ m w
              dsimp only
              split
              · exact h'
              · exact ihl _ _ _ h'
        have h2 := key (by assumption) w.next [] [] (w.add .dom cm a) (by simp)
        have : ∀ L : List (String × Inst E), (∀ x ∈ L, crs x.2 = []) → crs (ofL L) = [] := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons y L ih => intro h; simp only [ofL, crs, h y (by simp), ih fun x hx => h x (by simp [hx]), List.append_nil]
        exact this _ h2
      · rfl
  | wait _ => exact hC.elim
  | bnd h arg f pe k _ _ ih =>
    intro σ a w
    unfold strip mk
    dsimp only
    have := ih hC.2.2 σ w.next (w.add .dom cm a)
    split
    · unfold caught; simp [Props.able, crs, this]
    · simp [crs, this]

/-- **renderer.server.hydrate.** The server renders the DOM content `srv.i` of the template before `a`: nothing for the custom renderer
    components. Then `hyd` hydrates it, for every template (whose custom renderer components can have any content), scope and answers of the
    renderers. It throws what a mount throws, and without an exception:

    * the DOM content is hydrated as usual: every node of the server is claimed (it is a node of the instance), keeps its kind and its parent, and the
      siblings before and after the content are as before;
    * the result is the content of a mount `m` of the same template, in any other world: the same elements, texts and blocks, and at the same positions the same
      crossings with the same connections and contents (`zero`), which is the content of the template in the scope (`Of`);
    * the stores have it (`Good`), and every container has the nodes that it had, the start marker, the content of its crossing and the end marker (`Held`);
    * after any updates, the unmount removes all of it: the children of the parent are those of before, no node of before has changed, in any store; and
      every crossing ends exactly once, when its container has only the nodes of before and its node is removed (`Gone`). -/
theorem hydrate_custom (P P0 : Answers) {t : Tm E} (hC : Calm P t) (σ : E) {a : Nat} (h : Ready w .dom p (pre ++ a :: post)) (hs : (mk P0 (strip t) .dom σ a w).err = none)
    (a' : Nat) (w' : World) (hc : w'.calls = (mk P0 (strip t) .dom σ a w).w.calls) :
    let srv := mk P0 (strip t) .dom σ a w
    let o := hyd P t σ (tops srv.i ++ a :: post) srv.w
    let m := mk P t .dom σ a' w'
    o.err = m.err ∧ (m.err = none →
      (∀ n ∈ ids srv.i, n ∈ ids o.i) ∧ (∀ n, n < srv.w.next → ∃ L, o.w.st .dom n = withKids L (srv.w.st .dom n)) ∧
      o.w.st .dom p = withKids (pre ++ (tops o.i ++ a :: post)) (w.st .dom p) ∧ o.rest = a :: post ∧
      zero o.i = zero m.i ∧ Of .dom t σ m.i ∧ Good o.w.st .dom (some p) o.i ∧ (∀ x ∈ conts o.i, Held o.w.st x.1 x.2) ∧
      ∀ l : List E, let u := ups P .dom l o.i o.w
        let v := kill u.i .dom u.w
        (∀ q n, n < w.next → v.st q n = w.st q n) ∧ ∃ es, v.log = srv.w.log ++ es ∧
          (∀ c, c ∈ opened es → (closed es).count c = 1) ∧ ∃ D, ∀ c st, .gone c st ∈ es → Gone (closed es) D c st) := by
  dsimp only
  have g0 : Reg w .dom p pre (a :: post) (.nil : Inst E) := h.reg
  have s0 := mk_step P0 (strip t) .dom p pre post a σ w g0 h.anc
  have hO := mk_of P0 (strip t) .dom a σ w hs
  have g1 := s0.reg g0
  have ha : Hd (mk P0 (strip t) .dom σ a w).w p (a :: post) := ⟨a, post, rfl, s0.anc g0 h.anc (by simp)⟩
  obtain ⟨h1, h2⟩ := hyd_ok P t hC σ a' p _ pre (a :: post) _ w' hO g1 ha hc
  refine ⟨h1, fun hm => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2 (h1.trans hm)
  generalize hyd P t σ (tops (mk P0 (strip t) .dom σ a w).i ++ a :: post) (mk P0 (strip t) .dom σ a w).w = o at c1 c2 c3 c4 c5 c6 ⊢
  have s1 := s0.trans g0 c1
  refine ⟨fun n hn => ?_, fun n hn => c3 .dom n hn, s1.par, c2, c5, mk_of P t .dom a' σ w' hm, c1.good, good_conts _ _ _ c1.good, fun l => ?_⟩
  · have := c4 n; have := List.count_pos_iff.mpr hn; exact List.count_pos_iff.mp (by omega)
  · have g2 := c1.reg g1
    have s2 := ups_step P l o.i o.w g2
    have s3 := s2.trans g2 (kill_step (s2.reg g2))
    have s4 := c1.trans g1 s3
    have s5 := s0.trans g0 s4
    obtain ⟨es, e1, e2, _, _, D, _, e6⟩ := s4.ends g1
    refine ⟨fun q n hn => ?_, es, e1, fun c hc => (e2 c (.inr hc)).resolve_left (by simp [crs]), D, e6⟩
    by_cases hq : q = .dom ∧ n = p
    · obtain ⟨rfl, rfl⟩ := hq
      obtain ⟨K, x, e⟩ := h.ex
      rw [s5.par, e]; rfl
    · exact s5.frame q n hn (by simp [ids]) hq

/-- The crossings of the hydrated content are new, so each of them is one that the log of the hydration opened. -/
theorem hydrate_opens (P P0 : Answers) {t : Tm E} (hC : Calm P t) (σ : E) {a : Nat} (h : Ready w .dom p (pre ++ a :: post)) (hs : (mk P0 (strip t) .dom σ a w).err = none)
    (he : (hyd P t σ (tops (mk P0 (strip t) .dom σ a w).i ++ a :: post) (mk P0 (strip t) .dom σ a w).w).err = none) :
    let srv := mk P0 (strip t) .dom σ a w
    let o := hyd P t σ (tops srv.i ++ a :: post) srv.w
    ∃ es, o.w.log = srv.w.log ++ es ∧ ∀ c ∈ crs o.i, c ∈ opened es := by
  dsimp only
  have g0 : Reg w .dom p pre (a :: post) (.nil : Inst E) := h.reg
  have s0 := mk_step P0 (strip t) .dom p pre post a σ w g0 h.anc
  have hO := mk_of P0 (strip t) .dom a σ w hs
  have ha : Hd (mk P0 (strip t) .dom σ a w).w p (a :: post) := ⟨a, post, rfl, s0.anc g0 h.anc (by simp)⟩
  obtain ⟨_, h2⟩ := hyd_ok P t hC σ a p _ pre (a :: post) _ (mk P0 (strip t) .dom σ a w).w hO (s0.reg g0) ha rfl
  obtain ⟨D, es, e1, _, e3, _⟩ := (h2 he).step.led
  refine ⟨es, e1, fun c hc => ?_⟩
  have := e3 c
  rw [strip_plain P0 t hC σ a w] at this
  have := List.count_pos_iff.mpr hc
  simp only [List.count_nil] at *
  exact List.count_pos_iff.mp (by omega)

end

end SvelteElements.Pkg22CustomRenderers08.Hydrate
