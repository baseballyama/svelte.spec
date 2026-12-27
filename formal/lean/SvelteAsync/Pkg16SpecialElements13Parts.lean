/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-13: the parts of what a boundary shows.

  * `F.skel`, `T.skel`: the items of an instance and of a template, without their nodes, values and what is inside them. A creation without an exception gives an
    instance with the items of the template (`mk_skel`), and no walk changes them (`walk_skel`).
  * `Shown K i`: in every boundary of `i` that shows a failed snippet, the items after the number that `K` has for the reset function of the snippet are those of a
    snippet of this boundary. So `Pg.split` finds the failed snippet: `split_parts` in Pkg16SpecialElements13Reqs.lean.
  * `renew_ok`: a creation of the content by a reset function (`Pg.renew`) keeps a page well-formed.
-/
import SvelteAsync.Pkg16SpecialElements13Shape

namespace SvelteAsync.Pkg16SpecialElements13

open Pkg16SpecialElements12 hiding Task mount Reach

variable {σ V X : Type} {Old : Nat → List Nat → Prop}

/-! ## The two parts -/

theorem cut_app : ∀ (i : F σ V X) (n : Nat), (i.cut n).1.app (i.cut n).2 = i
  | i, 0 => by cases i <;> rfl
  | .nil, _ + 1 => rfl
  | .lit _ _ nx, n + 1 | .err _ _ nx, n + 1 | .text _ _ _ _ nx, n + 1 | .eff _ _ _ nx, n + 1 | .elem _ _ _ nx, n + 1 | .ife _ _ _ _ _ nx, n + 1
  | .bnd _ _ _ _ _ _ _ nx, n + 1 => by simp only [F.cut, F.app, cut_app nx n]

theorem app_nil : ∀ (i : F σ V X), i.app .nil = i
  | .nil => rfl
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx | .elem _ _ _ nx | .ife _ _ _ _ _ nx | .bnd _ _ _ _ _ _ _ nx => by simp only [F.app, app_nil nx]

/-- The parts of what a boundary shows, in the document in this order, are all that it shows. -/
theorem split_app (P : Pg σ V X) (m : Mode X) (k : F σ V X) : (P.split m k).1.app (P.split m k).2 = k := by
  cases m with
  | content => exact app_nil k
  | hold => rfl
  | failed a => exact cut_app k _

theorem cut_len : ∀ (i j : F σ V X), (i.app j).cut i.len = (i, j)
  | .nil, j => by cases j <;> rfl
  | .lit _ _ nx, j | .err _ _ nx, j | .text _ _ _ _ nx, j | .eff _ _ _ nx, j | .elem _ _ _ nx, j | .ife _ _ _ _ _ nx, j | .bnd _ _ _ _ _ _ _ nx, j => by
    simp only [F.app, F.len, F.cut, cut_len nx j]

theorem cut_zero (i : F σ V X) : i.cut 0 = (.nil, i) := by cases i <;> rfl

/-! ## Items -/

/-- An item of a template or an instance. -/
inductive Item (σ V X : Type) where
  | lit (s : String)
  | err
  | text (f : Fn σ V X)
  | eff (pre : Bool) (f : Fn σ V X)
  | elem (tag : String)
  | ife (c : σ → Except X Bool) (t : T σ V X)
  | bnd (p : Props σ X) (sn : Nat → T σ V X) (t : T σ V X)

/-- See the header. -/
def _root_.SvelteAsync.Pkg16SpecialElements12.F.skel : F σ V X → List (Item σ V X)
  | .nil => []
  | .lit _ s nx => .lit s :: nx.skel
  | .err _ _ nx => .err :: nx.skel
  | .text _ f _ _ nx => .text f :: nx.skel
  | .eff q f _ nx => .eff q f :: nx.skel
  | .elem _ t _ nx => .elem t :: nx.skel
  | .ife c t _ _ _ nx => .ife c t :: nx.skel
  | .bnd _ p sn t _ _ _ nx => .bnd p sn t :: nx.skel

/-- See the header. -/
def _root_.SvelteAsync.Pkg16SpecialElements12.T.skel : T σ V X → List (Item σ V X)
  | .nil => []
  | .lit s nx => .lit s :: nx.skel
  | .err nx => .err :: nx.skel
  | .text f nx => .text f :: nx.skel
  | .eff q f nx => .eff q f :: nx.skel
  | .elem t _ nx => .elem t :: nx.skel
  | .ife c k nx => .ife c k :: nx.skel
  | .bnd p sn k nx => .bnd p sn k :: nx.skel

theorem cut_skel : ∀ (i : F σ V X) (n : Nat), (i.cut n).2.skel = i.skel.drop n
  | i, 0 => by cases i <;> rfl
  | .nil, _ + 1 => rfl
  | .lit _ _ nx, n + 1 | .err _ _ nx, n + 1 | .text _ _ _ _ nx, n + 1 | .eff _ _ _ nx, n + 1 | .elem _ _ _ nx, n + 1 | .ife _ _ _ _ _ nx, n + 1
  | .bnd _ _ _ _ _ _ _ nx, n + 1 => by simp only [F.cut, F.skel, List.drop_succ_cons, cut_skel nx n]

/-- A template that is instantiated without an exception gives all its items (in a failed snippet, `a` are its arguments). -/
theorem mk_skel (env : σ) (a : Args X) : ∀ (t : T σ V X) (S : List Nat) (s : St V X), (mk env t S (some a) s).2.2 = none → (mk env t S (some a) s).2.1.skel = t.skel := by
  intro t
  induction t with
  | nil => intro S s _; rfl
  | lit _ nx ih | err nx ih => intro S s h; simp only [mk, F.skel, T.skel]; rw [ih S _ h]
  | text f nx ih =>
    intro S s h
    simp only [mk] at h ⊢
    split at h
    · cases h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
  | eff pre f nx ih =>
    intro S s h
    simp only [mk] at h ⊢
    split at h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
    · split at h
      · cases h
      · simp only [F.skel, T.skel]; rw [ih S _ h]
  | elem tag k nx _ ih =>
    intro S s h
    simp only [mk] at h ⊢
    split at h
    · cases h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
  | ife c k nx _ ih =>
    intro S s h
    simp only [mk] at h ⊢
    split at h
    · cases h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
    · split at h
      · cases h
      · simp only [F.skel, T.skel]; rw [ih S _ h]
  | bnd p sn k nx _ _ ih =>
    intro S s h
    simp only [mk] at h ⊢
    split at h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
    · split at h
      · next ha => rw [ite_eq_left ha]; simp only [F.skel, T.skel]; rw [ih S _ h]
      · cases h

theorem hy_skel (srv : Nat → Option X) (env : σ) (a : Args X) : ∀ (t : T σ V X) (S : List Nat) (s : St V X), (hy srv env t S (some a) s).2.2 = none →
    (hy srv env t S (some a) s).2.1.skel = t.skel := by
  intro t
  induction t with
  | nil => intro S s _; rfl
  | lit _ nx ih | err nx ih => intro S s h; simp only [hy, F.skel, T.skel]; rw [ih S _ h]
  | text f nx ih =>
    intro S s h
    simp only [hy] at h ⊢
    split at h
    · cases h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
  | eff pre f nx ih =>
    intro S s h
    simp only [hy] at h ⊢
    split at h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
    · split at h
      · cases h
      · simp only [F.skel, T.skel]; rw [ih S _ h]
  | elem tag k nx _ ih =>
    intro S s h
    simp only [hy] at h ⊢
    split at h
    · cases h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
  | ife c k nx _ ih =>
    intro S s h
    simp only [hy] at h ⊢
    split at h
    · cases h
    · simp only [F.skel, T.skel]; rw [ih S _ h]
    · split at h
      · cases h
      · simp only [F.skel, T.skel]; rw [ih S _ h]
  | bnd p sn k nx _ _ ih =>
    intro S s h
    simp only [hy] at h ⊢
    split at h
    · split at h
      · cases h
      · simp only [F.skel, T.skel]; rw [ih S _ h]
    · split at h
      · simp only [F.skel, T.skel]; rw [ih S _ h]
      · split at h
        · next ha => rw [ite_eq_left ha]; simp only [F.skel, T.skel]; rw [ih S _ h]
        · cases h

/-! ## The failed snippets of an instance -/

/-- A boundary with the snippets `sn` that is in the state `m` and shows `k`: if it shows a failed snippet, `K` has a number for the reset function of the snippet, and the items of `k` after this number are
    those of a snippet (`failed` was no snippet in the last case, which only hydration gives; the boundary then shows nothing). -/
def Fits (K : List (Nat × Nat)) (sn : Nat → T σ V X) (m : Mode X) (k : F σ V X) : Prop :=
  ∀ a, m = .failed a → ∃ n, K.lookup a.2 = some n ∧ ((∃ j, k.skel.drop n = (sn j).skel) ∨ k = .nil)

/-- See the header. -/
def Shown (K : List (Nat × Nat)) : F σ V X → Prop
  | .nil => True
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => Shown K nx
  | .elem _ _ k nx | .ife _ _ _ _ k nx => Shown K k ∧ Shown K nx
  | .bnd _ _ sn _ _ m k nx => Fits K sn m k ∧ Shown K k ∧ Shown K nx

theorem fits_content {K : List (Nat × Nat)} {sn : Nat → T σ V X} {k : F σ V X} : Fits K sn .content k := fun _ h => by cases h
theorem fits_hold {K : List (Nat × Nat)} {sn : Nat → T σ V X} {k : F σ V X} : Fits K sn .hold k := fun _ h => by cases h

theorem fits_more {K : List (Nat × Nat)} (L : List (Nat × Nat)) {sn : Nat → T σ V X} {m : Mode X} {k : F σ V X} (h : Fits K sn m k) : Fits (K ++ L) sn m k := fun a ha => by
  obtain ⟨n, h1, h2⟩ := h a ha
  exact ⟨n, by rw [List.lookup_append, h1]; rfl, h2⟩

theorem shown_more {K : List (Nat × Nat)} (L : List (Nat × Nat)) : ∀ {i : F σ V X}, Shown K i → Shown (K ++ L) i
  | .nil, _ => trivial
  | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => shown_more L (i := nx) h
  | .elem _ _ _ _, h | .ife _ _ _ _ _ _, h => ⟨shown_more L h.1, shown_more L h.2⟩
  | .bnd _ _ _ _ _ _ _ _, h => ⟨fits_more L h.1, shown_more L h.2.1, shown_more L h.2.2⟩

theorem shown_app {K : List (Nat × Nat)} : ∀ {i j : F σ V X}, Shown K (i.app j) ↔ Shown K i ∧ Shown K j
  | .nil, _ => by simp [F.app, Shown]
  | .lit _ _ nx, _ | .err _ _ nx, _ | .text _ _ _ _ nx, _ | .eff _ _ _ nx, _ => shown_app (i := nx)
  | .elem _ _ _ nx, _ | .ife _ _ _ _ _ nx, _ | .bnd _ _ _ _ _ _ _ nx, _ => by simp only [F.app, Shown, shown_app (i := nx), and_assoc]

/-- A new instance shows no failed snippet. -/
theorem mk_shown (K : List (Nat × Nat)) (env : σ) (ev : Option (Args X)) : ∀ (t : T σ V X) (S : List Nat) (s : St V X), Shown K (mk env t S ev s).2.1 := by
  intro t
  induction t with
  | nil => intro S s; trivial
  | lit _ nx ih => intro S s; exact ih S _
  | err nx ih =>
    intro S s
    cases ev with
    | none => exact ih S _
    | some a => exact ih S _
  | text f nx ih =>
    intro S s
    simp only [mk]
    split
    · trivial
    · exact ih S _
  | eff pre f nx ih =>
    intro S s
    simp only [mk]
    split
    · exact ih S _
    · split
      · trivial
      · exact ih S _
  | elem tag k nx ihk ih =>
    intro S s
    have h1 := ihk S s.next
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨h1, trivial⟩
    · exact ⟨h1, ih S _⟩
  | ife c k nx ihk ih =>
    intro S s
    have h1 := ihk S s
    simp only [mk]
    split
    · trivial
    · exact ⟨trivial, ih S _⟩
    · split <;> rename_i he <;> rw [he] at h1
      · trivial
      · exact ⟨h1, ih S _⟩
  | bnd p sn k nx _ ihk ih =>
    intro S s
    have h1 := ihk (s.n :: S) s.next
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨fits_content, h1, ih S _⟩
    · split
      · exact ⟨fits_hold, trivial, ih S _⟩
      · trivial

/-- What the hydration shows, with the number 0 for the reset function of every failed snippet in it. -/
theorem hy_shown (srv : Nat → Option X) (env : σ) {K : List (Nat × Nat)} : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X),
    (∀ q ∈ fails (hy srv env t S ev s).2.1, K.lookup q.2.2 = some 0) → Shown K (hy srv env t S ev s).2.1 := by
  intro t
  induction t with
  | nil => intro S ev s _; trivial
  | lit _ nx ih => intro S ev s h; exact ih S ev _ h
  | err nx ih =>
    intro S ev s h
    cases ev with
    | none => exact ih S _ _ h
    | some a => exact ih S _ _ h
  | text f nx ih =>
    intro S ev s h
    simp only [hy] at h ⊢
    split
    · trivial
    · next he => rw [he] at h; exact ih S ev _ h
  | eff pre f nx ih =>
    intro S ev s h
    cases pre with
    | false => exact ih S ev _ h
    | true =>
      simp only [hy] at h ⊢
      split
      · trivial
      · next he => rw [he] at h; exact ih S ev _ h
  | elem tag k nx ihk ih =>
    intro S ev s h
    have h1 := ihk S ev s.next
    simp only [hy] at h ⊢
    generalize hy srv env k S ev s.next = r at h h1 ⊢
    obtain ⟨s', k', _ | y⟩ := r
    · exact ⟨h1 fun q hq => h q (List.mem_append_left _ hq), ih S ev _ fun q hq => h q (List.mem_append_right _ hq)⟩
    · exact ⟨h1 fun q hq => h q (List.mem_append_left _ hq), trivial⟩
  | ife c k nx ihk ih =>
    intro S ev s h
    simp only [hy] at h ⊢
    generalize c env = e at h ⊢
    obtain y | _ | _ := e
    · trivial
    · exact ⟨trivial, ih S ev _ fun q hq => h q (List.mem_append_right _ hq)⟩
    · have h1 := ihk S ev s
      simp only at h ⊢
      generalize hy srv env k S ev s = r at h h1 ⊢
      obtain ⟨s', k', _ | y⟩ := r
      · exact ⟨h1 fun q hq => h q (List.mem_append_left _ hq), ih S ev _ fun q hq => h q (List.mem_append_right _ hq)⟩
      · trivial
  | bnd p sn k nx ihs ihk ih =>
    intro S ev s h
    simp only [hy] at h ⊢
    generalize srv s.n = o at h ⊢
    obtain _ | v := o
    · have h1 := ihk (s.n :: S) ev s.next
      simp only at h ⊢
      generalize hy srv env k (s.n :: S) ev s.next = r at h h1 ⊢
      obtain ⟨s', k', _ | y⟩ := r
      · exact ⟨fits_content, h1 fun q hq => h q (by simp only [fails, List.nil_append]; exact List.mem_append_left _ hq),
          ih S ev _ fun q hq => h q (by simp only [fails, List.nil_append]; exact List.mem_append_right _ hq)⟩
      · simp only at h ⊢
        split
        · next ha =>
          rw [ite_eq_left ha] at h
          exact ⟨fits_hold, trivial, ih S ev _ fun q hq => h q (by simpa [fails] using hq)⟩
        · trivial
    · simp only at h ⊢
      generalize p.failed env = pf at h ⊢
      have none_case : ∀ u : St V X, (∀ q ∈ fails (F.bnd s.n p sn k ev (.failed (v, s.n + 1)) .nil (hy srv env nx S ev u).2.1), K.lookup q.2.2 = some 0) →
          Shown K (F.bnd s.n p sn k ev (.failed (v, s.n + 1)) .nil (hy srv env nx S ev u).2.1) := fun u h =>
        ⟨fun a ha => by cases ha; exact ⟨0, h (s.n, v, s.n + 1) (by simp [fails]), .inr rfl⟩, trivial, ih S ev _ fun q hq => h q (by simp [fails, hq])⟩
      cases pf with
      | falsy => exact none_case _ h
      | junk => exact none_case _ h
      | snip j =>
        have h1 := ihs j (s.n :: S) (some (v, s.n + 1)) s.next.next
        have h2 := hy_skel srv env (v, s.n + 1) (sn j) (s.n :: S) s.next.next
        simp only at h ⊢
        generalize hy srv env (sn j) (s.n :: S) (some (v, s.n + 1)) s.next.next = r at h h1 h2 ⊢
        obtain ⟨s', k', _ | y⟩ := r
        · exact ⟨fun a ha => by cases ha; exact ⟨0, h (s.n, v, s.n + 1) (by simp [fails]), .inl ⟨j, h2 rfl⟩⟩, h1 fun q hq => h q (by simp [fails, hq]),
            ih S ev _ fun q hq => h q (by simp [fails, hq])⟩
        · trivial

/-! ## Boundaries by their number -/

theorem shown_look {K : List (Nat × Nat)} {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, Shown K i → look b i S = some d → Fits K d.sn d.m d.k ∧ Shown K d.k
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hf, h | .err _ _ nx, _, _, hf, h | .text _ _ _ _ nx, _, _, hf, h | .eff _ _ _ nx, _, _, hf, h => shown_look (i := nx) hf h
  | .elem _ _ k nx, S, d, hf, h | .ife _ _ _ _ k nx, S, d, hf, h => by
    simp only [look, Option.or_eq_some_iff] at h
    exact h.elim (shown_look hf.1) fun h => shown_look hf.2 h.2
  | .bnd c p sn t ev m0 k nx, S, d, hf, h => by
    simp only [look] at h
    split at h
    · cases h; exact ⟨hf.1, hf.2.1⟩
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · have := shown_look hf.2.1 h; exact this
      · exact shown_look hf.2.2 h

theorem put_skel {b : Nat} {m : Mode X} {k' : F σ V X} : ∀ (i : F σ V X), (put b m k' i).skel = i.skel
  | .nil => rfl
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx | .elem _ _ _ nx | .ife _ _ _ _ _ nx => by simp only [put, F.skel, put_skel nx]
  | .bnd c _ _ _ _ _ _ nx => by simp only [put]; split <;> simp only [F.skel, put_skel nx]

/-- `put` keeps `Shown`, if what is put fits every boundary with the number `b` (there is one, `look`). -/
theorem shown_put {K : List (Nat × Nat)} {b : Nat} {m : Mode X} {k' : F σ V X} (hk : Shown K k') : ∀ {i : F σ V X} {S : List Nat}, i.bids.Nodup → Shown K i →
    (∀ d, look b i S = some d → Fits K d.sn m k') → Shown K (put b m k' i)
  | .nil, _, _, _, _ => trivial
  | .lit _ _ nx, _, hn, h, hd | .err _ _ nx, _, hn, h, hd | .text _ _ _ _ nx, _, hn, h, hd | .eff _ _ _ nx, _, hn, h, hd => shown_put hk (i := nx) hn h hd
  | .elem _ _ k nx, S, hn, h, hd | .ife _ _ _ _ k nx, S, hn, h, hd => by
    obtain ⟨n1, n2, hx⟩ := List.nodup_append.1 hn
    refine ⟨shown_put hk (S := S) n1 h.1 fun d h1 => hd d (by simp only [look, h1, Option.some_or]), shown_put hk (S := S) n2 h.2 fun d h1 => hd d ?_⟩
    have : look b k S = none := look_none.2 fun hc => hx b hc b (look_mem h1) rfl
    simp only [look, this, Option.none_or, h1]
  | .bnd c p sn t ev m0 k nx, S, hn, h, hd => by
    obtain ⟨n0, n2, hx⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [put]
    split
    · next hc =>
      subst hc
      have h1 : c ∉ nx.bids := fun hb => hx c (List.mem_cons_self ..) c hb rfl
      rw [put_absent h1]
      exact ⟨hd ⟨p, sn, t, ev, m0, k, S, []⟩ (by simp only [look, ite_true]), hk, h.2.2⟩
    · next hc =>
      have hb : ∀ {d}, look b nx S = some d → look b k (c :: S) = none := fun h1 => look_none.2 fun hc => hx b (List.mem_cons_of_mem _ hc) b (look_mem h1) rfl
      refine ⟨fun a ha => ?_, shown_put hk (S := c :: S) (List.nodup_cons.1 n0).2 h.2.1 fun d h1 => ?_, shown_put hk (S := S) n2 h.2.2 fun d h1 => hd d ?_⟩
      · obtain ⟨n, h1, h2⟩ := h.1 a ha
        refine ⟨n, h1, ?_⟩
        rcases h2 with ⟨j, h2⟩ | rfl
        · exact .inl ⟨j, by rw [put_skel]; exact h2⟩
        · exact .inr rfl
      · exact hd { d with E := d.E ++ [(c, p)] } (by simp only [look, ite_eq_right hc, h1, Option.map_some, Option.some_or])
      · simp only [look, ite_eq_right hc, hb h1, Option.map_none, Option.none_or, h1]

/-- The boundaries around a boundary, inside those around the instance. -/
theorem look_S {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d → ∀ c ∈ d.S, c ∈ S ∨ c ∈ i.bids
  | .nil, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, h | .err _ _ nx, _, _, h | .text _ _ _ _ nx, _, _, h | .eff _ _ _ nx, _, _, h => look_S (i := nx) h
  | .elem _ _ k nx, S, d, h | .ife _ _ _ _ k nx, S, d, h => by
    simp only [look, Option.or_eq_some_iff] at h
    intro c hc
    rcases h with h | ⟨_, h⟩
    · exact (look_S h c hc).imp id fun h => List.mem_append_left _ h
    · exact (look_S h c hc).imp id fun h => List.mem_append_right _ h
  | .bnd e p sn t ev m0 k nx, S, d, h => by
    simp only [look] at h
    intro c hc
    split at h
    · cases h; exact .inl hc
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · rcases look_S h c hc with h1 | h1
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inr (by simp [F.bids])
          · exact .inl h1
        · exact .inr (by simp [F.bids, h1])
      · exact (look_S h c hc).imp id fun h => by simp [F.bids, h]

/-- The nodes and runs of an instance: those of boundary `b`, and the others. -/
theorem at_split {b : Nat} {m : Mode X} {k' : F σ V X} {q : Bool} {n : Nat} {T : List Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d →
    (At (put b m k' i) S q n T ↔ At k' (b :: d.S) q n T ∨ At (put b .hold .nil i) S q n T)
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, S, d, hn, h | .err _ _ nx, S, d, hn, h | .text _ _ _ _ nx, S, d, hn, h | .eff _ _ (some (_, _, _)) nx, S, d, hn, h => by
    have := at_split (m := m) (k' := k') (q := q) (n := n) (T := T) (i := nx) hn h
    simp only [put, At, this]
    exact or_left_comm
  | .eff _ _ none nx, S, d, hn, h => at_split (i := nx) hn h
  | .elem _ _ k nx, S, d, hn, h | .ife _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, hx⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [put, At]
    rcases h with h | ⟨h0, h⟩
    · have hb : b ∉ nx.bids := fun hb => hx b (look_mem h) b hb rfl
      rw [put_absent hb, put_absent hb, at_split (m := m) (k' := k') n1 h]
      grind
    · have hb := look_none.1 h0
      rw [put_absent hb, put_absent hb, at_split (m := m) (k' := k') n2 h]
      grind
  | .bnd c p sn t ev m0 k nx, S, d, hn, h => by
    obtain ⟨n0, n2, hx⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [look] at h
    simp only [put]
    split at h
    · next hc =>
      cases h; subst hc
      have hb : c ∉ nx.bids := fun hb => hx c (List.mem_cons_self ..) c hb rfl
      simp only [ite_true, At, put_absent hb, false_or]
    · next hc =>
      simp only [ite_eq_right hc, At]
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff, Option.map_eq_none_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨h0, h⟩
      · have hb : b ∉ nx.bids := fun hb => hx b (List.mem_cons_of_mem _ (look_mem h)) b hb rfl
        rw [put_absent hb, put_absent hb, at_split (m := m) (k' := k') (List.nodup_cons.1 n0).2 h]
        grind
      · have hb := look_none.1 h0
        rw [put_absent hb, put_absent hb, at_split (m := m) (k' := k') n2 h]
        grind

/-- Nothing is inside boundary `b` when it shows nothing. -/
theorem at_empty {b : Nat} {q : Bool} {n : Nat} {T : List Nat} : ∀ {i : F σ V X} {S : List Nat}, i.bids.Nodup → b ∉ S → At (put b .hold .nil i) S q n T → b ∉ T
  | .nil, _, _, _, h => h.elim
  | .lit _ _ nx, S, hn, hS, h | .err _ _ nx, S, hn, hS, h | .text _ _ _ _ nx, S, hn, hS, h | .eff _ _ (some (_, _, _)) nx, S, hn, hS, h => by
    rcases h with ⟨_, _, rfl⟩ | h
    · exact hS
    · exact at_empty (i := nx) hn hS h
  | .eff _ _ none nx, S, hn, hS, h => at_empty (i := nx) hn hS h
  | .elem _ _ k nx, S, hn, hS, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    rcases h with ⟨_, _, rfl⟩ | h | h
    · exact hS
    · exact at_empty n1 hS h
    · exact at_empty n2 hS h
  | .ife _ _ _ _ k nx, S, hn, hS, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    rcases h with h | h
    · exact at_empty n1 hS h
    · exact at_empty n2 hS h
  | .bnd c p sn t ev m0 k nx, S, hn, hS, h => by
    obtain ⟨n0, n2, _⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [put] at h
    split at h
    · rcases h with h | h
      · exact h.elim
      · exact at_empty n2 hS h
    · next hc =>
      rcases h with h | h
      · exact at_empty (List.nodup_cons.1 n0).2 (by simp only [List.mem_cons, not_or]; exact ⟨fun e => hc e.symm, hS⟩) h
      · exact at_empty n2 hS h

/-- The boundaries of an instance after boundary `b` shows something else. -/
theorem grow_put {b n n' : Nat} {m : Mode X} {k' : F σ V X} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → (∀ c ∈ i.bids, c < n) → look b i S = some d →
    Grow n n' d.k.bids k'.bids → Grow n n' i.bids (put b m k' i).bids
  | .nil, _, _, _, _, h, _ => by simp [look] at h
  | .lit _ _ nx, _, _, hn, hl, h, g | .err _ _ nx, _, _, hn, hl, h, g | .text _ _ _ _ nx, _, _, hn, hl, h, g | .eff _ _ _ nx, _, _, hn, hl, h, g => grow_put (i := nx) hn hl h g
  | .elem _ _ k nx, S, d, hn, hl, h, g | .ife _ _ _ _ k nx, S, d, hn, hl, h, g => by
    obtain ⟨n1, n2, hx⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [put, F.bids]
    rcases h with h | ⟨h0, h⟩
    · rw [put_absent fun hb => hx b (look_mem h) b hb rfl]
      exact (grow_put n1 (fun c hc => hl c (List.mem_append_left _ hc)) h g).app (.refl n2) hn hl
    · rw [put_absent (look_none.1 h0)]
      exact Grow.app (.refl n1) (grow_put n2 (fun c hc => hl c (List.mem_append_right _ hc)) h g) hn hl
  | .bnd c p sn t ev m0 k nx, S, d, hn, hl, h, g => by
    obtain ⟨n0, n2, hx⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    obtain ⟨nc, n1⟩ := List.nodup_cons.1 n0
    simp only [look] at h
    simp only [put]
    have hc' : c < n := hl c (by simp [F.bids])
    split at h
    · next hc =>
      cases h; subst hc
      simp only [ite_true, F.bids]
      rw [put_absent fun hb => hx c (List.mem_cons_self ..) c hb rfl]
      exact (g.cons nc hc').app (.refl n2) hn hl
    · next hc =>
      simp only [ite_eq_right hc, F.bids]
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff, Option.map_eq_none_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨h0, h⟩
      · rw [put_absent fun hb => hx b (List.mem_cons_of_mem _ (look_mem h)) b hb rfl]
        exact ((grow_put n1 (fun c hc => hl c (by simp [F.bids, hc])) h g).cons nc hc').app (.refl n2) hn hl
      · rw [put_absent (look_none.1 h0)]
        exact Grow.app (.refl n0) (grow_put n2 (fun c hc => hl c (by simp [F.bids, hc])) h g) hn hl

theorem from_nd {t0 : T σ V X} {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, From t0 i → look b i S = some d → From t0 d.k ∧ Part t0 d.t
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hf, h | .err _ _ nx, _, _, hf, h | .text _ _ _ _ nx, _, _, hf, h | .eff _ _ _ nx, _, _, hf, h => from_nd (i := nx) hf h
  | .elem _ _ k nx, S, d, hf, h => by
    simp only [look, Option.or_eq_some_iff] at h
    exact h.elim (from_nd hf.1) fun h => from_nd hf.2 h.2
  | .ife _ _ _ _ k nx, S, d, hf, h => by
    simp only [look, Option.or_eq_some_iff] at h
    exact h.elim (from_nd hf.2.1) fun h => from_nd hf.2.2 h.2
  | .bnd c p sn t ev m0 k nx, S, d, hf, h => by
    simp only [look] at h
    split at h
    · cases h; exact ⟨hf.2.1, hf.1.2.1⟩
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · have := from_nd hf.2.1 h; exact this
      · exact from_nd hf.2.2 h

theorem from_put {t0 : T σ V X} {b : Nat} {m : Mode X} {k' : F σ V X} (hk : From t0 k') : ∀ {i : F σ V X}, From t0 i → From t0 (put b m k' i)
  | .nil, _ => trivial
  | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => from_put hk (i := nx) h
  | .elem _ _ _ _, h => ⟨from_put hk h.1, from_put hk h.2⟩
  | .ife _ _ _ _ _ _, h => ⟨h.1, from_put hk h.2.1, from_put hk h.2.2⟩
  | .bnd c _ _ _ _ _ _ _, h => by
    simp only [put]
    split
    · exact ⟨h.1, hk, from_put hk h.2.2⟩
    · exact ⟨h.1, from_put hk h.2.1, from_put hk h.2.2⟩

theorem from_app_left {t0 : T σ V X} : ∀ {i j : F σ V X}, From t0 (i.app j) → From t0 i
  | .nil, _, _ => trivial
  | .lit _ _ nx, _, h | .err _ _ nx, _, h | .text _ _ _ _ nx, _, h | .eff _ _ _ nx, _, h => from_app_left (i := nx) h
  | .elem _ _ _ _, _, h => ⟨h.1, from_app_left h.2⟩
  | .ife _ _ _ _ _ _, _, h | .bnd _ _ _ _ _ _ _ _, _, h => ⟨h.1, h.2.1, from_app_left h.2.2⟩

/-! ## A reset function creates the content -/

/-- `Pg.renew` keeps a page well-formed, with new numbers for new boundaries, and keeps the template and the failed snippets of the other boundaries. -/
theorem renew_ok {P : Pg σ V X} (h : P.pg.WFo Old) (b : Nat) : OkO Old P.pg (P.renew b) := by
  simp only [Pg.renew]
  split
  · exact .refl h
  · next d hd =>
    have hs := split_app P d.m d.k
    generalize P.split d.m d.k = q at hs ⊢
    obtain ⟨a, z⟩ := q
    simp only at hs ⊢
    have hb := look_mem hd
    have hi : ∀ {m k'} {s : St V X}, Inv Old s (fun q n T => At k' (b :: d.S) q n T ∨ At (put b .hold .nil P.pg.root) [] q n T) → Inv Old s (At (put b m k' P.pg.root) []) :=
      fun h1 => h1.congr fun q n T => (at_split h.nodup hd).symm
    have h1 : Inv Old P.pg.st (fun q n T => At z (b :: d.S) q n T ∨ At a (b :: d.S) q n T ∨ At (put b .hold .nil P.pg.root) [] q n T) := by
      refine h.inv.congr fun q n T => ?_
      have := at_split (m := d.m) (k' := d.k) (q := q) (n := n) (T := T) h.nodup hd
      rw [put_look h.nodup hd, ← hs, at_app] at this
      rw [this]
      grind
    have hS : ∀ c ∈ b :: d.S, c < (P.pg.st.kill z).n := fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.lt _ hb
      · exact h.lt _ ((look_S hd c hc).resolve_left (by simp))
    obtain ⟨h2, h3⟩ := mk_inv P.pg.env d.t (b :: d.S) d.ev _ _ h1.kill hS
    have hdk : d.k.bids = a.bids ++ z.bids := by rw [← hs, bids_app]
    have hn : (put b d.m d.k P.pg.root).bids = P.pg.root.bids := by rw [put_look h.nodup hd]
    have hkn : d.k.bids.Nodup ∧ ∀ c ∈ d.k.bids, c < P.pg.st.n := by
      have key : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d → d.k.bids.Sublist i.bids := by
        intro i
        induction i with
        | nil => intro S d h; simp [look] at h
        | lit _ _ nx ih | err _ _ nx ih | text _ _ _ _ nx ih | eff _ _ _ nx ih => intro S d h; exact ih h
        | elem _ _ k nx ihk ih | ife _ _ _ _ k nx ihk ih =>
          intro S d h
          simp only [look, Option.or_eq_some_iff] at h
          rcases h with h | ⟨_, h⟩
          · exact (ihk h).trans (List.sublist_append_left ..)
          · exact (ih h).trans (List.sublist_append_right ..)
        | bnd c p sn t ev m0 k nx ihk ih =>
          intro S d h
          simp only [look] at h
          split at h
          · cases h; exact ((List.sublist_append_left k.bids nx.bids).cons c)
          · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
            rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
            · exact ((ihk h).trans (List.sublist_append_left k.bids nx.bids)).cons c
            · exact ((ih h).trans (List.sublist_append_right k.bids nx.bids)).cons c
      exact ⟨(key hd).nodup h.nodup, fun c hc => h.lt c ((key hd).subset hc)⟩
    have ga : Grow P.pg.st.n P.pg.st.n d.k.bids a.bids := by
      rw [hdk] at hkn ⊢
      exact ⟨Nat.le_refl _, (List.nodup_append.1 hkn.1).1, fun c hc => .inl (List.mem_append_left _ hc)⟩
    split
    · next s' k' he =>
      rw [he] at h2 h3
      have g : Grow P.pg.st.n s'.n d.k.bids (a.app k').bids := by
        rw [bids_app, hdk]
        rw [hdk] at hkn
        have g1 : Grow P.pg.st.n P.pg.st.n a.bids a.bids := .refl (List.nodup_append.1 hkn.1).1
        have g2 : Grow P.pg.st.n s'.n z.bids k'.bids := ⟨h3.le, h3.nodup, fun c hc => .inr ((h3.mem c hc).resolve_left (by simp))⟩
        exact g1.app g2 hkn.1 hkn.2
      have g' := grow_put (m := .content) h.nodup h.lt hd g
      refine ⟨⟨hi (h2.congr fun q n T => by rw [at_app]; grind), g'.nodup, fun c hc => ?_⟩, g'⟩
      rcases g'.mem c hc with h4 | h4
      · exact Nat.lt_of_lt_of_le (h.lt c h4) g'.le
      · exact h4.2
    · next s' k' y he =>
      rw [he] at h2 h3
      have hle : P.pg.st.n ≤ s'.n := h3.le
      split
      · have g : Grow P.pg.st.n (s'.n + 1) d.k.bids (F.nil : F σ V X).bids := .nil (Nat.le_succ_of_le hle)
        have g' := grow_put (m := .hold) h.nodup h.lt hd g
        have h4 := h2.kill.kill.take (b := b) (Nat.lt_of_lt_of_le (h.lt b hb) hle) (fun q n T => at_empty h.nodup (by simp)) y (d.p.failed P.pg.env)
        refine ⟨⟨h4, g'.nodup, fun c hc => ?_⟩, g'⟩
        rcases g'.mem c hc with h4 | h4
        · exact Nat.lt_of_lt_of_le (h.lt c h4) g'.le
        · exact h4.2
      · have g : Grow P.pg.st.n s'.n d.k.bids a.bids := ⟨hle, ga.nodup, fun c hc => (ga.mem c hc).imp id fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 hle⟩⟩
        have g' := fun m => grow_put (m := m) h.nodup h.lt hd g
        refine ⟨⟨hi (h2.kill.emit (e := .escaped y) rfl), (g' _).nodup, fun c hc => ?_⟩, g' _⟩
        rcases (g' _).mem c hc with h4 | h4
        · exact Nat.lt_of_lt_of_le (h.lt c h4) (g' .hold).le
        · exact h4.2

theorem renew_from {t0 : T σ V X} {P : Pg σ V X} (h : From t0 P.pg.root) (b : Nat) : From t0 (P.renew b).root := by
  simp only [Pg.renew]
  split
  · exact h
  · next d hd =>
    have hs := split_app P d.m d.k
    generalize P.split d.m d.k = q at hs ⊢
    obtain ⟨h1, h2⟩ := from_nd h hd
    rw [← hs] at h1
    have h3 := from_app_left h1
    have h4 := mk_from P.pg.env d.ev d.t (b :: d.S) (P.pg.st.kill q.2) h2
    split <;> rename_i he <;> rw [he] at h4
    · exact from_put (from_app h3 h4) h
    · split
      · exact from_put (k' := .nil) trivial h
      · exact from_put h3 h

theorem renew_shown {K : List (Nat × Nat)} {P : Pg σ V X} (hn : P.pg.root.bids.Nodup) (h : Shown K P.pg.root) (b : Nat) : Shown K (P.renew b).root := by
  simp only [Pg.renew]
  split
  · exact h
  · next d hd =>
    have hs := split_app P d.m d.k
    generalize P.split d.m d.k = q at hs ⊢
    have h1 := (shown_look h hd).2
    rw [← hs, shown_app] at h1
    have h4 := mk_shown K P.pg.env d.ev d.t (b :: d.S) (P.pg.st.kill q.2)
    split <;> rename_i he <;> rw [he] at h4
    · exact shown_put (shown_app.2 ⟨h1.1, h4⟩) (S := []) hn h fun _ _ => fits_content
    · split
      · exact shown_put (k' := .nil) trivial (S := []) hn h fun _ _ => fits_hold
      · refine shown_put h1.1 (S := []) hn h fun _ _ => ?_
        split
        · exact fits_hold
        · exact fits_content

/-! ## Walks -/

variable [DecidableEq V]

/-- No walk changes the items of an instance. -/
theorem walk_skel (env : σ) (ph : Phase X) : ∀ (i : F σ V X) (S : List Nat) (s : St V X), (walk env ph i S s).2.1.skel = i.skel := by
  intro i
  induction i with
  | nil => intro S s; rfl
  | lit _ _ nx ih | err _ _ nx ih => intro S s; simp only [walk, F.skel, ih]
  | text j f d v nx ih =>
    intro S s
    simp only [walk]
    split
    · split
      · rfl
      · simp only [F.skel, ih]
    · simp only [F.skel, ih]
  | eff pre f l nx ih =>
    intro S s
    simp only [walk]
    split
    · split
      · rfl
      · simp only [F.skel, ih]
    · simp only [F.skel, ih]
  | elem j tag k nx _ ih =>
    intro S s
    simp only [walk]
    split
    · rfl
    · simp only [F.skel, ih]
  | ife c t ev on k nx _ ih =>
    intro S s
    simp only [walk]
    split
    · rfl
    · simp only [F.skel, ih]
  | bnd b p sn t ev m k nx _ ih =>
    intro S s
    simp only [walk]
    split
    · rfl
    · simp only [F.skel, ih]

/-- The traversal and the effects of a flush keep the failed snippets. -/
theorem walk_shown {K : List (Nat × Nat)} (env : σ) (ph : Phase X) (hp : ∀ b, ph.act b = none) : ∀ (i : F σ V X) (S : List Nat) (s : St V X), Shown K i →
    Shown K (walk env ph i S s).2.1 := by
  intro i
  induction i with
  | nil => intro S s _; trivial
  | lit _ _ nx ih | err _ _ nx ih => intro S s h; exact ih S s h
  | text j f d v nx ih =>
    intro S s h
    simp only [walk]
    split
    · split
      · exact h
      · exact ih S _ h
    · exact ih S _ h
  | eff pre f l nx ih =>
    intro S s h
    simp only [walk]
    split
    · split
      · exact h
      · exact ih S _ h
    · exact ih S _ h
  | elem j tag k nx ihk ih =>
    intro S s h
    have h1 := ihk S s h.1
    simp only [walk]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨h1, h.2⟩
    · exact ⟨h1, ih S _ h.2⟩
  | ife c t ev on k nx ihk ih =>
    intro S s h
    have key : ∀ r : St V X × Bool × F σ V X × Option X, Shown K r.2.2.1 → Shown K (match r with
        | (s', on', k', some y) => (s', F.ife c t ev on' k' nx, some y)
        | (s', on', k', none) =>
          let r := walk env ph nx S s'
          ((r.1, F.ife c t ev on' k' r.2.1, r.2.2) : Res σ V X)).2.1 := by
      rintro ⟨s', on', k', e⟩ hr
      cases e with
      | some y => exact ⟨hr, h.2⟩
      | none => exact ⟨hr, ih S _ h.2⟩
    simp only [walk]
    refine key _ ?_
    split
    · exact h.1
    · cases on with
      | true => exact ihk S s h.1
      | false =>
        have h1 := mk_shown K env ev t S (s.kill k)
        simp only
        split <;> rename_i hm <;> rw [hm] at h1
        · exact h1
        · trivial
    · cases on with
      | true => trivial
      | false => exact ihk S s h.1
  | bnd b p sn t ev m k nx ihk ih =>
    intro S s h
    have key : ∀ r : BRes σ V X, Fits K sn r.2.1 r.2.2.1 → Shown K r.2.2.1 → Shown K (match r with
        | (s', m', k', some y) => (s', F.bnd b p sn t ev m' k' nx, some y)
        | (s', m', k', none) =>
          let r := walk env ph nx S s'
          ((r.1, F.bnd b p sn t ev m' k' r.2.1, r.2.2) : Res σ V X)).2.1 := by
      rintro ⟨s', m', k', e⟩ hf hr
      cases e with
      | some y => exact ⟨hf, hr, h.2.2⟩
      | none => exact ⟨hf, hr, ih S _ h.2.2⟩
    have h1 := ihk (b :: S) s h.2.1
    have h2 := walk_skel env ph k (b :: S) s
    have h3 : k = .nil → (walk env ph k (b :: S) s).2.1 = .nil := by rintro rfl; rfl
    simp only [walk, hp]
    generalize walk env ph k (b :: S) s = r at h1 h2 h3 ⊢
    obtain ⟨s', k', e⟩ := r
    have hf : Fits K sn m k' := fun a ha => by
      obtain ⟨n, h4, h5⟩ := h.1 a ha
      exact ⟨n, h4, h5.imp (fun ⟨j, h5⟩ => ⟨j, by rw [← h5]; exact congrArg _ h2⟩) h3⟩
    cases e with
    | none => exact key (s', m, k', none) hf h1
    | some y =>
      simp only [Pkg16SpecialElements12.guard]
      by_cases ha : p.able env = true
      · simp only [ha, ite_true]
        exact key ((s'.kill k').take b y (p.failed env), .hold, .nil, none) fits_hold trivial
      · simp only [ha]
        exact key (s', m, k', some y) hf h1

end SvelteAsync.Pkg16SpecialElements13
