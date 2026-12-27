/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: an action at one boundary.

  `look b i S` finds boundary `b` in an instance, with the boundaries around it (`E`, the innermost first); `put` replaces
  what it shows; `fill` is the document with other nodes in its place. `walk_at` says what a walk with an action does: the
  action changes the boundary only, and an exception of it goes to the first boundary of `E` that is able to handle errors
  (sec-invokeerrorboundary), which destroys what it shows and takes the exception.
-/
import SvelteAsync.Pkg16SpecialElements12Walk

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-- A boundary of an instance: its properties, snippets, content template, parameters and state, the boundaries around it, as
    numbers from the root of the page (`S`) and with their properties, up to the instance (`E`). -/
structure Nd (σ V X : Type) where
  p : Props σ X
  sn : Nat → T σ V X
  t : T σ V X
  ev : Option (Args X)
  m : Mode X
  k : F σ V X
  S : List Nat
  E : List (Nat × Props σ X)

/-- Find a boundary. -/
def look (b : Nat) : F σ V X → List Nat → Option (Nd σ V X)
  | .nil, _ => none
  | .lit _ _ nx, S | .err _ _ nx, S | .text _ _ _ _ nx, S | .eff _ _ _ nx, S => look b nx S
  | .elem _ _ k nx, S | .ife _ _ _ _ k nx, S => (look b k S).or (look b nx S)
  | .bnd c p sn t ev m k nx, S =>
    if c = b then some ⟨p, sn, t, ev, m, k, S, []⟩
    else ((look b k (c :: S)).map fun d => { d with E := d.E ++ [(c, p)] }).or (look b nx S)

/-- Replace what a boundary shows. -/
def put (b : Nat) (m : Mode X) (k' : F σ V X) : F σ V X → F σ V X
  | .nil => .nil
  | .lit i t nx => .lit i t (put b m k' nx)
  | .err i a nx => .err i a (put b m k' nx)
  | .text i f d v nx => .text i f d v (put b m k' nx)
  | .eff q f l nx => .eff q f l (put b m k' nx)
  | .elem i t k nx => .elem i t (put b m k' k) (put b m k' nx)
  | .ife c t ev on k nx => .ife c t ev on (put b m k' k) (put b m k' nx)
  | .bnd c p sn t ev m0 k nx =>
    if c = b then .bnd c p sn t ev m k' (put b m k' nx) else .bnd c p sn t ev m0 (put b m k' k) (put b m k' nx)

/-- What a boundary shows, or nothing if it does not exist. -/
def kids (b : Nat) : F σ V X → F σ V X
  | .nil => .nil
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => kids b nx
  | .elem _ _ k nx | .ife _ _ _ _ k nx => if b ∈ k.bids then kids b k else kids b nx
  | .bnd c _ _ _ _ _ k nx => if c = b then k else if b ∈ k.bids then kids b k else kids b nx

/-- The document of an instance with the nodes `D` in the place of what boundary `b` shows. -/
def fill (b : Nat) (D : List (DN V X)) : F σ V X → List (DN V X)
  | .nil => []
  | .lit i s nx => .lit i s :: fill b D nx
  | .err i a nx => .err i a :: fill b D nx
  | .text i _ _ v nx => .val i v :: fill b D nx
  | .eff _ _ _ nx => fill b D nx
  | .elem i t k nx => .elem i t (fill b D k) :: fill b D nx
  | .ife _ _ _ _ k nx => fill b D k ++ fill b D nx
  | .bnd c _ _ _ _ _ k nx => (if c = b then D else fill b D k) ++ fill b D nx

theorem look_none {b : Nat} : ∀ {i : F σ V X} {S : List Nat}, look b i S = none ↔ b ∉ i.bids
  | .nil, _ => by simp [look, F.bids]
  | .lit _ _ nx, _ | .err _ _ nx, _ | .text _ _ _ _ nx, _ | .eff _ _ _ nx, _ => by simp only [look, F.bids, look_none (i := nx)]
  | .elem _ _ k nx, _ | .ife _ _ _ _ k nx, _ => by
    simp only [look, F.bids, Option.or_eq_none_iff, look_none (i := nx), look_none (i := k), List.mem_append, not_or]
  | .bnd c _ _ _ _ _ k nx, _ => by
    simp only [look, F.bids]
    split
    · next h => simp [h]
    · next h =>
      simp only [Option.or_eq_none_iff, Option.map_eq_none_iff, look_none (i := nx), look_none (i := k), List.cons_append, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h1 => ⟨fun e => h e.symm, h1⟩, fun h1 => h1.2⟩

theorem look_some {b : Nat} {i : F σ V X} (S : List Nat) (h : b ∈ i.bids) : ∃ d, look b i S = some d := by
  cases h1 : look b i S with
  | none => exact absurd h (look_none.1 h1)
  | some d => exact ⟨d, rfl⟩

theorem look_mem {b : Nat} {i : F σ V X} {S : List Nat} {d : Nd σ V X} (h : look b i S = some d) : b ∈ i.bids := by
  by_cases h1 : b ∈ i.bids
  · exact h1
  · rw [look_none.2 h1] at h; cases h

theorem put_absent {b : Nat} {m : Mode X} {k' : F σ V X} : ∀ {i : F σ V X}, b ∉ i.bids → put b m k' i = i
  | .nil, _ => rfl
  | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => by simp only [put]; rw [put_absent (i := nx) h]
  | .elem _ _ k nx, h | .ife _ _ _ _ k nx, h => by
    simp only [F.bids, List.mem_append, not_or] at h
    simp only [put]; rw [put_absent (i := nx) h.2, put_absent (i := k) h.1]
  | .bnd c _ _ _ _ _ k nx, h => by
    simp only [F.bids, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
    simp only [put]; rw [ite_eq_right (fun e => h.1 e.symm), put_absent (i := nx) h.2.2, put_absent (i := k) h.2.1]

/-- The boundaries around a boundary of an instance are other boundaries of it. -/
theorem look_E {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d →
    ∀ q ∈ d.E, q.1 ∈ i.bids ∧ q.1 ≠ b
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hn, h | .err _ _ nx, _, _, hn, h | .text _ _ _ _ nx, _, _, hn, h | .eff _ _ _ nx, _, _, hn, h => look_E (i := nx) hn h
  | .elem _ _ k nx, S, d, hn, h | .ife _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    intro q hq
    rcases h with h | ⟨_, h⟩
    · exact ⟨List.mem_append_left _ (look_E n1 h q hq).1, (look_E n1 h q hq).2⟩
    · exact ⟨List.mem_append_right _ (look_E n2 h q hq).1, (look_E n2 h q hq).2⟩
  | .bnd c p _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [look] at h
    intro q hq
    split at h
    · cases h; simp at hq
    · next hc =>
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · rcases List.mem_append.1 hq with hq | hq
        · have := look_E (List.nodup_cons.1 n1).2 h q hq
          exact ⟨by simp [F.bids, this.1], this.2⟩
        · simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨by simp [F.bids], hc⟩
      · have := look_E n2 h q hq
        exact ⟨by simp [F.bids, this.1], this.2⟩

theorem bids_put_mem {b c : Nat} {m : Mode X} {k' : F σ V X} (hc : c ≠ b) : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d →
    (∃ p, (c, p) ∈ d.E) → c ∈ (put b m k' i).bids
  | .nil, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, h | .err _ _ nx, _, _, h | .text _ _ _ _ nx, _, _, h | .eff _ _ _ nx, _, _, h => bids_put_mem hc (i := nx) h
  | .elem _ _ k nx, S, d, h | .ife _ _ _ _ k nx, S, d, h => by
    simp only [look, Option.or_eq_some_iff] at h
    intro he
    rcases h with h | ⟨_, h⟩
    · exact List.mem_append_left _ (bids_put_mem hc h he)
    · exact List.mem_append_right _ (bids_put_mem hc h he)
  | .bnd e p _ _ _ _ k nx, S, d, h => by
    simp only [look] at h
    intro he
    split at h
    · cases h; simp at he
    · next hb =>
      simp only [put, ite_eq_right hb]
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · obtain ⟨p', he⟩ := he
        rcases List.mem_append.1 he with he | he
        · have := bids_put_mem (m := m) (k' := k') hc h ⟨p', he⟩
          simp [F.bids, this]
        · simp only [List.mem_singleton, Prod.mk.injEq] at he
          simp [F.bids, he.1]
      · have := bids_put_mem (m := m) (k' := k') hc h he
        simp [F.bids, this]

/-- The document after a boundary shows something else: its nodes are in the place of the old ones, and nothing else changes. -/
theorem dom_put {b : Nat} {m : Mode X} {k' : F σ V X} : ∀ {i : F σ V X}, (put b m k' i).dom = fill b k'.dom i
  | .nil => rfl
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => by simp only [put, F.dom, fill, dom_put (i := nx)]
  | .elem _ _ k nx | .ife _ _ _ _ k nx => by simp only [put, F.dom, fill, dom_put (i := nx), dom_put (i := k)]
  | .bnd c _ _ _ _ _ k nx => by
    simp only [put, fill]
    split
    · simp only [F.dom, dom_put (i := nx)]
    · simp only [F.dom, dom_put (i := nx), dom_put (i := k)]

theorem fill_absent {b : Nat} {D : List (DN V X)} : ∀ {i : F σ V X}, b ∉ i.bids → fill b D i = i.dom
  | .nil, _ => rfl
  | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => by simp only [fill, F.dom]; rw [fill_absent (i := nx) h]
  | .elem _ _ k nx, h | .ife _ _ _ _ k nx, h => by
    simp only [F.bids, List.mem_append, not_or] at h
    simp only [fill, F.dom]; rw [fill_absent (i := nx) h.2, fill_absent (i := k) h.1]
  | .bnd c _ _ _ _ _ k nx, h => by
    simp only [F.bids, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
    simp only [fill, F.dom]; rw [ite_eq_right (fun e => h.1 e.symm), fill_absent (i := nx) h.2.2, fill_absent (i := k) h.2.1]

/-- The document has what a boundary shows in the place of the boundary. -/
theorem dom_look {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d → i.dom = fill b d.k.dom i
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hn, h | .err _ _ nx, _, _, hn, h | .text _ _ _ _ nx, _, _, hn, h | .eff _ _ _ nx, _, _, hn, h => by
    simp only [fill, F.dom]; rw [← dom_look (i := nx) hn h]
  | .elem _ _ k nx, S, d, hn, h | .ife _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [fill, F.dom]
    rcases h with h | ⟨h0, h⟩
    · rw [← dom_look n1 h, fill_absent (fun hb => hd b (look_mem h) b hb rfl)]
    · rw [← dom_look n2 h, fill_absent (look_none.1 h0)]
  | .bnd c p _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [look] at h
    simp only [fill, F.dom]
    split at h
    · next hc =>
      cases h
      rw [ite_eq_left hc, fill_absent (fun hb => hd c (List.mem_cons_self ..) b hb hc)]
    · next hc =>
      rw [ite_eq_right hc]
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨h0, h⟩
      · rw [← dom_look (List.nodup_cons.1 n1).2 h, fill_absent (fun hb => hd b (List.mem_cons_of_mem _ (look_mem h)) b hb rfl)]
      · rw [← dom_look n2 h, fill_absent]
        simpa using look_none.1 (Option.map_eq_none_iff.1 h0)

/-- The first boundary of a list that is able to handle errors (sec-invokeerrorboundary step 2). -/
def firstAble (env : σ) (E : List (Nat × Props σ X)) : Option (Nat × Props σ X) := E.find? fun q => q.2.able env

/-- What a walk with an action does, when the action at the boundary gives `r`. -/
def atRes (env : σ) (b : Nat) (i : F σ V X) (E : List (Nat × Props σ X)) (r : BRes σ V X) : Res σ V X :=
  match r.2.2.2 with
  | none => (r.1, put b r.2.1 r.2.2.1 i, none)
  | some y =>
    match firstAble env E with
    | none => (r.1, put b r.2.1 r.2.2.1 i, some y)
    | some q => ((r.1.kill (kids q.1 (put b r.2.1 r.2.2.1 i))).take q.1 y (q.2.failed env), put q.1 .hold .nil i, none)

variable [DecidableEq V]

theorem walk_absent (env : σ) {b : Nat} (a : Act X) : ∀ {i : F σ V X} {S : List Nat} {s : St V X}, b ∉ i.bids →
    walk env (.at b a) i S s = (s, i, none)
  | .nil, _, _, _ => rfl
  | .lit _ _ nx, S, s, h | .err _ _ nx, S, s, h => by simp only [walk]; rw [walk_absent env a (i := nx) h]
  | .text _ _ _ _ nx, S, s, h | .eff _ _ _ nx, S, s, h => by
    simp only [walk, Phase.isRender, Phase.runs, Bool.false_eq_true, false_and, ite_false]; rw [walk_absent env a (i := nx) h]
  | .elem _ _ k nx, S, s, h => by
    simp only [F.bids, List.mem_append, not_or] at h
    simp only [walk]; rw [walk_absent env a (i := k) h.1]; simp only []; rw [walk_absent env a (i := nx) h.2]
  | .ife _ _ _ on k nx, S, s, h => by
    simp only [F.bids, List.mem_append, not_or] at h
    have hk := walk_absent env a (i := k) (S := S) (s := s) h.1
    simp only [walk, Phase.isRender, Bool.false_eq_true, ite_false]
    cases on <;> simp only [hk, walk_absent env a (i := nx) h.2]
  | .bnd c _ _ _ _ _ k nx, S, s, h => by
    simp only [F.bids, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
    simp only [walk, Phase.act, ite_eq_right h.1, walk_absent env a (i := k) h.2.1, guard, walk_absent env a (i := nx) h.2.2]

/-- See the header. -/
theorem walk_at (env : σ) {b : Nat} (a : Act X) : ∀ {i : F σ V X} {S : List Nat} {s : St V X} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d →
    walk env (.at b a) i S s = atRes env b i d.E (doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a)
  | .nil, _, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, S, s, d, hn, h | .err _ _ nx, S, s, d, hn, h => by
    simp only [walk]
    rw [walk_at env a (i := nx) hn h]
    simp only [atRes, put, kids]
    (repeat' split) <;> rfl
  | .text _ _ _ _ nx, S, s, d, hn, h | .eff _ _ _ nx, S, s, d, hn, h => by
    simp only [walk, Phase.isRender, Phase.runs, Bool.false_eq_true, false_and, ite_false]
    rw [walk_at env a (i := nx) hn h]
    simp only [atRes, put, kids]
    (repeat' split) <;> rfl
  | .elem _ _ k nx, S, s, d, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [walk]
    rcases h with h | ⟨h0, h⟩
    · have hb : b ∉ nx.bids := fun hb => hd b (look_mem h) b hb rfl
      rw [walk_at env a (i := k) n1 h]
      generalize doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a = r
      obtain ⟨s1, m1, k1, e⟩ := r
      rcases e with _ | y
      · simp only [atRes, put, walk_absent env a hb, put_absent hb]
      · rcases hf : firstAble env d.E with _ | q
        · simp only [atRes, hf, put, put_absent hb]
        · have hq := look_E n1 h q (List.mem_of_find?_eq_some hf)
          have hk := bids_put_mem (m := m1) (k' := k1) hq.2 h ⟨q.2, List.mem_of_find?_eq_some hf⟩
          have hq' : q.1 ∉ nx.bids := fun hb => hd q.1 hq.1 q.1 hb rfl
          simp only [atRes, hf, put, kids, ite_eq_left hk, walk_absent env a hb, put_absent hq']
    · have hb := look_none.1 h0
      rw [walk_absent env a hb]
      simp only []
      rw [walk_at env a (i := nx) n2 h]
      generalize doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a = r
      obtain ⟨s1, m1, k1, e⟩ := r
      rcases e with _ | y
      · simp only [atRes, put, put_absent hb]
      · rcases hf : firstAble env d.E with _ | q
        · simp only [atRes, hf, put, put_absent hb]
        · have hq := look_E n2 h q (List.mem_of_find?_eq_some hf)
          have hq' : q.1 ∉ k.bids := fun hb => hd q.1 hb q.1 hq.1 rfl
          simp only [atRes, hf, put, put_absent hb, kids, ite_eq_right hq', put_absent hq']
  | .ife _ _ _ on k nx, S, s, d, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [walk, Phase.isRender, Bool.false_eq_true, ite_false]
    rcases h with h | ⟨h0, h⟩
    · have hb : b ∉ nx.bids := fun hb => hd b (look_mem h) b hb rfl
      rw [walk_at env a (i := k) n1 h]
      generalize doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a = r
      obtain ⟨s1, m1, k1, e⟩ := r
      rcases e with _ | y
      · cases on <;> simp only [atRes, put, walk_absent env a hb, put_absent hb]
      · rcases hf : firstAble env d.E with _ | q
        · cases on <;> simp only [atRes, hf, put, put_absent hb]
        · have hq := look_E n1 h q (List.mem_of_find?_eq_some hf)
          have hk := bids_put_mem (m := m1) (k' := k1) hq.2 h ⟨q.2, List.mem_of_find?_eq_some hf⟩
          have hq' : q.1 ∉ nx.bids := fun hb => hd q.1 hq.1 q.1 hb rfl
          cases on <;> simp only [atRes, hf, put, kids, ite_eq_left hk, walk_absent env a hb, put_absent hq']
    · have hb := look_none.1 h0
      rw [walk_absent env a hb]
      have hw := walk_at env a (i := nx) (s := s) n2 h
      generalize doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a = r at hw ⊢
      obtain ⟨s1, m1, k1, e⟩ := r
      rcases e with _ | y
      · cases on <;> simp only [hw, atRes, put, put_absent hb]
      · rcases hf : firstAble env d.E with _ | q
        · cases on <;> simp only [hw, atRes, hf, put, put_absent hb]
        · have hq := look_E n2 h q (List.mem_of_find?_eq_some hf)
          have hq' : q.1 ∉ k.bids := fun hb => hd q.1 hb q.1 hq.1 rfl
          cases on <;> simp only [hw, atRes, hf, put, put_absent hb, kids, ite_eq_right hq', put_absent hq']
  | .bnd c p _ _ _ m k nx, S, s, d, hn, h => by
    obtain ⟨n0, n2, hd⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    obtain ⟨nc, n1⟩ := List.nodup_cons.1 n0
    simp only [look] at h
    simp only [walk, Phase.act]
    split at h
    · next hc =>
      subst hc
      cases h
      have hb : c ∉ nx.bids := fun hb => hd c (List.mem_cons_self ..) c hb rfl
      simp only [ite_true]
      generalize doAct env c p _ _ _ S m k s a = r
      obtain ⟨s1, m1, k1, e⟩ := r
      rcases e with _ | y
      · simp only [atRes, put, ite_true, walk_absent env a hb, put_absent hb]
      · simp only [atRes, firstAble, List.find?_nil, put, ite_true, put_absent hb]
    · next hc =>
      have hc' : ¬ b = c := fun e => hc e.symm
      simp only [ite_eq_right hc']
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff, Option.map_eq_none_iff] at h
      rcases h with ⟨d, h, rfl⟩ | ⟨h0, h⟩
      · have hb : b ∉ nx.bids := fun hb => hd b (List.mem_cons_of_mem _ (look_mem h)) b hb rfl
        have hcx : c ∉ nx.bids := fun hb => hd c (List.mem_cons_self ..) c hb rfl
        rw [walk_at env a (i := k) n1 h]
        generalize doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a = r
        obtain ⟨s1, m1, k1, e⟩ := r
        rcases e with _ | y
        · simp only [atRes, guard, put, ite_eq_right hc, walk_absent env a hb, put_absent hb]
        · rcases hf : firstAble env d.E with _ | q
          · have hf' : firstAble env (d.E ++ [(c, p)]) = if p.able env then some (c, p) else none := by
              simp only [firstAble] at hf ⊢
              rw [List.find?_append, hf, Option.none_or, List.find?_singleton]
            simp only [atRes, hf, hf', guard]
            by_cases ha : p.able env = true
            · simp only [ha, ite_true, put, ite_eq_right hc, kids, walk_absent env a hb, put_absent hcx]
            · simp only [ha, put, ite_eq_right hc, put_absent hb]
              rfl
          · have hf' : firstAble env (d.E ++ [(c, p)]) = some q := by
              simp only [firstAble] at hf ⊢
              rw [List.find?_append, hf, Option.some_or]
            have hq := look_E n1 h q (List.mem_of_find?_eq_some hf)
            have hk := bids_put_mem (m := m1) (k' := k1) hq.2 h ⟨q.2, List.mem_of_find?_eq_some hf⟩
            have hq' : q.1 ∉ nx.bids := fun hb => hd q.1 (List.mem_cons_of_mem _ hq.1) q.1 hb rfl
            have hqc : ¬ c = q.1 := fun e => nc (e ▸ hq.1)
            simp only [atRes, hf, hf', guard, put, ite_eq_right hc, ite_eq_right hqc, kids, ite_eq_left hk, walk_absent env a hb, put_absent hq']
      · have hb := look_none.1 h0
        rw [walk_absent env a hb]
        simp only [guard]
        rw [walk_at env a (i := nx) n2 h]
        generalize doAct env b d.p d.sn d.t d.ev d.S d.m d.k s a = r
        obtain ⟨s1, m1, k1, e⟩ := r
        rcases e with _ | y
        · simp only [atRes, put, ite_eq_right hc, put_absent hb]
        · rcases hf : firstAble env d.E with _ | q
          · simp only [atRes, hf, put, ite_eq_right hc, put_absent hb]
          · have hq := look_E n2 h q (List.mem_of_find?_eq_some hf)
            have hq' : q.1 ∉ k.bids := fun hb => hd q.1 (List.mem_cons_of_mem _ hb) q.1 hq.1 rfl
            have hqc : ¬ c = q.1 := fun e => hd c (List.mem_cons_self ..) q.1 hq.1 e
            simp only [atRes, hf, put, ite_eq_right hc, ite_eq_right hqc, put_absent hb, kids, ite_eq_right hq', put_absent hq']

end SvelteAsync.Pkg16SpecialElements12
