/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: the order of the history.

  `G` states what comes next to what: the exception of a directive is followed by the boundary that
  handles it (transition.fn.error); GetTransitionConfiguration starts only when the element has been
  assigned to the variable of its `bind:this` and not torn down (transition.params.bind-this); and the
  code of a directive runs only in a GetTransitionConfiguration of its manager. `WT` relates the content
  to the records of the elements and blocks: the boundaries around a node of the content are those of its
  record. `QB` and `QOK` say that every `bind:this` that has not been assigned is waiting in the
  queue of user effects, before the intros of its element.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Live

namespace SvelteRender.Pkg13Transitions04

variable (C : Ctx)

/-! ## The order of events -/

/-- The nearest boundary that can handle an exception (sec-invokeerrorboundary): one with a `failed`
    snippet or `onerror`. -/
def firstAble (bs : List (Nat × Bool)) : Option Nat := (bs.find? (·.2)).map (·.1)

/-- The event of a boundary that handles an exception, or of an exception that leaves the flush. -/
def handledBy : Option Nat → Ev
  | some b => .fail b
  | none => .uncaught

/-- An event that `G` says nothing about. -/
def Plain : Ev → Prop
  | .raise _ _ | .call _ _ _ _ _ | .code (.trans _ _ _) _ _ _ _ => False
  | _ => True

/-- Which evaluation of which element throws for `w` (transition.fn.error): for the target `i`, that of an
    intro of `i`; an outro always throws in the update of a block. -/
def Cause : Who → Nat → Bool → Prop
  | .target j, i, intro => j = i ∧ intro = true
  | .block _, _, _ => True

/-- The history ends inside GetTransitionConfiguration, whose exception is one for `w`. -/
def Inside (w : Who) (h : List Ev) : Prop :=
  ∃ h0 m i b intro h3, h = h0 ++ .call w m i b intro :: h3 ∧ (∀ e ∈ h3, DirCode m i e) ∧ Cause w i intro

/-- The order of a history, see the head of the file. -/
structure G (h : List Ev) : Prop where
  raise : ∀ h1 w bs h2, h = h1 ++ .raise w bs :: h2 → ∃ h3, h2 = handledBy (firstAble bs) :: h3
  who : ∀ h1 w bs h2, h = h1 ++ .raise w bs :: h2 → Inside w h1
  call : ∀ h1 w m i b intro h2, h = h1 ++ .call w m i b intro :: h2 → ∀ n, b = some n →
    .bound n i ∈ h1 ∧ .unbound n i ∉ h1
  code : ∀ h1 m i p rx ax u o h2, h = h1 ++ .code (.trans m i p) rx ax u o :: h2 →
    ∃ h0 w b intro h3, h1 = h0 ++ .call w m i b intro :: h3 ∧ ∀ e ∈ h3, DirCode m i e

/-- A history whose last event is an exception that the boundary `fb` has to handle. -/
def Thrown (fb : Option Nat) (h : List Ev) : Prop :=
  ∃ g w bs, h = g ++ [.raise w bs] ∧ G g ∧ Inside w g ∧ firstAble bs = fb

theorem snoc_split {α : Type} {h h1 h2 : List α} {e y : α} (k : h ++ [e] = h1 ++ y :: h2) :
    (h2 = [] ∧ y = e ∧ h1 = h) ∨ ∃ h3, h2 = h3 ++ [e] ∧ h = h1 ++ y :: h3 := by
  rcases List.eq_nil_or_concat h2 with rfl | ⟨h3, z, rfl⟩
  · obtain ⟨a, b⟩ := List.append_inj' k rfl
    simp at b; exact .inl ⟨rfl, b.symm, a.symm⟩
  · rw [show h1 ++ y :: (h3.concat z) = (h1 ++ y :: h3) ++ [z] by simp] at k
    obtain ⟨a, b⟩ := List.append_inj' k rfl
    simp at b; subst b
    exact .inr ⟨h3, by simp, a⟩

theorem G.nil : G [] := ⟨by simp, by simp, by simp, by simp⟩

theorem G.snoc {h : List Ev} {e : Ev} (g : G h) (h1 : ∀ w bs, e ≠ .raise w bs)
    (h2 : ∀ w m i n intro, e = .call w m i (some n) intro → .bound n i ∈ h ∧ .unbound n i ∉ h)
    (h3 : ∀ m i p rx ax u o, e = .code (.trans m i p) rx ax u o →
      ∃ h0 w b intro h3, h = h0 ++ .call w m i b intro :: h3 ∧ ∀ e ∈ h3, DirCode m i e) : G (h ++ [e]) where
  raise a w bs b k := by
    rcases snoc_split k with ⟨_, rfl, _⟩ | ⟨c, rfl, k'⟩
    · exact absurd rfl (h1 w bs)
    · obtain ⟨d, rfl⟩ := g.raise _ _ _ _ k'; exact ⟨d ++ [e], rfl⟩
  who a w bs b k := by
    rcases snoc_split k with ⟨_, rfl, _⟩ | ⟨c, rfl, k'⟩
    · exact absurd rfl (h1 w bs)
    · exact g.who _ _ _ _ k'
  call a w m i b intro c k n hn := by
    rcases snoc_split k with ⟨_, rfl, rfl⟩ | ⟨d, rfl, k'⟩
    · subst hn; exact h2 w m i n intro rfl
    · exact g.call _ _ _ _ _ _ _ k' n hn
  code a m i p rx ax u o c k := by
    rcases snoc_split k with ⟨_, rfl, rfl⟩ | ⟨d, rfl, k'⟩
    · exact h3 m i p rx ax u o rfl
    · exact g.code _ _ _ _ _ _ _ _ _ k'

theorem G.plain {h : List Ev} {e : Ev} (g : G h) (p : Plain e) : G (h ++ [e]) :=
  g.snoc (by rintro _ _ rfl; exact p) (by rintro _ _ _ _ _ rfl; exact p.elim)
    (by rintro _ _ _ _ _ _ _ rfl; exact p.elim)

theorem G.plains : ∀ {t h : List Ev}, G h → (∀ e ∈ t, Plain e) → G (h ++ t)
  | [], _, g, _ => by simpa using g
  | e :: t, h, g, p => by
    rw [show h ++ e :: t = (h ++ [e]) ++ t by simp]
    exact (g.plain (p e (by simp))).plains fun x hx => p x (by simp [hx])

theorem G.codes {w : Who} {m i : Nat} {b : Option Nat} {intro : Bool} : ∀ {t h h0 h3 : List Ev}, G h →
    h = h0 ++ .call w m i b intro :: h3 → (∀ e ∈ h3, DirCode m i e) → (∀ e ∈ t, DirCode m i e) → G (h ++ t)
  | [], _, _, _, g, _, _, _ => by simpa using g
  | e :: t, h, h0, h3, g, k, k3, p => by
    rw [show h ++ e :: t = (h ++ [e]) ++ t by simp]
    obtain ⟨p1, r1, a1, u1, o1, rfl⟩ := p e (by simp)
    refine G.codes (w := w) (h0 := h0) (b := b) (intro := intro) (h3 := h3 ++ [.code (.trans m i p1) r1 a1 u1 o1]) (g.snoc (by rintro _ _ ⟨⟩) (by rintro _ _ _ _ _ ⟨⟩) ?_)
      (by rw [k]; simp) ?_ fun x hx => p x (by simp [hx])
    · rintro _ _ _ _ _ _ _ ⟨⟩; exact ⟨h0, w, b, intro, h3, k, k3⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact k3 x hx
      · rw [List.mem_singleton.mp hx]; exact ⟨_, _, _, _, _, rfl⟩

theorem Thrown.close {fb : Option Nat} {h : List Ev} (t : Thrown fb h) : G (h ++ [handledBy fb]) := by
  obtain ⟨g, w, bs, rfl, k, ins, rfl⟩ := t
  refine ⟨fun a w' bs' b e => ?_, fun a w' bs' b e => ?_, fun a w' m i b intro c e n hn => ?_, fun a m i p rx ax u o c e => ?_⟩
  · rcases snoc_split e with ⟨_, e1, _⟩ | ⟨d, rfl, e'⟩
    · unfold handledBy at e1; split at e1 <;> cases e1
    · rcases snoc_split e' with ⟨rfl, e1, _⟩ | ⟨d', rfl, e2⟩
      · cases e1; exact ⟨[], rfl⟩
      · obtain ⟨c, rfl⟩ := k.raise _ _ _ _ e2; exact ⟨c ++ [.raise w bs] ++ [_], by simp; rfl⟩
  · rcases snoc_split e with ⟨_, e1, _⟩ | ⟨d, rfl, e'⟩
    · unfold handledBy at e1; split at e1 <;> cases e1
    · rcases snoc_split e' with ⟨rfl, e1, rfl⟩ | ⟨d', rfl, e2⟩
      · cases e1; exact ins
      · exact k.who _ _ _ _ e2
  · rcases snoc_split e with ⟨_, e1, _⟩ | ⟨d, rfl, e'⟩
    · unfold handledBy at e1; split at e1 <;> cases e1
    · rcases snoc_split e' with ⟨rfl, e1, _⟩ | ⟨d', rfl, e2⟩
      · cases e1
      · exact k.call _ _ _ _ _ _ _ e2 n hn
  · rcases snoc_split e with ⟨_, e1, _⟩ | ⟨d, rfl, e'⟩
    · unfold handledBy at e1; split at e1 <;> cases e1
    · rcases snoc_split e' with ⟨rfl, e1, _⟩ | ⟨d', rfl, e2⟩
      · cases e1
      · exact k.code _ _ _ _ _ _ _ _ _ e2

theorem Des.plain {L : List Nat} {e : Ev} (h : Des L e) : Plain e := by
  cases e with
  | code s => cases s <;> exact h
  | _ => first | exact h | trivial

theorem Le.g {P : Ev → Prop} (hp : ∀ e, P e → Plain e) {S S' : St} (h : Le P S S') (g : G S.hist) :
    G S'.hist := by
  obtain ⟨t, h1, _, h2, _⟩ := h.hist
  rw [h1]; exact g.plains fun e he => hp e (h2 e he)

theorem Le.gDes {L : List Nat} {S S' : St} (h : Le (Des L) S S') (g : G S.hist) : G S'.hist :=
  h.g (fun _ => Des.plain) g

theorem Le.gCalm {S S' : St} (h : Le Calm S S') (g : G S.hist) : G S'.hist := (h.des []).gDes g

/-! ## The content and its records -/

/-- The boundaries around the nodes of content that has the boundaries `bs` around it are those of the
    records of the elements and blocks (transition.fn.error), and a manager of an element belongs to it. -/
def WT (S : St) : List (Nat × Bool) → Tree → Prop
  | _, .nil => True
  | bs, .el i ms k r => (∃ x, S.els[i]? = some x ∧ x.bs = bs) ∧
      (∀ m ∈ ms, ∃ y, S.mgrs[m]? = some y ∧ y.i = i) ∧ WT S bs k ∧ WT S bs r
  | bs, .blk e _ _ _ u r => (∃ x, S.effs[e]? = some x ∧ x.bs = bs) ∧ WT S bs u ∧ WT S bs r
  | bs, .unit _ _ k r => WT S bs k ∧ WT S bs r
  | bs, .bnd b a _ k r => WT S ((b, a) :: bs) k ∧ WT S bs r
  | bs, .comp _ k r => WT S bs k ∧ WT S bs r
  | bs, .eff _ _ r => WT S bs r

theorem WT.mono {S S' : St} (h : Sta S S') : ∀ {t : Tree} {bs : List (Nat × Bool)}, WT S bs t → WT S' bs t := by
  intro t
  induction t with
  | nil => exact fun _ => trivial
  | el i ms k r ihk ihr =>
    rintro bs ⟨⟨x, a, b⟩, c, d, e⟩
    refine ⟨⟨x, h.els _ _ a, b⟩, fun m hm => ?_, ihk d, ihr e⟩
    obtain ⟨y, y1, y2⟩ := c m hm
    obtain ⟨y', z1, z2, _⟩ := h.mgrs _ _ y1
    exact ⟨y', z1, z2.trans y2⟩
  | blk e k x b u r ihu ihr =>
    rintro bs ⟨⟨x, a, b⟩, c, d⟩
    exact ⟨⟨x, h.effs _ _ a, b⟩, ihu c, ihr d⟩
  | eff e c r ihr => exact fun k => ihr k
  | unit _ _ k r ihk ihr | bnd _ _ _ k r ihk ihr | comp _ k r ihk ihr => exact fun k => ⟨ihk k.1, ihr k.2⟩

theorem WT.append {S : St} {n : Tree} : ∀ {u : Tree} {bs : List (Nat × Bool)}, WT S bs u → WT S bs n →
    WT S bs (u.append n) := by
  intro u
  induction u with
  | nil => exact fun _ h => h
  | el i ms k r _ ihr => exact fun h k => ⟨h.1, h.2.1, h.2.2.1, ihr h.2.2.2 k⟩
  | blk e k x b u r _ ihr => exact fun h k => ⟨h.1, h.2.1, ihr h.2.2 k⟩
  | eff e c r ihr => exact fun h k => ihr h k
  | unit _ _ k r _ ihr | bnd _ _ _ k r _ ihr | comp _ k r _ ihr => exact fun h k => ⟨h.1, ihr h.2 k⟩

/-- The `bind:this` of the element `i` has been assigned, or waits in the queue `q`. -/
def QB (S : St) (q : List Q) (i : Nat) : Prop :=
  ∃ x, S.els[i]? = some x ∧ ∀ b, x.d.bind = some b → .bound b i ∈ S.hist ∨ .bind b i ∈ q

theorem Le.mem {P : Ev → Prop} {S S' : St} (h : Le P S S') {e : Ev} (he : e ∈ S.hist) : e ∈ S'.hist := by
  obtain ⟨t, h1, _⟩ := h.hist
  rw [h1]; exact List.mem_append_left _ he

theorem QB.mono {P : Ev → Prop} {S S' : St} (h : Le P S S') {q q' : List Q} (hq : ∀ x ∈ q, x ∈ q')
    {i : Nat} (k : QB S q i) : QB S' q' i := by
  obtain ⟨x, a, b⟩ := k
  exact ⟨x, h.sta.els _ _ a, fun n hn => (b n hn).imp h.mem (hq _)⟩

/-- In a queue `q` after the user effects `pre`, every intro belongs to a manager of its element, and,
    if the element is one of `T`, comes after its `bind:this` (or that has been assigned). -/
def QOK (S : St) (T : List Nat) : List Q → List Q → Prop
  | _, [] => True
  | pre, x :: q => (∀ m i, x = .intro m i → (∃ y, S.mgrs[m]? = some y ∧ y.i = i) ∧
      (i ∈ T → QB S pre i)) ∧ QOK S T (x :: pre) q

theorem QOK.mono {P : Ev → Prop} {S S' : St} (h : Le P S S') {T T' : List Nat} (ht : ∀ i ∈ T', i ∈ T) :
    ∀ {q pre pre' : List Q}, (∀ x ∈ pre, x ∈ pre') → QOK S T pre q → QOK S' T' pre' q
  | [], _, _, _, _ => trivial
  | x :: q, pre, pre', hp, k => ⟨fun m i e => by
      obtain ⟨⟨y, a, b⟩, c⟩ := k.1 m i e
      obtain ⟨y', a', b', _⟩ := h.sta.mgrs _ _ a
      exact ⟨⟨y', a', b'.trans b⟩, fun hi => (c (ht i hi)).mono h hp⟩,
    QOK.mono h ht (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hp z hz)) k.2⟩

theorem QOK.more {S : St} {T : List Nat} {q pre pre' : List Q} (h : ∀ x ∈ pre, x ∈ pre')
    (k : QOK S T pre q) : QOK S T pre' q := k.mono (P := Calm) (le_refl S) (fun _ h => h) h

theorem QOK.append {S : St} {T : List Nat} : ∀ {q q' pre : List Q}, QOK S T pre q → QOK S T (q ++ pre) q' →
    QOK S T pre (q ++ q')
  | [], _, _, _, k => k
  | x :: q, q', pre, h, k => ⟨h.1, QOK.append h.2 (k.more (by simp only [List.cons_append, List.mem_cons, List.mem_append]; grind))⟩

theorem QOK.plain {S : St} {T : List Nat} : ∀ {q pre : List Q}, (∀ m i, .intro m i ∉ q) → QOK S T pre q
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨fun m i e => absurd (e ▸ List.mem_cons_self) (h m i),
    QOK.plain fun m i hm => h m i (List.mem_cons_of_mem _ hm)⟩

/-! ## Instantiation -/

theorem instU_post {f : St → St × Tree × List Q × List Q} {bs : List (Nat × Bool)}
    (hle : ∀ S, Le Calm S (f S).1)
    (h : ∀ S, WT (f S).1 bs (f S).2.1 ∧ (∀ i ∈ (f S).2.1.els, QB (f S).1 (f S).2.2.1 i) ∧
      (∀ T, QOK (f S).1 T [] (f S).2.2.1) ∧ ∀ T, QOK (f S).1 T (f S).2.2.1 (f S).2.2.2) :
    ∀ (ks : List Val) (S : St), WT (instU f ks S).1 bs (instU f ks S).2.1 ∧
      (∀ i ∈ (instU f ks S).2.1.els, QB (instU f ks S).1 (instU f ks S).2.2 i) ∧
      ∀ T, QOK (instU f ks S).1 T [] (instU f ks S).2.2
  | [], S => ⟨trivial, by simp [instU, Tree.els], fun _ => trivial⟩
  | k :: ks, S => by
    have h1 := h S
    unfold instU; dsimp only
    generalize f S = K at h1
    obtain ⟨a, b, c, d⟩ := h1
    have h2 := instU_post hle h ks K.1
    have hl := instU_le hle ks K.1
    generalize instU f ks K.1 = R at h2 hl
    obtain ⟨a', b', c'⟩ := h2
    refine ⟨⟨a.mono hl.sta, a'⟩, fun i hi => ?_, fun T => ?_⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact (b i hi).mono hl (by simp +contextual)
      · exact (b' i hi).mono (P := Calm) (le_refl _) (by simp +contextual)
    · exact QOK.append (QOK.append ((c T).mono hl (fun _ h => h) fun _ h => h)
        ((d T).mono hl (fun _ h => h) (by simp))) ((c' T).more (by simp))

theorem mem_newMs {S : St} {ds : List Dir} {m : Nat} (h : m ∈ newMs S ds) :
    ∃ j, j < ds.length ∧ m = j + S.mgrs.length := by
  unfold newMs at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem newEl_mgr (d : El) (P : Pos) (S : St) {j : Nat} (hj : j < d.dirs.length) :
    ∃ y, (newEl d P S).mgrs[j + S.mgrs.length]? = some y ∧ y.i = S.els.length := by
  rw [newEl_eq]
  refine ⟨{ i := S.els.length, d := d.dirs[j] }, ?_, rfl⟩
  dsimp only
  rw [List.getElem?_append_right (by omega)]
  simp [List.getElem?_eq_getElem hj]

theorem newEl_self (d : El) (P : Pos) (S : St) :
    (newEl d P S).els[S.els.length]? = some ⟨d, P.anc, P.bs⟩ := by
  rw [newEl_eq]; simp

theorem QOK.intros {S : St} {T : List Nat} {i : Nat} : ∀ {q pre : List Q}, QB S pre i →
    (∀ x ∈ q, ∃ m y, x = .intro m i ∧ S.mgrs[m]? = some y ∧ y.i = i) → QOK S T pre q
  | [], _, _, _ => trivial
  | x :: q, pre, h, k => ⟨fun m j e => by
      obtain ⟨m', y, e', a, b⟩ := k x (by simp)
      rw [e'] at e; cases e
      exact ⟨⟨y, a, b⟩, fun _ => h⟩,
    QOK.intros (h.mono (P := Calm) (le_refl _) fun _ => List.mem_cons_of_mem _) fun x hx => k x (by simp [hx])⟩

theorem inst_post (t : Tmpl) : ∀ (P : Pos) (S : St), let r := inst C t P S
    WT r.1 P.bs r.2.1 ∧ (∀ i ∈ r.2.1.els, QB r.1 r.2.2.1 i) ∧
      (∀ T, QOK r.1 T [] r.2.2.1) ∧ ∀ T, QOK r.1 T r.2.2.1 r.2.2.2 := by
  induction t with
  | nil => exact fun _ _ => ⟨trivial, by simp [inst, Tree.els], fun _ => trivial, fun _ => trivial⟩
  | el d k r ihk ihr =>
    intro P S
    obtain ⟨a1, b1, c1, d1⟩ := ihk { P with anc := S.els.length :: P.anc } (newEl d P S)
    have l1 := inst_le C k { P with anc := S.els.length :: P.anc } (newEl d P S)
    generalize hK : inst C k { P with anc := S.els.length :: P.anc } (newEl d P S) = K at a1 b1 c1 d1 l1
    obtain ⟨a2, b2, c2, d2⟩ := ihr P K.1
    have l2 := inst_le C r P K.1
    generalize hR : inst C r P K.1 = R at a2 b2 c2 d2 l2
    have l := l1.trans l2
    have mg : ∀ j < d.dirs.length, ∃ y, R.1.mgrs[j + S.mgrs.length]? = some y ∧ y.i = S.els.length := by
      intro j hj
      obtain ⟨y, y1, y2⟩ := newEl_mgr d P S hj
      obtain ⟨y', z1, z2, _⟩ := l.sta.mgrs _ _ y1
      exact ⟨y', z1, z2.trans y2⟩
    have wt : WT R.1 P.bs (.el S.els.length (newMs S d.dirs) K.2.1 R.2.1) :=
      ⟨⟨_, l.sta.els _ _ (newEl_self d P S), rfl⟩, fun m hm => by
        obtain ⟨j, hj, rfl⟩ := mem_newMs hm; exact mg j hj, a1.mono l2.sta, a2⟩
    have hq : ∀ x ∈ introQ S P d.dirs S.els.length, ∃ m y, x = .intro m S.els.length ∧
        R.1.mgrs[m]? = some y ∧ y.i = S.els.length := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, y1, y2⟩ := mg j (List.mem_range.mp (List.mem_filter.mp hj).1)
      exact ⟨_, y, rfl, y1, y2⟩
    have own : ∀ q : List Q, (∀ b, d.bind = some b → .bind b S.els.length ∈ q) → QB R.1 q S.els.length :=
      fun q hq => ⟨_, l.sta.els _ _ (newEl_self d P S), fun b hb => .inr (hq b hb)⟩
    have ho : ∀ T pre, QOK R.1 T pre (d.bind.toList.map (Q.bind · S.els.length) ++ [.attach S.els.length]) :=
      fun T pre => .plain (by simp)
    unfold inst; dsimp only
    rw [hK, hR]
    split
    · refine ⟨wt, fun i hi => ?_, fun T => ?_, fun T => (d2 T).more (by simp +contextual)⟩
      · simp only [Tree.els, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact own _ (by simp +contextual)
        · exact (b1 i hi).mono l2 (by simp +contextual)
        · exact (b2 i hi).mono (P := Calm) (le_refl _) (by simp +contextual)
      · refine .append (.append (.append (ho T _) (.intros (own _ (by simp +contextual)) hq)) ?_)
          ((c2 T).more (by simp))
        exact .append (((c1 T).mono l2 (fun _ h => h) (by simp))) ((d1 T).mono l2 (fun _ h => h) (by simp +contextual))
    · refine ⟨wt, fun i hi => ?_, fun T => ?_, fun T => ?_⟩
      · simp only [Tree.els, List.mem_cons, List.mem_append] at hi
        rcases hi with rfl | hi | hi
        · exact own _ (by simp +contextual)
        · exact (b1 i hi).mono l2 (by simp +contextual)
        · exact (b2 i hi).mono (P := Calm) (le_refl _) (by simp +contextual)
      · exact .append (.append ((c1 T).mono l2 (fun _ h => h) (by simp)) (ho T _)) ((c2 T).more (by simp))
      · exact .append (.append ((d1 T).mono l2 (fun _ h => h) (by simp +contextual))
          (.intros (own _ (by simp +contextual)) hq)) ((d2 T).more (by simp +contextual))
  | blk k x b r ihb ihr =>
    intro P S
    have l0 := runNew_le C P [.read (.src x)] S
    have he : (runEff C S.effs.length [.read (.src x)] (newEff P S)).effs[S.effs.length]? =
        some ⟨P.anc, P.bs⟩ := by
      simp [runEff, inCtx, runCode, act, emit, newEff]
    unfold inst; dsimp only
    generalize runEff C S.effs.length [.read (.src x)] (newEff P S) = S0 at l0 he
    have hle := fun S => inst_le C b { P with inn := if k.scoping then some false else P.inn } S
    have h1 := instU_post hle (fun S => ihb { P with inn := if k.scoping then some false else P.inn } S)
      (k.keys (envVal S0.env x)) S0
    have l1 := instU_le hle (k.keys (envVal S0.env x)) S0
    generalize instU (inst C b { P with inn := if k.scoping then some false else P.inn })
      (k.keys (envVal S0.env x)) S0 = K at h1 l1
    obtain ⟨a1, b1, c1⟩ := h1
    have h2 := ihr P K.1
    have l2 := inst_le C r P K.1
    generalize inst C r P K.1 = R at h2 l2
    obtain ⟨a2, b2, c2, d2⟩ := h2
    refine ⟨⟨⟨_, l2.sta.effs _ _ (l1.sta.effs _ _ he), rfl⟩, a1.mono l2.sta, a2⟩, fun i hi => ?_, fun T =>
      .append ((c1 T).mono l2 (fun _ h => h) fun _ h => h) ((c2 T).more (by simp)),
      fun T => (d2 T).more (by simp +contextual)⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact (b1 i hi).mono l2 (by simp +contextual)
    · exact (b2 i hi).mono (P := Calm) (le_refl _) (by simp +contextual)
  | bnd a k r ihk ihr =>
    intro P S
    unfold inst; dsimp only
    have h1 := ihk { P with bs := (S.nb, a) :: P.bs } { S with nb := S.nb + 1 }
    generalize inst C k { P with bs := (S.nb, a) :: P.bs } { S with nb := S.nb + 1 } = K at h1
    obtain ⟨a1, b1, c1, d1⟩ := h1
    have h2 := ihr P K.1
    have l2 := inst_le C r P K.1
    generalize inst C r P K.1 = R at h2 l2
    obtain ⟨a2, b2, c2, d2⟩ := h2
    refine ⟨⟨a1.mono l2.sta, a2⟩, fun i hi => ?_, fun T => .append (.append
      ((c1 T).mono l2 (fun _ h => h) fun _ h => h) ((d1 T).mono l2 (fun _ h => h) (by simp)))
      ((c2 T).more (by simp)), fun T => (d2 T).more (by simp +contextual)⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact (b1 i hi).mono l2 (by simp +contextual)
    · exact (b2 i hi).mono (P := Calm) (le_refl _) (by simp +contextual)
  | comp cs k r ihk ihr =>
    intro P S
    unfold inst; dsimp only
    generalize newUsers P cs S = U
    have h1 := ihk P U.1
    generalize inst C k P U.1 = K at h1
    obtain ⟨a1, b1, c1, d1⟩ := h1
    have h2 := ihr P K.1
    have l2 := inst_le C r P K.1
    generalize inst C r P K.1 = R at h2 l2
    obtain ⟨a2, b2, c2, d2⟩ := h2
    refine ⟨⟨a1.mono l2.sta, a2⟩, fun i hi => ?_, fun T => .append (.append (.append
      ((c1 T).mono l2 (fun _ h => h) fun _ h => h) ((d1 T).mono l2 (fun _ h => h) (by simp)))
      (.plain (by simp))) ((c2 T).more (by simp)), fun T => (d2 T).more (by simp +contextual)⟩
    rcases List.mem_append.mp hi with hi | hi
    · exact (b1 i hi).mono l2 (by simp +contextual)
    · exact (b2 i hi).mono (P := Calm) (le_refl _) (by simp +contextual)
  | txt c r ihr =>
    intro P S
    exact ihr P (runEff C S.effs.length c (newEff P S))

/-! ## Transitions -/

/-- The outcome of an operation that may throw: the history is in order, or it ends with an exception that
    the boundary `fb` has to handle. -/
def Post (fb : Option Nat) (r : St × Bool) : Prop :=
  (r.2 = false → G r.1.hist) ∧ (r.2 = true → Thrown fb r.1.hist)

/-- The manager `m` belongs to an element that is alive and whose `bind:this` has been assigned. -/
def BM (S : St) (m : Nat) : Prop := ∃ y, S.mgrs[m]? = some y ∧ QB S [] y.i ∧ ∀ b, .unbound b y.i ∉ S.hist

theorem BM.mono {S S' : St} (h : Le NoUnbind S S') {m : Nat} (k : BM S m) : BM S' m := by
  obtain ⟨y, a, b, c⟩ := k
  obtain ⟨y', a', b', _⟩ := h.sta.mgrs _ _ a
  exact ⟨y', a', b' ▸ b.mono h fun _ h => h, fun n hn => by
    rw [b'] at hn
    exact (h.unbounds hn).elim (c n) fun k => k.1 _ _ rfl⟩

theorem getConfig_post {w : Who} {bs : List (Nat × Bool)} (intro : Bool) {m : Nat} {S : St}
    (hw : bsOf S w = some bs) (g : G S.hist) (hb : BM S m)
    (hc : ∀ y, S.mgrs[m]? = some y → Cause w y.i intro) :
    Post (firstAble bs) (getConfig C w intro m S) := by
  obtain ⟨y, hy, ⟨x, hx, hq⟩, hu⟩ := hb
  have hc := hc y hy
  unfold getConfig
  rw [hy]; dsimp only; rw [hx]; dsimp only
  split
  · exact ⟨fun _ => g, by simp⟩
  have g1 : G (emit (.call w m y.i x.d.bind intro) S).hist :=
    g.snoc (by simp) (fun w' m' i n intro' e => by
      simp only [Ev.call.injEq] at e
      obtain ⟨_, _, rfl, e, _⟩ := e
      exact ⟨by simpa using hq n e, hu n⟩) (by simp)
  have l1 : Le (DirCode m y.i) (emit (.call w m y.i x.d.bind intro) S)
      (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1 :=
    inCtx_le (evalDir_le C m y.i y.d ⟨rfl, rfl⟩)
  have s1 : Sta S (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1 :=
    (sta_emit _ S).trans l1.sta
  have g2 : G (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1.hist := by
    obtain ⟨t, h1, _, h2, _⟩ := l1.hist
    rw [h1]
    exact g1.codes (h0 := S.hist) (h3 := []) rfl (by simp) h2
  have ins : Inside w (withoutCtx (evalDir C m y.i y.d) (emit (.call w m y.i x.d.bind intro) S)).1.hist := by
    obtain ⟨t, h1, _, h2, _⟩ := l1.hist
    exact ⟨S.hist, m, y.i, x.d.bind, intro, t, by rw [h1]; simp [emit], h2, hc⟩
  split
  · refine ⟨by simp, fun _ => ?_⟩
    unfold raise
    rw [s1.bsOf hw]
    exact ⟨_, w, bs, rfl, g2, ins, rfl⟩
  · exact ⟨fun _ => g2, by simp⟩

theorem transitionIn_post {w : Who} {bs : List (Nat × Bool)} {m : Nat} {S : St} (hw : bsOf S w = some bs)
    (g : G S.hist) (hb : BM S m) (hc : ∀ i, w = .target i → ∀ y, S.mgrs[m]? = some y → y.i = i) :
    Post (firstAble bs) (transitionIn C w m S) := by
  obtain ⟨y, hy, _⟩ := id hb
  unfold transitionIn
  rw [hy]; dsimp only
  split
  · exact ⟨fun _ => (abortOpt_le (P := Calm) _ S).gCalm g, by simp⟩
  have l1 : Le Calm S (if y.d.isOut then S else abortOpt y.inRun S) := by
    split
    · exact le_refl S
    · exact abortOpt_le _ S
  generalize (if y.d.isOut then S else abortOpt y.inRun S) = T at l1 ⊢
  have h := getConfig_post C true (l1.sta.bsOf hw) (l1.gCalm g) (hb.mono l1.noUnbind) (by
    intro y' hy'
    obtain ⟨z, z1, z2, _⟩ := l1.sta.mgrs _ _ hy
    rw [hy'] at z1; cases z1
    cases w with
    | target i => exact ⟨((z2.trans (hc i rfl y hy))).symm, rfl⟩
    | block e => trivial)
  split
  · rename_i e; exact ⟨by simp, fun _ => h.2 e⟩
  · rename_i e
    exact ⟨fun _ => ((runTransition_le C _ _ _ _ _ _ _).trans (setMgr_le _ _ _)).gCalm (h.1 (by simpa using e)),
      by simp⟩

theorem transitionOut_post {e : Nat} {bs : List (Nat × Bool)} {p m : Nat} {S : St}
    (hw : bsOf S (.block e) = some bs)
    (g : G S.hist) (hb : BM S m) : Post (firstAble bs) (transitionOut C (.block e) p m S) := by
  obtain ⟨y, hy, _⟩ := id hb
  unfold transitionOut
  rw [hy]; dsimp only
  split
  · exact ⟨fun _ => ((decr_le (P := Calm) p S).trans (setMgr_le _ _ _)).gCalm g, by simp⟩
  have h := getConfig_post C false hw g hb fun _ _ => trivial
  split
  · rename_i e; exact ⟨by simp, fun _ => h.2 e⟩
  · rename_i e
    exact ⟨fun _ => ((runTransition_le C _ _ _ _ _ _ _).trans (setMgr_le _ _ _)).gCalm (h.1 (by simpa using e)),
      by simp⟩

theorem forMs_post {f : Nat → St → St × Bool} {w : Who} {bs : List (Nat × Bool)}
    (hle : ∀ m S, Le NoUnbind S (f m S).1)
    (hf : ∀ m S, bsOf S w = some bs → G S.hist → BM S m → Post (firstAble bs) (f m S)) :
    ∀ (ms : List Nat) (S : St), bsOf S w = some bs → G S.hist → (∀ m ∈ ms, BM S m) →
      Post (firstAble bs) (forMs f ms S)
  | [], _, _, g, _ => ⟨fun _ => g, by simp [forMs]⟩
  | m :: ms, S, hw, g, hb => by
    have h := hf m S hw g (hb m (by simp))
    unfold forMs; dsimp only
    split
    · rename_i e; exact ⟨by simp, fun _ => h.2 e⟩
    · rename_i e
      exact forMs_post hle hf ms _ ((hle m S).sta.bsOf hw) (h.1 (by simpa using e))
        fun m' hm => (hb m' (by simp [hm])).mono (hle m S)

theorem tOf_mem {S : St} (S' : St) : ∀ {t : Tree} {bs : List (Nat × Bool)} {d : Bool} {m : Nat}, WT S bs t →
    m ∈ tOf S' d t → ∃ y, S.mgrs[m]? = some y ∧ y.i ∈ t.els := by
  intro t
  induction t with
  | nil => intro _ _ _ _ h; simp [tOf] at h
  | el i ms k r ihk ihr =>
    intro bs d m w h
    simp only [tOf, List.mem_append, List.mem_filter] at h
    rcases h with (⟨h, _⟩ | h) | h
    · obtain ⟨y, a, b⟩ := w.2.1 m h; exact ⟨y, a, by simp [Tree.els, b]⟩
    · obtain ⟨y, a, b⟩ := ihk w.2.2.1 h; exact ⟨y, a, by simp [Tree.els, b]⟩
    · obtain ⟨y, a, b⟩ := ihr w.2.2.2 h; exact ⟨y, a, by simp [Tree.els, b]⟩
  | blk e k x b u r ihu ihr =>
    intro bs d m w h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, a, b⟩ := ihu w.2.1 h; exact ⟨y, a, by simp [Tree.els, b]⟩
    · obtain ⟨y, a, b⟩ := ihr w.2.2 h; exact ⟨y, a, by simp [Tree.els, b]⟩
  | unit key st k r ihk ihr =>
    intro bs d m w h
    rcases List.mem_append.mp h with h | h
    · split at h
      · obtain ⟨y, a, b⟩ := ihk w.1 h; exact ⟨y, a, by simp [Tree.els, b]⟩
      · simp at h
    · obtain ⟨y, a, b⟩ := ihr w.2 h; exact ⟨y, a, by simp [Tree.els, b]⟩
  | eff e c r ihr => exact fun w h => ihr w h
  | bnd _ _ _ k r ihk ihr | comp _ k r ihk ihr =>
    intro bs d m w h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨y, a, b⟩ := ihk w.1 h; exact ⟨y, a, by simp [Tree.els, b]⟩
    · obtain ⟨y, a, b⟩ := ihr w.2 h; exact ⟨y, a, by simp [Tree.els, b]⟩

/-! ## The traversal -/

/-- Content in a state: its records, the `bind:this` of its elements, and the queue `q` of its user
    effects. -/
structure Cont (S : St) (bs : List (Nat × Bool)) (t : Tree) (q : List Q) : Prop where
  wt : WT S bs t
  qb : ∀ i ∈ t.els, QB S q i
  qok : ∀ T, QOK S T [] q

theorem Cont.mono {P : Ev → Prop} {S S' : St} (h : Le P S S') {bs : List (Nat × Bool)} {t : Tree} {q : List Q}
    (k : Cont S bs t q) : Cont S' bs t q :=
  ⟨k.wt.mono h.sta, fun i hi => (k.qb i hi).mono h fun _ h => h, fun T => (k.qok T).mono h (fun _ h => h) fun _ h => h⟩

theorem qb_append {S : St} {q q' : List Q} {L L' : List Nat} (h : ∀ i ∈ L, QB S q i) (k : ∀ i ∈ L', QB S q' i) :
    ∀ i ∈ L ++ L', QB S (q ++ q') i := fun i hi => by
  rcases List.mem_append.mp hi with hi | hi
  · exact (h i hi).mono (P := Calm) (le_refl _) fun _ h => List.mem_append_left _ h
  · exact (k i hi).mono (P := Calm) (le_refl _) fun _ h => List.mem_append_right _ h

theorem qok_append {S : St} {q q' : List Q} (h : ∀ T, QOK S T [] q) (k : ∀ T, QOK S T [] q') :
    ∀ T, QOK S T [] (q ++ q') := fun T => (h T).append ((k T).more (by simp))

/-- What the traversal gives: the history is in order or ends with an exception for the first boundary of
    `bs` that can handle it, and the new content and the queue belong together. -/
structure UPost (bs : List (Nat × Bool)) (r : St × Tree × List Q × Bool) : Prop where
  ok : r.2.2.2 = false → G r.1.hist
  thrown : r.2.2.2 = true → Thrown (firstAble bs) r.1.hist
  cont : Cont r.1 bs r.2.1 r.2.2.1

theorem bm_of {S : St} {bs : List (Nat × Bool)} {t : Tree} (w : WT S bs t) (p : Pre S t.els)
    (q : ∀ i ∈ t.els, QB S [] i) {d : Bool} (S' : St) : ∀ m ∈ tOf S' d t, BM S m := fun m hm => by
  obtain ⟨y, a, b⟩ := tOf_mem S' w hm
  exact ⟨y, a, q _ b, p.un _ b⟩

theorem pause_post {e : Nat} {bs : List (Nat × Bool)} {k : Tree} {S : St} (h : bsOf S (.block e) = some bs)
    (g : G S.hist) (hb : ∀ S', ∀ m ∈ tOf S' true k, BM S m) :
    ((inBlock e (pause C e k) S).2.1 = false → G (inBlock e (pause C e k) S).1.hist) ∧
    ((inBlock e (pause C e k) S).2.1 = true → Thrown (firstAble bs) (inBlock e (pause C e k) S).1.hist) := by
  unfold inBlock inCtx pause; dsimp only
  exact forMs_post (w := .block e) (fun _ _ => transitionOut_le C _ _ _ _)
    (fun _ _ => transitionOut_post C) _ _ h g (hb _)

theorem resume_post {e p : Nat} {bs : List (Nat × Bool)} {k : Tree} {S : St}
    (h : bsOf S (.block e) = some bs) (g : G S.hist) (hb : ∀ S', ∀ m ∈ tOf S' true k, BM S m) :
    Post (firstAble bs) (inBlock e (resume C e p k) S) := by
  unfold inBlock inCtx resume Post; dsimp only
  exact forMs_post (w := .block e) (fun _ _ => transitionIn_le C _ _ _)
    (fun _ _ a b c => transitionIn_post C a b c nofun) _ _ h g (hb _)

theorem firstAble_skip {b : Nat} {a : Bool} (bs : List (Nat × Bool)) (h : a = false) :
    firstAble ((b, a) :: bs) = firstAble bs := by subst h; rfl

theorem upd_post (t : Tree) : ∀ (sel : Option (Nat × List Val × Bool)) (S : St) (bs : List (Nat × Bool)),
    WT S bs t → G S.hist → Pre S t.els → (∀ i ∈ t.els, QB S [] i) →
    (∀ s, sel = some s → bsOf S (.block s.1) = some bs) → UPost bs (upd C sel t S) := by
  have none' : ∀ (S : St) bs, ∀ s, (none : Option (Nat × List Val × Bool)) = some s →
      bsOf S (.block s.1) = some bs := by simp
  have emp : ∀ (S : St) T, QOK S T [] [] := fun _ _ => trivial
  have qm : ∀ {P : Ev → Prop} {S S' : St} {L : List Nat}, Le P S S' → (∀ i ∈ L, QB S [] i) →
      ∀ i ∈ L, QB S' [] i := fun h k i hi => (k i hi).mono h fun _ h => h
  have ql : ∀ {L L' : List Nat} {S : St}, (∀ i ∈ L ++ L', QB S [] i) → ∀ i ∈ L, QB S [] i :=
    fun h i hi => h i (List.mem_append_left _ hi)
  have qr : ∀ {L L' : List Nat} {S : St}, (∀ i ∈ L ++ L', QB S [] i) → ∀ i ∈ L', QB S [] i :=
    fun h i hi => h i (List.mem_append_right _ hi)
  have qn : ∀ {S : St} {q : List Q} {L L' : List Nat}, (∀ i ∈ L, QB S q i) → (∀ i ∈ L', QB S [] i) →
      ∀ i ∈ L ++ L', QB S q i := fun h k => by simpa using qb_append h k
  induction t with
  | nil => intro sel S bs _ g _ _ _; exact ⟨fun _ => g, by simp [upd], trivial, by simp [upd, Tree.els], emp _⟩
  | el i ms k r ihk ihr =>
    intro sel S bs w g p q _
    have q' : ∀ j ∈ k.els ++ r.els, QB S [] j := fun j hj => q j (List.mem_cons_of_mem _ hj)
    have h1 := ihk none S bs w.2.2.1 g p.tail.left (ql q') (none' _ _)
    have l1 := upd_le C k none S
    have p1 := p.tail.next (upd_live C k none S p.tail.left)
    unfold upd; dsimp only
    generalize upd C none k S = K at h1 l1 p1
    split
    · rename_i e
      refine ⟨by simp, fun _ => h1.thrown e, ⟨l1.sta.els _ _ w.1.choose_spec.1 |> fun h => ⟨_, h, w.1.choose_spec.2⟩,
        ((WT.mono (t := .el i ms k r) l1.sta w).2.1), h1.cont.wt, w.2.2.2.mono l1.sta⟩, ?_, h1.cont.qok⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (q _ (by simp [Tree.els])).mono l1 (by simp)
      · exact qn h1.cont.qb (qm l1 (qr q')) j hj
    · rename_i e
      have h2 := ihr none K.1 bs (w.2.2.2.mono l1.sta) (h1.ok (by simpa using e)) p1 (qm l1 (qr q')) (none' _ _)
      have l2 := upd_le C r none K.1
      generalize upd C none r K.1 = R at h2 l2
      have w' := WT.mono (t := .el i ms k r) (l1.trans l2).sta w
      refine ⟨h2.ok, h2.thrown, ⟨w'.1, w'.2.1, (h1.cont.mono l2).wt, h2.cont.wt⟩, ?_,
        qok_append (h1.cont.mono l2).qok h2.cont.qok⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (q _ (by simp [Tree.els])).mono (l1.trans l2) (by simp)
      · exact qb_append (h1.cont.mono l2).qb h2.cont.qb j hj
  | comp us k r ihk ihr =>
    intro sel S bs w g p q _
    have h1 := ihk none S bs w.1 g (Pre.left p) (ql q) (none' _ _)
    have l1 := upd_le C k none S
    have p1 := p.next (upd_live C k none S (Pre.left p))
    unfold upd; dsimp only
    generalize upd C none k S = K at h1 l1 p1
    generalize h0 : (us.filter (fun u => S.dirty.contains u.1)).map (fun u => Q.user u.1 u.2) = q0
    have hq0 : ∀ (S : St) T, QOK S T [] q0 := fun _ _ => .plain (by subst h0; simp)
    have hq0' : ∀ {S : St} {q : List Q} {L : List Nat}, (∀ i ∈ L, QB S q i) → ∀ i ∈ L, QB S (q0 ++ q) i :=
      fun h i hi => (h i hi).mono (P := Calm) (le_refl _) fun _ h => List.mem_append_right _ h
    split
    · rename_i e
      exact ⟨by simp, fun _ => h1.thrown e, ⟨h1.cont.wt, w.2.mono l1.sta⟩,
        hq0' (qn h1.cont.qb (qm l1 (qr q))), qok_append (hq0 _) h1.cont.qok⟩
    · rename_i e
      have h2 := ihr none K.1 bs (w.2.mono l1.sta) (h1.ok (by simpa using e)) p1 (qm l1 (qr q)) (none' _ _)
      have l2 := upd_le C r none K.1
      generalize upd C none r K.1 = R at h2 l2
      exact ⟨h2.ok, h2.thrown, ⟨(h1.cont.mono l2).wt, h2.cont.wt⟩,
        qb_append (hq0' (h1.cont.mono l2).qb) h2.cont.qb,
        qok_append (qok_append (hq0 _) (h1.cont.mono l2).qok) h2.cont.qok⟩
  | eff e c r ihr =>
    intro sel S bs w g p q _
    unfold upd; dsimp only
    have l1 : Le Calm S (if S.dirty.contains e then runEff C e c S else S) := by
      split
      · rename_i h; exact runEff_le C c (.inl (by simpa using h))
      · exact le_refl S
    generalize (if S.dirty.contains e then runEff C e c S else S) = T at l1
    have h2 := ihr none T bs (WT.mono (t := r) l1.sta w) (l1.gCalm g) ((l1.noUnbind.live p).pre p) (qm l1 q)
      (none' _ _)
    exact ⟨h2.ok, h2.thrown, ⟨h2.cont.wt, h2.cont.qb, h2.cont.qok⟩⟩
  | bnd b a f k r ihk ihr =>
    intro sel S bs w g p q _
    have h1 := ihk none S ((b, a) :: bs) w.1 g (Pre.left p) (ql q) (none' _ _)
    have l1 := upd_le C k none S
    have v1 := upd_live C k none S (Pre.left p)
    have p1 := p.next v1
    unfold upd; dsimp only
    generalize upd C none k S = K at h1 l1 p1 v1
    split
    · rename_i e
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
      exact ⟨by simp, fun _ => firstAble_skip bs e.2 ▸ h1.thrown e.1, ⟨h1.cont.wt, w.2.mono l1.sta⟩,
        qn h1.cont.qb (qm l1 (qr q)), h1.cont.qok⟩
    rename_i ne
    split
    · rename_i e
      have ha : a = true := by simpa [e] using ne
      subst ha
      have g1 : G (emit (.fail b) K.1).hist := (h1.thrown e).close
      have lf := fail_le b K.1
      have ld := destroy_le K.2.1 (emit (.fail b) K.1)
      have v2 := (v1.trans (lf.noUnbind.live (v1.pre p.left))).trans ld.gone
      have l3 := (l1.trans lf.top).trans ld.top
      have h2 := ihr none _ bs (w.2.mono l3.sta) (ld.gDes g1) (p.next v2) (qm l3 (qr q)) (none' _ _)
      have l4 := upd_le C r none (destroy K.2.1 (emit (.fail b) K.1))
      generalize upd C none r (destroy K.2.1 (emit (.fail b) K.1)) = R at h2 l4
      exact ⟨h2.ok, h2.thrown, ⟨trivial, h2.cont.wt⟩, qb_append (L := []) (by simp) h2.cont.qb,
        qok_append ((h1.cont.mono (lf.top.trans ld.top)).mono l4).qok h2.cont.qok⟩
    · rename_i e
      have h2 := ihr none K.1 bs (w.2.mono l1.sta) (h1.ok (by simpa using e)) p1 (qm l1 (qr q)) (none' _ _)
      have l2 := upd_le C r none K.1
      generalize upd C none r K.1 = R at h2 l2
      exact ⟨h2.ok, h2.thrown, ⟨(h1.cont.mono l2).wt, h2.cont.wt⟩,
        qb_append (h1.cont.mono l2).qb h2.cont.qb, qok_append (h1.cont.mono l2).qok h2.cont.qok⟩
  | blk e k x b u r ihu ihr =>
    intro sel S bs w g p q _
    have hw : bsOf S (.block e) = some bs := by
      obtain ⟨y, a, rfl⟩ := w.1; simp [bsOf, a]
    unfold upd; dsimp only
    split
    · rename_i h
      have hd : e ∈ S.dirty ∨ S.effs.length ≤ e := .inl (by simpa using h)
      have l1 := rerun_le C k x b u hd
      have v1 := rerun_live C e k x b u hd p.nil
      have c1 : Cont (rerun C e k x b u S).1 bs (rerun C e k x b u S).2.2.1 (rerun C e k x b u S).2.2.2 := by
        have hE : ((runEff C e [.read (.src x)] S).effs[e]?.map (·.bs)).getD [] = bs := by
          rw [show (runEff C e [.read (.src x)] S).effs = S.effs from by simp [runEff, inCtx, runCode, act, emit]]
          obtain ⟨y, a, rfl⟩ := w.1; simp [a]
        have key := fun (P : Pos) (hP : P.bs = bs) ks T => instU_post (f := inst C b P) (bs := bs)
          (fun S => inst_le C b P S) (fun S => hP ▸ inst_post C b P S) ks T
        exact ⟨(key _ hE _ _).1, (key _ hE _ _).2.1, (key _ hE _ _).2.2⟩
      have p1 := Pre.next (L := []) (M := u.els ++ r.els) p v1
      generalize rerun C e k x b u S = N at l1 v1 c1 p1
      have h2 := ihu (some (e, N.2.1, k == .dyn && !N.2.1.isEmpty)) N.1 bs (w.2.1.mono l1.sta) (l1.gCalm g)
        p1.left (qm l1 (ql q)) (by rintro s ⟨⟩; exact l1.sta.bsOf hw)
      have v2 := upd_live C u (some (e, N.2.1, k == .dyn && !N.2.1.isEmpty)) N.1 p1.left
      have l2 := upd_le C u (some (e, N.2.1, k == .dyn && !N.2.1.isEmpty)) N.1
      have p2 := p1.next v2
      generalize upd C (some (e, N.2.1, k == .dyn && !N.2.1.isEmpty)) u N.1 = K at h2 v2 l2 p2
      have cu : Cont K.1 bs (K.2.1.append N.2.2.1) (N.2.2.2 ++ K.2.2.1) := by
        refine ⟨h2.cont.wt.append (c1.mono l2).wt, fun i hi => ?_, qok_append (c1.mono l2).qok h2.cont.qok⟩
        rw [append_els] at hi
        exact qb_append (c1.mono l2).qb h2.cont.qb i (List.mem_append.mpr (List.mem_append.mp hi).symm)
      have l3 := l1.top.trans l2
      split
      · rename_i e
        exact ⟨by simp, fun _ => h2.thrown e, ⟨(WT.mono (t := .blk _ k x b u r) l3.sta w).1, cu.wt, w.2.2.mono l3.sta⟩,
          qn cu.qb (qm l3 (qr q)), cu.qok⟩
      · rename_i e
        have h4 := ihr none K.1 bs (w.2.2.mono l3.sta) (h2.ok (by simpa using e)) p2 (qm l3 (qr q)) (none' _ _)
        have l4 := upd_le C r none K.1
        generalize upd C none r K.1 = R at h4 l4
        exact ⟨h4.ok, h4.thrown, ⟨(WT.mono (t := .blk _ k x b u r) (l3.trans l4).sta w).1, (cu.mono l4).wt, h4.cont.wt⟩,
          qb_append (cu.mono l4).qb h4.cont.qb, qok_append (cu.mono l4).qok h4.cont.qok⟩
    · have h1 := ihu none S bs w.2.1 g (Pre.left p) (ql q) (none' _ _)
      have l1 := upd_le C u none S
      have p1 := p.next (upd_live C u none S (Pre.left p))
      generalize upd C none u S = K at h1 l1 p1
      split
      · rename_i e
        exact ⟨by simp, fun _ => h1.thrown e, ⟨(WT.mono (t := .blk _ k x b u r) l1.sta w).1, h1.cont.wt, w.2.2.mono l1.sta⟩,
          qn h1.cont.qb (qm l1 (qr q)), h1.cont.qok⟩
      · rename_i e
        have h2 := ihr none K.1 bs (w.2.2.mono l1.sta) (h1.ok (by simpa using e)) p1 (qm l1 (qr q)) (none' _ _)
        have l2 := upd_le C r none K.1
        generalize upd C none r K.1 = R at h2 l2
        exact ⟨h2.ok, h2.thrown, ⟨(WT.mono (t := .blk _ k x b u r) (l1.trans l2).sta w).1, (h1.cont.mono l2).wt, h2.cont.wt⟩,
          qb_append (h1.cont.mono l2).qb h2.cont.qb, qok_append (h1.cont.mono l2).qok h2.cont.qok⟩
  | unit key st k r ihk ihr =>
    intro sel S bs w g p q hs
    have pk := Pre.left p
    have two : ∀ (sel' : Option (Nat × List Val × Bool)) (st' : USt) (K : St × Tree × List Q × Bool),
        (∀ s, sel' = some s → bsOf S (.block s.1) = some bs) → UPost bs K →
        Le (fun _ => True) S K.1 → Pre K.1 r.els →
        (K.2.2.2 = true → UPost bs (K.1, .unit key st' K.2.1 r, K.2.2.1, true)) ∧
        (K.2.2.2 = false → UPost bs ((upd C sel' r K.1).1, .unit key st' K.2.1 (upd C sel' r K.1).2.1,
          K.2.2.1 ++ (upd C sel' r K.1).2.2.1, (upd C sel' r K.1).2.2.2)) := by
      intro sel' st' K hs' h1 l1 p1
      refine ⟨fun e => ⟨by simp, fun _ => h1.thrown e, ⟨h1.cont.wt, w.2.mono l1.sta⟩,
        qn h1.cont.qb (qm l1 (qr q)), h1.cont.qok⟩, fun e => ?_⟩
      have h2 := ihr sel' K.1 bs (w.2.mono l1.sta) (h1.ok e) p1 (qm l1 (qr q))
        fun s e => l1.sta.bsOf (hs' s e)
      have l2 := upd_le C r sel' K.1
      exact ⟨h2.ok, h2.thrown, ⟨(h1.cont.mono l2).wt, h2.cont.wt⟩, qb_append (h1.cont.mono l2).qb h2.cont.qb,
        qok_append (h1.cont.mono l2).qok h2.cont.qok⟩
    have gone : ∀ (T : St), G T.hist → Le (fun _ => True) S T → Live S T k.els [] →
        UPost bs (upd C sel r T) := fun T gT lT vT =>
      ihr sel T bs (w.2.mono lT.sta) gT (p.next vT) (qm lT (qr q)) fun s e => lT.sta.bsOf (hs s e)
    have rest : ∀ (sel' : Option (Nat × List Val × Bool)) (st' : USt) (T : St),
        (∀ s, sel' = some s → bsOf S (.block s.1) = some bs) → G T.hist → Le NoUnbind S T →
        UPost bs ((upd C sel' r T).1, .unit key st' k (upd C sel' r T).2.1, (upd C sel' r T).2.2.1,
          (upd C sel' r T).2.2.2) := fun sel' st' T hs' gT lT =>
      (two sel' st' (T, k, [], false) hs' ⟨fun _ => gT, by simp, w.1.mono lT.sta, qm lT (ql q), emp _⟩ lT.top
        (p.next (lT.live pk))).2 rfl
    have whole : ∀ (sel' : Option (Nat × List Val × Bool)) (st' : USt) (T : St),
        (∀ s, sel' = some s → bsOf S (.block s.1) = some bs) → G T.hist → Le NoUnbind S T →
        ((upd C none k T).2.2.2 = true → UPost bs ((upd C none k T).1, .unit key st' (upd C none k T).2.1 r,
          (upd C none k T).2.2.1, true)) ∧
        ((upd C none k T).2.2.2 = false → UPost bs ((upd C sel' r (upd C none k T).1).1,
          .unit key st' (upd C none k T).2.1 (upd C sel' r (upd C none k T).1).2.1,
          (upd C none k T).2.2.1 ++ (upd C sel' r (upd C none k T).1).2.2.1,
          (upd C sel' r (upd C none k T).1).2.2.2)) := by
      intro sel' st' T hs' gT lT
      have pT := (lT.live pk).pre pk
      exact two sel' st' (upd C none k T) hs' (ihk none T bs (w.1.mono lT.sta) gT pT (qm lT (ql q)) (none' _ _))
        (lT.top.trans (upd_le C k none T)) (p.next ((lT.live pk).trans (upd_live C k none T pT)))
    unfold upd
    split
    · rename_i e ks now
      have hw := hs _ rfl
      split
      · have h := whole (some (e, ks, now)) .on S hs g (le_refl S)
        dsimp only
        split
        · rename_i c; exact h.1 c
        · rename_i c; exact h.2 (by simpa using c)
      split
      · have l := destroy_le k S
        exact gone _ (l.gDes g) l.top l.gone
      · have l1 : Le NoUnbind S (inBlock e (pause C e k) S).1 := inCtx_le (pause_le C e k _)
        have h1 := pause_post C (k := k) hw g (bm_of (w.1 : WT S bs k) pk (ql q))
        dsimp only
        generalize inBlock e (pause C e k) S = K at l1 h1
        split
        · rename_i c
          exact ⟨by simp, fun _ => h1.2 c, WT.mono (t := .unit key _ k r) l1.sta w, qm l1 q, emp _⟩
        rename_i c
        have g1 := h1.1 (by simpa using c)
        split
        · have l := destroy_le k K.1
          exact gone _ (l.gDes g1) (l1.top.trans l.top) ((l1.live pk).trans l.gone)
        · exact rest _ _ _ hs g1 l1
    · rename_i e ks now p'
      have hw := hs _ rfl
      split
      · have l1 : Le NoUnbind S (inBlock e (resume C e p' k) S).1 := inCtx_le (resume_le C e p' k _)
        have h1 := resume_post C (p := p') (k := k) hw g (bm_of (w.1 : WT S bs k) pk (ql q))
        dsimp only
        generalize inBlock e (resume C e p' k) S = K at l1 h1
        split
        · rename_i c
          exact ⟨by simp, fun _ => h1.2 c, WT.mono (t := .unit key .on k r) l1.sta w, qm l1 q, emp _⟩
        rename_i c
        have h := whole (some (e, ks, now)) .on K.1 hs (h1.1 (by simpa using c)) l1
        split
        · rename_i c; exact h.1 c
        · rename_i c; exact h.2 (by simpa using c)
      · exact rest _ _ _ hs g (le_refl S)
    · have h := whole none .on S (none' _ _) g (le_refl S)
      dsimp only
      split
      · rename_i c; exact h.1 c
      · rename_i c; exact h.2 (by simpa using c)
    · exact rest _ _ _ (none' _ _) g (le_refl S)

end SvelteRender.Pkg13Transitions04
