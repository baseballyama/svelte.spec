/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: what holds in every state that `mount` and
  the operations reach (`Reach.inv`): what the events of the history say (`GI`), their order and the
  content (`SI`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Order

namespace SvelteRender.Pkg13Transitions04

variable (C : Ctx)

/-! ## The invariants -/

/-- What the events of the history say (`EvOK`, `ScOK`); `sc` is what the history determines; the
    listeners of the event attributes have been added; every dependency is a read of an effect's own
    code (transition.fn.untracked). -/
structure GI (S : St) : Prop where
  ok : ∀ e ∈ S.hist, EvOK S e
  sc : S.sc = S.hist.foldl Sc.step {}
  scok : ScOK S {} S.hist
  attr : Attr S
  deps : ∀ r s, (r, s) ∈ S.deps → OwnRead S.hist r s

/-- The order of the history (`G`) and, unless an exception left a flush, the content: its boundaries
    (`WT`), its elements (`Pre`), and their `bind:this`, which have all been assigned (`QB`). -/
structure SI (S : St) : Prop where
  g : G S.hist
  content : S.halted = false → WT S [] S.tree ∧ Pre S S.tree.els ∧ ∀ i ∈ S.tree.els, QB S [] i

theorem GI.le {P : Ev → Prop} {S S' : St} (h : Le P S S') (g : GI S) : GI S' := by
  obtain ⟨t, h1, h2, _, h4, h5, h6, _⟩ := h.hist
  refine ⟨fun e he => ?_, ?_, ?_, h.attr g.attr, fun r s hr => ?_⟩
  · rw [h1] at he
    exact (List.mem_append.mp he).elim (fun k => (g.ok e k).mono h.sta) (h2 e)
  · rw [h4, g.sc, h1, List.foldl_append]
  · rw [h1]; exact (g.scok.mono h.sta).append (g.sc ▸ h5 g.attr)
  · rw [h1]
    rcases h6 r s hr with k | ⟨e, v, a, b⟩
    · obtain ⟨e, v, a, b⟩ := g.deps r s k; exact ⟨e, v, a, List.mem_append_left _ b⟩
    · exact ⟨e, v, a, List.mem_append_right _ b⟩

theorem Sta.same {S S' : St} (h1 : S'.els = S.els) (h2 : S'.effs = S.effs) (h3 : S'.mgrs = S.mgrs) :
    Sta S S' :=
  ⟨fun _ _ h => h1 ▸ h, fun _ _ h => h2 ▸ h, fun _ y h => ⟨y, h3 ▸ h, rfl, rfl⟩, by rw [h2]; exact Nat.le_refl _⟩

theorem GI.same {S S' : St} (g : GI S) (h1 : S'.els = S.els) (h2 : S'.effs = S.effs) (h3 : S'.mgrs = S.mgrs)
    (h4 : S'.hist = S.hist) (h5 : S'.sc = S.sc) (h6 : S'.deps = S.deps) : GI S' where
  ok e he := (g.ok e (h4 ▸ he)).mono (.same h1 h2 h3)
  sc := by rw [h5, h4]; exact g.sc
  scok := by rw [h4]; exact g.scok.mono (.same h1 h2 h3)
  attr i x hx := by rw [h1] at hx; rw [h5]; exact g.attr i x hx
  deps r s hr := by rw [h4]; exact g.deps r s (h6 ▸ hr)

/-- Records and events are only added. -/
def Gr (S S' : St) : Prop := Sta S S' ∧ ∀ e ∈ S.hist, e ∈ S'.hist

theorem Le.gr {P : Ev → Prop} {S S' : St} (h : Le P S S') : Gr S S' := ⟨h.sta, fun _ => h.mem⟩

theorem Gr.trans {a b c : St} (h : Gr a b) (k : Gr b c) : Gr a c :=
  ⟨h.1.trans k.1, fun e he => k.2 e (h.2 e he)⟩

theorem QB.gr {S S' : St} (h : Gr S S') {q q' : List Q} (hq : ∀ x ∈ q, x ∈ q') {i : Nat} (k : QB S q i) :
    QB S' q' i := by
  obtain ⟨x, a, b⟩ := k
  exact ⟨x, h.1.els _ _ a, fun n hn => (b n hn).imp (h.2 _) (hq _)⟩

theorem QOK.gr {S S' : St} (h : Gr S S') {T T' : List Nat} (ht : ∀ i ∈ T', i ∈ T) :
    ∀ {q pre : List Q}, QOK S T pre q → QOK S' T' pre q
  | [], _, _ => trivial
  | x :: q, pre, k => ⟨fun m i e => by
      obtain ⟨⟨y, a, b⟩, c⟩ := k.1 m i e
      obtain ⟨y', a', b', _⟩ := h.1.mgrs _ _ a
      exact ⟨⟨y', a', b'.trans b⟩, fun hi => (c (ht i hi)).gr h fun _ h => h⟩, QOK.gr h ht k.2⟩

/-! ## InvokeErrorBoundary -/

/-- What `failT` from an element with the record `x` does in the content `t`, which has the boundaries
    `bs` around it. -/
structure FPost (S : St) (bs : List (Nat × Bool)) (x : ElI) (i : Nat) (t : Tree) (r : St × Tree × Way) :
    Prop where
  no : r.2.2 = .no → r.1 = S ∧ r.2.1 = t ∧ i ∉ t.els
  up : r.2.2 = .up → r.1 = S ∧ r.2.1 = t ∧ firstAble x.bs = firstAble bs
  done : r.2.2 = .done → ∃ k b, r.1 = destroy k (emit (.fail b) S) ∧ firstAble x.bs = some b ∧
    WT S bs r.2.1 ∧ t.els.Perm (k.els ++ r.2.1.els)

theorem perm_left {a b c d : List Nat} (h : a.Perm (b ++ c)) : (a ++ d).Perm (b ++ (c ++ d)) := by
  rw [← List.append_assoc]; exact h.append_right d

theorem perm_right {a b c d : List Nat} (h : a.Perm (b ++ c)) : (d ++ a).Perm (b ++ (d ++ c)) :=
  (h.append_left d).trans (by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right c)

theorem failT_post {S : St} {i : Nat} {x : ElI} (hx : S.els[i]? = some x) (t : Tree) :
    ∀ bs, WT S bs t → FPost S bs x i t (failT i t S) := by
  induction t with
  | nil => exact fun _ _ => ⟨fun _ => ⟨rfl, rfl, by simp [Tree.els]⟩, by simp [failT], by simp [failT]⟩
  | el j ms k r ihk ihr =>
    intro bs w
    have hk := ihk bs w.2.2.1
    have hr := ihr bs w.2.2.2
    unfold failT
    split
    · rename_i e; subst e
      obtain ⟨y, a, b⟩ := w.1
      rw [hx] at a; cases a
      exact ⟨by simp, fun _ => ⟨rfl, rfl, by rw [b]⟩, by simp⟩
    rename_i ne
    split
    · rename_i S1 k1 e
      rw [e] at hk
      obtain ⟨rfl, rfl, nk⟩ := hk.no rfl
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hr.no h
        exact ⟨a, by simp only [b], by simp [Tree.els, nk, c, Ne.symm ne]⟩
      · obtain ⟨a, b, c⟩ := hr.up h
        exact ⟨a, by simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hr.done h
        exact ⟨K, b, a1, a2, ⟨w.1, w.2.1, w.2.2.1, a3⟩, perm_right (d := j :: k1.els) a4⟩
    · rename_i S1 k1 w1 hw e
      rw [e] at hk
      refine ⟨fun h => absurd h hw, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hk.up h
        exact ⟨a, by simp only at b; simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hk.done h
        exact ⟨K, b, a1, a2, ⟨w.1, w.2.1, a3, w.2.2.2⟩, perm_right (d := [j]) (perm_left a4)⟩
  | blk e kd y b k r ihk ihr =>
    intro bs w
    have hk := ihk bs w.2.1
    have hr := ihr bs w.2.2
    unfold failT
    split
    · rename_i S1 k1 e
      rw [e] at hk
      obtain ⟨rfl, rfl, nk⟩ := hk.no rfl
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hr.no h
        exact ⟨a, by simp only [b], by simp [Tree.els, nk, c]⟩
      · obtain ⟨a, b, c⟩ := hr.up h
        exact ⟨a, by simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hr.done h
        exact ⟨K, b, a1, a2, ⟨w.1, w.2.1, a3⟩, perm_right (d := k1.els) a4⟩
    · rename_i S1 k1 w1 hw e
      rw [e] at hk
      refine ⟨fun h => absurd h hw, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hk.up h
        exact ⟨a, by simp only at b; simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hk.done h
        exact ⟨K, b, a1, a2, ⟨w.1, a3, w.2.2⟩, perm_left a4⟩
  | unit _ _ k r ihk ihr | comp _ k r ihk ihr =>
    intro bs w
    have hk := ihk bs w.1
    have hr := ihr bs w.2
    unfold failT
    split
    · rename_i S1 k1 e
      rw [e] at hk
      obtain ⟨rfl, rfl, nk⟩ := hk.no rfl
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hr.no h
        exact ⟨a, by simp only [b], by simp [Tree.els, nk, c]⟩
      · obtain ⟨a, b, c⟩ := hr.up h
        exact ⟨a, by simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hr.done h
        exact ⟨K, b, a1, a2, ⟨w.1, a3⟩, perm_right (d := k1.els) a4⟩
    · rename_i S1 k1 w1 hw e
      rw [e] at hk
      refine ⟨fun h => absurd h hw, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hk.up h
        exact ⟨a, by simp only at b; simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hk.done h
        exact ⟨K, b, a1, a2, ⟨a3, w.2⟩, perm_left a4⟩
  | eff e c r ihr =>
    intro bs w
    have hr := ihr bs w
    unfold failT
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, b, c⟩ := hr.no h; exact ⟨a, by simp only [b], c⟩
    · obtain ⟨a, b, c⟩ := hr.up h; exact ⟨a, by simp only [b], c⟩
    · obtain ⟨K, b, a1, a2, a3, a4⟩ := hr.done h; exact ⟨K, b, a1, a2, a3, a4⟩
  | bnd b0 able f k r ihk ihr =>
    intro bs w
    have hk := ihk _ w.1
    have hr := ihr bs w.2
    unfold failT
    split
    · rename_i S1 k1 e
      rw [e] at hk
      obtain ⟨rfl, rfl, nk⟩ := hk.no rfl
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := hr.no h
        exact ⟨a, by simp only [b], by simp [Tree.els, nk, c]⟩
      · obtain ⟨a, b, c⟩ := hr.up h
        exact ⟨a, by simp only [b], c⟩
      · obtain ⟨K, b, a1, a2, a3, a4⟩ := hr.done h
        exact ⟨K, b, a1, a2, ⟨w.1, a3⟩, perm_right (d := k1.els) a4⟩
    · rename_i S1 k1 e
      rw [e] at hk
      obtain ⟨rfl, rfl, c⟩ := hk.up rfl
      split
      · rename_i ha; subst ha
        refine ⟨by simp, by simp, fun _ => ⟨k1, b0, rfl, c, ⟨trivial, w.2⟩, ?_⟩⟩
        simp [Tree.els]
      · rename_i ha
        exact ⟨by simp, fun _ => ⟨rfl, rfl, c.trans (firstAble_skip bs (by simpa using ha))⟩, by simp⟩
    · rename_i S1 k1 e
      rw [e] at hk
      obtain ⟨K, b, a1, a2, a3, a4⟩ := hk.done rfl
      exact ⟨by simp, by simp, fun _ => ⟨K, b, a1, a2, ⟨a3, w.2⟩, perm_left a4⟩⟩

/-! ## User effects -/

/-- The invariant while the queue runs: `pre` has run, `q` has not. -/
structure RI (S : St) (pre q : List Q) : Prop where
  gi : GI S
  g : G S.hist
  wt : S.halted = false → WT S [] S.tree
  dist : S.halted = false → Pre S S.tree.els
  qok : S.halted = false → QOK S S.tree.els pre q
  qb : S.halted = false → ∀ i ∈ S.tree.els, QB S (pre ++ q) i
  ran : S.halted = false → ∀ i ∈ S.tree.els, ∀ b, .bind b i ∈ pre → .bound b i ∈ S.hist

theorem RI.next {P : Ev → Prop} (hP : ∀ e, P e → NoUnbind e) {S S' : St} {pre q : List Q} {x : Q} (h : RI S pre (x :: q)) (hh : S.halted = false)
    (l : Le P S S') (g : G S'.hist) (hx : ∀ b i, x = .bind b i → i ∈ S.tree.els → .bound b i ∈ S'.hist) :
    RI S' (x :: pre) q := by
  have l' := l.imp hP
  refine ⟨h.gi.le l, g, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> rw [l.tree]
  · exact (h.wt hh).mono l.sta
  · exact (l'.live (h.dist hh)).pre (h.dist hh)
  · exact (h.qok hh).2.gr l.gr fun _ h => h
  · exact fun i hi => (h.qb hh i hi).gr l.gr (by simp; grind)
  · intro i hi b hb
    rcases List.mem_cons.mp hb with e | hb
    · exact hx b i e.symm hi
    · exact l.mem (h.ran hh i hi b hb)

theorem halt_ri {S : St} {pre q : List Q} (gi : GI S) (h : Thrown none S.hist) : RI (halt S) pre q := by
  have l : Le Calm S (emit .uncaught S) := le_emit trivial trivial (fun _ => trivial) (by simp)
  exact ⟨(gi.le l).same rfl rfl rfl rfl rfl rfl, h.close, nofun, nofun, nofun, nofun, nofun⟩

theorem runQ1_ri {S : St} {pre q : List Q} {x : Q} (h : RI S pre (x :: q)) (hh : S.halted = false) :
    RI (runQ1 C S x) (x :: pre) q := by
  have stay : (∀ b i, x = .bind b i → i ∉ S.tree.els) → RI S (x :: pre) q := fun hx =>
    h.next (P := Calm) (fun _ => Calm.noUnbind) hh (le_refl S) h.g fun b i e hi => absurd hi (hx b i e)
  cases x with
  | bind b i =>
    unfold runQ1; dsimp only
    split
    · have l : Le Calm S (emit (.bound b i) S) := le_emit trivial trivial (fun _ => trivial) (by simp)
      refine h.next (fun _ => Calm.noUnbind) hh l (l.gCalm h.g) ?_
      rintro _ _ ⟨⟩ _; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · rename_i c
      refine stay ?_
      rintro _ _ ⟨⟩; simpa using c
  | attach i =>
    unfold runQ1; dsimp only
    split
    · split
      · have l := le_foldl (P := Calm) (f := fun S (n : String × Bool × HD) =>
          emit (.added (nodeOf i) (.native n.1 n.2.1 n.2.2)) S)
          (fun S n => le_emit trivial trivial (fun _ => trivial) (by simp)) (by assumption : ElI).d.natives S
        exact h.next (fun _ => Calm.noUnbind) hh l (l.gCalm h.g) (by simp)
      · exact stay (by simp)
    · exact stay (by simp)
  | user e c =>
    unfold runQ1; dsimp only
    split
    · rename_i d
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at d
      have l := runEff_le C c (.inl d.2 : e ∈ S.dirty ∨ S.effs.length ≤ e)
      exact h.next (fun _ => Calm.noUnbind) hh l (l.gCalm h.g) (by simp)
    · exact stay (by simp)
  | intro m i =>
    unfold runQ1; dsimp only
    split
    rotate_left
    · exact stay (by simp)
    rename_i d
    have hi : i ∈ S.tree.els := by simpa using d
    obtain ⟨⟨y, hy, yi⟩, hq⟩ := (h.qok hh).1 m i rfl
    obtain ⟨x, hx, hb⟩ := hq hi
    have bm : BM S m := by
      refine ⟨y, hy, ⟨x, by rw [yi]; exact hx, fun b e => .inl ?_⟩, by rw [yi]; exact (h.dist hh).un i hi⟩
      rw [yi]
      exact (hb b e).elim id (h.ran hh i hi b)
    have hw : bsOf S (.target i) = some x.bs := by simp [bsOf, hx]
    have l : Le NoUnbind S (inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S).1 :=
      inCtx_le (transitionIn_le C _ _ _)
    have p : Post (firstAble x.bs)
        (inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S) := by
      unfold inCtx Post; dsimp only
      exact transitionIn_post C (w := .target i) (S := { S with rx := some (.intro m), ax := some (.intro m), unt := true })
        hw h.g bm (by rintro _ ⟨⟩ z hz; have := hz.symm.trans hy; cases this; exact yi)
    generalize inCtx (some (.intro m)) (some (.intro m)) true (transitionIn C (.target i) m) S = K at l p
    split
    rotate_left
    · rename_i c
      exact h.next (fun _ h => h) hh l (p.1 (by simpa using c)) (by simp)
    rename_i c
    have th := p.2 c
    have gi := h.gi.le l
    have w1 : WT K.1 [] K.1.tree := by rw [l.tree]; exact (h.wt hh).mono l.sta
    have F := failT_post (l.sta.els _ _ hx) K.1.tree [] w1
    have p1 : Pre K.1 K.1.tree.els := by rw [l.tree]; exact (l.live (h.dist hh)).pre (h.dist hh)
    have nn : (failT i K.1.tree K.1).2.2 ≠ .no := fun e => (F.no e).2.2 (l.tree ▸ hi)
    split
    · rename_i S2 tr e
      rw [e] at F
      obtain ⟨k, b, rfl, a2, a3, a4⟩ := F.done rfl
      rw [a2] at th
      have lf := fail_le b K.1
      have ld := destroy_le k (emit (.fail b) K.1)
      have gr : Gr K.1 { destroy k (emit (.fail b) K.1) with tree := tr } :=
        (lf.gr.trans ld.gr).trans ⟨.same rfl rfl rfl, fun _ h => h⟩
      have p2 : Pre K.1 (k.els ++ tr.els) := ⟨a4.nodup_iff.mp p1.nd, fun i hi => p1.lt i (a4.mem_iff.mpr hi),
        fun i hi => p1.un i (a4.mem_iff.mpr hi), p1.old⟩
      have p3 := p2.next ((lf.noUnbind.live p2.left).trans ld.gone)
      have sub : ∀ j ∈ tr.els, j ∈ S.tree.els := fun j hj =>
        l.tree ▸ a4.mem_iff.mpr (List.mem_append_right _ hj)
      have gr' := l.gr.trans gr
      exact ⟨((gi.le lf).le ld).same rfl rfl rfl rfl rfl rfl, ld.gDes th.close, fun _ => a3.mono gr.1,
        fun _ => ⟨p3.nd, p3.lt, p3.un, p3.old⟩, fun _ => (h.qok hh).2.gr gr' sub,
        fun _ i hi => (h.qb hh i (sub i hi)).gr gr' (by simp; grind),
        fun _ i hi b hb => gr'.2 _ (h.ran hh i (sub i hi) b (by simpa using hb))⟩
    · rename_i S2 tr w ne e
      rw [e] at F nn
      have up : w = .up := by cases w <;> simp_all
      obtain ⟨rfl, _, c2⟩ := F.up up
      exact halt_ri gi (by rw [c2] at th; exact th)

theorem runQ_inv : ∀ (q : List Q) {S : St} {pre : List Q}, RI S pre q → GI (runQ C q S) ∧ SI (runQ C q S)
  | [], S, pre, h => ⟨h.gi, h.g, fun hh => ⟨h.wt hh, h.dist hh, fun i hi => by
      obtain ⟨x, a, b⟩ := h.qb hh i hi
      exact ⟨x, a, fun n hn => .inl ((b n hn).elim id fun k => h.ran hh i hi n (by simpa using k))⟩⟩⟩
  | x :: q, S, pre, h => by
    unfold runQ
    split
    · rename_i hh; exact ⟨h.gi, h.g, fun e => absurd e (by simp [hh])⟩
    · rename_i hh; exact runQ_inv q (runQ1_ri C h (by simpa using hh))

/-! ## Operations -/

theorem sweep_post (t : Tree) : ∀ (S : St) (bs : List (Nat × Bool)), WT S bs t →
    WT (sweep t S).1 bs (sweep t S).2 ∧ ∀ i ∈ (sweep t S).2.els, i ∈ t.els := by
  induction t with
  | nil => exact fun _ _ w => ⟨w, by simp [sweep]⟩
  | el i ms k r ihk ihr =>
    intro S bs w
    have l1 := sweep_le k S
    have h1 := ihk S bs w.2.2.1
    have h2 := ihr (sweep k S).1 bs (w.2.2.2.mono l1.sta)
    have l2 := sweep_le r (sweep k S).1
    have w' := WT.mono (t := .el i ms k r) (l1.sta.trans l2.sta) w
    refine ⟨⟨w'.1, w'.2.1, h1.1.mono l2.sta, h2.1⟩, fun j hj => ?_⟩
    simp only [sweep, Tree.els, List.mem_cons, List.mem_append] at hj ⊢
    exact hj.imp id (.imp (h1.2 j) (h2.2 j))
  | blk e kd x b k r ihk ihr =>
    intro S bs w
    have l1 := sweep_le k S
    have h1 := ihk S bs w.2.1
    have h2 := ihr (sweep k S).1 bs (w.2.2.mono l1.sta)
    have l2 := sweep_le r (sweep k S).1
    have w' := WT.mono (t := .blk e kd x b k r) (l1.sta.trans l2.sta) w
    refine ⟨⟨w'.1, h1.1.mono l2.sta, h2.1⟩, fun j hj => ?_⟩
    simp only [sweep, Tree.els, List.mem_append] at hj ⊢
    exact hj.imp (h1.2 j) (h2.2 j)
  | bnd _ _ _ k r ihk ihr =>
    intro S bs w
    have l1 := sweep_le k S
    have h1 := ihk S _ w.1
    have h2 := ihr (sweep k S).1 bs (w.2.mono l1.sta)
    have l2 := sweep_le r (sweep k S).1
    refine ⟨⟨h1.1.mono l2.sta, h2.1⟩, fun j hj => ?_⟩
    simp only [sweep, Tree.els, List.mem_append] at hj ⊢
    exact hj.imp (h1.2 j) (h2.2 j)
  | comp _ k r ihk ihr =>
    intro S bs w
    have l1 := sweep_le k S
    have h1 := ihk S bs w.1
    have h2 := ihr (sweep k S).1 bs (w.2.mono l1.sta)
    have l2 := sweep_le r (sweep k S).1
    refine ⟨⟨h1.1.mono l2.sta, h2.1⟩, fun j hj => ?_⟩
    simp only [sweep, Tree.els, List.mem_append] at hj ⊢
    exact hj.imp (h1.2 j) (h2.2 j)
  | eff e c r ihr => exact fun S bs w => ihr S bs w
  | unit key st k r ihk ihr =>
    intro S bs w
    cases st with
    | on =>
      have l1 := sweep_le k S
      have h1 := ihk S bs w.1
      have h2 := ihr (sweep k S).1 bs (w.2.mono l1.sta)
      have l2 := sweep_le r (sweep k S).1
      refine ⟨⟨h1.1.mono l2.sta, h2.1⟩, fun j hj => ?_⟩
      simp only [sweep, Tree.els, List.mem_append] at hj ⊢
      exact hj.imp (h1.2 j) (h2.2 j)
    | leaving p =>
      unfold sweep; dsimp only
      split
      · have h2 := ihr (destroy k S) bs (w.2.mono (destroy_le k S).sta)
        exact ⟨h2.1, fun j hj => List.mem_append_right _ (h2.2 j hj)⟩
      · have h2 := ihr S bs w.2
        exact ⟨⟨w.1.mono (sweep_le r S).sta, h2.1⟩, fun j hj => by
          simp only [Tree.els, List.mem_append] at hj ⊢; exact hj.imp id (h2.2 j)⟩

theorem step_inv {S : St} (gi : GI S) (si : SI S) (o : Op) : GI (step C S o) ∧ SI (step C S o) := by
  unfold step
  split
  · exact ⟨gi, si⟩
  rename_i hh
  replace hh : S.halted = false := by simpa using hh
  obtain ⟨w, p, qb⟩ := si.content hh
  cases o with
  | flush ws =>
    dsimp only
    have s : Sta S (write C ws S) := .same rfl rfl rfl
    have gi1 : GI (write C ws S) := gi.same rfl rfl rfl rfl rfl rfl
    have p1 : Pre (write C ws S) S.tree.els := ⟨p.nd, p.lt, p.un, p.old⟩
    have U := upd_post C S.tree none (write C ws S) [] (w.mono s) si.g p1
      (fun i hi => (qb i hi).gr ⟨s, fun _ h => h⟩ fun _ h => h) (by simp)
    have l := upd_le C S.tree none (write C ws S)
    have v := upd_live C S.tree none (write C ws S) p1
    generalize upd C none S.tree (write C ws S) = K at U l v
    have gi2 : GI { K.1 with tree := K.2.1 } := (gi1.le l).same rfl rfl rfl rfl rfl rfl
    have gr : Gr K.1 { K.1 with tree := K.2.1 } := ⟨.same rfl rfl rfl, fun _ h => h⟩
    split
    · rename_i c
      have := halt_ri (pre := []) (q := []) gi2 (U.thrown c)
      exact ⟨this.gi, this.g, nofun⟩
    · rename_i c
      have p2 := v.pre p1
      exact runQ_inv C _ (pre := []) ⟨gi2, U.ok (by simpa using c), fun _ => U.cont.wt.mono gr.1,
        fun _ => ⟨p2.nd, p2.lt, p2.un, p2.old⟩, fun _ => (U.cont.qok _).gr gr fun _ h => h,
        fun _ i hi => (U.cont.qb i hi).gr gr fun _ h => h, by simp⟩
  | fire r =>
    dsimp only
    have l1 := fireRun_le C r S
    generalize fireRun C r S = T at l1
    have pT : Pre T T.tree.els := by rw [l1.tree]; exact (l1.noUnbind.live p).pre p
    have wT : WT T [] T.tree := by rw [l1.tree]; exact w.mono l1.sta
    have l2 := sweep_le T.tree T
    have v := (sweep_live T.tree T pT).pre pT
    have h := sweep_post T.tree T [] wT
    generalize sweep T.tree T = K at l2 v h
    have gr : Gr K.1 { K.1 with tree := K.2 } := ⟨.same rfl rfl rfl, fun _ h => h⟩
    exact ⟨((gi.le l1).le l2).same rfl rfl rfl rfl rfl rfl, l2.gDes (l1.gCalm si.g), fun _ =>
      ⟨h.1.mono gr.1, ⟨v.nd, v.lt, v.un, v.old⟩, fun i hi =>
        (qb i (l1.tree ▸ h.2 i hi)).gr ((l1.gr.trans l2.gr).trans gr) fun _ h => h⟩⟩
  | listen x type capture hd =>
    have l : Le Calm S (emit (.added x (.native type capture hd)) S) :=
      le_emit trivial trivial (fun _ => trivial) (by simp)
    exact ⟨gi.le l, l.gCalm si.g, fun _ => ⟨w.mono l.sta,
      (l.noUnbind.live p).pre p, fun i hi => (qb i hi).mono l fun _ h => h⟩⟩

/-- **The invariants hold in every state that can be reached.** -/
theorem Reach.inv {C : Ctx} {S : St} (h : Reach C S) : GI S ∧ SI S := by
  induction h with
  | step _ o ih => exact step_inv C ih.1 ih.2 o
  | mount env =>
    unfold Pkg13Transitions04.mount; dsimp only
    have g0 : GI { env := env } := ⟨by simp, rfl, trivial, by simp [Attr], by simp⟩
    have p0 : Pre { env := env } [] := ⟨by simp, by simp, by simp, by simp⟩
    have l := inst_le C C.prog { ie := C.intro } { env := env }
    have v := (inst_live C C.prog { ie := C.intro } { env := env } p0).pre p0
    obtain ⟨a, b, c, d⟩ := inst_post C C.prog { ie := C.intro } { env := env }
    generalize inst C C.prog { ie := C.intro } { env := env } = K at l v a b c d
    have gr : Gr K.1 { K.1 with tree := K.2.1 } := ⟨.same rfl rfl rfl, fun _ h => h⟩
    exact runQ_inv C _ (pre := []) ⟨(g0.le l).same rfl rfl rfl rfl rfl rfl, l.gCalm G.nil,
      fun _ => a.mono gr.1, fun _ => ⟨v.nd, v.lt, v.un, v.old⟩,
      fun _ => ((c _).append ((d _).more (by simp))).gr gr fun _ h => h,
      fun _ i hi => (b i hi).gr gr (by simp +contextual), by simp⟩

end SvelteRender.Pkg13Transitions04
