/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: the elements of the content are distinct and
  alive: no `bind:this` of an element that is still there has been torn down (`Live`), for every
  operation on content. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Steps

namespace SvelteRender.Pkg13Transitions04

variable (C : Ctx)

/-! ## The traversal is a step -/

theorem Le.top {P : Ev → Prop} {a b : St} (h : Le P a b) : Le (fun _ => True) a b := h.imp fun _ _ => trivial

theorem fail_le (b : Nat) (S : St) : Le Calm S (emit (.fail b) S) :=
  le_emit trivial trivial (fun _ => trivial) (by simp)

theorem rerun_le {e : Nat} (k : Kind) (x : Nat) (b : Tmpl) (u : Tree) {S : St}
    (h : e ∈ S.dirty ∨ S.effs.length ≤ e) : Le Calm S (rerun C e k x b u S).1 :=
  (runEff_le C _ h).trans (instU_le (fun S => inst_le C b _ S) _ _)

theorem upd_le (t : Tree) : ∀ (sel : Option (Nat × List Val × Bool)) (S : St),
    Le (fun _ => True) S (upd C sel t S).1 := by
  induction t with
  | nil => exact fun _ S => le_refl S
  | el i ms k r ihk ihr | comp us k r ihk ihr =>
    intro sel S
    have h1 := ihk none S
    unfold upd; dsimp only
    split
    · exact h1
    · exact h1.trans (ihr _ _)
  | eff e c r ihr =>
    intro sel S
    unfold upd; dsimp only
    split
    · rename_i h
      exact (runEff_le C c (.inl (by simpa using h))).top.trans (ihr _ _)
    · exact ihr _ _
  | bnd b a f k r ihk ihr =>
    intro sel S
    have h1 := ihk none S
    unfold upd; dsimp only
    split
    · exact h1
    split
    · exact ((h1.trans (fail_le b _).top).trans (destroy_le _ _).top).trans (ihr _ _)
    · exact h1.trans (ihr _ _)
  | blk e k x b u r ihu ihr =>
    intro sel S
    unfold upd; dsimp only
    split
    · rename_i h
      have h1 := (rerun_le C k x b u (.inl (by simpa using h) : e ∈ S.dirty ∨ _)).top
      split
      · exact h1.trans (ihu _ _)
      · exact (h1.trans (ihu _ _)).trans (ihr _ _)
    · split
      · exact ihu _ _
      · exact (ihu _ _).trans (ihr _ _)
  | unit key st k r ihk ihr =>
    intro sel S
    unfold upd
    split
    · rename_i e ks now
      split
      · dsimp only
        split
        · exact ihk _ _
        · exact (ihk _ _).trans (ihr _ _)
      split
      · exact (destroy_le k S).top.trans (ihr _ _)
      · have h1 : Le (fun _ => True) S (inBlock e (pause C e k) S).1 := (inCtx_le (pause_le C e k _)).top
        dsimp only
        split
        · exact h1
        split
        · exact (h1.trans (destroy_le k _).top).trans (ihr _ _)
        · exact h1.trans (ihr _ _)
    · rename_i e ks _ p
      split
      · have h1 : Le (fun _ => True) S (inBlock e (resume C e p k) S).1 := (inCtx_le (resume_le C e p k _)).top
        dsimp only
        split
        · exact h1
        split
        · exact h1.trans (ihk _ _)
        · exact (h1.trans (ihk _ _)).trans (ihr _ _)
      · exact ihr _ _
    · dsimp only
      split
      · exact ihk _ _
      · exact (ihk _ _).trans (ihr _ _)
    · exact ihr _ _

/-! ## Distinct, live elements -/

/-- The elements `L` are distinct, exist, and have not been torn down; every teardown is one of an
    existing element. -/
structure Pre (S : St) (L : List Nat) : Prop where
  nd : L.Nodup
  lt : ∀ i ∈ L, i < S.els.length
  un : ∀ i ∈ L, ∀ b, .unbound b i ∉ S.hist
  old : ∀ b i, .unbound b i ∈ S.hist → i < S.els.length

/-- From `S` to `S'`, the content with the elements `L` became content with the elements `L'`: those are
    distinct and alive, each is one of `L` or new, and only elements of `L` or new ones were torn down. -/
structure Live (S S' : St) (L L' : List Nat) : Prop where
  nd : L'.Nodup
  src : ∀ i ∈ L', i ∈ L ∨ S.els.length ≤ i
  lt : ∀ i ∈ L', i < S'.els.length
  un : ∀ i ∈ L', ∀ b, .unbound b i ∉ S'.hist
  new : ∀ b i, .unbound b i ∈ S'.hist →
    .unbound b i ∈ S.hist ∨ i < S'.els.length ∧ (i ∈ L ∨ S.els.length ≤ i)
  len : S.els.length ≤ S'.els.length

theorem Pre.left {S : St} {L M : List Nat} (h : Pre S (L ++ M)) : Pre S L :=
  ⟨(List.nodup_append.mp h.nd).1, fun i hi => h.lt i (List.mem_append_left _ hi),
    fun i hi => h.un i (List.mem_append_left _ hi), h.old⟩

theorem Pre.right {S : St} {L M : List Nat} (h : Pre S (L ++ M)) : Pre S M :=
  ⟨(List.nodup_append.mp h.nd).2.1, fun i hi => h.lt i (List.mem_append_right _ hi),
    fun i hi => h.un i (List.mem_append_right _ hi), h.old⟩

theorem Pre.tail {S : St} {i : Nat} {L : List Nat} (h : Pre S (i :: L)) : Pre S L :=
  Pre.right (L := [i]) h

theorem Pre.nil {S : St} {L : List Nat} (h : Pre S L) : Pre S [] :=
  ⟨List.nodup_nil, by simp, by simp, h.old⟩

/-- The rest of the content after a step on its first part. -/
theorem Pre.next {S S' : St} {L L' M : List Nat} (h : Pre S (L ++ M)) (k : Live S S' L L') : Pre S' M where
  nd := h.right.nd
  lt i hi := Nat.lt_of_lt_of_le (h.right.lt i hi) k.len
  un i hi b hb := by
    rcases k.new b i hb with h1 | ⟨_, h1 | h1⟩
    · exact h.right.un i hi b h1
    · exact (List.nodup_append.mp h.nd).2.2 i h1 i hi rfl
    · have := h.right.lt i hi; omega
  old b i hb := by
    rcases k.new b i hb with h1 | h1
    · exact Nat.lt_of_lt_of_le (h.old b i h1) k.len
    · exact h1.1

theorem Live.pre {S S' : St} {L L' : List Nat} (h : Pre S L) (k : Live S S' L L') : Pre S' L' :=
  ⟨k.nd, k.lt, k.un, (Pre.next (M := []) (by simpa using h) k).old⟩

/-- Two steps on two parts of the content. -/
theorem Live.append {S T U : St} {L L' M M' : List Nat} (h : Pre S (L ++ M)) (k : Live S T L L')
    (l : Live T U M M') : Live S U (L ++ M) (L' ++ M') where
  nd := by
    refine List.nodup_append.mpr ⟨k.nd, l.nd, fun a ha b hb hab => ?_⟩
    subst hab
    have h1 := k.lt a ha
    rcases l.src a hb with h2 | h2
    · rcases k.src a ha with h3 | h3
      · exact (List.nodup_append.mp h.nd).2.2 a h3 a h2 rfl
      · have := h.right.lt a h2; omega
    · omega
  src i hi := by
    rcases List.mem_append.mp hi with h1 | h1
    · rcases k.src i h1 with h2 | h2
      · exact .inl (List.mem_append_left _ h2)
      · exact .inr h2
    · rcases l.src i h1 with h2 | h2
      · exact .inl (List.mem_append_right _ h2)
      · exact .inr (Nat.le_trans k.len h2)
  lt i hi := by
    rcases List.mem_append.mp hi with h1 | h1
    · exact Nat.lt_of_lt_of_le (k.lt i h1) l.len
    · exact l.lt i h1
  un i hi b hb := by
    rcases List.mem_append.mp hi with h1 | h1
    · rcases l.new b i hb with h2 | ⟨_, h2 | h2⟩
      · exact k.un i h1 b h2
      · rcases k.src i h1 with h3 | h3
        · exact (List.nodup_append.mp h.nd).2.2 i h3 i h2 rfl
        · have := h.right.lt i h2; omega
      · have := k.lt i h1; omega
    · exact l.un i h1 b hb
  new b i hb := by
    rcases l.new b i hb with h1 | ⟨h0, h1 | h1⟩
    · rcases k.new b i h1 with h2 | ⟨h0, h2 | h2⟩
      · exact .inl h2
      · exact .inr ⟨Nat.lt_of_lt_of_le h0 l.len, .inl (List.mem_append_left _ h2)⟩
      · exact .inr ⟨Nat.lt_of_lt_of_le h0 l.len, .inr h2⟩
    · exact .inr ⟨h0, .inl (List.mem_append_right _ h1)⟩
    · exact .inr ⟨h0, .inr (Nat.le_trans k.len h1)⟩
  len := Nat.le_trans k.len l.len

/-- Two steps on the same content. -/
theorem Live.trans {S T U : St} {L M N : List Nat} (k : Live S T L M) (l : Live T U M N) :
    Live S U L N where
  nd := l.nd
  src i hi := by
    rcases l.src i hi with h1 | h1
    · exact k.src i h1
    · exact .inr (Nat.le_trans k.len h1)
  lt := l.lt
  un := l.un
  new b i hb := by
    rcases l.new b i hb with h1 | ⟨h0, h1 | h1⟩
    · rcases k.new b i h1 with h2 | h2
      · exact .inl h2
      · exact .inr ⟨Nat.lt_of_lt_of_le h2.1 l.len, h2.2⟩
    · exact .inr ⟨h0, k.src i h1⟩
    · exact .inr ⟨h0, .inr (Nat.le_trans k.len h1)⟩
  len := Nat.le_trans k.len l.len

theorem Le.len {P : Ev → Prop} {S S' : St} (h : Le P S S') : S.els.length ≤ S'.els.length := by
  rcases Nat.lt_or_ge S'.els.length S.els.length with h1 | h1
  · have h2 := h.sta.els S'.els.length S.els[S'.els.length] (List.getElem?_eq_getElem h1)
    simp at h2
  · exact h1

/-- The teardowns of a step. -/
theorem Le.unbounds {P : Ev → Prop} {S S' : St} (h : Le P S S') {b i : Nat} (hb : .unbound b i ∈ S'.hist) :
    .unbound b i ∈ S.hist ∨ P (.unbound b i) ∧ i < S'.els.length := by
  obtain ⟨t, h1, h3, h2, _⟩ := h.hist
  rw [h1] at hb
  refine (List.mem_append.mp hb).imp id fun k => ⟨h2 _ k, ?_⟩
  obtain ⟨x, hx⟩ := h3 _ k
  exact (List.getElem?_eq_some_iff.mp hx).1

/-- A step without teardowns keeps the content. -/
theorem Le.live {S S' : St} (h : Le NoUnbind S S') {L : List Nat} (p : Pre S L) : Live S S' L L where
  nd := p.nd
  src _ hi := .inl hi
  lt i hi := Nat.lt_of_lt_of_le (p.lt i hi) h.len
  un i hi b hb := (h.unbounds hb).elim (p.un i hi b) fun k => k.1 b i rfl
  new b i hb := .inl ((h.unbounds hb).elim id fun k => (k.1 b i rfl).elim)
  len := h.len

/-- The destruction of content. -/
theorem Le.gone {S S' : St} {L : List Nat} (h : Le (Des L) S S') : Live S S' L [] where
  nd := List.nodup_nil
  src := by simp
  lt := by simp
  un := by simp
  new _ _ hb := (h.unbounds hb).imp id fun k => ⟨k.2, .inl k.1⟩
  len := h.len

/-- New content before other content. -/
theorem Live.swap {S S' : St} {L A B : List Nat} (h : Live S S' L (A ++ B)) : Live S S' L (B ++ A) where
  nd := by
    have := List.nodup_append.mp h.nd
    exact List.nodup_append.mpr ⟨this.2.1, this.1, fun a ha b hb e => this.2.2 b hb a ha e.symm⟩
  src i hi := h.src i (List.mem_append.mpr (List.mem_append.mp hi).symm)
  lt i hi := h.lt i (List.mem_append.mpr (List.mem_append.mp hi).symm)
  un i hi := h.un i (List.mem_append.mpr (List.mem_append.mp hi).symm)
  new := h.new
  len := h.len

theorem newEl_len (d : El) (Q : Pos) (S : St) : (newEl d Q S).els.length = S.els.length + 1 := by
  rw [newEl_eq]; simp

theorem instU_live {f : St → St × Tree × List Q × List Q}
    (h : ∀ S, Pre S [] → Live S (f S).1 [] (f S).2.1.els) :
    ∀ (ks : List Val) (S : St), Pre S [] → Live S (instU f ks S).1 [] (instU f ks S).2.1.els
  | [], S, p => (le_refl S : Le NoUnbind S S).live p
  | _ :: ks, S, p => Live.append (M := []) p (h S p)
      (instU_live h ks _ (Pre.next (M := []) p (h S p)))

theorem inst_live (t : Tmpl) : ∀ (Q : Pos) (S : St), Pre S [] →
    Live S (inst C t Q S).1 [] (inst C t Q S).2.1.els := by
  induction t with
  | nil => exact fun _ S p => (le_refl S : Le NoUnbind S S).live p
  | el d k r ihk ihr =>
    intro Q S p
    have h0 := (newEl_le d Q S).noUnbind.live p
    have hl := newEl_len d Q S
    have h1 : Live S (newEl d Q S) [] [S.els.length] :=
      ⟨by simp, by simp, by simp [hl], fun i hi b hb => by
        rw [List.mem_singleton] at hi; subst hi
        rcases h0.new b _ hb with h2 | h2
        · exact Nat.lt_irrefl _ (p.old b _ h2)
        · obtain h3 | h3 := (newEl_le d Q S).unbounds hb
          · exact Nat.lt_irrefl _ (p.old b _ h3)
          · exact h3.1, h0.new, h0.len⟩
    have p1 := Pre.next (M := []) p h1
    have h2 := ihk { Q with anc := S.els.length :: Q.anc } _ p1
    have p2 := Pre.next (M := []) p1 h2
    have h3 := Live.append (M := []) p h1 (Live.append (M := []) p1 h2 (ihr Q _ p2))
    unfold inst; dsimp only
    split <;> exact h3
  | blk k x b r ihb ihr =>
    intro Q S p
    have h1 := (runNew_le C Q [.read (.src x)] S).noUnbind.live p
    have p1 := Pre.next (M := []) p h1
    have h2 := instU_live (fun S =>
      ihb { Q with inn := if k.scoping then some false else Q.inn } S) (k.keys (envVal (runEff C S.effs.length [.read (.src x)]
      (newEff Q S)).env x)) _ p1
    exact h1.trans (Live.append (M := []) p1 h2 (ihr Q _ (Pre.next (M := []) p1 h2)))
  | bnd a k r ihk ihr =>
    intro Q S p
    have h : Le Calm S { S with nb := S.nb + 1 } :=
      le_frame rfl rfl (fun _ y h => ⟨y, h, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (fun _ h => h)
        (fun _ h => h)
    have h1 := h.noUnbind.live p
    have p1 := Pre.next (M := []) p h1
    have h2 := ihk { Q with bs := (S.nb, a) :: Q.bs } _ p1
    exact h1.trans (Live.append (M := []) p1 h2 (ihr Q _ (Pre.next (M := []) p1 h2)))
  | comp cs k r ihk ihr =>
    intro Q S p
    have h1 := (newUsers_le (P := NoUnbind) Q cs S).live p
    have p1 := Pre.next (M := []) p h1
    have h2 := ihk Q _ p1
    exact h1.trans (Live.append (M := []) p1 h2 (ihr Q _ (Pre.next (M := []) p1 h2)))
  | txt c r ihr =>
    intro Q S p
    have h1 := (runNew_le C Q c S).noUnbind.live p
    exact h1.trans (ihr Q _ (Pre.next (M := []) p h1))

theorem sweep_live (t : Tree) : ∀ S : St, Pre S t.els → Live S (sweep t S).1 t.els (sweep t S).2.els := by
  induction t with
  | nil => exact fun S p => (le_refl S : Le NoUnbind S S).live p
  | el i ms k r ihk ihr =>
    intro S p
    have h0 : Live S S [i] [i] := (le_refl S : Le NoUnbind S S).live (Pre.left (M := k.els ++ r.els) p)
    have h1 := ihk S p.tail.left
    exact Live.append p h0 (Live.append p.tail h1 (ihr _ (p.tail.next h1)))
  | unit key st k r ihk ihr =>
    intro S p
    unfold sweep
    cases st with
    | on =>
      have h1 := ihk S p.left
      exact Live.append p h1 (ihr _ (p.next h1))
    | leaving q =>
      dsimp only
      split
      · have h1 := (destroy_le k S).gone
        exact Live.append p h1 (ihr _ (p.next h1))
      · have h1 : Live S S k.els k.els := (le_refl S : Le NoUnbind S S).live p.left
        exact Live.append p h1 (ihr _ p.right)
  | eff e c r ihr => exact ihr
  | blk e k x b u r ihk ihr | bnd b a f k r ihk ihr | comp us k r ihk ihr =>
    intro S p
    have h1 := ihk S (Pre.left p)
    exact Live.append p h1 (ihr _ (p.next h1))

theorem append_els (u n : Tree) : (u.append n).els = u.els ++ n.els := by
  induction u with
  | nil => rfl
  | eff e c r ihr => exact ihr
  | _ => rename_i ihr; simp [Tree.append, Tree.els, ihr]

theorem rerun_live (e : Nat) (k : Kind) (x : Nat) (b : Tmpl) (u : Tree) {S : St}
    (h : e ∈ S.dirty ∨ S.effs.length ≤ e) (p : Pre S []) :
    Live S (rerun C e k x b u S).1 [] (rerun C e k x b u S).2.2.1.els := by
  have h1 := (runEff_le C [.read (.src x)] h).noUnbind.live p
  exact h1.trans (instU_live (fun S => inst_live C b _ S) _ _ (Pre.next (M := []) p h1))

/-- **The traversal keeps the elements distinct and alive.** -/
theorem upd_live (t : Tree) : ∀ (sel : Option (Nat × List Val × Bool)) (S : St), Pre S t.els →
    Live S (upd C sel t S).1 t.els (upd C sel t S).2.1.els := by
  have same : ∀ {S : St} {L : List Nat}, Pre S L → Live S S L L :=
    fun p => (le_refl _ : Le NoUnbind _ _).live p
  induction t with
  | nil => exact fun _ S p => same p
  | el i ms k r ihk ihr =>
    intro sel S p
    have h0 := same (Pre.left (L := [i]) (M := k.els ++ r.els) p)
    have h1 := ihk none S p.tail.left
    have p1 := p.tail.next h1
    unfold upd; dsimp only
    split
    · exact Live.append p h0 (Live.append p.tail h1 (same p1))
    · exact Live.append p h0 (Live.append p.tail h1 (ihr _ _ p1))
  | comp us k r ihk ihr =>
    intro sel S p
    have h1 := ihk none S (Pre.left p)
    have p1 := p.next h1
    unfold upd; dsimp only
    split
    · exact Live.append p h1 (same p1)
    · exact Live.append p h1 (ihr _ _ p1)
  | eff e c r ihr =>
    intro sel S p
    unfold upd; dsimp only
    split
    · rename_i h
      have h1 := (runEff_le C c (.inl (by simpa using h) : e ∈ S.dirty ∨ _)).noUnbind.live p
      exact h1.trans (ihr _ _ (h1.pre p))
    · exact ihr _ _ p
  | bnd b a f k r ihk ihr =>
    intro sel S p
    have h1 := ihk none S (Pre.left p)
    unfold upd; dsimp only
    split
    · exact Live.append p h1 (same (p.next h1))
    split
    · have pk := h1.pre p.left
      have h2 := (fail_le b (upd C none k S).1).noUnbind.live pk
      have h3 := (h1.trans h2).trans (destroy_le (upd C none k S).2.1 (emit (.fail b) (upd C none k S).1)).gone
      exact Live.append p h3 (ihr _ _ (p.next h3))
    · exact Live.append p h1 (ihr _ _ (p.next h1))
  | blk e k x b u r ihu ihr =>
    intro sel S p
    unfold upd; dsimp only
    split
    · rename_i h
      have h1 := rerun_live C e k x b u (.inl (by simpa using h) : e ∈ S.dirty ∨ _) p.nil
      have p1 := Pre.next (L := []) (M := u.els ++ r.els) p h1
      have h2 := ihu (some (e, (rerun C e k x b u S).2.1, k == .dyn && !(rerun C e k x b u S).2.1.isEmpty)) _
        p1.left
      have h3 := (Live.append (L := []) (M := u.els) p.left h1 h2).swap
      have p3 := p.next h3
      rw [← append_els] at h3
      split
      · exact Live.append p h3 (same p3)
      · exact Live.append p h3 (ihr _ _ p3)
    · have h1 := ihu none S (Pre.left p)
      split
      · exact Live.append p h1 (same (p.next h1))
      · exact Live.append p h1 (ihr _ _ (p.next h1))
  | unit key st k r ihk ihr =>
    intro sel S p
    have pk : Pre S k.els := Pre.left p
    have pr : Pre S r.els := Pre.right p
    unfold upd
    split
    · rename_i e ks now
      split
      · have h1 := ihk none S pk
        dsimp only
        split
        · exact Live.append p h1 (same (p.next h1))
        · exact Live.append p h1 (ihr _ _ (p.next h1))
      split
      · have h1 := (destroy_le k S).gone
        exact Live.append p h1 (ihr _ _ (p.next h1))
      · have h1 : Live S (inBlock e (pause C e k) S).1 k.els k.els :=
          Le.live (inCtx_le (pause_le C e k _)) pk
        dsimp only
        split
        · exact Live.append p h1 (same (p.next h1))
        split
        · have h2 := h1.trans (destroy_le k (inBlock e (pause C e k) S).1).gone
          exact Live.append p h2 (ihr _ _ (p.next h2))
        · exact Live.append p h1 (ihr _ _ (p.next h1))
    · rename_i e ks _ q
      split
      · have h1 : Live S (inBlock e (resume C e q k) S).1 k.els k.els :=
          Le.live (inCtx_le (resume_le C e q k _)) pk
        dsimp only
        split
        · exact Live.append p h1 (same (p.next h1))
        have h2 := h1.trans (ihk none _ (h1.pre pk))
        split
        · exact Live.append p h2 (same (p.next h2))
        · exact Live.append p h2 (ihr _ _ (p.next h2))
      · exact Live.append p (same pk) (ihr _ _ pr)
    · have h1 := ihk none S pk
      dsimp only
      split
      · exact Live.append p h1 (same (p.next h1))
      · exact Live.append p h1 (ihr _ _ (p.next h1))
    · exact Live.append p (same pk) (ihr _ _ pr)

end SvelteRender.Pkg13Transitions04
