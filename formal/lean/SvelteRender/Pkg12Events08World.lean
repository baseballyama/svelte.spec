/-
  Annex D.6 (SvelteRender), work package 12-events-08: every operation of a program keeps the invariant.

  `Good W W'` says what operations leave of an earlier page `W`: the invariant holds, a live unit was live or
  is new, and every dispatch since happened while only such units were live. `Good.of_reach` states it for all
  programs.
-/
import SvelteRender.Pkg12Events08Build

namespace SvelteRender.Pkg12Events08

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn ownCall)
open SvelteRender.Pkg12Events03 (own ownCalls dispatch_own)
open SvelteRender.Pkg12Events05 (Obj Status)

/-! ## The calls of a dispatch -/

theorem own_listener {E : Env H} {js : List Nat} {cap : Bool} {c : Call H} (h : c ∈ own E js cap) :
    .managed E.type c.capture c.h ∈ (E.nd c.node).listeners ∨ .native E.type c.capture c.h ∈ (E.nd c.node).listeners := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
    cases l with
    | root t => cases h
    | native t c' g =>
      simp only [ownCall] at h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; rw [List.mem_singleton.mp h]; exact .inr hl
      · cases h
    | managed t c' g =>
      simp only [ownCall] at h
      split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; rw [List.mem_singleton.mp h]; exact .inl hl
      · cases h
  · cases h

/-- A dispatch calls the managed listener of an event attribute only if it is requested on the node. -/
theorem call_req {m : M} (h : Base m) {x : Nat} {t : String} {b : Bool} {c : Call H}
    (hc : c ∈ m.log x t b) {u : Nat} {k : String} {e : Bool} (hs : c.h.src = .attr u k e) :
    Req m ⟨c.node, t, c.capture, c.h⟩ := by
  rcases dispatch_own _ (eventPath_ok h.dinv false x) b {} c hc with ⟨_, _, d, _⟩ | ho
  · obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.mp d
    have hm : (t, c.h) ∈ (m.doc.nd c.node).dels := by
      rw [show (m.doc.nd c.node).dels = _ from e]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have := h.dels c.node (t, c.h) hm
    rw [show ((t, c.h) : String × H).2.src = _ from hs] at this
    exact this.elim
  · have : .managed t c.capture c.h ∈ (m.doc.nd c.node).listeners ∨ .native t c.capture c.h ∈ (m.doc.nd c.node).listeners := by
      rcases List.mem_append.mp ho with ho | ho <;> exact own_listener ho
    exact this.elim .inl fun hl => (h.nat _ _ _ _ hl).elim

/-- **A dispatch calls the managed listener of an event attribute that the requirement names only for a unit
    that is live**, which holds the listener (event.attach.teardown-media). -/
theorem call_live {m : M} {E : List It} (h : Inv m E) {x : Nat} {t : String} {b : Bool} {c : Call H}
    (hc : c ∈ m.log x t b) {u : Nat} {k : String} (hs : c.h.src = .attr u k true) :
    ∃ i ∈ E, i.u = u ∧ i.what.tear = true ∧ c.node = i.x ∧ ⟨c.node, t, c.capture, c.h⟩ ∈ i.tds := by
  obtain ⟨i, hi, t1, t2⟩ := (h.own ⟨c.node, t, c.capture, c.h⟩ u k hs).mp (call_req h.toBase hc hs)
  obtain ⟨k', n, _, e⟩ := (h.tab i hi).1 _ t2
  simp only [It.ref, Ref.mk.injEq] at e
  rw [e.2.2.2] at hs
  simp only [Src.attr.injEq] at hs
  exact ⟨i, hi, hs.1, t1, e.1, t2⟩

/-! ## What operations leave -/

/-- Every call of a listener that the requirement names was made while its unit was live. -/
def OutOk (f : Fire) : Prop := ∀ c ∈ f.log, ∀ u k, c.h.src = .attr u k true → u ∈ f.live

/-- See the head of this file. -/
structure Good (m : M) (E : List It) (m' : M) (E' : List It) : Prop where
  inv : Inv m' E'
  next : m.next ≤ m'.next
  old : ∀ i ∈ E', Old m E i
  ok : ∀ f ∈ m'.out, OutOk f
  out : ∃ more, m'.out = m.out ++ more ∧ ∀ f ∈ more, (∀ u ∈ f.live, (∃ i ∈ E, i.u = u) ∨ m.next ≤ u) ∧
    ∀ c ∈ f.log, ∀ u k, c.h.src = .attr u k false → Loose m E u
  loose : ∀ r u k, r.h.src = .attr u k false → Req m' r → Loose m E u

theorem Good.refl {m : M} {E : List It} (h : Inv m E) (o : ∀ f ∈ m.out, OutOk f) : Good m E m E :=
  ⟨h, Nat.le_refl _, (Ev.refl h).old, o, ⟨[], by simp, by simp⟩, (Ev.refl h).loose⟩

theorem Good.trans {m m1 m2 : M} {E E1 E2 : List It} (h : Good m E m1 E1) (k : Good m1 E1 m2 E2) :
    Good m E m2 E2 := by
  obtain ⟨o1, e1, p1⟩ := h.out
  obtain ⟨o2, e2, p2⟩ := k.out
  refine ⟨k.inv, Nat.le_trans h.next k.next, fun i hi => (k.old i hi).trans h.next h.old, k.ok, ⟨o1 ++ o2,
    by rw [e2, e1, List.append_assoc], fun f hf => ?_⟩, fun r u j hr hq => (k.loose r u j hr hq).back h.next h.old h.loose⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact p1 f hf
  · refine ⟨fun u hu => ?_, fun c hc u j hs => ((p2 f hf).2 c hc u j hs).back h.next h.old h.loose⟩
    rcases (p2 f hf).1 u hu with ⟨i, hi, rfl⟩ | hn
    · rcases h.old i hi with ⟨j, hj, e, _⟩ | hn
      · exact .inl ⟨j, hj, e⟩
      · exact .inr hn
    · exact .inr (Nat.le_trans h.next hn)

theorem Ev.good {m m1 : M} {E E1 : List It} (h : Ev m E m1 E1) (o : ∀ f ∈ m.out, OutOk f) : Good m E m1 E1 :=
  ⟨h.inv, h.next, h.old, by rw [h.out]; exact o, ⟨[], by simp [h.out], by simp⟩, h.loose⟩

/-- An operation that changes no unit. -/
theorem same_ev {m m1 : M} {E : List It} (h : Inv m E) (c : Core m1 E) (n : m.next ≤ m1.next) (o : m1.out = m.out)
    (q : ∀ r u k b, r.h.src = .attr u k b → Req m1 r → Req m r) :
    Ev m E m1 E := ⟨⟨c, h.tab⟩, n, (Ev.refl h).old, o, fun r u k hr hq => .inl ⟨r, k, hr, q r u k _ hr hq⟩⟩

theorem fire_good {m : M} {E : List It} (h : Inv m E) (o : ∀ f ∈ m.out, OutOk f) (x : Nat) (t : String) (b : Bool) :
    Good m E (fire (E.map (·.u)) x t b m) E := by
  refine ⟨⟨h.toCore.congr rfl rfl (Nat.le_refl _) h.made h.user, h.tab⟩, Nat.le_refl _, (Ev.refl h).old, ?_,
    ⟨[_], rfl, fun f hf => ⟨fun u hu => ?_, fun c hc u k hs => ?_⟩⟩, fun r _ k hr hq => .inl ⟨r, k, hr, hq⟩⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact o f hf
    · rw [List.mem_singleton.mp hf]
      intro c hc u k hs
      obtain ⟨i, hi, e, _⟩ := call_live h hc hs
      exact List.mem_map.mpr ⟨i, hi, e⟩
  · rw [List.mem_singleton.mp hf] at hu
    obtain ⟨i, hi, e⟩ := List.mem_map.mp hu
    exact .inl ⟨i, hi, e⟩
  · rw [List.mem_singleton.mp hf] at hc
    exact .inl ⟨⟨c.node, t, c.capture, c.h⟩, k, hs, call_req h.toBase hc hs⟩

theorem userOn_ev {dl : String → Bool} {m : M} {E : List It} (h : Inv m E) {x : Nat} (hx : x < m.doc.size)
    (t : String) (c : Bool) (f : Fn) : Ev m E (userOn dl x t c f m) E := by
  obtain ⟨a, b, n, _, e, g⟩ := addManaged_base (dl := dl) (t := t) (c := c) (src := .user f) h.toBase hx
  have hq : ∀ r u k b, r.h.src = .attr u k b → (Req (addManaged dl x t c (.user f) m) r ↔ Req m r) := fun r u k b hr => by
    rw [g]
    refine or_iff_left ?_
    rintro rfl; cases hr
  have hc : Core (addManaged dl x t c (.user f) m) E := h.toCore.of_base a (Nat.le_of_eq b.symm)
    (by rw [n]; exact Nat.le_succ _) hq
  refine same_ev h (hc.congr (m' := userOn dl x t c f m) rfl rfl (Nat.le_refl _) a.made (fun r hr => ?_))
    (by show m.next ≤ (addManaged dl x t c (.user f) m).next; rw [n]; exact Nat.le_succ _) e
    (fun r u k b hr => (hq r u k b hr).mp)
  rcases List.mem_append.mp hr with hr | hr
  · exact h.user r hr
  · rw [List.mem_singleton.mp hr]; exact ⟨f, rfl⟩

theorem drain_ev {m : M} {E : List It} (h : Inv m E) : Ev m E (drain m) E := by
  obtain ⟨a, b, _, c⟩ := drain_base h.toBase
  exact same_ev h (h.toCore.of_base a (Nat.le_of_eq b.symm) (Nat.le_refl _) (fun r _ _ _ _ => c r)) (Nat.le_refl _) rfl
    (fun r _ _ _ _ => (c r).mp)

theorem op_ev {m : M} {E : List It} (h : Inv m E) {o : Op H} (ho : Calm o) : Ev m E (m.op o) E :=
  same_ev h (h.toCore.op ho) (Nat.le_succ _) rfl (fun r _ _ _ _ => ((op_base h.toBase ho).2.2 r).mp)

theorem removeUser_ev {m : M} {E : List It} (h : Inv m E) {r : Ref} (hr : r ∈ m.handles) :
    Ev m E (removeRef m r) E := by
  obtain ⟨a, b, c⟩ := removeRef_base h.toBase r
  obtain ⟨f, hf⟩ := h.user r hr
  refine same_ev h (h.toCore.of_base a (Nat.le_of_eq b.symm) (Nat.le_refl _) (fun r' u k _ hr' => ?_)) (Nat.le_refl _) rfl
    (fun r' _ _ _ _ hq => ((c r').mp hq).1)
  rw [c]
  refine and_iff_left ?_
  rintro rfl; rw [hf] at hr'; cases hr'

/-! ## Actions and attachments -/

theorem mem_fresh : ∀ (L : Live) (K : Keys) (ctx : List (Keys × String)) {e : Nat × List Act},
    e ∈ L.fresh → ∃ i ∈ flat K ctx L, i.x = e.1 := by
  intro L
  induction L with
  | nil => intro K ctx e h; cases h
  | el u x d ran obj tds b r ihb ihr =>
    intro K ctx e h
    simp only [Live.fresh, List.mem_append] at h
    rcases h with h | h | h
    · obtain ⟨i, hi, e⟩ := ihb K ctx h
      exact ⟨i, List.mem_cons_of_mem _ (List.mem_append_left _ hi), e⟩
    · split at h
      · cases h
      · rw [List.mem_singleton.mp h]; exact ⟨_, List.mem_cons_self .., rfl⟩
    · obtain ⟨i, hi, e⟩ := ihr K ctx h
      exact ⟨i, List.mem_cons_of_mem _ (List.mem_append_right _ hi), e⟩
  | sp u o as tds r ihr =>
    intro K ctx e h
    obtain ⟨i, hi, e⟩ := ihr K ctx h
    exact ⟨i, List.mem_cons_of_mem _ hi, e⟩
  | blk keys body b r ihb ihr =>
    intro K ctx e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, e⟩ := ihb keys ctx h; exact ⟨i, List.mem_append_left _ hi, e⟩
    · obtain ⟨i, hi, e⟩ := ihr K ctx h; exact ⟨i, List.mem_append_right _ hi, e⟩
  | item k b r ihb ihr =>
    intro K ctx e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, e⟩ := ihb K ((K, k) :: ctx) h; exact ⟨i, List.mem_append_left _ hi, e⟩
    · obtain ⟨i, hi, e⟩ := ihr K ctx h; exact ⟨i, List.mem_append_right _ hi, e⟩

theorem userOn_size {dl : String → Bool} {m : M} (h : Base m) {x : Nat} (hx : x < m.doc.size)
    (t : String) (c : Bool) (f : Fn) : (userOn dl x t c f m).doc.size = m.doc.size :=
  (addManaged_base (dl := dl) (t := t) (c := c) (src := .user f) h hx).2.1

theorem acts_good {dl : String → Bool} {E : List It} {x : Nat} : ∀ (as : List Act) {m : M}, Inv m E →
    (∀ f ∈ m.out, OutOk f) → x < m.doc.size →
    Good m E (as.foldl (runAct dl (E.map (·.u)) x) m) E ∧
      (as.foldl (runAct dl (E.map (·.u)) x) m).doc.size = m.doc.size
  | [], m, h, o, _ => ⟨Good.refl h o, rfl⟩
  | .fire t b :: as, m, h, o, hx => by
    have g := fire_good h o x t b
    obtain ⟨a, s⟩ := acts_good (dl := dl) as g.inv g.ok hx
    exact ⟨g.trans a, s⟩
  | .on t c f :: as, m, h, o, hx => by
    have g := (userOn_ev (dl := dl) h hx t c f).good o
    have s0 := userOn_size (dl := dl) h.toBase hx t c f
    obtain ⟨a, s⟩ := acts_good (dl := dl) as g.inv g.ok (by rw [s0]; exact hx)
    exact ⟨g.trans a, s.trans s0⟩

theorem runActs_good {dl : String → Bool} {E : List It} : ∀ (l : List (Nat × List Act)) {m : M}, Inv m E →
    (∀ f ∈ m.out, OutOk f) → (∀ e ∈ l, e.1 < m.doc.size) → Good m E (runActs dl (E.map (·.u)) l m) E
  | [], m, h, o, _ => Good.refl h o
  | e :: l, m, h, o, hl => by
    obtain ⟨a, s⟩ := acts_good (dl := dl) e.2 h o (hl e (by simp))
    exact a.trans (runActs_good l a.inv a.ok (fun e' he => by rw [s]; exact hl e' (by simp [he])))

/-! ## The mounted components -/

theorem updAll_ev {dl : String → Bool} : ∀ (ts : List Mt) {m : M} {F : List It}, Inv m (unitsOf ts ++ F) →
    Ev m (unitsOf ts ++ F) (updAll dl ts m).1 (unitsOf (updAll dl ts m).2.1 ++ F)
  | [], m, F, h => Ev.refl h
  | t :: ts, m, F, h => by
    simp only [unitsOf, List.flatMap_cons] at h ⊢
    have p1 : (flat noKeys [] t.live ++ ts.flatMap (fun t => flat noKeys [] t.live) ++ F).Perm
      (flat noKeys [] t.live ++ (unitsOf ts ++ F)) := by simp only [unitsOf]; permt
    have h1 := (upd_ev dl t.live [] t.root m _ noKeys [] (h.perm p1)).start p1
    have h2 := h1.perm (E2 := unitsOf ts ++ (flat noKeys [] (upd dl t.live [] t.root m).2.1 ++ F)) (by permt)
    refine (h2.trans (updAll_ev ts h2.inv)).perm ?_
    simp only [updAll, List.flatMap_cons, unitsOf]
    permt

theorem flat_ranAll : ∀ (L : Live) (K : Keys) (ctx : List (Keys × String)), flat K ctx L.ranAll = flat K ctx L := by
  intro L
  induction L with
  | nil => intros; rfl
  | el u x d ran obj tds b r ihb ihr => intro K ctx; simp only [Live.ranAll, flat, ihb, ihr]
  | sp u o as tds r ihr => intro K ctx; simp only [Live.ranAll, flat, ihr]
  | blk keys body b r ihb ihr => intro K ctx; simp only [Live.ranAll, flat, ihb, ihr]
  | item k b r ihb ihr => intro K ctx; simp only [Live.ranAll, flat, ihb, ihr]

theorem units_ranAll (ts : List Mt) : unitsOf (ts.map fun t => ⟨t.root, t.live.ranAll⟩) = unitsOf ts := by
  simp only [unitsOf, List.flatMap_map, flat_ranAll]

/-- The relation `Good` between two pages. -/
def World.Good (W W' : World) : Prop := Pkg12Events08.Good W.m W.units W'.m W'.units

/-- The invariant of a page. -/
def World.Ok (W : World) : Prop := Inv W.m W.units ∧ ∀ f ∈ W.m.out, OutOk f

theorem World.Good.ok' {W W' : World} (h : W.Good W') : W'.Ok := ⟨h.inv, h.ok⟩

theorem round_good {dl : String → Bool} {W : World} (h : W.Ok) : W.Good (round dl W) := by
  have h1 := drain_ev h.1
  have h2 : Ev W.m W.units (updAll dl W.mounts (drain W.m)).1 (unitsOf (updAll dl W.mounts (drain W.m)).2.1) := by
    have h1' : Inv (drain W.m) (unitsOf W.mounts ++ []) := by rw [List.append_nil]; exact h1.inv
    have := updAll_ev (dl := dl) W.mounts h1'
    rw [List.append_nil, List.append_nil] at this
    exact h1.trans this
  unfold round World.Good World.units
  simp only
  split
  · have h3 := h2.trans (drain_ev h2.inv)
    have g := h3.good h.2
    rw [units_ranAll]
    refine g.trans (runActs_good _ g.inv g.ok (fun e he => ?_))
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    obtain ⟨i, hi, e'⟩ := mem_fresh t.live noKeys [] he
    rw [← e']
    exact (g.inv.lt i (List.mem_flatMap.mpr ⟨t, ht, hi⟩)).2
  · exact h2.good h.2

theorem flush_good {dl : String → Bool} : ∀ (n : Nat) {W : World}, W.Ok → W.Good (flush dl n W)
  | 0, W, h => Good.refl h.1 h.2
  | n + 1, W, h => by
    unfold flush
    split
    · exact Good.refl h.1 h.2
    split
    · exact Good.refl h.1 h.2
    · have g := round_good (dl := dl) h
      exact Good.trans g (flush_good n g.ok')

theorem finishMount_good {r : Nat} {q : M × Live × Status} {W : World} (o : ∀ f ∈ W.m.out, OutOk f)
    (h : Ev W.m W.units q.1 (flat noKeys [] q.2.1 ++ W.units)) : W.Good (finishMount r q W) := by
  unfold finishMount World.Good World.units
  split
  · refine ((h.trans (op_ev h.inv (o := .mount r) trivial)).perm ?_).good o
    simp only [World.units, unitsOf, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    permt
  · exact (h.trans (destroy_ev h.inv)).good o

theorem mountW_good {dl : String → Bool} {c : Tm} {r : Nat} {W : World} (h : W.Ok) : W.Good (mountW dl c r W) :=
  finishMount_good h.2 (build_ev dl false c r W.m W.units noKeys [] h.1)

theorem hydrateW_good {dl : String → Bool} {c : Tm} {r : Nat} {W : World} (h : W.Ok) :
    W.Good (hydrateW dl c r W) := by
  have h1 := build_ev dl true c r W.m W.units noKeys [] h.1
  unfold hydrateW
  simp only
  split
  · have g : W.Good { W with m := destroy (build dl true c r W.m).2.1 (build dl true c r W.m).1 } :=
      (h1.trans (destroy_ev h1.inv)).good h.2
    exact Good.trans g (mountW_good g.ok')
  · exact finishMount_good h.2 h1

theorem perm_eraseIdx {ts : List Mt} {i : Nat} {t : Mt} (h : ts[i]? = some t) :
    (unitsOf ts).Perm (flat noKeys [] t.live ++ unitsOf (ts.eraseIdx i)) := by
  induction ts generalizing i with
  | nil => cases h
  | cons a ts ih =>
    cases i with
    | zero => cases h; exact List.Perm.refl _
    | succ i =>
      have := ih (i := i) h
      simp only [List.eraseIdx_cons_succ, unitsOf, List.flatMap_cons] at this ⊢
      refine (this.append_left _).trans ?_
      permt

theorem unmountW_good {i : Nat} {W : World} (h : W.Ok) : W.Good (unmountW i W) := by
  unfold unmountW
  split
  · rename_i t ht
    have p := perm_eraseIdx ht
    have h1 := (destroy_ev (h.1.perm p)).start p
    exact (h1.trans (op_ev h1.inv (o := .unmount t.root) trivial)).good h.2
  · exact Good.refl h.1 h.2

theorem node_lt {W : World} (h : W.Ok) {tg : Tg} {x : Nat} (hx : W.m.node tg = some x) : x < W.m.doc.size := by
  cases tg with
  | obj o =>
    have := h.1.body
    cases hx
    cases o <;> simp only [Obj.node] <;> omega
  | key n =>
    obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.mp (show W.m.made.lookup n = some x from hx)
    exact h.1.made (n, x) (by rw [e]; simp)

/-- **Every operation of a program keeps the invariant.** -/
theorem step_good {dl : String → Bool} {n : Nat} {W : World} (h : W.Ok) (o : WOp) : W.Good (stepW dl n W o) := by
  have hr : W.Good W := Good.refl h.1 h.2
  unfold stepW
  split
  · exact hr
  cases o with
  | host key =>
    obtain ⟨a, _, c, q⟩ := newEl_core h.1.toCore 2 key
    exact (same_ev h.1 a (Nat.le_of_lt c) rfl (fun r _ _ _ _ => (q r).mp)).good h.2
  | mount c tg =>
    simp only; split
    · exact mountW_good h
    · exact hr
  | hydrate c tg =>
    simp only; split
    · exact hydrateW_good h
    · exact hr
  | unmount i => exact unmountW_good h
  | set s v =>
    exact (same_ev (m1 := { W.m with sig := write W.m.sig [(s, v)] }) h.1 (h.1.toCore.congr rfl rfl (Nat.le_refl _) h.1.made h.1.user)
      (Nat.le_refl _) rfl (fun _ _ _ _ _ => id)).good h.2
  | microtask =>
    have g : W.Good { W with m := drain W.m } := (drain_ev h.1).good h.2
    exact Good.trans g (flush_good n g.ok')
  | flush => exact flush_good n h
  | fire tg t b =>
    simp only; split
    · exact fire_good h.1 h.2 _ t b
    · exact hr
  | on tg t c f =>
    simp only; split
    · rename_i x hx; exact (userOn_ev h.1 (node_lt h hx) t c f).good h.2
    · exact hr
  | off i =>
    simp only; split
    · rename_i r hx; exact (removeUser_ev h.1 (List.mem_of_getElem? hx)).good h.2
    · exact hr

theorem steps_good {dl : String → Bool} {n : Nat} : ∀ (os : List WOp) {W : World}, W.Ok → W.Good (W.steps dl n os)
  | [], _, h => Good.refl h.1 h.2
  | o :: os, _, h => Good.trans (step_good h o) (steps_good os (step_good h o).ok')

theorem init_ok : World.init.Ok := by
  have k1 := keep_step (dinv_init : DInv (Doc.init : Doc H)) (o := .create) trivial
  have k2 := keep_step (dinv_step dinv_init .create : DInv (step (Doc.init : Doc H) .create)) (o := .insert 2 0) trivial
  have hl : ∀ y l, isRootAny l = false → l ∉ (World.init.m.doc.nd y).listeners := by
    intro y l hl hm
    have := (k1.lis y l hl).mp ((k2.lis y l hl).mp hm)
    cases this
  refine ⟨⟨⟨⟨dinv_steps _ dinv_init, fun y t c h => hl y _ rfl, fun y e he => ?_, fun p hp => (by cases hp), by decide,
    fun e he => (by cases he), fun r hr => (by cases hr)⟩, fun r u k _ => ?_, fun r u k _ hq => ?_, fun i hi => (by cases hi), List.nodup_nil⟩,
    fun i hi => (by cases hi)⟩, fun f hf => (by cases hf)⟩
  · rcases k2.dels y e he with h | h
    · rcases k1.dels y e h with h | h
      · cases h
      · exact h
    · exact h
  · refine iff_of_false ?_ ?_
    · rintro (h | ⟨p, hp, _⟩)
      · exact hl _ _ rfl h
      · cases hp
    · rintro ⟨i, hi, _⟩; cases hi
  · rcases hq with h | ⟨p, hp, _⟩
    · exact (hl _ _ rfl h).elim
    · cases hp

theorem Reach.ok {dl : String → Bool} {n : Nat} {W : World} (h : Reach dl n W) : W.Ok := by
  obtain ⟨os, rfl⟩ := h; exact (steps_good os init_ok).ok'

theorem Reach.steps {dl : String → Bool} {n : Nat} {W : World} (h : Reach dl n W) (os : List WOp) :
    Reach dl n (W.steps dl n os) := by
  obtain ⟨os0, rfl⟩ := h; exact ⟨os0 ++ os, by simp [World.steps, List.foldl_append]⟩

end SvelteRender.Pkg12Events08
