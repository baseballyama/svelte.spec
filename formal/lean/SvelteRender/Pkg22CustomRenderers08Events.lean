/-
  Annex D.6 (SvelteRender), package "22-custom-renderers-08": event attributes in DOM content that is rendered into the container
  of a crossing (renderer.cross.dom-container-events), on the page of package 12-events-05.

  A crossing whose guest is the DOM renders its content into the container that `host` returned, and makes the container a
  delegation root (sec-crossrenderers steps 10 to 12). That is what `mountW` does for a mount target; the container is a node that is
  created without a parent. `CPage` is a page whose program also creates such containers (`container`), puts them into the document or
  into any other content, and takes them out again (`connect`, `disconnect`), at any time: before the crossing, while it has
  content, and after it. The operations `mount` and `unmount` of the page, with the key of a container, create and destroy a crossing.
-/
import SvelteRender.Pkg12Events05Reqs

namespace SvelteRender.Pkg22CustomRenderers08

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 (Doc Nd Eff Slots Op DInv dinv_step nodesOf step pathFrom eventPath_ok)
open SvelteRender.Pkg12Events03 (delegates dispatch_own own)
open SvelteRender.Pkg12Events05

set_option autoImplicit false

/-! ## The program -/

/-- An operation: one of the page, or `container key`: the renderer creates the container that its `host` method returns, a DOM element
    without a parent; `connect key tg`: user code appends the container to the node `tg`; `disconnect key`: user code removes it. -/
inductive COp where
  | op (o : WOp)
  | container (key : Nat)
  | connect (key : Nat) (tg : Tg)
  | disconnect (key : Nat)

/-- A page and the containers of its renderers. -/
structure CPage where
  page : Page
  boxes : List Nat

def CPage.init : CPage := ⟨Page.init, []⟩

/-- A new element without a parent, for the key `key` of the program. -/
def newBox (key : Nat) (m : M) : M := { m.op .create with next := m.next + 1, made := (key, m.doc.size) :: m.made }

/-- The page with another state of the document. -/
def Page.withM (P : Page) (m : M) : Page := { P with world := { P.world with m := m } }

/-- The container that the program names with a key. -/
def CPage.box (P : CPage) (key : Nat) : Option Nat := (P.page.world.m.made.lookup key).filter fun x => P.boxes.contains x

/-- One operation. -/
def CPage.step (dl : String → Bool) (n : Nat) (P : CPage) : COp → CPage
  | .op o => { P with page := P.page.step dl n o }
  | .container key =>
    ⟨{ (Page.withM P.page (newBox key P.page.world.m)) with hosts := P.page.world.m.doc.size :: P.page.hosts }, P.page.world.m.doc.size :: P.boxes⟩
  | .connect key tg => match P.box key, P.page.world.m.node tg with
    | some x, some p => { P with page := Page.withM P.page (P.page.world.m.op (.insert x p)) }
    | _, _ => P
  | .disconnect key => match P.box key with
    | some x => { P with page := Page.withM P.page (P.page.world.m.op (.remove x)) }
    | none => P

def CPage.steps (dl : String → Bool) (n : Nat) (P : CPage) (os : List COp) : CPage := os.foldl (CPage.step dl n) P

/-- The pages that programs produce. -/
def CReach (dl : String → Bool) (n : Nat) (P : CPage) : Prop := ∃ os, P = CPage.init.steps dl n os

/-! ## The nodes of the components -/

/-- The element nodes of a fragment. -/
def els : Live → List Nat
  | .nil => []
  | .el _ x _ _ _ b r => x :: (els b ++ els r)
  | .inst _ _ _ _ b r | .ifb _ _ _ _ b r => els b ++ els r

theorem flat_els : ∀ (L : Live) (p : Nat), ∀ it ∈ flat p L, ∀ x, it.node = some x → x ∈ els L
  | .nil, _, it, h, _, _ => by cases h
  | .el u y d ran tds b r, p, it, h, x, hx => by
    simp only [flat, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · cases hx; simp [els]
    · simp [els, flat_els b y it h x hx]
    · simp [els, flat_els r p it h x hx]
  | .inst u hi sp tds b r, p, it, h, x, hx => by
    simp only [flat, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · cases hx
    · simp [els, flat_els b p it h x hx]
    · simp [els, flat_els r p it h x hx]
  | .ifb _ _ _ _ b r, p, it, h, x, hx => by
    rcases List.mem_append.mp h with h | h
    · simp [els, flat_els b p it h x hx]
    · simp [els, flat_els r p it h x hx]

theorem els_ran : ∀ L : Live, els L.ranAll = els L
  | .nil => rfl
  | .el _ _ _ _ _ b r => by simp [Live.ranAll, els, els_ran b, els_ran r]
  | .inst _ _ _ _ b r => by simp [Live.ranAll, els, els_ran b, els_ran r]
  | .ifb _ _ _ _ b r => by simp [Live.ranAll, els, els_ran b, els_ran r]

section
variable (dl : String → Bool)

theorem addManaged_size (x : Nat) (t : String) (c : Bool) (src : Src) (lab : Nat) (eff : Eff) (m : M) : m.doc.size ≤ (addManaged dl x t c src lab eff m).doc.size := by
  unfold addManaged; split
  · exact Nat.le_refl _
  · exact step_size _ _

theorem attach_size (reg tear : Bool) (u : Nat) : ∀ (as : List (Nat × At)) (k : Nat) (m : M), m.doc.size ≤ (attach dl reg tear u k as m).1.doc.size
  | [], _, _ => Nat.le_refl _
  | (y, a) :: as, k, m => by
    simp only [attach]
    split
    · exact Nat.le_trans (step_size m.doc (.delegate y a.type (some ⟨m.next, .deleg u k, a.lab, a.eff⟩)))
        (attach_size reg tear u as (k + 1) { m.op (.delegate y a.type (some ⟨m.next, .deleg u k, a.lab, a.eff⟩)) with next := m.next + 1 })
    · exact Nat.le_trans (addManaged_size dl _ _ _ _ _ _ _) (attach_size reg tear u as _ _)

theorem bindTypes_size (u x s : Nat) : ∀ (ts : List String) (m : M), m.doc.size ≤ (bindTypes u x s ts m).doc.size
  | [], _ => Nat.le_refl _
  | t :: ts, m => Nat.le_trans (step_size m.doc (.native x t false ⟨m.next, .bind u s, 0, {}⟩))
      (bindTypes_size u x s ts { m.op (.native x t false ⟨m.next, .bind u s, 0, {}⟩) with next := m.next + 1 })

theorem bindAll_size (u x : Nat) : ∀ (bs : List Bd) (m : M), m.doc.size ≤ (bindAll u x bs m).doc.size
  | [], _ => Nat.le_refl _
  | _ :: bs, _ => Nat.le_trans (bindTypes_size u x _ _ _) (bindAll_size u x bs _)

theorem newEl_size (p key : Nat) (m : M) : m.doc.size ≤ (newEl p key m).doc.size :=
  Nat.le_trans (Nat.le_succ _) (step_size (step m.doc (.create : Op H)) (.insert m.doc.size p))

/-- Instantiation gives elements with new nodes. -/
theorem build_els (hyd : Bool) : ∀ (t : Tm) (p : Nat) (m : M), m.doc.size ≤ (build dl hyd p t m).1.doc.size ∧ ∀ x ∈ els (build dl hyd p t m).2.1, m.doc.size ≤ x
  | .nil, _, m | .fail _, _, m => ⟨Nat.le_refl _, by simp [build, els]⟩
  | .mismatch r, p, m => by
    simp only [build]; split
    · exact ⟨Nat.le_refl _, by simp [els]⟩
    · exact build_els hyd r p m
  | .special _ _ r, p, m => build_els hyd r p m
  | .el d c r, p, m => by
    simp only [build]
    have h1 := Nat.le_trans (newEl_size p d.key m) (Nat.le_trans (bindAll_size m.next m.doc.size d.binds _)
      (attach_size dl true d.media m.next (d.attrs.map fun a => (m.doc.size, a)) 0 _))
    obtain ⟨h2, h3⟩ := build_els hyd c m.doc.size (attach dl true d.media m.next 0 (d.attrs.map fun a => (m.doc.size, a)) (bindAll m.next m.doc.size d.binds (newEl p d.key m))).1
    split
    · obtain ⟨h4, h5⟩ := build_els hyd r p (build dl hyd m.doc.size c (attach dl true d.media m.next 0 (d.attrs.map fun a => (m.doc.size, a)) (bindAll m.next m.doc.size d.binds (newEl p d.key m))).1).1
      refine ⟨Nat.le_trans h1 (Nat.le_trans h2 h4), fun x hx => ?_⟩
      simp only [els, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans h1 (h3 x hx)
      · exact Nat.le_trans (Nat.le_trans h1 h2) (h5 x hx)
    · refine ⟨Nat.le_trans h1 h2, fun x hx => ?_⟩
      simp only [els, List.append_nil, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans h1 (h3 x hx)
  | .comp err b r, p, m => by
    simp only [build]
    split
    · exact ⟨Nat.le_refl _, by simp [els]⟩
    have h1 : m.doc.size ≤ _ := attach_size dl false true m.next b.specials 0 { m with next := m.next + 1 }
    obtain ⟨h2, h3⟩ := build_els hyd b p (attach dl false true m.next 0 b.specials { m with next := m.next + 1 }).1
    split
    · obtain ⟨h4, h5⟩ := build_els hyd r p (build dl hyd p b (attach dl false true m.next 0 b.specials { m with next := m.next + 1 }).1).1
      refine ⟨Nat.le_trans h1 (Nat.le_trans h2 h4), fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.le_trans h1 (h3 x hx)
      · exact Nat.le_trans (Nat.le_trans h1 h2) (h5 x hx)
    · refine ⟨Nat.le_trans h1 h2, fun x hx => ?_⟩
      simp only [els, List.append_nil] at hx
      exact Nat.le_trans h1 (h3 x hx)
  | .ifb s a b r, p, m => by
    simp only [build]
    have hc : m.doc.size ≤ (if m.sig s then build dl hyd p a m else build dl hyd p b m).1.doc.size ∧
        ∀ x ∈ els (if m.sig s then build dl hyd p a m else build dl hyd p b m).2.1, m.doc.size ≤ x := by
      split
      · exact build_els hyd a p m
      · exact build_els hyd b p m
    generalize (if m.sig s then build dl hyd p a m else build dl hyd p b m) = q at *
    split
    · obtain ⟨h4, h5⟩ := build_els hyd r p q.1
      refine ⟨Nat.le_trans hc.1 h4, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hc.2 x hx
      · exact Nat.le_trans hc.1 (h5 x hx)
    · exact ⟨hc.1, fun x hx => hc.2 x (by simpa [els] using hx)⟩

theorem destroy_size (L : Live) (m : M) : m.doc.size ≤ (destroy L m).doc.size := by
  have h1 : ∀ (rs : List Ref) (m : M), m.doc.size ≤ (rs.foldl removeRef m).doc.size := by
    intro rs
    induction rs with
    | nil => intro m; exact Nat.le_refl _
    | cons r rs ih => intro m; exact ih (removeRef m r)
  have h2 : ∀ (xs : List Nat) (m : M), m.doc.size ≤ (xs.foldl (fun m x => m.op (.remove x)) m).doc.size := by
    intro xs
    induction xs with
    | nil => intro m; exact Nat.le_refl _
    | cons x xs ih => intro m; exact Nat.le_trans (step_size _ _) (ih (m.op (.remove x)))
  exact Nat.le_trans (h1 _ _) (h2 _ _)

/-- An update gives elements with the nodes of before and new nodes. -/
theorem upd_els : ∀ (L : Live) (p : Nat) (m : M), m.doc.size ≤ (upd dl p L m).1.doc.size ∧ ∀ x ∈ els (upd dl p L m).2.1, x ∈ els L ∨ m.doc.size ≤ x
  | .nil, _, _ => ⟨Nat.le_refl _, fun _ h => .inl h⟩
  | .el u y d ran tds b r, p, m => by
    obtain ⟨h1, h2⟩ := upd_els b y m
    obtain ⟨h3, h4⟩ := upd_els r p (upd dl y b m).1
    refine ⟨Nat.le_trans h1 h3, fun x hx => ?_⟩
    simp only [upd, els, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx | hx
    · exact .inl (.inl hx)
    · exact (h2 x hx).imp_left fun h => .inr (.inl h)
    · exact (h4 x hx).imp (fun h => .inr (.inr h)) (Nat.le_trans h1)
  | .inst u hi sp tds b r, p, m => by
    obtain ⟨h1, h2⟩ := upd_els b p m
    obtain ⟨h3, h4⟩ := upd_els r p (upd dl p b m).1
    refine ⟨Nat.le_trans h1 h3, fun x hx => ?_⟩
    simp only [upd, els, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (h2 x hx).imp_left .inl
    · exact (h4 x hx).imp .inr (Nat.le_trans h1)
  | .ifb s cur a c b r, p, m => by
    simp only [upd]
    split
    · obtain ⟨h1, h2⟩ := upd_els b p m
      obtain ⟨h3, h4⟩ := upd_els r p (upd dl p b m).1
      refine ⟨Nat.le_trans h1 h3, fun x hx => ?_⟩
      simp only [els, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact (h2 x hx).imp_left .inl
      · exact (h4 x hx).imp .inr (Nat.le_trans h1)
    · obtain ⟨h1, h2⟩ := build_els dl false (if m.sig s then a else c) p (destroy b m)
      have h0 := destroy_size b m
      generalize build dl false p (if m.sig s then a else c) (destroy b m) = q at *
      have h3 : m.doc.size ≤ (if q.2.2 = .ok then q.1 else destroy q.2.1 q.1).doc.size := by
        split
        · omega
        · have := destroy_size q.2.1 q.1; omega
      generalize (if q.2.2 = .ok then q.1 else destroy q.2.1 q.1) = m1 at *
      obtain ⟨h4, h5⟩ := upd_els r p m1
      refine ⟨Nat.le_trans h3 h4, fun x hx => ?_⟩
      simp only [els, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · split at hx
        · exact .inr (Nat.le_trans h0 (h2 x hx))
        · cases hx
      · exact (h5 x hx).imp .inr (Nat.le_trans h3)

/-- The element nodes of all components. -/
def elsAll (ts : List Mt) : List Nat := ts.flatMap fun t => els t.live

theorem updAll_els : ∀ (ts : List Mt) (m : M), m.doc.size ≤ (updAll dl ts m).1.doc.size ∧ ∀ x ∈ elsAll (updAll dl ts m).2.1, x ∈ elsAll ts ∨ m.doc.size ≤ x
  | [], _ => ⟨Nat.le_refl _, fun _ h => .inl h⟩
  | t :: ts, m => by
    obtain ⟨h1, h2⟩ := upd_els dl t.live t.root m
    obtain ⟨h3, h4⟩ := updAll_els ts (upd dl t.root t.live m).1
    refine ⟨Nat.le_trans h1 h3, fun x hx => ?_⟩
    simp only [updAll, elsAll, List.flatMap_cons, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (h2 x hx).imp_left .inl
    · exact (h4 x hx).imp .inr (Nat.le_trans h1)

theorem runActs_size (l : List (Nat × Nat × ElD)) (m : M) : m.doc.size ≤ (runActs dl l m).doc.size := by
  have h2 : ∀ (as : List Act) u x d m, m.doc.size ≤ (as.foldl (runAct dl u x d) m).doc.size := by
    intro as
    induction as with
    | nil => intro _ _ _ _; exact Nat.le_refl _
    | cons a as ih =>
      intro u x d m
      refine Nat.le_trans ?_ (ih u x d _)
      cases a with
      | fire t bub => exact Nat.le_refl _
      | on t c lab => exact addManaged_size dl x t c .user lab {} m
  unfold runActs
  induction l generalizing m with
  | nil => exact Nat.le_refl _
  | cons e l ih => exact Nat.le_trans (h2 _ _ _ _ _) (ih _)

theorem drain_size (m : M) : m.doc.size ≤ (drain m).doc.size := by
  have : ∀ (q : List Pend) (d : Doc H), d.size ≤ (q.foldl (fun d p => if p.removed then d else
      Pkg12Events01.step d (.managed p.node p.type p.cap p.h)) d).size := by
    intro q
    induction q with
    | nil => intro d; exact Nat.le_refl _
    | cons p q ih =>
      intro d
      refine Nat.le_trans ?_ (ih _)
      simp only
      split
      · exact Nat.le_refl _
      · exact step_size _ _
  exact this _ _

/-- A world has the element nodes of before, except for new nodes. -/
def Els (W W' : World) : Prop := W.m.doc.size ≤ W'.m.doc.size ∧ ∀ x ∈ elsAll W'.mounts, x ∈ elsAll W.mounts ∨ W.m.doc.size ≤ x

variable {dl}

theorem Els.refl (W : World) : Els W W := ⟨Nat.le_refl _, fun _ h => .inl h⟩

theorem Els.trans {W W1 W2 : World} (h : Els W W1) (h' : Els W1 W2) : Els W W2 :=
  ⟨Nat.le_trans h.1 h'.1, fun x hx => (h'.2 x hx).elim (h.2 x) fun e => .inr (Nat.le_trans h.1 e)⟩

variable (dl)

theorem round_els (W : World) : Els W (round dl W) := by
  have h0 := drain_size W.m
  obtain ⟨h1, h2⟩ := updAll_els dl W.mounts (drain W.m)
  simp only [round]
  generalize updAll dl W.mounts (drain W.m) = q at *
  split
  · refine ⟨Nat.le_trans h0 (Nat.le_trans h1 (Nat.le_trans (drain_size _) (runActs_size dl _ _))), fun x hx => ?_⟩
    have : elsAll (q.2.1.map fun t => ⟨t.root, t.live.ranAll⟩) = elsAll q.2.1 := by simp only [elsAll, List.flatMap_map, els_ran]
    dsimp only at hx
    rw [this] at hx
    exact (h2 x hx).imp_right (Nat.le_trans h0)
  · exact ⟨Nat.le_trans h0 h1, fun x hx => (h2 x hx).imp_right (Nat.le_trans h0)⟩

theorem flush_els : ∀ (n : Nat) (W : World), Els W (flush dl n W)
  | 0, W => .refl W
  | n + 1, W => by
    unfold flush
    split
    · exact .refl W
    · split
      · exact .refl W
      · exact (round_els dl W).trans (flush_els n _)

theorem finish_els (r : Nat) (q : M × Live × Status) (W : World) (h1 : W.m.doc.size ≤ q.1.doc.size) (h2 : ∀ x ∈ els q.2.1, W.m.doc.size ≤ x) :
    Els W (finishMount r q W) := by
  unfold finishMount
  split
  · refine ⟨Nat.le_trans h1 (step_size _ _), fun x hx => ?_⟩
    simp only [elsAll, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    exact hx.imp_right (h2 x)
  · exact ⟨Nat.le_trans h1 (destroy_size _ _), fun _ h => .inl h⟩

theorem mount_els (c : Tm) (r : Nat) (W : World) : Els W (mountW dl c r W) := by
  obtain ⟨h1, h2⟩ := build_els dl false (.comp false c .nil) r W.m
  exact finish_els r _ W h1 h2

theorem stepW_els (n : Nat) (hs : List Nat) (W : World) (o : WOp) : Els W (stepW dl n hs W o) := by
  cases o with
  | host key => exact .refl W
  | mount c tg =>
    simp only [stepW]
    split
    · split
      · exact mount_els dl c _ W
      · exact .refl W
    · exact .refl W
  | hydrate c tg =>
    simp only [stepW]
    split
    · split
      · rename_i r _ _
        obtain ⟨h1, h2⟩ := build_els dl true (.comp false c .nil) r W.m
        unfold hydrateW
        dsimp only
        split
        · refine Els.trans (W1 := { W with m := destroy _ _ }) ⟨Nat.le_trans h1 (destroy_size _ _), fun _ h => .inl h⟩ (mount_els dl c _ _)
        · exact finish_els r _ W h1 h2
      · exact .refl W
    · exact .refl W
  | unmount i =>
    simp only [stepW, unmountW]
    split
    · refine ⟨Nat.le_trans (destroy_size _ _) (step_size _ _), fun x hx => .inl ?_⟩
      obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨t, List.mem_of_mem_eraseIdx ht, hx⟩
    · exact .refl W
  | set s v => exact .refl W
  | microtask => exact Els.trans (W1 := { W with m := drain W.m }) ⟨drain_size _, fun _ h => .inl h⟩ (flush_els dl n _)
  | flush => exact flush_els dl n W
  | fire tg t bub v => simp only [stepW]; split <;> exact .refl W
  | on tg t c lab =>
    simp only [stepW]; split
    · exact ⟨addManaged_size dl _ t c .user lab {} W.m, fun _ h => .inl h⟩
    · exact .refl W
  | off i => simp only [stepW]; split <;> exact .refl W

/-- The mount targets stay, and no element of a component gets the node of an old one. -/
theorem step_els (n : Nat) (P : Page) (o : WOp) : Els P.world (P.step dl n o).world ∧ ∀ x ∈ P.hosts, x ∈ (P.step dl n o).hosts := by
  unfold Page.step
  split
  · exact ⟨.refl _, fun _ h => h⟩
  · split
    · exact ⟨⟨newEl_size 2 _ _, fun _ h => .inl h⟩, fun x h => List.mem_cons_of_mem _ h⟩
    · exact ⟨stepW_els dl n _ _ _, fun _ h => h⟩

end

/-! ## Moving a container -/

theorem insert_doc {d : Doc H} (o : Op H) {x : Nat} (ho : (∃ p, o = .insert x p) ∨ o = .remove x) :
    (∀ y, y ≠ x → ((step d o).nd y).parent = (d.nd y).parent) ∧ (∀ y, ((step d o).nd y).host = (d.nd y).host) ∧
      (∀ y, ((step d o).nd y).disabled = (d.nd y).disabled) ∧ (∀ y, ((step d o).nd y).dels = (d.nd y).dels) ∧
      (step d o).size = d.size ∧ (step d o).roots = d.roots ∧ ∀ y, lis (step d o) y = lis d y := by
  unfold step
  split
  · rcases ho with ⟨p, rfl⟩ | rfl <;>
    · refine ⟨fun y e => ?_, fun y => ?_, fun y => ?_, fun y => ?_, rfl, rfl, fun y => ?_⟩
      · simp [Op.run, Doc.upd, e]
      · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
      · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
      · by_cases e : y = x <;> simp [Op.run, Doc.upd, e]
      · simp only [Op.run]; rw [lis_upd]
        by_cases e : y = x
        · subst e; simp [lis]
        · simp [e]
  · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- Moving or removing a node that is not an element of a component keeps the invariant. -/
theorem inv_moved {dl : String → Bool} {m : M} {E : List It} (h : Inv dl m E) (o : Op H) {x : Nat} (ho : (∃ p, o = .insert x p) ∨ o = .remove x)
    (hx : ∀ it ∈ E, it.node ≠ some x) : Inv dl (m.op o) E ∧ ∀ y t, (m.op o).ms y t = m.ms y t := by
  obtain ⟨par, host, dis, dels, sz, rt, l⟩ := insert_doc (d := m.doc) o ho
  have hm : ∀ y t, (m.op o).ms y t = m.ms y t := fun y t => by simp only [M.ms, M.op]; rw [l]
  refine ⟨?_, hm⟩
  exact
    { dinv := dinv_step h.dinv o
      size := by show 3 ≤ (step m.doc o).size; rw [sz]; exact h.size
      qok := fun p hp => ⟨(h.qok p hp).1, by show _ < (step m.doc o).size; rw [sz]; exact (h.qok p hp).2⟩
      sorted := fun y t => by rw [hm]; exact h.sorted y t
      bound := fun y t e he => h.bound y t e (by rwa [hm] at he)
      src := fun y t e he => h.src y t e (by rwa [hm] at he)
      uniq := fun y t e e' he he' => h.uniq y t e e' (by rwa [hm] at he) (by rwa [hm] at he')
      pres := fun it hi k y a hk => (h.pres it hi k y a hk).congr (dels y) (fun e he => by rwa [hm])
      dels := fun y t g hg => h.dels y t g (by rw [show ((m.op o).doc.nd y).dels = _ from dels y] at hg; exact hg)
      binds := fun y t c g hg => h.binds y t c g (by rw [show lis (m.op o).doc y = _ from l y] at hg; exact hg)
      bfirst := fun y => by rw [show lis (m.op o).doc y = _ from l y]; exact h.bfirst y
      pbind := fun it hi z hz b hb => by
        obtain ⟨i, g⟩ := h.pbind it hi z hz b hb
        exact ⟨i, by rw [show lis (m.op o).doc z = _ from l z]; exact g⟩
      tds := fun it hi r hr => by
        obtain ⟨a, a', a'', b⟩ := h.tds it hi r hr
        exact ⟨a, a', a'', fun t e he => b t e (by rwa [hm] at he)⟩
      handles := fun r hr => ⟨(h.handles r hr).1, fun t e he => (h.handles r hr).2 t e (by rwa [hm] at he)⟩
      nodupU := h.nodupU
      nodupX := h.nodupX
      ltU := h.ltU
      tree := fun it hi z hz => by
        obtain ⟨a, b, c, d, e⟩ := h.tree it hi z hz
        have hne : z ≠ x := fun e => hx it hi (by rw [hz, e])
        exact ⟨a, by show z < (step m.doc o).size; rw [sz]; exact b, by rw [← c]; exact host z, by rw [← d]; exact par z hne, by rw [← e]; exact dis z⟩
      reg := h.reg }

/-! ## The invariant -/

/-- The invariant of a page with containers: that of the page, and the containers are mount targets that are not elements of the components. -/
structure CInv (dl : String → Bool) (P : CPage) : Prop where
  page : PInv dl P.page
  hosts : ∀ b ∈ P.boxes, b ∈ P.page.hosts
  els : ∀ b ∈ P.boxes, b ∉ elsAll P.page.world.mounts

theorem box_mem {P : CPage} {key x : Nat} (h : P.box key = some x) : x ∈ P.boxes := by
  unfold CPage.box at h
  obtain ⟨_, h⟩ := Option.filter_eq_some_iff.mp h
  simpa using h

theorem moved_inv {dl : String → Bool} {P : CPage} (h : CInv dl P) {x : Nat} (hx : x ∈ P.boxes) (o : Op H) (ho : (∃ p, o = .insert x p) ∨ o = .remove x) :
    CInv dl { P with page := Page.withM P.page (P.page.world.m.op o) } ∧
      Tr dl (fun _ => True) P.page.world.m P.page.units (P.page.world.m.op o) P.page.units := by
  have hw := h.page.world
  obtain ⟨_, _, _, _, sz, rt, _⟩ := insert_doc (d := P.page.world.m.doc) o ho
  obtain ⟨a, hm⟩ := inv_moved hw.inv o ho fun it hi e => by
    obtain ⟨t, ht, hi⟩ := mem_flats.mp hi
    exact h.els x hx (List.mem_flatMap.mpr ⟨t, ht, flat_els t.live t.root it hi x e⟩)
  exact ⟨⟨⟨⟨a, hw.good, hw.roots, by show (step _ o).roots.Perm _; rw [rt]; exact hw.droots,
      fun y hy => by show _ ∧ y < (step _ o).size; rw [sz]; exact hw.hosts y hy, hw.handles⟩,
      fun q hq => by show _ < (step _ o).size; rw [sz]; exact h.page.made q hq⟩, h.hosts, h.els⟩,
    .quiet (.same (Nat.le_refl _) (Nat.le_of_eq sz.symm) hm fun _ h => h) (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl⟩

/-- **Every operation keeps the invariant**, also the ones that move a container with content. -/
theorem cstep_inv (dl : String → Bool) (n : Nat) {P : CPage} (h : CInv dl P) (o : COp) : CInv dl (P.step dl n o) ∧
    Tr dl (fun _ => True) P.page.world.m P.page.units (P.step dl n o).page.world.m (P.step dl n o).page.units := by
  cases o with
  | op o =>
    obtain ⟨a, b⟩ := page_step dl n (R := fun _ => True) h.page o fun _ _ => trivial
    obtain ⟨⟨_, c⟩, d⟩ := step_els dl n P.page o
    refine ⟨⟨a, fun x hx => d x (h.hosts x hx), fun x hx hm => ?_⟩, b⟩
    rcases c x hm with e | e
    · exact h.els x hx e
    · have := (h.page.world.hosts x (h.hosts x hx)).2; omega
  | container key =>
    have hw := h.page.world
    obtain ⟨f, sz, rt, l⟩ := step_create hw.inv.dinv
    have hms : ∀ y t, (newBox key P.page.world.m).ms y t = P.page.world.m.ms y t := fun y t => by simp only [M.ms, newBox, M.op]; rw [l]
    have hsz : (newBox key P.page.world.m).doc.size = P.page.world.m.doc.size + 1 := sz
    have hi : Inv dl (newBox key P.page.world.m) (flats P.page.world.mounts) :=
      hw.inv.frame (dinv_step hw.inv.dinv (.create : Op H)) f (by rw [hsz]; exact Nat.le_succ _) (fun p hp => ⟨(hw.inv.qok p hp).1, by rw [hsz]; exact Nat.lt_succ_of_lt (hw.inv.qok p hp).2⟩)
        (Nat.le_succ _) rfl (fun y => ⟨[], by rw [List.append_nil]; exact l y, by simp⟩) hms
    refine ⟨⟨⟨⟨hi, hw.good, fun t ht => List.mem_cons_of_mem _ (hw.roots t ht), ?_, fun x hx => ?_, hw.handles⟩, fun q hq => ?_⟩, fun x hx => ?_, fun x hx hm => ?_⟩,
      .quiet (.same (Nat.le_succ _) (by show _ ≤ (newBox key P.page.world.m).doc.size; rw [hsz]; exact Nat.le_succ _) hms fun _ h => h) (fun it hi => .inl (List.mem_map_of_mem hi)) rfl rfl⟩
    · show (newBox key P.page.world.m).doc.roots.Perm _
      rw [show (newBox key P.page.world.m).doc.roots = _ from rt]; exact hw.droots
    · show 2 ≤ x ∧ x < (newBox key P.page.world.m).doc.size
      rw [hsz]
      have := hw.inv.size
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega, Nat.lt_succ_self _⟩
      · exact ⟨(hw.hosts x hx).1, Nat.lt_succ_of_lt (hw.hosts x hx).2⟩
    · show q.2 < (newBox key P.page.world.m).doc.size
      rw [hsz]
      rcases List.mem_cons.mp (show q ∈ (key, P.page.world.m.doc.size) :: P.page.world.m.made from hq) with rfl | hq
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.page.made q hq)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h.hosts x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hm
        have : ∀ (L : Live) (p : Nat), (∀ it ∈ flat p L, ∀ x, it.node = some x → x < P.page.world.m.doc.size) → ∀ x ∈ els L, x < P.page.world.m.doc.size := by
          intro L
          induction L with
          | nil => intro _ _ x hx; cases hx
          | el u y d ran tds b r ihb ihr =>
            intro p H x hx
            simp only [els, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hx | hx
            · exact H _ (by simp only [flat]; exact List.mem_cons_self ..) x rfl
            · exact ihb y (fun it hi => H it (by simp [flat, hi])) x hx
            · exact ihr p (fun it hi => H it (by simp [flat, hi])) x hx
          | inst u hi sp tds b r ihb ihr =>
            intro p H x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact ihb p (fun it hi => H it (by simp [flat, hi])) x hx
            · exact ihr p (fun it hi => H it (by simp [flat, hi])) x hx
          | ifb s cur a c b r ihb ihr =>
            intro p H x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact ihb p (fun it hi => H it (by simp [flat, hi])) x hx
            · exact ihr p (fun it hi => H it (by simp [flat, hi])) x hx
        have := this t.live t.root (fun it hi x hx => (hw.inv.tree it (mem_flats.mpr ⟨t, ht, hi⟩) x hx).2.1) _ hm
        omega
      · exact h.els x hx hm
  | connect key tg =>
    simp only [CPage.step]
    split
    · rename_i x p hx _
      exact moved_inv h (box_mem hx) _ (.inl ⟨p, rfl⟩)
    · exact ⟨h, .refl _ _⟩
  | disconnect key =>
    simp only [CPage.step]
    split
    · rename_i x hx
      exact moved_inv h (box_mem hx) _ (.inr rfl)
    · exact ⟨h, .refl _ _⟩

theorem csteps_inv (dl : String → Bool) (n : Nat) : ∀ (os : List COp) {P : CPage}, CInv dl P → CInv dl (P.steps dl n os) ∧
    Tr dl (fun _ => True) P.page.world.m P.page.units (P.steps dl n os).page.world.m (P.steps dl n os).page.units
  | [], _, h => ⟨h, .refl _ _⟩
  | o :: os, _, h => by
    obtain ⟨a, b⟩ := cstep_inv dl n h o
    obtain ⟨c, d⟩ := csteps_inv dl n os a
    exact ⟨c, b.trans d⟩

theorem CReach.inv {dl : String → Bool} {n : Nat} {P : CPage} (h : CReach dl n P) : CInv dl P := by
  obtain ⟨os, rfl⟩ := h
  exact (csteps_inv dl n os ⟨init_inv dl, fun _ h => by (cases h), fun _ h => by (cases h)⟩).1

/-! ## renderer.cross.dom-container-events -/

/-- **Event attributes in DOM content that is rendered into a container work as in any DOM content, whether or not the container is connected to
    the document** (renderer.cross.dom-container-events; compare `Pkg12Events05.attach_timing`). `t` is the content of a crossing, in the
    container `t.root`, and `it` is an element or a component of it, that was created before the Flush `o` completed (`hu`). After any further
    operations `os`, among them the ones that connect, move and disconnect the container, an event of the type of its event attribute `a` whose path
    has the node `x` of this attribute calls the handler, or a call before it prevented that (`Reached`). It holds for listeners and for delegated events,
    which need a bubbling event (`hd`). No hypothesis is about where the container is. -/
theorem container_events {dl : String → Bool} {n : Nat} {P : CPage} (h : CReach dl n P) {o : WOp} (ho : o = .flush ∨ o = .microtask)
    (hb : (P.page.step dl n o).world.broken = false) (hf : (P.page.step dl n o).world.finished = true) (os : List COp) {Q : CPage}
    (hQ : Q = (P.step dl n (.op o)).steps dl n os) {t : Mt} (ht : t ∈ Q.page.world.mounts)
    {it : It} (hi : it ∈ flat t.root t.live) (hu : it.u < (P.page.step dl n o).world.m.next)
    {k x : Nat} {a : At} (hk : it.ats[k]? = some (x, a)) {z : Nat} (hz : z < Q.page.world.m.doc.size) (hx : x ∈ nodesOf (Q.page.world.m.path z)) {bub : Bool}
    (hb' : a.cap = true ∨ bub = true ∨ z = x) (hd : it.reg = true → delegates a.name = true → bub = true) :
    Reached (Q.page.world.m.path z) (Q.page.world.m.log z a.type bub) it.u k x a := by
  subst hQ
  have h1 := (cstep_inv dl n h.inv (.op o)).1
  obtain ⟨h2, ht'⟩ := csteps_inv dl n os h1
  have hq := flushed ho hb hf
  refine attr_reached h2.page.world.inv h2.page.world.rooted (mem_flats.mpr ⟨t, ht, hi⟩) hk (fun e he hs => ?_) hz hx hb' hd
  obtain ⟨tr, hs⟩ := hs
  refine placed ht'.evo (Nat.le_refl _) (by rw [show (P.step dl n (.op o)).page.world.m.queue = [] from hq]; simp) he ?_
  rcases ht'.evo.ms _ _ e he with h3 | ⟨_, h3⟩
  · exact h1.page.world.inv.bound _ _ e h3
  · have := h3 _ _ _ hs
    have hu : it.u < (P.step dl n (.op o)).page.world.m.next := hu
    omega

/-- The event attributes of an element are reached by the events that are dispatched on it. -/
theorem container_events_element {dl : String → Bool} {n : Nat} {P : CPage} (h : CReach dl n P) {o : WOp} (ho : o = .flush ∨ o = .microtask)
    (hb : (P.page.step dl n o).world.broken = false) (hf : (P.page.step dl n o).world.finished = true) (os : List COp) {Q : CPage}
    (hQ : Q = (P.step dl n (.op o)).steps dl n os) {t : Mt} (ht : t ∈ Q.page.world.mounts)
    {it : It} (hi : it ∈ flat t.root t.live) (hu : it.u < (P.page.step dl n o).world.m.next) {x : Nat} (hn : it.node = some x)
    {k : Nat} {a : At} (hk : it.ats[k]? = some (x, a)) {bub : Bool} (hd : it.reg = true → delegates a.name = true → bub = true) :
    Reached (Q.page.world.m.path x) (Q.page.world.m.log x a.type bub) it.u k x a := by
  have hv : Inv dl Q.page.world.m (flats Q.page.world.mounts) := by subst hQ; exact (csteps_inv dl n os (cstep_inv dl n h.inv (.op o)).1).1.page.world.inv
  exact container_events h ho hb hf os hQ ht hi hu hk (hv.tree it (mem_flats.mpr ⟨t, ht, hi⟩) x hn).2.1
    (List.mem_of_getElem? (target_entry hv.dinv x bub).2) (.inr (.inr rfl)) hd

/-- The node `y` is `r` or below it. -/
inductive Inside (d : Doc H) (r : Nat) : Nat → Prop where
  | self : Inside d r r
  | up (y q : Nat) : (d.nd y).parent = some q → Inside d r q → Inside d r y

theorem path_inside {d : Doc H} (hd : DInv d) {r : Nat} (h0 : r ≠ 0) (hp : (d.nd r).parent = none) : ∀ (fuel z : Nat) (adj : Bool), Inside d r z →
    ∀ y ∈ nodesOf (pathFrom d false fuel z adj), Inside d r y
  | 0, _, _, _, y, hy => by simp [pathFrom, nodesOf] at hy
  | f + 1, z, adj, hz, y, hy => by
    simp only [pathFrom, nodesOf, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hz
    · cases hz with
      | self =>
        rw [hp] at hy
        cases e : (d.nd r).host with
        | some h => rw [e] at hy; simp at hy
        | none => rw [e] at hy; simp [h0] at hy
      | up _ q e hq =>
        rw [(hd.parent e).2.2.2.2, e] at hy
        exact path_inside hd h0 hp f q false hq y hy

/-- **Events do not propagate from one renderer to another** (renderer.cross.dom-container-events). The container of a crossing is not in the tree of
    the host: when `r` has no parent, a dispatch on a node `z` of its content calls only handlers of nodes in the container, whatever the
    renderer around the crossing is and whatever is around that: the rest of the page, with the DOM content that has the crossing of the
    renderer around, the document and the window, gets no call. -/
theorem container_confined {dl : String → Bool} {n : Nat} {P : CPage} (h : CReach dl n P) {r : Nat} (hr : r ∈ P.boxes)
    (hp : (P.page.world.m.doc.nd r).parent = none) {z : Nat} (hz : Inside P.page.world.m.doc r z) (t : String) (bub : Bool) :
    ∀ c ∈ P.page.world.m.log z t bub, Inside P.page.world.m.doc r c.node := by
  intro c hc
  have hw := h.inv.page.world
  have h2 := (hw.hosts r (h.inv.hosts r hr)).1
  have key : c.node ∈ nodesOf (P.page.world.m.path z) := by
    rcases dispatch_own _ (eventPath_ok hw.inv.dinv false z) bub {} c hc with ⟨_, _, _, _, a⟩ | ho
    · exact a
    · have : ∃ js cap, c ∈ own (P.page.world.m.doc.env H.eff t false z) js cap := (List.mem_append.mp ho).elim (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, h⟩
      obtain ⟨js, cap, ho⟩ := this
      exact (mem_own ho).2.2.1
  exact path_inside hw.inv.dinv (by omega) hp _ z true hz _ key

/-- The elements that are rendered into a container are inside it, so `container_confined` is about every event in the content of a crossing. -/
theorem content_inside {dl : String → Bool} {n : Nat} {P : CPage} (h : CReach dl n P) {t : Mt} (ht : t ∈ P.page.world.mounts) :
    ∀ it ∈ flat t.root t.live, ∀ x, it.node = some x → Inside P.page.world.m.doc t.root x := by
  have hw := h.inv.page.world
  intro it hi x hx
  obtain ⟨l, hl, hb⟩ := flat_below (m := P.page.world.m) t.live t.root (fun i hi y hy => by
    obtain ⟨_, _, c, d, _⟩ := hw.inv.tree i (mem_flats.mpr ⟨t, ht, hi⟩) y hy
    exact ⟨c, d⟩) it hi x hx
  generalize t.root = r at hb
  clear hi hx ht hl
  induction hb with
  | here => exact .self
  | up _ e _ ih => exact .up _ _ e ih

end SvelteRender.Pkg22CustomRenderers08
