/-
  Annex D.7 (SvelteSSR), package 15-components-11: invariants of the component contexts. A `Frame` says which
  contexts are "ok" and what a context function that is called there gives; what the execution of code and the
  later life of the page keep is proved once for all frames (`run_frame`, `play_frame`).
  * `anyFrame`: the current context exists.
  * `keyFrame k v`: the key `k` has the value `v` (context set by a wrapper, component.function.wrapper).
  * `mapFrame n m`: the context `n` is not current and its [[Contexts]] is `m` (the given Map, context.mount-option).
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg15Components11Reqs

namespace SvelteSSR.Pkg15Components11

open SvelteRender.Pkg15Components06
open SvelteRender.Comp (CMap cset cget)

/-- `ok recs c`: the context `c` (`none` for no context) is ok among the records `recs`. `key` are the keys that code
    may set, `tree` whether it may create trees whose root does not inherit, `seen` what `hasContext` and
    `getContext` give in a context that is ok. -/
structure Frame where
  ok : List Rec → Option Nat → Prop
  key : Val → Prop
  tree : Prop
  seen : Lit → Out → Out → Prop
  wf : ∀ {rs d}, ok rs d → WF rs ∧ ∀ c, d = some c → c < rs.length
  touch : ∀ {rs c d}, ok rs (some c) → ok rs d → ok (setMap rs c (mapOf rs c)) d
  put : ∀ {rs c d k v}, key k → ok rs (some c) → ok rs d → ok (setMap rs c (cset (canon k) v (mapOf rs c))) d
  inst : ∀ {rs d}, ok rs d → ok (rs ++ [⟨none, d, none⟩]) (some rs.length)
  root : ∀ {rs d d'} (g : Option (List (Val × Val))), tree → ok rs d → (d' = none ∨ d' = d) →
    ok (rs ++ [⟨g, d', g.map fun es => mapSets es []⟩]) (some rs.length)
  app : ∀ {rs d} (r : Rec), (∀ p, r.parent = some p → p < rs.length) → ok rs d → ok (rs ++ [r]) d
  look : ∀ {rs c} (k : Lit), ok rs (some c) → seen k (.val (.bool (cget (canon k.val) (mapOf rs c)).isSome))
    (.val ((cget (canon k.val) (mapOf rs c)).getD .undef))
  out : ∀ {rs} (k : Lit), ok rs none → seen k outside outside

/-- The code sets only keys of the frame, and if `¬ F.tree` it calls neither `render` nor `mount` or `hydrate` with the
    `context` option. -/
def Code.Fits (F : Frame) : Code → Prop
  | .seq a b | .comp a b _ | .wrap a b => a.Fits F ∧ b.Fits F
  | .set k _ => F.key k.val
  | .api _ _ _ c _ opt => c.Fits F ∧ (opt = none ∨ F.tree)
  | .render _ _ c _ _ => c.Fits F ∧ F.tree
  | .reg _ _ c | .el c | .elem _ c _ => c.Fits F
  | .dyn _ _ cs _ => ∀ n, (cs n).Fits F
  | _ => True

theorem close_fits {F : Frame} {c : Code} (p : Ex) (h : c.Fits F) : (c.close p).Fits F := by
  induction c with
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | wrap a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | _ => exact h

/-- The context of every registered callback is ok, and its code fits. -/
def Nd.Jobs (F : Frame) (rs : List Rec) : Nd → Prop
  | .seq a b => a.Jobs F rs ∧ b.Jobs F rs
  | .el k | .comp _ _ k | .slot _ k | .tree _ _ _ k => k.Jobs F rs
  | .job j ts => (F.ok rs j.ctx ∧ j.fn.Fits F) ∧ ts.Jobs F rs
  | _ => True

/-- Every context that is ok among `rs` is ok among `rs'`. -/
def Frame.Le (F : Frame) (rs rs' : List Rec) : Prop := ∀ d, F.ok rs d → F.ok rs' d

theorem Nd.Jobs.mono {F : Frame} {rs rs' : List Rec} (h : F.Le rs rs') {n : Nd} (hn : n.Jobs F rs) : n.Jobs F rs' := by
  induction n with
  | seq a b iha ihb => exact ⟨iha hn.1, ihb hn.2⟩
  | job j ts ih => exact ⟨⟨h _ hn.1.1, hn.1.2⟩, ih hn.2⟩
  | el k ih => exact ih hn
  | comp _ _ k ih => exact ih hn
  | slot _ k ih => exact ih hn
  | tree _ _ _ k ih => exact ih hn
  | _ => trivial

/-- The results in the log are those of the frame. -/
def Logs (F : Frame) (log : List Ev) : Prop := ∀ l k h g, Ev.got l k h g ∈ log → F.seen k h g

theorem Logs.snoc {F : Frame} {log : List Ev} (h : Logs F log) (e : Ev) (he : ∀ l k h g, e = .got l k h g → F.seen k h g) :
    Logs F (log ++ [e]) := by
  intro l k a b hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h l k a b hm
  · exact he l k a b (List.mem_singleton.mp hm).symm

/-- The state of the page without the context that is current. -/
structure Calm (F : Frame) (s : St) : Prop where
  log : Logs F s.log
  cbs : s.cbs.Jobs F s.x.recs

/-- A state in which code runs. -/
structure Fine (F : Frame) (s : St) : Prop where
  ok : F.ok s.x.recs s.x.cur
  log : Logs F s.log
  own : s.own.Jobs F s.x.recs
  cbs : s.cbs.Jobs F s.x.recs
  out : s.out.Jobs F s.x.recs

/-- What an execution from `s` to `t` keeps. -/
structure Keeps (F : Frame) (s t : St) : Prop where
  fine : Fine F t
  le : F.Le s.x.recs t.x.recs
  cur : t.x.cur = s.x.cur

variable {F : Frame}

theorem Fine.keeps {s : St} (h : Fine F s) : Keeps F s s := ⟨h, fun _ h => h, rfl⟩

theorem Fine.emit {s : St} (h : Fine F s) (e : Ev) (he : ∀ l k h g, e = .got l k h g → F.seen k h g) :
    Fine F (s.emit e) := ⟨h.ok, h.log.snoc e he, h.own, h.cbs, h.out⟩

theorem Keeps.trans {s t u : St} (h : Keeps F s t) (h' : Keeps F t u) : Keeps F s u :=
  ⟨h'.fine, fun d hd => h'.le d (h.le d hd), h'.cur.trans h.cur⟩

theorem Keeps.emit {s t : St} (h : Keeps F s t) (e : Ev) (he : ∀ l k h g, e = .got l k h g → F.seen k h g) :
    Keeps F s (t.emit e) := ⟨h.fine.emit e he, h.le, h.cur⟩

theorem Keeps.andThen {s : St} {r : Res} {f : St → Res} (h : Keeps F s r.2) (hf : ∀ t, Fine F t → Keeps F t (f t).2) :
    Keeps F s (r.andThen f).2 := by
  rcases r with ⟨_ | e, t⟩
  · exact h.trans (hf t h.fine)
  · exact h

theorem Keeps.attempt {s : St} {r : Res} (h : Keeps F s r.2) (l : Nat) (t : Bool) : Keeps F s (r.attempt l t).2 := by
  rcases r with ⟨_ | e, u⟩
  · exact h
  · cases t
    · exact h
    · exact h.emit _ (by simp)

/-- The state after a change of the contexts. -/
theorem Fine.ctx {s : St} (h : Fine F s) (x : Ctx) (hx : F.Le s.x.recs x.recs) (hc : x.cur = s.x.cur) :
    Keeps F s { s with x := x } :=
  ⟨⟨by simp only [hc]; exact hx _ h.ok, h.log, h.own.mono hx, h.cbs.mono hx, h.out.mono hx⟩, hx, hc⟩

theorem look_keeps {s : St} (h : Fine F s) (l : Nat) (k : Lit) : Keeps F s (look s l k) := by
  rcases Option.eq_none_or_eq_some s.x.cur with hc | ⟨c, hc⟩
  · have h1 := getMap_none hc
    have h2 : look s l k = s.emit (.got l k outside outside) := by simp [look, Ctx.has, Ctx.get, h1]
    rw [h2]
    refine h.keeps.emit _ fun l' k' a b he => ?_
    cases he
    exact F.out k (hc ▸ h.ok)
  · have hw := F.wf h.ok
    have hl := hw.2 c hc
    have h1 := getMap_eq hw.1 hc hl
    have hok : F.ok s.x.recs (some c) := hc ▸ h.ok
    have h2 : look s l k = St.emit { s with x := { s.x with recs := setMap s.x.recs c (mapOf s.x.recs c) } }
        (.got l k (.val (.bool (cget (canon k.val) (mapOf s.x.recs c)).isSome))
          (.val ((cget (canon k.val) (mapOf s.x.recs c)).getD .undef))) := by
      have h3 := getMap_eq (x := { s.x with recs := setMap s.x.recs c (mapOf s.x.recs c) })
        (wf_setMap hw.1 c _) hc (by rw [setMap_length]; exact hl)
      simp only [look, Ctx.has, Ctx.get, h1, h3, mapOf_setMap hl, setMap_setMap]
    rw [h2]
    refine (h.ctx { s.x with recs := setMap s.x.recs c (mapOf s.x.recs c) } (fun d hd => F.touch hok hd) rfl).emit _ fun l' k' a b he => ?_
    cases he
    exact F.look k hok

theorem lookAll_keeps {s : St} (h : Fine F s) (l : Nat) : Keeps F s (lookAll s l) := by
  rcases Option.eq_none_or_eq_some s.x.cur with hc | ⟨c, hc⟩
  · have h2 : lookAll s l = s.emit (.all l outside) := by simp [lookAll, Ctx.all, getMap_none hc]
    rw [h2]
    exact h.keeps.emit _ (by simp)
  · have hw := F.wf h.ok
    have h1 := getMap_eq hw.1 hc (hw.2 c hc)
    simp only [lookAll, Ctx.all, h1]
    exact (h.ctx { s.x with recs := setMap s.x.recs c (mapOf s.x.recs c) } (fun d hd => F.touch (hc ▸ h.ok) hd) rfl).emit _
      (by simp)

theorem set_keeps {s : St} (h : Fine F s) (k v : Val) (hk : F.key k) : Keeps F s { s with x := (s.x.set k v).1 } := by
  rcases Option.eq_none_or_eq_some s.x.cur with hc | ⟨c, hc⟩
  · simp only [Ctx.set, getMap_none hc]
    exact h.keeps
  · have hw := F.wf h.ok
    have h1 := getMap_eq hw.1 hc (hw.2 c hc)
    refine h.ctx _ (fun d hd => ?_) ?_
    · simp only [Ctx.set, h1, setMap_setMap]
      exact F.put hk (hc ▸ h.ok) hd
    · simp only [Ctx.set, h1]

/-- A root context (sec-mount step 2.b, sec-rendercomponent step 3) is ok. -/
theorem openT_fine {s : St} (h : Fine F s) (d : Option Nat) (hd : d = none ∨ d = s.x.cur)
    (opt : Option (List (Lit × Lit))) (ht : F.tree ∨ (d = s.x.cur ∧ opt = none)) :
    Fine F (openT s d opt) ∧ F.Le s.x.recs (openT s d opt).x.recs := by
  have hw := F.wf h.ok
  have hp : ∀ p, d = some p → p < s.x.recs.length := by
    intro p hp
    rcases hd with rfl | rfl
    · cases hp
    · exact hw.2 p hp
  refine ⟨⟨?_, h.log, trivial, trivial, trivial⟩, fun e he => F.app _ hp he⟩
  rcases ht with ht | ⟨rfl, rfl⟩
  · exact F.root _ ht h.ok hd
  · exact F.inst h.ok

theorem closeT_fine {s t u : St} (l : Nat) (h : Fine F s) (hu : F.Le s.x.recs u.x.recs) (ht : Keeps F u t) :
    Keeps F s (closeT l s t) := by
  have hle : F.Le s.x.recs t.x.recs := fun d hd => ht.le d (hu d hd)
  exact ⟨⟨hle _ h.ok, ht.fine.log, h.own.mono hle, h.cbs.mono hle, ⟨h.out.mono hle, ht.fine.out, ht.fine.own⟩⟩, hle, rfl⟩

theorem callback_keeps (c : Code) : ∀ s : St, Fine F s → Keeps F s (callback c s).2 := by
  induction c with
  | seq a b iha ihb => intro s h; exact (iha s h).andThen ihb
  | wrap a b iha ihb => intro s h; exact (iha s h).andThen ihb
  | say l e => intro s h; exact h.keeps.emit _ (by simp)
  | get l k => intro s h; exact look_keeps h l k
  | all l => intro s h; exact lookAll_keeps h l
  | api l f t c e opt _ => intro s h; exact Keeps.attempt (r := (some unavailable, s)) h.keeps l t
  | _ => intro s h; exact h.keeps

theorem calls_keeps (n : Nd) : ∀ s : St, Fine F s → Keeps F s (calls n s).2 := by
  induction n with
  | seq a b iha ihb => intro s h; have h1 := iha s h; exact h1.trans (ihb _ h1.fine)
  | job j ts _ =>
    intro s h
    have h1 := h.keeps.emit (.called j.h j.l) (by simp)
    exact h1.trans (callback_keeps j.fn _ h1.fine)
  | _ => intro s h; exact h.keeps

/-- **What code keeps**: executed in a context that is ok, code that fits leaves every context ok that was, returns to
    the context that was current, reads what the frame says, and registers callbacks in contexts that are ok. -/
theorem run_frame (srv : Bool) (c : Code) (hc : c.Fits F) : ∀ (p : Ex) (s : St), Fine F s → Keeps F s (run srv c p s).2 := by
  induction c with
  | skip => intro p s h; exact h.keeps
  | undef => intro p s h; exact h.keeps
  | null => intro p s h; exact h.keeps
  | seq a b iha ihb => intro p s h; exact (iha hc.1 p s h).andThen (ihb hc.2 p)
  | wrap a b iha ihb => intro p s h; exact (iha hc.1 p s h).andThen (ihb hc.2 p)
  | say l e => intro p s h; exact h.keeps.emit _ (by simp)
  | get l k => intro p s h; exact look_keeps h l k
  | all l => intro p s h; exact lookAll_keeps h l
  | set k v => intro p s h; exact set_keeps h _ _ hc
  | api l f t c e opt ih =>
    intro p s h
    cases srv
    · have H : Keeps F s (mounted l s (run false c (.lit ((e.subst p).eval s.vars)) (openT s s.x.cur opt))).2 := by
        obtain ⟨h1, h2⟩ := openT_fine h s.x.cur (.inr rfl) opt (hc.2.symm.imp id fun h => ⟨rfl, h⟩)
        exact (closeT_fine l h h2 (ih hc.1 _ _ h1)).emit _ (by simp)
      cases f
      · exact H
      · exact H
      · exact h.keeps
    · exact Keeps.attempt (r := (some unavailable, s)) h.keeps l t
  | render l t c e opt ih =>
    intro p s h
    cases srv
    · exact h.keeps
    · refine Keeps.attempt (r := rendered l s _) ?_ l t
      obtain ⟨h1, h2⟩ := openT_fine h none (.inl rfl) opt (.inl hc.2)
      have h3 := closeT_fine l h h2 (ih hc.1 (.lit ((e.subst p).eval s.vars)) _ h1)
      have h4 := h3.trans (calls_keeps (.seq (run true c (.lit ((e.subst p).eval s.vars)) (openT s none opt)).2.cbs
        (run true c (.lit ((e.subst p).eval s.vars)) (openT s none opt)).2.own) _ h3.fine)
      simp only [rendered]
      split
      · exact h4
      · exact h4.emit _ (by simp)
  | reg k l fn _ =>
    intro p s h
    simp only [run]
    split
    · exact h.keeps
    · exact ⟨⟨h.ok, h.log, ⟨h.own, ⟨h.ok, close_fits p hc⟩, trivial⟩, h.cbs, h.out⟩, fun _ h => h, rfl⟩
  | text n => intro p s h; exact ⟨⟨h.ok, h.log, h.own, h.cbs, h.out, trivial⟩, fun _ h => h, rfl⟩
  | live e => intro p s h; exact ⟨⟨h.ok, h.log, h.own, h.cbs, h.out, trivial⟩, fun _ h => h, rfl⟩
  | el k ih =>
    intro p s h
    have h1 := ih hc p { s with out := .nil } ⟨h.ok, h.log, h.own, h.cbs, trivial⟩
    exact ⟨⟨h1.fine.ok, h1.fine.log, h1.fine.own, h1.fine.cbs, h.out.mono h1.le, h1.fine.out⟩, h1.le, h1.cur⟩
  | elem ref c e ih =>
    intro p s h
    have h1 := ih hc (e.subst p) { s with out := .nil, ret := none } ⟨h.ok, h.log, h.own, h.cbs, trivial⟩
    exact ⟨⟨h1.fine.ok, h1.fine.log, h1.fine.own, h1.fine.cbs, h.out.mono h1.le, h1.fine.out⟩, h1.le, h1.cur⟩
  | dyn l i cs e ih =>
    intro p s h
    have h0 := h.log.snoc (.pick l) (by simp)
    simp only [run]
    split
    · exact ⟨⟨h.ok, h0, h.own, h.cbs, h.out, trivial⟩, fun _ h => h, rfl⟩
    · have h1 := ih (s.counts i) (hc _) (e.subst p) { (St.emit { s with counts := fun j => if j = i then s.counts i + 1 else s.counts j }
        (.pick l)) with out := .nil } ⟨h.ok, h0, h.own, h.cbs, trivial⟩
      exact ⟨⟨h1.fine.ok, h1.fine.log, h1.fine.own, h1.fine.cbs, h.out.mono h1.le, h1.fine.out⟩, h1.le, h1.cur⟩
  | comp a b exp iha ihb =>
    intro p s h
    have hw := F.wf h.ok
    have h1 : F.Le s.x.recs (openI s).x.recs := fun d hd => F.app _ hw.2 hd
    have h2 : Fine F (openI s) := ⟨F.inst h.ok, h.log, trivial, h.cbs.mono h1, trivial⟩
    have h3 := (iha hc.1 p _ h2).andThen (ihb hc.2 p)
    have h4 : F.Le s.x.recs _ := fun d hd => h3.le d (h1 d hd)
    exact ⟨⟨h4 _ h.ok, h3.fine.log, h.own.mono h4, ⟨h3.fine.cbs, h3.fine.own⟩, h.out.mono h4, h3.fine.out, h3.fine.own⟩,
      h4, rfl⟩

/-! ## The page -/

/-- What a part of the life of a page keeps. -/
structure Lives (F : Frame) (s t : St) : Prop where
  calm : Calm F t
  le : F.Le s.x.recs t.x.recs

theorem Lives.trans {s t u : St} (h : Lives F s t) (h' : Lives F t u) : Lives F s u :=
  ⟨h'.calm, fun d hd => h'.le d (h.le d hd)⟩

theorem start_keeps {j : Job} {s : St} (h : Calm F s) (hj : F.ok s.x.recs j.ctx ∧ j.fn.Fits F) :
    Lives F s (j.start s) ∧ (j.start s).out.Jobs F (j.start s).x.recs := by
  have h1 := run_frame false j.fn hj.2 (.lit 0)
    (St.emit { s with x := { s.x with cur := j.ctx }, out := .nil, own := .nil } (.called j.h j.l))
    (Fine.emit (s := { s with x := { s.x with cur := j.ctx }, out := .nil, own := .nil })
      ⟨hj.1, h.log, trivial, h.cbs, trivial⟩ _ (by simp))
  exact ⟨⟨⟨h1.fine.log, h1.fine.cbs⟩, h1.le⟩, h1.fine.out⟩

theorem visit_keeps (d : List Nat) (n : Nd) : ∀ s : St, Calm F s → n.Jobs F s.x.recs →
    Lives F s (visit d n s).2 ∧ (visit d n s).1.Jobs F (visit d n s).2.x.recs := by
  induction n with
  | seq a b iha ihb =>
    intro s h hn
    obtain ⟨h1, h2⟩ := iha s h hn.1
    obtain ⟨h3, h4⟩ := ihb _ h1.calm (hn.2.mono h1.le)
    exact ⟨h1.trans h3, h2.mono h3.le, h4⟩
  | el k ih => intro s h hn; exact ih s h hn
  | comp _ _ k ih => intro s h hn; exact ih s h hn
  | slot _ k ih => intro s h hn; exact ih s h hn
  | tree _ _ _ k ih => intro s h hn; exact ih s h hn
  | job j ts ih =>
    intro s h hn
    simp only [visit]
    split
    · obtain ⟨h1, h2⟩ := start_keeps h hn.1
      obtain ⟨h3, h4⟩ := ih _ h1.calm (hn.2.mono h1.le)
      have h5 := h1.trans h3
      exact ⟨h5, ⟨h5.le _ hn.1.1, hn.1.2⟩, h4, h2.mono h3.le⟩
    · obtain ⟨h3, h4⟩ := ih _ h hn.2
      exact ⟨h3, ⟨h3.le _ hn.1.1, hn.1.2⟩, h4⟩
  | _ => intro s h _; exact ⟨⟨h, fun _ h => h⟩, trivial⟩

theorem rounds_keeps (fuel : Nat) : ∀ (d : List Nat) (n : Nd) (s : St), Calm F s → n.Jobs F s.x.recs →
    Lives F s (rounds fuel d n s).2 ∧ (rounds fuel d n s).1.Jobs F (rounds fuel d n s).2.x.recs := by
  induction fuel with
  | zero => intro d n s h hn; exact visit_keeps d n s h hn
  | succ fuel ih =>
    intro d n s h hn
    have h1 := visit_keeps d n s h hn
    simp only [rounds]
    split
    · have h2 := ih [] _ _ h1.1.calm h1.2
      exact ⟨h1.1.trans h2.1, h2.2⟩
    · exact h1

theorem down_keeps (n : Nd) : ∀ s : St, Fine F s → n.Jobs F s.x.recs → Keeps F s (down n s) := by
  induction n with
  | seq a b iha ihb =>
    intro s h hn
    have h1 := iha s h hn.1
    exact h1.trans (ihb _ h1.fine (hn.2.mono h1.le))
  | el k ih => intro s h hn; exact ih s h hn
  | comp _ _ k ih => intro s h hn; exact ih s h hn
  | slot _ k ih => intro s h hn; exact ih s h hn
  | job j ts _ =>
    intro s h hn
    simp only [down]
    split
    · have h1 := h.keeps.emit (.called j.h j.l) (by simp)
      exact h1.trans (run_frame false j.fn hn.1.2 (.lit 0) _ h1.fine)
    · exact h.keeps
  | _ => intro s h _; exact h.keeps

theorem downRoots_keeps (n : Nd) : ∀ s : St, Fine F s → n.Jobs F s.x.recs → Keeps F s (downRoots n s) := by
  induction n with
  | seq a b iha ihb =>
    intro s h hn
    have h1 := iha s h hn.1
    exact h1.trans (ihb _ h1.fine (hn.2.mono h1.le))
  | tree l c ret k _ => intro s h hn; exact down_keeps k s h hn
  | el k _ => intro s h hn; exact down_keeps (.el k) s h hn
  | comp a b k _ => intro s h hn; exact down_keeps (.comp a b k) s h hn
  | slot l k _ => intro s h hn; exact down_keeps (.slot l k) s h hn
  | job j ts _ => intro s h hn; exact down_keeps (.job j ts) s h hn
  | _ => intro s h _; exact h.keeps

theorem trees_jobs {rs : List Rec} {n : Nd} (h : n.Jobs F rs) : n.trees.Jobs F rs := by
  induction n with
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | el k ih => exact ih h
  | comp _ _ k ih => exact ih h
  | slot _ k ih => exact ih h
  | tree _ _ _ k _ => exact h
  | job j ts ih => exact ih h.2
  | _ => trivial

theorem leftRoots_jobs {rs : List Rec} {n : Nd} (h : n.Jobs F rs) : (leftRoots n).Jobs F rs := by
  induction n with
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | tree _ _ _ k _ => exact trees_jobs (n := k) h
  | el k _ => exact trees_jobs (n := .el k) h
  | comp a b k _ => exact trees_jobs (n := .comp a b k) h
  | slot l k _ => exact trees_jobs (n := .slot l k) h
  | job j ts _ => exact trees_jobs (n := .job j ts) h
  | _ => trivial

/-- A page whose callbacks have contexts that are ok. -/
structure PageOk (F : Frame) (g : Page) : Prop where
  calm : Calm F g.s
  jobs : g.ts.Jobs F g.s.x.recs

/-- Events keep that. `unmount` calls callbacks where no component context is current, which has to be ok for it. -/
theorem step_frame (fuel : Nat) {g : Page} (h : PageOk F g) (ev : Event) (hev : ev = .unmount → F.ok g.s.x.recs none) :
    PageOk F (step fuel g ev) ∧ F.Le g.s.x.recs (step fuel g ev).s.x.recs := by
  cases ev with
  | flush =>
    have h1 := rounds_keeps fuel g.pend g.ts { g.s with x := { g.s.x with cur := none } } ⟨h.calm.log, h.calm.cbs⟩ h.jobs
    exact ⟨⟨h1.1.calm, h1.2⟩, h1.1.le⟩
  | write i n =>
    simp only [step]
    split
    · exact ⟨⟨⟨h.calm.log, h.calm.cbs⟩, h.jobs⟩, fun _ h => h⟩
    · exact ⟨⟨⟨h.calm.log, h.calm.cbs⟩, h.jobs⟩, fun _ h => h⟩
  | unmount =>
    have h1 := downRoots_keeps g.ts { g.s with x := { g.s.x with cur := none }, out := .nil, own := .nil }
      ⟨hev rfl, h.calm.log, trivial, h.calm.cbs, trivial⟩ h.jobs
    exact ⟨⟨⟨h1.fine.log, h1.fine.cbs⟩, (leftRoots_jobs h.jobs).mono h1.le, h1.fine.out⟩, h1.le⟩

theorem play_frame (fuel : Nat) (evs : List Event) : ∀ {g : Page}, PageOk F g →
    ((∀ ev ∈ evs, ev ≠ .unmount) ∨ F.ok g.s.x.recs none) →
    PageOk F (play fuel g evs) ∧ F.Le g.s.x.recs (play fuel g evs).s.x.recs := by
  induction evs with
  | nil => intro g h _; exact ⟨h, fun _ h => h⟩
  | cons ev evs ih =>
    intro g h hev
    have h1 := step_frame fuel h ev fun he => hev.elim (fun hn => absurd he (hn ev (List.mem_cons_self ..))) id
    have h2 := ih h1.1 (hev.imp (fun hn e he => hn e (List.mem_cons_of_mem _ he)) (h1.2 none))
    exact ⟨h2.1, fun d hd => h2.2 d (h1.2 d hd)⟩

theorem pageOf_frame {c : Code} (hc : c.Fits F) (p : Ex) {s : St} (h : F.ok s.x.recs s.x.cur) :
    PageOk F (pageOf c p s) ∧ F.Le s.x.recs (pageOf c p s).s.x.recs := by
  have h1 := run_frame false c hc p s.alone ⟨h, by simp [Logs, St.alone], trivial, trivial, trivial⟩
  exact ⟨⟨⟨h1.fine.log, h1.fine.cbs⟩, h1.fine.out, h1.fine.own⟩, h1.le⟩

/-! ## The frames -/

/-- Every context that exists is ok. -/
def anyFrame : Frame where
  ok rs d := WF rs ∧ ∀ c, d = some c → c < rs.length
  key _ := True
  tree := True
  seen _ _ _ := True
  wf h := h
  touch _ h := ⟨wf_setMap h.1 _ _, by rw [setMap_length]; exact h.2⟩
  put _ _ h := ⟨wf_setMap h.1 _ _, by rw [setMap_length]; exact h.2⟩
  inst h := ⟨wf_append h.1 _ h.2, by simp⟩
  root g _ h hd := ⟨wf_append h.1 _ (by rcases hd with rfl | rfl; · simp
                                        · exact h.2), by simp⟩
  app r hr h := ⟨wf_append h.1 _ hr, fun c hc => by have := h.2 c hc; simp; omega⟩
  look _ _ := trivial
  out _ _ := trivial

theorem any_fits (c : Code) : c.Fits anyFrame := by
  induction c with
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | comp a b _ iha ihb => exact ⟨iha, ihb⟩
  | wrap a b iha ihb => exact ⟨iha, ihb⟩
  | api _ _ _ _ _ _ ih => exact ⟨ih, .inr trivial⟩
  | render _ _ _ _ _ ih => exact ⟨ih, trivial⟩
  | reg _ _ _ ih => exact ih
  | el _ ih => exact ih
  | elem _ _ _ ih => exact ih
  | dyn _ _ _ _ ih => exact ih
  | _ => trivial

/-- Code runs in and leaves states that a program can reach, and the component context that was current is current again. -/
theorem run_good (srv : Bool) (c : Code) (p : Ex) (s : St) (h : Good s.x) :
    Good (run srv c p s.alone).2.x ∧ (run srv c p s.alone).2.x.cur = s.x.cur := by
  have h1 := run_frame (F := anyFrame) srv c (any_fits c) p s.alone
    ⟨⟨h.wf, h.lt⟩, fun _ _ _ _ _ => trivial, trivial, trivial, trivial⟩
  exact ⟨⟨h1.fine.ok.1, h1.fine.ok.2⟩, h1.cur⟩

/-- An entry stays visible in every context where it was, when a map that has it is set somewhere. -/
theorem cget_setMap {rs : List Rec} (hw : WF rs) {c : Nat} {m : CMap Val Val} {k v : Val} (hm : cget k m = some v) :
    ∀ (n d : Nat), d ≤ n → d < rs.length → cget k (mapOf rs d) = some v → cget k (mapOf (setMap rs c m) d) = some v := by
  intro n
  induction n with
  | zero =>
    intro d hd hl h
    by_cases hdc : c = d
    · subst hdc; rw [mapOf_setMap hl]; exact hm
    · rw [mapOf_congr hw d fun i hi => by rw [setMap_get, ite_eq_right (by omega)]]; exact h
  | succ n ih =>
    intro d hd hl h
    by_cases hdc : c = d
    · subst hdc; rw [mapOf_setMap hl]; exact hm
    · have h1 := List.getElem?_eq_getElem hl
      have h2 : (setMap rs c m)[d]? = some rs[d] := by rw [setMap_get, ite_eq_right hdc]; exact h1
      rw [mapOf_eq hw h1] at h
      rw [mapOf_eq (wf_setMap hw c m) h2]
      cases hmap : rs[d].map with
      | some m' => rw [hmap] at h; exact h
      | none =>
        rw [hmap] at h
        cases hp : rs[d].parent with
        | none => rw [hp] at h; exact h
        | some p =>
          rw [hp] at h
          have := hw d _ h1 p hp
          exact ih p (by omega) (by omega) h

/-- What `hasContext` and `getContext` give when the key `k` has the value `v`. -/
def sees (k v : Val) (k' : Lit) (h g : Out) : Prop := svz k'.val k = true → h = .val (.bool true) ∧ g = .val v

/-- The contexts that see the key `k` with the value `v`. Code of the frame does not set `k`. -/
def keyFrame (k v : Val) : Frame where
  ok rs d := WF rs ∧ ∃ c, d = some c ∧ c < rs.length ∧ cget (canon k) (mapOf rs c) = some v
  key k' := svz k' k = false
  tree := False
  seen := sees k v
  wf h := ⟨h.1, by obtain ⟨-, c, rfl, hc, -⟩ := h; intro d hd; cases hd; exact hc⟩
  touch := by
    rintro rs c d ⟨hw, _, h1, h2, h3⟩ ⟨-, e, rfl, h4, h5⟩
    cases h1
    exact ⟨wf_setMap hw _ _, e, rfl, by rw [setMap_length]; exact h4, cget_setMap hw h3 e e (Nat.le_refl _) h4 h5⟩
  put := by
    rintro rs c d k' v' hk ⟨hw, _, h1, h2, h3⟩ ⟨-, e, rfl, h4, h5⟩
    cases h1
    refine ⟨wf_setMap hw _ _, e, rfl, by rw [setMap_length]; exact h4, cget_setMap hw ?_ e e (Nat.le_refl _) h4 h5⟩
    have : canon k' ≠ canon k := by
      intro he
      have := (svz_iff k' k).mpr he
      rw [hk] at this
      cases this
    rw [SvelteRender.Comp.cget_cset, ite_eq_right this]
    exact h3
  inst := by
    rintro rs d ⟨hw, e, rfl, h4, h5⟩
    have hw' : WF (rs ++ [⟨none, some e, none⟩]) := wf_append hw _ (by intro p hp; cases hp; exact h4)
    refine ⟨hw', rs.length, rfl, by simp, ?_⟩
    rw [mapOf_eq hw' (r := ⟨none, some e, none⟩) (by simp)]
    simp only [mapOf_append hw h4]
    exact h5
  root _ h := h.elim
  app := by
    rintro rs d r hr ⟨hw, e, rfl, h4, h5⟩
    exact ⟨wf_append hw _ hr, e, rfl, by simp; omega, by rw [mapOf_append hw h4]; exact h5⟩
  look := by
    rintro rs c k' ⟨-, _, h1, h2, h3⟩ hk
    cases h1
    rw [(svz_iff k'.val k).mp hk, h3]
    exact ⟨rfl, rfl⟩
  out := by
    rintro rs k' ⟨-, c, h, -⟩
    cases h

/-- The contexts other than `n`, while [[Contexts]] of `n` is `m`. -/
def mapFrame (n : Nat) (m : CMap Val Val) : Frame where
  ok rs d := (WF rs ∧ ∀ c, d = some c → c < rs.length) ∧ (rs[n]?.bind fun r => r.map) = some m ∧ d ≠ some n
  key _ := True
  tree := True
  seen _ _ _ := True
  wf h := h.1
  touch h1 h := ⟨⟨wf_setMap h.1.1 _ _, by rw [setMap_length]; exact h.1.2⟩,
    by rw [setMap_get, ite_eq_right fun he => h1.2.2 (by rw [he])]; exact h.2.1, h.2.2⟩
  put _ h1 h := ⟨⟨wf_setMap h.1.1 _ _, by rw [setMap_length]; exact h.1.2⟩,
    by rw [setMap_get, ite_eq_right fun he => h1.2.2 (by rw [he])]; exact h.2.1, h.2.2⟩
  inst := by
    rintro rs d ⟨⟨hw, h1⟩, h2, h3⟩
    have hn : n < rs.length := by
      cases hr : rs[n]? with
      | none => rw [hr] at h2; cases h2
      | some r => exact (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨⟨wf_append hw _ h1, by simp⟩, by rw [List.getElem?_append_left hn]; exact h2,
      fun h => by cases h; exact Nat.lt_irrefl _ hn⟩
  root := by
    rintro rs d d' g - ⟨⟨hw, h1⟩, h2, h3⟩ hd
    have hn : n < rs.length := by
      cases hr : rs[n]? with
      | none => rw [hr] at h2; cases h2
      | some r => exact (List.getElem?_eq_some_iff.mp hr).1
    refine ⟨⟨wf_append hw _ ?_, by simp⟩, by rw [List.getElem?_append_left hn]; exact h2,
      fun h => by cases h; exact Nat.lt_irrefl _ hn⟩
    rcases hd with rfl | rfl
    · simp
    · exact h1
  app := by
    rintro rs d r hr ⟨⟨hw, h1⟩, h2, h3⟩
    have hn : n < rs.length := by
      cases hr : rs[n]? with
      | none => rw [hr] at h2; cases h2
      | some r => exact (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨⟨wf_append hw _ hr, fun c hc => by have := h1 c hc; simp; omega⟩,
      by rw [List.getElem?_append_left hn]; exact h2, h3⟩
  look _ _ := trivial
  out _ _ := trivial

theorem map_fits (n : Nat) (m : CMap Val Val) (c : Code) : c.Fits (mapFrame n m) := by
  induction c with
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | comp a b _ iha ihb => exact ⟨iha, ihb⟩
  | wrap a b iha ihb => exact ⟨iha, ihb⟩
  | api _ _ _ _ _ _ ih => exact ⟨ih, .inr trivial⟩
  | render _ _ _ _ _ ih => exact ⟨ih, trivial⟩
  | reg _ _ _ ih => exact ih
  | el _ ih => exact ih
  | elem _ _ _ ih => exact ih
  | dyn _ _ _ _ ih => exact ih
  | _ => trivial

/-- The page after `mount` or `hydrate`, from what the component has left. -/
theorem mounted_page {F : Frame} (l : Nat) (s : St) {r : Res} (h : Logs F r.2.log)
    (hr : ∀ v l' k h g, Ev.ret l v = .got l' k h g → F.seen k h g) (hj : r.2.out.Jobs F r.2.x.recs ∧ r.2.own.Jobs F r.2.x.recs) :
    PageOk F (Page.ofRes (mounted l s.alone r)) :=
  ⟨⟨h.snoc _ (hr _), trivial⟩, ⟨trivial, hj⟩, trivial⟩

theorem rendered_ctx (l : Nat) (s : St) (r : Res) :
    (rendered l s r).2.x = (calls (.seq r.2.cbs r.2.own) (closeT l s r.2)).2.x := by
  simp only [rendered]
  split <;> rfl

/-! ## Context set by a wrapper -/

/-- The contexts of the entries that are visible at the key `k` (sec-getcontextmap). -/
theorem sees_view {x : Ctx} (h : Good x) {k v : Val} {m : CMap Val Val} (hv : view x = some m)
    (hm : cget (canon k) m = some v) : (keyFrame k v).ok x.recs x.cur := by
  rcases Option.eq_none_or_eq_some x.cur with hc | ⟨c, hc⟩
  · simp [view, hc] at hv
  · have : mapOf x.recs c = m := by simpa [view, hc] using hv
    exact ⟨h.wf, c, hc, h.lt c hc, by rw [this]; exact hm⟩

/-- All results that a log has for the key `k`. -/
def AllSee (k v : Val) (log : List Ev) : Prop := ∀ l k' h g, Ev.got l k' h g ∈ log → sees k v k' h g

/-- **Context set by a wrapper before the call is visible to the component and to its descendants**
    (component.function.wrapper). The wrapper does anything (`w`), then sets the key `k` to `v`, and calls `c`; `t`
    is the state in which it calls `c`, and the execution of the wrapper is that of `c` in `t`. `c` is any
    component that does not itself set the key and creates no trees that do not inherit (`Fits`). Then every
    call of `hasContext` and `getContext` with the key gives true and `v`: by `c` and by the instances and
    trees below it, during the call on the client and on the server, and on the client also later, in effects and
    in what they mount. The wrapper can be called with `mount`, `hydrate` or `render` (`s` is then the state
    of the root context) or by a component element of any instance. -/
theorem wrapper_context (srv : Bool) (w c : Code) (k v : Lit) (p : Ex) (s : St) (h : Good s.x) (hs : s.x.cur ≠ none)
    (hc : c.Fits (keyFrame k.val v.val)) :
    (∃ e, (run srv w p s.alone).1 = some e) ∨
    ∃ t : St, run srv (.wrap (.seq w (.set k v)) c) p s.alone = run srv c p t ∧ Good t.x ∧
      AllSee k.val v.val (content srv c p t).2.1 ∧
      ∀ fuel evs, (∀ ev ∈ evs, ev ≠ .unmount) → AllSee k.val v.val (life fuel c p t evs).log := by
  rcases hw : run srv w p s.alone with ⟨_ | e, t⟩
  · right
    have h1 := run_good srv w p s h
    rw [hw] at h1
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (h1.2 ▸ hs : t.x.cur ≠ none)
    have h2 := view_set h1.1 (m := mapOf t.x.recs d) (by simp only [view]; rw [hd]; rfl) k.val v.val
    have h3 := sees_view (k := k.val) (v := v.val) h2.1 h2.2 (by rw [SvelteRender.Comp.cget_cset, ite_eq_left rfl])
    refine ⟨{ t with x := (t.x.set k.val v.val).1 }, by simp [run, hw, Res.andThen], h2.1, ?_, ?_⟩
    · exact (run_frame srv c hc p (St.alone { t with x := (t.x.set k.val v.val).1 })
        ⟨h3, by simp [Logs, St.alone], trivial, trivial, trivial⟩).fine.log
    · intro fuel evs hev
      exact (play_frame fuel evs (pageOf_frame hc p h3).1 (.inl hev)).1.calm.log
  · exact .inl ⟨e, rfl⟩

/-- The whole log of `mount` or `hydrate` of a wrapper that first sets the key, called from any state `s`, with or
    without the `context` option: all results for the key, also those in the code of the wrapper after the
    call of `setContext`, and after every sequence of flushes and changes of state (component.function.wrapper). -/
theorem wrapper_context_life (fuel l : Nat) (f : Fn) (hf : f ≠ .unmount) (w c : Code) (k v : Lit) (e p : Ex)
    (opt : Option (List (Lit × Lit))) (s : St) (h : Good s.x) (hw : w.Fits (keyFrame k.val v.val))
    (hc : c.Fits (keyFrame k.val v.val)) (evs : List Event) (hev : ∀ ev ∈ evs, ev ≠ .unmount) :
    AllSee k.val v.val (life fuel (.api l f false (.wrap (.seq (.set k v) w) c) e opt) p s evs).log := by
  rw [life_api fuel l f hf]
  have hg : Good (openT s.alone s.x.cur opt).x := good_enter h _ h.lt _
  have hv := view_enter h s.x.cur h.lt (opt.map entries)
  have h2 := view_set hg hv k.val v.val
  have h3 := sees_view (k := k.val) (v := v.val) h2.1 h2.2 (by rw [SvelteRender.Comp.cget_cset, ite_eq_left rfl])
  have h4 := run_frame (F := keyFrame k.val v.val) false (.wrap w c) ⟨hw, hc⟩ (.lit ((e.subst p).eval s.vars))
    { openT s.alone s.x.cur opt with x := ((openT s.alone s.x.cur opt).x.set k.val v.val).1 }
    ⟨h3, by simp [Logs, openT, St.alone], trivial, trivial, trivial⟩
  have h5 : run false (.wrap (.seq (.set k v) w) c) (.lit ((e.subst p).eval s.vars)) (openT s.alone s.x.cur opt) =
      run false (.wrap w c) (.lit ((e.subst p).eval s.vars))
        { openT s.alone s.x.cur opt with x := ((openT s.alone s.x.cur opt).x.set k.val v.val).1 } := rfl
  rw [h5]
  exact (play_frame fuel evs (mounted_page l s h4.fine.log (by simp) ⟨h4.fine.out, h4.fine.own⟩) (.inl hev)).1.calm.log

/-! ## The Map that is given -/

/-- **`setContext` called by component instances of the tree does not modify the given Map** (context.mount-option).
    A call of `mount` or `hydrate` for a compiled component with the option, in any state: the root context
    (the record with the number `s.x.recs.length`) has the entries of the given Map when the component is
    called, and after the call and after any events, `unmount` included, it still has exactly these, in the
    same order, whatever the instances, their wrappers, effects and nested trees set.
    The same holds for `render`, until it returns or throws and with its `onDestroy` callbacks. -/
theorem given_map_unchanged (script body : Code) (exp : Option Ex) (e p : Ex) (es : List (Lit × Lit)) (s : St)
    (h : Good s.x) :
    ((openT s.alone s.x.cur (some es)).x.recs[s.x.recs.length]?.bind (·.map) = some (mapSets (entries es) []) ∧
      ∀ l f, f ≠ .unmount → ∀ fuel evs,
        (play fuel (pageOf (.api l f false (.comp script body exp) e (some es)) p s) evs).s.x.recs[s.x.recs.length]?.bind (·.map) =
          some (mapSets (entries es) [])) ∧
    ∀ l, (run true (.render l false (.comp script body exp) e (some es)) p s.alone).2.x.recs[s.x.recs.length]?.bind (·.map) =
      some (mapSets (entries es) []) := by
  -- the state in which the script of the root instance starts, and what follows
  have key : ∀ srv q d, (∀ j, d = some j → j < s.x.recs.length) →
      let F := mapFrame s.x.recs.length (mapSets (entries es) [])
      let r := run srv (.comp script body exp) q (openT s.alone d (some es))
      (r.2.out.Jobs F r.2.x.recs ∧ r.2.cbs.Jobs F r.2.x.recs ∧ r.2.own = .nil) ∧
        ∀ j, F.ok (openT s.alone d (some es)).x.recs j → F.ok r.2.x.recs j := by
    intro srv q d hd F r
    have hg : Good (openT s.alone d (some es)).x := good_enter h d hd _
    have hl : (openT s.alone d (some es)).x.recs.length = s.x.recs.length + 1 := by simp [openT, enter, St.alone]
    have hm : (openT s.alone d (some es)).x.recs[s.x.recs.length]?.bind (·.map) = some (mapSets (entries es) []) := by
      simp [openT, enter, St.alone]
    have hi := good_enter hg _ hg.lt none
    have h1 : Fine F (openI (openT s.alone d (some es))) := by
      refine ⟨⟨⟨hi.wf, hi.lt⟩, ?_, ?_⟩, fun _ _ _ _ _ => trivial, trivial, trivial, trivial⟩
      · simp only [openI, enter]
        rw [List.getElem?_append_left (by omega)]
        exact hm
      · simp only [openI, enter, hl]
        simp
    have h2 := (run_frame srv script (map_fits _ _ _) q _ h1).andThen (run_frame srv body (map_fits _ _ _) q)
    exact ⟨⟨⟨trivial, h2.fine.out, h2.fine.own⟩, ⟨h2.fine.cbs, h2.fine.own⟩, rfl⟩,
      fun j hj => h2.le j (F.app _ (fun p hp => hg.lt p hp) hj)⟩
  have hok : ∀ d d', (∀ j, d = some j → j < s.x.recs.length) → (∀ j, d' = some j → j < s.x.recs.length) →
      (mapFrame s.x.recs.length (mapSets (entries es) [])).ok (openT s.alone d (some es)).x.recs d' := by
    intro d d' hd hd'
    refine ⟨⟨(good_enter h d hd _).wf, fun c hc => ?_⟩, by simp [openT, enter, St.alone], fun hn => ?_⟩
    · have := hd' c hc
      simp [openT, enter, St.alone]; omega
    · exact Nat.lt_irrefl _ (hd' _ hn)
  refine ⟨⟨by simp [openT, enter, St.alone], fun l f hf fuel evs => ?_⟩, fun l => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := key false (.lit ((e.subst p).eval s.vars)) s.x.cur h.lt
    have hp : pageOf (.api l f false (.comp script body exp) e (some es)) p s = Page.ofRes (mounted l s.alone
        (run false (.comp script body exp) (.lit ((e.subst p).eval s.vars)) (openT s.alone s.x.cur (some es)))) := by
      cases f <;> first | rfl | exact absurd rfl hf
    rw [hp]
    have h5 := h4 none (hok _ none h.lt (by simp))
    refine ((play_frame fuel evs (F := mapFrame s.x.recs.length (mapSets (entries es) []))
      (mounted_page l s (fun _ _ _ _ _ => trivial) (by simp) ⟨h1, by rw [h3]; trivial⟩) (.inr h5)).2 none h5).2.1
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := key true (.lit ((e.subst p).eval s.vars)) none (by simp)
    have h5 := h4 s.x.cur (hok none s.x.cur (by simp) h.lt)
    have h0 : run true (.render l false (.comp script body exp) e (some es)) p s.alone = rendered l s.alone
        (run true (.comp script body exp) (.lit ((e.subst p).eval s.vars)) (openT s.alone none (some es))) := by
      have : ∀ r : Res, r.attempt l false = r := fun r => by rcases r with ⟨_ | _, _⟩ <;> rfl
      simp only [run, ite_true]
      exact this _
    rw [h0]
    have h6 := calls_keeps (F := mapFrame s.x.recs.length (mapSets (entries es) []))
      (.seq (run true (.comp script body exp) (.lit ((e.subst p).eval s.vars)) (openT s.alone none (some es))).2.cbs
        (run true (.comp script body exp) (.lit ((e.subst p).eval s.vars)) (openT s.alone none (some es))).2.own)
      (closeT l s.alone (run true (.comp script body exp) (.lit ((e.subst p).eval s.vars)) (openT s.alone none (some es))).2)
      ⟨h5, fun _ _ _ _ _ => trivial, trivial, trivial, ⟨trivial, h1, by rw [h3]; trivial⟩⟩
    have h7 := (h6.le _ h5).2.1
    rw [rendered_ctx]
    exact h7

end SvelteSSR.Pkg15Components11
