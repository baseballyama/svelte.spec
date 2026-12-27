/-
  Annex D.7 (SvelteSSR), work package 00-front-15: how the text that the renderer writes belongs to the nodes of the
  specification (ssr.output.markers). `Meets m r res w'` says that the end `r` of a step of the renderer that started in the
  state `m` is the result `res` with the state `w'`; the lemmas are about the ways in which `node` and `elemStep` put the text
  of a nested step into the buffers (`Tr`).
-/
import SvelteSSR.Pkg00Front15Render
import SvelteSSR.SsrExtMarkers

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel childSel)

set_option autoImplicit false

variable {V σ : Type}

/-! ## Text -/

theorem serL_append (xs ys : List N) : serL (xs ++ ys) = serL xs ++ serL ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [serL, ih, List.append_assoc]

theorem flatL_append (pl : Str → Str) (xs ys : List N) : flatL pl (xs ++ ys) = flatL pl xs ++ flatL pl ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatL, ih, List.append_assoc]

theorem serL_txt (s : Str) : serL (txt s) = escText s := by
  unfold txt; split
  · rename_i h; subst h; rfl
  · simp [serL, ser]

theorem serL_rawN (s : Str) : serL (rawN s) = s := by
  unfold rawN; split
  · rename_i h; subst h; rfl
  · simp [serL, ser]

theorem flatL_txt (pl : Str → Str) (s : Str) : flatL pl (txt s) = s := by
  unfold txt; split
  · rename_i h; subst h; rfl
  · simp [flatL, flat]

theorem rawText_txt (s : Str) : rawText (txt s) = s := by
  unfold txt; split
  · rename_i h; subst h; rfl
  · simp [rawText]

/-! ## Markers -/

theorem Marks.refl : ∀ xs : List N, Marks xs xs
  | [] => .nil
  | x :: xs => .same x (Marks.refl xs)

theorem Marks.append {a b c d : List N} (h : Marks a b) (h' : Marks c d) : Marks (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | extra d hd _ ih => exact .extra d hd ih
  | same x _ ih => exact .same x ih
  | elem ns n as ls hn hc _ _ ih => exact .elem ns n as ls hn hc ih

/-- The data `d` can be written in a comment. -/
class OkData (d : Str) : Prop where
  ok : commentOK d = true

/-- Every marker can be written in a comment (sec-hydration-markers). -/
class OkMarkers (M : Markers) : Prop where
  opening : ∀ b, commentOK (M.opening b) = true
  close : commentOK M.close = true
  sep : commentOK M.sep = true

instance {M : Markers} [h : OkMarkers M] (b : Branch) : OkData (M.opening b) := ⟨h.opening b⟩
instance {M : Markers} [h : OkMarkers M] : OkData M.close := ⟨h.close⟩
instance {M : Markers} [h : OkMarkers M] : OkData M.sep := ⟨h.sep⟩

theorem okMarkers {M : Markers} (h : M.Spec) : OkMarkers M := ⟨h.opening_ok, h.close_ok, h.sep_ok⟩

/-- The text `s` is that of `xs` with markers, or in a content that is text the text of `xs`. -/
def Adds (pl : Str → Str) (rc : Bool) (s : Str) (xs : List N) : Prop :=
  if rc then s = flatL pl xs else ∃ ys, Marks xs ys ∧ s = serL ys

theorem adds_nil (pl : Str → Str) (rc : Bool) : Adds pl rc [] [] := by
  cases rc
  · exact ⟨[], .nil, rfl⟩
  · rfl

theorem Adds.append {pl : Str → Str} {rc : Bool} {a b : Str} {xs ys : List N} (h : Adds pl rc a xs) (h' : Adds pl rc b ys) :
    Adds pl rc (a ++ b) (xs ++ ys) := by
  cases rc
  · obtain ⟨us, h1, rfl⟩ := h
    obtain ⟨vs, h2, rfl⟩ := h'
    exact ⟨us ++ vs, h1.append h2, (serL_append _ _).symm⟩
  · simp only [Adds, ite_true] at *
    rw [h, h', flatL_append]

theorem adds_txt (pl : Str → Str) (rc : Bool) (s : Str) : Adds pl rc (if rc then s else escText s) (txt s) := by
  cases rc
  · exact ⟨txt s, Marks.refl _, (serL_txt s).symm⟩
  · simp [Adds, flatL_txt]

/-! ## States -/

/-- The text of the title after a step. -/
def titleOf (old : Str) : Option Str → Str
  | none => old
  | some t => "<title>".toList ++ escText t ++ "</title>".toList

/-- What a step that ended normally with the output `o` did to the state of the renderer. -/
structure Good (pl : Str → Str) (m m' : Mem V σ) (o : Out) : Prop where
  sel : m'.sel = m.sel
  rc : m'.rc = m.rc
  out : ∃ s, Adds pl m.rc s o.nodes ∧ m'.out = m.out ++ s
  head : ∃ s, Adds pl false s o.heads ∧ m'.head = m.head ++ s
  title : m'.title = titleOf m.title o.title

theorem Good.refl (pl : Str → Str) (m : Mem V σ) : Good pl m m {} :=
  ⟨rfl, rfl, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, rfl⟩

theorem Good.trans {pl : Str → Str} {m m1 m2 : Mem V σ} {a b : Out} (h : Good pl m m1 a) (h' : Good pl m1 m2 b) :
    Good pl m m2 (a.app b) := by
  obtain ⟨s1, h1, e1⟩ := h.out
  obtain ⟨s2, h2, e2⟩ := h'.out
  obtain ⟨t1, k1, f1⟩ := h.head
  obtain ⟨t2, k2, f2⟩ := h'.head
  refine ⟨h'.sel.trans h.sel, h'.rc.trans h.rc, ⟨s1 ++ s2, h1.append (h.rc ▸ h2), by rw [e2, e1, List.append_assoc]⟩,
    ⟨t1 ++ t2, k1.append k2, by rw [f2, f1, List.append_assoc]⟩, ?_⟩
  rw [h'.title, h.title]
  simp only [Out.app]
  cases b.title <;> rfl

theorem good_emit {pl : Str → Str} {m : Mem V σ} {s : Str} {xs : List N} (h : Adds pl m.rc s xs) :
    Good pl m (m.emit s) { nodes := xs } :=
  ⟨rfl, rfl, ⟨s, h, rfl⟩, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, rfl⟩

theorem good_mark (pl : Str → Str) (m : Mem V σ) (d : Str) [hd : OkData d] : Good pl m (m.mark d) {} := by
  unfold Mem.mark
  split
  · exact Good.refl pl m
  · rename_i h
    refine good_emit ?_
    rw [Bool.not_eq_true] at h
    rw [h]
    exact ⟨[.comment d], .extra d hd.ok .nil, by simp [serL, ser]⟩

/-- A comment of the document is written like a marker, and is a node of the output. -/
theorem good_comment (pl : Str → Str) (m : Mem V σ) (d : Str) : Good pl m (m.mark d) { nodes := [.comment d] } := by
  unfold Mem.mark
  split
  · rename_i h
    exact ⟨rfl, rfl, ⟨[], by rw [h]; simp [Adds, flatL, flat], (List.append_nil _).symm⟩,
      ⟨[], adds_nil _ _, (List.append_nil _).symm⟩, rfl⟩
  · rename_i h
    refine good_emit ?_
    rw [Bool.not_eq_true] at h
    rw [h]
    exact ⟨[.comment d], Marks.refl _, by simp [serL, ser]⟩

theorem app_nil (a : Out) : a.app {} = a := by simp [Out.app]

theorem nil_app (a : Out) : Out.app {} a = a := by simp [Out.app]

theorem Good.markL {pl : Str → Str} {m m' : Mem V σ} {o : Out} {d : Str} [OkData d] (h : Good pl (m.mark d) m' o) : Good pl m m' o := by
  have := (good_mark pl m d).trans h
  rwa [nil_app] at this

theorem Good.markR {pl : Str → Str} {m m' : Mem V σ} {o : Out} (h : Good pl m m' o) (d : Str) [OkData d] : Good pl m (m'.mark d) o := by
  have := h.trans (good_mark pl m' d)
  rwa [app_nil] at this

theorem mark_w (m : Mem V σ) (d : Str) : (m.mark d).w = m.w := by unfold Mem.mark; split <;> rfl
theorem mark_sel (m : Mem V σ) (d : Str) : (m.mark d).sel = m.sel := by unfold Mem.mark; split <;> rfl
theorem mark_rc (m : Mem V σ) (d : Str) : (m.mark d).rc = m.rc := by unfold Mem.mark; split <;> rfl

/-! ## Results -/

/-- The end `r` of a step of the renderer that started in `m` is the result `res` with the state `w'`. -/
def Meets (pl : Str → Str) (m : Mem V σ) (r : Ret V σ) (res : Res V) (w' : World σ) : Prop :=
  r.2.w = w' ∧ match r.1, res with
    | none, .ok o => Good pl m r.2 o
    | some (.js v), .throw u => v = u
    | _, _ => False

/-- The renderer met its bound, or a situation that the document does not specify. -/
def Stuck (r : Ret V σ) : Prop := ∃ s, r.1 = some (.model s)

theorem Meets.ok {pl : Str → Str} {m : Mem V σ} {r : Ret V σ} {o : Out} {w' : World σ} (h : Meets pl m r (.ok o) w') :
    r = (none, r.2) ∧ r.2.w = w' ∧ Good pl m r.2 o := by
  obtain ⟨e, m'⟩ := r
  obtain ⟨h1, h2⟩ := h
  cases e with
  | none => exact ⟨rfl, h1, h2⟩
  | some e => exact absurd h2 (by cases e <;> exact id)

theorem Meets.throw {pl : Str → Str} {m : Mem V σ} {r : Ret V σ} {v : V} {w' : World σ} (h : Meets pl m r (.throw v) w') :
    r = (some (.js v), r.2) ∧ r.2.w = w' := by
  obtain ⟨e, m'⟩ := r
  obtain ⟨h1, h2⟩ := h
  cases e with
  | none => exact h2.elim
  | some e => cases e with
    | js u => exact ⟨by rw [show u = v from h2], h1⟩
    | model s => exact h2.elim

theorem meets_done {pl : Str → Str} {m m' : Mem V σ} {o : Out} (h : Good pl m m' o) : Meets pl m (done m') (.ok o) m'.w :=
  ⟨rfl, h⟩

theorem meets_throw (pl : Str → Str) (m m' : Mem V σ) (v : V) : Meets pl m (some (.js v), m') (.throw v) m'.w := ⟨rfl, rfl⟩

/-- `T` puts the end of a nested step that started in `m1` into a step that started in `m`: an error stays, and an output `o`
    becomes `f o`. -/
def Tr (pl : Str → Str) (m1 m : Mem V σ) (T : Ret V σ → Ret V σ) (f : Out → Out) : Prop :=
  (∀ e m', T (some e, m') = (some e, m')) ∧ ∀ m' o, Good pl m1 m' o → ∃ m2, T (none, m') = (none, m2) ∧ m2.w = m'.w ∧ Good pl m m2 (f o)

theorem Tr.stuck {pl : Str → Str} {m1 m : Mem V σ} {T : Ret V σ → Ret V σ} {f : Out → Out} (h : Tr pl m1 m T f) {r : Ret V σ}
    (hr : Stuck r) : Stuck (T r) := by
  obtain ⟨s, hs⟩ := hr
  obtain ⟨e, m'⟩ := r
  cases hs
  exact ⟨s, by rw [h.1]⟩

theorem Tr.meets {pl : Str → Str} {m1 m : Mem V σ} {T : Ret V σ → Ret V σ} {f : Out → Out} (h : Tr pl m1 m T f) {r : Ret V σ}
    {res : Res V} {w' : World σ} (hr : Meets pl m1 r res w') : Meets pl m (T r) (res.map f) w' := by
  cases res with
  | throw v =>
    obtain ⟨e, hw⟩ := hr.throw
    rw [e, h.1]
    exact ⟨hw, rfl⟩
  | ok o =>
    obtain ⟨e, hw, g⟩ := hr.ok
    obtain ⟨m2, h1, h2, h3⟩ := h.2 _ _ g
    rw [e, h1]
    exact ⟨h2.trans hw, h3⟩

theorem Res.map_id (r : Res V) : r.map id = r := by cases r <;> rfl

/-- The output of a step does not depend on the state of the program. -/
theorem Good.world {pl : Str → Str} {m m' : Mem V σ} {o : Out} {w : World σ} (h : Good pl { m with w := w } m' o) :
    Good pl m m' o := ⟨h.sel, h.rc, h.out, h.head, h.title⟩

theorem Tr.world {pl : Str → Str} {m1 m : Mem V σ} {w : World σ} {T : Ret V σ → Ret V σ} {f : Out → Out}
    (h : Tr pl m1 { m with w := w } T f) : Tr pl m1 m T f :=
  ⟨h.1, fun m' o g => let ⟨m2, a, b, c⟩ := h.2 m' o g; ⟨m2, a, b, c.world⟩⟩

theorem tr_id (pl : Str → Str) (m : Mem V σ) (w : World σ) : Tr pl { m with w := w } m id id :=
  Tr.world ⟨fun _ _ => rfl, fun _ _ g => ⟨_, rfl, rfl, g⟩⟩

theorem tr_block (pl : Str → Str) (m : Mem V σ) (w : World σ) (a b : Str) [OkData a] [OkData b] :
    Tr pl ({ m with w := w }.mark a) m (fun r => next r fun m => done (m.mark b)) id :=
  Tr.world ⟨fun _ _ => rfl, fun _ _ g => ⟨_, rfl, mark_w _ _, (g.markR b).markL⟩⟩

/-! ## Elements -/

theorem commentsIn_facts {ns : Ns} {n : Str} (h : commentsIn ns n = true) : voidIn ns n = false ∧ rawIn ns n = false := by
  simp only [commentsIn, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-- The text `s` as the content of an element in which the parser reads comments. -/
theorem adds_elem {pl : Str → Str} {rc : Bool} {k : Str} {ks : List N} (ns : Ns) (n : Str) (as : List (Str × Str))
    (hn : commentsIn ns n = true) (h : Adds pl rc k ks) :
    Adds pl rc (if rc then k else openTag n as ++ (guard ns n k ++ closeTag n)) [.element ns n as [] ks] := by
  obtain ⟨hv, hr⟩ := commentsIn_facts hn
  cases rc
  · obtain ⟨ys, h1, rfl⟩ := h
    exact ⟨[.element ns n as [] ys], .elem ns n as [] hn h1 .nil, by simp [serL, ser, hr, hv]⟩
  · simp only [Adds, ite_true] at *
    rw [h]
    simp [flatL, flat]

theorem element_emit (m : Mem V σ) (ns : Ns) (n : Str) (as : List (Str × Str)) (k : Str) :
    m.element ns n as k = m.emit (if m.rc then k else openTag n as ++ (if voidIn ns n then [] else k ++ closeTag n)) := by
  unfold Mem.element
  split
  · rfl
  · simp [Mem.emit, List.append_assoc]

/-- An element with the content `k`, which is that of `ks` without comments. -/
theorem good_exact {pl : Str → Str} {m : Mem V σ} {k : Str} {ks : List N} (ns : Ns) (n : Str) (as : List (Str × Str))
    (hr : rawIn ns n = false) (hv : voidIn ns n = false) (h : k = if m.rc then flatL pl ks else serL ks) :
    Good pl m (m.element ns n as (if m.rc then k else guard ns n k)) { nodes := [.element ns n as [] ks] } := by
  rw [element_emit]
  refine good_emit ?_
  revert h
  cases m.rc <;> intro h <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> subst h
  · exact ⟨[.element ns n as [] ks], Marks.refl _, by simp [serL, ser, hr, hv]⟩
  · simp [Adds, flatL, flat]

/-- An element with the content `k`, which stands for `ks`. -/
theorem good_element {pl : Str → Str} {m : Mem V σ} {k : Str} {ks : List N} (ns : Ns) (n : Str) (as : List (Str × Str))
    (hn : commentsIn ns n = true) (h : Adds pl m.rc k ks) :
    Good pl m (m.element ns n as (if m.rc then k else guard ns n k)) { nodes := [.element ns n as [] ks] } := by
  rw [element_emit]
  refine good_emit ?_
  have hv := (commentsIn_facts hn).1
  have := adds_elem ns n as hn h
  revert this
  cases m.rc <;> simp [hv]

theorem good_void {pl : Str → Str} {m : Mem V σ} (ns : Ns) (n : Str) (as : List (Str × Str)) (hv : voidIn ns n = true) :
    Good pl m (m.element ns n as []) { nodes := [.element ns n as [] []] } := by
  rw [element_emit]
  refine good_emit ?_
  cases m.rc
  · exact ⟨[.element ns n as [] []], Marks.refl _, by simp [serL, ser, hv]⟩
  · simp [Adds, flatL, flat]

theorem good_raw {pl : Str → Str} {m : Mem V σ} (ns : Ns) (n : Str) (as : List (Str × Str)) (ks : List N)
    (hr : rawIn ns n = true) (hv : voidIn ns n = false) (hrc : m.rc = false) :
    Good pl m (m.element ns n as (rawText ks)) { nodes := [.element ns n as [] ks] } := by
  rw [element_emit]
  refine good_emit ?_
  rw [hrc]
  exact ⟨[.element ns n as [] ks], Marks.refl _, by simp [serL, ser, hv, hr]⟩

/-- A content rendered into a buffer of its own, and written by `g`, with the output `f ks` for the nodes `ks`. -/
theorem tr_buffer {pl : Str → Str} {m : Mem V σ} {sel : Option (Sel V)} {rc : Bool} {g : Str → Mem V σ → Mem V σ}
    {f : List N → List N} (hw : ∀ k (m1 : Mem V σ), (g k m1).w = m1.w)
    (hg : ∀ k ks (m1 : Mem V σ), m1.rc = m.rc → Adds pl rc k ks → Good pl m1 (g k m1) { nodes := f ks }) :
    Tr pl { m with out := [], sel := sel, rc := rc } m
      (fun r => next r fun m' => done (g m'.out { m' with out := m.out, sel := m.sel, rc := m.rc })) (Out.on f) := by
  refine ⟨fun _ _ => rfl, fun m' o h => ⟨_, rfl, hw _ _, ?_⟩⟩
  obtain ⟨s, h1, h2⟩ := h.out
  have h2 : m'.out = s := h2
  have k := hg s o.nodes { m' with out := m.out, sel := m.sel, rc := m.rc } rfl h1
  rw [h2]
  obtain ⟨s1, k1, k2⟩ := k.out
  obtain ⟨s2, k3, k4⟩ := h.head
  obtain ⟨s3, k5, k6⟩ := k.head
  have k3' := k3.append k5
  refine ⟨k.sel, k.rc, ⟨s1, k1, k2⟩, ⟨s2 ++ s3, by simpa [Out.on] using k3', by rw [k6]; simp only []; rw [k4, List.append_assoc]⟩, ?_⟩
  rw [k.title]
  exact h.title

theorem tr_head (pl : Str → Str) (m : Mem V σ) (a b : Str) [ha : OkData a] [hb : OkData b] :
    Tr pl { m with out := [], head := [], sel := none, rc := false } m
      (fun r => next r fun m' => done { m' with
        out := m.out, sel := m.sel, rc := m.rc
        head := m.head ++ serL [.comment a] ++ m'.out ++ serL [.comment b] ++ m'.head }) Out.toHead := by
  refine ⟨fun _ _ => rfl, fun m' o h => ⟨_, rfl, rfl, ?_⟩⟩
  obtain ⟨s, ⟨ys, h1, rfl⟩, h2⟩ := h.out
  obtain ⟨t, ⟨zs, k1, rfl⟩, k2⟩ := h.head
  refine ⟨rfl, rfl, ⟨[], adds_nil _ _, (List.append_nil _).symm⟩,
    ⟨serL ((.comment a :: ys) ++ (.comment b :: zs)), ⟨_, (Marks.extra a ha.ok h1).append (.extra b hb.ok k1), rfl⟩, ?_⟩, h.title⟩
  have h2 : m'.out = serL ys := h2
  have k2 : m'.head = serL zs := k2
  simp only [h2, k2]
  simp [serL, serL_append, List.append_assoc]

/-! ## The order of a fragment -/

theorem hoist_eq : ∀ (ns hs os ts : List Nd), hoist hs os ts ns =
    (hs.reverse ++ ns.filter isHead) ++ (os.reverse ++ ns.filter (fun n => !isHead n && !isTitleNd n)) ++
      (ts.reverse ++ ns.filter isTitleNd)
  | [], hs, os, ts => by simp [hoist]
  | n :: ns, hs, os, ts => by
    cases n <;> (simp [hoist, hoist_eq ns]; rfl)

/-- The pass of the renderer over a fragment gives the server evaluation order. -/
theorem hoist_order (ns : List Nd) : hoist [] [] [] ns = order ns := by simp [hoist_eq, order]

/-! ## Contents that the start tag or the text of an element gives -/

theorem dropsLF_raw {ns : Ns} {n : Str} (h : rawIn ns n = true) : dropsLF ns n = false := by
  cases ns <;> simp [rawIn] at h
  simp only [isRaw, rawNames, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

theorem kids_void {ns : Ns} {name : String} {t : Start V} {ks : List Nd} :
    voidIn ns name.toList = true ↔ kidsOf ns name t ks = .void := by
  unfold kidsOf
  constructor
  · intro h; rw [ite_eq_left h]
  · intro h
    split at h
    · assumption
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h <;> cases h
          · split at h <;> cases h

theorem kids_nodes {ns : Ns} {name : String} {t : Start V} {ks : List Nd} (h : kidsOf ns name t ks = .nodes) :
    commentsIn ns name.toList = true := by
  have hr : rcdata ns name = (ns == .html && (name.toList == "title".toList || name.toList == "textarea".toList)) := by
    have e : ∀ s : String, (name.toList == s.toList) = (name == s) := fun s => by
      rw [Bool.eq_iff_iff]; simp [String.toList_inj]
    rw [e, e]; rfl
  unfold commentsIn
  rw [← hr]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  unfold kidsOf at h
  split at h
  · cases h
  · rename_i hv
    rw [Bool.not_eq_true] at hv
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hc
        rw [Bool.not_eq_true] at hc
        split at h
        · split at h
          · cases h
          · rename_i hr
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hr
            exact ⟨⟨hv, hr.1⟩, hc⟩
        · split at h
          · cases h
          · rename_i hr
            exact ⟨⟨hv, by simpa using hr⟩, hc⟩

theorem not_void {ns : Ns} {name : String} {t : Start V} {ks : List Nd} (h : kidsOf ns name t ks ≠ .void) :
    voidIn ns name.toList = false := by
  cases hv : voidIn ns name.toList
  · rfl
  · exact absurd (kids_void.mp hv) h

/-- An element whose content is the text `s` (`Kids.parts`, `Kids.plain`). -/
theorem good_text {pl : Str → Str} {m : Mem V σ} (ns : Ns) (n : Str) (as : List (Str × Str)) (s : Str)
    (hv : voidIn ns n = false) :
    Good pl m (m.element ns n as (m.shown ns n s)) { nodes := [.element ns n as [] (txt s)] } := by
  unfold Mem.shown
  cases hrc : m.rc
  · cases hr : rawIn ns n
    · have := good_exact (pl := pl) (m := m) (k := escText s) (ks := txt s) ns n as hr hv
        (by rw [hrc]; exact (serL_txt s).symm)
      simpa [hrc] using this
    · have := good_raw (pl := pl) ns n as (txt s) hr hv hrc
      rw [rawText_txt] at this
      simpa using this
  · simp only [Bool.true_or, ite_true]
    rw [element_emit, hrc]
    refine good_emit ?_
    simp [hrc, Adds, flatL, flat, flatL_txt]

/-- An element whose content is given by its start tag (`Kids.given`). -/
theorem good_given {m : Mem V σ} (pl : Str → Str) (ns : Ns) (name : String) (as : List (Str × Str)) (c : String × Bool)
    (hv : voidIn ns name.toList = false) :
    Good pl m (m.element ns name.toList as (if c.2 then m.shown ns name.toList (givenText name c)
        else if m.rc then (if (givenText name c).isEmpty then givenText name c else pl (givenText name c))
        else if rawIn ns name.toList then [] else guard ns name.toList (givenText name c)))
      { nodes := [.element ns name.toList as [] (givenN name c)] } := by
  unfold givenN
  generalize givenText name c = s
  cases hc : c.2
  · simp only [Bool.false_eq_true, ite_false]
    cases hrc : m.rc
    · cases hr : rawIn ns name.toList
      · have := good_exact (pl := pl) (m := m) (k := s) (ks := rawN s) ns name.toList as hr hv
          (by rw [hrc]; exact (serL_rawN s).symm)
        simpa [hrc] using this
      · have := good_raw (pl := pl) (m := m) ns name.toList as (rawN s) hr hv hrc
        have e : rawText (rawN s) = [] := by unfold rawN; split <;> rfl
        simpa [e] using this
    · rw [element_emit, hrc]
      refine good_emit ?_
      rw [hrc]
      cases s with
      | nil => simp [Adds, flatL, flat, rawN]
      | cons a s => simp [Adds, flatL, flat, rawN]
  · simp only [ite_true]
    exact good_text ns name.toList as s hv

theorem good_markup {pl : Str → Str} {m : Mem V σ} (s : Str) : Good pl m (m.markup pl s) { nodes := rawN s } := by
  unfold Mem.markup
  refine good_emit ?_
  cases s with
  | nil => simpa [rawN] using adds_nil pl m.rc
  | cons a s =>
    cases m.rc
    · exact ⟨rawN (a :: s), Marks.refl _, by simp [serL_rawN]⟩
    · simp [Adds, flatL, flat, rawN]

theorem wrapper_facts (g : Ns) (ds : Str) : commentsIn (wrapper g ds).1 (wrapper g ds).2.1 = true ∧
    dropsLF (wrapper g ds).1 (wrapper g ds).2.1 = false := by
  cases g
  · exact (by decide : commentsIn .html "svelte-css-wrapper".toList = true ∧ dropsLF .html "svelte-css-wrapper".toList = false)
  · exact (by decide : commentsIn .svg "g".toList = true ∧ dropsLF .svg "g".toList = false)
  · exact (by decide : commentsIn .mathml "svelte-css-wrapper".toList = true ∧
      dropsLF .mathml "svelte-css-wrapper".toList = false)

end SvelteSSR.Pkg00Front15
