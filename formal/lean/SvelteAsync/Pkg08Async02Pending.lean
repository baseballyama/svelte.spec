/-
  Annex D.9 (SvelteAsync), work package 08-async-02: `$effect.pending()` is the number of pending
  evaluations whose nearest boundary is that of the reader (async.effect-pending.count), and content
  outside every boundary belongs to the root boundary (async.effect-pending.root).
-/
import SvelteAsync.Pkg08Async02Reach

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## The nearest boundary of a position of the template -/

/-- The elements (`none`) and boundaries (`some B`) that are open after the tokens `ts`, innermost
  first, when those of `stk` are open before them (sec-svelte-boundary, sec-addpendingwork
  step 2). -/
def openAt : List (Option Nat) → List (Tok V) → List (Option Nat)
  | stk, [] => stk
  | stk, .tag _ :: ts => openAt stk ts
  | stk, .aexp _ :: ts => openAt stk ts
  | stk, .openE _ :: ts => openAt (none :: stk) ts
  | stk, .closeE :: ts => openAt stk.tail ts
  | stk, .openB B :: ts => openAt (some B :: stk) ts
  | stk, .closeB :: ts => openAt stk.tail ts

/-- The nearest `svelte:boundary` around a position, whether or not it has a `pending` snippet; the
  root boundary `0` if no boundary encloses the position (sec-addpendingwork step 2). -/
def nearest : List (Option Nat) → Nat
  | [] => 0
  | some B :: _ => B
  | none :: stk => nearest stk

/-- The frames of `App.TmplOK` give the nearest boundaries of `openAt`. -/
def Frames : List (Nat × Nat) → List (Option Nat) → Prop
  | [], [] => True
  | f :: fs, o :: os => f.2 = nearest (o :: os) ∧ Frames fs os
  | _, _ => False

theorem frames_cur : ∀ {fs : List (Nat × Nat)} {os : List (Option Nat)}, Frames fs os → curB fs = nearest os
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => h.1
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem frames_tl : ∀ {fs : List (Nat × Nat)} {os : List (Option Nat)}, Frames fs os → Frames fs.tail os.tail
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem frames_cons {f : Nat × Nat} {o : Option Nat} {fs : List (Nat × Nat)} {os : List (Option Nat)}
    (h : f.2 = nearest (o :: os)) (hF : Frames fs os) : Frames (f :: fs) (o :: os) := ⟨h, hF⟩

theorem nb_frames (A : App V) (j : Nat) (post : List (Tok V)) : ∀ (pre : List (Tok V)) (fs : List (Nat × Nat))
    (os : List (Option Nat)), Frames fs os → A.TmplOK fs (pre ++ .aexp j :: post) →
    j < A.nA ∧ A.nb j = nearest (openAt os pre)
  | [], _, _, hF, h => ⟨h.1, h.2.2.1.trans (frames_cur hF)⟩
  | .tag _ :: ts, fs, os, hF, h => nb_frames A j post ts fs os hF h.2
  | .aexp _ :: ts, fs, os, hF, h => nb_frames A j post ts fs os hF h.2.2.2
  | .openE _ :: ts, _, _, hF, h => nb_frames A j post ts _ _ (frames_cons (frames_cur hF) hF) h
  | .closeE :: ts, _, _, hF, h => nb_frames A j post ts _ _ (frames_tl hF) h
  | .openB _ :: ts, _, _, hF, h => nb_frames A j post ts _ _ (frames_cons rfl hF) h.2.2.2
  | .closeB :: ts, _, _, hF, h => nb_frames A j post ts _ _ (frames_tl hF) h

/-- **The boundary of an await expression is the nearest one around it in the template**
  (async.effect-pending.count, sec-addpendingwork step 2): for an await expression at any position
  of the template, `nb` is the innermost `svelte:boundary` open there, whether or not it has a
  `pending` snippet, and the root boundary if there is none. -/
theorem nb_nearest {A : App V} (hA : A.WF) {pre post : List (Tok V)} {j : Nat} (h : A.tmpl = pre ++ .aexp j :: post) :
    j < A.nA ∧ A.nb j = nearest (openAt [] pre) :=
  nb_frames A j post pre [] [] trivial (h ▸ hA.tmpl)

variable [DecidableEq V] [Inhabited V]

/-! ## The count -/

/-- The pending evaluations of boundary `B`: the started pending runs of the open batches and of the
  content that does not show yet, and the pending evaluations with the current value of an async
  value (marked `true`), each with its request (async.effect-pending.count,
  sec-createasyncexpression). -/
def pendEvals (A : App V) (s : PSt V) (B : Nat) : List (Rid × V × Bool) :=
  ((runsOf s.st).filter (pendR A B)).map (fun r => (r.rid, r.req, false)) ++
    (s.cur.filter (unsettledIn A B)).map (fun c => (c.1, c.2.1, true))

theorem runsOf_nodup {A : App V} {st : St V} (h : Base A st) (I : AInv st) : ((runsOf st).map (·.rid)).Nodup := by
  unfold runsOf
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, nodup_rid h.hnd, ?_⟩
  · apply nodup_flatten_of
    · intro l hl
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
      exact nodup_rid (h.nd b hb)
    · rw [List.pairwise_map]
      exact pairwise_bs h I
  · intro a ha b hb he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hl
    have h1 := (I.bat b hb' x hx).1
    have h2 := (I.hel y hy).1
    rw [he] at h1; omega

/-- **`$effect.pending()` is the number of pending evaluations** (async.effect-pending.count). For
  every order of the inputs, in every reachable state and for every boundary `B`, the value of
  `$effect.pending()` in the content of `B` (`effectPending`, the counter that AddPendingWork
  increments and that a settlement or a withdrawal decrements) is the number of elements of
  `pendEvals A s B`, a list without repetition that contains exactly the evaluations of async
  expressions and script steps whose nearest boundary is `B` and that
  * have started and are pending, in an open batch or in content that does not show yet, or
  * were started with the current value of a pending async value and are pending;
  an open batch has not been committed. The count is `0` exactly when there is none. -/
theorem effect_pending_count {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) (B : Nat) :
    effectPending A s B = (pendEvals A s B).length ∧ (pendEvals A s B).Nodup ∧
    (∀ r q cu, (r, q, cu) ∈ pendEvals A s B ↔ A.nb r.expr = B ∧
      ((cu = false ∧ ∃ x, ((∃ b ∈ s.st.bs, x ∈ b.runs) ∨ x ∈ s.st.held) ∧ x.rid = r ∧ x.req = q ∧
          x.blk = false ∧ x.out = none) ∨
        (cu = true ∧ (r, q, false) ∈ s.cur))) ∧
    (∀ b ∈ s.st.bs, ∀ i ∈ b.ids, ¬ Conn.Cmtd s.st i) ∧
    (effectPending A s B = 0 ↔ pendEvals A s B = []) := by
  have I := preach_inv hA h
  have hcount : effectPending A s B = (pendEvals A s B).length := by
    have := I.count B
    simp only [gap] at this
    unfold effectPending pendEvals
    rw [List.length_append, List.length_map, List.length_map, Int.natCast_add]
    show net A B s.core.led = cnt A B (runsOf s.core.st) + ucnt A B s.cur
    omega
  refine ⟨hcount, ?_, ?_, ?_, ?_⟩
  · unfold pendEvals
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (((runsOf s.st).filter (pendR A B)).map (·.rid)).Nodup :=
        List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) (runsOf_nodup I.post.base I.post.ids)
      have h2 : ((runsOf s.st).filter (pendR A B)).map (·.rid) =
          (((runsOf s.st).filter (pendR A B)).map (fun r => (r.rid, r.req, false))).map Prod.fst := by
        rw [List.map_map]; rfl
      rw [h2] at h1
      exact List.Pairwise.of_map _ (fun a b hab he => hab (by rw [he])) h1
    · have h1 : ((s.cur.filter (unsettledIn A B)).map (fun c => c.1)).Nodup :=
        List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) I.curNd
      have h2 : (s.cur.filter (unsettledIn A B)).map (fun c => c.1) =
          ((s.cur.filter (unsettledIn A B)).map (fun c => (c.1, c.2.1, true))).map Prod.fst := by
        rw [List.map_map]; rfl
      rw [h2] at h1
      exact List.Pairwise.of_map _ (fun a b hab he => hab (by rw [he])) h1
    · intro a ha b hb he
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
      simp at he
  · intro r q cu
    simp only [pendEvals, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro (⟨x, ⟨hx, hp⟩, rfl, rfl, rfl⟩ | ⟨c, ⟨hc, hu⟩, rfl, rfl, rfl⟩)
      · simp only [pendR, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none,
          decide_eq_true_eq] at hp
        exact ⟨hp.2, .inl ⟨rfl, x, cur_iff.2 hx, rfl, rfl, hp.1.1, hp.1.2⟩⟩
      · simp only [unsettledIn, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hu
        refine ⟨hu.2, .inr ⟨rfl, ?_⟩⟩
        rw [← hu.1]; exact hc
    · rintro ⟨hn, ⟨rfl, x, hx, rfl, rfl, hb, ho⟩ | ⟨rfl, hc⟩⟩
      · exact .inl ⟨x, ⟨cur_iff.1 hx, by simp [pendR, hb, ho, hn]⟩, rfl, rfl, rfl⟩
      · exact .inr ⟨_, ⟨hc, by simp [unsettledIn, hn]⟩, rfl, rfl, rfl⟩
  · rintro b hb i hi ⟨ids, hc, hii⟩
    exact (I.post.si.cmt ids hc i hii).2 b hb hi
  · rw [hcount]
    constructor
    · intro h0
      exact List.eq_nil_of_length_eq_zero (by omega)
    · intro h0
      rw [h0]; rfl

/-- The value of `$effect.pending()` read at the position of the template that follows the tokens
  `pre` (sec-effect-pending: the count of the nearest boundary of the reader). -/
def readPending (A : App V) (s : PSt V) (pre : List (Tok V)) : Int := effectPending A s (nearest (openAt [] pre))

/-- No boundary is open after the tokens `pre`: the position is inside no `svelte:boundary`
  (async.effect-pending.root). -/
def outside (pre : List (Tok V)) : Bool := (openAt [] pre).all (·.isNone)

theorem nearest_outside : ∀ {os : List (Option Nat)}, os.all (·.isNone) = true → nearest os = 0
  | [], _ => rfl
  | none :: os, h => nearest_outside (os := os) (by simpa using h)
  | some _ :: _, h => by simp at h

/-- **Content outside every boundary belongs to the root boundary** (async.effect-pending.root).
  `$effect.pending()` read at a position `pre` inside no `svelte:boundary` counts every pending
  evaluation of every await expression `j` at a position `pre'` inside no boundary: its nearest
  boundary is the root boundary `0`, and the value read is the number of the pending evaluations of
  the root boundary, those of `j` among them, while no evaluation of an await expression whose
  nearest boundary is another one is counted. -/
theorem effect_pending_root {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {pre : List (Tok V)} (hr : outside pre = true) :
    readPending A s pre = (pendEvals A s 0).length ∧
    (∀ pre' j post, A.tmpl = pre' ++ .aexp j :: post → outside pre' = true →
      A.nb j = 0 ∧ ∀ x, ((∃ b ∈ s.st.bs, x ∈ b.runs) ∨ x ∈ s.st.held) → x.rid.expr = j → x.blk = false →
        x.out = none → (x.rid, x.req, false) ∈ pendEvals A s 0 ∧ 0 < readPending A s pre) ∧
    (∀ pre' j post, A.tmpl = pre' ++ .aexp j :: post → nearest (openAt [] pre') ≠ 0 →
      ∀ e ∈ pendEvals A s 0, e.1.expr ≠ j) := by
  obtain ⟨h1, _, h3, _, _⟩ := effect_pending_count hA h 0
  have hread : readPending A s pre = (pendEvals A s 0).length := by
    unfold readPending
    rw [nearest_outside hr]; exact h1
  refine ⟨hread, fun pre' j post ht ho => ?_, fun pre' j post ht hn e he hej => ?_⟩
  · have hnb : A.nb j = 0 := (nb_nearest hA ht).2.trans (nearest_outside ho)
    refine ⟨hnb, fun x hx hxj hb hout => ?_⟩
    have hm : (x.rid, x.req, false) ∈ pendEvals A s 0 :=
      (h3 _ _ _).2 ⟨by rw [hxj]; exact hnb, .inl ⟨rfl, x, hx, rfl, rfl, hb, hout⟩⟩
    refine ⟨hm, ?_⟩
    rw [hread]
    have := List.length_pos_of_mem hm
    omega
  · have := ((h3 e.1 e.2.1 e.2.2).1 he).1
    rw [hej, (nb_nearest hA ht).2] at this
    exact hn this

end SvelteAsync.Full.Pkg08Async02
