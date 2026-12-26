/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: what the page shows after a flush.

  * `flush_shows`: from the mount of a component on, after every flush, its instance has exactly the nodes in `document.head`, the
    nodes in the target and the title elements that its template gives for the present values of the variables. So an update
    that instantiates a `svelte:head` element or a title element inserts all of its content, and one that destroys them leaves none.
  * `title_mount_clean`, `first_runs_pending`, `first_runs_new`: the order in which the effects of title elements first run, for every
    order in which a flush may traverse the effect trees, and without a hypothesis on what was there before the flush.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06Reqs

namespace SvelteRender.Pkg16SpecialElements06

/-! ## Instances of a template -/

/-- What instances may be instances of: a node, the nodes of a fragment that are not title elements, its title elements, the whole
    fragment, the `svelte:head` elements of a component, or the branches of a block. -/
inductive Goal where
  | node (n : Node)
  | nodes (ns : List Node)
  | titles (ns : List Node)
  | frag (ns : List Node)
  | heads (ns : List Node)
  | keys (body : Nat → List Node)

/-- The instances are those of the template, with the labels `lab` of their nodes. A block has the branches for the keys that its
    expression gave when its effect ran last, with the variables `F`. -/
inductive Fit (lab : Nat → Option String) (E : Env) : Goal → List Inst → Prop
  | el {l : String} {cs : List Node} {n e : Nat} {is : List Inst} (h1 : lab n = some l) (h2 : lab e = none)
      (h : Fit lab E (.nodes cs) is) : Fit lab E (.node (.el l cs)) [.mk (.el n e) is]
  | title (t : List Part) : Fit lab E (.node (.title t)) []
  | head (c : List Node) : Fit lab E (.node (.head c)) []
  | block {F : Env} {b : Nat} {sel : Rd (List Nat)} {body : Nat → List Node} {is : List Inst} (hF : Later F E) (h1 : lab b = none)
      (hk : is.map Inst.key = keysOf F sel) (h : Fit lab E (.keys body) is) :
      Fit lab E (.node (.block sel body)) [.mk (.block b sel body (selDeps F sel)) is]
  | comp {c : Nat} {body : List Node} {hs is : List Inst} (h1 : Fit lab E (.heads body) hs) (h2 : Fit lab E (.nodes body) is) :
      Fit lab E (.node (.comp body)) [.mk (.comp c) (hs ++ is)]
  | nil : Fit lab E (.nodes []) []
  | cons {n : Node} {ns : List Node} {as bs : List Inst} (h1 : Fit lab E (.node n) as) (h2 : Fit lab E (.nodes ns) bs) :
      Fit lab E (.nodes (n :: ns)) (as ++ bs)
  | tnil : Fit lab E (.titles []) []
  | tcons {t : List Part} {ns : List Node} {id : Nat} {r : Option Rec} {is : List Inst} (h : Fit lab E (.titles ns) is) :
      Fit lab E (.titles (.title t :: ns)) (.mk (.title id t r) [] :: is)
  | tskip {n : Node} {ns : List Node} {is : List Inst} (hn : ∀ t, n ≠ .title t) (h : Fit lab E (.titles ns) is) :
      Fit lab E (.titles (n :: ns)) is
  | frag {ns : List Node} {as bs : List Inst} (h1 : Fit lab E (.nodes ns) as) (h2 : Fit lab E (.titles ns) bs) :
      Fit lab E (.frag ns) (as ++ bs)
  | hnil : Fit lab E (.heads []) []
  | hcons {c ns : List Node} {a : Nat} {is rs : List Inst} (h1 : lab a = none) (h2 : Fit lab E (.frag c) is) (h : Fit lab E (.heads ns) rs) :
      Fit lab E (.heads (.head c :: ns)) (.mk (.seg a) is :: rs)
  | hskip {n : Node} {ns : List Node} {is : List Inst} (hn : ∀ c, n ≠ .head c) (h : Fit lab E (.heads ns) is) :
      Fit lab E (.heads (n :: ns)) is
  | knil {body : Nat → List Node} : Fit lab E (.keys body) []
  | kcons {body : Nat → List Node} {k : Nat} {is rs : List Inst} (h1 : Fit lab E (.frag (body k)) is) (h : Fit lab E (.keys body) rs) :
      Fit lab E (.keys body) (.mk (.branch k) is :: rs)

/-- What instances show: the labels of their nodes at their place and in `document.head`, and their title texts. -/
def shownOut (lab : Nat → Option String) (E : Env) (is : List Inst) : Out :=
  ⟨(domsL is).filterMap lab, (headNodes is).filterMap lab, (titlesL is).map fun x => titleText E.vals x.2.1⟩

theorem shown_append (lab : Nat → Option String) (E : Env) (as bs : List Inst) :
    shownOut lab E (as ++ bs) = (shownOut lab E as).add (shownOut lab E bs) := by
  simp [shownOut, Out.add, domsL_append, headNodes_append, titlesL_append]

/-- What the template gives for the present values. -/
def Goal.out (E : Env) (is : List Inst) : Goal → Out
  | .node n => outN E n
  | .nodes ns => outL E ns
  | .titles ns => { titles := ownTitles E.vals ns }
  | .frag ns => (outL E ns).add { titles := ownTitles E.vals ns }
  | .heads ns => outHeads E ns
  | .keys body => outKeys (fun k => (outL E (body k)).add { titles := ownTitles E.vals (body k) }) (is.map Inst.key)

/-- **Instances with no block effect to run show what the template gives now.** -/
theorem Fit.out {lab : Nat → Option String} {E : Env} {g : Goal} {is : List Inst} (h : Fit lab E g is) :
    staleL E is = 0 → shownOut lab E is = g.out E is := by
  induction h with
  | el h1 h2 _ ih =>
    intro hs
    have ih := ih (by simpa [staleL, stale, Kind.stale] using hs)
    simp only [Goal.out] at ih ⊢
    simp only [outN, ← ih]
    simp [shownOut, domsL, doms, headNodes, boxesL, boxes, Kind.box, segNodes, titlesL, titles, h1]
  | title | head | nil | tnil | hnil | knil => intro _; rfl
  | @block F b sel body is hF h1 hk _ ih =>
    intro hs
    simp only [staleL, stale, Kind.stale, Nat.add_zero] at hs
    have hd : dirtyD E (selDeps F sel) = false := by
      cases hd : dirtyD E (selDeps F sel) with
      | false => rfl
      | true => rw [hd] at hs; simp at hs
    have hv := (eval_congr (e := sel) (f := F.vals) (g := E.vals) fun x hx => ((hF x).2 (dirty_false hd x hx).symm).symm).1
    have ih := ih (by omega)
    have hk' : keysOf E sel = is.map Inst.key := by rw [hk]; unfold keysOf; rw [hv]
    simp only [Goal.out] at ih ⊢
    simp only [outN, hk', ← ih]
    simp [shownOut, domsL, doms, headNodes, boxesL, boxes, Kind.box, titlesL, titles, h1]
  | comp _ _ ih1 ih2 =>
    intro hs
    simp only [staleL, stale, Kind.stale, staleL_append] at hs
    have ih1 := ih1 (by omega)
    have ih2 := ih2 (by omega)
    simp only [Goal.out] at ih1 ih2 ⊢
    simp only [outN, ← ih1, ← ih2, ← shown_append]
    simp [shownOut, domsL, doms, headNodes, boxesL, boxes, Kind.box, titlesL, titles]
  | cons _ _ ih1 ih2 =>
    intro hs
    rw [staleL_append] at hs
    have ih1 := ih1 (by omega)
    have ih2 := ih2 (by omega)
    simp only [Goal.out] at ih1 ih2 ⊢
    rw [shown_append, ih1, ih2]; rfl
  | @tcons t ns id r is _ ih =>
    intro hs
    simp only [staleL, stale, Kind.stale] at hs
    have ih := ih (by omega)
    have e : ownTitles E.vals (.title t :: ns) = titleText E.vals t :: ownTitles E.vals ns := rfl
    simp only [Goal.out, shownOut, Out.mk.injEq] at ih ⊢
    refine ⟨by simpa [domsL, doms] using ih.1, by simpa [headNodes, boxesL, boxes, Kind.box] using ih.2.1, ?_⟩
    simp [titlesL, titles, ih.2.2, e]
  | @tskip n ns is hn _ ih =>
    intro hs
    have ih := ih hs
    have e : ownTitles E.vals (n :: ns) = ownTitles E.vals ns := by
      cases n <;> first | rfl | exact absurd rfl (hn _)
    simp only [Goal.out] at ih ⊢
    rw [ih, e]
  | frag _ _ ih1 ih2 =>
    intro hs
    rw [staleL_append] at hs
    have ih1 := ih1 (by omega)
    have ih2 := ih2 (by omega)
    simp only [Goal.out] at ih1 ih2 ⊢
    rw [shown_append, ih1, ih2]
  | @hcons c ns a is rs h1 _ _ ih1 ih2 =>
    intro hs
    simp only [staleL, stale, Kind.stale] at hs
    have ih1 := ih1 (by omega)
    have ih2 := ih2 (by omega)
    simp only [Goal.out] at ih1 ih2 ⊢
    simp only [outHeads, ← ih1, ← ih2]
    simp [shownOut, Out.add, domsL, doms, headNodes, boxesL, boxes, Kind.box, segNodes, titlesL, titles, h1]
  | @hskip n ns is hn _ ih =>
    intro hs
    have ih := ih hs
    have e : outHeads E (n :: ns) = outHeads E ns := by
      cases n <;> first | rfl | exact absurd rfl (hn _)
    simp only [Goal.out] at ih ⊢
    rw [ih, e]
  | kcons _ _ ih1 ih2 =>
    intro hs
    simp only [staleL, stale, Kind.stale] at hs
    have ih1 := ih1 (by omega)
    have ih2 := ih2 (by omega)
    simp only [Goal.out] at ih1 ih2 ⊢
    simp only [List.map_cons, Inst.key, outKeys, ← ih1, ← ih2]
    simp [shownOut, Out.add, domsL, doms, headNodes, boxesL, boxes, Kind.box, titlesL, titles]

/-- Other labels for other nodes, and later variables, change nothing. -/
theorem Fit.mono {lab lab' : Nat → Option String} {E E' : Env} (hE : Later E E') {g : Goal} {is : List Inst} (h : Fit lab E g is) :
    (∀ n ∈ idsL is, lab' n = lab n) → Fit lab' E' g is := by
  induction h with
  | el h1 h2 _ ih =>
    intro hl
    simp only [idsL, ids, Kind.ids, List.append_nil] at hl
    exact .el (by rw [hl _ (by simp)]; exact h1) (by rw [hl _ (by simp)]; exact h2) (ih fun n hn => hl n (by simp [hn]))
  | title t => exact fun _ => .title t
  | head c => exact fun _ => .head c
  | block hF h1 hk _ ih =>
    intro hl
    simp only [idsL, ids, Kind.ids, List.append_nil] at hl
    exact .block (hF.trans hE) (by rw [hl _ (by simp)]; exact h1) hk (ih fun n hn => hl n (by simp [hn]))
  | comp _ _ ih1 ih2 =>
    intro hl
    simp only [idsL, ids, Kind.ids, List.append_nil, idsL_append] at hl
    exact .comp (ih1 fun n hn => hl n (by simp [hn])) (ih2 fun n hn => hl n (by simp [hn]))
  | nil => exact fun _ => .nil
  | cons _ _ ih1 ih2 =>
    intro hl
    rw [idsL_append] at hl
    exact .cons (ih1 fun n hn => hl n (by simp [hn])) (ih2 fun n hn => hl n (by simp [hn]))
  | tnil => exact fun _ => .tnil
  | tcons _ ih => intro hl; exact .tcons (ih fun n hn => hl n (by simp [idsL, hn]))
  | tskip hn _ ih => exact fun hl => .tskip hn (ih hl)
  | frag _ _ ih1 ih2 =>
    intro hl
    rw [idsL_append] at hl
    exact .frag (ih1 fun n hn => hl n (by simp [hn])) (ih2 fun n hn => hl n (by simp [hn]))
  | hnil => exact fun _ => .hnil
  | hcons h1 _ _ ih1 ih2 =>
    intro hl
    simp only [idsL, ids, Kind.ids] at hl
    exact .hcons (by rw [hl _ (by simp)]; exact h1) (ih1 fun n hn => hl n (by simp [hn])) (ih2 fun n hn => hl n (by simp [hn]))
  | hskip hn _ ih => exact fun hl => .hskip hn (ih hl)
  | knil => exact fun _ => .knil
  | kcons _ _ ih1 ih2 =>
    intro hl
    simp only [idsL, ids, Kind.ids] at hl
    exact .kcons (ih1 fun n hn => hl n (by simp [hn])) (ih2 fun n hn => hl n (by simp [hn]))

/-- The records of the runs of title elements play no part. -/
theorem Fit.mark {lab : Nat → Option String} {E : Env} (G : Env) {g : Goal} {is : List Inst} (h : Fit lab E g is) :
    Fit lab E g (markL G is) := by
  have app : ∀ as bs : List Inst, markL G (as ++ bs) = markL G as ++ markL G bs := by
    intro as bs; induction as with
    | nil => rfl
    | cons a as ih => simp [markL, ih]
  induction h with
  | el h1 h2 _ ih => exact .el h1 h2 ih
  | title t => exact .title t
  | head c => exact .head c
  | block hF h1 hk _ ih => exact .block hF h1 (by rw [(markL_eq G _).2.2.2.2.2.1]; exact hk) ih
  | comp _ _ ih1 ih2 => simp only [markL, markN, app]; exact .comp ih1 ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => rw [app]; exact .cons ih1 ih2
  | tnil => exact .tnil
  | tcons _ ih => exact .tcons ih
  | tskip hn _ ih => exact .tskip hn ih
  | frag _ _ ih1 ih2 => rw [app]; exact .frag ih1 ih2
  | hnil => exact .hnil
  | hcons h1 _ _ ih1 ih2 => exact .hcons h1 ih1 ih2
  | hskip hn _ ih => exact .hskip hn ih
  | knil => exact .knil
  | kcons _ _ ih1 ih2 => exact .kcons ih1 ih2

/-! ## Instantiation -/

/-- An instantiation makes instances of the template with new nodes, and leaves the labels of the others. -/
structure Made (E : Env) (g : Goal) (D : Dom) (r : List Inst × Dom) : Prop where
  next : D.next ≤ r.2.next
  lab : ∀ n, n < D.next → r.2.lab n = D.lab n
  lt : ∀ n ∈ idsL r.1, n < r.2.next
  fit : Fit r.2.lab E g r.1

/-- One instantiation after another. -/
theorem Made.seq {E : Env} {g1 g2 g : Goal} {D : Dom} {r s : List Inst × Dom} (h1 : Made E g1 D r) (h2 : Made E g2 r.2 s)
    (hg : ∀ {lab : Nat → Option String}, Fit lab E g1 r.1 → Fit lab E g2 s.1 → Fit lab E g (r.1 ++ s.1)) :
    Made E g D (r.1 ++ s.1, s.2) where
  next := Nat.le_trans h1.next h2.next
  lab n hn := (h2.lab n (Nat.lt_of_lt_of_le hn h1.next)).trans (h1.lab n hn)
  lt n hn := by
    rw [idsL_append, List.mem_append] at hn
    exact hn.elim (fun h => Nat.lt_of_lt_of_le (h1.lt n h) h2.next) (h2.lt n)
  fit := hg (h1.fit.mono (Later.refl E) fun n hn => h2.lab n (h1.lt n hn)) h2.fit

theorem mkTitles_made (E : Env) : ∀ (ns : List Node) (D : Dom), Made E (.titles ns) D (mkTitles ns D)
  | [], _ => ⟨Nat.le_refl _, fun _ _ => rfl, by simp [mkTitles, idsL], .tnil⟩
  | n :: ns, D => by
    have other : (∀ t, n ≠ .title t) → Made E (.titles (n :: ns)) D (mkTitles (n :: ns) D) := by
      intro hn
      have e : mkTitles (n :: ns) D = mkTitles ns D := by cases n <;> first | rfl | exact absurd rfl (hn _)
      have h := mkTitles_made E ns D
      rw [e]; exact ⟨h.next, h.lab, h.lt, .tskip hn h.fit⟩
    cases n with
    | title t =>
      have h := mkTitles_made E ns { D with next := D.next + 1 }
      have hn : D.next + 1 ≤ _ := h.next
      refine ⟨Nat.le_trans (Nat.le_succ _) hn, fun n hl => h.lab n (Nat.lt_succ_of_lt hl), fun n hl => ?_, .tcons h.fit⟩
      simp only [mkTitles, idsL, ids, Kind.ids, List.append_nil, List.singleton_append, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hn
      · exact h.lt n hl
    | _ => exact other (fun t => nofun)

theorem frag_made {E : Env} {f : Dom → List Inst × Dom} {ns : List Node} {D : Dom} (h : Made E (.nodes ns) D (f D)) :
    Made E (.frag ns) D (frag f ns D) := h.seq (mkTitles_made E ns _) .frag

theorem mkKeys_made {E : Env} {f : Nat → Dom → List Inst × Dom} {body : Nat → List Node}
    (hf : ∀ k D, Made E (.frag (body k)) D (f k D)) : ∀ (ks : List Nat) (D : Dom),
      Made E (.keys body) D (mkKeys f ks D) ∧ (mkKeys f ks D).1.map Inst.key = ks
  | [], _ => ⟨⟨Nat.le_refl _, fun _ _ => rfl, by simp [mkKeys, idsL], .knil⟩, rfl⟩
  | k :: ks, D => by
    have h1 := hf k D
    have h2 := mkKeys_made hf ks (f k D).2
    have h3 : Made E (.keys body) D ([.mk (.branch k) (f k D).1], (f k D).2) :=
      ⟨h1.next, h1.lab, fun n hn => h1.lt n (by simpa [idsL, ids, Kind.ids] using hn), .kcons h1.fit .knil⟩
    refine ⟨h3.seq h2.1 fun a b => ?_, by simp [mkKeys, h2.2, Inst.key]⟩
    cases a with | kcons a _ => exact .kcons a b

mutual
theorem mkN_made (E : Env) : ∀ (n : Node) (a : Nat) (D : Dom), Made E (.node n) D (mkN E a n D)
  | .el l cs, a, D => by
    have h := mkL_made E cs (D.next + 1) (D.insertEl a l)
    have hn : D.next + 2 ≤ _ := h.next
    refine ⟨Nat.le_trans (Nat.le_add_right _ 2) hn, fun n hl => ?_, fun n hl => ?_, .el ?_ ?_ h.fit⟩
    · have := h.lab n (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ 2))
      simp only [mkN]
      rw [this]; simp only [Dom.insertEl]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [mkN, idsL, ids, Kind.ids, List.append_nil, List.cons_append, List.nil_append, List.mem_cons] at hl ⊢
      rcases hl with rfl | rfl | hl
      · omega
      · omega
      · exact h.lt n hl
    · simp only [mkN]; rw [h.lab _ (Nat.lt_add_of_pos_right (by decide))]; simp [Dom.insertEl]
    · simp only [mkN]; rw [h.lab _ (Nat.lt_succ_self _)]; simp [Dom.insertEl]
  | .title t, _, _ => ⟨Nat.le_refl _, fun _ _ => rfl, by simp [mkN, idsL], .title t⟩
  | .head c, _, _ => ⟨Nat.le_refl _, fun _ _ => rfl, by simp [mkN, idsL], .head c⟩
  | .block sel body, a, D => by
    have h := mkKeys_made (E := E) (f := fun k => frag (mkL E D.next (body k)) (body k)) (body := body)
      (fun k D' => frag_made (mkL_made E (body k) D.next D')) (keysOf E sel) (D.insertNew a none)
    have hn : D.next + 1 ≤ _ := h.1.next
    refine ⟨Nat.le_trans (Nat.le_succ _) hn, fun n hl => ?_, fun n hl => ?_, .block (Later.refl E) ?_ h.2 h.1.fit⟩
    · have := h.1.lab n (Nat.lt_succ_of_lt hl)
      simp only [mkN]
      rw [this]; simp only [Dom.insertNew]; rw [ite_eq_right (by omega)]
    · simp only [mkN, idsL, ids, Kind.ids, List.append_nil, List.singleton_append, List.mem_cons] at hl ⊢
      rcases hl with rfl | hl
      · exact hn
      · exact h.1.lt n hl
    · simp only [mkN]; rw [h.1.lab _ (Nat.lt_succ_self _)]; simp [Dom.insertNew]
  | .comp body, a, D => by
    have h1 := mkHeads_made E body { D with next := D.next + 1 }
    have h2 := mkL_made E body a (mkHeads E body { D with next := D.next + 1 }).2
    have n1 : D.next + 1 ≤ _ := h1.next
    have n2 := h2.next
    refine ⟨by simp only [mkN]; omega, fun n hl => ?_, fun n hl => ?_,
      .comp (h1.fit.mono (Later.refl E) fun n hn => h2.lab n (h1.lt n hn)) h2.fit⟩
    · simp only [mkN]; rw [h2.lab n (by omega)]; exact h1.lab n (Nat.lt_succ_of_lt hl)
    · simp only [mkN, idsL, ids, Kind.ids, List.append_nil, List.singleton_append, List.mem_cons, idsL_append, List.mem_append] at hl ⊢
      rcases hl with rfl | hl | hl
      · omega
      · have := h1.lt n hl; omega
      · exact h2.lt n hl
theorem mkL_made (E : Env) : ∀ (ns : List Node) (a : Nat) (D : Dom), Made E (.nodes ns) D (mkL E a ns D)
  | [], _, _ => ⟨Nat.le_refl _, fun _ _ => rfl, by simp [mkL, idsL], .nil⟩
  | n :: ns, a, D => (mkN_made E n a D).seq (mkL_made E ns a _) .cons
theorem mkHeads_made (E : Env) : ∀ (ns : List Node) (D : Dom), Made E (.heads ns) D (mkHeads E ns D)
  | [], _ => ⟨Nat.le_refl _, fun _ _ => rfl, by simp [mkHeads, idsL], .hnil⟩
  | .head c :: ns, D => by
    have h := frag_made (ns := c) (mkL_made E c D.next (D.append 0 .seg none))
    have hn : D.next + 1 ≤ _ := h.next
    have h1 : Made E (.heads [.head c]) D
        ([.mk (.seg D.next) (frag (mkL E D.next c) c (D.append 0 .seg none)).1], (frag (mkL E D.next c) c (D.append 0 .seg none)).2) := by
      refine ⟨Nat.le_trans (Nat.le_succ _) hn, fun n hl => ?_, fun n hl => ?_, .hcons ?_ h.fit .hnil⟩
      · rw [h.lab n (Nat.lt_succ_of_lt hl)]; simp only [Dom.append]; rw [ite_eq_right (by omega)]
      · simp only [idsL, ids, Kind.ids, List.append_nil, List.singleton_append, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hn
        · exact h.lt n hl
      · rw [h.lab _ (Nat.lt_succ_self _)]; simp [Dom.append]
    refine h1.seq (mkHeads_made E ns _) fun a b => ?_
    cases a with
    | hcons a1 a2 _ => exact .hcons a1 a2 b
    | hskip hn _ => exact absurd rfl (hn c)
  | .el _ _ :: ns, D => skip nofun (mkHeads_made E ns D)
  | .title _ :: ns, D => skip nofun (mkHeads_made E ns D)
  | .block _ _ :: ns, D => skip nofun (mkHeads_made E ns D)
  | .comp _ :: ns, D => skip nofun (mkHeads_made E ns D)
where
  /-- A node that is not a `svelte:head` element. -/
  skip {E : Env} {n : Node} {ns : List Node} {D : Dom} {r : List Inst × Dom} (hn : ∀ c, n ≠ .head c) (h : Made E (.heads ns) D r) :
      Made E (.heads (n :: ns)) D r := ⟨h.next, h.lab, h.lt, .hskip hn h.fit⟩
end

/-! ## A run of a block effect -/

/-- The branches of a block that has been instantiated, one by one. -/
theorem fit_keys {lab : Nat → Option String} {E : Env} {g : Goal} {cs : List Inst} (h : Fit lab E g cs) {body : Nat → List Node}
    (hg : g = .keys body) : ∀ c ∈ cs, ∃ is, c = .mk (.branch c.key) is ∧ Fit lab E (.frag (body c.key)) is := by
  induction h with
  | knil => exact fun c hc => nomatch hc
  | kcons h1 _ _ ih =>
    cases hg
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, rfl, h1⟩
    · exact ih rfl c hc
  | _ => cases hg

theorem place_made (E : Env) (b : Nat) (body : Nat → List Node) {cs : List Inst} {L : Nat} : ∀ (ks : List Nat) (D : Dom),
    L ≤ D.next → (∀ n ∈ idsL cs, n < L) → Fit D.lab E (.keys body) cs →
      Made E (.keys body) D (place E b body cs ks D) ∧ (place E b body cs ks D).1.map Inst.key = ks
  | [], _, _, _, _ => ⟨⟨Nat.le_refl _, fun _ _ => rfl, by simp [place, idsL], .knil⟩, rfl⟩
  | k :: ks, D, hL, hlt, hf => by
    unfold place
    cases hc : cs.find? (fun c => c.key = k) with
    | some c =>
      have hm := List.mem_of_find?_eq_some hc
      have hk : c.key = k := by simpa using List.find?_some hc
      obtain ⟨is, e, hi⟩ := fit_keys hf rfl c hm
      rw [hk] at e hi
      have h1 : Made E (.keys body) D ([c], D.insert b (doms c)) :=
        ⟨Nat.le_refl _, fun _ _ => rfl, fun n hn => Nat.lt_of_lt_of_le (hlt n (mem_idsL hm (by simpa [idsL] using hn))) hL,
          by rw [e]; exact .kcons hi .knil⟩
      have h2 := place_made E b body ks (D.insert b (doms c)) hL hlt hf
      refine ⟨h1.seq h2.1 fun x y => ?_, by simp [h2.2, hk]⟩
      show Fit _ E _ (c :: (place E b body cs ks (D.insert b (doms c))).1)
      generalize (place E b body cs ks (D.insert b (doms c))).1 = P at y ⊢
      rw [e]; rw [e] at x
      cases x with | kcons x _ => exact .kcons x y
    | none =>
      have h0 : Made E (.frag (body k)) D (mkFrag E b (body k) D) := frag_made (mkL_made E (body k) b D)
      have h1 : Made E (.keys body) D ([.mk (.branch k) (mkFrag E b (body k) D).1], (mkFrag E b (body k) D).2) :=
        ⟨h0.next, h0.lab, fun n hn => h0.lt n (by simpa [idsL, ids, Kind.ids] using hn), .kcons h0.fit .knil⟩
      have h2 := place_made E b body ks (mkFrag E b (body k) D).2 (Nat.le_trans hL h0.next) hlt
        (hf.mono (Later.refl E) fun n hn => h0.lab n (Nat.lt_of_lt_of_le (hlt n hn) hL))
      refine ⟨h1.seq h2.1 fun x y => ?_, by simp [h2.2, Inst.key]⟩
      cases x with | kcons x _ => exact .kcons x y

/-- A replacement in two lists is in one of them. -/
theorem Repl.split {x x' : Inst} : ∀ {as bs T : List Inst}, Repl x x' (as ++ bs) T →
    (∃ as', T = as' ++ bs ∧ Repl x x' as as') ∨ ∃ bs', T = as ++ bs' ∧ Repl x x' bs bs'
  | [], _, T, h => .inr ⟨T, rfl, h⟩
  | a :: as, bs, _, h => by
    cases h with
    | here => exact .inl ⟨x' :: as, rfl, .here as⟩
    | down k _ h => exact .inl ⟨_ :: as, rfl, .down k as h⟩
    | there _ h =>
      rcases Repl.split h with ⟨as', rfl, g⟩ | ⟨bs', rfl, g⟩
      · exact .inl ⟨a :: as', rfl, .there a g⟩
      · exact .inr ⟨bs', rfl, g⟩

/-- A run of a block effect in instances of a template leaves instances of the template. -/
theorem Fit.block_run {E : Env} {D : Dom} {b : Nat} {sel : Rd (List Nat)} {body : Nat → List Node} {deps : List (Nat × Nat)} {cs : List Inst}
    {g : Goal} {T : List Inst} (h : Fit D.lab E g T) : (∀ n ∈ idsL T, n < D.next) → ∀ {T' : List Inst},
      Repl (.mk (.block b sel body deps) cs) (.mk (.block b sel body (selDeps E sel)) (runBlock E b sel body cs D).1) T T' →
      Fit (runBlock E b sel body cs D).2.lab E g T' := by
  -- the run itself
  have run : Fit D.lab E (.keys body) cs → (∀ n ∈ idsL cs, n < D.next) →
      Made E (.keys body) D (runBlock E b sel body cs D) ∧ (runBlock E b sel body cs D).1.map Inst.key = keysOf E sel := by
    intro hf hlt
    obtain ⟨h1, h2⟩ := place_made E b body (keysOf E sel) (D.remove (domsL cs ++ headNodes (deadOf cs (keysOf E sel)))) (Nat.le_refl D.next) hlt hf
    exact ⟨⟨h1.next, h1.lab, h1.lt, h1.fit⟩, h2⟩
  -- it leaves the labels of all nodes that were there
  by_cases hgood : (∀ n, n < D.next → (runBlock E b sel body cs D).2.lab n = D.lab n)
  · induction h with
    | el h1 h2 _ ih =>
      intro hlt T' hR
      simp only [idsL, ids, Kind.ids, List.append_nil] at hlt
      cases hR with
      | down _ _ hR =>
        exact .el (by rw [hgood _ (hlt _ (by simp))]; exact h1) (by rw [hgood _ (hlt _ (by simp))]; exact h2)
          (ih (fun n hn => hlt n (by simp [hn])) hR)
      | there _ hR => cases hR
    | title | head | nil | tnil | hnil | knil => intro _ _ hR; cases hR
    | block hF h1 hk hc ih =>
      intro hlt T' hR
      simp only [idsL, ids, Kind.ids, List.append_nil] at hlt
      have hb := hgood _ (hlt _ (List.mem_append.2 (.inl (.head _))))
      cases hR with
      | here =>
        obtain ⟨m, k⟩ := run hc fun n hn => hlt n (by simp [hn])
        exact .block (Later.refl E) (by rw [hb]; exact h1) k m.fit
      | down _ _ hR => exact .block hF (by rw [hb]; exact h1) (by rw [hR.key_eq rfl]; exact hk) (ih (fun n hn => hlt n (by simp [hn])) hR)
      | there _ hR => cases hR
    | comp h1 h2 ih1 ih2 =>
      intro hlt T' hR
      simp only [idsL, ids, Kind.ids, List.append_nil, idsL_append] at hlt
      cases hR with
      | down _ _ hR =>
        rcases hR.split with ⟨as', rfl, hS⟩ | ⟨bs', rfl, hS⟩
        · exact .comp (ih1 (fun n hn => hlt n (by simp [hn])) hS) (h2.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn])))
        · exact .comp (h1.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn]))) (ih2 (fun n hn => hlt n (by simp [hn])) hS)
      | there _ hR => cases hR
    | cons h1 h2 ih1 ih2 =>
      intro hlt T' hR
      rw [idsL_append] at hlt
      rcases hR.split with ⟨as', rfl, hS⟩ | ⟨bs', rfl, hS⟩
      · exact .cons (ih1 (fun n hn => hlt n (by simp [hn])) hS) (h2.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn])))
      · exact .cons (h1.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn]))) (ih2 (fun n hn => hlt n (by simp [hn])) hS)
    | tcons h ih =>
      intro hlt T' hR
      simp only [idsL] at hlt
      cases hR with
      | down _ _ hR => cases hR
      | there _ hR => exact .tcons (ih (fun n hn => hlt n (by simp [hn])) hR)
    | tskip hn _ ih => exact fun hlt _ hR => .tskip hn (ih hlt hR)
    | frag h1 h2 ih1 ih2 =>
      intro hlt T' hR
      rw [idsL_append] at hlt
      rcases hR.split with ⟨as', rfl, hS⟩ | ⟨bs', rfl, hS⟩
      · exact .frag (ih1 (fun n hn => hlt n (by simp [hn])) hS) (h2.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn])))
      · exact .frag (h1.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn]))) (ih2 (fun n hn => hlt n (by simp [hn])) hS)
    | hcons ha h1 h2 ih1 ih2 =>
      intro hlt T' hR
      simp only [idsL, ids, Kind.ids] at hlt
      have ha' := (hgood _ (hlt _ (by simp))).trans ha
      cases hR with
      | down _ _ hR => exact .hcons ha' (ih1 (fun n hn => hlt n (by simp [hn])) hR) (h2.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn])))
      | there _ hR => exact .hcons ha' (h1.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn]))) (ih2 (fun n hn => hlt n (by simp [hn])) hR)
    | hskip hn _ ih => exact fun hlt _ hR => .hskip hn (ih hlt hR)
    | kcons h1 h2 ih1 ih2 =>
      intro hlt T' hR
      simp only [idsL, ids, Kind.ids] at hlt
      cases hR with
      | down _ _ hR => exact .kcons (ih1 (fun n hn => hlt n (by simp [hn])) hR) (h2.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn])))
      | there _ hR => exact .kcons (h1.mono (Later.refl E) fun n hn => hgood n (hlt n (by simp [hn]))) (ih2 (fun n hn => hlt n (by simp [hn])) hR)
  · -- `hgood` holds for every `cs`: `place` only adds labels
    refine absurd (fun n hn => ?_) hgood
    exact place_lab E b body cs (keysOf E sel) (D.remove _) n hn
where
  place_lab (E : Env) (b : Nat) (body : Nat → List Node) (cs : List Inst) : ∀ (ks : List Nat) (D : Dom) (n : Nat), n < D.next →
      (place E b body cs ks D).2.lab n = D.lab n
    | [], _, _, _ => rfl
    | k :: ks, D, n, hn => by
      unfold place
      split
      · exact place_lab E b body cs ks (D.insert b _) n hn
      · have h0 : Made E (.frag (body k)) D (mkFrag E b (body k) D) := frag_made (mkL_made E (body k) b D)
        exact (place_lab E b body cs ks _ n (Nat.lt_of_lt_of_le hn h0.next)).trans (h0.lab n hn)

/-! ## The mounted component -/

/-- The mount with the anchor `a` is there, and it is an instance of the component with the template `body`. -/
def Holds (a : Nat) (body : List Node) (lab : Nat → Option String) (E : Env) (T : List Inst) : Prop :=
  ∃ is, .mk (.root a) is ∈ T ∧ Fit lab E (.node (.comp body)) is

theorem Holds.block_run {E : Env} {D : Dom} {b : Nat} {sel : Rd (List Nat)} {body0 : Nat → List Node} {deps : List (Nat × Nat)} {cs : List Inst}
    {a : Nat} {body : List Node} {T T' : List Inst} (hlt : ∀ n ∈ idsL T, n < D.next)
    (hR : Repl (.mk (.block b sel body0 deps) cs) (.mk (.block b sel body0 (selDeps E sel)) (runBlock E b sel body0 cs D).1) T T')
    (h : Holds a body D.lab E T) : Holds a body (runBlock E b sel body0 cs D).2.lab E T' := by
  obtain ⟨is, hm, hf⟩ := h
  have hlt' : ∀ n ∈ idsL is, n < D.next := fun n hn => hlt n (mem_idsL hm (by simp [ids, hn]))
  have keep := hf.mono (lab' := (runBlock E b sel body0 cs D).2.lab) (Later.refl E)
    fun n hn => Fit.block_run.place_lab E b body0 cs (keysOf E sel) (D.remove _) n (hlt' n hn)
  clear hlt
  have : .mk (.root a) is ∈ T' ∨ ∃ is', .mk (.root a) is' ∈ T' ∧
      Repl (.mk (.block b sel body0 deps) cs) (.mk (.block b sel body0 (selDeps E sel)) (runBlock E b sel body0 cs D).1) is is' := by
    clear hf keep hlt'
    induction hR with
    | here r =>
      rcases List.mem_cons.1 hm with e | hm
      · cases e
      · exact .inl (.tail _ hm)
    | there y _ ih =>
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inl (.head _)
      · rcases ih hm with h | ⟨is', h, hR⟩
        · exact .inl (.tail _ h)
        · exact .inr ⟨is', .tail _ h, hR⟩
    | down k r hR _ =>
      rcases List.mem_cons.1 hm with e | hm
      · cases e; exact .inr ⟨_, .head _, hR⟩
      · exact .inl (.tail _ hm)
  rcases this with h | ⟨is', h, hR⟩
  · exact ⟨is, h, keep⟩
  · exact ⟨is', h, hf.block_run hlt' hR⟩

theorem Holds.loop {E : Env} {a : Nat} {body : List Node} : ∀ (n : Nat) {T : List Inst} {D : Dom} {q : List Nat}, Inv T D →
    Holds a body D.lab E T → Holds a body (loopB E n T D q).2.1.lab E (loopB E n T D q).1
  | 0, _, _, _, _, h => h
  | n + 1, T, D, q, i, h => by
    unfold loopB
    cases hr : stepL E T D with
    | none => exact h
    | some r =>
      have s := (stepL_spec E T D).1 r hr
      have i' := (stq i s).inv
      obtain ⟨⟨b, sel, body0, deps, cs, _, hR, hD, _⟩, _⟩ := s
      refine Holds.loop n i' ?_
      rw [hD]
      exact h.block_run (fun n hn => (i.lt n hn).2) hR

theorem assigns_lab : ∀ (rs : List (Nat × String)) (P : Doc) (n : Nat), n < P.dom.next →
    (rs.foldl (fun P x => P.assign x.1 x.2) P).dom.lab n = P.dom.lab n
  | [], _, _, _ => rfl
  | (id, s) :: rs, P, n, hn => by
    exact (assigns_lab rs (P.assign id s) n (Nat.lt_of_lt_of_le hn (setTitle_next P s))).trans (setTitle_lab P s hn)

theorem Holds.mono {a : Nat} {body : List Node} {lab lab' : Nat → Option String} {E E' : Env} {T T' : List Inst} (hE : Later E E')
    (h : Holds a body lab E T) (hl : ∀ n ∈ idsL T, lab' n = lab n) (hT : ∀ is, .mk (.root a) is ∈ T → .mk (.root a) is ∈ T') :
    Holds a body lab' E' T' := by
  obtain ⟨is, hm, hf⟩ := h
  exact ⟨is, hT is hm, hf.mono hE fun n hn => hl n (mem_idsL hm (by simp [ids, hn]))⟩

/-- A flush, and what it leaves to run. -/
theorem Holds.flush {W : World} (h : Reach W) {a : Nat} {body : List Node} (hh : Holds a body W.doc.dom.lab W.env W.roots) :
    ∃ is, .mk (.root a) is ∈ W.flush.roots ∧ Fit W.flush.doc.dom.lab W.env (.node (.comp body)) is ∧ staleL W.env is = 0 := by
  have i := (reach_ok h).inv
  obtain ⟨t, hs, _⟩ := trav_ok i
  obtain ⟨is, hm, hf⟩ := Holds.loop (q := []) (staleL W.env W.roots) i hh
  have hm : .mk (.root a) is ∈ W.trav.1 := hm
  refine ⟨markL W.env is, ?_, (hf.mono (Later.refl _) fun n hn => ?_).mark W.env, ?_⟩
  · rw [(flush_eq i).2.1]
    clear hs t hf
    generalize W.trav.1 = T at hm
    induction T with
    | nil => cases hm
    | cons c T ih =>
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .head _
      · exact .tail _ (ih hm)
  · exact assigns_lab W.runs { W.doc with dom := W.trav.2.1 } n (t.inv.lt n (mem_idsL hm (by simp [ids, hn]))).2
  · rw [mark_stale]
    have : ∀ T : List Inst, .mk (.root a) is ∈ T → staleL W.env is ≤ staleL W.env T := by
      intro T hm
      induction T with
      | nil => cases hm
      | cons c T ih =>
        simp only [staleL]
        rcases List.mem_cons.1 hm with rfl | hm
        · simp only [stale]; omega
        · have := ih hm; omega
    have := this _ hm
    omega

theorem Holds.step {W : World} (h : Reach W) {a : Nat} {body : List Node} (hh : Holds a body W.doc.dom.lab W.env W.roots) (o : Op)
    (ho : o ≠ .unmount a) : Holds a body (step W o).doc.dom.lab (step W o).env (step W o).roots := by
  have i := (reach_ok h).inv
  cases o with
  | set x v => exact hh.mono (later_set _ x v) (fun _ _ => rfl) fun _ h => h
  | flush =>
    obtain ⟨is, h1, h2, _⟩ := hh.flush h
    exact ⟨is, h1, h2⟩
  | unmount b =>
    refine hh.mono (Later.refl _) (fun _ _ => rfl) fun is hm => List.mem_filter.2 ⟨hm, ?_⟩
    have : a ≠ b := fun e => ho (e ▸ rfl)
    simpa [Inst.isRoot] using this
  | last b => exact hh.mono (Later.refl _) (fun _ _ => rfl) fun is hm => (last_perm W b).mem_iff.2 hm
  | host first lab =>
    refine hh.mono (Later.refl _) (fun n hn => ?_) fun _ h => h
    have := (i.lt n hn).2
    cases first <;> simp only [Pkg16SpecialElements06.step, Dom.prepend, Dom.append, Bool.false_eq_true, ite_false, ite_true] <;> exact ite_eq_right (by omega)
  | mount hyd body' =>
    obtain ⟨e1, e2, _⟩ := mount_eq i hyd body'
    have m := mounted_mk i body'
    have hn : W.doc.dom.next + 1 ≤ (W.mounted body').2.next := m.next
    show Holds a body (W.mount hyd body').doc.dom.lab (W.mount hyd body').env (W.mount hyd body').roots
    rw [e1, e2]
    refine hh.mono (Later.refl _) (fun n hl => ?_) fun _ h => List.mem_append.2 (.inl h)
    have := (i.lt n hl).2
    rw [mount_lab W hyd body' (by omega), m.lab n (Nat.lt_succ_of_lt this)]
    simp only [Dom.append]; exact ite_eq_right (by omega)

theorem holds_mount {W : World} (h : Reach W) (hyd : Bool) (body : List Node) :
    Holds W.doc.dom.next body (step W (.mount hyd body)).doc.dom.lab (step W (.mount hyd body)).env (step W (.mount hyd body)).roots := by
  have i := (reach_ok h).inv
  obtain ⟨e1, e2, _⟩ := mount_eq i hyd body
  show Holds _ body (W.mount hyd body).doc.dom.lab (W.mount hyd body).env (W.mount hyd body).roots
  rw [e1, e2]
  have m : Made W.env (.node (.comp body)) (W.doc.dom.append 1 .root none) (W.mounted body) := mkN_made W.env (.comp body) _ _
  exact ⟨_, List.mem_append.2 (.inr (.head _)), m.fit.mono (Later.refl _) fun n hn => mount_lab W hyd body (m.lt n hn)⟩

/-- **After every flush the page has the head content, the nodes and the title elements that the template gives now**
    (svelte-head.client.insert, svelte-head.client.destroy, svelte-head.title.client). Let a component be mounted or hydrated in a
    state `W`, and let any operations `os` follow, except its unmount. Then after a flush its instance is in the page, the nodes that it has in
    `document.head` are those that server rendering of the template gives for the present values (`outN`), no less and no more, in tree order, and so are its other nodes and its
    title texts. So each `svelte:head` element that an update instantiates has all of its content, and what an update destroys leaves nothing. -/
theorem flush_shows {W : World} (h : Reach W) (hyd : Bool) (body : List Node) (os : List Op) (hu : .unmount W.doc.dom.next ∉ os) :
    let V := steps (step W (.mount hyd body)) os
    ∃ is, .mk (.root W.doc.dom.next) is ∈ V.flush.roots ∧
      V.flush.doc.dom.labels (headNodes is) = (outN V.env (.comp body)).head ∧
      V.flush.doc.dom.labels (domsL is) = (outN V.env (.comp body)).here ∧
      (titlesL is).map (fun x => titleText V.env.vals x.2.1) = (outN V.env (.comp body)).titles ∧
      (∀ n ∈ headNodes is, n ∈ V.flush.doc.dom.kids 0) := by
  have key : ∀ (os : List Op) (U : World), Reach U → .unmount W.doc.dom.next ∉ os →
      Holds W.doc.dom.next body U.doc.dom.lab U.env U.roots →
      Reach (steps U os) ∧ Holds W.doc.dom.next body (steps U os).doc.dom.lab (steps U os).env (steps U os).roots := by
    intro os
    induction os with
    | nil => exact fun U hU _ hh => ⟨hU, hh⟩
    | cons o os ih =>
      intro U hU hu hh
      simp only [List.mem_cons, not_or] at hu
      exact ih (step U o) (.step hU o) hu.2 (hh.step hU o (Ne.symm hu.1))
  intro V
  obtain ⟨hV, hh⟩ := key os _ (.step h (.mount hyd body)) hu (holds_mount h hyd body)
  obtain ⟨is, h1, h2, h3⟩ := Holds.flush hV hh
  have ho := h2.out h3
  simp only [Goal.out, shownOut] at ho
  refine ⟨is, h1, congrArg Out.head ho, congrArg Out.here ho, congrArg Out.titles ho, fun n hn => ?_⟩
  obtain ⟨a, l, hb, hl⟩ := mem_headNodes.1 hn
  have hb' : (Slot.seg a, l) ∈ boxesL (step V .flush).roots := mem_boxesL.2 ⟨_, h1, List.mem_append.2 (.inr hb)⟩
  exact (head_only (.step hV .flush) hb' hl).1

/-! ## The order of first runs -/

/-- The title elements whose effects have not run, in tree order. -/
def pending (T : List Inst) : List Nat := ((titlesL T).filter fun x => x.2.2.isNone).map (·.1)

theorem pending_append (S T : List Inst) : pending (S ++ T) = pending S ++ pending T := by simp [pending, titlesL_append]

theorem mem_pending {T : List Inst} {x : Nat} : x ∈ pending T ↔ ∃ i ∈ T, x ∈ pending [i] := by
  simp only [pending, List.mem_map, List.mem_filter, mem_titlesL, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨y, ⟨⟨i, hi, hy⟩, hn⟩, e⟩; exact ⟨i, hi, y, ⟨hy, hn⟩, e⟩
  · rintro ⟨i, hi, y, ⟨hy, hn⟩, e⟩; exact ⟨y, ⟨⟨i, hi, hy⟩, hn⟩, e⟩

theorem pending_ids (T : List Inst) : (pending T).Sublist (idsL T) := (List.filter_sublist.map _).trans (titlesL_sub T)

/-- The anchor of a mount. -/
def Inst.anchor : Inst → Nat
  | .mk (.root a) _ => a
  | _ => 0

theorem anchor_ids {i : Inst} (h : IsRoot i) : i.anchor ∈ ids i := by
  obtain ⟨a, cs, rfl, _⟩ := h; simp [Inst.anchor, ids, Kind.ids]

/-- Before a flush, the title elements of a mount whose effects have not run are in tree order in the order of their instantiation, since only
    a flush changes blocks; and those of a mount were instantiated before those of a later mount. -/
theorem pending_sorted {W : World} (h : Reach W) :
    (∀ i ∈ W.roots, (pending [i]).Pairwise (· < ·)) ∧
      ∀ i ∈ W.roots, ∀ j ∈ W.roots, i.anchor < j.anchor → ∀ x ∈ pending [i], ∀ y ∈ pending [j], x < y := by
  induction h with
  | init vals => simp [World.init]
  | @step W h o ih =>
    have i := (reach_ok h).inv
    have sub : (∀ c ∈ (step W o).roots, c ∈ W.roots) → (∀ i ∈ (step W o).roots, (pending [i]).Pairwise (· < ·)) ∧
        ∀ i ∈ (step W o).roots, ∀ j ∈ (step W o).roots, i.anchor < j.anchor → ∀ x ∈ pending [i], ∀ y ∈ pending [j], x < y :=
      fun hs => ⟨fun c hc => ih.1 c (hs c hc), fun c hc d hd => ih.2 c (hs c hc) d (hs d hd)⟩
    cases o with
    | set x v => exact ih
    | host first lab => exact ih
    | last a => exact sub fun c hc => (last_perm W a).mem_iff.1 hc
    | unmount a => exact sub fun c hc => (List.mem_filter.1 hc).1
    | flush =>
      have : ∀ c ∈ (step W .flush).roots, pending [c] = [] := by
        intro c hc
        simp only [pending, List.map_eq_nil_iff, List.filter_eq_nil_iff, Option.isNone_iff_eq_none]
        exact fun x hx => flush_has_run h x (mem_titlesL.2 ⟨c, hc, by simpa [titlesL] using hx⟩)
      exact ⟨fun c hc => by rw [this c hc]; exact .nil, fun c hc _ _ _ x hx => by rw [this c hc] at hx; cases hx⟩
    | mount hyd body =>
      have m := mounted_mk i body
      have e : (step W (.mount hyd body)).roots = W.roots ++ [.mk (.root W.doc.dom.next) (W.mounted body).1] := (mount_eq i hyd body).2.1
      have ep : pending [.mk (.root W.doc.dom.next) (W.mounted body).1] = pending (W.mounted body).1 := by simp [pending, titlesL, titles]
      have hlt : ∀ c ∈ W.roots, ∀ x ∈ idsL [c], x < W.doc.dom.next := fun c hc x hx => (i.lt x (mem_idsL hc (by simpa [idsL] using hx))).2
      rw [e]
      constructor
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact ih.1 c hc
        · rw [List.mem_singleton.1 hc, ep]; exact m.incr.sublist (pending_ids _)
      · intro c hc d hd hcd x hx y hy
        rcases List.mem_append.1 hc with hc | hc <;> rcases List.mem_append.1 hd with hd | hd
        · exact ih.2 c hc d hd hcd x hx y hy
        · rw [List.mem_singleton.1 hd, ep] at hy
          have h1 := hlt c hc x ((pending_ids _).subset hx)
          have h2 : W.doc.dom.next + 1 ≤ y := (m.new y ((pending_ids _).subset hy)).1
          omega
        · have := hlt d hd d.anchor (by simpa [idsL] using anchor_ids (i.tops d hd))
          rw [List.mem_singleton.1 hc] at hcd
          exact absurd (Nat.lt_trans hcd this) (Nat.lt_irrefl _)
        · rw [List.mem_singleton.1 hc, List.mem_singleton.1 hd] at hcd; exact absurd hcd (Nat.lt_irrefl _)

/-- The runs of a flush in which no block has to change: those of the title elements that have to run, in tree order. -/
theorem runs_clean {W : World} (h : Reach W) (hs : staleL W.env W.roots = 0) :
    W.runs = ((titlesL W.roots).filter fun x => needsRun W.env x.2.1 x.2.2).map fun x => (x.1, titleText W.env.vals x.2.1) := by
  have ht : W.trav = (W.roots, W.doc.dom, dueL W.env W.roots) := by
    unfold World.trav; rw [hs]; simp [loopB, collect]
  unfold World.runs; rw [ht]
  exact runsOf_map W.env (reach_ok h).inv.nd fun x hx => (List.mem_filter.1 hx).1

/-- **The effects of title elements first run in the order of instantiation** (svelte-head.title.client-several), if no block has to change: whatever was
    mounted, hydrated or unmounted since the last flush, the runs that are the first of their title element are those of all title elements that
    have not run, for each mount in the order in which these were instantiated; and in this order for all mounts together, if the flush traverses the
    effect trees in the order of the mounts, which an implementation may choose. -/
theorem first_runs_pending {W : World} (h : Reach W) (hs : staleL W.env W.roots = 0) :
    (W.runs.filter fun l => (lastRun W.doc.log l.1).isNone).map (·.1) = pending W.roots ∧
      (∀ i ∈ W.roots, (pending [i]).Pairwise (· < ·)) ∧
      ((W.roots.map Inst.anchor).Pairwise (· < ·) → (pending W.roots).Pairwise (· < ·)) := by
  obtain ⟨p1, p2⟩ := pending_sorted h
  refine ⟨?_, p1, fun ho => ?_⟩
  · have ok := reach_ok h
    rw [runs_clean h hs, List.filter_map, List.map_map, List.filter_filter]
    unfold pending
    have : (titlesL W.roots).filter (fun x => ((fun l : Nat × String => (lastRun W.doc.log l.1).isNone) ∘ fun x : Nat × List Part × Option Rec =>
        (x.1, titleText W.env.vals x.2.1)) x && needsRun W.env x.2.1 x.2.2) = (titlesL W.roots).filter fun x => x.2.2.isNone := by
      refine List.filter_congr fun x hx => ?_
      have hr := ok.recs x hx
      unfold RecOk at hr
      simp only [Function.comp_apply]
      split at hr
      · rename_i e; rw [e, hr]; rfl
      · rename_i r e
        obtain ⟨_, _, _, e'⟩ := hr
        rw [e, e']; rfl
    rw [this]; rfl
  · generalize W.roots = T at p1 p2 ho
    induction T with
    | nil => exact .nil
    | cons c T ih =>
      rw [show c :: T = [c] ++ T from rfl, pending_append, List.pairwise_append]
      rw [List.map_cons, List.pairwise_cons] at ho
      refine ⟨p1 c (.head _), ih (fun d hd => p1 d (.tail _ hd)) (fun d hd e he => p2 d (.tail _ hd) e (.tail _ he)) ho.2, fun x hx y hy => ?_⟩
      obtain ⟨d, hd, hy⟩ := mem_pending.1 hy
      exact p2 c (.head _) d (.tail _ hd) (ho.1 _ (List.mem_map_of_mem hd)) x hx y hy

/-- **After a mount or a hydration and the flush that follows, `document.title` is the title of the server output, in whatever order the flush
    traverses the effect trees** (svelte-head.title.client, svelte-head.title.client-several, svelte-head.title.server), if nothing else had to run: then the flush runs exactly the effects of the title
    elements of the new instance, in the order in which server rendering renders them. (`title_mount` is about any other state, for a flush that traverses the new tree last.) -/
theorem title_mount_clean {U : World} (h : Reach U) (hyd : Bool) (body : List Node) (as : List Nat) :
    let V := steps (step U.flush (.mount hyd body)) (as.map .last)
    V.runs.map (·.2) = (outN U.env (.comp body)).titles ∧ (V.runs.map (·.1)).Pairwise (· < ·) ∧
      ∀ s, serverTitle U.env (.comp body) = some s → V.flush.doc.title = s := by
  have hW : Reach U.flush := .step h .flush
  have ok := reach_ok hW
  have m := mounted_mk ok.inv body
  obtain ⟨e1, e2, _⟩ := mount_eq ok.inv hyd body
  have eU : U.flush.env = U.env := (flush_eq (reach_ok h).inv).1
  generalize hX : Inst.mk (.root U.flush.doc.dom.next) (U.flush.mounted body).1 = X at e2
  have htX : titlesL [X] = titlesL (U.flush.mounted body).1 := by subst hX; simp [titlesL, titles]
  have hold : ∀ x ∈ titlesL U.flush.roots, needsRun U.env x.2.1 x.2.2 = false := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := (flush_titles (reach_ok h).inv).1 hx
    simp only [markT]
    split
    · exact needsRun_record _ _
    · rename_i hn; simpa using hn
  -- the state before the flush
  have key : ∀ (as : List Nat) (V : World), Reach V → V.env = U.env → V.roots.Perm (U.flush.roots ++ [X]) →
      Reach (steps V (as.map .last)) ∧ (steps V (as.map .last)).env = U.env ∧ (steps V (as.map .last)).roots.Perm (U.flush.roots ++ [X]) := by
    intro as
    induction as with
    | nil => exact fun V a b c => ⟨a, b, c⟩
    | cons a as ih => exact fun V hV b c => ih _ (.step hV (.last a)) b ((last_perm V a).trans c)
  intro V
  obtain ⟨hV, eV, hP⟩ := key as _ (.step hW (.mount hyd body)) (e1.trans eU) (by show (U.flush.mount hyd body).roots.Perm _; rw [e2])
  have hP : V.roots.Perm (U.flush.roots ++ [X]) := hP
  have hV : Reach V := hV
  have eV : V.env = U.env := eV
  have hst : staleL V.env V.roots = 0 := by
    rw [staleL_perm _ hP, staleL_append, eV]
    have h1 : staleL U.env U.flush.roots = 0 := by
      rw [(flush_eq (reach_ok h).inv).2.1, mark_stale]; exact (trav_ok (reach_ok h).inv).2.1
    have h2 : staleL U.env [X] = 0 := by
      have := m.clean; rw [eU] at this; subst hX; simp [staleL, stale, Kind.stale, this]
    rw [h1, h2]
  have hdue : (titlesL V.roots).filter (fun x => needsRun V.env x.2.1 x.2.2) = titlesL (U.flush.mounted body).1 := by
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (hP.mem_iff.2 (List.mem_append.2 (.inr (.head _))))
    have hP' : (A ++ B).Perm U.flush.roots := by
      rw [hAB] at hP
      exact ((List.perm_middle.symm.trans hP).trans (List.perm_append_comm (l₁ := U.flush.roots) (l₂ := [X]))).cons_inv
    have none : ∀ S : List Inst, (∀ c ∈ S, c ∈ A ++ B) → (titlesL S).filter (fun x => needsRun V.env x.2.1 x.2.2) = [] := by
      intro S hS
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨c, hc, hx⟩ := mem_titlesL.1 hx
      rw [eV, hold x (mem_titlesL.2 ⟨c, hP'.mem_iff.1 (hS c hc), hx⟩)]; simp
    rw [hAB, show A ++ X :: B = A ++ ([X] ++ B) from rfl, titlesL_append, titlesL_append, List.filter_append, List.filter_append,
      none A fun c hc => List.mem_append.2 (.inl hc), none B fun c hc => List.mem_append.2 (.inr hc), htX, List.append_nil, List.nil_append,
      List.filter_eq_self]
    intro x hx; rw [m.unrun x hx]; rfl
  have hr := runs_clean hV hst
  rw [hdue] at hr
  have htit : V.runs.map (·.2) = (outN U.env (.comp body)).titles := by
    rw [hr, List.map_map, ← eU, ← m.tits, eU, ← eV]; rfl
  refine ⟨htit, by rw [hr, List.map_map]; exact m.incr.sublist (titlesL_sub _), fun s hs => ?_⟩
  rw [(flush_eq (reach_ok hV).inv).2.2.2.2.2.1, ← List.getLast?_map, htit]
  have hs : (outN U.env (.comp body)).titles.getLast? = some s := hs
  rw [hs]; rfl

/-- **Also in a flush that changes blocks, the title elements that the flush itself instantiates run in the order in which it does so**
    (svelte-head.title.client-several), all of them, whether or not others were waiting for their first run. -/
theorem first_runs_new {W : World} (h : Reach W) :
    ((W.runs.map (·.1)).filter fun id => W.doc.dom.next ≤ id).Pairwise (· < ·) ∧
      ∀ x ∈ titlesL W.flush.roots, W.doc.dom.next ≤ x.1 → (x.1, titleText W.env.vals x.2.1) ∈ W.runs := by
  have ok := reach_ok h
  obtain ⟨t, _, _⟩ := trav_ok ok.inv
  refine ⟨t.new.sublist ((runs_sub _ _ _).filter _), fun x hx hl => (title_updated h hx ?_).1⟩
  rw [lastRun_none fun l hl' e => by have := ok.log l hl'; omega]
  exact fun e => nomatch e

end SvelteRender.Pkg16SpecialElements06
