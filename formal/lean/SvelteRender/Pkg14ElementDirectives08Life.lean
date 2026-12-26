/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: the invariant of the pages that `run`
  gives (`Inv`, `inv_run`), also after exceptions, and what the mount (`mount_view`), a flush (`flush_view`)
  and the destruction (`remove_view`) do to one attachment, exactly, when nothing throws.
-/
import SvelteRender.Pkg14ElementDirectives08Steps
import SvelteRender.Pkg14ElementDirectives08Props

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Deps Phase callClean changed assign)

section
variable {V H : Type} {W : World V H}

/-! ## Properties of the page that the steps keep -/

/-- A property of the page that destructions and the end of a flush keep. -/
structure Closed (W : World V H) (Q : Page V H → Prop) : Prop where
  destroy : ∀ p y, Q p → Q (doCmd W p (.destroy y)).1
  handled : ∀ p l, Q p → Q { p with handled := l }
  phase : ∀ p f, Q p → Q { p with phase := f }
  drop : ∀ p, Q p → Q p.drop

variable {Q : Page V H → Prop}

theorem tearAll_closed (hQ : Closed W Q) (live : Bool) : ∀ (xs : List (Nat × Nat)) (p : Page V H), Q p →
    Q (tearAll W live xs p).1
  | [], _, h => h
  | y :: xs, p, h => by
    have h1 := hQ.destroy p y h
    unfold tearAll
    dsimp only
    split
    · exact tearAll_closed hQ live xs _ h1
    · split
      · exact tearAll_closed hQ live xs _ (hQ.handled _ _ h1)
      · exact h1
    · exact h1

theorem remove_closed (hQ : Closed W Q) (live : Bool) (p : Page V H) (h : Q p) : Q (remove W live p).1 := by
  unfold remove
  split
  · exact h
  · exact tearAll_closed hQ live _ _ (hQ.phase _ _ h)

theorem fail_closed (hQ : Closed W Q) (b : Bool) (p : Page V H) (e : Err V) (h : Q p) : Q (fail W b p e).1 := by
  unfold fail
  split
  · split
    · exact hQ.handled _ _ (remove_closed hQ true p h)
    · exact hQ.drop _ h
  · exact hQ.drop _ h

theorem exec_closed (hQ : Closed W Q) (b : Bool) : ∀ (cs : List (Cmd V)) (p : Page V H),
    (∀ c ∈ cs, ∀ q, Q q → Q (doCmd W q c).1) → Q p → Q (exec W b cs p).1
  | [], _, _, h => h
  | c :: cs, p, hc, h => by
    have h1 := hc c List.mem_cons_self p h
    unfold exec
    dsimp only
    split
    · exact exec_closed hQ b cs _ (fun d hd => hc d (List.mem_cons_of_mem _ hd)) h1
    · exact fail_closed hQ b _ _ h1

/-- The parts of the page that no step changes. -/
def Page.frame (p : Page V H) : Scope V × Tmpl Site × (Nat → PV V) × Nat × Nat × Nat × Nat × Nat :=
  (p.sc, p.tmpl, p.vals, p.base, p.next, p.hb, p.nextHost, p.hosts.length)

theorem doCmd_frame (p : Page V H) (c : Cmd V) : (doCmd W p c).1.frame = p.frame := by
  cases c with
  | merge i o => simp [doCmd, Page.frame]
  | destroy y => unfold doCmd destroyAt; dsimp only; split <;> rfl
  | apply y n =>
    have h : (destroyAt W p y).1.frame = p.frame := by unfold destroyAt; split <;> rfl
    unfold doCmd; dsimp only; split <;> exact h
  | run y => unfold doCmd; dsimp only; split <;> rfl

theorem frame_closed (f : Scope V × Tmpl Site × (Nat → PV V) × Nat × Nat × Nat × Nat × Nat) :
    Closed W (fun p => p.frame = f) where
  destroy p _ h := (doCmd_frame p _).trans h
  handled _ _ h := h
  phase _ _ h := h
  drop _ h := h

theorem exec_frame (b : Bool) (cs : List (Cmd V)) (p : Page V H) : (exec W b cs p).1.frame = p.frame :=
  exec_closed (frame_closed p.frame) b cs p (fun _ _ _ h => (doCmd_frame _ _).trans h) rfl

theorem fail_frame (b : Bool) (p : Page V H) (e : Err V) : (fail W b p e).1.frame = p.frame :=
  fail_closed (frame_closed p.frame) b p e rfl

theorem remove_frame (b : Bool) (p : Page V H) : (remove W b p).1.frame = p.frame :=
  remove_closed (frame_closed p.frame) b p rfl

/-- The attachments are different ones, and each has an entry in `effects` (sec-attach-spread). -/
def Listed (p : Page V H) : Prop := (p.kids.map (·.id)).Nodup ∧ ∀ c ∈ p.kids, c.id ∈ p.keys

theorem destroy_listed (p : Page V H) (y : Nat × Nat) (h : Listed p) : Listed (doCmd W p (.destroy y)).1 := by
  cases hy : p.kidAt y with
  | none => rw [destroy_none hy]; exact h
  | some c =>
    rw [destroy_some hy]
    exact ⟨(List.filter_sublist.map _).nodup h.1, fun c hc => h.2 c ((List.mem_filter.mp hc).1)⟩

theorem create_listed (p : Page V H) (y : Nat × Nat) (n : PV V) (h : Listed p) (hy : p.kidAt y = none) :
    Listed (createAt W p y n) := by
  obtain ⟨h1, h2⟩ := h
  have hk : ∀ z ∈ p.keys, z ∈ (createAt W p y n).keys := by
    intro z hz
    show z ∈ (if y ∈ p.keys then p.keys else p.keys ++ [y])
    split
    · exact hz
    · exact List.mem_append_left _ hz
  have hy' : y ∈ (createAt W p y n).keys := by
    show y ∈ (if y ∈ p.keys then p.keys else p.keys ++ [y])
    split <;> simp_all
  have hr : (createAt W p y n).kids = if truthy W n then ins ⟨y, n, none, [], true⟩ p.kids else p.kids := rfl
  unfold Listed
  rw [hr]
  by_cases ht : truthy W n = true
  · rw [ite_eq_left ht, ((ins_perm _ _).map _).nodup_iff, List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, h1⟩, fun c hc => ?_⟩
    · intro hm
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
      exact kidAt_none hy d hd he
    · rcases mem_ins.mp hc with rfl | hc
      · exact hy'
      · exact hk _ (h2 c hc)
  · rw [ite_eq_right ht]
    exact ⟨h1, fun c hc => hk _ (h2 c hc)⟩

theorem doCmd_listed (p : Page V H) (c : Cmd V) (h : Listed p) : Listed (doCmd W p c).1 := by
  cases c with
  | merge i o => exact h
  | destroy y => exact destroy_listed p y h
  | apply y n =>
    cases he : (doCmd W p (.destroy y)).2 with
    | none => rw [apply_ok he]; exact create_listed _ _ _ (destroy_listed p y h) (destroy_kid p y)
    | some e => rw [apply_err he]; exact destroy_listed p y h
  | run y =>
    cases hy : p.kidAt y with
    | none => rw [run_none hy]; exact h
    | some c =>
      rw [run_some hy]
      refine ⟨?_, fun d hd => ?_⟩
      · show ((List.map _ p.kids).map (fun d : Kid V => d.id)).Nodup
        rw [List.map_map]
        rw [show List.map _ p.kids = p.kids.map (·.id) from List.map_congr_left (fun d _ => by
          show Kid.id (if d.id = y then _ else d) = d.id
          split
          · rename_i h; exact h.symm
          · rfl)]
        exact h.1
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
        show Kid.id (if d'.id = y then _ else d') ∈ p.keys
        by_cases h' : d'.id = y
        · rw [ite_eq_left h']; show y ∈ p.keys; rw [← h']; exact h.2 d' hd'
        · rw [ite_eq_right h']; exact h.2 _ hd'

theorem listed_closed : Closed W (Listed (V := V) (H := H)) where
  destroy p y h := doCmd_listed p _ h
  handled _ _ h := h
  phase _ _ h := h
  drop p h := by
    refine ⟨?_, fun c hc => ?_⟩
    · show ((List.map _ p.kids).map (fun d : Kid V => d.id)).Nodup
      rw [List.map_map]; exact h.1
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact h.2 d hd

/-! ## The returned function that waits to be called -/

/-- The function that the last call returned, if it is callable and has not been called since. -/
def pend (g : Option V) : List (Ev V) → Option V
  | [] => g
  | .ret r true :: l => pend (some r) l
  | .eval _ :: l => pend g l
  | _ :: l => pend none l

theorem pend_append (g : Option V) (l l' : List (Ev V)) : pend g (l ++ l') = pend (pend g l) l' := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | ret r c => cases c <;> exact ih _
    | _ => exact ih _

theorem pend_evClean (g : Option V) : pend g (evClean W g) = none := by cases g <;> rfl

/-- The events of a call of an attachment, and the function that waits then. -/
theorem callAtt_pend (sc : Scope V) (el v : V) (h : H) :
    pend none (callAtt W sc el v h).evs = (callAtt W sc el v h).clean := by
  unfold callAtt
  split
  · split
    · rfl
    · rename_i r h' _
      show pend none [.ret r (W.O.isCallable h' r)] = if W.O.isCallable h' r then some r else none
      cases W.O.isCallable h' r <;> rfl
  · rfl

theorem callPV_pend (sc : Scope V) (el : V) (n : PV V) (h : H) :
    pend none (callPV W sc el n h).evs = (callPV W sc el n h).clean := by
  unfold callPV
  split
  · exact callAtt_pend _ _ _ _
  · split
    · rfl
    · split
      · exact callAtt_pend _ _ _ _
      · rfl

theorem runKid_pend (sc : Scope V) (el : V) (c : Kid V) (h : H) :
    pend c.clean (runKid W sc el c h).evs = (runKid W sc el c h).clean := by
  unfold runKid
  dsimp only
  split
  · show pend c.clean _ = none
    rw [callClean_evs, pend_evClean]
  · show pend c.clean (_ ++ _) = _
    rw [pend_append, callClean_evs, pend_evClean]
    exact callPV_pend _ _ _ _

/-- The waiting function in the log is the one that the effect has. -/
def Linked (s : Option (Kid V) × List (Ev V)) : Prop := pend none s.2 = s.1.bind (·.clean)

theorem linked_kept (x : Nat × Nat) : Kept W x (Linked (V := V)) where
  tear s h := by
    unfold Linked tear at *
    rw [pend_append, h, pend_evClean]; rfl
  drop s h := by
    unfold Linked at *
    rw [h]
    cases s.1 <;> rfl

theorem doCmd_linked (p : Page V H) (c : Cmd V) (x : Nat × Nat) (h : Linked (p.view x)) :
    Linked ((doCmd W p c).1.view x) := by
  cases c with
  | merge i o => exact h
  | destroy y => exact destroy_kept (linked_kept x) p y h
  | apply y n =>
    rw [apply_view]
    by_cases hx : x = y
    · subst hx
      rw [ite_eq_left rfl]
      have ht := (linked_kept (W := W) x).tear _ h
      unfold Linked at *
      show pend none (tear W (p.view x)).2 = _
      rw [ht]
      cases ((doCmd W p (.apply x n)).2.isNone && truthy W n) <;> rfl
    · rw [ite_eq_right hx]; exact h
  | run y =>
    rw [run_view]
    by_cases hx : x = y
    · subst hx
      rw [ite_eq_left rfl]
      cases hc : p.kidAt x with
      | none => exact h
      | some c =>
        unfold Linked at *
        have h' : pend none (p.logAt x) = (p.kidAt x).bind (·.clean) := h
        rw [hc] at h'
        show pend none (p.logAt x ++ _) = _
        rw [pend_append, h']
        exact runKid_pend _ _ _ _
    · rw [ite_eq_right hx]; exact h

/-! ## The `block` effects -/

theorem hostObjs_length (vals : Nat → PV V) (b : Nat) (T : Tmpl Site) :
    (hostObjs W vals b T).length = T.hosts.length := by simp [hostObjs]

theorem planProp_block (i : Nat) (prev : Option (Obj V)) (p : PKey × PV V) :
    ∀ c ∈ planProp W i prev p, c.block = true ∧ ∀ x, c.about x = true → x.1 = i := by
  intro c hc
  unfold planProp at hc
  split at hc
  · split at hc
    · rw [List.mem_singleton] at hc; subst hc
      exact ⟨rfl, fun x hx => by simp [Cmd.about] at hx; rw [hx]⟩
    · cases hc
  · cases hc

theorem planHost_block (p : Page V H) (j : Nat) (prev : Option (Obj V)) (next : Obj V) :
    ∀ c ∈ planHost W p j prev next, c.block = true ∧ ∀ x, c.about x = true → x.1 = p.hb + j := by
  intro c hc
  unfold planHost planAtt at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨rfl, fun x hx => by cases hx⟩
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨rfl, fun x hx => by simp [Cmd.about] at hx; rw [hx]⟩
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hc
      exact planProp_block _ _ _ _ hq

theorem blockPass_mem {p : Page V H} {c : Cmd V} (hc : c ∈ blockPass W p) :
    c.block = true ∧ ∀ x, c.about x = true → p.hb ≤ x.1 ∧ x.1 < p.hb + p.hosts.length := by
  unfold blockPass at hc
  obtain ⟨⟨q, j⟩, hq, hc⟩ := List.mem_flatMap.mp hc
  have h := planHost_block p j q.1.obj q.2 c hc
  refine ⟨h.1, fun x hx => ?_⟩
  have := (List.mem_zipIdx hq).2.1
  rw [List.length_zip] at this
  rw [h.2 x hx]
  omega

/-- The steps that concern an attachment of the element at position `j` are those of the plan of the
    element. -/
theorem flatMap_at {α β : Type} (f : α × Nat → List β) (g : β → Bool) (j : Nat) :
    ∀ (l : List α) (m : Nat) (a : α), l[j]? = some a → (∀ q : α × Nat, q.2 ≠ m + j → (f q).filter g = []) →
    ((l.zipIdx m).flatMap f).filter g = (f (a, m + j)).filter g := by
  induction j with
  | zero =>
    intro l m a h hf
    cases l with
    | nil => cases h
    | cons b l =>
      cases h
      rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append]
      have : ((l.zipIdx (m + 1)).flatMap f).filter g = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
        have hq' := (List.mem_zipIdx hq).1
        exact List.filter_eq_nil_iff.mp (hf q (by omega)) c hc
      rw [this, List.append_nil]; rfl
  | succ j ih =>
    intro l m a h hf
    cases l with
    | nil => cases h
    | cons b l =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, hf (b, m) (by simp), List.nil_append]
      have := ih l (m + 1) a h (fun q hq => hf q (by omega))
      rw [this]
      congr 3
      omega

theorem blockPass_about (p : Page V H) (j k : Nat) (s : HostSt V) (next : Obj V) (hs : p.hosts[j]? = some s)
    (hn : (hostObjs W p.vals p.base p.tmpl)[j]? = some next) :
    (blockPass W p).filter (Cmd.about (p.hb + j, k)) =
      (planHost W p j s.obj next).filter (Cmd.about (p.hb + j, k)) := by
  unfold blockPass
  have := flatMap_at (fun q : (HostSt V × Obj V) × Nat => planHost W p q.2 q.1.1.obj q.1.2)
    (Cmd.about (p.hb + j, k)) j (p.hosts.zip (hostObjs W p.vals p.base p.tmpl)) 0 (s, next)
    (by rw [List.getElem?_zip_eq_some]; exact ⟨hs, hn⟩) (by
      intro q hq
      rw [List.filter_eq_nil_iff]
      intro c hc ha
      have := (planHost_block _ _ _ _ c hc).2 _ ha
      simp at this
      omega)
  simpa using this

theorem trans_destroys (x : Nat × Nat) : ∀ (l : List (Cmd V)) (s : Option (Kid V) × List (Ev V)),
    (∀ c ∈ l, c = .destroy x) → l.foldl (trans W) s = if l = [] then s else tear W s
  | [], _, _ => rfl
  | c :: l, s, h => by
    rw [List.foldl_cons, trans_destroys x l _ (fun d hd => h d (List.mem_cons_of_mem _ hd)), h c List.mem_cons_self]
    show (if l = [] then tear W s else tear W (tear W s)) = _
    split <;> simp [tear, evClean]

/-- What ApplySpreadAttachments does to the attachment under the key `k` of an element
    (sec-applyspreadattachments): nothing for a truthy value that is strictly equal to the previous one; for
    another truthy value the previous attachment is destroyed and there is a new effect; and it is destroyed
    if the value is falsy or missing. -/
def attTrans (W : World V H) (x : Nat × Nat) (prev : Option (Obj V)) (next : Obj V)
    (s : Option (Kid V) × List (Ev V)) : Option (Kid V) × List (Ev V) :=
  match getP next (.att x.2) with
  | none => tear W s
  | some n =>
    if truthy W n then (if isNew W prev x.2 n then (some ⟨x, n, none, [], true⟩, (tear W s).2) else s)
    else tear W s

theorem planProps_about (i k : Nat) (prev : Option (Obj V)) : ∀ (next : Obj V), Keyed next →
    (next.flatMap (planProp W i prev)).filter (Cmd.about (i, k)) = match getP next (.att k) with
      | none => []
      | some n => if isNew W prev k n then [.apply (i, k) n] else []
  | [], _ => rfl
  | (q, n) :: next, h => by
    unfold Keyed at h
    rw [List.map_cons, List.nodup_cons] at h
    have ih := planProps_about i k prev next h.2
    rw [List.flatMap_cons, List.filter_append, ih, getP_cons]
    by_cases hq : q = .att k
    · subst hq
      rw [ite_eq_left rfl, getP_none_iff.mpr h.1, List.append_nil]
      show (if isNew W prev k n then _ else _ : List (Cmd V)).filter _ = if isNew W prev k n then _ else _
      cases isNew W prev k n
      · rfl
      · simp [Cmd.about]
    · rw [ite_eq_right hq]
      have : (planProp W i prev (q, n)).filter (Cmd.about (i, k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc ha
        unfold planProp at hc
        split at hc
        · rename_i k' hk
          have hne : ¬ k = k' := by rintro rfl; exact hq hk
          split at hc
          · rw [List.mem_singleton] at hc; subst hc; simp [Cmd.about, hne] at ha
          · cases hc
        · cases hc
      rw [this, List.nil_append]

theorem planHost_view (p : Page V H) (j k : Nat) (prev : Option (Obj V)) (next : Obj V) (hn : Keyed next)
    (hp : Listed p) : ((planHost W p j prev next).filter (Cmd.about (p.hb + j, k))).foldl (trans W)
      (p.view (p.hb + j, k)) = attTrans W (p.hb + j, k) prev next (p.view (p.hb + j, k)) := by
  unfold planHost planAtt
  rw [List.filter_cons_of_neg (by simp [Cmd.about]), List.filter_append, List.foldl_append, planProps_about _ _ _ _ hn]
  generalize hs : p.view (p.hb + j, k) = s
  generalize hl : (((p.keys.filter (·.1 = p.hb + j)).map (·.2)).filter (gone W next)).map
    (fun k => (Cmd.destroy (p.hb + j, k) : Cmd V)) = l
  -- step 1
  have h1 : (l.filter (Cmd.about (p.hb + j, k))).foldl (trans W) s = if gone W next k then tear W s else s := by
    rw [trans_destroys (p.hb + j, k) _ _ (by
      intro c hc
      have ha := (List.mem_filter.mp hc).2
      have hc := (List.mem_filter.mp hc).1
      rw [← hl] at hc
      obtain ⟨k', _, rfl⟩ := List.mem_map.mp hc
      simp [Cmd.about] at ha
      rw [ha])]
    by_cases hg : gone W next k = true
    · rw [ite_eq_left hg]
      split
      · rename_i he
        -- no entry in `effects`: there is no effect
        have : s.1 = none := by
          cases hk : s.1 with
          | none => rfl
          | some c =>
            have hc : p.kidAt (p.hb + j, k) = some c := by rw [← hk, ← hs]; rfl
            have hm := hp.2 c (kidAt_some hc).1
            rw [(kidAt_some hc).2] at hm
            have : Cmd.destroy (p.hb + j, k) ∈ l.filter (Cmd.about (p.hb + j, k)) := by
              rw [List.mem_filter, ← hl]
              refine ⟨List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩, hg⟩, rfl⟩, ?_⟩
              · simp
              · simp [Cmd.about]
            rw [he] at this; cases this
        rw [tear, this]
        exact Prod.ext this (by simp [evClean])
      · rfl
    · rw [ite_eq_right hg]
      split
      · rfl
      · rename_i he
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ he
        have ha := (List.mem_filter.mp hc).2
        have hc := (List.mem_filter.mp hc).1
        rw [← hl] at hc
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hc
        simp [Cmd.about] at ha
        rw [← ha] at hk'
        exact absurd ((List.mem_filter.mp hk').2) hg
  rw [h1]
  -- step 2
  unfold attTrans gone
  have tt : ∀ s : Option (Kid V) × List (Ev V), tear W (tear W s) = tear W s := by intro s; simp [tear, evClean]
  cases hg : getP next (.att k) with
  | none => rfl
  | some n =>
    cases ht : truthy W n <;> cases hi : isNew W prev k n <;> simp [trans, ht, hi, tear, evClean]

/-! ## The invariant -/

/-- What holds on every page that `run` gives. -/
structure Inv (p : Page V H) : Prop where
  listed : Listed p
  linked : ∀ x, Linked (p.view x)
  bound : ∀ x, p.nextHost ≤ x.1 → p.view x = (none, [])
  hosts : p.hb + p.hosts.length ≤ p.nextHost
  len : p.hosts.length = p.tmpl.hosts.length
  due : p.phase = .shown → ∀ c ∈ p.kids, c.due = false

/-- The parts of the invariant that the steps of ApplySpreadAttachments keep. -/
structure Core (p : Page V H) : Prop where
  listed : Listed p
  linked : ∀ x, Linked (p.view x)
  bound : ∀ x, p.nextHost ≤ x.1 → p.view x = (none, [])

theorem empty_kept (x : Nat × Nat) : Kept W x (fun s => s = ((none, []) : Option (Kid V) × List (Ev V))) where
  tear s h := by rw [h]; rfl
  drop s h := by rw [h]; rfl

theorem core_closed : Closed W (Core (V := V) (H := H)) where
  destroy p y h := ⟨doCmd_listed p _ h.listed, fun x => destroy_kept (linked_kept x) p y (h.linked x), fun x hx =>
    destroy_kept (empty_kept x) p y (h.bound x (by
      have := congrArg (·.2.2.2.2.2.2.1) (doCmd_frame (W := W) p (.destroy y))
      exact Nat.le_trans (Nat.le_of_eq this.symm) hx))⟩
  handled _ _ h := ⟨h.listed, h.linked, h.bound⟩
  phase _ _ h := ⟨h.listed, h.linked, h.bound⟩
  drop p h := ⟨(listed_closed (W := W)).drop p h.listed,
    fun x => by rw [drop_view]; exact (linked_kept (W := W) x).drop _ (h.linked x),
    fun x hx => by rw [drop_view]; exact (empty_kept (W := W) x).drop _ (h.bound x hx)⟩

theorem doCmd_core (p : Page V H) (c : Cmd V) (h : Core p) (hc : ∀ x, c.about x = true → x.1 < p.nextHost ∨ c.block = false) :
    Core (doCmd W p c).1 := by
  refine ⟨doCmd_listed p c h.listed, fun x => doCmd_linked p c x (h.linked x), fun x hx' => ?_⟩
  have hx : p.nextHost ≤ x.1 := Nat.le_trans (Nat.le_of_eq (congrArg (·.2.2.2.2.2.2.1) (doCmd_frame (W := W) p c)).symm) hx'
  cases ha : c.about x with
  | false => rw [doCmd_other p c ha]; exact h.bound x hx
  | true =>
    rcases hc x ha with h' | h'
    · omega
    · cases c with
      | run y =>
        have hy : x = y := by simpa [Cmd.about] using ha
        subst hy
        have hb := h.bound x hx
        have hk : p.kidAt x = none := congrArg Prod.fst hb
        rw [run_none hk]; exact hb
      | _ => cases h'

/-- The steps of a flush keep the invariant. -/
theorem exec_core (b : Bool) (cs : List (Cmd V)) (p : Page V H) (h : Core p)
    (hc : ∀ c ∈ cs, ∀ x, c.about x = true → x.1 < p.nextHost ∨ c.block = false) : Core (exec W b cs p).1 := by
  refine (exec_closed (Q := fun q => Core q ∧ q.nextHost = p.nextHost) ⟨?_, ?_, ?_, ?_⟩ b cs p ?_ ⟨h, rfl⟩).1
  · exact fun q y hq => ⟨core_closed.destroy q y hq.1,
      (congrArg (·.2.2.2.2.2.2.1) (doCmd_frame (W := W) q (.destroy y))).trans hq.2⟩
  · exact fun q l hq => ⟨(core_closed (W := W)).handled q l hq.1, hq.2⟩
  · exact fun q l hq => ⟨(core_closed (W := W)).phase q l hq.1, hq.2⟩
  · exact fun q hq => ⟨(core_closed (W := W)).drop q hq.1, hq.2⟩
  · intro c hc' q hq
    exact ⟨doCmd_core q c hq.1 (fun x hx => by rw [hq.2]; exact hc c hc' x hx),
      (congrArg (·.2.2.2.2.2.2.1) (doCmd_frame (W := W) q c)).trans hq.2⟩

/-! ## Evaluation -/

/-- What the evaluation of the selected expressions gives when none throws: a selected expression has the value
    that it evaluates to in some state of the heap, and the others keep theirs. -/
theorem evalSites_ok {sc : Scope V} {b : Nat} {sel : Site → Bool} : ∀ (ss : List Site) (vals : Nat → PV V) (h : H),
    (ss.map (·.n)).Nodup → (evalSites W sc b sel ss vals h).2.2 = none →
    (∀ n, n ∉ ss.map (·.n) → (evalSites W sc b sel ss vals h).1 n = vals n) ∧
    ∀ s ∈ ss, if sel s then ∃ h1 h2, evalSite W sc b s h1 = (.ok ((evalSites W sc b sel ss vals h).1 s.n), h2)
      else (evalSites W sc b sel ss vals h).1 s.n = vals s.n
  | [], _, _, _, _ => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | s :: ss, vals, h, hnd, hok => by
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold evalSites at hok ⊢
    by_cases hs : sel s = true
    · rw [ite_eq_left hs] at hok ⊢
      cases he : evalSite W sc b s h with
      | mk r h' =>
        rw [he] at hok
        cases r with
        | error e => cases hok
        | ok v =>
          have ih := evalSites_ok ss _ h' hnd.2 hok
          dsimp only
          refine ⟨fun n hn => ?_, fun t ht => ?_⟩
          · rw [List.map_cons, List.mem_cons, not_or] at hn
            rw [ih.1 n hn.2, ite_eq_right hn.1]
          · rcases List.mem_cons.mp ht with rfl | ht
            · rw [ite_eq_left hs, ih.1 _ hnd.1, ite_eq_left rfl]
              exact ⟨h, h', he⟩
            · have hne : ¬ t.n = s.n := fun e => hnd.1 (List.mem_map.mpr ⟨t, ht, e⟩)
              have := ih.2 t ht
              rwa [ite_eq_right hne] at this
    · rw [ite_eq_right hs] at hok ⊢
      have ih := evalSites_ok ss vals h hnd.2 hok
      refine ⟨fun n hn => ih.1 n (fun h => hn (List.mem_cons_of_mem _ h)), fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [ite_eq_right hs]; exact ih.1 _ hnd.1
      · exact ih.2 t ht

/-! ## The invariant in the operations -/

theorem fail_due (b : Bool) (p : Page V H) (e : Err V) (h : (fail W b p e).1.phase = .shown) :
    ∀ c ∈ (fail W b p e).1.kids, c.due = false := by
  have hd : ∀ c ∈ p.drop.kids, c.due = false := by
    intro c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    rfl
  unfold fail at h ⊢
  split
  · split
    · rename_i hb
      dsimp only at h
      rw [ite_eq_left hb] at h
      have h' : (remove W true p).1.phase = .shown := h
      rw [remove_phase] at h'; cases h'
    · exact hd
  · exact hd

/-- After an exception no effect waits for its first run. -/
theorem exec_due (b : Bool) : ∀ (cs : List (Cmd V)) (p : Page V H), (exec W b cs p).2 ≠ none →
    (exec W b cs p).1.phase = .shown → ∀ c ∈ (exec W b cs p).1.kids, c.due = false
  | [], _, h, _ => absurd rfl h
  | c :: cs, p, h, hs => by
    unfold exec at h hs ⊢
    dsimp only at h hs ⊢
    split at h
    · rename_i hr; rw [hr] at hs; exact exec_due b cs _ h hs
    · rename_i e hr; rw [hr] at hs; exact fail_due b _ e hs

theorem userPass_ids (cs : List String) (p : Page V H) :
    userPass W cs p = ((p.kids.filter (wants W cs)).map (·.id)).map .run := by
  unfold userPass; rw [List.map_map]; rfl

/-- The runs of the `user` effects, seen from one attachment: it runs once if it wants to, and nothing
    happens to it otherwise. -/
theorem userPass_view {b : Bool} {cs : List String} {p : Page V H} (hp : Listed p) (x : Nat × Nat)
    (h1 : (exec W b (userPass W cs p) p).2 = none) (h2 : (exec W b (userPass W cs p) p).1.phase ≠ .gone) :
    match p.kidAt x with
    | none => (exec W b (userPass W cs p) p).1.view x = p.view x
    | some c => if wants W cs c then ∃ h, (runKid W p.sc (W.el x.1) c h).err = none ∧
        (exec W b (userPass W cs p) p).1.view x = (some ⟨x, c.fn, (runKid W p.sc (W.el x.1) c h).clean,
          (runKid W p.sc (W.el x.1) c h).own, false⟩, p.logAt x ++ (runKid W p.sc (W.el x.1) c h).evs)
      else (exec W b (userPass W cs p) p).1.view x = p.view x := by
  have hq := exec_quiet b _ p h1 h2
  rw [hq.2]
  have hok := hq.1
  rw [userPass_ids] at hok ⊢
  have hnd : ((p.kids.filter (wants W cs)).map (·.id)).Nodup := (List.filter_sublist.map _).nodup hp.1
  have hr := runs_view (x := x) _ p hnd hok
  cases hk : p.kidAt x with
  | none => exact hr.1 (.inr hk)
  | some c =>
    obtain ⟨hm, hx⟩ := kidAt_some hk
    dsimp only
    split
    · rename_i hw
      exact hr.2 (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hm, hw⟩, hx⟩) c hk
    · rename_i hw
      refine hr.1 (.inl fun hm' => ?_)
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm'
      have hd' := List.mem_filter.mp hd
      have := kidAt_of_mem hp.1 hd'.1
      rw [he, hk] at this
      cases this
      exact hw hd'.2

theorem userPass_due {b : Bool} {cs : List String} {p : Page V H} (hp : Listed p)
    (h2 : (exec W b (userPass W cs p) p).1.phase = .shown) : ∀ c ∈ (exec W b (userPass W cs p) p).1.kids, c.due = false := by
  cases h1 : (exec W b (userPass W cs p) p).2 with
  | some e => exact exec_due b _ p (by rw [h1]; simp) h2
  | none =>
    intro c hc
    have hl : Listed (exec W b (userPass W cs p) p).1 :=
      exec_closed listed_closed b _ p (fun c _ q hq => doCmd_listed q c hq) hp
    have hk := kidAt_of_mem hl.1 hc
    have hv := userPass_view hp c.id h1 (by rw [h2]; simp)
    cases ho : p.kidAt c.id with
    | none =>
      rw [ho] at hv
      have := congrArg Prod.fst hv
      have : (exec W b (userPass W cs p) p).1.kidAt c.id = p.kidAt c.id := this
      rw [hk, ho] at this; cases this
    | some d =>
      rw [ho] at hv
      dsimp only at hv
      split at hv
      · obtain ⟨h, _, hv⟩ := hv
        have := congrArg Prod.fst hv
        have : (exec W b (userPass W cs p) p).1.kidAt c.id = some _ := this
        rw [hk] at this
        exact congrArg Kid.due (Option.some.inj this)
      · rename_i hw
        have := congrArg Prod.fst hv
        have : (exec W b (userPass W cs p) p).1.kidAt c.id = p.kidAt c.id := this
        rw [hk, ho] at this
        cases this
        simp only [wants, Bool.or_eq_true, not_or, Bool.not_eq_true] at hw
        exact hw.1

theorem userPass_core {b : Bool} {cs : List String} {p : Page V H} (h : Core p) :
    Core (exec W b (userPass W cs p) p).1 := by
  refine exec_core b _ p h fun c hc x _ => .inr ?_
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  rfl

/-- The page after the evaluation of expressions. -/
abbrev evaled (W : World V H) (sel : Site → Bool) (p : Page V H) : Page V H :=
  { p with vals := (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).1
           heap := (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).2.1 }

theorem refresh_frame (b : Bool) (sel : Site → Bool) (p : Page V H) :
    (refresh W b sel p).1.frame = { p with vals := (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).1 }.frame := by
  unfold refresh
  dsimp only
  split
  · exact fail_frame _ _ _
  · exact exec_frame _ _ _

theorem refresh_core {b : Bool} {sel : Site → Bool} {p : Page V H} (h : Core p) (hh : p.hb + p.hosts.length ≤ p.nextHost) :
    Core (refresh W b sel p).1 := by
  have h' : Core (evaled W sel p) := ⟨h.listed, h.linked, h.bound⟩
  unfold refresh
  dsimp only
  split
  · exact fail_closed core_closed b _ _ h'
  · refine exec_core b _ _ h' fun c hc x hx => .inl ?_
    have := (blockPass_mem hc).2 x hx
    exact Nat.lt_of_lt_of_le this.2 hh

theorem refresh_due {b : Bool} {sel : Site → Bool} {p : Page V H} (hn : (refresh W b sel p).2 ≠ none)
    (hs : (refresh W b sel p).1.phase = .shown) : ∀ c ∈ (refresh W b sel p).1.kids, c.due = false := by
  unfold refresh at hn hs ⊢
  dsimp only at hn hs ⊢
  split at hn
  · rename_i hr; rw [hr] at hs; exact fail_due b _ _ hs
  · rename_i hr; rw [hr] at hs; exact exec_due b _ _ hn hs

theorem Inv.core {p : Page V H} (h : Inv p) : Core p := ⟨h.listed, h.linked, h.bound⟩

/-- The parts of the frame of a page. -/
theorem frame_parts {p q : Page V H} (h : p.frame = q.frame) : p.sc = q.sc ∧ p.tmpl = q.tmpl ∧ p.vals = q.vals ∧
    p.base = q.base ∧ p.next = q.next ∧ p.hb = q.hb ∧ p.nextHost = q.nextHost ∧ p.hosts.length = q.hosts.length := by
  simp only [Page.frame, Prod.mk.injEq] at h
  exact h

/-- A page with the same frame, up to the values of the expressions, as one with the invariant. -/
theorem Inv.of {p q : Page V H} {vals : Nat → PV V} (h : p.hb + p.hosts.length ≤ p.nextHost)
    (h' : p.hosts.length = p.tmpl.hosts.length) (hf : q.frame = { p with vals := vals }.frame) (hc : Core q)
    (hd : q.phase = .shown → ∀ c ∈ q.kids, c.due = false) : Inv q := by
  obtain ⟨_, h2, _, _, _, h6, h7, h8⟩ := frame_parts hf
  exact ⟨hc.listed, hc.linked, hc.bound, by rw [h6, h7, h8]; exact h, by rw [h8, h2]; exact h', hd⟩

theorem inv_remove (b : Bool) {p : Page V H} (h : Inv p) : Inv (remove W b p).1 :=
  Inv.of (vals := p.vals) h.hosts h.len (remove_frame b p) (remove_closed core_closed b p h.core)
    (fun hs => by rw [remove_phase] at hs; cases hs)

theorem inv_flush (b : Bool) (cs : List String) {p : Page V H} (h : Inv p) : Inv (flush W b cs p).1 := by
  have hc := refresh_core (W := W) (b := b) (sel := stale W cs) h.core h.hosts
  have hf := refresh_frame (W := W) b (stale W cs) p
  unfold flush
  dsimp only
  split
  · rename_i h1 h2
    refine Inv.of h.hosts h.len ((exec_frame _ _ _).trans hf) (userPass_core hc) (userPass_due hc.listed)
  · rename_i hn
    refine Inv.of h.hosts h.len hf hc fun hs => ?_
    refine refresh_due (fun h1 => hn h1 hs) hs

theorem enter_core {p : Page V H} (T : Tmpl Js) (h : Core p) : Core (p.enter W T) :=
  ⟨h.listed, h.linked, fun x hx => h.bound x (Nat.le_trans (Nat.le_add_right _ _) hx)⟩

theorem enter_hosts (p : Page V H) (T : Tmpl Js) :
    (p.enter W T).hb + (p.enter W T).hosts.length ≤ (p.enter W T).nextHost ∧
      (p.enter W T).hosts.length = (p.enter W T).tmpl.hosts.length := by
  simp [Page.enter]

theorem inv_mountOn (b : Bool) {p : Page V H} (T : Tmpl Js) (h : Core p) : Inv (mountOn W b p T).1 := by
  have he := enter_core (W := W) T h
  have hh := enter_hosts (W := W) p T
  have hc := refresh_core (W := W) (b := b) (sel := fun _ => true) he hh.1
  have hf := refresh_frame (W := W) b (fun _ => true) (p.enter W T)
  unfold mountOn
  dsimp only
  split
  · have hc' := (core_closed (W := W)).phase _ .shown hc
    exact Inv.of hh.1 hh.2 ((exec_frame _ _ _).trans hf) (userPass_core hc') (userPass_due hc'.listed)
  · exact Inv.of hh.1 hh.2 hf ((core_closed (W := W)).phase _ .gone hc) (fun hs => by cases hs)

theorem core_blank (sc : Scope V) (h : H) (k0 : Nat) : Core (blank W sc h k0) :=
  ⟨⟨List.nodup_nil, fun _ hc => by cases hc⟩, fun _ => rfl, fun _ _ => rfl⟩

theorem inv_step (b : Bool) (m : Mode) (a : Act V) {p : Page V H} (h : Inv p) : Inv (step W b m p a).1 := by
  have hw : ∀ sc, Inv { p with sc := sc } := fun sc => ⟨h.listed, h.linked, h.bound, h.hosts, h.len, h.due⟩
  cases a with
  | write sets =>
    unfold step; dsimp only
    split
    · exact inv_flush b _ (hw _)
    · exact hw _
  | remove => exact inv_remove b h
  | unmount => exact inv_remove false h
  | swap T =>
    unfold step; dsimp only
    split
    · split
      · exact inv_mountOn b T (inv_remove b h).core
      · exact inv_remove b h
    · exact h

theorem inv_steps (b : Bool) (m : Mode) : ∀ (as : List (Act V)) {p : Page V H}, Inv p → Inv (steps W b m p as).1
  | [], _, h => h
  | a :: as, _, h => inv_steps b m as (inv_step b m a h)

/-- **Every page that `run` gives has the invariant.** -/
theorem inv_run (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V)) :
    Inv (run W b m T sc h k0 as).1 := inv_steps b m as (inv_mountOn b T (core_blank sc h k0))

/-! ## What an operation does to one attachment -/

/-- The attachment under the key `k` of the element at position `j` of the page. -/
def Page.att (p : Page V H) (j k : Nat) : Nat × Nat := (p.hb + j, k)

/-- The evaluation of the expressions and the `block` effects, without an exception. -/
theorem refresh_view {b : Bool} {sel : Site → Bool} {p : Page V H} (hc : Core p) {j : Nat} {s : HostSt V} {next : Obj V}
    (h1 : (refresh W b sel p).2 = none) (h2 : (refresh W b sel p).1.phase ≠ .gone) (hs : p.hosts[j]? = some s)
    (hn : (hostObjs W (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).1 p.base p.tmpl)[j]? = some next) (k : Nat) :
    (evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap).2.2 = none ∧
    (refresh W b sel p).1.view (p.att j k) = attTrans W (p.att j k) s.obj next (p.view (p.att j k)) := by
  unfold refresh at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  split at h1
  · rename_i e hr
    rw [hr] at h2
    rcases fail_ends (W := W) b (evaled W sel p) e with h | h
    · exact absurd h1 h
    · exact absurd h h2
  · rename_i hr
    rw [hr] at h2 ⊢
    refine ⟨rfl, ?_⟩
    dsimp only at h2 ⊢
    have hq := exec_quiet b _ _ h1 h2
    rw [hq.2, doAll_view _ _ (fun c hc => (blockPass_mem hc).1) hq.1]
    have hk : Keyed next := by
      unfold hostObjs at hn
      rw [List.getElem?_map, Option.map_eq_some_iff] at hn
      obtain ⟨h, _, rfl⟩ := hn
      exact keyed_host _ _ _
    unfold Page.att
    rw [blockPass_about (W := W) (evaled W sel p) j k s next hs hn]
    exact planHost_view _ j k s.obj next hk hc.listed

end

end SvelteRender.Pkg14ElementDirectives08
