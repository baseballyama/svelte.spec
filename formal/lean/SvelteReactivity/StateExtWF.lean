/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the well-formedness of the memory is an
  invariant, proved for every operation, instead of a hypothesis.

  `WF h`: every state proxy has a target that CreateStateProxy proxies (an ordinary object or array
  whose kind matches [[IsArray]], sec-createstateproxy), its [[Version]] and the sources of
  [[Sources]] are sources of the runtime (numbered from 1, below the next source; source 0 is the
  memory cell), and all these sources are distinct (no two keys, and no key and a [[Version]], share
  a source). `Mono h h'`: no proxy record and no object is lost or changes its kind, [[Sources]]
  only grows (entries are never removed, sec-state-proxy-records), and the next source never
  decreases. Every operation of the model keeps `WF` and is `Mono`, on every path, whatever the
  values of the sources (`Good`), provided that the user functions it calls do (getters, setters,
  `toJSON`, ToPrimitive).

  Clause references: sec-state-proxy-records, sec-createstateproxy, sec-createpropertysource,
  sec-createsource, sec-snapshot-clone.
-/
import SvelteReactivity.StateExtProofs

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] (E : Env P)

/-- All the sources of the proxies: each [[Version]] followed by its [[Sources]] (sec-state-proxy-records). -/
def allSrcs : List (PR P) → List Nat
  | [] => []
  | r :: l => (r.version :: r.sources.map (·.2)) ++ allSrcs l

/-- The well-formedness of the memory (sec-state-proxy-records). -/
structure WF (h : H P) : Prop where
  pos : 0 < h.nsrc
  prx : ∀ j r, prxAt h j = some r →
    kindOf E h.objs r.target = some (if r.isArray then .array else .plain)
  srcs : ∀ s ∈ allSrcs h.prx, 0 < s ∧ s < h.nsrc
  nodup : (allSrcs h.prx).Nodup

/-- The memory only grows (sec-state-proxy-records: entries of [[Sources]] are never removed). -/
structure Mono (h h' : H P) : Prop where
  prx : ∀ j r, prxAt h j = some r → ∃ r', prxAt h' j = some r' ∧ r'.target = r.target ∧
    r'.isArray = r.isArray ∧ r'.version = r.version ∧ ∀ ks ∈ r.sources, ks ∈ r'.sources
  objs : ∀ j o, h.objs[j]? = some o → ∃ o', h'.objs[j]? = some o' ∧
    kindOf E h'.objs (.ho j) = kindOf E h.objs (.ho j)
  nsrc : h.nsrc ≤ h'.nsrc

theorem Mono.refl (h : H P) : Mono E h h :=
  ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩

theorem Mono.trans {h1 h2 h3 : H P} (a : Mono E h1 h2) (b : Mono E h2 h3) : Mono E h1 h3 := by
  refine ⟨fun j r hr => ?_, fun j o ho => ?_, Nat.le_trans a.nsrc b.nsrc⟩
  · obtain ⟨r2, h2r, t2, a2, v2, s2⟩ := a.prx j r hr
    obtain ⟨r3, h3r, t3, a3, v3, s3⟩ := b.prx j r2 h2r
    exact ⟨r3, h3r, t3.trans t2, a3.trans a2, v3.trans v2, fun ks hk => s3 ks (s2 ks hk)⟩
  · obtain ⟨o2, h2o, k2⟩ := a.objs j o ho
    obtain ⟨o3, h3o, k3⟩ := b.objs j o2 h2o
    exact ⟨o3, h3o, k3.trans k2⟩

/-- An operation keeps the well-formedness of the memory and only makes it grow, on every path (sec-state-proxy-records). -/
def Good {α : Type} (m : M P α) : Prop :=
  ∀ h, WF E h → (m h).All (fun r => WF E r.mem ∧ Mono E h r.mem)

theorem Prg.All.imp {S α : Type} {Q R : α → Prop} (hqr : ∀ a, Q a → R a) :
    ∀ (p : Prg S α), p.All Q → p.All R
  | .ret _, h => hqr _ h
  | .get _ k, h => fun v => Prg.All.imp hqr (k v) (h v)
  | .peek _ k, h => fun v => Prg.All.imp hqr (k v) (h v)
  | .set _ _ k, h => Prg.All.imp hqr k h

namespace Good
variable {E}

theorem ret {α : Type} {h : H P} (a : α) (hw : WF E h) :
    (Prg.ret (Res.ok a h) : Prg (SV P) (Res P α)).All (fun r => WF E r.mem ∧ Mono E h r.mem) :=
  ⟨hw, Mono.refl E h⟩

theorem pure {α : Type} (a : α) : Good E (M.pure a : M P α) := fun h hw => ret a hw

theorem pure' {α : Type} (a : α) : Good E (Pure.pure a : M P α) := fun h hw => ret a hw

theorem throw {α : Type} (e : Err) : Good E (M.throw e : M P α) := fun h hw => ⟨hw, Mono.refl E h⟩

theorem bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Good E m) (hf : ∀ a, Good E (f a)) :
    Good E (M.bind m f) := by
  intro h hw
  unfold M.bind
  apply Prg.All.bind (Q := fun r => WF E r.mem ∧ Mono E h r.mem) _ _ (hm h hw)
  intro r ⟨hw', hmo⟩
  cases r with
  | ok a h' => exact Prg.All.imp (fun r ⟨w, mo⟩ => ⟨w, hmo.trans E mo⟩) _ (hf a h' hw')
  | err e h' => exact ⟨hw', hmo⟩

theorem bind' {α β : Type} {m : M P α} {f : α → M P β} (hm : Good E m) (hf : ∀ a, Good E (f a)) :
    Good E (m >>= f) := bind hm hf

theorem getS (s : Nat) : Good E (M.getS s : M P (SV P)) := by
  intro h hw; unfold M.getS; split
  · exact fun _ => ⟨hw, Mono.refl E h⟩
  · exact fun _ => ⟨hw, Mono.refl E h⟩

theorem peekS (s : Nat) : Good E (M.peekS s : M P (SV P)) := fun h hw _ => ⟨hw, Mono.refl E h⟩

theorem setS (s : Nat) (v : SV P) : Good E (M.setS s v : M P Unit) := by
  intro h hw cur; dsimp only; split
  · exact ⟨hw, Mono.refl E h⟩
  · exact ⟨hw, Mono.refl E h⟩

theorem getH : Good E (M.getH : M P (H P)) := fun h hw => ⟨hw, Mono.refl E h⟩

/-- An operation that depends on the memory it starts from. -/
theorem ofH {α : Type} {m : M P α} (hm : ∀ h, WF E h → Good E (fun h' => m h) ) : Good E m :=
  fun h hw => hm h hw h hw

end Good

/-! ### The primitives that change the memory -/

theorem allSrcs_mem {l : List (PR P)} {j : Nat} {r : PR P} (hr : l[j]? = some r) :
    r.version ∈ allSrcs l ∧ ∀ ks ∈ r.sources, ks.2 ∈ allSrcs l := by
  induction l generalizing j with
  | nil => simp at hr
  | cons a l ih =>
    cases j with
    | zero =>
      simp at hr; subst hr
      refine ⟨by simp [allSrcs], fun ks hk => ?_⟩
      simp only [allSrcs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨ks, hk, rfl⟩)
    | succ j =>
      simp at hr
      obtain ⟨h1, h2⟩ := ih hr
      exact ⟨by simp [allSrcs, h1], fun ks hk => by simp [allSrcs, h2 ks hk]⟩

theorem allSrcs_append (l1 l2 : List (PR P)) : allSrcs (l1 ++ l2) = allSrcs l1 ++ allSrcs l2 := by
  induction l1 with
  | nil => rfl
  | cons a l ih => simp [allSrcs, ih]

/-- Appending a source to the [[Sources]] of one proxy appends it to the sources of the memory, up
  to order. -/
theorem allSrcs_lset_perm : ∀ (l : List (PR P)) (j : Nat) (r : PR P) (k : PKey) (s : Nat),
    l[j]? = some r →
    (allSrcs (lset l j { r with sources := r.sources ++ [(k, s)] })).Perm (allSrcs l ++ [s])
  | [], _, _, _, _, h => by simp at h
  | a :: l, 0, r, k, s, h => by
    simp at h; subst h
    simp only [lset, allSrcs, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.append_assoc, List.singleton_append]
    exact List.Perm.cons _ (List.Perm.append_left _ (by simpa using (List.perm_append_singleton s (allSrcs l)).symm))
  | a :: l, j + 1, r, k, s, h => by
    simp at h
    simp only [lset, allSrcs, List.append_assoc]
    exact List.Perm.append_left _ (allSrcs_lset_perm l j r k s h)

theorem lset_getElem?_ne {α : Type} : ∀ (l : List α) (i j : Nat) (a : α), j ≠ i → (lset l i a)[j]? = l[j]?
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: l, i + 1, j + 1, a, h => by simpa [lset] using lset_getElem?_ne l i j a (fun e => h (by rw [e]))

theorem lset_getElem?_self' {α : Type} (l : List α) (i : Nat) (a b : α) (hb : l[i]? = some b) :
    (lset l i a)[i]? = some a := lset_self l i a b hb

/-- `kindOf` of the ordinary objects only depends on the objects of their index. -/
theorem kindOf_ext (os os' : List (HObj P)) (t : XJ P)
    (h : ∀ j, t = .ho j → kindOf E os' (.ho j) = kindOf E os (.ho j)) : kindOf E os' t = kindOf E os t := by
  cases t with
  | ho j => exact h j rfl
  | _ => rfl

theorem WF.newSrc_mono (h : H P) (own : Bool) (ins : List (Nat × SV P)) :
    Mono E h { h with nsrc := h.nsrc + 1, owned := if own then h.owned ++ [h.nsrc] else h.owned, inits := ins } :=
  ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_succ _⟩

theorem Good.newSrc (v : SV P) (own : Bool) : Good E (M.newSrc v own : M P Nat) := by
  intro h hw
  unfold M.newSrc
  simp only [Prg.All]
  refine ⟨⟨Nat.succ_pos _, hw.prx, fun s hs => ?_, hw.nodup⟩, WF.newSrc_mono E h own _⟩
  have := hw.srcs s hs
  exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩

/-- The memory after `addSource` (sec-createpropertysource). -/
def addSrcH (i : Nat) (k : PKey) (s : Nat) (h : H P) : H P :=
  match prxAt h i with
  | some r => { h with prx := lset h.prx i { r with sources := r.sources ++ [(k, s)] } }
  | none => h

theorem addSource_eq (i : Nat) (k : PKey) (s : Nat) (h : H P) :
    (addSource i k s h : Prg (SV P) (Res P Unit)) = .ret (.ok () (addSrcH i k s h)) := by
  unfold addSource addSrcH
  cases hh : prxAt h i <;> simp [hh]

/-- Appending the next source to the [[Sources]] of a proxy, after it is created, keeps the memory
  well formed. -/
theorem WF.addSrc (h : H P) (hw : WF E h) (i : Nat) (k : PKey) (own : Bool) (ins : List (Nat × SV P)) :
    WF E (addSrcH i k h.nsrc { h with nsrc := h.nsrc + 1, owned := if own then h.owned ++ [h.nsrc] else h.owned, inits := ins }) ∧
    Mono E h (addSrcH i k h.nsrc { h with nsrc := h.nsrc + 1, owned := if own then h.owned ++ [h.nsrc] else h.owned, inits := ins }) := by
  unfold addSrcH
  have hp : prxAt { h with nsrc := h.nsrc + 1, owned := if own then h.owned ++ [h.nsrc] else h.owned, inits := ins } i = prxAt h i := rfl
  rw [hp]
  cases hr' : prxAt h i with
  | some r =>
    have hr'' : h.prx[i]? = some r := hr'
    have hperm := allSrcs_lset_perm h.prx i r k h.nsrc hr''
    refine ⟨⟨Nat.succ_pos _, fun j r' hj => ?_, fun s hs => ?_, ?_⟩, ⟨fun j r' hj => ?_, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_succ _⟩⟩
    · by_cases hji : j = i
      · subst hji
        have : (lset h.prx j { r with sources := r.sources ++ [(k, h.nsrc)] })[j]? = some { r with sources := r.sources ++ [(k, h.nsrc)] } :=
          lset_self _ _ _ _ hr''
        have hj' : r' = { r with sources := r.sources ++ [(k, h.nsrc)] } := by
          simp only [prxAt, this] at hj; exact (Option.some.inj hj).symm
        subst hj'; exact hw.prx j r hr'
      · have : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[j]? = h.prx[j]? :=
          lset_getElem?_ne _ _ _ _ hji
        simp only [prxAt, this] at hj
        exact hw.prx j r' hj
    · have hs' := hperm.mem_iff.mp hs
      rcases List.mem_append.mp hs' with hs' | hs'
      · have := hw.srcs s hs'; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
      · simp at hs'; subst hs'; exact ⟨hw.pos, Nat.lt_succ_self _⟩
    · apply hperm.nodup_iff.mpr
      apply List.nodup_append.mpr
      refine ⟨hw.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
      simp at hb; subst hb
      exact Nat.ne_of_lt (hw.srcs a ha).2
    · by_cases hji : j = i
      · subst hji
        have hj2 : r' = r := by rw [hr'] at hj; exact (Option.some.inj hj).symm
        subst hj2
        refine ⟨{ r' with sources := r'.sources ++ [(k, h.nsrc)] }, lset_self _ _ _ _ hr'', rfl, rfl, rfl,
          fun ks hk => List.mem_append_left _ hk⟩
      · have : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[j]? = h.prx[j]? :=
          lset_getElem?_ne _ _ _ _ hji
        exact ⟨r', by simp only [prxAt, this]; exact hj, rfl, rfl, rfl, fun _ hk => hk⟩
  | none =>
    exact ⟨⟨Nat.succ_pos _, hw.prx, fun s hs => ⟨(hw.srcs s hs).1, Nat.lt_succ_of_lt (hw.srcs s hs).2⟩,
      hw.nodup⟩, WF.newSrc_mono E h _ _⟩

/-- CreatePropertySource keeps the memory well formed: the new source is the next source, which no
  proxy uses yet (sec-createpropertysource). -/
theorem Good.createProp (i : Nat) (k : PKey) (v : SV P) : Good E (StateExt.createProp i k v : M P Nat) := by
  intro h hw
  unfold StateExt.createProp
  simp only [M.bind, M.newSrc, Prg.bind, Prg.All, addSource_eq, M.pure]
  exact WF.addSrc E h hw i k _ _

/-! ### CreateStateProxy keeps the memory well formed -/

theorem lt_of_getElem?_some {α : Type} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) : j < l.length := by
  rcases Nat.lt_or_ge j l.length with hl | hl
  · exact hl
  · rw [List.getElem?_eq_none hl] at h; cases h

/-- Appending the record of a new proxy whose sources are new (between the old and the new next
  source, and distinct) and whose target is proxyable with the matching kind keeps the memory well
  formed (steps 6 and 7 of sec-createstateproxy). -/
theorem WF.push (h h' : H P) (hw : WF E h) (r : PR P)
    (hk : kindOf E h.objs r.target = some (if r.isArray then .array else .plain))
    (ho : h'.objs = h.objs) (hp : h'.prx = h.prx ++ [r]) (hn : h.nsrc ≤ h'.nsrc)
    (hs : ∀ s ∈ r.version :: r.sources.map (·.2), h.nsrc ≤ s ∧ s < h'.nsrc)
    (hnd : (r.version :: r.sources.map (·.2)).Nodup) :
    WF E h' ∧ Mono E h h' := by
  have hall : allSrcs h'.prx = allSrcs h.prx ++ (r.version :: r.sources.map (·.2)) := by
    rw [hp, allSrcs_append]; simp [allSrcs]
  refine ⟨⟨Nat.lt_of_lt_of_le hw.pos hn, fun j r' hj => ?_, fun s hs' => ?_, ?_⟩,
    ⟨fun j r' hj => ?_, fun j o hj => ⟨o, by rw [ho]; exact hj, by rw [ho]⟩, hn⟩⟩
  · simp only [prxAt, hp] at hj
    rw [ho]
    by_cases hj' : j < h.prx.length
    · rw [List.getElem?_append_left hj'] at hj; exact hw.prx j r' hj
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj')] at hj
      have : j - h.prx.length = 0 := by
        have := lt_of_getElem?_some hj; simp at this; omega
      rw [this] at hj; simp at hj; subst hj; exact hk
  · rw [hall] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have := hw.srcs s hs'; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hn⟩
    · have := hs s hs'; exact ⟨Nat.lt_of_lt_of_le hw.pos this.1, this.2⟩
  · rw [hall]
    apply List.nodup_append.mpr
    refine ⟨hw.nodup, hnd, fun a ha b hb => ?_⟩
    have h1 := (hw.srcs a ha).2
    have h2 := (hs b hb).1
    omega
  · have hj' := lt_of_getElem?_some (show h.prx[j]? = some r' from hj)
    refine ⟨r', ?_, rfl, rfl, rfl, fun _ hk => hk⟩
    show h'.prx[j]? = some r'
    rw [hp, List.getElem?_append_left hj']; exact hj

/-- CreateStateProxy keeps the memory well formed and makes it grow (sec-createstateproxy): a proxy
  is created only for an ordinary object or array, with a new [[Version]] and, for an array, a new
  `length` source. -/
theorem Good.proxifyO (own : Bool) (v : XJ P) : Good E (StateExt.proxifyO E own v : M P (XJ P)) := by
  intro h hw
  unfold StateExt.proxifyO
  by_cases hp : isStateProxy E v = true
  · simp only [hp, ↓reduceIte, M.pure, Prg.All]; exact ⟨hw, Mono.refl E h⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    cases hk : kindOf E h.objs v with
    | none => simp only [M.pure, Prg.All]; exact ⟨hw, Mono.refl E h⟩
    | some k =>
      cases k with
      | plain =>
        simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
          ↓reduceIte, Bool.false_eq_true]
        refine WF.push E h _ hw _ ?_ rfl rfl ?_ ?_ ?_ <;> simp [Res.mem, hk]
      | array =>
        simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
          ↓reduceIte]
        refine WF.push E h _ hw _ ?_ rfl rfl ?_ ?_ ?_ <;> simp [Res.mem, hk] <;> omega
      | _ => simp only [M.pure, Prg.All]; exact ⟨hw, Mono.refl E h⟩

theorem Good.proxify (v : XJ P) : Good E (StateExt.proxify E v : M P (XJ P)) :=
  fun h hw => Good.proxifyO E (inReaction h) v h hw

end SvelteReactivity.StateExt
