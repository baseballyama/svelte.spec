/-
  Annex D.6 (SvelteRender), package 13-transitions-08: the intros of new units and the outros of removed
  ones, in the events of a flush.
-/
import SvelteRender.Pkg13Transitions08At

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## The scheduled intros of new content -/

/-- The scoping block, if any, has completed its first run. -/
def done (S : St) (o : Option Nat) : Bool := (o.map S.ran.contains).getD true

/-- The directives whose intro plays when IntrosEnabled is `ie` and the innermost scoping block has
    completed its first run or there is none (`c`). -/
def plan (ie c : Bool) (dirs : List UDir) : List Nat :=
  (List.range dirs.length).filter fun i => match dirs[i]? with
    | some d => schedulesIntro ie d (some c)
    | none => false

theorem waits_plan (S : St) (o : Option Nat) (dirs : List UDir) : waits S o dirs = plan S.ie (done S o) dirs := by
  unfold waits plan done
  cases o <;> rfl

theorem mem_plan {ie c : Bool} {dirs : List UDir} {i : Nat} {d : UDir} (hd : dirs[i]? = some d) :
    i ∈ plan ie c dirs ↔ ie = true ∧ d.isIn = true ∧ (d.global = true ∨ c = true) := by
  have : i < dirs.length := (List.getElem?_eq_some_iff.1 hd).1
  rw [plan, List.mem_filter, List.mem_range, hd]
  simp [this, schedulesIntro, and_assoc]

/-- The scheduled intros of an element of new content: those of an element whose innermost scoping block is
    the one of the content depend on this block, the others are in a new block. -/
def Plan (S : St) (o : Option Nat) (x : Item) : Prop :=
  (x.o = o ∧ x.w = plan S.ie (done S o) x.r.dirs) ∨
    ((∃ b, x.o = some b ∧ S.nB ≤ b) ∧ x.w = plan S.ie false x.r.dirs)

theorem Plan.back {S S' : St} {o : Option Nat} {x : Item} (h : Plan S' o x) (he : Ext [] S S')
    (ho : ∀ b, o = some b → b < S.nB) : Plan S o x := by
  rcases h with ⟨h1, h2⟩ | ⟨⟨b, h1, h2⟩, h3⟩
  · refine .inl ⟨h1, ?_⟩
    rw [h2, he.ie]
    congr 1
    cases o with
    | none => rfl
    | some b =>
      simp only [done, Option.map_some, Option.getD_some]
      by_cases hb : b ∈ S.ran
      · simp [hb, he.ran b hb]
      · have : b ∉ S'.ran := fun h => (he.new b h).elim hb (fun h => by have := ho b rfl; omega)
        simp [hb, this]
  · exact .inr ⟨⟨b, h1, Nat.le_trans he.nB h2⟩, he.ie ▸ h3⟩

theorem instKeys_plan {o : Option Nat} {f : St → Val → St × N} (hides : Val → Bool)
    (hf : ∀ S key, SInv S → InstOK o S (f S key))
    (hp : ∀ S key, SInv S → (∀ b, o = some b → b < S.nB) → ∀ x ∈ items o false (f S key).2, Plan S o x) :
    ∀ (ks : List Val) (S : St), SInv S → (∀ b, o = some b → b < S.nB) →
      ∀ x ∈ items o false (instKeys f hides S ks).2, Plan S o x := by
  intro ks
  induction ks with
  | nil => intro S _ _ x hx; simp [instKeys, items] at hx
  | cons key ks ih =>
    intro S hS ho x hx
    have hA := hf S key hS
    simp only [instKeys, items, Bool.false_and, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hp S key hS ho x hx
    · exact (ih _ hA.inv (fun b hb => Nat.lt_of_lt_of_le (ho b hb) hA.ext.nB) x hx).back hA.ext ho

theorem inst_plan (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat), SInv S →
    (∀ b, o = some b → b < S.nB) → ∀ x ∈ items o false (inst S path o P).2, Plan S o x := by
  induction P with
  | nil => intro S path o _ _ x hx; simp [inst, items] at hx
  | el id dirs kids next ihk ihn =>
    intro S path o hS ho x hx
    obtain ⟨S0, hS0⟩ : ∃ S0 : St, S0 = { S with nE := S.nE + 1, hist := S.hist ++ [.create S.nE S.ie] } := ⟨_, rfl⟩
    have h0 : (inst S path o (.el id dirs .nil .nil)).1 = S0 := by rw [hS0]; rfl
    have hi := inst_ok (.el id dirs .nil .nil) S path o hS
    have hiv : SInv S0 := h0 ▸ hi.inv
    have hie : Ext [] S S0 := h0 ▸ hi.ext
    have hA := inst_ok kids S0 path o hiv
    have ho0 : ∀ b, o = some b → b < S0.nB := fun b hb => Nat.lt_of_lt_of_le (ho b hb) hie.nB
    simp only [inst, ← hS0, items, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact .inl ⟨rfl, waits_plan S o dirs⟩
    · exact (ihk S0 path o hiv ho0 x hx).back hie ho
    · exact ((ihn _ path o hA.inv (fun b hb => Nat.lt_of_lt_of_le (ho0 b hb) hA.ext.nB) x hx).back hA.ext
        ho0).back hie ho
  | slot k v body next ihb ihn =>
    intro S path o hS ho x hx
    have hf : ∀ S' key, SInv S' → InstOK (inner k (blockNo k S) o) S'
        (inst S' (ext k path key) (inner k (blockNo k S) o) (body key)) := fun S' key h => inst_ok _ _ _ _ h
    have hU := (instKeys_ok (k.hides (valOf S.env v)) hf (k.wants (valOf S.env v)) _ (inv_enter hS k)).leave
    simp only [inst, items, List.mem_append] at hx
    rcases hx with hx | hx
    · have hoi : ∀ b, inner k (blockNo k S) o = some b → b < (S.enter k).nB := by
        intro b hb
        by_cases hk : k.scoping = true
        · simp only [inner, blockNo, hk, ite_true, Option.some.injEq] at hb
          simp only [St.enter, hk, ite_true]
          omega
        · simp only [inner, hk] at hb
          exact Nat.lt_of_lt_of_le (ho b (by simpa using hb)) (ext_enter S k).nB
      have h := instKeys_plan _ hf (fun S' key h1 h2 => ihb key S' _ _ h1 h2) _ _ (inv_enter hS k) hoi x hx
      by_cases hk : k.scoping = true
      · have hin : inner k (blockNo k S) o = some S.nB := by simp [inner, blockNo, hk]
        have hie : (S.enter k).ie = S.ie := (ext_enter S k).ie
        rw [hin] at h
        rcases h with ⟨h1, h2⟩ | ⟨⟨b, h1, h2⟩, h3⟩
        · refine .inr ⟨⟨_, h1, Nat.le_refl _⟩, ?_⟩
          rw [h2, hie]
          congr 1
          have : S.nB ∉ (S.enter k).ran := fun h => by
            have : S.nB ∈ S.ran := by simpa [St.enter, hk] using h
            exact absurd (hS.ranB _ this) (Nat.lt_irrefl _)
          simp [done, this]
        · exact .inr ⟨⟨b, h1, Nat.le_trans (ext_enter S k).nB h2⟩, hie ▸ h3⟩
      · have hin : inner k (blockNo k S) o = o := by simp [inner, hk]
        rw [hin] at h
        exact h.back (ext_enter S k) ho
    · exact (ihn _ path o hU.inv (fun b hb => Nat.lt_of_lt_of_le (ho b hb) hU.ext.nB) x hx).back hU.ext ho

/-! ## New units -/

theorem item_unit {o : Option Nat} {vis : Bool} {us : N} {u : Val × USt × N} (hu : u ∈ units us) {x : Item}
    (hx : x ∈ items o (vis && u.2.1 != .held) u.2.2) : x ∈ items o vis us := by
  induction us with
  | unit key st a n _ ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih hu)
  | _ => simp [units] at hu

/-- An event of a step is about an element of its content, or about a new element. -/
theorem Ext.about {A : List Nat} {S S' : St} (h : Ext A S S') {l : List Ev} (hl : S'.hist = S.hist ++ l)
    {ev : Ev} (hev : ev ∈ l) {e : Nat} (he : about ev e) : e ∈ A ∨ (S.nE ≤ e ∧ e < S'.nE) := by
  obtain ⟨m, hm, hm'⟩ := h.evs
  rw [hl] at hm
  obtain rfl := List.append_cancel_left hm
  exact (hm' ev hev).2.1 e he

/-- A new unit that gets into the document: its content is that of the template, its elements are created with
    IntrosEnabled as it is unless it is `quiet`, and the intros that start are
    those of the global directives and of the elements directly in the unit. -/
theorem new_unit {U : St × N} (hU : SInv U.1) (path : List Nat) {o' : Option Nat}
    (ho : ∀ b, o' = some b → b ∈ U.1.ran) (k : Kind) (b : Option Nat) (val : Val) (body : Val → T) (us : N) {key : Val}
    (hm : key ∈ missing k val us) (hh : k.hides val key = false) :
    ∃ a', (key, .on, a') ∈ units (newUnits U path o' true k b val body us).2 ∧ Fits (body key) a' ∧
      Full U.1.env (body key) a' ∧
      ∃ q, (newUnits U path o' true k b val body us).1.hist = U.1.hist ++ q ∧
        ∀ e r c, (e, r, c) ∈ doc o' a' → U.1.nE ≤ e ∧ e < (newUnits U path o' true k b val body us).1.nE ∧
          .create e (U.1.ie && !quiet k b val us) ∈ q ∧ .show e ∈ q ∧
          ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ q ↔
            (U.1.ie && !quiet k b val us) = true ∧ d.isIn = true ∧ (d.global = true ∨ c = o')) := by
  have hg : ∀ S' key, SInv S' → InstOK o' S' (inst S' (ext k path key) o' (body key)) :=
    fun S' key h => inst_ok _ _ _ _ h
  have hS' := hU.withIe (U.1.ie && !quiet k b val us)
  obtain ⟨S', hSS⟩ : ∃ S' : St, S' = { U.1 with ie := U.1.ie && !quiet k b val us } := ⟨_, rfl⟩
  rw [← hSS] at hS'
  have hN : newUnits U path o' true k b val body us =
      (St.emit { (instKeys (fun S' key => inst S' (ext k path key) o' (body key)) (k.hides val) S'
        (missing k val us)).1 with ie := U.1.ie } (playEvs (instKeys (fun S' key => inst S' (ext k path key) o'
        (body key)) (k.hides val) S' (missing k val us)).2), shown (instKeys (fun S' key => inst S' (ext k path key) o'
        (body key)) (k.hides val) S' (missing k val us)).2) := by rw [hSS]; rfl
  have hI := instKeys_ok (k.hides val) hg (missing k val us) S' hS'
  obtain ⟨_, i2, i3⟩ := units_instKeys (k.hides val) hg (missing k val us) S' hS'
  have hran : S'.ran = U.1.ran := by rw [hSS]
  have hob : ∀ b, o' = some b → b < S'.nB := fun b hb => hS'.ranB b (hran ▸ ho b hb)
  have hpl := instKeys_plan (k.hides val) hg (fun S'' key h1 h2 => inst_plan (body key) S'' _ _ h1 h2)
    (missing k val us) S' hS' hob
  rw [hN]
  generalize instKeys (fun S' key => inst S' (ext k path key) o' (body key)) (k.hides val) S'
    (missing k val us) = I at hI i2 i3 hpl ⊢
  obtain ⟨u, hu, rfl⟩ := i2 key hm
  obtain ⟨_, hst, S1, g1, g2, g3, _⟩ := i3 u hu
  rw [hh] at hst
  obtain ⟨f1, f2⟩ := inst_full (body u.1) S1 (ext k path u.1) o' g1
  rw [show S1.env = U.1.env from g2.env.trans (by rw [hSS])] at f2
  rw [← g3] at f1 f2
  have hu' : (u.1, USt.on, shown u.2.2) ∈ units (shown I.2) := by
    rw [units_shown]
    refine List.mem_map.2 ⟨u, hu, ?_⟩
    simp [hst]
  obtain ⟨m, hm', _⟩ := hI.ext.evs
  have hhist : S'.hist = U.1.hist := by rw [hSS]
  refine ⟨shown u.2.2, hu', f1.shown, f2.shown, m ++ playEvs I.2, ?_, fun e r c hd => ?_⟩
  · show I.1.hist ++ playEvs I.2 = _
    rw [hm', hhist, List.append_assoc]
  · obtain ⟨w, hw⟩ := (mem_doc _ _ _ _ _).1 hd
    have hw' : (⟨e, r, w, c, true⟩ : Item) ∈ items o' true (shown I.2) := item_unit hu' hw
    rcases items_shown I.2 o' hI.nodup _ hw' with ⟨w0, p, q, _, h2, h3, h4, h5⟩ | ⟨h1, _⟩
    · dsimp only at h2 h3 h4 h5
      have hr := hI.new e (mem_els_of_item h2)
      have hnE : S'.nE = U.1.nE := by rw [hSS]
      refine ⟨hnE ▸ hr.1, hr.2, ?_, ?_, fun i d hd => ?_⟩
      · obtain ⟨h1, ie, h2', hh', _⟩ := hI.hid _ h2
        have hin : Ev.create e ie ∈ I.1.hist := by rw [hh']; simp
        rw [hm'] at hin
        rcases List.mem_append.1 hin with hin | hin
        · exact absurd (hS'.bd _ hin e rfl) (Nat.not_lt.2 hr.1)
        · have : ie = S'.ie := by
            rcases hI.made m hm' _ hin with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
            exact h.2
          rw [this, hSS] at hin
          exact List.mem_append_left _ hin
      · rw [h3]; simp
      · have hiff : .intro e i ∈ m ++ playEvs I.2 ↔ i ∈ w0 := by
          constructor
          · intro hin
            rcases List.mem_append.1 hin with hin | hin
            · rcases hI.made m hm' _ hin with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
            · rw [h3] at hin
              simp only [List.mem_append, List.mem_cons, List.mem_map] at hin
              rcases hin with hin | hin | ⟨j, hj, hin⟩ | hin
              · exact absurd (show e = e from rfl) (h4 _ hin)
              · simp at hin
              · simp only [Ev.intro.injEq, true_and] at hin; exact hin ▸ hj
              · exact absurd (show e = e from rfl) (h5 _ hin)
          · intro hin
            rw [h3]
            simp [hin]
        have hie : S'.ie = (U.1.ie && !quiet k b val us) := by rw [hSS]
        rw [hiff]
        rcases hpl _ h2 with ⟨j1, j2⟩ | ⟨⟨b, j1, j2⟩, j3⟩
        · dsimp only at j1 j2
          have hdone : done S' o' = true := by
            cases ho' : o' with
            | none => rfl
            | some b => simpa [done, hran] using ho b ho'
          rw [j2, mem_plan hd, hie, hdone]
          simp [j1]
        · dsimp only at j1 j3
          have hne : c ≠ o' := fun h => by
            have := hob b (h ▸ j1)
            omega
          rw [j3, mem_plan hd, hie]
          simp [hne]
    · simp at h1

/-- What a flush does at a place, without the event `op`. -/
theorem flush_at {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o : Option Nat} {t : T} {x : N}
    (ha : At (ws ++ W.S.env) none P W.tree o t x) :
    ∃ (S1 : St) (path1 : List Nat) (A : List Nat) (l1 l2 : List Ev), Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o t x (upd S1 path1 o true t x).2 ∧
      Pre o true S1 x ∧ Fits t x ∧ S1.env = ws ++ W.S.env ∧ S1.ie = true ∧ W.S.nE ≤ S1.nE ∧
      (∀ b, o = some b → b ∈ S1.ran) ∧
      S1.hist = W.S.hist ++ .op :: l1 ∧ (flush P W ws).S.hist = (upd S1 path1 o true t x).1.hist ++ l2 ∧
      (∀ e ∈ A, e ∉ els x ∧ e < W.S.nE) ∧
      (∀ ev ∈ l1, ∀ e, about ev e → e ∈ A ∨ (W.S.nE ≤ e ∧ e < S1.nE)) ∧
      ∀ ev ∈ l2, ∀ e, about ev e → e ∈ A ∨ (upd S1 path1 o true t x).1.nE ≤ e := by
  have hi := h.inv
  have hP := hi.op (ws ++ W.S.env)
  obtain ⟨S1, path1, h1, h2, h3, h4, h5⟩ := ha.upd _ [] hP h.full.1 rfl
  obtain ⟨l1, g1, _⟩ := h4.evs
  obtain ⟨l2, g2, _⟩ := h5.evs
  refine ⟨S1, path1, out W.tree x, l1, l2, h1, h2, h3, h4.env, h4.ie.trans hi.ie, h4.nE, ?_, ?_, g2, ?_, ?_, ?_⟩
  · intro b hb
    exact h4.ran b (ha.ran (S := St.emit { W.S with env := ws ++ W.S.env } [.op]) hP.blk (by simp) b hb)
  · rw [g1]; simp [St.emit]
  · exact fun e he => ⟨(mem_out.1 he).2, hi.lt e (mem_out.1 he).1⟩
  · exact fun ev hev e he => h4.about g1 hev he
  · exact fun ev hev e he => (h5.about g2 hev he).imp id (fun h => h.1)

/-- The keys of the units of a construct. -/
def keys (us : N) : List Val := (units us).map (·.1)

/-- **A unit that a flush adds.** At a place of the content, a construct for whose value the key `key` is
    selected and that has no unit with this key gets one, with the content of the template; its elements are
    created in this flush, with IntrosEnabled true unless the construct is a `<svelte:element>` that replaces its
    element or a `wait` of a render with the option false (`quiet`), and
    get into the document; the intro of a directive plays if and only if IntrosEnabled was true, it has an
    intro, and it is global or its element is directly in the unit: no scoping block of the unit encloses
    it, and its innermost scoping block is that of the content of the construct. -/
theorem unit_added {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat} {k : Kind}
    {v : Nat} {body : Val → T} {nt : T} {us n : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot k v body nt) (.slot k b us n)) {key : Val}
    (hw : key ∈ k.wants (valOf (ws ++ W.S.env) v)) (hk : key ∉ keys us)
    (hh : k.hides (valOf (ws ++ W.S.env) v) key = false) :
    ∃ new us' n' a', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot k v body nt) (.slot k b us n) (.slot k b us' n') ∧
      (key, .on, a') ∈ units us' ∧ Fits (body key) a' ∧ Full (ws ++ W.S.env) (body key) a' ∧
      ∀ e r c, (e, r, c) ∈ doc (inner k b o) a' → W.S.nE ≤ e ∧
        .create e (!quiet k b (valOf (ws ++ W.S.env) v) us) ∈ new ∧ .show e ∈ new ∧
        ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ new ↔
          quiet k b (valOf (ws ++ W.S.env) v) us = false ∧ d.isIn = true ∧
            (d.global = true ∨ c = inner k b o)) := by
  obtain ⟨S1, path1, A, l1, l2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := flush_at h ws ha
  rw [upd_slot] at h1 h9 h12
  dsimp only at h1 h9 h12
  rw [h4] at h1 h9 h12
  have hro : ∀ c, inner k b o = some c → c ∈ S1.ran := by
    intro c hc
    unfold inner at hc
    split at hc
    · next hks =>
      have := h2.blk.1
      rw [ite_eq_left hks] at this
      obtain ⟨b', j1, j2⟩ := this
      rw [j1] at hc
      simp only [Option.some.injEq] at hc
      exact hc ▸ j2
    · exact h7 c hc
  have hb : ∀ key S path o vis n, Pre o vis S n → Post o vis (els n) S (upd S path o vis (body key) n) :=
    fun key S path o vis n h => upd_ok (body key) S path o vis n h
  have hU : Post (inner k b o) true (els us) S1
      (oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us) :=
    updUnits_ok k _ true _ (fun S' key vis' a hP => hb key S' _ _ vis' a hP) us S1 h2.slot_units
  have hV := units_ok path1 true k b (valOf (ws ++ W.S.env) v) hb h2.slot_units
  have hB := upd_ok nt _ path1 o true n (h2.slot_next.step hV.ext hV.inv
    (fun x hx hx' => (List.nodup_append.1 h2.nodup).2.2 x hx' x hx rfl))
  have hc : Chain (oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us).2 :=
    chain_updUnits _ _ _ _ _ _ _
  have hC := newUnits_ok hU.inv path1 (inner k b o) true k b (valOf (ws ++ W.S.env) v) body us
  obtain ⟨a', g1, g2, g3, q, g4, g5⟩ := new_unit hU.inv path1 (o' := inner k b o)
    (fun c hc => hU.ext.ran c (hro c hc)) k b (valOf (ws ++ W.S.env) v) body us (key := key)
    (by simpa [missing, hw, keys] using hk) hh
  generalize oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us = U at *
  generalize newUnits U path1 (inner k b o) true k b (valOf (ws ++ W.S.env) v) body us = C at *
  obtain ⟨m1, e1, _⟩ := hU.ext.evs
  obtain ⟨m2, e2, _⟩ := hB.ext.evs
  refine ⟨l1 ++ (m1 ++ (q ++ (m2 ++ l2))), _, _, a', ?_, h1, (mem_units_append hc).2 (.inr g1), g2,
    (hU.ext.env.trans h4) ▸ g3, fun e r c hd => ?_⟩
  · rw [h9, e2, g4, e1, h8]; simp
  · obtain ⟨j1, j2, j3, j4, j5⟩ := g5 e r c hd
    have hie : U.1.ie = true := hU.ext.ie.trans h5
    rw [hie] at j3 j5
    have n1 := hU.ext.nE
    have n2 := hB.ext.nE
    dsimp only at n2 e2 hB
    refine ⟨by omega, by simp only [Bool.true_and] at j3; simp [j3], by simp [j4], fun i d hd => ?_⟩
    have hrest : .intro e i ∈ l1 ++ (m1 ++ (q ++ (m2 ++ l2))) ↔ .intro e i ∈ q := by
      constructor
      · intro hin
        simp only [List.mem_append] at hin
        have hae : about (.intro e i) e := rfl
        rcases hin with hin | hin | hin | hin | hin
        · rcases h11 _ hin e hae with h | h
          · have := (h10 e h).2; omega
          · omega
        · rcases hU.ext.about e1 hin hae with h | h
          · have := h2.slot_units.lt e h; omega
          · omega
        · exact hin
        · rcases hB.ext.about e2 hin hae with h | h
          · have := h2.slot_next.lt e h; omega
          · omega
        · rcases h12 _ hin e hae with h | h
          · have := (h10 e h).2; omega
          · omega
      · intro hin; simp [hin]
    rw [hrest, j5 i d hd]
    simp

/-- **A unit that a flush removes.** The unit of a construct at a place of the content whose key is not
    selected any more: if its removal starts no outro, its elements are destroyed in this flush, and no
    transition of them starts; otherwise it stays with all its elements, and exactly the outros of the
    removal start. -/
theorem unit_removed {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat} {k : Kind}
    {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot k v body nt) (.slot k b us n)) {key : Val}
    (hu : (key, .on, a) ∈ units us) (hw : key ∉ k.wants (valOf (ws ++ W.S.env) v)) :
    ∃ new us' n', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot k v body nt) (.slot k b us n) (.slot k b us' n') ∧
      (removal true (atOnce k (valOf (ws ++ W.S.env) v)) .on a = [] → ∀ e ∈ els a,
        .gone e ∈ new ∧ e ∉ els (flush P W ws).tree ∧ ∀ i, .intro e i ∉ new ∧ .outro e i ∉ new) ∧
      (removal true (atOnce k (valOf (ws ++ W.S.env) v)) .on a ≠ [] →
        (key, .leaving (removal true (atOnce k (valOf (ws ++ W.S.env) v)) .on a), a) ∈ units us' ∧
        ∀ e ∈ els a, .gone e ∉ new ∧ e ∈ els (flush P W ws).tree ∧ ∀ i, .intro e i ∉ new ∧ (.outro e i ∈ new ↔
          (e, i) ∈ removal true (atOnce k (valOf (ws ++ W.S.env) v)) .on a)) := by
  obtain ⟨S1, path1, A, l1, l2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := flush_at h ws ha
  rw [upd_slot] at h1 h9 h12
  dsimp only at h1 h9 h12
  rw [h4] at h1 h9 h12
  have hb : ∀ key S path o vis n, Pre o vis S n → Post o vis (els n) S (upd S path o vis (body key) n) :=
    fun key S path o vis n h => upd_ok (body key) S path o vis n h
  have hU : Post (inner k b o) true (els us) S1
      (oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us) :=
    updUnits_ok k _ true _ (fun S' key vis' a hP => hb key S' _ _ vis' a hP) us S1 h2.slot_units
  have hV := units_ok path1 true k b (valOf (ws ++ W.S.env) v) hb h2.slot_units
  have hB := upd_ok nt _ path1 o true n (h2.slot_next.step hV.ext hV.inv
    (fun x hx hx' => (List.nodup_append.1 h2.nodup).2.2 x hx' x hx rfl))
  have hc : Chain (oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us).2 :=
    chain_updUnits _ _ _ _ _ _ _
  have hC := newUnits_ok hU.inv path1 (inner k b o) true k b (valOf (ws ++ W.S.env) v) body us
  -- the update of the unit
  obtain ⟨F, hF⟩ : ∃ F : St → Val → Bool → N → St × N, F = fun S' key vis' a =>
    upd S' (ext k path1 key) (inner k b o) vis' (body key) a := ⟨_, rfl⟩
  obtain ⟨S2, g1, g2, g3, g4⟩ := updUnits_at k (valOf (ws ++ W.S.env) v) true (atOnce k (valOf (ws ++ W.S.env) v))
    (f := F) (o := inner k b o)
    (fun S' key vis' a hP => by rw [hF]; exact hb key S' (ext k path1 key) (inner k b o) vis' a hP)
    us S1 h2.slot_units _ hu
  dsimp only at g1 g2 g3 g4
  have hUdef : updUnits F k (valOf (ws ++ W.S.env) v) true (atOnce k (valOf (ws ++ W.S.env) v)) S1 us =
      oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us := by rw [hF]; rfl
  rw [hUdef] at g3 g4
  generalize oldUnits S1 path1 (inner k b o) true k (valOf (ws ++ W.S.env) v) body us = U at *
  generalize newUnits U path1 (inner k b o) true k b (valOf (ws ++ W.S.env) v) body us = C at *
  have hau := els_unit_sub hu
  dsimp only at hau
  have hax : ∀ e ∈ els a, e ∈ els (.slot k b us n) := fun e he => List.mem_append_left _ (hau e he)
  have haw : ∀ e ∈ els a, e < W.S.nE := fun e he => h.inv.lt e (ha.sub e (hax e he))
  have han : ∀ e ∈ els a, e ∉ els n := fun e he he' => (List.nodup_append.1 h2.nodup).2.2 e (hau e he) e he' rfl
  obtain ⟨k1, e1, _⟩ := g1.evs
  obtain ⟨k2, e2, _⟩ := g3.evs
  obtain ⟨q, e3, _⟩ := hC.ext.evs
  obtain ⟨m2, e4, _⟩ := hB.ext.evs
  dsimp only at e4 hB
  have n1 := g1.nE
  have n2 := g3.nE
  have n3 := hC.ext.nE
  have n4 := hB.ext.nE
  -- the events about the elements of the unit are those of its own update
  have hkey : ∀ mid, (updUnits F k
      (valOf (ws ++ W.S.env) v) true (atOnce k (valOf (ws ++ W.S.env) v)) S2 (.unit key .on a .nil)).1.hist =
        S2.hist ++ mid → S2.nE ≤ (updUnits F k (valOf (ws ++ W.S.env) v) true (atOnce k (valOf (ws ++ W.S.env) v)) S2
          (.unit key .on a .nil)).1.nE → ∃ new, (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      ∀ ev e, e ∈ els a → about ev e → (ev ∈ new ↔ ev ∈ mid) := by
    intro mid hmid hnE
    refine ⟨l1 ++ (k1 ++ (mid ++ (k2 ++ (q ++ (m2 ++ l2))))), ?_, fun ev e he hae => ⟨fun hin => ?_, fun hin => ?_⟩⟩
    · rw [h9, e4, e3, e2, hmid, e1, h8]; simp
    · have hlt := haw e he
      simp only [List.mem_append] at hin
      rcases hin with hin | hin | hin | hin | hin | hin | hin
      · rcases h11 _ hin e hae with h | h
        · exact absurd (hax e he) (h10 e h).1
        · omega
      · rcases g1.about e1 hin hae with h | h
        · exact absurd he (mem_out.1 h).2
        · omega
      · exact hin
      · rcases g3.about e2 hin hae with h | h
        · exact absurd he (mem_out.1 h).2
        · omega
      · rcases hC.ext.about e3 hin hae with h | h
        · simp at h
        · omega
      · rcases hB.ext.about e4 hin hae with h | h
        · exact absurd h (han e he)
        · omega
      · rcases h12 _ hin e hae with h | h
        · exact absurd (hax e he) (h10 e h).1
        · omega
    · simp [hin]
  by_cases hr : removal true (atOnce k (valOf (ws ++ W.S.env) v)) .on a = []
  · rw [updUnits_drop _ k _ true _ hw (by simp) hr] at hkey g3
    obtain ⟨new, p1, p2⟩ := hkey ((els a).map .gone) (by simp [updUnits, St.emit]) (by simp [updUnits, St.emit])
    refine ⟨new, _, _, p1, h1, fun _ e he => ?_, fun h => absurd hr h⟩
    have hg : .gone e ∈ new := (p2 (.gone e) e he rfl).2 (List.mem_map_of_mem he)
    refine ⟨hg, (h.flush ws).inv.gone e (by rw [p1]; simp [hg]), fun i => ⟨fun hin => ?_, fun hin => ?_⟩⟩
    · simpa using (p2 (.intro e i) e he rfl).1 hin
    · simpa using (p2 (.outro e i) e he rfl).1 hin
  · rw [updUnits_pause _ k _ true _ hw (by simp) hr] at hkey g4
    obtain ⟨new, p1, p2⟩ := hkey ((removal true (atOnce k (valOf (ws ++ W.S.env) v)) .on a).map
      (fun x => .outro x.1 x.2)) (by simp [updUnits, St.emit]) (by simp [updUnits, St.emit])
    have hin' := g4 _ List.mem_cons_self
    refine ⟨new, _, _, p1, h1, fun h => absurd h hr, fun _ => ⟨(mem_units_append hc).2 (.inl hin'), fun e he => ?_⟩⟩
    refine ⟨fun hin => ?_, ?_, fun i => ⟨fun hin => ?_, ?_⟩⟩
    · simpa using (p2 (.gone e) e he rfl).1 hin
    · refine h1.sub e (List.mem_append_left _ (els_unit_sub (u := (key, _, a))
        ((mem_units_append hc).2 (.inl hin')) e he))
    · simpa using (p2 (.intro e i) e he rfl).1 hin
    · rw [p2 (.outro e i) e he rfl]
      simp only [List.mem_map, Ev.outro.injEq]
      exact ⟨fun ⟨x, hx, h1, h2⟩ => by rw [← h1, ← h2]; exact hx, fun h => ⟨_, h, rfl, rfl⟩⟩

end SvelteRender.Pkg13Transitions08
