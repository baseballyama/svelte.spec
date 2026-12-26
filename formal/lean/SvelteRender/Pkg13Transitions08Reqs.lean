/-
  Annex D.6 (SvelteRender), package 13-transitions-08: the requirements of sec-intros,
  sec-transition-intro-option and sec-transition-svelte-element, for every template and every state after
  `mount` or `hydrate`, flushes and ends of outros (`Reach`).
-/
import SvelteRender.Pkg13Transitions08Units

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## The history of an element -/

/-- **MaybeScheduleIntro** (sec-maybescheduleintro). For every element that is in the document in a reachable
    state, with the directives `r.dirs` and the innermost scoping block `b`: the history is `h1`, the
    creation of the element while IntrosEnabled was `ie`, `h2`, its insertion into the document, the
    rest `h3` of the operation that inserted it, and later operations `tl`. No intro of it starts before the
    insertion, and in `h3` the intro of a directive starts once if `ie` is true, it has an intro, and it is
    global or `b` is empty or had completed its first run before the creation, and not at all otherwise. -/
theorem intro_plays {P : T} {W : World} (h : Reach P W) {e : Nat} {r : Rec} {b : Option Nat}
    (he : (e, r, b) ∈ doc none W.tree) :
    ∃ h1 ie h2 h3 tl, W.S.hist = h1 ++ .create e ie :: (h2 ++ .show e :: (h3 ++ tl)) ∧
      .op ∉ h3 ∧ (tl = [] ∨ ∃ h4, tl = .op :: h4) ∧ (∀ i, .intro e i ∉ h1 ++ h2) ∧
      ∀ i d, r.dirs[i]? = some d →
        ((ie = true ∧ d.isIn = true ∧ (d.global = true ∨ ∀ c, b = some c → .ran c ∈ h1)) →
          h3.count (.intro e i) = 1) ∧
        (¬ (ie = true ∧ d.isIn = true ∧ (d.global = true ∨ ∀ c, b = some c → .ran c ∈ h1)) →
          .intro e i ∉ h3) := by
  obtain ⟨w, hw⟩ := (mem_doc _ _ _ _ _).1 he
  obtain ⟨_, h1, ie, h2, w0, h3, tl, hh, hn, hd, hm, hm3, ht⟩ := (OK.of_vis rfl).1 (h.inv.ok _ hw)
  dsimp only at hh hd hm hm3
  have hno : ∀ i, .intro e i ∉ h3 := fun i hin => (hm3 _ hin).1 rfl
  refine ⟨h1, ie, h2, w0.map (.intro e) ++ h3, tl, by rw [hh]; simp, ?_, ht.imp (·.2) id, fun i hin => ?_,
    fun i d hdi => ?_⟩
  · intro hin
    rcases List.mem_append.1 hin with hin | hin
    · simp at hin
    · exact (hm3 _ hin).2 rfl
  · exact hm _ hin rfl
  · have hiff : Dec h1 ie r.dirs b i ↔
        (ie = true ∧ d.isIn = true ∧ (d.global = true ∨ ∀ c, b = some c → .ran c ∈ h1)) := by
      constructor
      · rintro ⟨d', hd', h⟩
        rw [hdi] at hd'
        obtain rfl := Option.some.inj hd'
        exact h
      · exact fun h => ⟨d, hdi, h⟩
    rw [← hiff, ← hd i]
    refine ⟨fun hin => ?_, fun hin hin' => ?_⟩
    · rw [List.count_append, List.count_eq_zero.2 (hno i), Nat.add_zero]
      have hnd : (w0.map (Ev.intro e)).Nodup := by
        rw [List.Nodup, List.pairwise_map]
        exact hn.imp (fun hab hc => hab (by simpa using hc))
      have h1 := List.nodup_iff_count.1 hnd (.intro e i)
      have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Ev.intro e) hin)
      omega
    · rcases List.mem_append.1 hin' with hin' | hin'
      · obtain ⟨j, hj, hj'⟩ := List.mem_map.1 hin'
        simp only [Ev.intro.injEq, true_and] at hj'
        exact hin (hj' ▸ hj)
      · exact hno i hin'

/-- **transition.intro.global**: an element that was created while IntrosEnabled was true and that is in the
    document has had the intro of each of its global directives with an intro started, once, when it got
    into the document, whatever the scoping blocks around it. -/
theorem intro_global {P : T} {W : World} (h : Reach P W) {e : Nat} {r : Rec} {b : Option Nat}
    (he : (e, r, b) ∈ doc none W.tree) (hc : .create e true ∈ W.S.hist) {i : Nat} {d : UDir}
    (hd : r.dirs[i]? = some d) (hin : d.isIn = true) (hg : d.global = true) :
    ∃ h1 h2 h3 tl, W.S.hist = h1 ++ .create e true :: (h2 ++ .show e :: (h3 ++ tl)) ∧
      .op ∉ h3 ∧ (tl = [] ∨ ∃ h4, tl = .op :: h4) ∧ h3.count (.intro e i) = 1 := by
  obtain ⟨h1, ie, h2, h3, tl, hh, h4, h5, _, h7⟩ := intro_plays h he
  obtain ⟨l, l', hl⟩ := List.append_of_mem hc
  obtain ⟨_, rfl, _⟩ := h.inv.inv.unique hh hl
  exact ⟨h1, h2, h3, tl, hh, h4, h5, (h7 i d hd).1 ⟨rfl, hin, .inl hg⟩⟩

/-- **transition.intro.local**: for an element that was created while IntrosEnabled was true and is in the
    document, the intro of a local directive with an intro started when it got there if and only if its
    innermost scoping block had completed its first run when it was created, or there is no such block. -/
theorem intro_local {P : T} {W : World} (h : Reach P W) {e : Nat} {r : Rec} {b : Option Nat}
    (he : (e, r, b) ∈ doc none W.tree) (hc : .create e true ∈ W.S.hist) {i : Nat} {d : UDir}
    (hd : r.dirs[i]? = some d) (hin : d.isIn = true) (hg : d.global = false) :
    ∃ h1 h2 h3 tl, W.S.hist = h1 ++ .create e true :: (h2 ++ .show e :: (h3 ++ tl)) ∧
      .op ∉ h3 ∧ (tl = [] ∨ ∃ h4, tl = .op :: h4) ∧
      (.intro e i ∈ h3 ↔ b = none ∨ ∃ c, b = some c ∧ .ran c ∈ h1) := by
  obtain ⟨h1, ie, h2, h3, tl, hh, h4, h5, _, h7⟩ := intro_plays h he
  obtain ⟨l, l', hl⟩ := List.append_of_mem hc
  obtain ⟨_, rfl, _⟩ := h.inv.inv.unique hh hl
  refine ⟨h1, h2, h3, tl, hh, h4, h5, fun hi => ?_, fun hb => ?_⟩
  · by_cases hb : ∀ c, b = some c → .ran c ∈ h1
    · cases b with
      | none => exact .inl rfl
      | some c => exact .inr ⟨c, rfl, hb c rfl⟩
    · exact absurd hi ((h7 i d hd).2 (fun h => by simp [hg] at h; exact hb h.2))
  · have : h3.count (.intro e i) = 1 := (h7 i d hd).1 ⟨rfl, hin, .inr (fun c hc => by
      rcases hb with hb | ⟨c', hb, hr⟩
      · rw [hb] at hc; simp at hc
      · rw [hb] at hc; exact Option.some.inj hc ▸ hr)⟩
    exact List.count_pos_iff.1 (by omega)

/-! ## The intro option -/

/-- **transition.intro.mount-option, transition.intro.hydrate-option**, for the option `intro` after its
    default: every element is created while IntrosEnabled is `intro`, IntrosEnabled is true afterwards, and
    for the elements that are in the document an intro has started if and only if `intro` is true, the
    directive has an intro, and it is global or no scoping block encloses the element (every scoping
    block is in its first run). -/
theorem start_intros (P : T) (env : List (Nat × Val)) (intro : Bool) :
    (∀ e ie, .create e ie ∈ (start P env intro).S.hist → ie = intro) ∧ (start P env intro).S.ie = true ∧
    ∀ e r b, (e, r, b) ∈ doc none (start P env intro).tree →
      .create e intro ∈ (start P env intro).S.hist ∧ .show e ∈ (start P env intro).S.hist ∧
      ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ (start P env intro).S.hist ↔
        intro = true ∧ d.isIn = true ∧ (d.global = true ∨ b = none)) := by
  have hI := start_inst P env intro
  have hp := inst_plan P (init env intro) [] none (init_inv env intro) (by simp)
  rw [start_eq]
  generalize inst (init env intro) [] none P = I at hI hp ⊢
  have hm : ∀ ev ∈ I.1.hist, Made intro ev := fun ev hev => hI.made I.1.hist (by simp [init]) ev hev
  have hcr : ∀ e ie, .create e ie ∈ I.1.hist ++ playEvs I.2 → ie = intro := by
    intro e ie hin
    rcases List.mem_append.1 hin with hin | hin
    · rcases hm _ hin with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
      exact h.2
    · obtain ⟨x, _, h | ⟨i, h⟩⟩ := playEvs_mem _ _ hin <;> simp at h
  refine ⟨hcr, rfl, fun e r b hd => ?_⟩
  obtain ⟨w, hw⟩ := (mem_doc _ _ _ _ _).1 hd
  rcases items_shown I.2 none hI.nodup _ hw with ⟨w0, p, q, _, h2, h3, h4, h5⟩ | ⟨h1, _⟩
  · dsimp only at h2 h3 h4 h5
    show _ ∈ I.1.hist ++ playEvs I.2 ∧ _ ∈ I.1.hist ++ playEvs I.2 ∧
      ∀ i d, r.dirs[i]? = some d → (_ ∈ I.1.hist ++ playEvs I.2 ↔ _)
    refine ⟨?_, by rw [h3]; simp, fun i d hd => ?_⟩
    · obtain ⟨h1, ie, h2', hh', _⟩ := hI.hid _ h2
      have hin : Ev.create e ie ∈ I.1.hist := by rw [hh']; simp
      have := hcr e ie (List.mem_append_left _ hin)
      exact List.mem_append_left _ (this ▸ hin)
    · have hiff : .intro e i ∈ I.1.hist ++ playEvs I.2 ↔ i ∈ w0 := by
        constructor
        · intro hin
          rcases List.mem_append.1 hin with hin | hin
          · rcases hm _ hin with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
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
      rw [hiff]
      rcases hp _ h2 with ⟨j1, j2⟩ | ⟨⟨c, j1, _⟩, j3⟩
      · dsimp only at j1 j2
        rw [j2, mem_plan hd]
        simp [j1, done, init]
      · dsimp only at j1 j3
        rw [j3, mem_plan hd]
        simp [j1, init]
  · simp at h1

theorem start_false (P : T) (env : List (Nat × Val)) (e i : Nat) : .intro e i ∉ (start P env false).S.hist := by
  have hI := start_inst P env false
  have hp := inst_plan P (init env false) [] none (init_inv env false) (by simp)
  rw [start_eq]
  generalize inst (init env false) [] none P = I at hI hp ⊢
  intro hin
  rcases List.mem_append.1 (show _ ∈ I.1.hist ++ playEvs I.2 from hin) with hin | hin
  · rcases hI.made I.1.hist (by simp [init]) _ hin with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  · have hpl : ∀ c dirs, plan false c dirs = [] := by
      intro c dirs
      simp only [plan, List.filter_eq_nil_iff]
      intro j _
      cases dirs[j]? <;> simp [schedulesIntro]
    have hw : ∀ x ∈ items none false I.2, x.w = [] := by
      intro x hx
      rcases hp x hx with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact hpl _ _
    clear hp hI
    generalize none = o at hw
    generalize I.2 = n at hin hw
    induction n generalizing o with
    | nil => simp [playEvs] at hin
    | el e' r w a b iha ihb =>
      have h0 := hw ⟨e', r, w, o, false⟩ (by simp [items])
      dsimp only at h0
      subst h0
      simp only [playEvs, List.map_nil, List.nil_append, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at hin
      exact hin.elim (iha o · (fun x hx => hw x (by simp [items, hx])))
        (ihb o · (fun x hx => hw x (by simp [items, hx])))
    | slot k b us n iha ihb =>
      exact (List.mem_append.1 hin).elim (iha (inner k b o) · (fun x hx => hw x (by simp [items, hx])))
        (ihb o · (fun x hx => hw x (by simp [items, hx])))
    | unit key st a n iha ihb =>
      rcases List.mem_append.1 hin with hin | hin
      · split at hin
        · simp at hin
        · exact iha o hin (fun x hx => hw x (by simp [items, hx]))
      · exact ihb o hin (fun x hx => hw x (by simp [items, hx]))

/-- What has happened stays in the history. -/
theorem Run.hist {P : T} {W W' : World} (h : Run P W W') (hW : WInv W) : ∀ ev ∈ W.S.hist, ev ∈ W'.S.hist := by
  induction h with
  | refl => exact fun _ h => h
  | @flush W1 ws h' ih =>
    intro ev hev
    obtain ⟨m, hm, _⟩ := (flush_post P (h'.inv hW) ws).ext.evs
    rw [hm]
    simp [St.emit, ih ev hev]
  | ends xs _ ih => exact fun ev hev => List.mem_append_left _ (ih ev hev)

/-- **transition.intro.mount-option**: `mount` instantiates the component with IntrosEnabled equal to
    `options.intro`, or true when it is undefined; it is true again when `mount` returns; and with the
    value false no intro has started, local or global. -/
theorem mount_option (P : T) (env : List (Nat × Val)) (intro : Option Bool) :
    (∀ e ie, .create e ie ∈ (mount P env intro).S.hist → ie = intro.getD true) ∧
    (mount P env intro).S.ie = true ∧ (intro = some false → ∀ e i, .intro e i ∉ (mount P env intro).S.hist) ∧
    ∀ e r b, (e, r, b) ∈ doc none (mount P env intro).tree →
      ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ (mount P env intro).S.hist ↔
        intro ≠ some false ∧ d.isIn = true ∧ (d.global = true ∨ b = none)) := by
  obtain ⟨h1, h2, h3⟩ := start_intros P env (intro.getD true)
  refine ⟨h1, h2, fun hi e i hin => ?_, fun e r b he i d hd => ?_⟩
  · subst hi
    exact start_false P env e i hin
  · refine ((h3 e r b he).2.2 i d hd).trans (and_congr_left' ?_)
    cases intro with
    | none => simp
    | some b => cases b <;> simp

/-- **transition.intro.hydrate-option**: `hydrate` behaves in the same way, but the default of the option is
    false: without the option no intro starts. -/
theorem hydrate_option (P : T) (env : List (Nat × Val)) (intro : Option Bool) :
    (∀ e ie, .create e ie ∈ (hydrate P env intro).S.hist → ie = intro.getD false) ∧
    (hydrate P env intro).S.ie = true ∧
    (intro ≠ some true → ∀ e i, .intro e i ∉ (hydrate P env intro).S.hist) ∧
    ∀ e r b, (e, r, b) ∈ doc none (hydrate P env intro).tree →
      ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ (hydrate P env intro).S.hist ↔
        intro = some true ∧ d.isIn = true ∧ (d.global = true ∨ b = none)) := by
  obtain ⟨h1, h2, h3⟩ := start_intros P env (intro.getD false)
  refine ⟨h1, h2, fun hi e i hin => ?_, fun e r b he i d hd => ?_⟩
  · have : intro.getD false = false := by
      cases intro with
      | none => rfl
      | some b => cases b with
        | false => rfl
        | true => exact absurd rfl hi
    unfold hydrate at hin
    rw [this] at hin
    exact start_false P env e i hin
  · refine ((h3 e r b he).2.2 i d hd).trans (and_congr_left' ?_)
    cases intro with
    | none => simp
    | some b => cases b <;> simp

/-! ## Content that updates create -/

/-- In the content that the update for the values `env` keeps, no `<svelte:element>` replaces its element, and
    no content appears that belongs to the render of `mount` or `hydrate` with the option false and has
    waited for a promise (`quiet`; transition.intro.async). -/
def NoRepl (env : List (Nat × Val)) : T → N → Prop
  | .el _ _ kt nt, .el _ _ _ a b => NoRepl env kt a ∧ NoRepl env nt b
  | .slot k v body nt, .slot _ b us n => quiet k b (valOf env v) us = false ∧
    (∀ u ∈ units us, u.1 ∈ k.wants (valOf env v) → NoRepl env (body u.1) u.2.2) ∧ NoRepl env nt n
  | _, _ => True

/-- The elements that a step creates are created while IntrosEnabled is as before the step. -/
def Same (S S' : St) : Prop := ∀ evs, S'.hist = S.hist ++ evs → ∀ e ie, .create e ie ∈ evs → ie = S.ie

theorem Same.refl (S : St) : Same S S := fun evs h e ie hin => by
  have : evs = [] := by simpa using h
  simp [this] at hin

theorem Same.trans {A B : List Nat} {S S' S'' : St} (h : Ext A S S') (h' : Ext B S' S'') (g : Same S S')
    (g' : Same S' S'') : Same S S'' := by
  intro evs he e ie hin
  obtain ⟨l, m, rfl, hl, hm, _, _⟩ := split_evs h h' he
  rcases List.mem_append.1 hin with hin | hin
  · exact g l hl e ie hin
  · exact (g' m hm e ie hin).trans h.ie

theorem Same.emit (S : St) {l : List Ev} (hl : ∀ e ie, .create e ie ∉ l) : Same S (S.emit l) := by
  intro evs he e ie hin
  obtain rfl := List.append_cancel_left (show S.hist ++ l = S.hist ++ evs from he)
  exact absurd hin (hl e ie)

theorem updUnits_same {o : Option Nat} {f : St → Val → Bool → N → St × N} (k : Kind) (val : Val) (vis now : Bool)
    (hf : ∀ S key vis a, Pre o vis S a → Post o vis (els a) S (f S key vis a)) (env : List (Nat × Val)) :
    ∀ (us : N) (S : St), Pre o vis S us → S.env = env →
    (∀ u ∈ units us, u.1 ∈ k.wants val → ∀ S vis, Pre o vis S u.2.2 → S.env = env →
      Same S (f S u.1 vis u.2.2).1) → Same S (updUnits f k val vis now S us).1 := by
  intro us
  induction us with
  | unit key st a n _ ih =>
    intro S h hS hg
    obtain ⟨ha, hn, hd⟩ := h.unit
    have next : ∀ {S'}, Ext (els a) S S' → SInv S' → Same S S' →
        Same S (updUnits f k val vis now S' n).1 := fun h1 h2 h3 =>
      have hP := hn.step h1 h2 (fun e he he' => hd e he' he)
      h3.trans h1 (updUnits_ok k val vis now hf n _ hP).ext (ih _ hP (h1.env.trans hS)
        (fun u hu => hg u (List.mem_cons_of_mem _ hu)))
    by_cases hw : key ∈ k.wants val
    · have hga := hg (key, st, a) List.mem_cons_self hw
      by_cases hh : st = .held
      · subst hh
        have ha' : Pre o false S a := by simpa using ha
        have hA := hf S key false a ha'
        have hs := hga S false ha' hS
        cases hk : k.hides val key with
        | true => rw [updUnits_wait f k val vis now hw hk]; exact next hA.ext hA.inv hs
        | false =>
          rw [updUnits_show f k val vis now hw hk]
          cases vis with
          | false => exact next hA.ext hA.inv hs
          | true =>
            refine next hA.play.ext hA.play.inv (hs.trans hA.ext (B := els (f S key false a).2)
              (Ext.emit (fun ev hev => ?_)) (Same.emit _ (fun e ie hin => ?_)))
            · obtain ⟨x, hx, h | ⟨i, h⟩⟩ := playEvs_mem _ ev hev <;>
                (subst h; exact ⟨by simp, by simp, fun e he => (show x = e from he) ▸ hx⟩)
            · obtain ⟨x, hx, h | ⟨i, h⟩⟩ := playEvs_mem _ _ hin <;> simp at h
      · rw [updUnits_keep f k val vis now hw hh]
        rw [show (st != .held) = true by simpa using hh, Bool.and_true] at ha
        obtain ⟨h1, h2⟩ := ha.resumeSt (st := st)
        have hA := hf _ key vis a h1
        refine next (h2.trans hA.ext (fun _ h => .inl h) (fun _ h => .inl h)) hA.inv
          (Same.trans h2 hA.ext ?_ (hga _ vis h1 (h2.env.trans hS)))
        unfold St.resume
        split
        · split
          · exact Same.emit _ (by simp)
          · exact Same.refl _
        · exact Same.refl _
    · by_cases hl : ∃ ts, st = .leaving ts
      · obtain ⟨ts, rfl⟩ := hl
        rw [updUnits_leaving f k val vis now hw]
        exact next (Ext.refl _ _) h.inv (Same.refl _)
      · have hl : ∀ ts, st ≠ .leaving ts := fun ts h => hl ⟨ts, h⟩
        by_cases hr : removal vis now st a = []
        · rw [updUnits_drop f k val vis now hw hl hr]
          obtain ⟨hE, hI⟩ := emit_about h.inv ha.lt (gone_evs (els a))
          exact next hE hI (Same.emit _ (by simp))
        · rw [updUnits_pause f k val vis now hw hl hr]
          obtain ⟨hE, hI⟩ := emit_about h.inv ha.lt (outro_evs (A := els a) (ts := removal vis now st a)
            (fun x hx => (removal_mem hx).1))
          exact next hE hI (Same.emit _ (by simp))
  | _ => intro S _ _ _; unfold updUnits; exact Same.refl _

theorem upd_same (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat) (vis : Bool) (n : N), Pre o vis S n →
    NoRepl S.env P n → Same S (upd S path o vis P n).1 := by
  induction P with
  | nil => intro S path o vis n _ _; unfold upd; exact Same.refl _
  | el id dirs kt nt ihk ihn =>
    intro S path o vis n hP h
    cases n with
    | el e r w a b =>
      have hn2 := List.nodup_append.1 (List.nodup_cons.1 hP.nodup).2
      have hPa : Pre o vis S a := ⟨hP.inv, hn2.1, fun x hx => hP.lt x (by simp [els, hx]),
        fun x hx => hP.ok x (by simp [items, hx]), hP.blk.1⟩
      have hPb : Pre o vis S b := ⟨hP.inv, hn2.2.1, fun x hx => hP.lt x (by simp [els, hx]),
        fun x hx => hP.ok x (by simp [items, hx]), hP.blk.2⟩
      have hA := upd_ok kt S path o vis a hPa
      have hPb' := hPb.step hA.ext hA.inv (fun x hx hx' => hn2.2.2 x hx' x hx rfl)
      exact (ihk S path o vis a hPa h.1).trans hA.ext (upd_ok nt _ path o vis b hPb').ext
        (ihn _ path o vis b hPb' (hA.ext.env ▸ h.2))
    | _ => unfold upd; exact Same.refl _
  | slot k v body nt ihb ihn =>
    intro S path o vis n hP h
    cases n with
    | slot k' b us n =>
      rw [upd_slot]
      dsimp only
      have hPu := hP.slot_units
      have hf : ∀ S' key vis' a, Pre (inner k' b o) vis' S' a → Post (inner k' b o) vis' (els a) S'
          (upd S' (ext k path key) (inner k' b o) vis' (body key) a) :=
        fun S' key vis' a h => upd_ok (body key) S' _ _ vis' a h
      have hU := updUnits_ok k (valOf S.env v) vis (atOnce k (valOf S.env v)) hf us S hPu
      have hs1 := updUnits_same k (valOf S.env v) vis (atOnce k (valOf S.env v)) hf S.env us S hPu rfl
        (fun u hu hw S' vis' h1 h2 => ihb u.1 S' _ _ vis' u.2.2 h1 (h2 ▸ h.2.1 u hu hw))
      have hV := units_ok path vis k b (valOf S.env v) (body := body)
        (fun key S path o vis n => upd_ok (body key) S path o vis n) hPu
      have hPn := hP.slot_next.step hV.ext hV.inv (fun x hx hx' => (List.nodup_append.1 hP.nodup).2.2 x hx' x hx rfl)
      have hB := upd_ok nt _ path o vis n hPn
      refine Same.trans hV.ext hB.ext ?_ (ihn _ path o vis n hPn (by rw [hV.ext.env]; exact h.2.2))
      have hC := newUnits_ok hU.inv path (inner k' b o) vis k b (valOf S.env v) body us
      refine Same.trans hU.ext hC.ext hs1 ?_
      -- the new units
      have hI := instKeys_ok (o := inner k' b o) (k.hides (valOf S.env v))
        (f := fun S' key => inst S' (ext k path key) (inner k' b o) (body key))
        (fun S' key h => inst_ok (body key) S' _ _ h) (missing k (valOf S.env v) us) _
        (hU.inv.withIe ((oldUnits S path (inner k' b o) vis k (valOf S.env v) body us).1.ie &&
          !quiet k b (valOf S.env v) us))
      intro evs he e ie hin
      have hhist : ∃ l, (newUnits (oldUnits S path (inner k' b o) vis k (valOf S.env v) body us) path (inner k' b o)
          vis k b (valOf S.env v) body us).1.hist = (instKeys (fun S' key => inst S' (ext k path key) (inner k' b o)
          (body key)) (k.hides (valOf S.env v)) { (oldUnits S path (inner k' b o) vis k (valOf S.env v) body us).1 with
            ie := (oldUnits S path (inner k' b o) vis k (valOf S.env v) body us).1.ie &&
              !quiet k b (valOf S.env v) us } (missing k (valOf S.env v) us)).1.hist ++ l ∧
          ∀ e ie, .create e ie ∉ l := by
        unfold newUnits
        cases vis with
        | false => exact ⟨[], by simp, by simp⟩
        | true =>
          refine ⟨_, rfl, fun e ie hin => ?_⟩
          obtain ⟨x, hx, h | ⟨i, h⟩⟩ := playEvs_mem _ _ hin <;> simp at h
      obtain ⟨l, hl, hl'⟩ := hhist
      obtain ⟨m, hm, _⟩ := hI.ext.evs
      have he' : (oldUnits S path (inner k' b o) vis k (valOf S.env v) body us).1.hist ++ m ++ l =
        (oldUnits S path (inner k' b o) vis k (valOf S.env v) body us).1.hist ++ evs :=
        (congrArg (· ++ l) hm).symm.trans (hl.symm.trans he)
      rw [List.append_assoc] at he'
      obtain rfl := List.append_cancel_left he'
      rcases List.mem_append.1 hin with hin | hin
      · rcases hI.made m hm _ hin with ⟨_, hc⟩ | ⟨_, hc⟩ <;> simp only [Ev.create.injEq, reduceCtorEq] at hc
        rw [hc.2, h.1, Bool.not_false, Bool.and_true]
        rfl
      · exact absurd hin (hl' e ie)
    | _ => unfold upd; exact Same.refl _

/-- **transition.intro.after-mount**: IntrosEnabled is true between the operations, whatever the option of
    `mount` or `hydrate` was; so every element that a flush creates and that is in the document after it was
    created while IntrosEnabled was true, except in a flush in which a `<svelte:element>` replaces its
    element (`svelte_element_replace`) or the rest of the initial render appears (`async_initial`); for the
    other units that such a flush adds `unit_added` has the same; and it plays its intros by the rule of `intro_plays`. -/
theorem after_mount {P : T} {W : World} (h : Reach P W) :
    W.S.ie = true ∧ ∀ ws, NoRepl (ws ++ W.S.env) P W.tree → ∃ new,
      (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧ (∀ e ie, .create e ie ∈ new → ie = true) ∧
      ∀ e r b, (e, r, b) ∈ doc none (flush P W ws).tree → W.S.nE ≤ e → ∃ l1 l2,
        new = l1 ++ .create e true :: l2 ∧ ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ new ↔
          d.isIn = true ∧ (d.global = true ∨ ∀ c, b = some c → .ran c ∈ W.S.hist ++ l1)) := by
  refine ⟨h.inv.ie, fun ws hr => ?_⟩
  have hp := flush_post P h.inv ws
  have hs := upd_same P _ [] none true W.tree (h.inv.op (ws ++ W.S.env)) hr
  obtain ⟨new, hn, hloc⟩ := hp.ext.evs
  have hn' : (flush P W ws).S.hist = W.S.hist ++ .op :: new := by rw [hn]; simp [St.emit]
  have hie : ∀ e ie, .create e ie ∈ new → ie = true := fun e ie hin => (hs new hn e ie hin).trans h.inv.ie
  refine ⟨new, hn', hie, fun e r b he hlt => ?_⟩
  obtain ⟨h1, ie, h2, h3, tl, hh, h4, h5, h6, h7⟩ := intro_plays (h.flush ws) he
  -- the creation is in this flush
  rw [hn'] at hh
  have hnot : ∀ ie, .create e ie ∉ W.S.hist := fun ie hin =>
    absurd (h.inv.inv.bd _ hin e rfl) (Nat.not_lt.2 hlt)
  obtain ⟨l1, rfl, hl⟩ : ∃ l1, h1 = W.S.hist ++ .op :: l1 ∧
      new = l1 ++ .create e ie :: (h2 ++ .show e :: (h3 ++ tl)) := by
    rcases List.append_eq_append_iff.1 hh with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
    · cases m with
      | nil => simp at hm2
      | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at hm2
        exact ⟨m, by rw [hm1, hm2.1], hm2.2⟩
    · cases m with
      | nil => simp at hm2
      | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at hm2
        exact absurd (hm1 ▸ (by simp [hm2.1] : Ev.create e ie ∈ h1 ++ x :: m)) (hnot ie)
  have hie1 : ie = true := hie e ie (by rw [hl]; simp)
  subst hie1
  have htl : tl = [] := by
    rcases h5 with h5 | ⟨h4', h5⟩
    · exact h5
    · exact absurd rfl (hloc .op (by rw [hl, h5]; simp)).1
  subst htl
  refine ⟨l1, _, hl, fun i d hd => ?_⟩
  have hran : ∀ c, .ran c ∈ W.S.hist ++ .op :: l1 ↔ .ran c ∈ W.S.hist ++ l1 := by simp
  have hin : .intro e i ∈ new ↔ .intro e i ∈ h3 := by
    have h8 := h6 i
    simp only [List.mem_append, List.mem_cons, not_or] at h8
    rw [hl]
    simp [h8.1.2.2, h8.2]
  obtain ⟨g1, g2⟩ := h7 i d hd
  simp only [hran, true_and] at g1 g2
  rw [hin]
  refine ⟨fun hi => ?_, fun hc => List.count_pos_iff.1 (by have := g1 hc; omega)⟩
  exact Classical.byContradiction fun hc => g2 hc hi

/-! ## Content that waits for a promise -/

/-- **transition.intro.async**: an element that `mount` or `hydrate` created with the option `intro` (after its
    default), in the document at once or later, when a promise has settled. As long as it is not in the
    document, no intro of it has started. In every later state in which it is in the document, its
    intros started when it got there by the rule of `intro_plays` with IntrosEnabled equal to the
    option: with the value false, none. -/
theorem intro_async {P : T} {env : List (Nat × Val)} {intro : Bool} {W : World}
    (h : Run P (start P env intro) W) {e : Nat} (he : e ∈ els (start P env intro).tree) (hin : e ∈ els W.tree) :
    ((∀ r b, (e, r, b) ∉ doc none W.tree) → .show e ∉ W.S.hist ∧ ∀ i, .intro e i ∉ W.S.hist) ∧
    ∀ r b, (e, r, b) ∈ doc none W.tree → ∃ h1 h2 h3 tl,
      W.S.hist = h1 ++ .create e intro :: (h2 ++ .show e :: (h3 ++ tl)) ∧ .op ∉ h3 ∧
      (tl = [] ∨ ∃ h4, tl = .op :: h4) ∧ (∀ i, .intro e i ∉ h1 ++ h2) ∧
      ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ h3 ↔
        intro = true ∧ d.isIn = true ∧ (d.global = true ∨ ∀ c, b = some c → .ran c ∈ h1)) := by
  have hr : Reach P W := ⟨env, intro, h⟩
  refine ⟨fun hno => ?_, fun r b hd => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := item_of_mem_els hin none true
    have hv : x.vis = false := by
      cases hv : x.vis with
      | false => rfl
      | true => exact absurd ((mem_doc _ _ _ _ _).2 ⟨x.w, by cases x; cases hv; exact hx⟩) (hno x.r x.o)
    obtain ⟨_, _, _, _, _, _, hm⟩ := (OK.of_hid hv).1 (hr.inv.ok x hx)
    exact ⟨fun h => hm _ h rfl, fun i h => hm _ h rfl⟩
  · obtain ⟨h1, ie, h2, h3, tl, hh, h4, h5, h6, h7⟩ := intro_plays hr hd
    -- the creation is in the history of the start
    have hc : .create e intro ∈ (start P env intro).S.hist := by
      obtain ⟨x, hx, rfl⟩ := item_of_mem_els he none true
      have hok := (start_inv P env intro).ok x hx
      have : ∃ ie, .create x.e ie ∈ (start P env intro).S.hist := by
        cases hv : x.vis with
        | true =>
          obtain ⟨_, h1, ie, h2, w, h3, tl, hh, _⟩ := (OK.of_vis hv).1 hok
          exact ⟨ie, by rw [hh]; simp⟩
        | false =>
          obtain ⟨h1, ie, h2, hh, _⟩ := (OK.of_hid hv).1 hok
          exact ⟨ie, by rw [hh]; simp⟩
      obtain ⟨ie, h⟩ := this
      exact (start_intros P env intro).1 x.e ie h ▸ h
    obtain ⟨l, l', hl⟩ := List.append_of_mem (h.hist (start_inv P env intro) _ hc)
    obtain ⟨_, rfl, _⟩ := hr.inv.inv.unique hh hl
    refine ⟨h1, h2, h3, tl, hh, h4, h5, h6, fun i d hd => ⟨fun hi => ?_, fun hc => ?_⟩⟩
    · exact Classical.byContradiction fun hc => (h7 i d hd).2 hc hi
    · exact List.count_pos_iff.1 (by have := (h7 i d hd).1 hc; omega)

/-- The elements of content that are in none of its units: they stay as long as the content does. -/
def fixed : N → List Nat
  | .el e _ _ a b => e :: (fixed a ++ fixed b)
  | .slot _ _ _ n => fixed n
  | _ => []

theorem fixed_shown (n : N) : fixed (shown n) = fixed n := by
  induction n <;> simp_all [fixed, shown]

theorem fixed_endL (xs : List (Nat × Nat)) {P : T} : ∀ {n : N}, Fits P n → fixed (endL xs n).2 = fixed n := by
  induction P with
  | nil => intro n h; obtain rfl := h; rfl
  | el id dirs kt nt ihk ihn =>
    intro n h
    cases n with
    | el e r w a b => simp only [endL, fixed, ihk h.2.2.1, ihn h.2.2.2]
    | _ => exact h.elim
  | slot k v body nt ihb ihn =>
    intro n h
    cases n with
    | slot k' b us n => simp only [endL, fixed, ihn h.2.2.2]
    | _ => exact h.elim

theorem fixed_upd (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat) (vis : Bool) (n : N),
    fixed (upd S path o vis P n).2 = fixed n := by
  induction P with
  | nil => intro S path o vis n; unfold upd; rfl
  | el id dirs kt nt ihk ihn =>
    intro S path o vis n
    cases n with
    | el e r w a b => unfold upd; simp only [fixed, ihk, ihn]
    | _ => unfold upd; rfl
  | slot k v body nt ihb ihn =>
    intro S path o vis n
    cases n with
    | slot k' b us n => unfold upd; simp only [fixed, ihn]
    | _ => unfold upd; rfl

/-- These elements are in the document when the content is. -/
theorem fixed_doc (n : N) : ∀ (o : Option Nat), ∀ e ∈ fixed n, ∃ r c, (e, r, c) ∈ doc o n := by
  induction n with
  | el e' r w a b iha ihb =>
    intro o e he
    simp only [fixed, List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact ⟨r, o, by simp [doc]⟩
    · obtain ⟨r, c, h⟩ := iha o e he; exact ⟨r, c, by simp [doc, h]⟩
    · obtain ⟨r, c, h⟩ := ihb o e he; exact ⟨r, c, by simp [doc, h]⟩
  | slot k b us n _ ihb =>
    intro o e he
    obtain ⟨r, c, h⟩ := ihb o e he
    exact ⟨r, c, by simp [doc, h]⟩
  | _ => intro o e he; simp [fixed] at he

theorem doc_unit {o : Option Nat} {us : N} {u : Val × USt × N} (hu : u ∈ units us) (hs : u.2.1 ≠ .held)
    {x : Nat × Rec × Option Nat} (hx : x ∈ doc o u.2.2) : x ∈ doc o us := by
  induction us with
  | unit key st a n _ ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact List.mem_append_left _ (by rw [ite_eq_right hs]; exact hx)
    · exact List.mem_append_right _ (ih hu)
  | _ => simp [units] at hu

/-- What is in the document at a place is in the document. -/
theorem Place.doc {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n n' x x' : N}
    (h : Place env o t n n' o1 t1 x x') : ∀ y ∈ doc o1 x', y ∈ Pkg13Transitions08.doc o n' := by
  induction h with
  | here => exact fun _ h => h
  | kids _ ih => exact fun y h => List.mem_cons_of_mem _ (List.mem_append_left _ (ih y h))
  | next _ ih => exact fun y h => List.mem_cons_of_mem _ (List.mem_append_right _ (ih y h))
  | after _ ih => exact fun y h => List.mem_append_right _ (ih y h)
  | unit _ h2 _ _ ih => exact fun y h => List.mem_append_left _ (doc_unit h2 (by simp) (ih y h))

/-- An element of the content at a place is one of the whole content, with the same block around it. -/
theorem At.item {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env o t n o1 t1 x) : ∀ y ∈ items o1 true x, y ∈ items o true n := by
  induction h with
  | here => exact fun _ h => h
  | kids _ ih => exact fun y h => List.mem_cons_of_mem _ (List.mem_append_left _ (ih y h))
  | next _ ih => exact fun y h => List.mem_cons_of_mem _ (List.mem_append_right _ (ih y h))
  | after _ ih => exact fun y h => List.mem_append_right _ (ih y h)
  | unit h1 _ _ ih => exact fun y h => List.mem_append_left _ (item_unit h1 (ih y h))

/-- What a flush does to a unit at a place of the content. -/
theorem flush_unit {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat} {k : Kind}
    {v : Nat} {body : Val → T} {nt : T} {us n : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot k v body nt) (.slot k b us n)) {u : Val × USt × N}
    (hu : u ∈ units us) :
    ∃ (S2 : St) (F : St → Val → Bool → N → St × N) (us' n' : N),
      (∀ S key vis a, fixed (F S key vis a).2 = fixed a) ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot k v body nt) (.slot k b us n) (.slot k b us' n') ∧
      ∀ w ∈ units (updUnits F k (valOf (ws ++ W.S.env) v) true (atOnce k (valOf (ws ++ W.S.env) v)) S2
        (.unit u.1 u.2.1 u.2.2 .nil)).2, w ∈ units us' := by
  obtain ⟨S1, path1, A, l1, l2, h1, h2, h3, h4, _⟩ := flush_at h ws ha
  rw [upd_slot] at h1
  dsimp only at h1
  rw [h4] at h1
  obtain ⟨F, hF⟩ : ∃ F : St → Val → Bool → N → St × N, F = fun S' key vis' a =>
    upd S' (ext k path1 key) (inner k b o) vis' (body key) a := ⟨_, rfl⟩
  obtain ⟨S2, _, _, _, g4⟩ := updUnits_at k (valOf (ws ++ W.S.env) v) true (atOnce k (valOf (ws ++ W.S.env) v))
    (f := F) (o := inner k b o) (fun S' key vis' a hP => by rw [hF]; exact upd_ok (body key) S' _ _ vis' a hP)
    us S1 h2.slot_units _ hu
  refine ⟨S2, F, _, _, fun S key vis a => by rw [hF]; exact fixed_upd _ _ _ _ _ _, h1, fun w hw => ?_⟩
  refine (mem_units_append (chain_updUnits _ _ _ _ _ _ _)).2 (.inl ?_)
  have := g4 w hw
  rw [hF] at this
  exact this

/-- **transition.intro.async**, the promise settles: content that `mount`, `hydrate` or an update created and
    that waits for a promise is not created again when a flush has the value of the promise. Its elements, those
    that no unit in it could remove, are in the document after the flush; so the intros that `intro_async`
    states for the elements of the initial render are those of this flush. -/
theorem async_settled {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat}
    {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot .later v body nt) (.slot .later b us n))
    (hu : ([1], .held, a) ∈ units us) (hv : truthy (valOf (ws ++ W.S.env) v) = true) :
    ∀ e ∈ fixed a, e ∈ els W.tree ∧ .show e ∉ W.S.hist ∧ (∀ i, .intro e i ∉ W.S.hist) ∧
      ∃ r c, (e, r, c) ∈ doc none (flush P W ws).tree := by
  intro e he
  obtain ⟨r0, c0, hd⟩ := fixed_doc a (inner .later b o) e he
  obtain ⟨w, hw⟩ := (mem_doc _ _ _ _ _).1 hd
  have hea : e ∈ els a := mem_els_of_item hw
  have heW : e ∈ els W.tree := ha.sub e (List.mem_append_left _ (els_unit_sub hu e hea))
  obtain ⟨S2, F, us', n', hF, hp, hs⟩ := flush_unit h ws ha hu
  have hq : ∀ i, .show e ∉ W.S.hist ∧ .intro e i ∉ W.S.hist := by
    intro i
    obtain ⟨y, hy, hye⟩ := item_of_mem_els hea (inner .later b o) false
    have hyv : y.vis = false := items_false a _ y hy
    have h1 : y ∈ items (inner .later b o) true us := item_unit hu hy
    have h2 := ha.item y (List.mem_append_left _ h1)
    obtain ⟨_, _, _, _, _, _, hm⟩ := (OK.of_hid hyv).1 (h.inv.ok y h2)
    exact ⟨fun h => hm _ h hye.symm, fun h => hm _ h hye.symm⟩
  refine ⟨heW, (hq 0).1, fun i => (hq i).2, ?_⟩
  rw [updUnits_show F .later _ true _ (by simp [Kind.wants, hv]) (by simp [Kind.hides, hv])] at hs
  have h1 := hs _ List.mem_cons_self
  obtain ⟨r, c, h2⟩ := fixed_doc (shown (F S2 [1] false a).2) (inner .later b o) e (by rw [fixed_shown, hF]; exact he)
  exact ⟨r, c, hp.doc _ (List.mem_append_left _ (doc_unit h1 (by simp) (by simpa using h2)))⟩

/-! ## Units that are not scoping blocks -/

/-- The scoping block around a place of the content has completed its first run. -/
theorem At.done {P : T} {W : World} (h : Reach P W) {env : List (Nat × Val)} {o : Option Nat} {t : T} {x : N}
    (ha : At env none P W.tree o t x) : ∀ b, o = some b → .ran b ∈ W.S.hist := fun b hb =>
  (h.inv.inv.ran b).1 (ha.ran h.inv.blk (by simp) b hb)

/-- **transition.intro.local.transparent**: a flush changes the snippet of a render tag, the component of a
    dynamic component, or the tag of a `<svelte:element>` that has no element (one that has is replaced,
    `svelte_element_replace`) at a place of the content whose innermost scoping block is `o`. This block has
    completed its first run, if there is one; the new content gets into the document, and the intros of
    the directives of the elements directly in it, those whose innermost scoping block is `o` too, play,
    local or global; for the other elements only the global ones do. -/
theorem intro_transparent {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat}
    {k : Kind} {v : Nat} {body : Val → T} {nt : T} {us n : N}
    (hk : k = .render ∨ k = .comp ∨ (k = .dyn ∧ ∀ u ∈ units us, u.2.1 ≠ .on))
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot k v body nt) (.slot k b us n))
    (hv : truthy (valOf (ws ++ W.S.env) v) = true) (hn : valOf (ws ++ W.S.env) v ∉ keys us) :
    (∀ c, o = some c → .ran c ∈ W.S.hist) ∧
    ∃ new us' n' a', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot k v body nt) (.slot k b us n) (.slot k b us' n') ∧
      (valOf (ws ++ W.S.env) v, .on, a') ∈ units us' ∧ Fits (body (valOf (ws ++ W.S.env) v)) a' ∧
      ∀ e r c, (e, r, c) ∈ doc o a' → .create e true ∈ new ∧ .show e ∈ new ∧
        ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ new ↔ d.isIn = true ∧ (d.global = true ∨ c = o)) := by
  refine ⟨ha.done h, ?_⟩
  have hw : valOf (ws ++ W.S.env) v ∈ k.wants (valOf (ws ++ W.S.env) v) := by
    rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> simp [Kind.wants, hv]
  have hh : k.hides (valOf (ws ++ W.S.env) v) (valOf (ws ++ W.S.env) v) = false := by
    rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> rfl
  have hr : quiet k b (valOf (ws ++ W.S.env) v) us = false := by
    rcases hk with rfl | rfl | ⟨rfl, hu⟩
    · rfl
    · rfl
    · refine Bool.or_eq_false_iff.2 ⟨?_, rfl⟩
      simp only [replaces, Bool.and_eq_false_iff, List.any_eq_false]
      refine .inr fun u hu' => ?_
      simp [hu u hu']
  have hi : inner k b o = o := by rcases hk with rfl | rfl | ⟨rfl, _⟩ <;> rfl
  obtain ⟨new, us', n', a', h1, h2, h3, h4, _, h5⟩ := unit_added h ws ha hw hn hh
  rw [hi, hr] at h5
  refine ⟨new, us', n', a', h1, h2, h3, h4, fun e r c hd => ?_⟩
  obtain ⟨_, j1, j2, j3⟩ := h5 e r c hd
  exact ⟨j1, j2, fun i d hd => by rw [j3 i d hd]; simp⟩

/-! ## Elements of svelte:element -/

/-- **transition.svelte-element.replace**: a flush changes the tag of a `<svelte:element>` from the name
    `key` of its element to another name. The previous element and its content are destroyed in this flush
    and no outro of them starts; the new element and its content are created with IntrosEnabled false,
    get into the document, and no intro of them starts, local or global. (The hypothesis `hn`: no earlier
    element with the new name is still being removed.) -/
theorem svelte_element_replace {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat}
    {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot .dyn v body nt) (.slot .dyn b us n)) {key : Val}
    (hu : (key, .on, a) ∈ units us) (hv : truthy (valOf (ws ++ W.S.env) v) = true)
    (hne : valOf (ws ++ W.S.env) v ≠ key) (hn : valOf (ws ++ W.S.env) v ∉ keys us) :
    ∃ new us' n' a', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      (∀ e ∈ els a, .gone e ∈ new ∧ e ∉ els (flush P W ws).tree ∧ ∀ i, .outro e i ∉ new) ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot .dyn v body nt) (.slot .dyn b us n)
        (.slot .dyn b us' n') ∧
      (valOf (ws ++ W.S.env) v, .on, a') ∈ units us' ∧ Fits (body (valOf (ws ++ W.S.env) v)) a' ∧
      ∀ e r c, (e, r, c) ∈ doc o a' → .create e false ∈ new ∧ .show e ∈ new ∧
        ∀ i d, r.dirs[i]? = some d → .intro e i ∉ new := by
  obtain ⟨new, _, _, h1, _, h2, _⟩ := unit_removed h ws ha hu (by simpa [Kind.wants, hv] using Ne.symm hne)
  obtain ⟨new', us', n', a', g1, g2, g3, g4, _, g5⟩ := unit_added h ws ha
    (key := valOf (ws ++ W.S.env) v) (by simp [Kind.wants, hv]) hn rfl
  obtain rfl : new = new' := by simpa using h1.symm.trans g1
  have hr : quiet .dyn b (valOf (ws ++ W.S.env) v) us = true := by
    refine Bool.or_eq_true_iff.2 (.inl ?_)
    simp only [replaces, atOnce, hv, Bool.and_eq_true, List.any_eq_true]
    exact ⟨by simp, _, hu, by simp [Ne.symm hne]⟩
  have hat : removal true (atOnce .dyn (valOf (ws ++ W.S.env) v)) .on a = [] := by simp [removal, atOnce, hv]
  rw [hr] at g5
  refine ⟨new, us', n', a', h1, fun e he => ?_, g2, g3, g4, fun e r c hd => ?_⟩
  · obtain ⟨j1, j2, j3⟩ := h2 hat e he
    exact ⟨j1, j2, fun i => (j3 i).2⟩
  · obtain ⟨_, j1, j2, j3⟩ := g5 e r c hd
    exact ⟨j1, j2, fun i d hd hin => by simpa using ((j3 i d hd).1 hin).1⟩

/-- The outros of a removal are of TransitionsOf (sec-transitionsof): directives with an outro of elements
    that are in the document, global or with the innermost scoping block of the unit. -/
theorem outs_doc {o : Option Nat} (n : N) : ∀ (dir : Bool) (c : Option Nat), (dir = true → c = o) →
    ∀ e i, (e, i) ∈ tOf (·.isOut) dir n → ∃ r c', (e, r, c') ∈ doc c n ∧ ∃ d, r.dirs[i]? = some d ∧
      d.isOut = true ∧ (d.global = true ∨ c' = o) := by
  induction n with
  | nil => simp [tOf]
  | el e' r w a b iha ihb =>
    intro dir c hc e i hin
    simp only [tOf, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq] at hin
    rcases hin with ⟨j, ⟨hj, hd⟩, rfl, rfl⟩ | hin | hin
    · rw [List.getElem?_eq_getElem hj] at hd
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hd
      exact ⟨r, c, by simp [doc], _, List.getElem?_eq_getElem hj, hd.1, hd.2.imp id hc⟩
    · obtain ⟨r', c', h, h'⟩ := iha dir c hc e i hin; exact ⟨r', c', by simp [doc, h], h'⟩
    · obtain ⟨r', c', h, h'⟩ := ihb dir c hc e i hin; exact ⟨r', c', by simp [doc, h], h'⟩
  | slot k b us n iha ihb =>
    intro dir c hc e i hin
    rcases List.mem_append.1 hin with hin | hin
    · obtain ⟨r', c', h, h'⟩ := iha (dir && !k.scoping) (inner k b c) (fun hh => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
        simp [inner, hh.2, hc hh.1]) e i hin
      exact ⟨r', c', by simp [doc, h], h'⟩
    · obtain ⟨r', c', h, h'⟩ := ihb dir c hc e i hin; exact ⟨r', c', by simp [doc, h], h'⟩
  | unit key st a n iha ihb =>
    intro dir c hc e i hin
    rcases List.mem_append.1 hin with hin | hin
    · by_cases hs : st = .on
      · subst hs
        obtain ⟨r', c', h, h'⟩ := iha dir c hc e i (by simpa using hin)
        exact ⟨r', c', by simp [doc, h], h'⟩
      · simp [hs] at hin
    · obtain ⟨r', c', h, h'⟩ := ihb dir c hc e i hin; exact ⟨r', c', by simp [doc, h], h'⟩

/-- Every directive with an outro of the element of a `<svelte:element>` is among them. -/
theorem outs_own {id : Nat} {dirs : List UDir} {kt nt : T} {a : N} (h : Fits (.el id dirs kt nt) a) :
    ∃ e r w a1 a2, a = .el e r w a1 a2 ∧ e ∈ fixed a ∧
      ∀ i d, dirs[i]? = some d → d.isOut = true → (e, i) ∈ outs a := by
  cases a with
  | el e r w a b =>
    refine ⟨e, r, w, a, b, rfl, by simp [fixed], fun i d hd ho => ?_⟩
    have hd' : r.dirs[i]? = some d := by rw [h.2.1]; exact hd
    refine List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩)
    · exact List.mem_range.2 (List.getElem?_eq_some_iff.1 hd').1
    · rw [hd']; simp [ho]
  | _ => exact h.elim

/-- **transition.svelte-element.toggle**, a tag name to a nullish value: the unit of the element starts its
    outros, those of TransitionsOf, and exactly these; if there are none, the element and its content are
    destroyed at once, otherwise they stay, being removed until these outros have ended
    (`leaving_stays`, `leaving_ends`). -/
theorem svelte_element_hide {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat}
    {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot .dyn v body nt) (.slot .dyn b us n)) {key : Val}
    (hu : (key, .on, a) ∈ units us) (hv : truthy (valOf (ws ++ W.S.env) v) = false) :
    ∃ new us' n', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot .dyn v body nt) (.slot .dyn b us n)
        (.slot .dyn b us' n') ∧
      (∀ e ∈ els a, ∀ i, .outro e i ∈ new ↔ (e, i) ∈ outs a) ∧
      (outs a = [] → ∀ e ∈ els a, .gone e ∈ new ∧ e ∉ els (flush P W ws).tree) ∧
      (outs a ≠ [] → (key, .leaving (outs a), a) ∈ units us' ∧
        ∀ e ∈ els a, .gone e ∉ new ∧ e ∈ els (flush P W ws).tree) := by
  obtain ⟨new, us', n', h1, h2, h3, h4⟩ := unit_removed h ws ha hu (by simp [Kind.wants, hv])
  have hr : removal true (atOnce .dyn (valOf (ws ++ W.S.env) v)) .on a = outs a := by simp [removal, atOnce, hv]
  rw [hr] at h3 h4
  refine ⟨new, us', n', h1, h2, fun e he i => ?_, fun h0 e he => ⟨(h3 h0 e he).1, (h3 h0 e he).2.1⟩,
    fun h0 => ⟨(h4 h0).1, fun e he => ⟨((h4 h0).2 e he).1, ((h4 h0).2 e he).2.1⟩⟩⟩
  by_cases h0 : outs a = []
  · simp only [h0, List.not_mem_nil, iff_false]
    exact ((h3 h0 e he).2.2 i).2
  · exact (((h4 h0).2 e he).2.2 i).2

/-- A unit that is being removed stays in a flush that does not select its key again, with the outros that
    it waits for. -/
theorem leaving_stays {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat} {k : Kind}
    {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot k v body nt) (.slot k b us n)) {key : Val}
    {ts : List (Nat × Nat)} (hu : (key, .leaving ts, a) ∈ units us)
    (hw : key ∉ k.wants (valOf (ws ++ W.S.env) v)) :
    ∃ us' n', Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot k v body nt) (.slot k b us n)
      (.slot k b us' n') ∧ (key, .leaving ts, a) ∈ units us' := by
  obtain ⟨S2, F, us', n', _, hp, hs⟩ := flush_unit h ws ha hu
  rw [updUnits_leaving F k _ true _ hw] at hs
  exact ⟨us', n', hp, hs _ List.mem_cons_self⟩

theorem At.gone {env : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N} (xs : List (Nat × Nat))
    (h : At env o t n o1 t1 x) : ∀ ev ∈ (endL xs x).1, ev ∈ (endL xs n).1 := by
  induction h with
  | here => exact fun _ h => h
  | kids _ ih => exact fun ev h => List.mem_append_left _ (ih ev h)
  | next _ ih => exact fun ev h => List.mem_append_right _ (ih ev h)
  | after _ ih => exact fun ev h => List.mem_append_right _ (ih ev h)
  | @unit _ k _ _ _ b us n key a _ _ _ h1 _ _ ih =>
    intro ev h
    have h := ih ev h
    refine List.mem_append_left _ ?_
    clear ih
    induction us with
    | unit key' st a' n _ ih =>
      rcases List.mem_cons.1 h1 with h2 | h2
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl⟩ := h2
        exact List.mem_append_left _ h
      · simp only [endL]
        cases st with
        | leaving ts =>
          dsimp only
          split <;> exact List.mem_append_right _ (ih h2)
        | _ => exact List.mem_append_right _ (ih h2)
    | _ => simp [units] at h1

/-- The content at a place is that of the template for the values of the variables. -/
theorem At.full {env env' : List (Nat × Val)} {o o1 : Option Nat} {t t1 : T} {n x : N}
    (h : At env o t n o1 t1 x) : Fits t n → Full env' t n → Full env' t1 x := by
  induction h with
  | here => exact fun _ h => h
  | kids _ ih => exact fun hf h => ih hf.2.2.1 h.1
  | next _ ih => exact fun hf h => ih hf.2.2.2 h.2
  | after _ ih => exact fun hf h => ih hf.2.2.2 h.2.2
  | unit h1 _ _ ih => exact fun hf h => ih (hf.2.2.1 _ h1) (h.2.1 _ h1 (by simp)).2.2

theorem units_gone (xs : List (Nat × Nat)) {us : N} {key : Val} {ts : List (Nat × Nat)} {a : N}
    (hu : (key, .leaving ts, a) ∈ units us) (hx : ∀ x ∈ ts, x ∈ xs) :
    ∀ e ∈ els a, .gone e ∈ (endL xs us).1 := by
  induction us with
  | unit key' st a' n _ ih =>
    intro e he
    rcases List.mem_cons.1 hu with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      have : ts.filter (fun x => !xs.contains x) = [] := by
        simpa [List.filter_eq_nil_iff] using hx
      simp only [endL, ite_eq_left this]
      exact List.mem_append_left _ (List.mem_map_of_mem he)
    · simp only [endL]
      cases st with
      | leaving ts =>
        dsimp only
        split <;> exact List.mem_append_right _ (ih h1 e he)
      | _ => exact List.mem_append_right _ (ih h1 e he)
  | _ => simp [units] at hu

/-- When outros end, a unit that is being removed is destroyed with its elements if all the outros that it
    waited for have ended, and stays with the rest of them otherwise: its elements, those that no unit in
    it could remove, are still in the document. -/
theorem leaving_ends {P : T} {W : World} (h : Reach P W) (xs : List (Nat × Nat)) {env : List (Nat × Val)}
    {o b : Option Nat} {k : Kind} {v : Nat} {body : Val → T} {nt : T} {us n a : N}
    (ha : At env none P W.tree o (.slot k v body nt) (.slot k b us n)) {key : Val} {ts : List (Nat × Nat)}
    (hu : (key, .leaving ts, a) ∈ units us) :
    ((∀ x ∈ ts, x ∈ xs) → ∀ e ∈ els a, .gone e ∈ (ends W xs).S.hist ∧ e ∉ els (ends W xs).tree) ∧
    ((∃ x ∈ ts, x ∉ xs) → ∃ us' n' a', Place env none P W.tree (ends W xs).tree o (.slot k v body nt) (.slot k b us n)
        (.slot k b us' n') ∧ (key, .leaving (ts.filter (fun x => !xs.contains x)), a') ∈ units us' ∧
        ∀ e ∈ fixed a, ∃ r c, (e, r, c) ∈ doc none (ends W xs).tree) := by
  obtain ⟨hp, hf⟩ := ha.ends xs h.full.1
  constructor
  · intro hx e he
    have h1 : .gone e ∈ (endL xs (.slot k b us n)).1 := List.mem_append_left _ (units_gone xs hu hx e he)
    have hg : .gone e ∈ (ends W xs).S.hist :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (ha.gone xs _ h1))
    exact ⟨hg, (h.ends xs).inv.gone e hg⟩
  · rintro ⟨x, hx, hx'⟩
    obtain ⟨_, _, _, u4⟩ := units_endL xs hf.2.1
    have hm := u4 key ts a hu (fun h0 => by
      have := (List.filter_eq_nil_iff.1 h0) x hx
      simp [hx'] at this)
    refine ⟨_, _, _, hp, hm, fun e he => ?_⟩
    obtain ⟨r, c, h2⟩ := fixed_doc (endL xs a).2 (inner k b o) e
      (by rw [fixed_endL xs (hf.2.2.1 _ hu)]; exact he)
    exact ⟨r, c, hp.doc _ (List.mem_append_left _ (doc_unit hm (by simp) h2))⟩

/-- **transition.svelte-element.toggle**, a nullish value to a tag name: the element is created with
    IntrosEnabled true, and its intros and those of its content play as sec-intros specifies: for its own
    directives and those of the elements directly in it always, since the scoping block around the
    `<svelte:element>` has completed its first run, and for the others if they are global. -/
theorem svelte_element_show {P : T} {W : World} (h : Reach P W) (ws : List (Nat × Val)) {o b : Option Nat}
    {v : Nat} {body : Val → T} {nt : T} {us n : N}
    (ha : At (ws ++ W.S.env) none P W.tree o (.slot .dyn v body nt) (.slot .dyn b us n))
    (h0 : truthy (valOf W.S.env v) = false) (hv : truthy (valOf (ws ++ W.S.env) v) = true)
    (hn : valOf (ws ++ W.S.env) v ∉ keys us) :
    (∀ c, o = some c → .ran c ∈ W.S.hist) ∧
    ∃ new us' n' a', (flush P W ws).S.hist = W.S.hist ++ .op :: new ∧
      Place (ws ++ W.S.env) none P W.tree (flush P W ws).tree o (.slot .dyn v body nt) (.slot .dyn b us n)
        (.slot .dyn b us' n') ∧
      (valOf (ws ++ W.S.env) v, .on, a') ∈ units us' ∧ Fits (body (valOf (ws ++ W.S.env) v)) a' ∧
      ∀ e r c, (e, r, c) ∈ doc o a' → .create e true ∈ new ∧ .show e ∈ new ∧
        ∀ i d, r.dirs[i]? = some d → (.intro e i ∈ new ↔ d.isIn = true ∧ (d.global = true ∨ c = o)) := by
  refine intro_transparent h ws (.inr (.inr ⟨rfl, fun u hu hs => ?_⟩)) ha hv hn
  have := (ha.full h.full.1 h.full.2).2.1 u hu (by simp [hs])
  simp [Kind.wants, h0] at this

end SvelteRender.Pkg13Transitions08
