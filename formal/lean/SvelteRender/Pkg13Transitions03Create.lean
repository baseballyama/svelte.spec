/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: new content (sec-instantiatefragment,
  sec-maybescheduleintro) and the update of the blocks of a flush keep the invariant.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Tree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend tOfL tOfU truthy)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The elements of items. -/
def elsI (l : List It) : List Nat := l.flatMap (fun | .node iid _ => [iid] | .lv _ => [])

theorem mem_elsI {l : List It} {e : Nat} : e ∈ elsI l ↔ ∃ ms, .node e ms ∈ l := by
  unfold elsI
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨it, h, hm⟩
    cases it with
    | node iid ms => simp only [List.mem_singleton] at hm; subst hm; exact ⟨ms, h⟩
    | lv k => cases hm
  · rintro ⟨ms, h⟩; exact ⟨_, h, by simp⟩

/-- What an instantiation does: it appends elements and managers, all of new elements, to the state, and
    schedules intros of new managers. -/
structure New (u u' : UState F) (l : List It) (sch : List Nat) : Prop where
  env : u'.env = u.env
  runs : u'.runs = u.runs
  failed : u'.failed = u.failed
  mlen : u.mgrs.length ≤ u'.mgrs.length
  ilen : u.info.length ≤ u'.info.length
  old : ∀ m, m < u.mgrs.length → u'.mgrs[m]? = u.mgrs[m]?
  new : ∀ (m : Nat) (y : UMgr), u'.mgrs[m]? = some y → u.mgrs.length ≤ m → u.info.length ≤ y.el ∧ y.alive = true ∧
    y.cfg = none ∧ y.introRun = none ∧ y.outroRun = none ∧ y.el ∈ elsI l ∧ y.el ∈ u'.els
  els : ∀ e ∈ u.els, e ∈ u'.els
  nd : (mansI l).Nodup
  node : ∀ iid ms, .node iid ms ∈ l → u.info.length ≤ iid ∧ Gn u' iid ms ∧ ∀ m ∈ ms, u.mgrs.length ≤ m
  nolv : ∀ k, .lv k ∉ l
  sch : ∀ m ∈ sch, m ∈ mansI l

theorem New.nil {u u' : UState F} (h1 : u'.env = u.env) (h2 : u'.runs = u.runs) (h3 : u'.failed = u.failed)
    (h4 : u'.mgrs = u.mgrs) (h5 : u'.info = u.info) (h6 : u'.els = u.els) : New u u' [] [] :=
  ⟨h1, h2, h3, by rw [h4]; exact Nat.le_refl _, by rw [h5]; exact Nat.le_refl _, fun m _ => by rw [h4],
    fun m y hy hl => absurd (List.getElem?_eq_some_iff.mp hy).1 (Nat.not_lt.mpr (by rw [h4]; exact hl)),
    fun e h => by rw [h6]; exact h, by simp [mansI], fun _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem Gn.next {u u' : UState F} {l : List It} {sch : List Nat} (h : New u u' l sch) {iid : Nat} {ms : List Nat}
    (g : Gn u iid ms) : Gn u' iid ms := by
  obtain ⟨g1, g2, g3⟩ := g
  refine ⟨Nat.lt_of_lt_of_le g1 h.ilen, fun m hm => ?_, fun m y hy ha he => ?_⟩
  · obtain ⟨y, a, b⟩ := g2 m hm
    exact ⟨y, by rw [h.old m (List.getElem?_eq_some_iff.mp a).1]; exact a, b⟩
  · by_cases hl : m < u.mgrs.length
    · rw [h.old m hl] at hy; exact g3 m y hy ha he
    · have := (h.new m y hy (Nat.not_lt.mp hl)).1; omega

theorem New.seq {u1 u2 u3 : UState F} {a b : List It} {s t : List Nat} (h1 : New u1 u2 a s) (h2 : New u2 u3 b t) :
    New u1 u3 (a ++ b) (s ++ t) := by
  have hlt : ∀ m ∈ mansI a, m < u2.mgrs.length := by
    intro m hm
    obtain ⟨iid, ms, h, hm⟩ := mem_mansI.mp hm
    obtain ⟨y, e, _⟩ := (h1.node iid ms h).2.1.2.1 m hm
    exact (List.getElem?_eq_some_iff.mp e).1
  refine ⟨h2.env.trans h1.env, h2.runs.trans h1.runs, h2.failed.trans h1.failed, Nat.le_trans h1.mlen h2.mlen,
    Nat.le_trans h1.ilen h2.ilen, fun m hm => (h2.old m (Nat.lt_of_lt_of_le hm h1.mlen)).trans (h1.old m hm),
    fun m y hy hl => ?_, fun e he => h2.els e (h1.els e he), ?_, fun iid ms h => ?_, fun k h => ?_, fun m hm => ?_⟩
  · by_cases hl2 : m < u2.mgrs.length
    · rw [h2.old m hl2] at hy
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1.new m y hy hl
      obtain ⟨ms, h⟩ := mem_elsI.mp a6
      exact ⟨a1, a2, a3, a4, a5, mem_elsI.mpr ⟨ms, List.mem_append_left _ h⟩, h2.els _ a7⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h2.new m y hy (Nat.not_lt.mp hl2)
      obtain ⟨ms, h⟩ := mem_elsI.mp a6
      exact ⟨Nat.le_trans h1.ilen a1, a2, a3, a4, a5, mem_elsI.mpr ⟨ms, List.mem_append_right _ h⟩, a7⟩
  · rw [mansI_append, List.nodup_append]
    refine ⟨h1.nd, h2.nd, fun m hm m' hm' e => ?_⟩
    subst e
    obtain ⟨iid, ms, h, hm'⟩ := mem_mansI.mp hm'
    have := (h2.node iid ms h).2.2 m hm'
    have := hlt m hm; omega
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨g1, g2, g3⟩ := h1.node iid ms h
      exact ⟨g1, g2.next h2, g3⟩
    · obtain ⟨g1, g2, g3⟩ := h2.node iid ms h
      exact ⟨Nat.le_trans h1.ilen g1, g2, fun m hm => Nat.le_trans h1.mlen (g3 m hm)⟩
  · exact (List.mem_append.mp h).elim (h1.nolv k) (h2.nolv k)
  · rw [mansI_append]
    exact List.mem_append.mpr ((List.mem_append.mp hm).imp (h1.sch m) (h2.sch m))

/-- A new element with the managers of its directives (sec-createtransitionmanager). -/
theorem new_el {u : UState F} (hu : ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → y.el < u.info.length)
    (id : Nat) (path : List Nat) (td : Option Nat) (dirs : List UDir) (inn : Option Bool) :
    let a := MotionU.newEl u id path td
    let b := MotionU.newMgrs a.1 a.2 dirs inn
    New u b.1 [.node a.2 b.2.1] b.2.2 := by
  intro a b
  have hget : ∀ (m : Nat) (y : UMgr), b.1.mgrs[m]? = some y → u.mgrs.length ≤ m →
      m < u.mgrs.length + dirs.length ∧ y.el = u.info.length ∧ y.alive = true ∧ y.cfg = none ∧ y.introRun = none ∧ y.outroRun = none := by
    intro m y hy hl
    have hy : (u.mgrs ++ dirs.map (fun d => (⟨u.info.length, d, true, none, none, none⟩ : UMgr)))[m]? = some y := hy
    have hlt := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.getElem?_append_right hl, List.getElem?_map] at hy
    cases hd : dirs[m - u.mgrs.length]? with
    | none => rw [hd] at hy; cases hy
    | some d => rw [hd] at hy; cases hy; exact ⟨by simpa using hlt, rfl, rfl, rfl, rfl, rfl⟩
  have hms : ∀ m, m ∈ b.2.1 ↔ u.mgrs.length ≤ m ∧ m < u.mgrs.length + dirs.length := by
    intro m
    show m ∈ (List.range dirs.length).map (· + u.mgrs.length) ↔ _
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, h, rfl⟩; omega
    · intro h; exact ⟨m - u.mgrs.length, by omega, by omega⟩
  have hman : mansI [.node a.2 b.2.1] = b.2.1 := by simp [mansI, It.ms]
  have hold : ∀ m, m < u.mgrs.length → b.1.mgrs[m]? = u.mgrs[m]? := fun m hm => List.getElem?_append_left hm
  have hinf : b.1.info.length = u.info.length + 1 := by
    show (u.info ++ [(id, path, td)]).length = _; simp
  refine ⟨rfl, rfl, rfl, ?_, by omega, hold, fun m y hy hl => ?_, fun e he => List.mem_append_left _ he, ?_, fun iid ms h => ?_,
    fun k h => by simp at h, fun m hm => ?_⟩
  · show _ ≤ (u.mgrs ++ _).length; simp
  · obtain ⟨_, h1, h2, h3, h4, h5⟩ := hget m y hy hl
    refine ⟨Nat.le_of_eq h1.symm, h2, h3, h4, h5, mem_elsI.mpr ⟨b.2.1, by rw [h1]; exact List.mem_singleton.mpr rfl⟩, ?_⟩
    rw [h1]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [hman]
    show ((List.range dirs.length).map (· + u.mgrs.length)).Nodup
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp (fun h e => h (by omega))
  · simp only [List.mem_singleton, It.node.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, ⟨by rw [hinf]; exact Nat.lt_succ_self _, fun m hm => ?_, fun m y hy ha he => ?_⟩, fun m hm => ((hms m).mp hm).1⟩
    · obtain ⟨h1, h2⟩ := (hms m).mp hm
      have hl : m < b.1.mgrs.length := by show m < (u.mgrs ++ _).length; simpa using h2
      obtain ⟨_, h3, h4, _⟩ := hget m _ (List.getElem?_eq_getElem hl) h1
      exact ⟨_, List.getElem?_eq_getElem hl, h3, h4⟩
    · by_cases hl : m < u.mgrs.length
      · rw [hold m hl] at hy
        have := hu m y hy
        have he : y.el = u.info.length := he
        omega
      · exact (hms m).mpr ⟨Nat.not_lt.mp hl, (hget m y hy (Nat.not_lt.mp hl)).1⟩
  · rw [hman]
    have hm : m ∈ ((List.range dirs.length).filter _).map (· + u.mgrs.length) := hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp (List.mem_filter.mp hk).1
    exact (hms _).mpr ⟨by omega, by omega⟩

theorem Bnd.next {u u' : UState F} {l : List It} {s : List Nat} (h : New u u' l s) (b : Bnd u) : Bnd u' := by
  intro m y hy
  by_cases hl : m < u.mgrs.length
  · rw [h.old m hl] at hy; exact Nat.lt_of_lt_of_le (b m y hy) h.ilen
  · obtain ⟨_, _, _, _, _, h6, _⟩ := h.new m y hy (Nat.not_lt.mp hl)
    obtain ⟨ms, h7⟩ := mem_elsI.mp h6
    exact (h.node _ ms h7).2.1.1

variable (C : UCtx F)

/-- Instantiating content (sec-instantiatefragment). -/
theorem instL_new : ∀ (t : List UNode) (u : UState F) (inn : Option Bool) (path : List Nat), Bnd u →
    New u (MotionU.instL C u inn path t).1 (itsL (MotionU.instL C u inn path t).2.1) (MotionU.instL C u inn path t).2.2
  | [], u, inn, path, b => by simp only [MotionU.instL, itsL]; exact .nil rfl rfl rfl rfl rfl rfl
  | .el id dirs an td kids :: rest, u, inn, path, b => by
    have h1 := new_el b id path td dirs inn
    have h2 := instL_new kids _ inn path (b.next h1)
    have h3 := instL_new rest _ inn path ((b.next h1).next h2)
    have h := h1.seq (h2.seq h3)
    simp only [MotionU.instL, itsL]
    rw [← List.append_assoc] at h
    simpa [List.append_assoc] using h
  | .ifb id v kids :: rest, u, inn, path, b => by
    simp only [MotionU.instL, itsL]
    split
    · have h1 := instL_new kids u (some false) path b
      have h2 := instL_new rest _ inn path (b.next h1)
      have h := h1.seq h2
      simpa [itsU, lvI] using h
    · have h2 := instL_new rest u inn path b
      simpa [itsU] using h2
  | .keyb id v kids :: rest, u, inn, path, b => by
    simp only [MotionU.instL, itsL]
    have h1 := instL_new kids u (some false) (path ++ [(u.var v).headD 0]) b
    have h2 := instL_new rest _ inn path (b.next h1)
    have h := h1.seq h2
    simpa [itsU, lvI] using h
  | .each id v body :: rest, u, inn, path, b => by
    simp only [MotionU.instL, itsL]
    have key : ∀ (ks : List Nat) (acc : UState F × List IUnit × List Nat), New u acc.1 (itsU acc.2.1) acc.2.2 →
        New u (ks.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          let (S, us, xs) := acc
          let (S, a, ys) := MotionU.instL C S (some false) (path ++ [k]) body
          (S, us ++ [IUnit.mk [k] .on none a], xs ++ ys)) acc).1
          (itsU (ks.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          let (S, us, xs) := acc
          let (S, a, ys) := MotionU.instL C S (some false) (path ++ [k]) body
          (S, us ++ [IUnit.mk [k] .on none a], xs ++ ys)) acc).2.1)
          (ks.foldl (fun (acc : UState F × List IUnit × List Nat) k =>
          let (S, us, xs) := acc
          let (S, a, ys) := MotionU.instL C S (some false) (path ++ [k]) body
          (S, us ++ [IUnit.mk [k] .on none a], xs ++ ys)) acc).2.2 := by
      intro ks
      induction ks with
      | nil => exact fun _ h => h
      | cons k ks ih =>
        intro acc h
        obtain ⟨S, us, xs⟩ := acc
        rw [List.foldl_cons]
        apply ih
        have h1 := h.seq (instL_new body S (some false) (path ++ [k]) (b.next h))
        dsimp only
        rw [itsU_append]
        simpa [itsU, lvI] using h1
    have h1 := key (u.var v) (u, [], []) (by simp only [itsU]; exact .nil rfl rfl rfl rfl rfl rfl)
    have h2 := instL_new rest _ inn path (b.next h1)
    exact h1.seq h2
  | .dyn id v dirs td kids :: rest, u, inn, path, b => by
    simp only [MotionU.instL, itsL]
    split
    · have h1 := new_el b id (path ++ [(u.var v).headD 0]) td dirs inn
      have h2 := instL_new kids _ inn (path ++ [(u.var v).headD 0]) (b.next h1)
      have h3 := instL_new rest _ inn path ((b.next h1).next h2)
      have h := (h1.seq h2).seq h3
      simpa [itsU, itsL, lvI] using h
    · have h2 := instL_new rest u inn path b
      simpa [itsU] using h2
  | .later kids :: rest, u, inn, path, b => by
    simp only [MotionU.instL, itsL]
    have h2 := instL_new rest u inn path b
    simpa [itsU] using h2
  | .nested :: rest, u, inn, path, b => by
    simp only [MotionU.instL, itsL]
    have h1 : New u { u with ie := if C.restoreAfterNested then u.ie else true } [] [] := .nil rfl rfl rfl rfl rfl rfl
    have h2 := instL_new rest _ inn path (b.next h1)
    have h := h1.seq h2
    simpa [itsU] using h

variable {C}

/-- Creating content (sec-instantiatefragment) and inserting it. -/
theorem create_ok {C : Ctx F} {S : St F} (g : Good C S) (inn : Option Bool) (path : List Nat) (t : List UNode) :
    Good C (create C S inn path t).1 ∧ Up S (create C S inn path t).1 [] (itsL (create C S inn path t).2) ∧
      ∃ sch, (create C S inn path t).1.effs = S.effs ++ sch := by
  obtain ⟨I, hR, b⟩ := g
  have h := instL_new C.u t S.u inn path b
  unfold create
  dsimp only
  generalize MotionU.instL C.u S.u inn path t = r at h
  obtain ⟨u', l, sch⟩ := r
  dsimp only at h ⊢
  have hel : ∀ {e}, e ∈ elsI (itsL l) → e ∈ elsOf l := fun he => by
    obtain ⟨ms, h⟩ := mem_elsI.mp he; exact els_of_node h
  have hrun : ∀ {m r i}, lastRun S.hist m = some (r, i) → m < S.u.mgrs.length := by
    intro m r i hl
    have : ∀ {h : List Ev}, lastRun h m = some (r, i) → ∃ c, .run r m i c ∈ h := by
      intro h
      induction h with
      | nil => intro h; cases h
      | cons e h ih =>
        cases e with
        | run r' m' i' c =>
          simp only [lastRun]
          split
          · rename_i e; subst e; intro h; cases h; exact ⟨c, List.mem_cons_self ..⟩
          · intro h; obtain ⟨c, h⟩ := ih h; exact ⟨c, List.mem_cons_of_mem _ h⟩
        | _ => intro h; obtain ⟨c, h⟩ := ih h; exact ⟨c, List.mem_cons_of_mem _ h⟩
    obtain ⟨c, h⟩ := this hl
    exact (I.runs r m i c h).2
  have hold : ∀ {m : Nat} {y : UMgr}, S.u.mgrs[m]? = some y → u'.mgrs[m]? = some y := fun h' => by
    rw [h.old _ (List.getElem?_eq_some_iff.mp h').1]; exact h'
  have hm : ∀ {e' : Ev}, (∀ es ms, e' ≠ .insert es ms) → e' ∈ Ev.insert (elsOf l) sch :: S.hist → e' ∈ S.hist := by
    intro e' h h'
    rcases List.mem_cons.mp h' with h' | h'
    · exact absurd h' (h _ _)
    · exact h'
  have hnew : ∀ {m : Nat} {y : UMgr}, u'.mgrs[m]? = some y → S.u.mgrs[m]? = some y ∨ S.u.mgrs.length ≤ m := by
    intro m y hy
    by_cases hl : m < S.u.mgrs.length
    · rw [h.old m hl] at hy; exact .inl hy
    · exact .inr (Nat.not_lt.mp hl)
  have hti : ∀ it ∈ itsL l, G (St.mk u' S.ds S.loc (S.inserted ++ elsOf l) (.insert (elsOf l) sch :: S.hist)
      (S.effs ++ sch) S.tasks S.confs S.objs) it := by
    intro it hi
    cases it with
    | node iid ms => exact (h.node iid ms hi).2.1
    | lv k => exact absurd hi (h.nolv k)
  refine ⟨⟨?_, fun _ => trivial, b.next h⟩, ⟨⟨h.mlen, h.ilen, fun m y hy hl => ?_, fun m y hy hl => (h.new m y hy hl).1,
    fun hf => h.failed.symm.trans hf, fun _ m _ _ hn => hn, ⟨[_], rfl, by simp⟩, fun m hm => ?_⟩, ⟨h.nd, hti⟩, fun m hm => ?_, fun m hm => ?_, fun k hk => absurd hk (h.nolv k)⟩, sch, rfl⟩
  · constructor
    · exact ⟨trivial, hR _, I.valid⟩
    · intro v; have := I.env v; simp only [UState.var, h.env, valOf] at this ⊢; exact this
    · exact I.src
    · exact I.dinv
    · exact I.dasg
    · exact I.loc
    · intro m y hy
      rcases hnew hy with e | e
      · exact I.cfg m y e
      · rw [(h.new m y hy e).2.2.1]
        show none = cfgOf S.hist m
        cases hc : cfgOf S.hist m with
        | none => rfl
        | some c =>
          obtain ⟨c', h1, _⟩ := cfgOf_call hc
          obtain ⟨p, q, el, d, i, e'⟩ := I.valid.call_request h1
          obtain ⟨y', h2, _⟩ := I.reqs m el d i (by rw [e']; simp)
          have := (List.getElem?_eq_some_iff.mp h2).1; omega
    · exact I.nconfs
    · intro m c h; exact I.confs m c (hm (fun _ _ h => by cases h) h)
    · intro m c id' h; exact I.objs m c id' (hm (fun _ _ h => by cases h) h)
    · intro m el d i h'
      obtain ⟨y, h1, h2⟩ := I.reqs m el d i (hm (fun _ _ h => by cases h) h')
      exact ⟨y, hold h1, h2⟩
    · intro r m i cid h'
      obtain ⟨h1, h2⟩ := I.runs r m i cid (hm (fun _ _ h => by cases h) h')
      exact ⟨by simp only [h.runs]; exact h1, Nat.lt_of_lt_of_le h2 h.mlen⟩
    · intro r i c h'; simp only [h.runs]; exact I.defs r i c (hm (fun _ _ h => by cases h) h')
    · intro r x hx
      simp only [h.runs] at hx
      obtain ⟨m, cid, y, h1, h2, h3, h4, h5, h6⟩ := I.info r x hx
      exact ⟨m, cid, y, h1, List.mem_cons_of_mem _ h2, hold h3, h4, h5, h6⟩
    · intro r x m hx h1 h2 h3 h4 h5
      simp only [h.runs] at hx
      obtain ⟨g1, y, g2, g3⟩ := I.prog r x m hx h1 h2 h3 h4 h5
      exact ⟨g1, y, hold g2, g3⟩
    · intro m y r hy hr
      simp only [h.runs]
      rcases hnew hy with e | e
      · exact I.rr m y r e hr
      · obtain ⟨_, _, _, h1, h2, _⟩ := h.new m y hy e
        rw [h1, h2] at hr; exact hr.elim (fun h => by cases h) (fun h => by cases h)
    · refine Iff.trans (b := S.u.failed = false) (by show u'.failed = false ↔ _; rw [h.failed]) (I.nothrow.trans
        ⟨fun g m c h => g m c (hm (fun _ _ h => by cases h) h), fun g m c h => g m c (List.mem_cons_of_mem _ h)⟩)
    · intro m y hy ha
      simp only [St.inDoc, Bool.and_eq_true, List.contains_iff_mem]
      rcases hnew hy with e | e
      · have := I.doc m y e ha
        simp only [St.inDoc, Bool.and_eq_true, List.contains_iff_mem] at this
        exact ⟨h.els _ this.1, List.mem_append_left _ this.2⟩
      · obtain ⟨_, _, _, _, _, h6, h7⟩ := h.new m y hy e
        exact ⟨h7, List.mem_append_right _ (hel h6)⟩
    · intro m hm'
      rcases List.mem_append.mp hm' with hm' | hm'
      · obtain ⟨y, hy, h1, h2, es, ms, h3, h4⟩ := I.effs m hm'
        exact ⟨y, hold hy, h1, h2, es, ms, h3, h4.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
      · obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp (h.sch m hm')
        obtain ⟨_, h3, h4⟩ := h.node iid ms h1
        obtain ⟨y, h5, h6, h7⟩ := h3.2.1 m h2
        refine ⟨y, h5, h7, fun _ r hr => ?_, elsOf l, sch, by rw [h6]; exact els_of_node h1, .inl (List.mem_cons_self ..)⟩
        have := hrun (show lastRun S.hist m = _ from hr)
        have := h4 m h2; omega
    · intro hf
      obtain ⟨l1, l2⟩ := I.live (h.failed.symm.trans hf)
      refine ⟨fun es ms h m hm => ?_, fun es ms h m hm => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact .inl (List.mem_append_right _ hm)
        · rcases l1 es ms h m hm with h | ⟨el, d, h⟩
          · exact .inl (List.mem_append_left _ h)
          · exact .inr ⟨el, d, List.mem_cons_of_mem _ h⟩
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · rcases l2 es ms h m hm with h | ⟨el, d, h⟩
          · exact .inl h
          · exact .inr ⟨el, d, List.mem_cons_of_mem _ h⟩
    · intro t ht
      obtain ⟨x, m, cid, h1, h2, h3, h4, h5⟩ := I.tasks t ht
      exact ⟨x, m, cid, by simp only [h.runs]; exact h1, h2, List.mem_cons_of_mem _ h3, h4, h5⟩
    · exact I.tnd
  · have hy : u'.mgrs[m]? = some y := hy
    rw [h.old m hl] at hy
    exact ⟨y, hy, rfl, rfl, .inl rfl⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact .inl hm
    · obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp (h.sch m hm)
      exact .inr ((h.node iid ms h1).2.2 m h2)
  · obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
    exact .inr ((h.node iid ms h1).2.2 m h2)
  · rcases List.mem_append.mp hm with hm | hm
    · exact .inl hm
    · obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp (h.sch m hm)
      exact .inr ⟨h.sch m hm, (h.node iid ms h1).2.2 m h2⟩

theorem Good.groups {C : Ctx F} {S : St F} {l : List It} {n : Nat} (g : Good C S) (h : Pre S l) (hc : Cl l) :
    Good C { S with u := { S.u with ngroups := n } } ∧ Up S { S with u := { S.u with ngroups := n } } l l := by
  have fr : Fr S { S with u := { S.u with ngroups := n } } (fun _ => False) (fun _ => False) :=
    .of ⟨rfl, fun _ y h => ⟨y, h, rfl, rfl, rfl⟩⟩ rfl id rfl (p := []) rfl (by simp) (fun _ _ _ h => h)
  exact ⟨⟨g.1.ps (.of_eq rfl rfl rfl rfl rfl rfl rfl) (fun _ _ x x' h1 h2 h3 => by cases h1.symm.trans h2; exact h3), g.2.1, g.2.2⟩,
    fr.mono (fun _ h => h.elim) (fun _ => id), h.1.keep hc fr (fun _ _ => ⟨id, id⟩), fun _ => .inl, fun _ => .inl, hc⟩

theorem itsL_cons (i : INode) (is : List INode) : itsL (i :: is) = itsL [i] ++ itsL is := by
  cases i <;> simp [itsL]

/-- The update of the content of a component after a flush wrote variables. -/
theorem updL_ok {C : Ctx F} : ∀ (t : List UNode) (S : St F) (path : List Nat) (is : List INode), Good C S → Pre S (itsL is) →
    Good C (updL C S path t is).1 ∧ Up S (updL C S path t is).1 (itsL is) (itsL (updL C S path t is).2)
  | [], S, path, is, g, h => by rw [updL]; exact ⟨g, .refl h.1 (cl_itsL _)⟩
  | t :: ts, S, path, [], g, h => by
    have : updL C S path (t :: ts) [] = (S, []) := by cases t <;> simp [updL]
    rw [this]; exact ⟨g, .refl h.1 (cl_itsL _)⟩
  | t :: ts, S, path, i :: is, g, h => by
    rw [itsL_cons i is] at h ⊢
    have fin : ∀ (S1 : St F) (i' : INode), Good C S1 → Up S S1 (itsL [i]) (itsL [i']) →
        Good C (updL C S1 path ts is).1 ∧ Up S (updL C S1 path ts is).1 (itsL [i] ++ itsL is) (itsL (i' :: (updL C S1 path ts is).2)) := by
      intro S1 i' g1 u1
      obtain ⟨g2, u2⟩ := updL_ok ts S1 path is g1 (u1.next h (cl_itsL _))
      rw [itsL_cons i']
      exact ⟨g2, u1.seq h (cl_itsL _) u2⟩
    have h1 := h.left
    have same := fin S i g (.refl h1.1 (cl_itsL _))
    have slot : ∀ (sc : Bool) (us us' : List IUnit) (S1 : St F), i = .slot sc us → Good C S1 ∧ Up S S1 (itsU us) (itsU us') →
        Good C (updL C S1 path ts is).1 ∧ Up S (updL C S1 path ts is).1 (itsL [i] ++ itsL is) (itsL (.slot sc us' :: (updL C S1 path ts is).2)) := by
      intro sc us us' S1 e hh
      refine fin S1 (.slot sc us') hh.1 ?_
      rw [e]; simp only [itsL, List.append_nil]; exact hh.2
    have slotPre : ∀ {sc us}, i = .slot sc us → Pre S (itsU us) := by
      intro sc us e; rw [e] at h1; simpa [itsL] using h1
    cases t with
    | el id dirs an td kidsT =>
      cases i with
      | slot sc us => simp only [updL]; exact same
      | el iid ms kids =>
        simp only [updL]
        have e : ∀ k, itsL [.el iid ms k] = [.node iid ms] ++ itsL k := by intro k; simp [itsL]
        have h2 := h1; rw [e] at h2
        have hn : Pre S (itsL kids) := (Up.refl (S := S) h2.1.left (Cl.node _ _)).next h2 (cl_itsL _)
        obtain ⟨g2, u2⟩ := updL_ok kidsT S path kids g hn
        refine fin _ (.el iid ms (updL C S path kidsT kids).2) g2 ?_
        rw [e, e]
        exact (Up.refl (S := S) h2.1.left (Cl.node _ _)).seq h2 (Cl.node _ _) u2
    | ifb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        exact slot sc us _ _ rfl (blockUpd_ok (fun S k g => (by have := create_ok g (some true) path kidsT; exact ⟨this.1, this.2.1⟩))
          (fun S k ks g h => updL_ok kidsT S path ks g h) g (slotPre rfl))
    | keyb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        exact slot sc us _ _ rfl (blockUpd_ok (fun S k g => (by have := create_ok g (some true) (path ++ [k.headD 0]) kidsT; exact ⟨this.1, this.2.1⟩))
          (fun S k ks g h => updL_ok kidsT S (path ++ [k.headD 0]) ks g h) g (slotPre rfl))
    | each id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        obtain ⟨g0, u0⟩ := g.groups (n := S.u.ngroups + 1) (slotPre rfl) (cl_itsU us)
        have h0 : Pre S (itsU us) := slotPre rfl
        obtain ⟨g2, u2⟩ := blockUpd_ok (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups)
          (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
          (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
          (fun S k g => (by have := create_ok g (some true) (path ++ [k.headD 0]) kidsT; exact ⟨this.1, this.2.1⟩))
          (fun S k ks g h => updL_ok kidsT S (path ++ [k.headD 0]) ks g h) g0 ⟨u0.ti, h0.2⟩
        exact slot sc us _ _ rfl ⟨g2, u0.trans (fun _ h => h) (fun _ h => h) u2⟩
    | dyn id v dirs td kids => cases i <;> simp only [updL] <;> exact same
    | later kids => cases i <;> simp only [updL] <;> exact same
    | nested => cases i <;> simp only [updL] <;> exact same

end SvelteRender.Pkg13Transitions03
