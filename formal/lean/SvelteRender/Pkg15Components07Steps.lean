/-
  Annex D.6 (SvelteRender), package 15-components-07: every step and every event preserves the invariant
  (`inv_step`, `inv_event`, `inv_reach`).
-/
import SvelteRender.Pkg15Components07Inv

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-! ## The context functions -/

/-- What a context function leaves as it is: the number of contexts and the current one. -/
structure Moves (x : Ctx) (y : Ctx) (born : List Nat) : Prop where
  maps : Maps y born
  len : y.recs.length = x.recs.length
  cur : y.cur = x.cur
  gp : ∀ i : Nat, (y.recs[i]?.map fun r : Rec => (r.given, r.parent)) = x.recs[i]?.map fun r : Rec => (r.given, r.parent)

theorem moves_refl {x : Ctx} {born : List Nat} (h : Maps x born) : Moves x x born := ⟨h, rfl, rfl, fun _ => rfl⟩

theorem moves_touch {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (hc : x.cur = some c) :
    Moves x { x with recs := setMap x.recs c (mapOf x.recs c) } (touch x born) :=
  ⟨maps_touch h hc, by simp [setMap], rfl, fun i => setMap_gp _ _ i _⟩

theorem query_moves {x : Ctx} {born : List Nat} (h : Maps x born) (hl : ∀ i, x.cur = some i → i < x.recs.length)
    (q : Query) : Moves x (query x q).1 (touch x born) := by
  cases hc : x.cur with
  | none =>
    rw [touch_none hc]
    cases q <;> simp only [query, Ctx.get, Ctx.has, Ctx.all, getMap_none hc] <;> exact moves_refl h
  | some c =>
    cases q with
    | get k => simp only [query]; rw [get_closed h hc (hl c hc)]; exact moves_touch h hc
    | has k => simp only [query]; rw [has_closed h hc (hl c hc)]; exact moves_touch h hc
    | all => simp only [query]; rw [all_closed h hc (hl c hc)]; exact moves_touch h hc

/-- `setContext` in closed form (sec-setcontext). -/
theorem setContext_closed (cfg : Cfg) {s : St} (h : Maps s.x s.born) {c : Nat} (hc : s.x.cur = some c)
    (hl : c < s.x.recs.length) (k v : Val) : setContext cfg s k v =
      if cfg.async && (s.isInit c || s.run.isSome) then
        ({ s.x with recs := setMap s.x.recs c (mapOf s.x.recs c) }, .err "set_context_after_init")
      else ({ s.x with recs := setMap s.x.recs c (cset (canon k) v (mapOf s.x.recs c))
                       sets := s.x.sets ++ [(c, k, v)] }, .val v) := by
  simp only [setContext, getMap_eq h.wf hc hl, set_closed h hc hl]

theorem set_moves (cfg : Cfg) {s : St} (h : Maps s.x s.born) (hl : ∀ i, s.x.cur = some i → i < s.x.recs.length)
    (k v : Val) : Moves s.x (setContext cfg s k v).1 (touch s.x s.born) := by
  cases hc : s.x.cur with
  | none => simp only [setContext, getMap_none hc, touch_none hc]; exact moves_refl h
  | some c =>
    rw [setContext_closed cfg h hc (hl c hc)]
    split
    · exact moves_touch h hc
    · exact ⟨maps_set h hc (hl c hc) k v, by simp [setMap], rfl, fun i => setMap_gp _ _ i _⟩

/-! ## The invariant from its parts -/

section parts
variable {x : Ctx} {born : List Nat} {runes ini : List Bool} {home : List (Option Nat)} {rs : List Reac}
  {deferred : List Deferred} {legacy : List (Nat × LKind × Clo)} {waiting : List (Nat × List Stmt × Env)}
  {handlers : List Clo} (h : Core x born runes ini home rs deferred legacy waiting handlers)
include h

theorem core_moves {y : Ctx} {born' : List Nat} (m : Moves x y born') :
    Core y born' runes ini home rs deferred legacy waiting handlers :=
  ⟨m.maps, by rw [m.len]; exact h.lenR, by rw [m.len]; exact h.lenI, by rw [m.len]; exact h.lenH,
    by rw [m.len]; exact h.rs, h.defs, h.legs, by rw [m.len]; exact h.wait, h.hand⟩

theorem core_cur (c : Option Nat) : Core { x with cur := c } born runes ini home rs deferred legacy waiting handlers :=
  ⟨maps_cur h.maps c x.stack, h.lenR, h.lenI, h.lenH, h.rs, h.defs, h.legs, h.wait, h.hand⟩

theorem core_rs {rs' : List Reac} (hr : ∀ R ∈ rs', ROk x.recs.length R) :
    Core x born runes ini home rs' deferred legacy waiting handlers :=
  ⟨h.maps, h.lenR, h.lenI, h.lenH, hr, h.defs, h.legs, h.wait, h.hand⟩

theorem core_defs {d : List Deferred} (hd : ∀ a ∈ d, ∀ f ∈ a.fn, hostOk f.env (some a.ctx)) :
    Core x born runes ini home rs d legacy waiting handlers :=
  ⟨h.maps, h.lenR, h.lenI, h.lenH, h.rs, hd, h.legs, h.wait, h.hand⟩

theorem core_legs {l : List (Nat × LKind × Clo)} (hl : ∀ e ∈ l, hostOk e.2.2.env (some e.1)) :
    Core x born runes ini home rs deferred l waiting handlers :=
  ⟨h.maps, h.lenR, h.lenI, h.lenH, h.rs, h.defs, hl, h.wait, h.hand⟩

theorem core_ini {i : List Bool} (hi : i.length = ini.length) :
    Core x born runes i home rs deferred legacy waiting handlers :=
  ⟨h.maps, h.lenR, hi.trans h.lenI, h.lenH, h.rs, h.defs, h.legs, h.wait, h.hand⟩

theorem core_wait {w : List (Nat × List Stmt × Env)}
    (hw : ∀ e ∈ w, e.1 < x.recs.length ∧ hostOk e.2.2 (some e.1)) :
    Core x born runes ini home rs deferred legacy w handlers :=
  ⟨h.maps, h.lenR, h.lenI, h.lenH, h.rs, h.defs, h.legs, hw, h.hand⟩

theorem core_hand {l : List Clo} (hl : ∀ e ∈ l, e.env.host = none) :
    Core x born runes ini home rs deferred legacy waiting l :=
  ⟨h.maps, h.lenR, h.lenI, h.lenH, h.rs, h.defs, h.legs, h.wait, hl⟩

theorem core_enter (hl : ∀ i, x.cur = some i → i < x.recs.length) (g : Option (List (Val × Val))) (r : Bool)
    (f c : Option Nat) :
    Core { x with recs := x.recs ++ [⟨g, x.cur, g.map fun es => mapSets es []⟩], cur := c }
      (born ++ [x.sets.length]) (runes ++ [r]) (ini ++ [false]) (home ++ [f]) rs deferred legacy waiting handlers := by
  refine ⟨maps_push h.maps hl g c, by simp [h.lenR], by simp [h.lenI], by simp [h.lenH], ?_, h.defs, h.legs, ?_,
    h.hand⟩
  · intro R hR; exact rok_mono (by simp) (h.rs R hR)
  · intro w hw; exact ⟨by have := (h.wait w hw).1; simp; omega, (h.wait w hw).2⟩

end parts

theorem inv_of {s : St} {rs : List Reac}
    (core : Core s.x s.born s.runes s.inited s.home s.rs s.deferred s.legacy s.waiting s.handlers) (hx : Ext rs s.rs)
    (code : Code rs s.inited s.home s.code s.x.cur s.run s.eff) : Inv s := ⟨core, code_ext hx code⟩

/-- The current component context exists (sec-currentcomponentcontext). -/
theorem Inv.lt {s : St} (h : Inv s) : ∀ i, s.x.cur = some i → i < s.x.recs.length :=
  cur_lt h.core.lenI h.core.rs h.code.frames

theorem hostOk_none {e : Env} (h : e.host = none) (c : Option Nat) : hostOk e c := by
  intro b hb; rw [h] at hb; cases hb

theorem rs_append {n : Nat} {rs : List Reac} (h : ∀ R ∈ rs, ROk n R) {R : Reac} (hR : ROk n R) :
    ∀ Q ∈ rs ++ [R], ROk n Q := by
  intro Q hQ
  rcases List.mem_append.mp hQ with hQ | hQ
  · exact h Q hQ
  · rw [List.mem_singleton.mp hQ]; exact hR

/-- A new reaction (sec-createeffect). -/
theorem new_ok {s : St} (hl : ∀ i, s.x.cur = some i → i < s.x.recs.length) (k : Kind) {fn : List Clo}
    (hf : ∀ f ∈ fn, hostOk f.env s.x.cur) (tr : Bool) (p : Option Nat) :
    ROk s.x.recs.length { kind := k, ctx := s.x.cur, fn := fn, parent := p, track := tr } :=
  ⟨hl, hf, by simp⟩

theorem addDep_fixed (s : St) (d : Dep) : Ext s.rs (addDep s d).rs := by
  unfold addDep
  split
  · exact ext_refl _
  · exact ext_modify _ _ _ fun R => by split <;> rfl

theorem addDep_ok {n : Nat} {s : St} (h : ∀ R ∈ s.rs, ROk n R) (d : Dep) : ∀ R ∈ (addDep s d).rs, ROk n R := by
  unfold addDep
  split
  · exact h
  · exact rok_modify h _ _ fun R hR => by split <;> exact hR

theorem addDep_rs (s : St) (d : Dep) : addDep s d = { s with rs := (addDep s d).rs } := by
  unfold addDep; split <;> rfl

/-! ## Lifecycle functions -/

/-- What a statement that creates effects keeps. -/
structure Keeps (s s' : St) : Prop where
  core : Core s'.x s'.born s'.runes s'.inited s'.home s'.rs s'.deferred s'.legacy s'.waiting s'.handlers
  ext : Ext s.rs s'.rs
  x : s'.x = s.x
  inited : s'.inited = s.inited
  home : s'.home = s.home
  run : s'.run = s.run
  eff : s'.eff = s.eff

theorem userEffect_keeps {s : St} (h : Core s.x s.born s.runes s.inited s.home s.rs s.deferred s.legacy s.waiting
    s.handlers) (hl : ∀ i, s.x.cur = some i → i < s.x.recs.length) (k : Kind) {fn : List Clo}
    (hf : ∀ f ∈ fn, hostOk f.env s.x.cur) (tr : Bool) : Keeps s (userEffect s k fn tr) := by
  have hnew : Keeps s { create s k fn tr with dirty := true } :=
    ⟨core_rs h (rs_append h.rs (new_ok hl k hf tr _)), ext_append _ _, rfl, rfl, rfl, rfl, rfl⟩
  unfold userEffect
  split
  · exact ⟨h, ext_refl _, rfl, rfl, rfl, rfl, rfl⟩
  · next c hr hc =>
    split
    · exact hnew
    · refine ⟨core_defs h ?_, ext_refl _, rfl, rfl, rfl, rfl, rfl⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h.defs a ha
      · rw [List.mem_singleton.mp ha]; rw [hc] at hf; exact hf
  · exact hnew

theorem lifecycle_keeps {s : St} (cfg : Cfg) (h : Core s.x s.born s.runes s.inited s.home s.rs s.deferred s.legacy
    s.waiting s.handlers) (hl : ∀ i, s.x.cur = some i → i < s.x.recs.length) (k : Hook) {fn : Clo}
    (hf : hostOk fn.env s.x.cur) : Keeps s (lifecycle cfg s k fn).1 := by
  have hs : Keeps s s := ⟨h, ext_refl _, rfl, rfl, rfl, rfl, rfl⟩
  unfold lifecycle
  split
  · exact hs
  · split
    · exact hs
    · next c hc =>
      split
      · split
        · exact hs
        · exact userEffect_keeps h hl _ (by intro f hm; rw [List.mem_singleton.mp hm]; exact hf) _
      · refine ⟨core_legs h ?_, ext_refl _, rfl, rfl, rfl, rfl, rfl⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h.legs a ha
        · rw [List.mem_singleton.mp ha]; rw [hc] at hf; exact hf

/-- The state after a statement that `Keeps` and leaves the code `t`. -/
theorem inv_keeps {s s' : St} (h : Keeps s s') {t : List Instr}
    (hc : Code s.rs s.inited s.home t s.x.cur s.run s.eff) (b : Bool) (l : List (Nat × Out)) :
    Inv { s' with code := t, log := l, dirty := b } := by
  refine inv_of (rs := s.rs) h.core h.ext ?_
  show Code s.rs s'.inited s'.home t s'.x.cur s'.run s'.eff
  rw [h.x, h.inited, h.home, h.run, h.eff]; exact hc

/-! ## Statements -/

theorem quiet_kill (l : List Nat) : ∀ i ∈ l.map Instr.kill, i.quiet = true := by
  intro i hi; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; rfl

theorem quiet_refresh (l : List Nat) : ∀ i ∈ l.map Instr.refresh, i.quiet = true := by
  intro i hi; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; rfl

theorem quiet_begin (s : St) (r : Nat) : ∀ i ∈ begin s r, i.quiet = true := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact quiet_kill _ i hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl

theorem inv_exec (cfg : Cfg) {s : St} (h : Inv s) {a : Stmt} {e : Env} {t : List Instr}
    (hs : s.code = .stmt a e :: t) : Inv (exec cfg s e t a) := by
  obtain ⟨he, hc⟩ := code_stmt.mp (hs ▸ h.code)
  have hl := h.lt
  have hlog : ∀ (b : Bool) (l : List (Nat × Out)), Inv { s with code := t, log := l, dirty := b } := fun b l =>
    ⟨h.core, hc⟩
  cases a with
  | read l q =>
    have m := query_moves h.core.maps hl q
    refine ⟨core_moves h.core m, ?_⟩
    show Code s.rs s.inited s.home t (query s.x q).1.cur s.run s.eff
    rw [m.cur]; exact hc
  | set l k v =>
    have m := set_moves cfg h.core.maps hl k.val v.val
    refine ⟨core_moves h.core m, ?_⟩
    show Code s.rs s.inited s.home t (setContext cfg s k.val v.val).1.cur s.run s.eff
    rw [m.cur]; exact hc
  | hook l k fn => exact inv_keeps (lifecycle_keeps cfg h.core hl k (fn := ⟨fn, e⟩) he) hc _ _
  | say l => exact hlog _ _
  | state i =>
    simp only [exec]
    rw [addDep_rs]
    exact inv_of (rs := s.rs) (core_rs h.core (addDep_ok h.core.rs _)) (addDep_fixed _ _) hc
  | inc i => exact ⟨h.core, hc⟩
  | derived d fn =>
    exact inv_of (rs := s.rs) (core_rs h.core (rs_append h.core.rs
      (new_ok hl _ (by intro f hm; rw [List.mem_singleton.mp hm]; exact he) _ _))) (ext_append _ _) hc
  | use d =>
    simp only [exec]
    split
    · exact hlog _ _
    · exact ⟨h.core, (code_quiet_cons rfl).mpr ((code_quiet_cons rfl).mpr hc)⟩
  | effect k fn =>
    have hf : ∀ f ∈ [Clo.mk fn e], hostOk f.env s.x.cur := by
      intro f hm; rw [List.mem_singleton.mp hm]; exact he
    simp only [exec]
    split
    · refine ⟨h.core, ?_⟩
      show Code s.rs s.inited s.home (if _ then _ else _) s.x.cur s.run s.eff
      split
      · exact code_stmts he hc
      · exact hc
    · split
      · exact inv_keeps (userEffect_keeps h.core hl _ hf _) hc _ _
      · split
        · exact inv_of (rs := s.rs) (core_rs h.core (rs_append h.core.rs (new_ok hl _ hf _ _))) (ext_append _ _) hc
        · exact inv_of (rs := s.rs) (core_rs h.core (rs_append h.core.rs (new_ok hl _ hf _ _))) (ext_append _ _)
            ((code_quiet_cons rfl).mpr hc)
  | guard i odd body =>
    simp only [exec]
    split
    · refine ⟨h.core, ?_⟩
      show Code s.rs s.inited s.home (if _ then _ else _) s.x.cur s.run s.eff
      split
      · exact code_stmts he hc
      · exact hc
    · split
      · exact hlog _ _
      · next r hr =>
        have hcore := core_rs h.core (addDep_ok h.core.rs (.state i (s.states.getD i 0)))
        have hext := addDep_fixed s (.state i (s.states.getD i 0))
        rw [addDep_rs]
        split
        · refine inv_of (rs := s.rs) (core_rs hcore (rs_append (addDep_ok h.core.rs _)
            (new_ok (s := { s with rs := _ }) hl _ (by simp) _ _))) (ext_trans hext (ext_append _ _)) ?_
          refine code_stmts he ⟨⟨rfl, ?_⟩, ?_, ?_⟩
          · exact hc.frames
          · exact hc.unfinished
          · exact hc.desc
        · exact inv_of (rs := s.rs) hcore hext ((code_quiet_cons rfl).mpr hc)
        · exact inv_of (rs := s.rs) hcore hext hc
  | teardown fn =>
    simp only [exec]
    split
    · exact hlog _ _
    · refine inv_of (rs := s.rs) (core_rs h.core (rok_modify h.core.rs _ _ fun R hR => ⟨hR.1, hR.2.1, ?_⟩))
        (ext_modify _ _ _ fun R => rfl) hc
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hR.2.2 f hf
      · rw [List.mem_singleton.mp hf]; rfl
  | call fn => exact ⟨h.core, code_stmts he hc⟩
  | handler fn =>
    refine ⟨core_hand h.core ?_, hc⟩
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h.core.hand f hf
    · rw [List.mem_singleton.mp hf]; rfl
  | await => exact hlog _ _
  | comp runes script template children =>
    refine ⟨core_enter h.core hl none runes s.eff (some s.x.recs.length), ?_⟩
    have hi := code_init hc (h.core.lenH.trans h.core.lenI.symm)
    rw [h.core.lenI] at hi
    have hn : hostOk (Env.mk none (some (children, e))) (some s.x.recs.length) := hostOk_none rfl _
    have h1 := code_stmts (as := template) hn hi
    exact ⟨⟨⟨hn, rfl⟩, rfl, h1.frames⟩, h1.unfinished, h1.desc⟩
  | render =>
    simp only [exec]
    split
    · exact hlog _ _
    · exact ⟨h.core, code_stmts (fun b hb => hb) hc⟩
  | mount opt runes script template =>
    simp only [exec]
    split
    · exact hlog _ _
    · have hcr := core_rs h.core (rs_append h.core.rs (new_ok hl .root (fn := []) (by simp) true s.eff))
      refine inv_of (rs := s.rs) (core_enter hcr hl _ false (some s.rs.length) (some s.x.recs.length))
        (ext_append _ _) ?_
      have hi := code_root (some s.rs.length) hc
      rw [h.core.lenI] at hi
      exact code_stmt.mpr ⟨hostOk_none rfl _, hi⟩

/-! ## Steps -/

theorem callbacks_ok {s : St} (h : ∀ e ∈ s.legacy, hostOk e.2.2.env (some e.1)) (c : Nat) (k : LKind) :
    ∀ f ∈ callbacks s c k, hostOk f.env (some c) := by
  intro f hf
  obtain ⟨e, he, h1⟩ := List.mem_filterMap.mp hf
  split at h1
  · next h2 => cases h1; rw [← h2.1]; exact h e he
  · cases h1

theorem inv_legacyInit {s : St} (h : Inv s) {c : Nat} {t : List Instr} (hs : s.code = .legacyInit c :: t) :
    Inv (legacyInit s c t) := by
  have hf := (hs ▸ h.code).frames
  have hc : Code s.rs s.inited s.home t s.x.cur s.run s.eff :=
    ⟨hf.2, (hs ▸ h.code).unfinished, (hs ▸ h.code).desc⟩
  have hcur : s.x.cur = some c := hf.1
  have hcb := callbacks_ok h.core.legs c
  have hleg : ∀ e ∈ s.legacy.filter (·.1 ≠ c), hostOk e.2.2.env (some e.1) :=
    fun e he => h.core.legs e (List.mem_filter.mp he).1
  have hdef : ∀ d ∈ s.deferred ++ (if (callbacks s c .mount).isEmpty then [] else
      [⟨c, .hook, callbacks s c .mount, false⟩]) ++ (if (callbacks s c .after).isEmpty then [] else
      [⟨c, .eff .user, callbacks s c .after, true⟩]), ∀ f ∈ d.fn, hostOk f.env (some d.ctx) := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · exact h.core.defs d hd
      · split at hd
        · simp at hd
        · rw [List.mem_singleton.mp hd]; exact hcb _
    · split at hd
      · simp at hd
      · rw [List.mem_singleton.mp hd]; exact hcb _
  simp only [legacyInit]
  split
  · exact ⟨core_legs (core_defs h.core hdef) hleg, hc⟩
  · have hr := rs_append h.core.rs (new_ok h.lt (.eff .pre) (fn := callbacks s c .before)
      (by rw [hcur]; exact hcb _) true s.eff)
    exact inv_of (rs := s.rs) (core_legs (core_defs (core_rs h.core hr) hdef) hleg) (ext_append _ _)
      ((code_quiet_cons rfl).mpr hc)

theorem due_ok {s : St} (h : Inv s) (c : Nat) : ∀ d ∈ due s c, d.ctx = c ∧ ∀ f ∈ d.fn, hostOk f.env (some c) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hd
    have h2 : d.ctx = c := by simpa using h2
    exact ⟨h2, h2 ▸ h.core.defs d h1⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd
    refine ⟨rfl, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact callbacks_ok h.core.legs c .mount f hf

theorem inv_endInit {s : St} (h : Inv s) {c : Nat} {p q : Option Nat} {t : List Instr}
    (hs : s.code = .endInit c p q :: t) (cfg : Cfg) : Inv (step cfg s) := by
  have hcode := hs ▸ h.code
  obtain ⟨⟨hcur, hrun, hini, hhome⟩, hf⟩ := hcode.frames
  simp only [step, hs]
  refine inv_of (rs := s.rs) ?_ (ext_append _ _) (code_done hf hcode.desc hcode.unfinished)
  refine core_legs (core_defs (core_ini (core_cur (core_rs h.core ?_) p) (by simp)) ?_) ?_
  · intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · exact h.core.rs R hR
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hR
      refine new_ok h.lt _ ?_ _ _
      rw [hcur]; exact (due_ok h c d hd).2
  · exact fun d hd => h.core.defs d (List.mem_filter.mp hd).1
  · exact fun e he => h.core.legs e (List.mem_filter.mp he).1

theorem inv_step (cfg : Cfg) {s : St} (h : Inv s) : Inv (step cfg s) := by
  cases hs : s.code with
  | nil => simp only [step, hs]; exact h
  | cons i t =>
    have hcode := hs ▸ h.code
    cases i with
    | stmt a e => simp only [step, hs]; exact inv_exec cfg h hs
    | endInit c p q => exact inv_endInit h hs cfg
    | legacyInit c => simp only [step, hs]; exact inv_legacyInit h hs
    | script as e c =>
      have hc : Code s.rs s.inited s.home t s.x.cur s.run s.eff := ⟨hcode.frames.2, hcode.unfinished, hcode.desc⟩
      obtain ⟨he, hcur⟩ := hcode.frames.1
      have hstmt : ∀ (a : Stmt) (as : List Stmt),
          Inv { s with code := .stmt a e :: .script as e c :: t } := fun a as =>
        ⟨h.core, code_stmt.mpr ⟨he, ⟨⟨he, hcur⟩, hcode.frames.2⟩, hcode.unfinished, hcode.desc⟩⟩
      simp only [step, hs]
      split
      · exact ⟨h.core, hc⟩
      · refine ⟨core_wait h.core ?_, hc⟩
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact h.core.wait w hw
        · rw [List.mem_singleton.mp hw]; exact ⟨h.lt c hcur, hcur ▸ he⟩
      · exact hstmt _ _
    | endMount c p q f =>
      simp only [step, hs]
      exact ⟨core_ini (core_cur h.core p) (by simp), code_done hcode.frames.2 hcode.desc hcode.unfinished⟩
    | endRun r p q f =>
      simp only [step, hs]
      exact inv_of (rs := s.rs) (core_cur (core_rs h.core
        (rok_modify h.core.rs r (fun R => { R with ver := R.ver + 1 }) fun R hR => hR)) p)
        (ext_modify _ _ _ fun R => rfl) ⟨hcode.frames.2, hcode.unfinished, hcode.desc⟩
    | endBranch b q f =>
      simp only [step, hs]; exact ⟨h.core, hcode.frames.2, hcode.unfinished, hcode.desc⟩
    | endTears q =>
      simp only [step, hs]; exact ⟨h.core, hcode.frames.2, hcode.unfinished, hcode.desc⟩
    | resume c as e =>
      simp only [step, hs]
      obtain ⟨⟨hi, he, _⟩, hf⟩ := hcode.frames
      exact ⟨core_cur h.core _, ⟨⟨he, rfl⟩, ⟨rfl, rfl, hi⟩, hf⟩, hcode.unfinished, hcode.desc⟩
    | endResume c =>
      simp only [step, hs]; exact ⟨core_cur h.core _, hcode.frames.2, hcode.unfinished, hcode.desc⟩
    | refresh r =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · exact ⟨h.core, hc⟩
      · split
        · exact ⟨h.core, hc⟩
        · split
          · exact ⟨h.core, (code_quiet (quiet_begin s r)).mpr hc⟩
          · exact ⟨h.core, (code_quiet_cons rfl).mpr hc⟩
    | scan r ds =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · exact ⟨h.core, hc⟩
      · exact ⟨h.core, (code_quiet_cons rfl).mpr ((code_quiet_cons rfl).mpr hc)⟩
    | dep r =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      rw [addDep_rs]
      exact inv_of (rs := s.rs) (core_rs h.core (addDep_ok h.core.rs _)) (addDep_fixed _ _) hc
    | cmp r d v ds =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · exact ⟨h.core, (code_quiet_cons rfl).mpr hc⟩
      · exact ⟨h.core, (code_quiet (quiet_begin s r)).mpr hc⟩
    | tears r =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · exact ⟨h.core, hc⟩
      · next R hR =>
        have hROk := h.core.rs R (List.mem_of_getElem? hR)
        refine inv_of (rs := s.rs) (core_rs h.core ?_) (ext_trans (ext_modify s.rs r (fun R => { R with teardowns := [] }) fun R => rfl)
          (ext_map _ _ (detach_fixed r))) ?_
        · intro Q hQ
          obtain ⟨Q', hQ', rfl⟩ := List.mem_map.mp hQ
          exact rok_detach r (rok_modify h.core.rs r (fun R => { R with teardowns := [] })
            (fun R hR => ⟨hR.1, hR.2.1, fun f hf => nomatch hf⟩) Q' hQ')
        · exact code_bodies (fun f hf => hostOk_none (hROk.2.2 f hf) _)
            ⟨⟨rfl, hc.frames⟩, hc.unfinished, hc.desc⟩
    | start r =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · exact ⟨h.core, hc⟩
      · next R hR =>
        have hROk := h.core.rs R (List.mem_of_getElem? hR)
        refine inv_of (rs := s.rs) (core_cur (core_rs h.core
          (rok_modify h.core.rs r (fun R => { R with deps := [], ran := true }) fun R hR => hR)) R.ctx)
          (ext_modify _ _ _ fun R => rfl) ?_
        exact code_bodies hROk.2.1 ⟨⟨⟨⟨R, hR, rfl, rfl⟩, rfl⟩, hc.frames⟩, hc.unfinished, hc.desc⟩
    | kill r =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · refine inv_of (rs := s.rs) (core_rs h.core
          (rok_modify h.core.rs r (fun R => { R with alive := false }) fun R hR => hR))
          (ext_modify _ _ _ fun R => rfl) ?_
        exact (code_quiet (quiet_kill _)).mpr ((code_quiet_cons rfl).mpr hc)
      · exact ⟨h.core, hc⟩
    | passR =>
      simp only [step, hs]
      exact ⟨h.core, (code_quiet (quiet_refresh _)).mpr ((code_quiet_cons rfl).mp hcode)⟩
    | passU =>
      simp only [step, hs]
      exact ⟨h.core, (code_quiet (quiet_refresh _)).mpr ((code_quiet_cons rfl).mp hcode)⟩
    | flush =>
      have hc := (code_quiet_cons rfl).mp hcode
      simp only [step, hs]
      split
      · exact ⟨h.core, (code_quiet_cons rfl).mpr ((code_quiet_cons rfl).mpr ((code_quiet_cons rfl).mpr hc))⟩
      · exact ⟨h.core, hc⟩

/-! ## Events -/

theorem inv_event {s : St} (h : Inv s) (hs : s.code = []) (ev : Event) : Inv (dispatch s ev) := by
  have hcode := hs ▸ h.code
  have hend : Code s.rs s.inited s.home [.flush] s.x.cur s.run s.eff := (code_quiet_cons rfl).mpr hcode
  cases ev with
  | run fn => exact ⟨h.core, code_stmts (hostOk_none rfl _) hend⟩
  | click i =>
    refine ⟨h.core, ?_⟩
    show Code s.rs s.inited s.home ((match s.handlers[i]? with | some f => stmts f.body f.env | none => []) ++ [.flush])
      s.x.cur s.run s.eff
    split
    · next f hf => exact code_stmts (hostOk_none (h.core.hand f (List.mem_of_getElem? hf)) _) hend
    · exact hend
  | resume =>
    refine ⟨core_wait h.core (w := []) (by simp), ?_⟩
    have hdone : ∀ i, i < s.x.recs.length → s.inited[i]? = some true := by
      intro i hi
      have hi : i < s.inited.length := by rw [h.core.lenI]; exact hi
      cases hb : s.inited[i] with
      | true => rw [List.getElem?_eq_getElem hi, hb]
      | false =>
        have := hcode.unfinished i (by rw [List.getElem?_eq_getElem hi, hb])
        simp [inits] at this
    have hw := h.core.wait
    show Code s.rs s.inited s.home ((s.waiting.map fun w => .resume w.1 w.2.1 w.2.2) ++ [.flush]) s.x.cur s.run s.eff
    obtain ⟨h1, h2, h3⟩ := hcode.frames
    rw [h1, h2, h3] at hend ⊢
    revert hw
    generalize s.waiting = ws
    intro hw
    induction ws with
    | nil => exact hend
    | cons w ws ih =>
      have hr := ih fun w hm => hw w (by simp [hm])
      have h1 := hw w (by simp)
      exact ⟨⟨⟨hdone _ h1.1, h1.2, rfl, rfl, rfl⟩, hr.frames⟩, hr.unfinished, hr.desc⟩

/-- **The invariant holds in every state that a program can reach** (sec-currentcomponentcontext). -/
theorem inv_reach {cfg : Cfg} {s : St} (h : Reach cfg s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ ih => exact inv_step cfg ih
  | event ev _ hc ih => exact inv_event ih hc ev

end SvelteRender.Pkg15Components07
