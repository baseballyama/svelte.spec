/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": what follows from the rules `Sem` for every
  instance of a content: how it was rendered (`sem_places`), the calls in the log (`calls_places`), the
  `parent` of the crossings in an element (`sem_elems`), the exception that leaves a content (`sem_thrown`),
  and the component that a snippet comes from (`sem_owner`), which also holds for the if blocks that a later
  update shows (`run_pend`).
-/
import SvelteElements.Pkg22CustomRenderers06Run

namespace SvelteElements.Pkg22CustomRenderers06

open SvelteElements

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## Lists of contents -/

theorem placesL_append (cur : Rd) (a b : List XT) : placesL cur (a ++ b) = placesL cur a ++ placesL cur b := by
  induction a with
  | nil => simp [placesL]
  | cons t ts ih => simp [placesL, ih]

theorem placesL_fin (cur : Rd) (e : Option Err) : placesL cur (fin e) = [] := by cases e <;> simp [fin, placesL, placesT]

theorem elemsL_append (a b : List XT) : elemsL (a ++ b) = elemsL a ++ elemsL b := by
  induction a with
  | nil => simp [elemsL]
  | cons t ts ih => simp [elemsL, ih]

theorem elemsL_fin (e : Option Err) : elemsL (fin e) = [] := by cases e <;> simp [fin, elemsL, elemsT]

theorem caughtL_append (a b : List XT) : caughtL (a ++ b) = caughtL a ++ caughtL b := by
  induction a with
  | nil => simp [caughtL]
  | cons t ts ih => simp [caughtL, ih]

theorem caughtL_fin (e : Option Err) : caughtL (fin e) = [] := by cases e <;> simp [fin, caughtL, caughtT]

theorem thrownL_append (a b : List XT) : thrownL (a ++ b) = (thrownL a).or (thrownL b) := by
  induction a with
  | nil => simp [thrownL]
  | cons t ts ih => cases h : thrownT t <;> simp [thrownL, h, ih]

theorem thrownL_fin (e : Option Err) : thrownL (fin e) = none := by cases e <;> simp [fin, thrownL, thrownT]

theorem callsOf_append (a b : List Ev) : callsOf (a ++ b) = callsOf a ++ callsOf b := by simp [callsOf]

theorem callsOf_how (who : Who) (g : Rd) (how : How) : callsOf (how.trace who g) = how.call?.toList := by
  cases how <;> rfl

mutual
/-- **The calls in the log of a content are those of its instances, in order** (renderer.cross.per-instance). -/
theorem callsT_places (cur : Rd) : ∀ t : XT, callsOf (traceT t) = (placesT cur t).filterMap (·.how.call?)
  | .text _ => rfl
  | .mark => rfl
  | .elem _ _ ks => by simp only [traceT, placesT]; exact callsL_places cur ks
  | .blk ks => by simp only [traceT, placesT]; exact callsL_places cur ks
  | .place who g how ks => by
    simp only [traceT, placesT, callsOf_append, callsOf_how, callsL_places g ks, List.filterMap_cons]
    cases how.call? <;> simp
  | .caught tried _ _ ks => by
    simp only [traceT, placesT, callsOf_append, callsOf_onEv, List.nil_append, List.filterMap_append, callsL_places cur tried,
      callsL_places cur ks]
  | .err _ => rfl
theorem callsL_places (cur : Rd) : ∀ ts : List XT, callsOf (traceL ts) = (placesL cur ts).filterMap (·.how.call?)
  | [] => rfl
  | t :: ts => by
    simp only [traceL, placesL, callsOf_append, List.filterMap_append, callsT_places cur t, callsL_places cur ts]
end

/-! ## How the instances are rendered -/

/-- **How an instance is rendered**, by its renderer and the current one: in place only when they are the
    same; otherwise with the call of `CallOk`, whose result is the connection or the exception; and with no
    call only when neither renderer has the method. -/
def HowOk (P : Prog) (i : Inst) : Prop := match i.how with
  | .inPlace => i.g = i.cur
  | .across c k => i.g ≠ i.cur ∧ CallOk i.cur i.g c ∧ P.conn c = .ok k
  | .refused c e => i.g ≠ i.cur ∧ CallOk i.cur i.g c ∧ P.conn c = .error e
  | .impossible => i.g ≠ i.cur ∧ i.g.embed? = false ∧ i.cur.host? = false

/-- Every instance of a content is rendered as `HowOk` says. -/
theorem sem_places {P : Prog} {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) :
    ∀ i ∈ placesL cur ts, HowOk P i := by
  induction h <;> intro i hi <;>
    try simp only [placesL, placesT, placesL_append, placesL_fin, List.append_nil, List.nil_append, List.cons_append,
      List.not_mem_nil, List.mem_append, List.mem_cons, or_false, false_or] at hi
  case cons ih1 ih2 => exact hi.elim (ih1 i) (ih2 i)
  case reps ih1 ih2 => exact hi.elim (ih1 i) (ih2 i)
  case caught ih1 ih2 => exact hi.elim (ih1 i) (ih2 i)
  case inPlace ih => exact hi.elim (fun e => e ▸ rfl) (ih i)
  case across h1 h2 h3 _ ih => exact hi.elim (fun e => e ▸ ⟨h1, h2, h3⟩) (ih i)
  case refused h1 h2 h3 => subst hi; exact ⟨h1, h2, h3⟩
  case impossible h1 h2 h3 => subst hi; exact ⟨h1, h2, h3⟩
  all_goals (rename_i ih; exact ih i hi)

/-- In every element, the crossings directly in it have the element as `parent` (renderer.cross.parent). -/
theorem sem_elems {P : Prog} {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) :
    ∀ n ks, (n, ks) ∈ elemsL ts → Direct n ks := by
  induction h <;> intro n ks hi <;>
    try simp only [elemsL, elemsT, elemsL_append, elemsL_fin, List.append_nil, List.nil_append, List.cons_append,
      List.not_mem_nil, List.mem_append, List.mem_cons, or_false, false_or, Prod.mk.injEq] at hi
  case cons ih1 ih2 => exact hi.elim (ih1 _ _) (ih2 _ _)
  case reps ih1 ih2 => exact hi.elim (ih1 _ _) (ih2 _ _)
  case caught ih1 ih2 => exact hi.elim (ih1 _ _) (ih2 _ _)
  case elem h1 ih =>
    rcases hi with ⟨rfl, rfl⟩ | hi
    · exact direct_append h1 (direct_fin _ _)
    · exact ih _ _ hi
  case raw =>
    obtain ⟨rfl, rfl⟩ := hi
    exact direct_none (by simp)
  all_goals (rename_i ih; exact ih _ _ hi)

/-- **The exception of a run is the one of the first place that threw** and that no boundary in the content
    handled (renderer.cross.error, renderer.cross.connection-error). -/
theorem sem_thrown {P : Prog} {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) :
    thrownL ts = err := by
  induction h <;> simp_all [thrownL, thrownT, thrownL_append, thrownL_fin]
  all_goals first
    | rfl
    | (rename_i e _ _; cases e <;> rfl)
    | (split <;> simp_all)

/-- A boundary that handled an exception handled the one that its content threw. -/
theorem sem_caught {P : Prog} {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err) :
    ∀ us e on, (us, e, on) ∈ caughtL ts → thrownL us = some e := by
  induction h <;> intro us e on hi <;>
    try simp only [caughtL, caughtT, caughtL_append, caughtL_fin, List.append_nil, List.nil_append, List.cons_append,
      List.not_mem_nil, List.mem_append, List.mem_cons, or_false, false_or, Prod.mk.injEq] at hi
  case cons ih1 ih2 => exact hi.elim (ih1 _ _ _) (ih2 _ _ _)
  case reps ih1 ih2 => exact hi.elim (ih1 _ _ _) (ih2 _ _ _)
  case caught h1 _ _ ih1 ih2 =>
    rcases hi with ⟨rfl, rfl, rfl⟩ | hi | hi
    · exact sem_thrown h1
    · exact ih1 _ _ _ hi
    · exact ih2 _ _ _ hi
  all_goals (rename_i ih; exact ih _ _ _ hi)

/-- The content of an each block is that of its items, one after the other. -/
theorem sem_reps {P : Prog} {cur : Rd} {env : Env} {body : List Tm} : ∀ {k : Nat} {ts : List XT},
    Sem P cur (.reps env k body) ts none →
    ∃ l : List (List XT), l.length = k ∧ ts = l.flatten ∧ ∀ x ∈ l, Sem P cur (.frag env body) x none
  | 0, ts, h => by cases h; exact ⟨[], rfl, rfl, by simp⟩
  | k + 1, ts, h => by
    cases h with
    | reps _ _ _ _ a b _ h1 h2 =>
      obtain ⟨l, e1, e2, e3⟩ := sem_reps h2
      refine ⟨a :: l, by simp [e1], by simp [e2], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact e3 x hx

/-! ## Where a snippet comes from -/

/-- The fragments of a template: the template itself, and the content of every node in a fragment. -/
inductive Sub (root : List Tm) : List Tm → Prop where
  | refl : Sub root root
  | elem {ts ks : List Tm} {n : String} : Sub root ts → .elem n ks ∈ ts → Sub root ks
  | comp {ts ks : List Tm} {c : String} {ps : List (String × Ex)} : Sub root ts → .comp c ps ks ∈ ts → Sub root ks
  | snippet {ts ks : List Tm} {n : String} : Sub root ts → .snippet n ks ∈ ts → Sub root ks
  | when_ {ts ks : List Tm} {i : String} {b : Bool} : Sub root ts → .when_ i b ks ∈ ts → Sub root ks
  | each {ts ks : List Tm} {k : Nat} : Sub root ts → .each k ks ∈ ts → Sub root ks
  | key {ts ks : List Tm} : Sub root ts → .key ks ∈ ts → Sub root ks
  | boundary {ts ks : List Tm} {f : Ex} {on : Option String} : Sub root ts → .boundary f on ks ∈ ts → Sub root ks

/-- The template `root` declares the snippet `n` with the content `body`: with a snippet block, or as the
    content of a component element, which is the snippet `children` (sec-snippets-children). -/
def Declares (root : List Tm) (n : String) (body : List Tm) : Prop :=
  ∃ ts, Sub root ts ∧ (.snippet n body ∈ ts ∨ (n = "children" ∧ ∃ c ps, .comp c ps body ∈ ts))

theorem Declares.sub {root body : List Tm} {n : String} (h : Declares root n body) : Sub root body := by
  obtain ⟨ts, h1, h2 | ⟨_, c, ps, h2⟩⟩ := h
  · exact .snippet h1 h2
  · exact .comp h1 h2

/-- A value whose snippets come from components of the program: a snippet has the renderer of the component
    whose template declares it. -/
inductive ValOk (P : Prog) : Val → Prop where
  | nul : ValOk P .nul
  | raw (t x : String) : ValOk P (.raw t x)
  | fn : ValOk P .fn
  | other (b : Bool) : ValOk P (.other b)
  | snip (d n : String) (rd : Rd) (vars : List (String × Val)) (body : List Tm) (C : Comp) :
      P.comp d = some C → rd = C.rd → Declares C.body n body → (∀ v ∈ vars, ValOk P v.2) →
      ValOk P (.snip d n rd vars body)

/-- A fragment `ts` of the template of the component of the scope. -/
def FragOk (P : Prog) (env : Env) (ts : List Tm) : Prop :=
  ∃ C, P.comp env.me = some C ∧ env.rd = C.rd ∧ Sub C.body ts ∧ ∀ v ∈ env.vars, ValOk P v.2

/-- **What an instance is**: a component with its renderer, or a snippet that the template of the component
    `d` declares, with the renderer of `d` (renderer.snippet.owner). -/
def WhoOk (P : Prog) : Who → Rd → Prop
  | .comp c, g => ∃ C, P.comp c = some C ∧ g = C.rd
  | .snip d n, g => ∃ C body, P.comp d = some C ∧ g = C.rd ∧ Declares C.body n body

/-- A goal whose parts come from components of the program. -/
def GoalOk (P : Prog) : Goal → Prop
  | .nodes env ts => ∃ fr, FragOk P env fr ∧ ∀ t ∈ ts, t ∈ fr
  | .node env t => ∃ fr, FragOk P env fr ∧ t ∈ fr
  | .frag env ts => FragOk P env ts
  | .reps env _ ts => FragOk P env ts
  | .content who g env ts => WhoOk P who g ∧ FragOk P env ts
  | .value _ v => ValOk P v

theorem eval_ok {P : Prog} {env : Env} (h : ∀ v ∈ env.vars, ValOk P v.2) : ∀ e : Ex, ValOk P (eval env e)
  | .nul => .nul
  | .var x => by
    simp only [eval]
    cases hx : env.vars.lookup x with
    | none => exact .nul
    | some v =>
      obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.mp hx
      exact h (x, v) (by rw [e]; simp)
  | .raw t x => .raw t x
  | .fn => .fn
  | .other b => .other b
  | .or a b => by
    simp only [eval]
    split
    · exact eval_ok h b
    · exact eval_ok h a

theorem decl_ok {P : Prog} {env : Env} {ts : List Tm} (h : FragOk P env ts) : ∀ v ∈ decl env ts, ValOk P v.2 := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  intro v hv
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp hv
  cases t <;> simp only [Option.some.injEq, reduceCtorEq] at e
  subst e
  exact .snip _ _ _ _ _ C h1 h2 ⟨ts, h3, .inl ht⟩ h4

theorem scope_ok {P : Prog} {env : Env} {ts : List Tm} (h : FragOk P env ts) : FragOk P (scope env ts) ts := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  refine ⟨C, h1, h2, h3, fun v hv => ?_⟩
  rcases List.mem_append.mp hv with hv | hv
  · exact decl_ok ⟨C, h1, h2, h3, h4⟩ v hv
  · exact h4 v hv

theorem props_ok {P : Prog} {env : Env} {fr : List Tm} (h : FragOk P env fr) {c : String} {ps : List (String × Ex)}
    {kids : List Tm} (hm : .comp c ps kids ∈ fr) : ∀ v ∈ propVals env ps kids, ValOk P v.2 := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
      exact eval_ok h4 _
    · exact decl_ok ⟨C, h1, h2, .comp h3 hm, h4⟩ v hv
  · split at hv
    · cases hv
    · simp only [List.mem_singleton] at hv
      subst hv
      exact .snip _ _ _ _ _ C h1 h2 ⟨fr, h3, .inr ⟨rfl, c, ps, hm⟩⟩ h4

/-- Another fragment of the same template. -/
theorem FragOk.sub {P : Prog} {env : Env} {fr ks : List Tm} (h : FragOk P env fr)
    (hs : ∀ root, Sub root fr → Sub root ks) : FragOk P env ks := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact ⟨C, h1, h2, hs _ h3, h4⟩

theorem comp_ok {P : Prog} {env : Env} {fr : List Tm} (h : FragOk P env fr) {c : String} {ps : List (String × Ex)}
    {kids : List Tm} (hm : .comp c ps kids ∈ fr) {C : Comp} (hC : P.comp c = some C) :
    GoalOk P (.content (.comp c) C.rd ⟨c, C.rd, propVals env ps kids⟩ C.body) :=
  ⟨⟨C, hC, rfl⟩, C, hC, rfl, .refl, props_ok h hm⟩

theorem snip_ok {P : Prog} {d n : String} {rd : Rd} {vars : List (String × Val)} {body : List Tm}
    (h : ValOk P (.snip d n rd vars body)) : GoalOk P (.content (.snip d n) rd ⟨d, rd, vars⟩ body) := by
  cases h with
  | snip _ _ _ _ _ C h1 h2 h3 h4 => exact ⟨⟨C, body, h1, h2, h3⟩, C, h1, h2, h3.sub, h4⟩

/-- **The content of every instance belongs to the component whose template it is written in**
    (renderer.snippet.owner), wherever it is rendered. -/
theorem sem_owner {P : Prog} {cur : Rd} {G : Goal} {ts : List XT} {err : Option Err} (h : Sem P cur G ts err)
    (hg : GoalOk P G) : ∀ i ∈ placesL cur ts, WhoOk P i.who i.g := by
  induction h <;> intro i hi <;>
    try simp only [placesL, placesT, placesL_append, placesL_fin, List.append_nil, List.nil_append, List.cons_append,
      List.not_mem_nil, List.mem_append, List.mem_cons, or_false, false_or] at hi
  case cons ih1 ih2 =>
    obtain ⟨fr, h1, h2⟩ := hg
    exact hi.elim (ih1 ⟨fr, h1, h2 _ List.mem_cons_self⟩ i) (ih2 ⟨fr, h1, fun t ht => h2 t (List.mem_cons_of_mem _ ht)⟩ i)
  case stop ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih ⟨fr, h1, h2 _ List.mem_cons_self⟩ i hi
  case reps ih1 ih2 => exact hi.elim (ih1 hg i) (ih2 hg i)
  case repsStop ih => exact ih hg i hi
  case frag ih => exact ih ⟨_, scope_ok hg, fun t ht => ht⟩ i hi
  case elem ih =>
    obtain ⟨fr, h1, h2⟩ := hg
    exact ih ⟨_, scope_ok (h1.sub fun _ hs => .elem hs h2), fun t ht => ht⟩ i hi
  case comp hC _ ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih (comp_ok h1 h2 hC) i hi
  case render ih => obtain ⟨fr, ⟨C, _, _, _, h4⟩, _⟩ := hg; exact ih (eval_ok h4 _) i hi
  case whenNow ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih (h1.sub fun _ hs => .when_ hs h2) i hi
  case each ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih (h1.sub fun _ hs => .each hs h2) i hi
  case key ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih (h1.sub fun _ hs => .key hs h2) i hi
  case boundary ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih (h1.sub fun _ hs => .boundary hs h2) i hi
  case rethrow ih => obtain ⟨fr, h1, h2⟩ := hg; exact ih (h1.sub fun _ hs => .boundary hs h2) i hi
  case caught ih1 ih2 =>
    obtain ⟨fr, h1, h2⟩ := hg
    refine hi.elim (ih1 (h1.sub fun _ hs => .boundary hs h2) i) (ih2 ?_ i)
    obtain ⟨C, _, _, _, h4⟩ := h1
    exact eval_ok h4 _
  case inPlace ih => exact hi.elim (fun e => e ▸ hg.1) (ih hg.2 i)
  case across ih => exact hi.elim (fun e => e ▸ hg.1) (ih hg.2 i)
  case refused => subst hi; exact hg.1
  case impossible => subst hi; exact hg.1
  case snip ih => exact ih (snip_ok hg) i hi

/-! ## The blocks that a later update shows -/

/-- The boundaries around a position have values of the program. -/
def HsOk (P : Prog) (hs : List H) : Prop := ∀ h ∈ hs, ValOk P h.failed

/-- The if blocks of a world have parts that come from components of the program. -/
def PendOk (P : Prog) (w : World) : Prop := ∀ q ∈ w.pend, FragOk P q.env q.kids ∧ HsOk P q.hs

theorem drop_pend : ∀ (X : List Nat) (v : World), (v.drop X).pend = v.pend
  | [], _ => rfl
  | x :: X, v => drop_pend X (v.on (·.remove x))

theorem cut_pend (w : World) (h : H) : ∀ q ∈ (w.cut h).pend, q ∈ w.pend := by
  intro q hq
  unfold World.cut at hq
  simp only [drop_pend] at hq
  exact (List.mem_filter.mp hq).1

theorem flush_pend (w : World) (f a : Nat) : (w.flush f a).pend = w.pend := (foldl_on _ a _ w).2.2.2.2.2.2.2

theorem cross_pend {P : Prog} {go : Nat → World → Res} (hgo : ∀ a w, PendOk P w → PendOk P (go a w).1) (who : Who)
    (g : Rd) (c : Call) (a : Nat) (w : World) (h : PendOk P w) : PendOk P (cross P go who g c a w).1 := by
  unfold cross
  dsimp only
  split
  · exact h
  · exact hgo _ _ h

/-- **A run keeps the if blocks well-formed**: those that it adds come from the templates that it renders. -/
theorem run_pend (P : Prog) : ∀ (n : Nat) (hs : List H) (G : Goal) (a : Nat) (w : World), HsOk P hs → GoalOk P G →
    PendOk P w → PendOk P (run P n hs G a w).1
  | 0, _, _, _, _, _, _, h => h
  | n + 1, hs, G, a, w, hh, hg, h => by
    have ih := run_pend P n
    have seq : ∀ {r : Res} {f : World → Res}, PendOk P r.1 → (∀ v, PendOk P v → PendOk P (f v).1) →
        PendOk P (Res.seq r f).1 := by
      intro r f h1 h2
      unfold Res.seq
      split
      · exact h2 _ h1
      · exact h1
    cases G with
    | nodes env ts =>
      cases ts with
      | nil => exact h
      | cons t ts =>
        obtain ⟨fr, h1, h2⟩ := hg
        simp only [run]
        exact seq (ih hs _ _ _ hh ⟨fr, h1, h2 _ List.mem_cons_self⟩ h)
          (fun v hv => ih hs _ _ _ hh ⟨fr, h1, fun t ht => h2 t (List.mem_cons_of_mem _ ht)⟩ hv)
    | reps env k ts =>
      cases k with
      | zero => exact h
      | succ k => simp only [run]; exact seq (ih hs _ _ _ hh hg h) (fun v hv => ih hs _ _ _ hh hg hv)
    | frag env ts =>
      have hg' : GoalOk P (.nodes (scope env ts) ts) := ⟨_, scope_ok hg, fun t ht => ht⟩
      simp only [run]
      split
      · exact seq (ih hs _ _ _ hh hg' h) (fun v hv q hq => hv q (by rw [flush_pend] at hq; exact hq))
      · exact ih hs _ _ _ hh hg' h
    | content who g env ts =>
      simp only [run]
      split
      · exact ih hs _ _ _ hh hg.2 h
      · exact h
      · exact cross_pend (fun a w => ih hs (.frag env ts) a w hh hg.2) _ _ _ _ _ h
      · exact cross_pend (fun a w => ih hs (.frag env ts) a w hh hg.2) _ _ _ _ _ h
    | value tag v =>
      cases v with
      | nul => simp only [run]; split <;> exact h
      | fn => simp only [run]; split <;> exact h
      | other b =>
        simp only [run]; split
        · exact h
        · split <;> exact h
      | raw t x =>
        simp only [run]; split
        · exact h
        · split <;> exact h
      | snip d nm rd vars body => simp only [run]; exact ih hs _ _ _ hh (snip_ok hg) h
    | node env t =>
      obtain ⟨fr, h1, h2⟩ := hg
      cases t with
      | text s => exact h
      | snippet _ _ => exact h
      | oops _ => exact h
      | elem name kids =>
        simp only [run]
        exact seq (ih hs _ _ _ hh ⟨_, scope_ok (h1.sub fun _ hs => .elem hs h2), fun t ht => ht⟩ h) (fun v hv => hv)
      | comp c ps kids =>
        simp only [run]
        split
        · exact h
        · rename_i C hC; exact ih hs _ _ _ hh (comp_ok h1 h2 hC) h
      | render e opt =>
        simp only [run]
        obtain ⟨C, _, _, _, h4⟩ := h1
        exact ih hs _ _ _ hh (eval_ok h4 _) h
      | when_ id now kids =>
        have hk : FragOk P env kids := h1.sub fun _ hs => .when_ hs h2
        simp only [run]
        split
        · exact ih hs _ _ _ hh hk h
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact h q hq
          · simp only [List.mem_singleton] at hq
            subst hq
            exact ⟨hk, hh⟩
      | each k kids => simp only [run]; exact ih hs _ _ _ hh (h1.sub fun _ hs => .each hs h2 : FragOk P env kids) h
      | key kids => simp only [run]; exact ih hs _ _ _ hh (h1.sub fun _ hs => .key hs h2 : FragOk P env kids) h
      | boundary f on kids =>
        have hk : FragOk P env kids := h1.sub fun _ hs => .boundary hs h2
        obtain ⟨C, _, _, _, h4⟩ := h1
        have hv := eval_ok h4 f
        have h3 := ih (⟨w.cur, w.next, w.next + 1, eval env f, on⟩ :: hs) (.frag env kids) (w.next + 1) ((w.add cm a).add cm a)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hv
            · exact hh x hx) hk h
        simp only [run]
        split
        · exact h3
        · split
          · exact h3
          · cases hn : able on (eval env f) with
            | false => rw [recover_not (h := ⟨w.cur, w.next, w.next + 1, eval env f, on⟩) hn]; exact h3
            | true =>
              rw [recover_able (h := ⟨w.cur, w.next, w.next + 1, eval env f, on⟩) hn]
              exact ih hs _ _ _ hh hv (fun q hq => h3 q (cut_pend _ ⟨w.cur, w.next, w.next + 1, eval env f, on⟩ q hq))

end SvelteElements.Pkg22CustomRenderers06
