/-
  Annex D.7 (SvelteSSR), work package 00-front-11: a component on the client does what the document specifies
  (conformance.runtime.client).

  `Runs` is the specification of a whole run without the machine: what each operation shows and does is a
  function of the program, of the sources that the last flush left and of the current ones. `client_runs`: the
  trace of `runClient` is such a run, for every component whose effects do not write and all operations.
  `client_batch` is about every component: also if effects write, the user effects of a batch run in tree order
  and see the finished document.
-/
import SvelteSSR.Pkg00Front11Flush

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The specification of a run -/

mutual
/-- The elements of a component for the sources `S` in document order, each with its handlers, below its ancestors (`up`),
    from the inside out. `dispatch` says which of them an event calls. -/
def clicks (S : Store) (up : Row (List CAct)) : Tm → Path → Env → List (Row (List CAct))
  | .text e, _, env => rowsL up (leaf (e.close env) ((e.close env).eval S).text)
  | .el tag _ click kids, L, env =>
    let hs := (tag.name env, closeOn env click) :: up
    hs :: clicksL S hs kids L 0 env
  | .ifb c a b, L, env =>
    if ((c.close env).eval S).truthy then clicksL S up a (L ++ [0]) 0 env else clicksL S up b (L ++ [1]) 0 env
  | .each keyed c body, L, env =>
    (keysOf keyed ((c.close env).eval S)).flatMap fun k =>
      clicksL S up body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k])
  | .comp props script body, L, env => clicksL S up body L 0 (scriptEnv L (propEnv env props) script)

/-- `clicks` of a fragment. -/
def clicksL (S : Store) (up : Row (List CAct)) : List Tm → Path → Nat → Env → List (Row (List CAct))
  | [], _, _, _ => []
  | t :: ts, L, i, env => clicks S up t (L ++ [i]) env ++ clicksL S up ts L (i + 1) env
end

/-- The DOM of the component for the sources `S`. -/
abbrev App.view (p : App) (S : Store) : List (DNode Unit) := Pkg00Front11.view S p.tm [] []

/-- What `mount` does (sec-mount, component.instance.order): the scripts of the instances run in document order,
    each before those in its template, and give the `$state` variables their first values `S`; no user effect
    runs yet. -/
structure Created (p : App) (S : Store) (evs : List Ev) : Prop where
  evs : evs = logOf S (insts S p.tm [] [])
  init : ∀ I ∈ insts S p.tm [] [], InitOk S I

/-- What a flush does (sec-flush, sec-processbatch) that starts with the sources `S` and leaves `S'`, when the
    last one left `S0`: the new instances get their first values, and no other source changes; the scripts,
    teardowns and `pre` effects of `upd` come first, then the user effects in tree order, and these see the
    document for `S'`. -/
structure Flushed (p : App) (late : Bool) (S0 S S' : Store) (evs : List Ev) : Prop where
  init : ∀ I ∈ news S0 S' p.tm [] [], InitOk S' I
  frame : Same (fun s => ∀ I ∈ news S0 S' p.tm [] [], s.1 ≠ I.L) S S'
  evs : evs = upd late S0 S' p.tm [] [] ++ (turns (redo (readsAt late S0) S0 S p.tm [] []) late S0 S' p.tm [] []).flatMap
    (uev S0 S' (p.view S'))

/-- A run of a component after `mount`. The first component is the state of its document: whether the effects
    have run and the sources that the last flush (or `mount`) left, or nothing after `unmount`; the second one the
    current sources. Each operation has its side effects and the content of the target after it. -/
inductive Runs (p : App) : Option (Bool × Store) → Store → List Op → List (List Ev × List (DNode Unit)) → Prop
  | nil {d : Option (Bool × Store)} {S : Store} : Runs p d S [] []
  /-- An event calls handlers on its path at once (`dispatch`); the document waits. -/
  | event {late : Bool} {S0 S : Store} {o : Op} {e : Pkg00Front23.Event} {ops : List Op} {tr : List (List Ev × List (DNode Unit))}
      {r : Ran} : o.fires = some e → r = runActs none true (dispatch e (clicks S0 [] p.tm [] [])).flatten S →
      Runs p (some (late, S0)) r.1 ops tr → Runs p (some (late, S0)) S (o :: ops) ((r.2.1, p.view S0) :: tr)
  /-- A write runs nothing at once. -/
  | write {late : Bool} {S0 S : Store} {s : Src} {v : Val} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      Runs p (some (late, S0)) (S.set s v) ops tr → Runs p (some (late, S0)) S (.write s v :: ops) (([], p.view S0) :: tr)
  /-- `flushSync()`: afterwards the document shows the current sources. -/
  | flush {late : Bool} {S0 S S' : Store} {k : Nat} {ops : List Op} {evs : List Ev}
      {tr : List (List Ev × List (DNode Unit))} : Flushed p late S0 S S' evs → Runs p (some (true, S')) S' ops tr →
      Runs p (some (late, S0)) S (.flush (k + 1) :: ops) ((evs, p.view S') :: tr)
  /-- A flush that may not run any batch. -/
  | none {late : Bool} {S0 S : Store} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      Runs p (some (late, S0)) S ops tr → Runs p (some (late, S0)) S (.flush 0 :: ops) (([], p.view S0) :: tr)
  /-- `unmount` empties the target and calls the teardowns of the effects that have run, in tree order. -/
  | unmount {late : Bool} {S0 S : Store} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      Runs p .none S ops tr →
      Runs p (some (late, S0)) S (.unmount :: ops) ((stopsOf late (effs S0 p.tm [] []), []) :: tr)
  /-- After `unmount` only writes do something. -/
  | goneWrite {S : Store} {s : Src} {v : Val} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      Runs p .none (S.set s v) ops tr → Runs p .none S (.write s v :: ops) (([], []) :: tr)
  | gone {S : Store} {o : Op} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} : (∀ s v, o ≠ .write s v) →
      Runs p .none S ops tr → Runs p .none S (o :: ops) (([], []) :: tr)

/-! ## The handlers of a tree -/

mutual
theorem clicks_ok {K : Seen} {S : Store} (hK : ∀ ds e v, K.e ds e v → v = e.eval S) : ∀ (t : Tm) (L : Path) (env : Env)
    (n : Node) (up : Row (List CAct)), Rep K t L env n → handlers up n = clicks S up t L env
  | .text e, L, env, n, up, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, w, h1, rfl⟩ := h
    simp only [handlers, clicks, hK _ _ _ h1]
  | .el tag as click kids, L, env, n, up, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, rfl, -, h⟩ := h
    simp only [handlers, clicks, clicks_okL hK kids L 0 env _ _ h]
  | .ifb c a b, L, env, n, up, h => by
    cases n <;> simp only [Rep] at h
    rename_i on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    rw [hK _ _ _ h1] at h2
    simp only [handlers, clicks, ← h2]
    cases on
    · exact clicks_okL hK b _ 0 env _ up (h4 rfl)
    · exact clicks_okL hK a _ 0 env _ up (h3 rfl)
  | .each keyed c body, L, env, n, up, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    simp only [handlers, clicks, ← hK _ _ _ h1]
    generalize keysOf keyed w = ks at h2
    induction h2 with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨m, kids, rfl, h⟩ := h
      simp only [handlersL, handlers, ih, List.flatMap_cons, clicks_okL hK body _ 0 _ _ up h]
  | .comp props script body, L, env, n, up, h => by
    cases n <;> simp only [Rep] at h
    exact clicks_okL hK body L 0 _ _ up h.2.1

theorem clicks_okL {K : Seen} {S : Store} (hK : ∀ ds e v, K.e ds e v → v = e.eval S) : ∀ (ts : List Tm) (L : Path)
    (i : Nat) (env : Env) (ns : List Node) (up : Row (List CAct)), RepL K ts L i env ns →
      handlersL up ns = clicksL S up ts L i env
  | [], _, _, _, ns, _, h => by simp only [RepL] at h; subst h; rfl
  | t :: ts, L, i, env, ns, up, h => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    simp only [handlersL, clicksL, clicks_ok hK t _ env x up h1, clicks_okL hK ts L (i + 1) env xs up h2]
end

/-! ## Trees in which nothing waits -/

mutual
/-- What is known about the user effects of a tree one by one. -/
theorem rep_lates {S : Store} {g g' : ENode → Prop} : ∀ (t : Tm) (L : Path) (env : Env) (n : Node),
    Rep (sett S g) t L env n → (∀ x ∈ lateN n, g' x) → Rep (sett S g') t L env n
  | .text e, L, env, n, h, _ => by cases n <;> simp only [Rep] at h ⊢; exact h
  | .el tag as click kids, L, env, n, h, hg => by
    cases n <;> simp only [Rep] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, rep_latesL kids L 0 env _ h.2.2.2 hg⟩
  | .ifb c a b, L, env, n, h, hg => by
    cases n <;> simp only [Rep] at h ⊢
    exact ⟨h.1, h.2.1, fun ho => rep_latesL a _ 0 env _ (h.2.2.1 ho) hg, fun ho => rep_latesL b _ 0 env _ (h.2.2.2 ho) hg⟩
  | .each keyed c body, L, env, n, h, hg => by
    cases n <;> simp only [Rep] at h ⊢
    obtain ⟨h1, w, h2, h3⟩ := h
    refine ⟨h1, w, h2, h3.imp fun k _ x hx hr => ?_⟩
    obtain ⟨m, kids, rfl, hr⟩ := hr
    refine ⟨m, kids, rfl, rep_latesL body _ 0 _ _ hr fun y hy => hg y ?_⟩
    simp only [lateN, lateL_flat]
    exact List.mem_flatMap.mpr ⟨_, hx, hy⟩
  | .comp props script body, L, env, n, h, hg => by
    cases n <;> simp only [Rep] at h ⊢
    exact ⟨h.1, rep_latesL body L 0 _ _ h.2.1 fun x hx => hg x (List.mem_append_left _ hx),
      h.2.2.imp fun x _ y hy hr => ⟨hr.1, hg y (List.mem_append_right _ hy)⟩⟩

theorem rep_latesL {S : Store} {g g' : ENode → Prop} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env)
    (ns : List Node), RepL (sett S g) ts L i env ns → (∀ x ∈ lateL ns, g' x) → RepL (sett S g') ts L i env ns
  | [], _, _, _, _, h, _ => h
  | t :: ts, L, i, env, ns, h, hg => by
    simp only [RepL] at h ⊢
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    exact ⟨x, xs, rfl, rep_lates t _ env x h1 fun y hy => hg y (List.mem_append_left _ hy),
      rep_latesL ts L (i + 1) env xs h2 fun y hy => hg y (List.mem_append_right _ hy)⟩
end

theorem not_stale (S : Store) (e : CE) : stale S (e.reads S) = false := by
  induction e with
  | lit _ => rfl
  | get _ => simp [CE.reads, stale, Dep.stale]
  | memo _ _ => simp [CE.reads, stale, Dep.stale]
  | prop _ ih | nth _ _ ih | un _ _ ih => exact ih
  | add _ _ i1 i2 | cat _ _ i1 i2 | eq _ _ i1 i2 => simp only [CE.reads, stale_append, i1, i2, Bool.or_false]
  | cond _ _ _ i0 i1 i2 => simp only [CE.reads, stale_append, i0, Bool.false_or]; split <;> assumption

theorem not_fn_stale (S : Store) : ∀ fn : List CAct, stale S (fnReads S fn) = false
  | [] => rfl
  | .log _ e :: as => by
    have := not_fn_stale S as
    simp only [fnReads, List.flatMap_cons, stale_append] at this ⊢
    rw [not_stale, this]; rfl
  | .set _ _ :: as => by simpa [fnReads] using not_fn_stale S as
  | .skip :: as => by simpa [fnReads] using not_fn_stale S as

theorem any_none {α β : Type} {R : α → β → Prop} {f : β → Bool} {as : List α} {bs : List β} (h : All2 R as bs)
    (hf : ∀ a b, R a b → f b = false) : bs.any f = false := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.any_cons, hf _ _ h, ih]; rfl

mutual
/-- After a flush that left `S`, nothing waits. -/
theorem settled {S : Store} : ∀ (t : Tm) (L : Path) (env : Env) (n : Node), Rep (sett S (RanAt S)) t L env n →
    waits S n = false
  | .text e, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, w, h, _⟩ := h
    exact (stale_core h.1).trans (not_stale S _)
  | .el tag as click kids, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    simp only [waits, Bool.or_eq_false_iff]
    exact ⟨any_none h.2.2.1 fun _ _ h => (stale_core h.2.2.1).trans (not_stale S _), settledL kids L 0 env _ h.2.2.2⟩
  | .ifb c a b, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    rename_i on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    simp only [waits, Bool.or_eq_false_iff]
    refine ⟨(stale_core h1.1).trans (not_stale S _), ?_⟩
    cases on
    · exact settledL b _ 0 env _ (h4 rfl)
    · exact settledL a _ 0 env _ (h3 rfl)
  | .each keyed c body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    simp only [waits, Bool.or_eq_false_iff]
    refine ⟨(stale_core h1.1).trans (not_stale S _), ?_⟩
    clear h1
    generalize keysOf keyed w = ks at h2
    induction h2 with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨m, kids, rfl, h⟩ := h
      simp only [waitsL, waits, ih, settledL body _ 0 _ _ h, Bool.or_false]
  | .comp props script body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    simp only [waits, Bool.or_eq_false_iff]
    refine ⟨⟨?_, settledL body L 0 _ _ h.2.1⟩, ?_⟩
    · refine any_none h.1 fun _ _ h => ?_
      rw [ENode.waits, h.2.1, h.2.2.1, stale_core h.2.2.2, not_fn_stale]; rfl
    · refine any_none h.2.2 fun _ _ h => ?_
      obtain ⟨-, h1, h2, h3, -⟩ := h
      rw [ENode.waits, h1, h2, stale_core h3, Spec.sees]
      split
      · rw [not_fn_stale]; rfl
      · rfl

theorem settledL {S : Store} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node),
    RepL (sett S (RanAt S)) ts L i env ns → waitsL S ns = false
  | [], _, _, _, _, h => by simp only [RepL] at h; subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    simp only [waitsL, settled t _ env x h1, settledL ts L (i + 1) env xs h2, Bool.or_false]
end

mutual
theorem late_waits {S : Store} : ∀ (n : Node), waits S n = false → ∀ x ∈ lateN n, x.waits S = false
  | .text .., _, x, hx => by cases hx
  | .el _ _ _ kids, h, x, hx => by
    simp only [waits, Bool.or_eq_false_iff] at h; exact late_waitsL kids h.2 x hx
  | .ifb _ _ _ _ _ _ _ _ _ kids, h, x, hx => by
    simp only [waits, Bool.or_eq_false_iff] at h; exact late_waitsL kids h.2 x hx
  | .each _ _ _ _ _ _ _ _ items, h, x, hx => by
    simp only [waits, Bool.or_eq_false_iff] at h; exact late_waitsL items h.2 x hx
  | .item _ _ _ kids, h, x, hx => late_waitsL kids h x hx
  | .inst _ _ _ tpl lates, h, x, hx => by
    simp only [waits, Bool.or_eq_false_iff] at h
    simp only [lateN, List.mem_append] at hx
    rcases hx with hx | hx
    · exact late_waitsL tpl h.1.2 x hx
    · simpa using List.any_eq_false.mp h.2 x hx

theorem late_waitsL {S : Store} : ∀ (ns : List Node), waitsL S ns = false → ∀ x ∈ lateL ns, x.waits S = false
  | [], _, x, hx => by cases hx
  | n :: ns, h, x, hx => by
    simp only [waitsL, Bool.or_eq_false_iff] at h
    simp only [lateL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact late_waits n h.1 x hx
    · exact late_waitsL ns h.2 x hx
end

/-- An effect that does not wait has seen the current sources. -/
theorem ranAt_next {late : Bool} {S0 S : Store} (he : Ext S0 S) {x : ENode} (h : Old late S0 x) (hw : x.waits S = false) :
    RanAt S x := by
  simp only [ENode.waits, Bool.or_eq_false_iff, Bool.not_eq_false'] at hw
  cases late with
  | false => exact absurd hw.1.1 (by simp [h.1])
  | true =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hs := hw.2
    rw [stale_core h3] at hs
    refine ⟨h1, h2, h3.trans (sees_clean he hs), fun e v cs hm => ?_⟩
    obtain ⟨Sb, hb, h⟩ := h4 e v cs hm
    exact ⟨Sb, hb.trans he, h⟩

theorem travA_idle {S : Store} : ∀ (as : List ANode), (as.any fun a => stale S a.deps) = false → as.map (travA S) = as
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.map_cons, travA_idle as h.2, travA, h.1]; rfl

theorem travPs_idle {S : Store} : ∀ (as : List ENode), as.any (·.waits S) = false → travPs S as = ([], as)
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, ENode.waits] at h
    have ih := travPs_idle as h.2
    simp only [travPs, Prod.mk.injEq] at ih
    have hx : travP S a = ([], a) := by simp only [travP, h.1.2, Bool.false_eq_true, ite_false]
    simp only [travPs, List.flatMap_cons, List.map_cons, ih, hx, List.append_nil]

mutual
/-- The traversal of a tree in which nothing waits does nothing. -/
theorem trav_idle {S : Store} : ∀ (n : Node), waits S n = false →
    (trav n S).1 = S ∧ (trav n S).2.1 = [] ∧ lateN (trav n S).2.2 = lateN n
  | .text e deps v, h => by simp only [waits] at h; simp only [trav, h, Bool.false_eq_true, ite_false, and_self]
  | .el tag as click kids, h => by
    simp only [waits, Bool.or_eq_false_iff] at h
    simp only [trav, lateN, trav_idleL kids h.2, and_self]
  | .ifb o c L env e a b deps on kids, h => by
    simp only [waits, Bool.or_eq_false_iff] at h
    simp only [trav, lateN, h.1, Bool.false_and, Bool.false_eq_true, ite_false, trav_idleL kids h.2, and_self]
  | .each o c L env keyed e body deps items, h => by
    simp only [waits, Bool.or_eq_false_iff] at h
    simp only [trav, lateN, h.1, Bool.false_eq_true, ite_false, trav_idleL items h.2, and_self]
  | .item _ c k kids, h => by simp only [trav, lateN, trav_idleL kids h, and_self]
  | .inst o c pres tpl lates, h => by
    simp only [waits, Bool.or_eq_false_iff] at h
    simp only [trav, lateN, travPs_idle pres h.1.1, trav_idleL tpl h.1.2, List.append_nil, and_self]

theorem trav_idleL {S : Store} : ∀ (ns : List Node), waitsL S ns = false →
    (travL ns S).1 = S ∧ (travL ns S).2.1 = [] ∧ lateL (travL ns S).2.2 = lateL ns
  | [], _ => ⟨rfl, rfl, rfl⟩
  | n :: ns, h => by
    simp only [waitsL, Bool.or_eq_false_iff] at h
    simp only [travL, lateL, trav_idle n h.1, trav_idleL ns h.2, List.append_nil, and_self]
end

theorem userEs_idle {S : Store} (d : List (DNode Unit)) : ∀ (xs : List ENode), (∀ x ∈ xs, x.waits S = false) →
    (userEs S d xs S).1 = S ∧ (userEs S d xs S).2.1 = []
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    simp only [ENode.waits, Bool.or_eq_false_iff, Bool.not_eq_false'] at hx
    have hd : x.due S S = false := by simp [ENode.due, hx.1.1, hx.2]
    have ih := userEs_idle d xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [userEs, userE, hd, Bool.false_eq_true, ite_false, ih, List.append_nil, and_self]

/-! ## A flush -/

/-- The tree of the component after a flush (`late`) or after `mount`, which left the sources `S0`. -/
abbrev Left (p : App) (late : Bool) (S0 : Store) (n : Node) : Prop := Rep (sett S0 (Old late S0)) p.tm [] [] n

theorem all2_mem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) {b : β} (hb : b ∈ bs) :
    ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hr⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- One batch does what `Flushed` says, and leaves a tree in which nothing waits. -/
theorem batch_ev {p : App} (hq : p.tm.quiet = true) {late : Bool} {S0 S : Store} {n : Node} (h : Left p late S0 n)
    (he : Ext S0 S) : Flushed p late S0 S (batch S n).1 (batch S n).2.1 ∧ Left p true (batch S n).1 (batch S n).2.2 := by
  have d := trav_ev (re := again S n) (U := Turn S0) (fun _ => old_ran) (fun _ h => ⟨rfl, h⟩)
    (fun _ h => ⟨rfl, by cases late <;> simpa [Old] using h⟩) p.tm [] [] n S root_env he h _ (.refl _ _)
  obtain ⟨w, r⟩ := trav_ok (g := any) (fun _ _ => trivial) p.tm [] [] n S root_env (old_before root_env he h)
  have hl := late_ok (K := sett _ any) (S := (trav n S).1) (fun _ _ _ h => h.2) _ _ _ _ r
  have hre : again S n = redo (readsAt late S0) S0 S p.tm [] [] := again_ok (fun _ => old_sees) S _ _ _ _ h
  have hquiet : ∀ x ∈ turns (again S n) late S0 (trav n S).1 p.tm [] [], Quiet x.1.fn := by
    intro x hx
    obtain ⟨m, hm, hr⟩ := d.turn.mem hx
    obtain ⟨y, hy, hr'⟩ := all2_mem hl ((queue_mem _ _ _).mp hm)
    rw [← hr.1, hr'.1]
    exact quiet_effs _ p.tm [] [] hq y (List.mem_filter.mp hy).1
  have hv := rep_view (K := sett _ any) (S := (trav n S).1) (fun _ _ _ h => h.2) _ _ _ _ r
  obtain ⟨u1, u2, u3⟩ := userEs_ev (he.trans w.1) (stripList (domN (trav n S).2.2)) d.turn hquiet
  obtain ⟨f1, f2, f3⟩ := user_flat (trav n S).1 (stripList (domN (trav n S).2.2))
    (if again S n then calm (trav n S).2.2 else (trav n S).2.2) (trav n S).1
  rw [calm_if] at f1 f2 f3
  have hs : (batch S n).1 = (trav n S).1 := f1.trans u1
  have hev : (batch S n).2.1 = upd late S0 (trav n S).1 p.tm [] [] ++ (turns (again S n) late S0 (trav n S).1 p.tm [] []).flatMap
      (uev S0 (trav n S).1 (stripList (domN (trav n S).2.2))) :=
    congr (congrArg (fun a b : List Ev => a ++ b) d.ev) (f2.trans u2)
  rw [hv, hre] at hev
  rw [hs, hev]
  refine ⟨⟨d.init, d.frame, rfl⟩, ?_⟩
  refine rep_lates _ _ _ _ (user_rep (K := sett (trav n S).1 any) (fun _ => trivial) _ _ _ _ _ _ _ (calm_if_rep _ r)) fun x hx => ?_
  exact u3 x (f3 ▸ (queue_mem _ _ _).mpr hx)

/-- **A flush** (sec-flush): with at least one batch allowed it ends, and does what `Flushed` says. -/
theorem flush_ev {p : App} (hq : p.tm.quiet = true) {late : Bool} {S0 S : Store} {n : Node} (h : Left p late S0 n)
    (he : Ext S0 S) (k : Nat) :
    Flushed p late S0 S (flushN (k + 1) S n).1.1 (flushN (k + 1) S n).1.2.1 ∧
      Left p true (flushN (k + 1) S n).1.1 (flushN (k + 1) S n).1.2.2 ∧ (flushN (k + 1) S n).2 = true := by
  obtain ⟨h1, h2⟩ := batch_ev hq h he
  by_cases hw : waits S n = true
  · have hs : waits (batch S n).1 (batch S n).2.2 = false := settled _ _ _ _ h2
    have : flushN k (batch S n).1 (batch S n).2.2 = (((batch S n).1, [], (batch S n).2.2), true) := by
      cases k <;> simp [flushN, hs]
    simp only [flushN, hw, ite_true, this, List.append_nil]
    exact ⟨h1, h2, trivial⟩
  · have hw : waits S n = false := by simpa using hw
    obtain ⟨t1, t2, t3⟩ := trav_idle n hw
    have hi := userEs_idle (S := S) (stripList (domN (trav n S).2.2)) (queueN (again S n) (trav n S).2.2) fun x hx =>
      late_waits n hw x (t3 ▸ (queue_mem _ _ _).mp hx)
    obtain ⟨f1, f2, -⟩ := user_flat S (stripList (domN (trav n S).2.2))
      (if again S n then calm (trav n S).2.2 else (trav n S).2.2) S
    rw [calm_if] at f1 f2
    have hb : (batch S n).1 = S ∧ (batch S n).2.1 = [] := by
      simp only [batch, t1, t2, f1, f2, hi, List.append_nil, and_self]
    rw [hb.1, hb.2] at h1
    simp only [flushN, hw, Bool.false_eq_true, ite_false, and_true]
    refine ⟨h1, ?_⟩
    have hc := rep_clean _ _ _ _ (old_before root_env he h) hw
    refine rep_lates _ _ _ _ hc fun x hx => ?_
    obtain ⟨y, _, hy⟩ := all2_mem (late_ok (K := sett S0 (Old late S0)) (S := S0) (fun _ _ _ h => h.2) _ _ _ _ h) hx
    exact ranAt_next he hy.2 (late_waits n hw x hx)

/-! ## A run -/

/-- A trace without the comments of the document. -/
def plain (tr : Trace) : List (List Ev × List (DNode Unit)) := tr.map fun s => (s.1, stripList s.2)

theorem run_fires {o : Op} {e : Pkg00Front23.Event} (h : o.fires = some e) {S : Store} {n : Node} {b a : List (DNode Unit)} :
    o.run ⟨S, some n, b, a⟩ = (⟨(fire e n S).1, some n, b, a⟩, (fire e n S).2.1) := by
  cases o <;> simp only [Op.fires, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem runs_gone {p : App} : ∀ (ops : List Op) (S : Store), Runs p none S ops (plain (runOps ops ⟨S, none, [], []⟩).2)
  | [], S => .nil
  | o :: ops, S => by
    cases o with
    | write s v => exact .goneWrite (runs_gone ops _)
    | _ => exact .gone (by simp) (runs_gone ops S)

theorem runs_ok {p : App} (hq : p.tm.quiet = true) : ∀ (ops : List Op) (late : Bool) (S0 S : Store) (n : Node),
    Left p late S0 n → Ext S0 S → Runs p (some (late, S0)) S ops (plain (runOps ops ⟨S, some n, [], []⟩).2)
  | [], late, S0, S, n, _, _ => .nil
  | o :: ops, late, S0, S, n, h, he => by
    have hv : stripList (domN n) = p.view S0 := rep_view (K := sett S0 (Old late S0)) (fun _ _ _ h => h.2) _ _ _ _ h
    have hd : ∀ S, stripList (St.dom ⟨S, some n, [], []⟩) = p.view S0 := fun S => by simpa [St.dom] using hv
    have hev : ∀ e, o.fires = some e → Runs p (some (late, S0)) S (o :: ops) (plain (runOps (o :: ops) ⟨S, some n, [], []⟩).2) := by
      intro e ho
      have hc := clicks_ok (K := sett S0 (Old late S0)) (fun _ _ _ h => h.2) _ _ _ _ [] h
      have := Runs.event (S := S) ho rfl (runs_ok hq ops late S0 _ n h (he.trans (runActs_ext none true _ S)))
      rw [← hc] at this
      simpa only [runOps, run_fires ho, fire, plain, List.map_cons, hd] using this
    cases o with
    | click i => exact hev _ rfl
    | event e => exact hev _ rfl
    | write s v =>
      have := Runs.write (s := s) (v := v) (runs_ok hq ops late S0 _ n h (he.trans (ext_set S s v)))
      simpa only [runOps, Op.run, plain, List.map_cons, hd] using this
    | flush k =>
      cases k with
      | zero =>
        have := Runs.none (runs_ok hq ops late S0 S n h he)
        simpa only [runOps, Op.run, plain, List.map_cons, hd, flushN] using this
      | succ k =>
        obtain ⟨h1, h2, -⟩ := flush_ev hq h he k
        have := Runs.flush (k := k) h1 (runs_ok hq ops true _ _ _ h2 (.refl _))
        have hv' := rep_view (K := sett _ _) (fun _ _ _ h => h.2) _ _ _ _ h2
        have hd' : stripList (St.dom ⟨(flushN (k + 1) S n).1.1, some (flushN (k + 1) S n).1.2.2, [], []⟩) =
            p.view (flushN (k + 1) S n).1.1 := by simpa [St.dom] using hv'
        simpa only [runOps, Op.run, plain, List.map_cons, hd'] using this
    | unmount =>
      have := Runs.unmount (late := late) (S0 := S0) (runs_gone (p := p) ops S)
      rw [← stop_ok (K := sett S0 (Old late S0)) (fun _ _ _ h => h.2) (fun _ => old_ran) _ _ _ _ h] at this
      simpa [runOps, Op.run, plain, St.dom, stripList] using this

/-- **A component on the client** (conformance.runtime.client): for every component whose effects do not write,
    whatever its props, scripts, blocks and child components, and all operations: `mount` runs the scripts in
    document order and makes the DOM of the component for the first values, and from then on the side effects of
    each operation, in their order, and the DOM after it are those of `Runs`, which does not mention the machine.
    `Runs` is what the document specifies only for the components with `App.ok`: it lets an effect run again
    when a derived that it read has another value, not when it took another one in between. -/
theorem client_runs (p : App) (hq : p.tm.quiet = true) (ops : List Op) :
    ∃ (S : Store) (evs : List Ev) (tr : List (List Ev × List (DNode Unit))),
      plain (runClient p ops).2 = (evs, p.view S) :: tr ∧ Created p S evs ∧ Runs p (some (false, S)) S ops tr := by
  obtain ⟨-, h2, h3, h4, -⟩ := inst_ok p.tm [] [] .empty root_env
  have hl : Left p false (mountApp p).1.S (inst p.tm [] [] .empty).2.2 :=
    rep_moves _ _ _ _ root_env (now_sett _ fun _ h => h) h2
  refine ⟨(mountApp p).1.S, _, _, ?_, ⟨h3, h4⟩, runs_ok hq ops false _ _ _ hl (.refl _)⟩
  simp only [runClient, plain, List.map_cons, client_mount]
  rfl

/-! ## Effects that write -/

/-- The user effects and `onMount` callbacks that run in a list of events, in order. -/
def runsOf (evs : List Ev) : List Tag := evs.filterMap fun e => match e with
  | .run t _ _ => some t
  | _ => none

theorem runsOf_append (a b : List Ev) : runsOf (a ++ b) = runsOf a ++ runsOf b := List.filterMap_append

theorem runsOf_acts (t : Option Tag) (w : Bool) : ∀ (fn : List CAct) (S : Store), runsOf (runActs t w fn S).2.1 = []
  | [], _ => rfl
  | .log _ _ :: as, S => by simpa [runActs, runsOf] using runsOf_acts t w as S
  | .set s e :: as, S => runsOf_acts t w as _
  | .skip :: as, S => runsOf_acts t w as S

theorem runsOf_userE (S1 : Store) (d : List (DNode Unit)) (x : ENode) (S : Store) :
    runsOf (userE S1 d x S).2.1 = if x.due S1 S ∧ x.spec.k ≠ .destroy then [x.spec.t] else [] := by
  unfold userE
  by_cases hd : x.due S1 S = true
  · by_cases hk : x.spec.k = .destroy
    · simp [hd, hk, runsOf]
    · have : runsOf x.stop = [] := by unfold ENode.stop; split <;> rfl
      simp only [hd, hk, ite_true, ite_false, runsOf_append, this, List.nil_append, ne_eq, not_false_eq_true, and_self]
      have := runsOf_acts (some x.spec.t) true x.spec.fn S
      simp only [runsOf] at this
      simp [runsOf, this]
  · simp [hd, runsOf]

theorem runsOf_userEs (S1 : Store) (d : List (DNode Unit)) : ∀ (xs : List ENode) (S : Store),
    (runsOf (userEs S1 d xs S).2.1).Sublist (xs.map (·.spec.t))
  | [], _ => .slnil
  | x :: xs, S => by
    simp only [userEs, runsOf_append, runsOf_userE, List.map_cons]
    split
    · exact (runsOf_userEs S1 d xs _).cons_cons _
    · exact (runsOf_userEs S1 d xs _).cons _

/-- After its turn an effect has run. -/
theorem userE_ran (S1 : Store) (d : List (DNode Unit)) (x : ENode) (S : Store) : (userE S1 d x S).2.2.ran = true := by
  unfold userE
  by_cases hd : x.due S1 S = true
  · rw [ite_eq_left hd]; split <;> rfl
  · rw [ite_eq_right hd]
    simp only [ENode.due, Bool.or_eq_true, Bool.not_eq_true', not_or] at hd
    simpa using hd.1

theorem userEs_ran (S1 : Store) (d : List (DNode Unit)) : ∀ (xs : List ENode) (S : Store),
    ∀ x ∈ (userEs S1 d xs S).2.2, x.ran = true
  | [], _, x, h => by cases h
  | y :: ys, S, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact userE_ran S1 d y S
    · exact userEs_ran S1 d ys _ x h

/-- The tree when every effect saw the sources `S0`, or, for a user effect, only what is known in any case: whether
    it has run. User effects that write can see different sources. -/
abbrev LeftAny (p : App) (late : Bool) (S0 : Store) (n : Node) : Prop := Rep (sett S0 (·.ran = late)) p.tm [] [] n

/-- One batch of any component. -/
theorem batch_any {p : App} {late : Bool} {S0 S : Store} {n : Node} (h : LeftAny p late S0 n) (he : Ext S0 S) :
    ∃ (re : Bool) (S' : Store) (u : List Ev), Ext S S' ∧ Ext S' (batch S n).1 ∧ LeftAny p true S' (batch S n).2.2 ∧
      (∀ I ∈ news S0 S' p.tm [] [], InitOk S' I) ∧ Same (fun s => ∀ I ∈ news S0 S' p.tm [] [], s.1 ≠ I.L) S S' ∧
      (batch S n).2.1 = upd late S0 S' p.tm [] [] ++ u ∧
      (runsOf u).Sublist ((turns re late S0 S' p.tm [] []).map (·.1.t)) ∧ ∀ t l d, .run t l d ∈ u → d = p.view S' := by
  have d := trav_ev (re := again S n) (U := fun x n => n.spec = x.1) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) p.tm [] [] n S
    root_env he h _ (.refl _ _)
  obtain ⟨w, r⟩ := trav_ok (g := any) (fun _ _ => trivial) p.tm [] [] n S root_env (old_before root_env he h)
  obtain ⟨-, f2, f3⟩ := user_flat (trav n S).1 (stripList (domN (trav n S).2.2))
    (if again S n then calm (trav n S).2.2 else (trav n S).2.2) (trav n S).1
  rw [calm_if] at f2 f3
  refine ⟨again S n, (trav n S).1, _, w.1, user_ext _ _ _ _, ?_, d.init, d.frame, congrArg (· ++ _) d.ev, ?_, ?_⟩
  · refine rep_lates _ _ _ _ (user_rep (K := sett (trav n S).1 any) (fun _ => trivial) _ _ _ _ _ _ _ (calm_if_rep _ r)) fun x hx => ?_
    exact userEs_ran _ _ _ _ x (f3 ▸ (queue_mem _ _ _).mpr hx)
  · rw [f2]
    refine (runsOf_userEs _ _ _ _).trans ?_
    have ht := d.turn
    dsimp only at ht
    generalize queueN (again S n) (trav n S).2.2 = q at ht
    generalize turns (again S n) late S0 (trav n S).1 p.tm [] [] = xs at ht
    have : q.map (·.spec.t) = xs.map (·.1.t) := by
      clear f2 f3
      induction ht with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h]
    rw [this]; exact List.Sublist.refl _
  · intro t l d hd
    rw [user_dom hd]
    exact rep_view (K := sett _ any) (fun _ _ _ h => h.2) _ _ _ _ r

theorem flush_any {p : App} : ∀ (k : Nat) {late : Bool} {S0 S : Store} {n : Node}, LeftAny p late S0 n → Ext S0 S →
    ∃ late' S0', LeftAny p late' S0' (flushN k S n).1.2.2 ∧ Ext S0' (flushN k S n).1.1
  | 0, late, S0, S, n, h, he => ⟨late, S0, h, he⟩
  | k + 1, late, S0, S, n, h, he => by
    simp only [flushN]
    split
    · obtain ⟨_, S', _, -, h2, h3, -⟩ := batch_any h he
      exact flush_any k h3 h2
    · exact ⟨late, S0, h, he⟩

/-- In every state that a component reaches, its tree is that of some earlier sources. -/
theorem reach_any {p : App} {st : St} (h : Reach p st) : ∀ n, st.tree = some n →
    ∃ late S0, LeftAny p late S0 n ∧ Ext S0 st.S := by
  induction h with
  | mount =>
    intro n hn
    cases hn
    exact ⟨false, _, rep_moves _ _ _ _ root_env (now_sett _ fun _ h => h.1) (inst_ok p.tm [] [] .empty root_env).rep, .refl _⟩
  | @op st o _ ih =>
    unfold Op.run
    split
    · split <;> exact fun n hn => by simp_all
    · rename_i n hn
      obtain ⟨late, S0, h1, h2⟩ := ih n hn
      cases o with
      | click i => exact fun m hm => by obtain rfl := Option.some.inj (hn.symm.trans hm); exact ⟨late, S0, h1, h2.trans (runActs_ext _ _ _ _)⟩
      | event e => exact fun m hm => by obtain rfl := Option.some.inj (hn.symm.trans hm); exact ⟨late, S0, h1, h2.trans (runActs_ext _ _ _ _)⟩
      | write s v => exact fun m hm => by obtain rfl := Option.some.inj (hn.symm.trans hm); exact ⟨late, S0, h1, h2.trans (ext_set _ _ _)⟩
      | flush k => exact fun m hm => by cases hm; exact flush_any k h1 h2
      | unmount => exact fun m hm => by cases hm

/-- **A batch of any component** (conformance.runtime.client, effect.order.siblings, effect.order-update,
    effect.dom.up-to-date): also when effects write, in every state that the component reaches, the document is that
    of the sources `S0` that the last traversal left. A batch first does what `upd` says for the sources `S'` that its
    traversal leaves, which are the current ones but for the first values of the new instances (`news`); then the user
    effects that run are among `turns` and run in its order (`re`: whether there was a second round of the traversal),
    each at most once; and each sees the finished document. -/
theorem client_batch {p : App} {st : St} (h : Reach p st) (n : Node) (hn : st.tree = some n) :
    ∃ (re late : Bool) (S0 S' : Store) (u : List Ev), stripList (domN n) = p.view S0 ∧ Ext S0 st.S ∧ Ext st.S S' ∧
      (∀ I ∈ news S0 S' p.tm [] [], InitOk S' I) ∧ Same (fun s => ∀ I ∈ news S0 S' p.tm [] [], s.1 ≠ I.L) st.S S' ∧
      (batch st.S n).2.1 = upd late S0 S' p.tm [] [] ++ u ∧
      (runsOf u).Sublist ((turns re late S0 S' p.tm [] []).map (·.1.t)) ∧ ∀ t l d, .run t l d ∈ u → d = p.view S' := by
  obtain ⟨late, S0, h1, h2⟩ := reach_any h n hn
  obtain ⟨re, S', u, h3, -, -, h4⟩ := batch_any h1 h2
  exact ⟨re, late, S0, S', u, rep_view (K := sett S0 _) (fun _ _ _ h => h.2) _ _ _ _ h1, h2, h3, h4⟩

end SvelteSSR.Pkg00Front11
