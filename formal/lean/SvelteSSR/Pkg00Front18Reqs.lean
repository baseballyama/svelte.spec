/-
  Annex D.7 (SvelteSSR), work package 00-front-18: the requirements of sec-context-requirements during
  server rendering, at every point of every program of the server (`srun cs` for any list of steps),
  with snippets and deriveds on the machine of package 15-components-07 in its server configuration.

  * context.get, context.get.missing, context.get.nearest, context.has, context.key: `server_reads`,
    `server_key`.
  * context.set, context.set.returns, context.set.own-component, context.set.no-effect-on-ancestors:
    `server_set`, `server_leaves`.
  * context.parent.render-tree: `server_parent`, `rendered_parent`.
  * context.all: `server_all`. context.outside: `server_outside`, `server_top`.
  * createContext: `server_create`, `server_create_distinct`, `server_create_get`,
    `server_create_set`, `server_create_has`, `server_elements`, `server_key_secret`.
  * context.snippet-content, context.in-reaction, context.outside: `rendered_parent`, `read_anywhere`,
    `outside_anywhere`, and the theorems of package 15-components-07, which hold in both configurations.
-/
import SvelteSSR.Pkg00Front18
import SvelteRender.Pkg15Components07Reqs

namespace SvelteSSR.Pkg00Front18

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-! ## The contexts of the server -/

theorem srun_cur (cs : List SCmd) : (srun cs).ctx.cur = (run (cs.map SCmd.cmd)).ctx.cur := by rw [srun_eq]; rfl

theorem srun_nearest (cs : List SCmd) (c : Nat) (k : Val) :
    (srun cs).ctx.nearest c k = (run (cs.map SCmd.cmd)).ctx.nearest c k := by
  rw [srun_eq]; exact nearest_cut _ c k

theorem srun_chain (cs : List SCmd) (c : Nat) :
    chain (srun cs).ctx.recs c = chain (run (cs.map SCmd.cmd)).ctx.recs c := by rw [srun_eq]; exact chain_cut _ c

theorem srun_setsOf (cs : List SCmd) (a : Nat) : (srun cs).ctx.setsOf a = (run (cs.map SCmd.cmd)).ctx.setsOf a := by
  rw [srun_eq]; exact setsOf_cut _ a

theorem srun_arg (cs : List SCmd) (a : Arg) : (srun cs).arg a = (run (cs.map SCmd.cmd)).arg a := by
  rw [srun_eq]; cases a <;> rfl

theorem srun_heap (cs : List SCmd) : (srun cs).heap = (run (cs.map SCmd.cmd)).heap := by rw [srun_eq]; rfl

theorem seval_out (cs : List SCmd) (o : Op) :
    (evalOp (srun cs) o).2 = (evalOp (run (cs.map SCmd.cmd)) o).2 := by rw [seval]

/-- The current component context exists. -/
theorem srun_lt (cs : List SCmd) {c : Nat} (hc : (srun cs).ctx.cur = some c) : c < (srun cs).ctx.recs.length := by
  have h := (inv_run (cs.map SCmd.cmd)).lt c (by rw [← srun_cur, hc]; simp)
  rw [srun_eq]; simpa [cutS, cutC] using h

/-- **What `getContext` and `hasContext` give on the server** (context.get, context.get.missing,
    context.get.nearest, context.has): at every point of every rendering where the context `c` is current,
    `getContext(k)` is the value that the nearest context from `c` outwards has set last under a key that is
    SameValueZero to `k`, or undefined when neither `c` nor an ancestor has set one; and `hasContext(k)` is
    true exactly when one of them has. -/
theorem server_reads (cs : List SCmd) (k : Arg) {c : Nat} (hc : (srun cs).ctx.cur = some c) :
    let s := srun cs
    (∀ v, s.ctx.nearest c (s.arg k) = some v → (evalOp s (.get k)).2 = .val v) ∧
    ((∀ a ∈ chain s.ctx.recs c, ∀ e ∈ s.ctx.setsOf a, svz e.1 (s.arg k) = false) → (evalOp s (.get k)).2 = .val .undef) ∧
    ((evalOp s (.has k)).2 = .val (.bool true) ↔
      ∃ a ∈ chain s.ctx.recs c, ∃ e ∈ s.ctx.setsOf a, svz e.1 (s.arg k) = true) ∧
    ∃ b, (evalOp s (.has k)).2 = .val (.bool b) := by
  intro s
  have hc' : (run (cs.map SCmd.cmd)).ctx.cur = some c := by rw [← srun_cur]; exact hc
  have h := read_nearest (cs.map SCmd.cmd) k c hc'
  simp only [← seval_out, ← srun_nearest, ← srun_arg] at h
  have hnone : s.ctx.nearest c (s.arg k) = none ↔ ∀ a ∈ chain s.ctx.recs c, ∀ e ∈ s.ctx.setsOf a, svz e.1 (s.arg k) = false := by
    simp only [Ctx.nearest, List.findSome?_eq_none_iff, lastSet_none]
  refine ⟨fun v hv => ?_, fun hn => ?_, ?_, ⟨_, h.2⟩⟩
  · rw [h.1]; show Out.val ((s.ctx.nearest c (s.arg k)).getD .undef) = _; rw [hv]; rfl
  · rw [h.1]; show Out.val ((s.ctx.nearest c (s.arg k)).getD .undef) = _; rw [hnone.mpr hn]; rfl
  · rw [h.2]
    simp only [Out.val.injEq, Val.bool.injEq]
    constructor
    · intro hs
      refine Classical.byContradiction fun hne => ?_
      have : s.ctx.nearest c (s.arg k) = none := hnone.mpr fun a ha e he => by
        cases hq : svz e.1 (s.arg k) with
        | false => rfl
        | true => exact absurd ⟨a, ha, e, he, hq⟩ hne
      rw [show (srun cs).ctx.nearest c ((srun cs).arg k) = none from this] at hs
      cases hs
    · rintro ⟨a, ha, e, he, hq⟩
      cases hn : (srun cs).ctx.nearest c ((srun cs).arg k) with
      | some v => rfl
      | none => have := hnone.mp hn a ha e he; rw [hq] at this; cases this

/-- **What `setContext` does on the server** (context.set, context.set.returns, context.set.own-component,
    context.set.no-effect-on-ancestors): where the context `c` is current, the call returns its second
    argument, and it adds the entry to the entries of `c` and to those of no other context. From then on `c` reads
    the value for the key and what it read before for every other key, and a context `d` that does not
    have `c` among itself and its ancestors (an ancestor of `c`, a sibling, a descendant of a sibling)
    reads what it read before. -/
theorem server_set (cs : List SCmd) (d : Nat) (k v : Arg) {c : Nat} (hc : (srun cs).ctx.cur = some c) :
    let s := srun cs
    let t := srun (cs ++ [.op d (.set k v)])
    t.log = s.log ++ [.val (s.arg v)] ∧ t.vars d = s.arg v ∧ t.ctx.cur = some c ∧
    (∀ a, t.ctx.setsOf a = s.ctx.setsOf a ++ if a = c then [(s.arg k, s.arg v)] else []) ∧
    (∀ a, chain t.ctx.recs a = chain s.ctx.recs a) ∧
    (∀ k', t.ctx.nearest c k' = if svz (s.arg k) k' then some (s.arg v) else s.ctx.nearest c k') ∧
    ∀ e k', c ∉ chain s.ctx.recs e → t.ctx.nearest e k' = s.ctx.nearest e k' := by
  intro s t
  have hc' : (run (cs.map SCmd.cmd)).ctx.cur = some c := by rw [← srun_cur]; exact hc
  have hr := (set_returns (cs.map SCmd.cmd) d k v).1 c hc'
  have hi := inv_run (cs.map SCmd.cmd)
  have ht : t = cutS (run (cs.map SCmd.cmd ++ [.op d (.set k v)])) := by
    show srun _ = _; rw [srun_eq, List.map_append]; rfl
  have hs : s = cutS (run (cs.map SCmd.cmd)) := srun_eq cs
  have ha : ∀ a, s.arg a = (run (cs.map SCmd.cmd)).arg a := srun_arg cs
  have hx : (run (cs.map SCmd.cmd ++ [.op d (.set k v)])).ctx =
      ((run (cs.map SCmd.cmd)).ctx.set ((run (cs.map SCmd.cmd)).arg k) ((run (cs.map SCmd.cmd)).arg v)).1 := by
    rw [run_snoc]; rfl
  have he := set_eq hi hc' ((run (cs.map SCmd.cmd)).arg k) ((run (cs.map SCmd.cmd)).arg v)
  have hchain : ∀ a, chain t.ctx.recs a = chain s.ctx.recs a := by
    intro a
    rw [ht, hs]
    show chain ((run _).ctx.recs.map cutR) a = chain ((run _).ctx.recs.map cutR) a
    rw [chain_cut, chain_cut, hx, he]
    exact chain_congr hi.wf a fun i _ => setMap_gp _ _ _ _
  have hsets : ∀ a, t.ctx.setsOf a = s.ctx.setsOf a ++ if a = c then [(s.arg k, s.arg v)] else [] := by
    intro a
    rw [ht, hs]
    show (cutC _).setsOf a = (cutC _).setsOf a ++ _
    rw [setsOf_cut, setsOf_cut, hx, he, ← hs, ha, ha]
    simp only [Ctx.setsOf]
    rw [givenOf_congr a (setMap_gp _ _ _ _), setBy_append, List.append_assoc]
    congr 2
    by_cases h : a = c
    · simp [setBy, h]
    · rw [ite_eq_right h]; exact setBy_one_other c a _ _ h
  refine ⟨?_, ?_, ?_, hsets, hchain, ?_, ?_⟩
  · rw [ht, hs]; show (run _).log = (run _).log ++ _; rw [hr.1, ← hs, ha]
  · rw [ht]; show (run _).vars d = _; rw [hr.2, ha]
  · rw [ht]; show (run _).ctx.cur = _; rw [hx, he]; exact hc'
  · intro k'
    rw [ht, hs]
    show (cutC _).nearest c k' = if _ then _ else (cutC _).nearest c k'
    rw [nearest_cut, nearest_cut, hx, nearest_set hi hc', ← hs, ha, ha]
  · intro e k' hn
    show ((chain t.ctx.recs e).findSome? fun a => lastSet k' (t.ctx.setsOf a)) =
      (chain s.ctx.recs e).findSome? fun a => lastSet k' (s.ctx.setsOf a)
    rw [hchain]
    generalize chain s.ctx.recs e = l at hn ⊢
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mem_cons, not_or] at hn
      have h1 : t.ctx.setsOf a = s.ctx.setsOf a := by rw [hsets, ite_eq_right (Ne.symm hn.1), List.append_nil]
      simp only [List.findSome?_cons, h1]
      rw [ih hn.2]

/-- Without a current component context every context function throws `lifecycle_outside_component` on the
    server, and no context changes (context.outside). -/
theorem server_outside (cs : List SCmd) (hc : (srun cs).ctx.cur = none) (k v : Arg) :
    evalOp (srun cs) (.set k v) = (srun cs, .err "lifecycle_outside_component") ∧
    evalOp (srun cs) (.get k) = (srun cs, .err "lifecycle_outside_component") ∧
    evalOp (srun cs) (.has k) = (srun cs, .err "lifecycle_outside_component") ∧
    evalOp (srun cs) .all = (srun cs, .err "lifecycle_outside_component") := by
  have h := getMap_none hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [evalOp, Ctx.set, Ctx.get, Ctx.has, Ctx.all, h, outside]

/-- **The entries of `getAllContexts()` on the server** (context.all): a Map without two keys that are
    SameValueZero, which has an entry for a key exactly when `c` or an ancestor has set it, with the value
    that `getContext` gives; first the keys that the ancestors have set, in the order in which they were
    first set, then those that only `c` has set. -/
theorem server_all (cs : List SCmd) {c : Nat} (hc : (srun cs).ctx.cur = some c) :
    let x := (srun cs).ctx
    ∃ m anc, (evalOp (srun cs) .all).2 = .map m ∧ chain x.recs c = c :: anc ∧ (∀ a ∈ anc, a < c) ∧
      (m.Pairwise fun e e' => svz e.1 e'.1 = false) ∧ (∀ e ∈ m, x.nearest c e.1 = some e.2) ∧
      (∀ k v, x.nearest c k = some v → (canon k, v) ∈ m) ∧
      let inherited := ((anc.reverse.flatMap x.setsOf).map fun e => canon e.1).eraseDups
      m.map Prod.fst = inherited ++
        (((x.setsOf c).map fun e => canon e.1).filter fun k => !inherited.contains k).eraseDups := by
  intro x
  have hc' : (run (cs.map SCmd.cmd)).ctx.cur = some c := by rw [← srun_cur]; exact hc
  obtain ⟨m, h1, h2, h3, h4⟩ := all_entries (cs.map SCmd.cmd) c hc'
  obtain ⟨m', anc, h5, h6, h7, h8⟩ := all_inherited_first (cs.map SCmd.cmd) c hc'
  rw [h1] at h5
  cases h5
  have hso : x.setsOf = (run (cs.map SCmd.cmd)).ctx.setsOf := funext (srun_setsOf cs)
  have hn : ∀ k, x.nearest c k = (run (cs.map SCmd.cmd)).ctx.nearest c k := srun_nearest cs c
  refine ⟨m, anc, by rw [seval_out]; exact h1, (srun_chain cs c).trans h6, h7, h2, fun e he => (hn _).trans (h3 e he),
    fun k v hk => h4 k v ((hn k).symm.trans hk), ?_⟩
  simpa only [hso] using h8

/-! ## The ancestors of an instance -/

/-- **The parent of an instance is the instance that renders it, and a render starts with the `context` option
    alone** (context.parent.render-tree, context.set.no-effect-on-ancestors, api.render.context): a new instance
    sees the contexts of the current context, and then its own; the root context of a `render` call has no
    ancestor, also when a component calls `render`, and its entries are those of the option in order. In
    both cases the new context becomes current, it has set nothing yet, and the ancestors and the entries of
    the contexts that exist stay. -/
theorem server_parent (cs : List SCmd) :
    let s := srun cs
    let n := s.ctx.recs.length
    (let t := srun (cs ++ [.enter]);
      t.ctx.cur = some n ∧ t.ctx.setsOf n = [] ∧
      chain t.ctx.recs n = n :: (match s.ctx.cur with | some p => chain s.ctx.recs p | none => []) ∧
      ∀ c < n, chain t.ctx.recs c = chain s.ctx.recs c ∧ t.ctx.setsOf c = s.ctx.setsOf c) ∧
    ∀ opt : Option (List (Arg × Arg)),
      let t := srun (cs ++ [.render opt])
      t.ctx.cur = some n ∧ t.ctx.setsOf n = (opt.getD []).map (fun e => (s.arg e.1, s.arg e.2)) ∧
      chain t.ctx.recs n = [n] ∧
      ∀ c < n, chain t.ctx.recs c = chain s.ctx.recs c ∧ t.ctx.setsOf c = s.ctx.setsOf c := by
  intro s n
  have hw : WF s.ctx.recs := srun_wf cs
  have hold : ∀ e ∈ s.ctx.sets, e.1 < n := by
    have := (inv_run (cs.map SCmd.cmd)).old
    show ∀ e ∈ (srun cs).ctx.sets, e.1 < (srun cs).ctx.recs.length
    rw [srun_eq]; simpa [cutS, cutC] using this
  have key : ∀ (r : Rec) (t : St), t.ctx.recs = s.ctx.recs ++ [r] → t.ctx.sets = s.ctx.sets → WF t.ctx.recs →
      (t.ctx.setsOf n = r.given.getD []) ∧
      chain t.ctx.recs n = n :: (match r.given, r.parent with | none, some p => chain t.ctx.recs p | _, _ => []) ∧
      ∀ c < n, chain t.ctx.recs c = chain s.ctx.recs c ∧ t.ctx.setsOf c = s.ctx.setsOf c := by
    intro r t hr hs hwt
    have hn : t.ctx.recs[n]? = some r := by rw [hr]; simp [n]
    have hlt : ∀ i < n, t.ctx.recs[i]? = s.ctx.recs[i]? := fun i hi => by rw [hr, List.getElem?_append_left hi]
    refine ⟨?_, chain_eq hwt hn, fun c hc => ⟨chain_congr hw c (fun i hi => by rw [hlt i (by omega)]), ?_⟩⟩
    · simp only [Ctx.setsOf, givenOf, hn, hs, setBy_fresh hold, List.append_nil]
    · simp only [Ctx.setsOf, hs]
      exact congrArg (· ++ _) (givenOf_congr c (by rw [hlt c hc]))
  constructor
  · intro t
    have ht : t = sstep s .enter := srun_snoc cs _
    have h := key ⟨none, s.ctx.cur, none⟩ t (by rw [ht]; rfl) (by rw [ht]; rfl) (srun_wf _)
    refine ⟨by rw [ht]; rfl, h.1, ?_, h.2.2⟩
    rw [h.2.1]
    cases hc : s.ctx.cur with
    | none => rfl
    | some p => exact congrArg (n :: ·) (h.2.2 p (srun_lt cs hc)).1
  · intro opt t
    have ht : t = sstep s (.render opt) := srun_snoc cs _
    have h := key ⟨some ((opt.getD []).map fun e => (s.arg e.1, s.arg e.2)), none, _⟩ t (by rw [ht]; rfl)
      (by rw [ht]; rfl) (srun_wf _)
    exact ⟨by rw [ht]; rfl, h.1, h.2.1, h.2.2⟩

/-- The steps of a node of the server are those of a node of the client. -/
theorem sflat_flat (n : SNode) :
    ∃ m : Node, (sflat n).map SCmd.cmd = flat m ∧ ((∀ d o, n ≠ .op d o) → ∀ d o, m ≠ .op d o) := by
  refine SNode.rec (motive_1 := fun n => ∃ m : Node, (sflat n).map SCmd.cmd = flat m ∧ ((∀ d o, n ≠ .op d o) → ∀ d o, m ≠ .op d o))
    (motive_2 := fun ns => ∃ ms : List Node, (sflatL ns).map SCmd.cmd = flatL ms) ?_ ?_ ?_ ?_ ?_ n
  · intro d o; exact ⟨.op d o, rfl, fun h => absurd rfl (h d o)⟩
  · rintro body ⟨ms, h⟩
    exact ⟨.comp ms, by simp [sflat, flat, h, SCmd.cmd], fun _ d o e => by cases e⟩
  · rintro opt body ⟨ms, h⟩
    exact ⟨.mount (some (opt.getD [])) ms, by simp [sflat, flat, h, SCmd.cmd], fun _ d o e => by cases e⟩
  · exact ⟨[], rfl⟩
  · rintro n ns ⟨m, h1, _⟩ ⟨ms, h2⟩
    exact ⟨m :: ms, by simp [sflatL, flatL, h1, h2]⟩

/-- **Code between two renders has no component context** (context.outside, sec-rendercomponent step 8): at the
    top level of a program of the server, after any statements and `render` calls, so that
    `server_outside` applies. -/
theorem server_top (ns : List SNode) : (srun (sflatL ns)).ctx.cur = none := by
  have h : ∃ ms : List Node, (sflatL ns).map SCmd.cmd = flatL ms := by
    induction ns with
    | nil => exact ⟨[], rfl⟩
    | cons n ns ih =>
      obtain ⟨m, h1, _⟩ := sflat_flat n
      obtain ⟨ms, h2⟩ := ih
      exact ⟨m :: ms, by simp [sflatL, flatL, h1, h2]⟩
  obtain ⟨ms, h⟩ := h
  rw [srun_cur, h]
  exact nodes_cur ms []

/-- **After an instance or a nested render, the code around it is in its own context again and reads what it
    read before** (context.set.no-effect-on-ancestors): what any descendant, or the tree of a nested `render`
    call, has set is not visible. -/
theorem server_leaves (cs : List SCmd) (n : SNode) (hn : ∀ d o, n ≠ .op d o) {c : Nat}
    (hc : (srun cs).ctx.cur = some c) :
    let t := srun (cs ++ sflat n)
    t.ctx.cur = some c ∧ ∀ k, t.ctx.nearest c k = (srun cs).ctx.nearest c k := by
  intro t
  obtain ⟨m, h1, h2⟩ := sflat_flat n
  have h2 := h2 hn
  have hc' : (run (cs.map SCmd.cmd)).ctx.cur = some c := by rw [← srun_cur]; exact hc
  have h := node_leaves (cs.map SCmd.cmd) m h2
  have ht : (cs ++ sflat n).map SCmd.cmd = cs.map SCmd.cmd ++ flat m := by rw [List.map_append, h1]
  refine ⟨?_, fun k => ?_⟩
  · show (srun _).ctx.cur = _; rw [srun_cur, ht, h.1, hc']
  · show (srun _).ctx.nearest c k = _; rw [srun_nearest, ht, srun_nearest]; exact h.2.2 c hc' k

/-- **Keys are compared with SameValueZero on the server** (context.key): two keys that are SameValueZero are read
    alike. (`server_reads` finds the entries whose key is SameValueZero to the key.) -/
theorem server_key (cs : List SCmd) (k k' : Arg) (h : svz ((srun cs).arg k) ((srun cs).arg k') = true) :
    (evalOp (srun cs) (.get k)).2 = (evalOp (srun cs) (.get k')).2 ∧
      (evalOp (srun cs) (.has k)).2 = (evalOp (srun cs) (.has k')).2 := by
  simp only [srun_arg] at h
  simp only [seval_out]
  exact same_key (cs.map SCmd.cmd) k k' h

/-! ## createContext -/

/-- What occurs in a state of the server occurs in the state of the client. -/
theorem occurs_cut {t : St} {v : Val} (h : Occurs (cutS t) v) : Occurs t v := by
  have hr : ∀ {i : Nat} {r : Rec}, (cutS t).ctx.recs[i]? = some r → ∃ r', t.ctx.recs[i]? = some r' ∧ r.map = r'.map ∧ r.given = r'.given := by
    intro i r h
    simp only [cutS, cutC, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨r', h1, rfl⟩ := h
    exact ⟨r', h1, rfl, rfl⟩
  cases h with
  | var i => exact .var (s := t) i
  | elem h hv => exact .elem (s := t) h hv
  | map h hm he => obtain ⟨r', h1, h2, h3⟩ := hr h; exact .map h1 (h2 ▸ h3 ▸ hm) he
  | mapValue h hm he => obtain ⟨r', h1, h2, h3⟩ := hr h; exact .mapValue h1 (h2 ▸ h3 ▸ hm) he
  | sets he => exact .sets (s := t) he
  | setsValue he => exact .setsValue (s := t) he

/-- **`createContext()` on the server returns an Array of three functions that use a new key** (context.create,
    context.create.key): the key is an object that no variable, Array, context entry or literal of the program
    has, so it differs from the key of every other call. -/
theorem server_create (cs : List SCmd) :
    ∃ r K, (evalOp (srun cs) .create).2 = .val (.obj r) ∧ IsResult (evalOp (srun cs) .create).1.heap r K ∧
      (srun cs).heap.length ≤ K ∧ (srun cs).heap.length ≤ r ∧ ¬ IsKey (srun cs).heap K ∧
      ∀ v, Occurs (srun cs) v → svz v (.obj K) = false := by
  obtain ⟨r, K, h1, h2, h3, h4⟩ := create_result (cs.map SCmd.cmd)
  obtain ⟨f1, _, f3⟩ := create_fresh (cs.map SCmd.cmd) h1 h2
  have hh := srun_heap cs
  refine ⟨r, K, by rw [seval_out]; exact h1, by rw [seval]; exact h2, by rw [hh]; exact h3, by rw [hh]; exact h4,
    by rw [hh]; exact f3, fun v hv => f1 v ?_⟩
  exact occurs_cut (srun_eq cs ▸ hv)

/-- The three functions stay what they are, and two results with the same key are the same Array
    (context.create.key). -/
theorem server_create_distinct (cs ds : List SCmd) {r r' K : Nat} (h : IsResult (srun cs).heap r K)
    (h' : IsResult (srun (cs ++ ds)).heap r' K) : r = r' := by
  rw [srun_heap] at h h'
  rw [List.map_append] at h'
  exact create_distinct _ (created_persists _ _ h) h'

/-- The elements 0, 1 and 2 of the result of `createContext` are `get`, `set` and `has` (context.create). -/
theorem server_elements (cs : List SCmd) (a : Arg) {r K : Nat} (ha : (srun cs).arg a = .obj r)
    (h : IsResult (srun cs).heap r K) (d : Nat) :
    Is (srun (cs ++ [.op d (.elem a 0)])) (.var d) .get K ∧ Is (srun (cs ++ [.op d (.elem a 1)])) (.var d) .set K ∧
      Is (srun (cs ++ [.op d (.elem a 2)])) (.var d) .has K := by
  have h' := elements (cs.map SCmd.cmd) a (by rw [← srun_arg]; exact ha) (by rw [← srun_heap]; exact h) d
  have key : ∀ (c : SCmd) (f : Arg) (g : FnKind), Is (run (cs.map SCmd.cmd ++ [c.cmd])) f g K → Is (srun (cs ++ [c])) f g K := by
    rintro c f g ⟨b, h1, h2⟩
    exact ⟨b, by rw [srun_arg, List.map_append]; exact h1, by rw [srun_heap, List.map_append]; exact h2⟩
  exact ⟨key _ _ _ h'.1, key _ _ _ h'.2.1, key _ _ _ h'.2.2⟩

theorem srun_is (cs : List SCmd) {f : Arg} {g : FnKind} {K : Nat} (h : Is (srun cs) f g K) :
    Is (run (cs.map SCmd.cmd)) f g K := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [← srun_arg]; exact h1, by rw [← srun_heap]; exact h2⟩

/-- **`get()` on the server** (context.create.get, context.create.missing): the value of the nearest context that has
    set the key, as `getContext(key)` gives it; it throws `missing_context` exactly when neither the current
    context nor an ancestor has set the key, and `lifecycle_outside_component` without a current context. -/
theorem server_create_get (cs : List SCmd) (f : Arg) (K : Nat) (h : Is (srun cs) f .get K) :
    (∀ c, (srun cs).ctx.cur = some c →
      (∀ v, (srun cs).ctx.nearest c (.obj K) = some v → (evalOp (srun cs) (.call f [])).2 = .val v ∧
        ∀ k, (srun cs).arg k = .obj K → (evalOp (srun cs) (.get k)).2 = .val v) ∧
      ((evalOp (srun cs) (.call f [])).2 = .err "missing_context" ↔
        ∀ a ∈ chain (srun cs).ctx.recs c, ∀ e ∈ (srun cs).ctx.setsOf a, svz e.1 (.obj K) = false)) ∧
    ((srun cs).ctx.cur = none → (evalOp (srun cs) (.call f [])).2 = .err "lifecycle_outside_component") := by
  have hm := create_missing (cs.map SCmd.cmd) f K (srun_is cs h)
  have hg := create_get (cs.map SCmd.cmd) f K (srun_is cs h)
  simp only [seval_out, srun_cur, srun_nearest, srun_arg, srun_chain, srun_setsOf]
  exact ⟨fun c hc => ⟨fun v hv => hg c hc v hv, hm.1 c hc⟩, hm.2⟩

/-- **`set(value)` on the server** (context.create.set): it is `setContext(key, value)` for an operand that holds
    the key, and returns the value; without a current context it throws. -/
theorem server_create_set (cs : List SCmd) (f v : Arg) (K : Nat) (h : Is (srun cs) f .set K) :
    (∀ c, (srun cs).ctx.cur = some c → (evalOp (srun cs) (.call f [v])).2 = .val ((srun cs).arg v) ∧
      ∀ k', (evalOp (srun cs) (.call f [v])).1.ctx.nearest c k' =
        if svz (.obj K) k' then some ((srun cs).arg v) else (srun cs).ctx.nearest c k') ∧
    ((srun cs).ctx.cur = none → (evalOp (srun cs) (.call f [v])).2 = .err "lifecycle_outside_component") ∧
    ∀ k, (srun cs).arg k = .obj K → evalOp (srun cs) (.call f [v]) = evalOp (srun cs) (.set k v) := by
  have hm := create_set (cs.map SCmd.cmd) f v K (srun_is cs h)
  refine ⟨fun c hc => ?_, fun hc => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, _, _, _, _, h6⟩ := hm.1 c (by rw [← srun_cur]; exact hc)
    refine ⟨by rw [seval_out, h1, srun_arg], fun k' => ?_⟩
    rw [seval, srun_arg, srun_nearest]
    exact (nearest_cut _ c k').trans (h6 k')
  · rw [seval_out, hm.2.1 (by rw [← srun_cur]; exact hc)]; rfl
  · rw [seval, seval, hm.2.2 k (by rw [← srun_arg]; exact hk)]

/-- **`has()` on the server** (context.create.has): it is `hasContext(key)` for an operand that holds the key: true
    exactly when the current context or an ancestor has set it. -/
theorem server_create_has (cs : List SCmd) (f : Arg) (K : Nat) (h : Is (srun cs) f .has K) :
    (∀ c, (srun cs).ctx.cur = some c → ∃ b, (evalOp (srun cs) (.call f [])).2 = .val (.bool b) ∧
      (b = true ↔ ∃ a ∈ chain (srun cs).ctx.recs c, ∃ e ∈ (srun cs).ctx.setsOf a, svz e.1 (.obj K) = true)) ∧
    ((srun cs).ctx.cur = none → (evalOp (srun cs) (.call f [])).2 = .err "lifecycle_outside_component") ∧
    ∀ k, (srun cs).arg k = .obj K → evalOp (srun cs) (.call f []) = evalOp (srun cs) (.has k) := by
  have hm := create_has (cs.map SCmd.cmd) f K (srun_is cs h)
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [seval_out, srun_cur, srun_chain, srun_setsOf]; exact hm.1
  · simp only [seval_out, srun_cur]; exact hm.2.1
  · rw [seval, seval, hm.2.2 k (by rw [← srun_arg]; exact hk)]

/-- **The key stays unknown to the program** (context.create): in a rendering in which no code reads the keys of
    `getAllContexts()`, no variable, Array or context value is the key of a call of `createContext`. -/
theorem server_key_secret (cs : List SCmd) (hc : ∀ c ∈ cs, c.cmd.readsKey = false) (K : Nat) (hK : IsKey (srun cs).heap K) :
    (∀ a, (srun cs).arg a ≠ .obj K) ∧
      (∀ (i : Nat) (xs : List Val), (srun cs).heap[i]? = some (.arr xs) → .obj K ∉ xs) ∧
      ∀ e ∈ (srun cs).ctx.sets, e.2.2 ≠ .obj K := by
  have h := key_secret (cs.map SCmd.cmd) (by simpa using hc) K (by rw [← srun_heap]; exact hK)
  refine ⟨fun a => by rw [srun_arg]; exact h.1 a, by rw [srun_heap]; exact h.2.1, ?_⟩
  rw [srun_eq]; exact h.2.2.1

/-! ## Snippets and deriveds -/

open SvelteRender.Pkg15Components07 (Cfg Reach Later Stmt Env Instr Settled Query reads snippet_content grow_later inv_reach
  stmt_code query_reads)

/-- **A component element creates its instance below the context that is current** (context.parent.render-tree), in every state that
    a program with snippets, deriveds and functions of other modules reaches, during server rendering and on
    the client: the new context has the current one as its [[Parent]] and becomes current, and it keeps this
    parent in every later state. In the content of a snippet (`e.host`), this parent is the context of
    the component that renders the snippet. -/
theorem rendered_parent {cfg : Cfg} {s t : SvelteRender.Pkg15Components07.St} (hs : Reach cfg s) {runes : Bool}
    {script template children : List Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.comp runes script template children) e :: k)
    (ht : Later cfg (SvelteRender.Pkg15Components07.step cfg s) t) :
    let n := s.x.recs.length
    (SvelteRender.Pkg15Components07.step cfg s).x.cur = some n ∧
    (∃ r, t.x.recs[n]? = some r ∧ r.given = none ∧ r.parent = s.x.cur) ∧
    (∀ c, e.host = some c → s.x.cur = some c) ∧
    ∀ p, s.x.cur = some p → chain t.x.recs n = n :: chain t.x.recs p := by
  intro n
  have h1 : (SvelteRender.Pkg15Components07.step cfg s).x.recs[n]? = some ⟨none, s.x.cur, none⟩ := by
    simp [SvelteRender.Pkg15Components07.step, hk, SvelteRender.Pkg15Components07.exec, SvelteRender.Pkg15Components07.enter, n]
  obtain ⟨r, h2, h3, h4⟩ := (grow_later (.step hs) ht).recs n _ h1
  refine ⟨?_, ⟨r, h2, h3, h4⟩, fun c hc => snippet_content hs hk hc, fun p hp => ?_⟩
  · simp [SvelteRender.Pkg15Components07.step, hk, SvelteRender.Pkg15Components07.exec, SvelteRender.Pkg15Components07.enter, n]
  · have hw := (inv_reach (ht.reach (.step hs))).core.maps.wf
    rw [chain_eq hw h2, h3, h4, hp]

/-- **The reading context functions with a current component context**, wherever the code is: in a script, a template,
    the content of a snippet, a derived or a function of another module, during server rendering and on the
    client, the call logs what the current context and its ancestors have set (context.get, context.has,
    context.all, context.in-reaction). `Settled` excludes entries that an ancestor sets after its descendant
    has first called a context function (implementation-defined). -/
theorem read_anywhere {cfg : Cfg} {s : SvelteRender.Pkg15Components07.St} (hs : Reach cfg s) {l : Nat} {q : Query} {e : Env}
    {k : List Instr} (hk : s.code = .stmt (.read l q) e :: k) {c : Nat} (hc : s.x.cur = some c) (hset : Settled s.x s.born c) :
    (SvelteRender.Pkg15Components07.step cfg s).log = s.log ++ [(l, reads s.x c q)] := by
  have hi := inv_reach hs
  rw [stmt_code cfg hk]
  simp only [query_reads hi.core.maps hc (hi.lt c hc) hset]

/-- **Code that is part of no component has no context** (context.outside): the code of the page, a timer
    callback or an event handler, and the functions that it calls, during server rendering and on the client;
    `setContext`, `getContext`, `hasContext` and `getAllContexts` throw `lifecycle_outside_component`. -/
theorem outside_anywhere {cfg : Cfg} {s : SvelteRender.Pkg15Components07.St} (hs : Reach cfg s)
    (ha : SvelteRender.Pkg15Components07.act s.code = none) {l : Nat} {e : Env} {k : List Instr} :
    (∀ q, s.code = .stmt (.read l q) e :: k →
      (SvelteRender.Pkg15Components07.step cfg s).log = s.log ++ [(l, .err "lifecycle_outside_component")]) ∧
    ∀ kv vv, s.code = .stmt (.set l kv vv) e :: k →
      (SvelteRender.Pkg15Components07.step cfg s).log = s.log ++ [(l, .err "lifecycle_outside_component")] := by
  have hc : s.x.cur = none := by rw [SvelteRender.Pkg15Components07.current hs, ha]; rfl
  refine ⟨fun q hk => ?_, fun kv vv hk => (SvelteRender.Pkg15Components07.set_outside hk hc).1⟩
  rw [stmt_code cfg hk]
  cases q <;> simp [SvelteRender.Pkg15Components07.query, Ctx.get, Ctx.has, Ctx.all, getMap_none hc, outside]

end SvelteSSR.Pkg00Front18
