/-
  Annex D.6 (SvelteRender), package 15-components-06: the contexts of mounted trees
  (context.mount-isolation, sec-mount, component.function.wrapper).

  * `mount_isolation`: at every point of the execution of a mounted tree, every entry that a context
    function can read was set since this tree began to be mounted, or comes from its `context` option;
    with `mounts_apart`, trees mounted before it, with any wrappers, give it nothing.
  * `earlier_trees`, `mount_keeps`: no instance that existed before a tree is mounted reads anything else,
    also in its effects, while the tree is mounted and after it.
  * `node_leaves`: after the mount, the code around it reads what it read before.
  * `wrapper_visible`: the entries that the wrapper function has set are visible to every instance of
    the tree, unless a nearer instance has set the key.
-/
import SvelteRender.Pkg15Components06Context

namespace SvelteRender.Pkg15Components06

/-! ## Points of a program inside an instance or a mount -/

/-- The steps never leave more contexts than they and `n` earlier steps have entered: the execution
    stays inside the context that was entered before them (sec-instantiatecomponent, sec-mount). -/
def stays : Nat → List Cmd → Bool
  | _, [] => true
  | n, .op _ _ :: cs => stays n cs
  | n, .enter :: cs => stays (n + 1) cs
  | n, .mount _ :: cs => stays (n + 1) cs
  | 0, .leave :: _ => false
  | n + 1, .leave :: cs => stays n cs

/-- The number of contexts that the steps have entered and not left, from `n` (sec-instantiatecomponent). -/
def depth : Nat → List Cmd → Nat
  | n, [] => n
  | n, .op _ _ :: cs => depth n cs
  | n, .enter :: cs => depth (n + 1) cs
  | n, .mount _ :: cs => depth (n + 1) cs
  | n, .leave :: cs => depth (n - 1) cs

/-- Whether a step is a `mount` call with the `context` option. -/
def Cmd.hasOpt : Cmd → Bool
  | .mount (some _) => true
  | _ => false

mutual
theorem stays_flat (n : Nat) (cs : List Cmd) : ∀ x : Node, stays n (flat x ++ cs) = stays n cs
  | .op _ _ => rfl
  | .comp body => by
    simp only [flat, List.cons_append, List.append_assoc, stays]
    rw [stays_flatL (n + 1) _ body]; rfl
  | .mount _ body => by
    simp only [flat, List.cons_append, List.append_assoc, stays]
    rw [stays_flatL (n + 1) _ body]; rfl
theorem stays_flatL (n : Nat) (cs : List Cmd) : ∀ xs : List Node, stays n (flatL xs ++ cs) = stays n cs
  | [] => rfl
  | x :: xs => by
    simp only [flatL, List.append_assoc]
    rw [stays_flat n _ x, stays_flatL n _ xs]
end

mutual
theorem depth_flat (n : Nat) (cs : List Cmd) : ∀ x : Node, depth n (flat x ++ cs) = depth n cs
  | .op _ _ => rfl
  | .comp body => by
    simp only [flat, List.cons_append, List.append_assoc, depth]
    rw [depth_flatL (n + 1) _ body]; rfl
  | .mount _ body => by
    simp only [flat, List.cons_append, List.append_assoc, depth]
    rw [depth_flatL (n + 1) _ body]; rfl
theorem depth_flatL (n : Nat) (cs : List Cmd) : ∀ xs : List Node, depth n (flatL xs ++ cs) = depth n cs
  | [] => rfl
  | x :: xs => by
    simp only [flatL, List.append_assoc]
    rw [depth_flat n _ x, depth_flatL n _ xs]
end

theorem stays_append (as bs : List Cmd) : ∀ n, stays n (as ++ bs) = true → stays n as = true := by
  induction as with
  | nil => intro n _; cases n <;> rfl
  | cons a as ih =>
    intro n h
    cases a with
    | leave => cases n with
      | zero => simp [stays] at h
      | succ n => exact ih n h
    | _ => exact ih _ h

/-- Every point of the execution of nodes stays inside the context around them. -/
theorem stays_prefix {Q : List Cmd} {xs : List Node} (h : Q <+: flatL xs) : stays 0 Q = true := by
  obtain ⟨t, ht⟩ := h
  refine stays_append Q t 0 ?_
  rw [ht, ← List.append_nil (flatL xs), stays_flatL]
  rfl

/-! ## The contexts of a tree -/

/-- The contexts at a point inside the context `r` that was entered from the state `x0`, `n` contexts
    deeper: the older records are as they were, the new ones descend from `r`, and only contexts from
    `r` on have set something since (sec-getcontextmap). With `A`, no nested `mount` has the `context`
    option. -/
structure Region (x0 : Ctx) (g : Option (List (Val × Val))) (A : Prop) (n : Nat) (x : Ctx) : Prop where
  len : x0.recs.length < x.recs.length
  old : ∀ i : Nat, i < x0.recs.length → x.recs[i]? = x0.recs[i]?
  root : ∃ m, x.recs[x0.recs.length]? = some ⟨g, x0.cur, m⟩
  new : ∀ (i : Nat) (r : Rec), x0.recs.length < i → x.recs[i]? = some r →
    (∃ p, r.parent = some p ∧ x0.recs.length ≤ p) ∧ (A → r.given = none)
  sets : ∃ ns, x.sets = x0.sets ++ ns ∧ ∀ e ∈ ns, x0.recs.length ≤ e.1
  stk : ∃ (c : Nat) (ds : List Nat), ds.length = n ∧ x0.recs.length ≤ c ∧ (∀ d ∈ ds, x0.recs.length ≤ d) ∧
    x.cur = some c ∧ x.stack = ds.map some ++ (x0.cur :: x0.stack)

theorem region_push {x0 : Ctx} (g : Option (List (Val × Val))) (A : Prop) : Region x0 g A 0 (x0.push g) := by
  refine ⟨by simp [Ctx.push], fun i hi => push_get_lt x0 g hi, ⟨_, push_get_new x0 g⟩, ?_,
    ⟨[], by simp [Ctx.push], by simp⟩, ⟨x0.recs.length, [], rfl, Nat.le_refl _, by simp, rfl, rfl⟩⟩
  intro i r hi hr
  have := (List.getElem?_eq_some_iff.mp hr).1
  simp [Ctx.push] at this; omega

theorem region_acts {x0 x y : Ctx} {g : Option (List (Val × Val))} {A : Prop} {n : Nat} (h : Region x0 g A n x)
    (ha : Acts x y) : Region x0 g A n y := by
  have key : ∀ (c : Nat) (M : SvelteRender.Comp.CMap Val Val) (ns : List (Nat × Val × Val)), x.cur = some c →
      (∀ e ∈ ns, e.1 = c) →
      Region x0 g A n { x with recs := setMap x.recs c M, sets := x.sets ++ ns } := by
    intro c M ns hc hns
    obtain ⟨c', ds, h1, h2, h3, h4, h5⟩ := h.stk
    have : c' = c := by rw [hc] at h4; exact (Option.some.inj h4).symm
    subst this
    refine ⟨by simpa [setMap] using h.len, ?_, ?_, ?_, ?_, ⟨c', ds, h1, h2, h3, h4, h5⟩⟩
    · intro i hi
      simp only [setMap_get, ite_eq_right (show ¬ c' = i by omega)]
      exact h.old i hi
    · obtain ⟨m, hm⟩ := h.root
      simp only [setMap_get, hm]
      split
      · exact ⟨some M, rfl⟩
      · exact ⟨m, rfl⟩
    · intro i r hi hr
      simp only [setMap_get] at hr
      split at hr
      · obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp hr
        exact h.new i r' hi h1
      · exact h.new i r hi hr
    · obtain ⟨ms, h6, h7⟩ := h.sets
      refine ⟨ms ++ ns, by simp [h6], ?_⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact h7 e he
      · rw [hns e he]; exact h2
  cases ha with
  | same => exact h
  | touch hc => simpa using key _ (mapOf x.recs _) [] hc (by simp)
  | sets hc k v => exact key _ _ _ hc (by simp)

theorem region_enter {x0 x : Ctx} {g : Option (List (Val × Val))} {A : Prop} {n : Nat} (h : Region x0 g A n x)
    (g' : Option (List (Val × Val))) (hA : A → g' = none) : Region x0 g A (n + 1) (x.push g') := by
  obtain ⟨c, ds, h1, h2, h3, h4, h5⟩ := h.stk
  have hl := h.len
  refine ⟨by simp [Ctx.push]; omega, ?_, ?_, ?_, h.sets,
    ⟨x.recs.length, c :: ds, by simp [h1], by omega, ?_, rfl, by simp [Ctx.push, h4, h5]⟩⟩
  · intro i hi; rw [push_get_lt x g' (by omega)]; exact h.old i hi
  · obtain ⟨m, hm⟩ := h.root
    exact ⟨m, by rw [push_get_lt x g' hl]; exact hm⟩
  · intro i r hi hr
    by_cases hx : i < x.recs.length
    · rw [push_get_lt x g' hx] at hr; exact h.new i r hi hr
    · have hl : i < (x.push g').recs.length := (List.getElem?_eq_some_iff.mp hr).1
      have : i = x.recs.length := by simp [Ctx.push] at hl; omega
      subst this
      rw [push_get_new] at hr
      cases hr
      exact ⟨⟨c, h4, h2⟩, hA⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h2
    · exact h3 d hd

theorem region_leave {x0 x : Ctx} {g : Option (List (Val × Val))} {A : Prop} {n : Nat}
    (h : Region x0 g A (n + 1) x) : Region x0 g A n x.pop := by
  obtain ⟨c, ds, h1, h2, h3, h4, h5⟩ := h.stk
  cases ds with
  | nil => simp at h1
  | cons d ds =>
    have : x.pop = { x with cur := some d, stack := ds.map some ++ (x0.cur :: x0.stack) } := by
      simp [Ctx.pop, h5]
    rw [this]
    exact ⟨h.len, h.old, h.root, h.new, h.sets,
      ⟨d, ds, by simpa using h1, h3 d (by simp), fun e he => h3 e (by simp [he]), rfl, rfl⟩⟩

theorem region_run {x0 : Ctx} {g : Option (List (Val × Val))} {A : Prop} (Q : List Cmd) : ∀ (n : Nat) (s : St),
    Inv s.ctx → Region x0 g A n s.ctx → stays n Q = true → (A → ∀ c ∈ Q, c.hasOpt = false) →
    Region x0 g A (depth n Q) (Q.foldl step s).ctx := by
  induction Q with
  | nil => intro n s _ h _ _; exact h
  | cons q Q ih =>
    intro n s hi h hs hA
    have hA' : A → ∀ c ∈ Q, c.hasOpt = false := fun a c hc => hA a c (by simp [hc])
    have hi' := inv_step hi q
    cases q with
    | op d o => exact ih n _ hi' (region_acts h (acts_evalOp hi o)) hs hA'
    | enter => exact ih (n + 1) _ hi' (region_enter h none fun _ => rfl) hs hA'
    | mount opt =>
      refine ih (n + 1) _ hi' (region_enter h _ ?_) hs hA'
      intro a
      have := hA a (.mount opt) (by simp)
      cases opt with
      | none => rfl
      | some _ => simp [Cmd.hasOpt] at this
    | leave => cases n with
      | zero => simp [stays] at hs
      | succ n => exact ih n _ hi' (region_leave h) hs hA'

/-- The chain of a context of the region: contexts of the region, and then, when the region was entered
    without the `context` option, the chain of the context that was current before it
    (component.mount.context-parent). -/
theorem region_chain {x0 x : Ctx} {g : Option (List (Val × Val))} {A : Prop} {n : Nat} (hi0 : Inv x0) (hi : Inv x)
    (h : Region x0 g A n x) : ∀ (N c : Nat), c ≤ N → x0.recs.length ≤ c → c < x.recs.length →
    let up := match g, x0.cur with
      | none, some p => chain x0.recs p
      | _, _ => []
    (∀ a ∈ chain x.recs c, x0.recs.length ≤ a ∨ a ∈ up) ∧
      (A → ∃ pre, chain x.recs c = pre ++ x0.recs.length :: up ∧ ∀ a ∈ pre, x0.recs.length < a) := by
  intro N
  induction N with
  | zero => ?_
  | succ N ih => ?_
  all_goals
    intro c hN hc hl up
    by_cases e : c = x0.recs.length
    · subst e
      obtain ⟨m, hm⟩ := h.root
      have h1 : chain x.recs x0.recs.length = x0.recs.length :: up := by
        rw [chain_eq hi.wf hm]
        congr 1
        simp only [up]
        cases g with
        | some _ => rfl
        | none =>
          cases hp : x0.cur with
          | none => rfl
          | some p =>
            have := hi0.lt p (by simp [hp])
            exact chain_congr hi0.wf p fun i hi => by rw [h.old i (by omega)]
      refine ⟨?_, fun _ => ⟨[], h1, by simp⟩⟩
      intro a ha
      rw [h1] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .inl (Nat.le_refl _)
      · exact .inr ha
    · have hr := List.getElem?_eq_getElem hl
      obtain ⟨⟨p, hp, hpl⟩, hg⟩ := h.new c _ (by omega) hr
      have hlt := hi.wf c _ hr p hp
      first
      | (exfalso; omega)
      | (have ih := ih p (by omega) hpl (by omega)
         have h1 := chain_eq hi.wf hr
         rw [hp] at h1
         constructor
         · intro a ha
           rw [h1] at ha
           cases hgv : x.recs[c].given <;> simp only [hgv] at ha
           · rcases List.mem_cons.mp ha with rfl | ha
             · exact .inl hc
             · exact ih.1 a ha
           · simp only [List.mem_singleton] at ha
             subst ha; exact .inl hc
         · intro a
           rw [hg a] at h1
           obtain ⟨pre, h2, h3⟩ := ih.2 a
           refine ⟨c :: pre, by rw [h1]; simp only [h2]; rfl, ?_⟩
           intro b hb
           rcases List.mem_cons.mp hb with rfl | hb
           · omega
           · exact h3 b hb)

theorem region_mount (cs : List Cmd) (opt : Option (List (Arg × Arg))) (Q : List Cmd) (hQ : stays 0 Q = true)
    {A : Prop} (hA : A → ∀ c ∈ Q, c.hasOpt = false) :
    Region (run cs).ctx (opt.map (·.map fun e => ((run cs).arg e.1, (run cs).arg e.2))) A (depth 0 Q)
      (run (cs ++ .mount opt :: Q)).ctx := by
  rw [run_append]
  exact region_run Q 0 _ (inv_step (inv_run cs) (.mount opt)) (region_push _ A) hQ hA

theorem region_comp (cs : List Cmd) (Q : List Cmd) (hQ : stays 0 Q = true)
    {A : Prop} (hA : A → ∀ c ∈ Q, c.hasOpt = false) :
    Region (run cs).ctx none A (depth 0 Q) (run (cs ++ .enter :: Q)).ctx := by
  rw [run_append]
  exact region_run Q 0 _ (inv_step (inv_run cs) .enter) (region_push _ A) hQ hA

/-! ## The theorems -/

theorem lastSet_mem {k v : Val} {es : List (Val × Val)} (h : lastSet k es = some v) :
    ∃ e ∈ es, svz e.1 k = true ∧ e.2 = v := by
  simp only [lastSet, Option.map_eq_some_iff] at h
  obtain ⟨e, h1, h2⟩ := h
  have := List.find?_some h1
  exact ⟨e, List.mem_reverse.mp (List.mem_of_find?_eq_some h1), by simpa using this, h2⟩

theorem mem_setBy {sets : List (Nat × Val × Val)} {a : Nat} {e : Val × Val} (h : e ∈ setBy sets [a]) :
    (a, e) ∈ sets := by
  simp only [setBy, List.mem_filterMap, List.mem_singleton] at h
  obtain ⟨⟨b, e'⟩, h1, h2⟩ := h
  split at h2
  · next hb => cases h2; simp only at hb; subst hb; exact h1
  · cases h2

/-- The contexts that are current in a mounted tree: at every point `Q` of the execution of the body
    of a `mount` call, the current context is one of this tree, and its ancestors are contexts of this
    tree and, when there is no `context` option, the contexts that were visible where `mount` was called
    (context.mount-isolation, component.mount.context-parent). -/
theorem mount_chain (cs : List Cmd) (opt : Option (List (Arg × Arg))) (body : List Node) (Q : List Cmd)
    (hQ : Q <+: flatL body) :
    let s0 := run cs
    let s := run (cs ++ .mount opt :: Q)
    ∃ c, s.ctx.cur = some c ∧ s0.ctx.recs.length ≤ c ∧ ∀ a ∈ chain s.ctx.recs c,
      s0.ctx.recs.length ≤ a ∨ (opt = none ∧ ∃ p, s0.ctx.cur = some p ∧ a ∈ chain s0.ctx.recs p) := by
  intro s0 s
  have h := region_mount cs opt Q (stays_prefix hQ) (A := False) (fun h => h.elim)
  obtain ⟨c, _, _, hc, _, hcur, _⟩ := h.stk
  have hi := inv_run (cs ++ .mount opt :: Q)
  refine ⟨c, hcur, hc, fun a ha => ?_⟩
  rcases (region_chain (inv_run cs) hi h c c (Nat.le_refl _) hc (hi.lt c (List.mem_cons.mpr (.inl hcur.symm)))).1 a ha with h | h
  · exact .inl h
  · right
    cases opt with
    | some _ => simp at h
    | none =>
      cases hp : (run cs).ctx.cur with
      | none => simp [hp] at h
      | some p => exact ⟨rfl, p, rfl, by simpa [hp] using h⟩

/-- **A mounted tree sees no context of another tree** (context.mount-isolation): let a tree be mounted
    after any program `cs` (which may have mounted other trees, with wrapper functions that set context),
    with the `context` option, or where no component context is current. At every point of the execution of
    its body (its wrapper function and its instances), every value that `getContext`, `hasContext`,
    `getAllContexts` and the functions of `createContext` can find under a key was set by a `setContext`
    call made since this `mount` call began, by the current instance or one of its ancestors in this tree
    (so not by the wrapper or an instance of a tree that code of this tree has mounted), or is an entry of
    its `context` option (or of that of a nested `mount` call whose tree is being initialized). -/
theorem mount_isolation (cs : List Cmd) (opt : Option (List (Arg × Arg))) (body : List Node) (Q : List Cmd)
    (hQ : Q <+: flatL body) (h0 : (run cs).ctx.cur = none ∨ opt.isSome = true) :
    let s0 := run cs
    let s := run (cs ++ .mount opt :: Q)
    ∃ c, s.ctx.cur = some c ∧ ∀ k v, s.ctx.nearest c k = some v →
      (∃ e ∈ s.ctx.sets.drop s0.ctx.sets.length, s0.ctx.recs.length ≤ e.1 ∧ e.1 ∈ chain s.ctx.recs c ∧ svz e.2.1 k = true ∧ e.2.2 = v) ∨
      (∃ es, opt = some es ∧ ∃ e ∈ es, svz (s0.arg e.1) k = true ∧ s0.arg e.2 = v) ∨
      (∃ a r es, s0.ctx.recs.length < a ∧ a ∈ chain s.ctx.recs c ∧ s.ctx.recs[a]? = some r ∧ r.given = some es ∧
        ∃ e ∈ es, svz e.1 k = true ∧ e.2 = v) := by
  intro s0 s
  have h := region_mount cs opt Q (stays_prefix hQ) (A := False) (fun h => h.elim)
  obtain ⟨c, hcur, _, hch⟩ := mount_chain cs opt body Q hQ
  refine ⟨c, hcur, fun k v hv => ?_⟩
  obtain ⟨a, ha, hla⟩ := List.exists_of_findSome?_eq_some hv
  have hal : s0.ctx.recs.length ≤ a := by
    rcases hch a ha with h | ⟨h1, p, h2, _⟩
    · exact h
    · subst h1; rcases h0 with h0 | h0
      · rw [show s0.ctx.cur = none from h0] at h2; cases h2
      · cases h0
  obtain ⟨e, he, hk, hev⟩ := lastSet_mem hla
  rcases List.mem_append.mp he with he | he
  · right
    simp only [givenOf] at he
    split at he
    · next r hr =>
      by_cases e0 : a = s0.ctx.recs.length
      · left
        subst e0
        obtain ⟨m, hm⟩ := h.root
        rw [hm] at hr; cases hr
        cases opt with
        | none => simp at he
        | some es =>
          simp only [Option.map_some, Option.getD_some, List.mem_map] at he
          obtain ⟨e', h1, rfl⟩ := he
          exact ⟨es, rfl, e', h1, hk, hev⟩
      · right
        cases hg : r.given with
        | none => simp [hg] at he
        | some es => exact ⟨a, r, es, by omega, ha, hr, hg, e, by simpa [hg] using he, hk, hev⟩
    · simp at he
  · left
    have hm := mem_setBy he
    obtain ⟨ns, h1, _⟩ := h.sets
    have hs : s.ctx.sets = s0.ctx.sets ++ ns := h1
    refine ⟨(a, e), ?_, hal, ha, hk, hev⟩
    rw [hs, List.drop_left]
    rw [hs, List.mem_append] at hm
    rcases hm with hm | hm
    · have h2 : a < s0.ctx.recs.length := (inv_run cs).old _ hm
      exact absurd hal (Nat.not_le_of_lt h2)
    · exact hm

/-- **After a `mount` call or an instance, the code around it is where it was**: the same component
    context is current, and every key has the value in it that it had (context.mount-isolation: the
    wrapper of a tree sets nothing for the component whose code mounts it, or for the trees that are
    mounted next). -/
theorem node_leaves (cs : List Cmd) (n : Node) (hn : ∀ d o, n ≠ .op d o) :
    let s0 := run cs
    let s := run (cs ++ flat n)
    s.ctx.cur = s0.ctx.cur ∧ s.ctx.stack = s0.ctx.stack ∧
      ∀ c, s0.ctx.cur = some c → ∀ k, s.ctx.nearest c k = s0.ctx.nearest c k := by
  intro s0 s
  have key : ∀ (g : Option (List (Val × Val))) (body : List Node) (s1 : St), Inv s1.ctx →
      Region s0.ctx g False (depth 0 (flatL body)) s1.ctx →
      (step s1 .leave).ctx.cur = s0.ctx.cur ∧ (step s1 .leave).ctx.stack = s0.ctx.stack ∧
      ∀ c, s0.ctx.cur = some c → ∀ k, (step s1 .leave).ctx.nearest c k = s0.ctx.nearest c k := by
    intro g body s1 hi h
    have hd : depth 0 (flatL body) = 0 := by
      rw [← List.append_nil (flatL body), depth_flatL]; rfl
    rw [hd] at h
    obtain ⟨c1, ds, h1, _, _, _, h5⟩ := h.stk
    have : ds = [] := List.length_eq_zero_iff.mp h1
    subst this
    have hp : (step s1 .leave).ctx = { s1.ctx with cur := s0.ctx.cur, stack := s0.ctx.stack } := by
      simp [step, Ctx.pop, h5]
    rw [hp]
    refine ⟨rfl, rfl, fun c hc k => ?_⟩
    have hl := (inv_run cs).lt c (by simp [show (run cs).ctx.cur = some c from hc])
    simp only [nearest_visible]
    congr 1
    apply visible_congr (inv_run cs).wf c
    · intro i hi; rw [h.old i (Nat.lt_of_le_of_lt hi hl)]
    · intro i hi
      have := chain_le (inv_run cs).wf _ _ (Nat.le_refl _) i hi
      obtain ⟨ns, h6, h7⟩ := h.sets
      show setBy s1.ctx.sets [i] = _
      rw [h6, setBy_append]
      have : setBy ns [i] = [] := by
        simp only [setBy, List.filterMap_eq_nil_iff, List.mem_singleton]
        intro e he
        have := h7 e he
        rw [ite_eq_right (by have : c < s0.ctx.recs.length := hl; omega)]
      rw [this, List.append_nil]
  cases n with
  | op d o => exact absurd rfl (hn d o)
  | comp body =>
    have e : cs ++ flat (.comp body) = (cs ++ .enter :: flatL body) ++ [.leave] := by simp [flat]
    have := key none body _ (inv_run _) (region_comp cs (flatL body) (stays_prefix (List.prefix_refl _))
      (fun h => h.elim))
    simp only [s, e, run_snoc]; exact this
  | mount opt body =>
    have e : cs ++ flat (.mount opt body) = (cs ++ .mount opt :: flatL body) ++ [.leave] := by simp [flat]
    have := key _ body _ (inv_run _) (region_mount cs opt (flatL body) (stays_prefix (List.prefix_refl _))
      (fun h => h.elim))
    simp only [s, e, run_snoc]; exact this

theorem acts_cur {x y : Ctx} (h : Acts x y) : y.cur = x.cur := by cases h <;> rfl

/-- The current context after any nodes is the one before them (sec-instantiatecomponent step 6). -/
theorem nodes_cur (xs : List Node) : ∀ cs : List Cmd, (run (cs ++ flatL xs)).ctx.cur = (run cs).ctx.cur := by
  induction xs with
  | nil => intro cs; simp [flatL]
  | cons x xs ih =>
    intro cs
    rw [flatL, ← List.append_assoc, ih]
    cases x with
    | op d o =>
      rw [flat, run_snoc]
      have := acts_evalOp (inv_run cs) o
      exact acts_cur this
    | comp body => exact (node_leaves cs (.comp body) (by simp)).1
    | mount opt body => exact (node_leaves cs (.mount opt body) (by simp)).1

/-- **Trees mounted one after the other do not see each other** (context.mount-isolation): for any
    nodes `before` that run outside of a component (an event handler, say, that mounts any trees with any
    wrapper functions), a key that neither the code of the next tree nor its `context` option, nor that of a
    `mount` call in it, has set is not set for any instance of this tree: `getContext` gives undefined and
    `hasContext` false, whatever the wrappers of the other trees have set. -/
theorem mounts_apart (before : List Node) (opt : Option (List (Arg × Arg))) (body : List Node) (Q : List Cmd)
    (hQ : Q <+: flatL body) (k : Arg) :
    let s0 := run (flatL before)
    let s := run (flatL before ++ .mount opt :: Q)
    (∀ e ∈ s.ctx.sets.drop s0.ctx.sets.length, svz e.2.1 (s.arg k) = false) →
    (∀ (a : Nat) (r : Rec) (es : List (Val × Val)), s0.ctx.recs.length ≤ a → s.ctx.recs[a]? = some r →
      r.given = some es → ∀ e ∈ es, svz e.1 (s.arg k) = false) →
    (evalOp s (.get k)).2 = .val .undef ∧ (evalOp s (.has k)).2 = .val (.bool false) := by
  intro s0 s h1 h2
  have hc0 : (run (flatL before)).ctx.cur = none := by
    have := nodes_cur before []
    rw [List.nil_append] at this
    exact this
  obtain ⟨c, hcur, h⟩ := mount_isolation (flatL before) opt body Q hQ (.inl hc0)
  have hreg := region_mount (flatL before) opt Q (stays_prefix hQ) (A := False) (fun h => h.elim)
  have hn : s.ctx.nearest c (s.arg k) = none := by
    cases hv : s.ctx.nearest c (s.arg k) with
    | none => rfl
    | some v =>
      exfalso
      rcases h _ _ hv with ⟨e, he, _, _, hk, _⟩ | ⟨es, ho, e, he, hk, _⟩ | ⟨a, r, es, ha, _, hr, hg, e, he, hk, _⟩
      · rw [h1 e he] at hk; cases hk
      · obtain ⟨m, hm⟩ := hreg.root
        subst ho
        have := h2 _ _ _ (Nat.le_refl _) hm rfl (s0.arg e.1, s0.arg e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
        rw [this] at hk; cases hk
      · rw [h2 a r es (Nat.le_of_lt ha) hr hg e he] at hk; cases hk
  have := read_nearest _ k c hcur
  simp only [show (run (flatL before ++ .mount opt :: Q)) = s from rfl, hn] at this
  simpa using this

/-- **The context that the wrapper function sets is visible to the instances of its tree**
    (context.mount-isolation, component.function.wrapper): let `mount` run the code `W` of a wrapper
    function and then the component. At every point `Q` of the initialization of the component and its
    descendants, at any depth, a key that no nearer instance has set has the value that it had for the
    wrapper function when it called the component, whatever `W` is. (Without a nested `mount` with the
    `context` option, whose tree does not inherit.) -/
theorem wrapper_visible (cs : List Cmd) (opt : Option (List (Arg × Arg))) (W body : List Node) (Q : List Cmd)
    (hQ : Q <+: flatL body) (hopt : ∀ c ∈ Q, c.hasOpt = false) :
    let r := (run cs).ctx.recs.length
    let w := run (cs ++ .mount opt :: flatL W)
    let s := run (cs ++ .mount opt :: flatL W ++ .enter :: Q)
    w.ctx.cur = some r ∧ ∃ c, s.ctx.cur = some c ∧ ∀ k,
      (∀ a ∈ chain s.ctx.recs c, w.ctx.recs.length ≤ a → lastSet k (s.ctx.setsOf a) = none) →
      s.ctx.nearest c k = w.ctx.nearest r k := by
  intro r w s
  have hw : w.ctx.cur = some r := by
    show (run (cs ++ .mount opt :: flatL W)).ctx.cur = _
    have e : cs ++ .mount opt :: flatL W = (cs ++ [.mount opt]) ++ flatL W := by simp
    rw [e, nodes_cur, run_snoc]; rfl
  refine ⟨hw, ?_⟩
  have h := region_comp (cs ++ .mount opt :: flatL W) Q (stays_prefix hQ) (A := True) (fun _ => hopt)
  obtain ⟨c, _, _, hc, _, hcur, _⟩ := h.stk
  have hi := inv_run (cs ++ .mount opt :: flatL W ++ .enter :: Q)
  have hi0 := inv_run (cs ++ .mount opt :: flatL W)
  refine ⟨c, hcur, fun k hk => ?_⟩
  obtain ⟨pre, h1, h2⟩ := (region_chain hi0 hi h c c (Nat.le_refl _) hc (hi.lt c (List.mem_cons.mpr (.inl hcur.symm)))).2 trivial
  rw [show (run (cs ++ Cmd.mount opt :: flatL W)).ctx.cur = some r from hw] at h1
  simp only at h1
  have h3 : ∀ a ∈ pre ++ [w.ctx.recs.length], lastSet k (s.ctx.setsOf a) = none := by
    intro a ha
    apply hk a
    · show a ∈ chain (run _).ctx.recs c
      rw [h1]
      rcases List.mem_append.mp ha with ha | ha
      · simp [ha]
      · simp only [List.mem_singleton] at ha; subst ha; simp [w]
    · rcases List.mem_append.mp ha with ha | ha
      · exact Nat.le_of_lt (h2 a ha)
      · simp only [List.mem_singleton] at ha; omega
  have h4 : chain s.ctx.recs c = (pre ++ [w.ctx.recs.length]) ++ chain w.ctx.recs r := by
    show chain (run _).ctx.recs c = _
    rw [h1]; simp [w]
  simp only [Ctx.nearest]
  rw [h4, List.findSome?_append, List.findSome?_eq_none_iff.mpr h3, Option.none_or]
  have hlr := hi0.lt r (by have := hw; simp [w] at this; simp [this])
  have h5 : ∀ a ∈ chain w.ctx.recs r, s.ctx.setsOf a = w.ctx.setsOf a := by
    intro a ha
    have hal : a < w.ctx.recs.length := Nat.lt_of_le_of_lt (chain_le hi0.wf _ _ (Nat.le_refl _) a ha) hlr
    simp only [Ctx.setsOf]
    congr 1
    · exact givenOf_congr a (by rw [h.old a hal])
    · obtain ⟨ns, h6, h7⟩ := h.sets
      show setBy (run _).ctx.sets [a] = _
      rw [h6, setBy_append]
      have : setBy ns [a] = [] := by
        simp only [setBy, List.filterMap_eq_nil_iff, List.mem_singleton]
        intro e he
        have : w.ctx.recs.length ≤ e.1 := h7 e he
        rw [ite_eq_right (by omega)]
      rw [this, List.append_nil]
  generalize chain w.ctx.recs r = l at h5
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    rw [h5 a (by simp), ih fun b hb => h5 b (by simp [hb])]

/-! ## Trees that were mounted before -/

/-- When the older records are as they were, an effect of an older instance reads what it read
    (sec-getcontextmap). -/
theorem reads_old {x0 x : Ctx} (h0 : Inv x0) (h : Inv x) (hl : x0.recs.length ≤ x.recs.length)
    (ho : ∀ i : Nat, i < x0.recs.length → x.recs[i]? = x0.recs[i]?) {d : Nat} (hd : d < x0.recs.length) :
    (x.inEffect d).all.2 = (x0.inEffect d).all.2 ∧
      ∀ k, ((x.inEffect d).get k).2 = ((x0.inEffect d).get k).2 ∧
        ((x.inEffect d).has k).2 = ((x0.inEffect d).has k).2 := by
  have hm : mapOf x.recs d = mapOf x0.recs d :=
    mapOf_congr h0.wf d fun i hi => by rw [ho i (Nat.lt_of_le_of_lt hi hd)]
  have h1 := getMap_eq (x := x.inEffect d) h.wf rfl (Nat.lt_of_lt_of_le hd hl)
  have h2 := getMap_eq (x := x0.inEffect d) h0.wf rfl hd
  have h3 : mapOf (x.inEffect d).recs d = mapOf (x0.inEffect d).recs d := hm
  rw [h3] at h1
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · simp only [Ctx.all, h1, h2]
  · simp only [Ctx.get, h1, h2]
  · simp only [Ctx.has, h1, h2]

/-- **A `mount` call changes nothing for the instances that exist** (context.mount-isolation): at every point
    of the execution of the tree, its wrapper function included, `getContext`, `hasContext` and
    `getAllContexts` in an effect of any instance created before the call, of whatever tree, give what they
    gave before the call. -/
theorem mount_keeps (cs : List Cmd) (opt : Option (List (Arg × Arg))) (body : List Node) (Q : List Cmd)
    (hQ : Q <+: flatL body) (d : Nat) (hd : d < (run cs).ctx.recs.length) :
    let x0 := (run cs).ctx
    let x := (run (cs ++ .mount opt :: Q)).ctx
    (x.inEffect d).all.2 = (x0.inEffect d).all.2 ∧
      ∀ k, ((x.inEffect d).get k).2 = ((x0.inEffect d).get k).2 ∧
        ((x.inEffect d).has k).2 = ((x0.inEffect d).has k).2 := by
  have h := region_mount cs opt Q (stays_prefix hQ) (A := False) (fun h => h.elim)
  exact reads_old (inv_run cs) (inv_run _) (Nat.le_of_lt h.len) h.old hd

/-- The contexts of the state `x0` are as they were, and none of them can become current by leaving
    another one (sec-currentcomponentcontext). -/
structure Past (x0 x : Ctx) : Prop where
  len : x0.recs.length ≤ x.recs.length
  old : ∀ i : Nat, i < x0.recs.length → x.recs[i]? = x0.recs[i]?
  new : ∀ c, some c ∈ x.cur :: x.stack → x0.recs.length ≤ c

theorem past_push {x0 x : Ctx} (h : Past x0 x) (g : Option (List (Val × Val))) : Past x0 (x.push g) := by
  have hl := h.len
  refine ⟨by simp [Ctx.push]; omega, fun i hi => ?_, fun c hc => ?_⟩
  · rw [push_get_lt x g (by omega)]; exact h.old i hi
  · rcases List.mem_cons.mp hc with hc | hc
    · cases hc; exact hl
    · exact h.new c hc

theorem past_acts {x0 x y : Ctx} (h : Past x0 x) (ha : Acts x y) : Past x0 y := by
  have key : ∀ (c : Nat) (M : SvelteRender.Comp.CMap Val Val), x.cur = some c →
      x0.recs.length ≤ (setMap x.recs c M).length ∧
      ∀ i : Nat, i < x0.recs.length → (setMap x.recs c M)[i]? = x0.recs[i]? := by
    intro c M hc
    have := h.new c (by simp [hc])
    refine ⟨by simpa [setMap] using h.len, fun i hi => ?_⟩
    simp only [setMap_get, ite_eq_right (show ¬ c = i by omega)]
    exact h.old i hi
  cases ha with
  | same => exact h
  | touch hc => exact ⟨(key _ _ hc).1, (key _ _ hc).2, h.new⟩
  | sets hc k v => exact ⟨(key _ _ hc).1, (key _ _ hc).2, h.new⟩

theorem past_run {x0 : Ctx} (Q : List Cmd) : ∀ s : St, Inv s.ctx → Past x0 s.ctx → Past x0 (Q.foldl step s).ctx := by
  induction Q with
  | nil => exact fun _ _ h => h
  | cons q Q ih =>
    intro s hi h
    refine ih _ (inv_step hi q) ?_
    cases q with
    | op d o => exact past_acts h (acts_evalOp hi o)
    | enter => exact past_push h _
    | mount opt => exact past_push h _
    | leave =>
      show Past x0 s.ctx.pop
      unfold Ctx.pop
      split
      · exact h
      · next c cs hs => exact ⟨h.len, h.old, fun d hd => h.new d (by rw [hs]; exact List.mem_cons_of_mem _ hd)⟩

/-- The contexts to restore after any nodes are those before them (sec-instantiatecomponent step 6). -/
theorem nodes_stack (xs : List Node) : ∀ cs : List Cmd, (run (cs ++ flatL xs)).ctx.stack = (run cs).ctx.stack := by
  induction xs with
  | nil => intro cs; simp [flatL]
  | cons x xs ih =>
    intro cs
    rw [flatL, ← List.append_assoc, ih]
    cases x with
    | op d o =>
      rw [flat, run_snoc]
      have := acts_evalOp (inv_run cs) o
      show (evalOp (run cs) o).1.ctx.stack = _
      generalize (evalOp (run cs) o).1.ctx = y at this
      cases this <;> rfl
    | comp body => exact (node_leaves cs (.comp body) (by simp)).2.1
    | mount opt body => exact (node_leaves cs (.mount opt body) (by simp)).2.1

/-- **Trees mounted later are not seen by the trees mounted before them** (context.mount-isolation): let code
    outside of a component run `before`, and then any steps `Q`: a prefix of any other code, which mounts any
    trees with any wrapper functions and `context` options. After them, `getContext`, `hasContext` and
    `getAllContexts` in an effect of any instance that `before` has created give what they gave before
    them. -/
theorem earlier_trees (before : List Node) (Q : List Cmd) (d : Nat)
    (hd : d < (run (flatL before)).ctx.recs.length) :
    let x0 := (run (flatL before)).ctx
    let x := (run (flatL before ++ Q)).ctx
    (x.inEffect d).all.2 = (x0.inEffect d).all.2 ∧
      ∀ k, ((x.inEffect d).get k).2 = ((x0.inEffect d).get k).2 ∧
        ((x.inEffect d).has k).2 = ((x0.inEffect d).has k).2 := by
  have hc : (run (flatL before)).ctx.cur = none := by
    have := nodes_cur before []; rw [List.nil_append] at this; exact this
  have hs : (run (flatL before)).ctx.stack = [] := by
    have := nodes_stack before []; rw [List.nil_append] at this; exact this
  have h : Past (run (flatL before)).ctx (run (flatL before ++ Q)).ctx := by
    rw [run_append]
    exact past_run Q _ (inv_run _) ⟨Nat.le_refl _, fun _ _ => rfl, by simp [hc, hs]⟩
  exact reads_old (inv_run _) (inv_run _) h.len h.old hd

end SvelteRender.Pkg15Components06
