/-
  Annex D.5 (SvelteStatic), package 08-async-01: IsSuspendingAwait (sec-issuspendingawait) on the
  ECMAScript syntax tree.

  The models before this package read the answers of ContainsTopLevelAwait from an oracle, or from
  the spans of the scope analysis. Here the position of a node is its path in the tree: the list of
  its ancestors, nearest first, each with the slot (callee, argument, binding target, initializer)
  through which the path continues. `At` states that a node has a path, on the constructors only;
  `Suspending` transcribes the steps of IsSuspendingAwait on the path. The executable parts are
  `occsFrom` (all nodes with their paths) and `suspB`; `mem_occsFrom` and `suspB_iff` prove that
  they decide `At` and `Suspending`.

  ECMAScript syntax stays an oracle: the tree is a parameter of every definition and theorem.
-/
import SvelteStatic.UnifiedFull

namespace SvelteStatic.Pkg08Async01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## Paths -/

/-- How a node hangs below its parent, as far as sec-issuspendingawait distinguishes: the callee of
    a call, an argument of a call, the binding target of a declarator, its initializer, or any
    other child. -/
inductive Slot where
  | callee | arg | target | init | other
deriving Repr, DecidableEq, Inhabited

/-- The children of a node with their slots, in source order (sec-issuspendingawait). -/
def slots : Es → List (Slot × Es)
  | .call f args _ _ => (.callee, f) :: args.map (fun a => (.arg, a))
  | .declarator t i _ => (.target, t) :: i.map (fun a => (.init, a))
  | e => (children e).map (fun a => (.other, a))

/-- The slots list exactly the children of the node (sec-issuspendingawait). -/
theorem slots_children (e : Es) : (slots e).map (·.2) = children e := by
  cases e <;> simp [slots, children, Function.comp_def]

theorem slot_child {e c : Es} {s : Slot} (h : (s, c) ∈ slots e) : c ∈ children e := by
  rw [← slots_children]; exact List.mem_map.mpr ⟨_, h, rfl⟩

/-- One step of a path: an ancestor and the slot through which the path continues
    (sec-issuspendingawait). -/
structure Step where
  node : Es
  slot : Slot
deriving Inhabited

/-- `At r p n`: the node `n` occurs in the tree `r` below the ancestors `p`, nearest first
    (sec-issuspendingawait step 2: "searching outwards from node"). -/
inductive At : Es → List Step → Es → Prop
  | root (r : Es) : At r [] r
  | child {r e c : Es} {p : List Step} {s : Slot} : At r p e → (s, c) ∈ slots e → At r (⟨e, s⟩ :: p) c

/-- The nodes of a tree with their paths, in preorder; `p` is the path of the tree itself
    (sec-issuspendingawait). -/
def occsFrom (p : List Step) (e : Es) : List (List Step × Es) :=
  (p, e) :: (slots e).attach.flatMap (fun x => occsFrom (⟨e, x.1.1⟩ :: p) x.1.2)
termination_by sizeOf e
decreasing_by exact sizeOf_lt_of_mem_children (slot_child x.2)

theorem At.graft {e c : Es} {s : Slot} (h : (s, c) ∈ slots e) {p : List Step} {n : Es}
    (hn : At c p n) : At e (p ++ [⟨e, s⟩]) n := by
  induction hn with
  | root => exact .child (.root e) h
  | child _ hs ih => exact .child ih hs

theorem At.split {e n : Es} {p : List Step} (h : At e p n) :
    (p = [] ∧ n = e) ∨ ∃ s c q, p = q ++ [⟨e, s⟩] ∧ (s, c) ∈ slots e ∧ At c q n := by
  induction h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | @child e' c p s h1 hs ih =>
    refine Or.inr ?_
    rcases ih with ⟨rfl, rfl⟩ | ⟨s0, c0, q, rfl, h0, hq⟩
    · exact ⟨s, c, [], rfl, hs, .root c⟩
    · exact ⟨s0, c0, ⟨e', s⟩ :: q, rfl, h0, .child hq hs⟩

/-- **The traversal lists exactly the nodes of the tree with their paths** (sec-issuspendingawait). -/
theorem mem_occsFrom (e : Es) : ∀ (p q : List Step) (n : Es),
    (q, n) ∈ occsFrom p e ↔ ∃ q', q = q' ++ p ∧ At e q' n := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro p q n
    rw [occsFrom, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (h | ⟨⟨⟨s, c⟩, hc⟩, _, h⟩)
      · cases h; exact ⟨[], rfl, .root _⟩
      · obtain ⟨q', rfl, h'⟩ := (ih c (sizeOf_lt_of_mem_children (slot_child hc)) _ _ _).mp h
        exact ⟨q' ++ [⟨e, s⟩], by simp, h'.graft hc⟩
    · rintro ⟨q', rfl, h⟩
      rcases h.split with ⟨rfl, rfl⟩ | ⟨s, c, q0, rfl, hc, h0⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨(s, c), hc⟩, List.mem_attach _ _, ?_⟩
        exact (ih c (sizeOf_lt_of_mem_children (slot_child hc)) _ _ _).mpr ⟨q0, by simp, h0⟩

theorem mem_occs {e n : Es} {q : List Step} : (q, n) ∈ occsFrom [] e ↔ At e q n := by
  rw [mem_occsFrom]; simp

/-! ## The nodes that IsSuspendingAwait looks at -/

/-- A function of sec-issuspendingawait step 1: a function declaration, function expression or arrow
    function (a method, getter or setter has a function expression as its value), or a class
    static block. -/
def IsFunction (e : Es) : Prop :=
  (∃ k nm ps body eb sp, e = .func k nm ps body eb sp) ∨ ∃ body sp, e = .staticBlock body sp

/-- `IsFunction`, decided (sec-issuspendingawait step 1). -/
def isFn : Es → Bool
  | .func .. | .staticBlock .. => true
  | _ => false

theorem isFn_iff (e : Es) : isFn e = true ↔ IsFunction e := by
  cases e <;> simp [isFn, IsFunction]

/-- Which identifiers denote runes: whether the identifier `n` at a span is a rune reference
    (sec-rune-references). In legacy mode, and for a store subscription, it is not. -/
abbrev Runes := String → Span → Bool

/-- The step goes through an argument of a call of the rune `rune` (sec-issuspendingawait steps 1
    and 2.b: `$inspect(...)`, `$derived(...)`). -/
def RuneArg (R : Runes) (rune : String) (p : Step) : Prop :=
  ∃ isp args o sp, p = ⟨.call (.ident rune isp) args o sp, .arg⟩ ∧ R rune isp = true

/-- `RuneArg`, decided (sec-issuspendingawait). -/
def runeArg (R : Runes) (rune : String) : Step → Bool
  | ⟨.call (.ident n isp) _ _ _, .arg⟩ => n == rune && R rune isp
  | _ => false

theorem runeArg_iff (R : Runes) (rune : String) (p : Step) :
    runeArg R rune p = true ↔ RuneArg R rune p := by
  constructor
  · intro h
    unfold runeArg at h
    split at h
    · rw [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨_, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨isp, args, o, sp, rfl, h⟩
    simp [runeArg, h]

/-- The step goes through the destructuring pattern of a `$props()` declaration
    (sec-issuspendingawait step 1). -/
def PropsPattern (R : Runes) (p : Step) : Prop :=
  ∃ t isp args o csp sp, p = ⟨.declarator t [.call (.ident "$props" isp) args o csp] sp, .target⟩ ∧
    R "$props" isp = true

/-- `PropsPattern`, decided (sec-issuspendingawait step 1). -/
def propsPattern (R : Runes) : Step → Bool
  | ⟨.declarator _ [.call (.ident n isp) _ _ _] _, .target⟩ => n == "$props" && R "$props" isp
  | _ => false

theorem propsPattern_iff (R : Runes) (p : Step) : propsPattern R p = true ↔ PropsPattern R p := by
  constructor
  · intro h
    unfold propsPattern at h
    split at h
    · rw [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨_, _, _, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨t, isp, args, o, csp, sp, rfl, h⟩
    simp [propsPattern, h]

/-- The root of the tree in which a node occurs: a statement of the instance script, a statement of
    the module script or of a Svelte module, or a template expression, with whether it is the
    expression of a `bind:` directive (sec-issuspendingawait steps 1 and 2.a). -/
inductive Root where
  | instance
  | module
  | template (binding : Bool)
deriving Repr, DecidableEq, Inhabited

/-- The step `p` with the ancestors `post` is the getter or the setter of a function binding
    `bind:x={get, set}`, written as an arrow function (sec-issuspendingawait step 2). -/
def IsAccessor (binding : Bool) (p : Step) (post : List Step) : Prop :=
  binding = true ∧ (∃ nm ps body eb sp, p.node = .func .arrow nm ps body eb sp) ∧
    ∃ ks sp s, post = [⟨.node "SequenceExpression" ks sp, s⟩]

/-- Whether a node is an arrow function (sec-issuspendingawait step 2). -/
def isArrow : Es → Bool
  | .func .arrow _ _ _ _ _ => true
  | _ => false

/-- `IsAccessor`, decided (sec-issuspendingawait step 2). -/
def isAccessor (binding : Bool) (p : Step) (post : List Step) : Bool :=
  binding && isArrow p.node && match post with
    | [⟨.node t _ _, _⟩] => t == "SequenceExpression"
    | _ => false

theorem isAccessor_iff (b : Bool) (p : Step) (post : List Step) :
    isAccessor b p post = true ↔ IsAccessor b p post := by
  have harrow : isArrow p.node = true ↔ ∃ nm ps body eb sp, p.node = .func .arrow nm ps body eb sp := by
    constructor
    · intro h
      unfold isArrow at h
      split at h
      · exact ⟨_, _, _, _, _, ‹_›⟩
      · cases h
    · rintro ⟨_, _, _, _, _, h⟩; rw [h]; rfl
  unfold isAccessor IsAccessor
  rw [Bool.and_eq_true, Bool.and_eq_true, harrow, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h
    split at h
    · rw [beq_iff_eq] at h; subst h; exact ⟨_, _, _, rfl⟩
    · cases h
  · rintro ⟨ks, sp, s, rfl⟩; rfl

/-! ## IsSuspendingAwait -/

/-- The conditions of sec-issuspendingawait step 1 on the ancestors of a node of the instance
    script: no function, no `$inspect(...)` argument and no `$props()` pattern contains it. -/
def TopLevel (R : Runes) (p : List Step) : Prop :=
  ∀ q ∈ p, ¬IsFunction q.node ∧ ¬RuneArg R "$inspect" q ∧ ¬PropsPattern R q

/-- Step 2.a of sec-issuspendingawait: the search outwards reaches the template expression; every
    function on the way is an arrow function that is an accessor of a function binding. -/
def InTemplateExpr (binding : Bool) (p : List Step) : Prop :=
  ∀ pre q post, p = pre ++ q :: post → IsFunction q.node → IsAccessor binding q post

/-- Step 2.b of sec-issuspendingawait: the search outwards reaches an argument of a `$derived(...)`
    call before any function. -/
def InDerivedArg (R : Runes) (p : List Step) : Prop :=
  ∃ pre q post, p = pre ++ q :: post ∧ RuneArg R "$derived" q ∧ ∀ f ∈ pre, ¬IsFunction f.node

/-- **IsSuspendingAwait** (sec-issuspendingawait) for an `AwaitExpression` with the ancestors `p` in a
    tree with the root `w`: step 1 for the instance script, step 2.a for a template expression,
    step 2.b in any part. -/
inductive Suspending (R : Runes) : Root → List Step → Prop
  | topLevel {p : List Step} : TopLevel R p → Suspending R .instance p
  | template {b : Bool} {p : List Step} : InTemplateExpr b p → Suspending R (.template b) p
  | derived {w : Root} {p : List Step} : InDerivedArg R p → Suspending R w p

/-- `TopLevel`, decided (sec-issuspendingawait step 1). -/
def topLevelB (R : Runes) (p : List Step) : Bool :=
  p.all (fun q => !isFn q.node && !runeArg R "$inspect" q && !propsPattern R q)

theorem topLevelB_iff (R : Runes) (p : List Step) : topLevelB R p = true ↔ TopLevel R p := by
  unfold topLevelB TopLevel
  rw [List.all_eq_true]
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc, Bool.not_eq_true', Bool.not_eq_true',
    Bool.not_eq_true', ← isFn_iff, ← runeArg_iff, ← propsPattern_iff]
  simp

/-- `InTemplateExpr`, decided (sec-issuspendingawait step 2.a). -/
def templateB (b : Bool) : List Step → Bool
  | [] => true
  | q :: post => (!isFn q.node || isAccessor b q post) && templateB b post

theorem templateB_iff (b : Bool) (p : List Step) : templateB b p = true ↔ InTemplateExpr b p := by
  induction p with
  | nil =>
    refine iff_of_true rfl ?_
    intro pre q post h; simp at h
  | cons a p ih =>
    unfold templateB
    rw [Bool.and_eq_true, ih, Bool.or_eq_true, Bool.not_eq_true', isAccessor_iff]
    constructor
    · rintro ⟨h1, h2⟩ pre q post heq hf
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rcases h1 with h1 | h1
        · rw [← isFn_iff, h1] at hf; cases hf
        · exact h1
      | cons x pre =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact h2 pre q post heq.2 hf
    · intro h
      constructor
      · cases hf : isFn a.node with
        | false => exact Or.inl rfl
        | true => exact Or.inr (h [] a p rfl ((isFn_iff _).mp hf))
      · intro pre q post heq hf
        exact h (a :: pre) q post (by rw [heq]; rfl) hf

/-- `InDerivedArg`, decided: the search outwards from the node (sec-issuspendingawait step 2.b). -/
def derivedB (R : Runes) : List Step → Bool
  | [] => false
  | q :: post => runeArg R "$derived" q || (!isFn q.node && derivedB R post)

theorem derivedB_iff (R : Runes) (p : List Step) : derivedB R p = true ↔ InDerivedArg R p := by
  induction p with
  | nil =>
    refine iff_of_false (by simp [derivedB]) ?_
    rintro ⟨pre, q, post, h, _⟩; simp at h
  | cons a p ih =>
    unfold derivedB
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', runeArg_iff, ih]
    constructor
    · rintro (h | ⟨hf, pre, q, post, rfl, hq, hpre⟩)
      · exact ⟨[], a, p, rfl, h, by simp⟩
      · refine ⟨a :: pre, q, post, rfl, hq, ?_⟩
        intro f hfm
        rcases List.mem_cons.mp hfm with rfl | hfm
        · rw [← isFn_iff, hf]; simp
        · exact hpre f hfm
    · rintro ⟨pre, q, post, heq, hq, hpre⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        exact Or.inl (heq.1 ▸ hq)
      | cons x pre =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        refine Or.inr ⟨?_, pre, q, post, rfl, hq, fun f hf => hpre f (List.mem_cons_of_mem _ hf)⟩
        have := hpre a List.mem_cons_self
        rw [← isFn_iff] at this
        simpa using this

/-- IsSuspendingAwait, decided (sec-issuspendingawait). -/
def suspB (R : Runes) (w : Root) (p : List Step) : Bool :=
  (match w with
    | .instance => topLevelB R p
    | .module => false
    | .template b => templateB b p) || derivedB R p

/-- **The executable decides IsSuspendingAwait** (sec-issuspendingawait). -/
theorem suspB_iff (R : Runes) (w : Root) (p : List Step) : suspB R w p = true ↔ Suspending R w p := by
  unfold suspB
  rw [Bool.or_eq_true, derivedB_iff]
  constructor
  · rintro (h | h)
    · cases w with
      | «instance» => exact .topLevel ((topLevelB_iff R p).mp h)
      | module => cases h
      | template b => exact .template ((templateB_iff b p).mp h)
    · exact .derived h
  · intro h
    cases h with
    | topLevel h => exact Or.inl ((topLevelB_iff R p).mpr h)
    | template h => exact Or.inl ((templateB_iff _ p).mpr h)
    | derived h => exact Or.inr h

/-! ## Awaits that are not suspending (async.enable.non-suspending) -/

theorem split_cases {α : Type} {a b c d : List α} {x y : α} (h : a ++ x :: b = c ++ y :: d) :
    (a = c ∧ x = y ∧ b = d) ∨ (x ∈ c) ∨ (y ∈ a) := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp at h; exact Or.inl ⟨rfl, h.1, h.2⟩
    | cons z c => simp at h; exact Or.inr (Or.inl (by simp [h.1]))
  | cons z a ih =>
    cases c with
    | nil => simp at h; exact Or.inr (Or.inr (by simp [h.1]))
    | cons w c =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨rfl, h2, h3⟩ | h2 | h2
      · exact Or.inl ⟨by rw [h.1], h2, h3⟩
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h2))

/-- **An `await` in a function is not suspending** (async.enable.non-suspending,
    async.enable.illegal-directive): the ancestors of the `await` contain a function `f` that is not
    an arrow-function accessor of a function binding, and no argument of `$derived(...)` lies between
    the `await` and `f`. This holds in the instance script, in the module script and in every
    template expression. -/
theorem function_nonsuspending (R : Runes) (w : Root) {pre post : List Step} {f : Step}
    (hf : IsFunction f.node) (hacc : ∀ b, w = .template b → ¬IsAccessor b f post)
    (hd : ∀ q ∈ pre, ¬RuneArg R "$derived" q) : ¬Suspending R w (pre ++ f :: post) := by
  intro h
  cases h with
  | topLevel h => exact (h f (by simp)).1 hf
  | template h => exact hacc _ rfl (h pre f post rfl hf)
  | derived h =>
    obtain ⟨pre', q, post', heq, hq, hpre⟩ := h
    rcases split_cases heq with ⟨_, rfl, _⟩ | h | h
    · obtain ⟨_, _, _, _, rfl, _⟩ := hq
      rcases hf with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · exact hpre f h hf
    · exact hd q h hq

/-- **An `await` in the callback of `$derived.by(...)` is not suspending**
    (async.enable.non-suspending): the callback `f` is an argument of a call whose callee is
    `$derived.by`, and no `$derived(...)` argument lies between the `await` and `f`. -/
theorem derived_by_nonsuspending (R : Runes) (w : Root) {pre post : List Step} {f : Step}
    (hf : IsFunction f.node) {isp msp sp : Span} {args : List Es} {o : Bool}
    (hd : ∀ q ∈ pre, ¬RuneArg R "$derived" q) :
    ¬Suspending R w (pre ++ f ::
      ⟨.call (.member (.ident "$derived" isp) [] (.name "by") msp) args o sp, .arg⟩ :: post) := by
  refine function_nonsuspending R w hf ?_ hd
  rintro b _ ⟨_, _, ks, s, t, h⟩
  simp at h

/-- **An `await` of the module script or of a Svelte module is suspending only in an argument of
    `$derived(...)`** (async.enable.non-suspending). -/
theorem module_suspending (R : Runes) (p : List Step) : Suspending R .module p ↔ InDerivedArg R p := by
  constructor
  · intro h; cases h with | derived h => exact h
  · exact .derived

/-- **An `await` in the body of an arrow-function getter or setter** of `bind:x={get, set}` is
    suspending, whether or not the function is async, when no function lies in between
    (async.enable.illegal-directive, sec-issuspendingawait step 2). -/
theorem accessor_suspending (R : Runes) {pre : List Step} {f : Step} {ks : List Es} {sp : Span}
    {s : Slot} (ha : isArrow f.node = true) (hpre : ∀ q ∈ pre, ¬IsFunction q.node) :
    Suspending R (.template true) (pre ++ [f, ⟨.node "SequenceExpression" ks sp, s⟩]) := by
  refine .template ?_
  rw [← templateB_iff]
  induction pre with
  | nil => simp [templateB, isAccessor, ha, isFn]
  | cons a pre ih =>
    have := hpre a List.mem_cons_self
    rw [← isFn_iff, Bool.not_eq_true] at this
    simp only [List.cons_append, templateB, this, Bool.not_false, Bool.true_or, Bool.true_and]
    exact ih (fun q hq => hpre q (List.mem_cons_of_mem _ hq))

/-- **An `await` in the argument of a `$derived(...)` call in the body of an accessor** is suspending
    too, by step 2.b: its root is the argument, not the binding expression, so it is not one of
    the awaits of async.enable.illegal-directive (`illegal_iff` asks that no such argument is among
    the ancestors). -/
theorem accessor_derived (R : Runes) {pre mid : List Step} {q f : Step} {ks : List Es} {sp : Span}
    {s : Slot} (hq : RuneArg R "$derived" q) (hpre : ∀ g ∈ pre, ¬IsFunction g.node) :
    Suspending R (.template true)
        (pre ++ q :: mid ++ [f, ⟨.node "SequenceExpression" ks sp, s⟩]) ∧
      ¬∀ g ∈ pre ++ q :: mid ++ [f, ⟨.node "SequenceExpression" ks sp, s⟩],
        ¬RuneArg R "$derived" g := by
  refine ⟨.derived ⟨pre, q, mid ++ [f, ⟨.node "SequenceExpression" ks sp, s⟩], by simp, hq, hpre⟩, ?_⟩
  intro h
  exact h q (by simp) hq

/-- **An `await` in a getter or setter written as a function expression does not count**
    (async.enable.illegal-directive), nor in any other function that is not an arrow function. -/
theorem function_expression_nonsuspending (R : Runes) (w : Root) {pre post : List Step} {f : Step}
    (hf : IsFunction f.node) (ha : isArrow f.node = false)
    (hd : ∀ q ∈ pre, ¬RuneArg R "$derived" q) : ¬Suspending R w (pre ++ f :: post) := by
  refine function_nonsuspending R w hf ?_ hd
  rintro b _ ⟨_, ⟨_, _, _, _, _, h⟩, _⟩
  rw [h] at ha; cases ha

/-- **An `await` in a function nested in an accessor does not count**
    (async.enable.illegal-directive): `f` is a function with at least two ancestors, for example a
    function declared in the body of an arrow-function setter. -/
theorem nested_function_nonsuspending (R : Runes) (w : Root) {pre post : List Step} {f a b : Step}
    (hf : IsFunction f.node) (hd : ∀ q ∈ pre, ¬RuneArg R "$derived" q) :
    ¬Suspending R w (pre ++ f :: a :: b :: post) := by
  refine function_nonsuspending R w hf ?_ hd
  rintro b' _ ⟨_, _, ks, s, t, h⟩
  simp at h

end SvelteStatic.Pkg08Async01
