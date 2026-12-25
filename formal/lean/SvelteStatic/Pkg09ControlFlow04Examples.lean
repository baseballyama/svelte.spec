/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: the hypotheses of the theorems can be
  satisfied, and the theorems decide concrete components. The components are

    { #if a}x{ :else if b}y{/if}
    {#each l as $state} {/each}{ #key k}k{/key}
    {#await p}w{ :then v}t{/await}{#each l, i (k)}e{/each}

  for the rules of one block, and

    {#each l as [...r], i}<C bind:x={r.a} bind:y={r} bind:z={i}/>{/each}
    {#each l as o}<C bind:o/>{/each}{#await p then v}<C bind:v/>{/await}

  for the bindings of the each block and of the await block (each in one line). The spans are those
  of the source text.
-/
import SvelteStatic.Pkg09ControlFlow04Command
import SvelteStatic.Pkg03Scoping01Examples

namespace SvelteStatic.Pkg09ControlFlow04.Examples

open SvelteCore SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg03Scoping01 (Opens Scoped InTemplate DistinctDeclarations)

/-! ## The rules of one block -/

/-- `{ #if a}x{ :else if b}y{/if}` (if.opening-whitespace). -/
def ifB : IfBlock :=
  ⟨[⟨⟨.expression, ⟨6, 7⟩, "a"⟩, [.text ⟨"x", "x", ⟨8, 9⟩⟩], ⟨0, 9⟩⟩,
    ⟨⟨.expression, ⟨20, 21⟩, "b"⟩, [.text ⟨"y", "y", ⟨22, 23⟩⟩], ⟨9, 23⟩⟩], none, ⟨0, 28⟩⟩
/-- `{#each l as $state} {/each}` (each.context-rune-name, block.empty). -/
def eachState : EachBlock :=
  ⟨⟨.expression, ⟨35, 36⟩, "l"⟩, some ⟨.pattern, ⟨40, 46⟩, "$state"⟩, none, none,
    [.text ⟨" ", " ", ⟨47, 48⟩⟩], none, ⟨28, 55⟩⟩
/-- `{ #key k}k{/key}` (key.opening-whitespace). -/
def keyB : KeyBlock := ⟨⟨.expression, ⟨62, 63⟩, "k"⟩, [.text ⟨"k", "k", ⟨64, 65⟩⟩], ⟨55, 71⟩⟩
/-- `{#await p}w{ :then v}t{/await}` (await.opening-whitespace). -/
def awaitB : AwaitBlock :=
  ⟨⟨.expression, ⟨79, 80⟩, "p"⟩, some [.text ⟨"w", "w", ⟨81, 82⟩⟩], some ⟨some ⟨.pattern, ⟨90, 91⟩, "v"⟩, [.text ⟨"t", "t", ⟨92, 93⟩⟩], false,
    ⟨82, 93⟩⟩, none, ⟨71, 101⟩⟩
/-- `{#each l, i (k)}e{/each}` (each.key-without-as). -/
def eachKey : EachBlock :=
  ⟨⟨.expression, ⟨108, 109⟩, "l"⟩, none, some ⟨"i", ⟨111, 112⟩⟩, some ⟨.expression, ⟨114, 115⟩, "k"⟩, [.text ⟨"e", "e", ⟨117, 118⟩⟩], none,
    ⟨101, 125⟩⟩

/-- The component of the examples (sec-blocks-syntax). -/
def comp : Component where
  source := "{ #if a}x{ :else if b}y{/if}{#each l as $state} {/each}{ #key k}k{/key}{#await p}w{ :then v}t{/await}{#each l, i (k)}e{/each}"
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := [.ifBlock ifB, .eachBlock eachState, .keyBlock keyB, .awaitBlock awaitB,
    .eachBlock eachKey]

/-- The key `k` is an identifier. -/
def fragK : FragmentEntry := ⟨.expression, ⟨114, 115⟩, .identifier "k", [], [], false, []⟩

/-- The input without syntax trees, in runes mode or in legacy mode. -/
def input (runes : Bool) : UInput where
  «syntax» := ⟨[], [fragK]⟩
  «static» := { bound := [⟨.pattern, ⟨40, 46⟩, [⟨"$state", ⟨40, 46⟩⟩]⟩], sites := [] }
  codes := {}
  compileOptions := .object [⟨"runes", .bool runes⟩]

theorem mode_runes : ((input true).ctx comp).mode = .runes := by decide +kernel
theorem mode_legacy : ((input false).ctx comp).mode = .legacy := by decide +kernel

theorem top (r : Bool) {n : Node} (h : n ∈ comp.fragment) : InTree (input r) comp n := ⟨[], _, _, .root, h⟩

/-- `Alone` and `Opened` hold for the four blocks, and the theorems decide each of them. -/
example : (⟨.base .block_unexpected_character, ifB.span⟩ : UDiag) ∈ checkUnifiedFull (input true) comp ∧
    (⟨.base .block_unexpected_character, ifB.span⟩ : UDiag) ∉ checkUnifiedFull (input false) comp := by
  have h : ∀ r, Alone (input r) comp (.ifBlock ifB) := fun r =>
    aloneAt_sound (top r (by simp [comp])) (by cases r <;> decide +kernel)
  have ho : ∀ br ∈ ifB.branches, Opened comp.source br.span '#' ((fun _ => [' ']) br) ∨
      Opened comp.source br.span ':' ((fun _ => [' ']) br) := by
    intro br hb
    simp only [ifB, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl (openedWith_sound (by decide +kernel))
    · exact .inr (openedWith_sound (by decide +kernel))
  constructor
  · exact (if_opening_whitespace _ _ (h true) ho).mpr ⟨mode_runes, _, List.mem_cons_self, by simp⟩
  · intro hm
    have := ((if_opening_whitespace _ _ (h false) ho).mp hm).1
    rw [mode_legacy] at this; cases this

example (r : Bool) : (⟨.base .block_unexpected_character, eachState.span⟩ : UDiag) ∉
    checkUnifiedFull (input r) comp := by
  have h : Alone (input r) comp (.eachBlock eachState) :=
    aloneAt_sound (top r (by simp [comp])) (by cases r <;> decide +kernel)
  have ho : Opened comp.source eachState.span '#' [] := openedWith_sound (by decide +kernel)
  exact fun hm => (each_opening_whitespace _ _ h ho).mp hm rfl

example : (⟨.base .block_unexpected_character, keyB.span⟩ : UDiag) ∈ checkUnifiedFull (input true) comp := by
  have h : Alone (input true) comp (.keyBlock keyB) :=
    aloneAt_sound (top true (by simp [comp])) (by decide +kernel)
  have ho : Opened comp.source keyB.span '#' [' '] := openedWith_sound (by decide +kernel)
  exact (key_opening_whitespace _ _ h ho).mpr ⟨mode_runes, by simp⟩

example : (⟨.base .block_unexpected_character, awaitB.span⟩ : UDiag) ∈
    checkUnifiedFull (input true) comp := by
  have h : Alone (input true) comp (.awaitBlock awaitB) :=
    aloneAt_sound (top true (by simp [comp])) (by decide +kernel)
  have ho : Opened comp.source awaitB.span '#' [] := openedWith_sound (by decide +kernel)
  have hc : ∀ cl, PatternTag awaitB cl → Opened comp.source cl.span ':' ((fun _ => [' ']) cl) := by
    rintro cl ⟨h | h, _⟩ <;> cases h
    exact openedWith_sound (by decide +kernel)
  exact (await_opening_whitespace _ _ h ho hc).mpr
    ⟨mode_runes, .inr ⟨_, ⟨.inl rfl, rfl, rfl⟩, by simp⟩⟩

/-- The body of the first each block is one space (block.empty), and no comment applies to it. -/
example (r : Bool) : (⟨.base .block_empty, ⟨47, 48⟩⟩ : UDiag) ∈ checkUnifiedFull (input r) comp := by
  refine (block_empty _ _ _).mpr ⟨⟨[], _, [.ifBlock ifB], .eachBlock eachState, _, _, .root, .eachBody,
    rfl, by decide, ?_⟩, by cases r <;> decide +kernel, by simp [input]⟩
  rintro ⟨s, hs, d, ⟨a, cm, b, h, _⟩, _⟩
  cases List.mem_singleton.mp hs
  rcases a with _ | ⟨_, a⟩
  · cases h
  · simp only [List.cons_append, List.cons.injEq] at h
    exact absurd h.2 (by simp)

/-- The second each block is keyed and has no context (each.key-without-as). -/
example (r : Bool) : (⟨.base .each_key_without_as, eachKey.span⟩ : UDiag) ∈
    checkUnifiedFull (input r) comp := by
  refine (key_without_as _ _ (noClassAt_sound (by cases r <;> decide +kernel))).mpr
    ⟨eachKey, top r (by simp [comp]), rfl, (keyed_iff _ _).mp ?_, rfl⟩
  cases r <;> decide +kernel

/-- The context of the first each block is an identifier named `$state` (each.context-rune-name), in
    both modes. -/
example (r : Bool) : (⟨.base .state_invalid_placement, ⟨40, 46⟩⟩ : UDiag) ∈
    checkUnifiedFull (input r) comp := by
  refine (context_rune_name _ _ (noNameAt_sound (by cases r <;> decide +kernel))).mpr
    ⟨eachState, top r (by simp [comp]), _, ⟨"$state", ⟨40, 46⟩⟩, rfl, by cases r <;> decide +kernel,
      (identifierPattern_iff _).mp (by decide +kernel), .inl rfl, rfl⟩

/-! ## The bindings of the blocks -/

/-- `bind:x={r.a}` (each.bind-rest). -/
def dirX : Directive := ⟨.bind, "x", [], some (.expression ⟨.expression, ⟨33, 36⟩, "r.a"⟩ false ⟨32, 37⟩), ⟨30, 31⟩, ⟨25, 37⟩⟩
/-- `bind:y={r}` (each.bind-rest, each.context-bindings). -/
def dirY : Directive := ⟨.bind, "y", [], some (.expression ⟨.expression, ⟨46, 47⟩, "r"⟩ false ⟨45, 48⟩), ⟨43, 44⟩, ⟨38, 48⟩⟩
/-- `bind:z={i}` (each.index-binding). -/
def dirZ : Directive := ⟨.bind, "z", [], some (.expression ⟨.expression, ⟨57, 58⟩, "i"⟩ false ⟨56, 59⟩), ⟨54, 55⟩, ⟨49, 59⟩⟩
/-- `bind:o` (each.context-bindings). -/
def dirO : Directive := ⟨.bind, "o", [], none, ⟨90, 91⟩, ⟨85, 91⟩⟩
/-- `bind:v` (await.value-binding). -/
def dirV : Directive := ⟨.bind, "v", [], none, ⟨125, 126⟩, ⟨120, 126⟩⟩
/-- The components that the directives are on (sec-component-elements). -/
def el1 : Element := ⟨.component, "C", ⟨23, 24⟩, [.directive dirX, .directive dirY, .directive dirZ], [], .selfClosing, ⟨22, 61⟩⟩
def el2 : Element := ⟨.component, "C", ⟨83, 84⟩, [.directive dirO], [], .selfClosing, ⟨82, 93⟩⟩
def el3 : Element := ⟨.component, "C", ⟨118, 119⟩, [.directive dirV], [], .selfClosing, ⟨117, 128⟩⟩

/-- The pattern `[...r]` (each.bind-rest). -/
def pat : Js := ⟨.pattern, ⟨12, 18⟩, "[...r]"⟩
/-- `{#each l as [...r], i}<C bind:x={r.a} bind:y={r} bind:z={i}/>{/each}`
    (each.scope). -/
def each1 : EachBlock :=
  ⟨⟨.expression, ⟨7, 8⟩, "l"⟩, some pat, some ⟨"i", ⟨20, 21⟩⟩, none, [.element el1], none, ⟨0, 68⟩⟩
/-- `{#each l as o}<C bind:o/>{/each}` (each.context-bindings). -/
def each2 : EachBlock :=
  ⟨⟨.expression, ⟨75, 76⟩, "l"⟩, some ⟨.pattern, ⟨80, 81⟩, "o"⟩, none, none, [.element el2], none, ⟨68, 100⟩⟩
/-- `{#await p then v}<C bind:v/>{/await}` (await.value-binding). -/
def await1 : AwaitBlock :=
  ⟨⟨.expression, ⟨108, 109⟩, "p"⟩, none, some ⟨some ⟨.pattern, ⟨115, 116⟩, "v"⟩, [.element el3], true, ⟨100, 128⟩⟩, none,
    ⟨100, 136⟩⟩

/-- The component of the examples. -/
def comp2 : Component where
  source := "{#each l as [...r], i}<C bind:x={r.a} bind:y={r} bind:z={i}/>{/each}{#each l as o}<C bind:o/>{/each}{#await p then v}<C bind:v/>{/await}"
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := [.eachBlock each1, .eachBlock each2, .awaitBlock await1]

/-- An identifier expression with its reference. -/
def nameEntry (n : String) (s : Span) : FragmentEntry :=
  ⟨.expression, s, .identifier n, [], [⟨n, s, .read, 0, false⟩], false, []⟩

/-- The input, with the syntax tree of the pattern `[...r]`, in runes mode or in legacy mode. -/
def input2 (runes : Bool) : UInput where
  groups := [⟨[.varDecl .let_ [.declarator (.arrayPat [.rest (.ident "r" ⟨16, 17⟩) ⟨13, 17⟩]
    ⟨12, 18⟩) [] ⟨12, 18⟩] ⟨12, 18⟩], ⟨12, 18⟩, .template⟩]
  «syntax» := ⟨[], [nameEntry "r" ⟨33, 34⟩, nameEntry "r" ⟨46, 47⟩, nameEntry "i" ⟨57, 58⟩,
    ⟨.expression, ⟨33, 36⟩, .member ⟨.expression, ⟨33, 34⟩, "r"⟩ (.name "a") false, [],
      [⟨"r", ⟨33, 34⟩, .read, 0, false⟩], false, []⟩]⟩
  «static» := {
    bound := [⟨.pattern, ⟨12, 18⟩, [⟨"r", ⟨16, 17⟩⟩]⟩, ⟨.pattern, ⟨80, 81⟩, [⟨"o", ⟨80, 81⟩⟩]⟩,
      ⟨.pattern, ⟨115, 116⟩, [⟨"v", ⟨115, 116⟩⟩]⟩],
    sites := [] }
  codes := {}
  compileOptions := .object [⟨"runes", .bool runes⟩]

theorem mode2_runes : ((input2 true).ctx comp2).mode = .runes := by decide +kernel
theorem mode2_legacy : ((input2 false).ctx comp2).mode = .legacy := by decide +kernel

/-- The static oracle of the input. -/
abbrev st (r : Bool) : JsStatic := uSt (input2 r).groups (input2 r).syntax (input2 r).static

/-- What the patterns bind. -/
theorem bound_r (r : Bool) : (st r).boundNames pat = [⟨"r", ⟨16, 17⟩⟩] := by
  cases r <;> decide +kernel
theorem bound_o (r : Bool) : (st r).boundNames ⟨.pattern, ⟨80, 81⟩, "o"⟩ = [⟨"o", ⟨80, 81⟩⟩] := by
  cases r <;> decide +kernel
theorem bound_v (r : Bool) : (st r).boundNames ⟨.pattern, ⟨115, 116⟩, "v"⟩ = [⟨"v", ⟨115, 116⟩⟩] := by
  cases r <;> decide +kernel

/-- The component has no duplicate declaration. -/
theorem noDup (r : Bool) : NoDuplicate (input2 r) comp2 :=
  (noDuplicate_iff _ _).mpr (Pkg03Scoping01.Examples.accepted_of (by cases r <;> decide +kernel))

theorem distinct (r : Bool) : DistinctDeclarations (st r) comp2 := by cases r <;> decide +kernel

/-- The root fragment (sec-scope-tree). -/
abbrev root (r : Bool) : Scoped := Pkg03Scoping01.rootScoped (st r) comp2

theorem at1 (r : Bool) : EachAt (st r) comp2 (root r) each1 := ⟨.refl _, by simp [root, comp2, Pkg03Scoping01.rootScoped]⟩
theorem at2 (r : Bool) : EachAt (st r) comp2 (root r) each2 := ⟨.refl _, by simp [root, comp2, Pkg03Scoping01.rootScoped]⟩
theorem at3 (r : Bool) : Node.awaitBlock await1 ∈ (root r).nodes := by
  simp [root, comp2, Pkg03Scoping01.rootScoped]

/-- The scopes of the bodies see themselves. -/
theorem sees_self (fr : Frame) (out : Env) (n : String) : Sees fr out (fr :: out) n := ⟨[], rfl, by simp⟩

theorem bindAt1 (r : Bool) {d : Directive} (hd : .directive d ∈ el1.attributes) (hk : d.kind = .bind) :
    Pkg11Bindings02.BindAt (st r) comp2 el1 (eachFrame (st r) each1 :: rootEnv (st r) comp2) d :=
  ⟨.inEach (b := each1) (by simp [comp2]) (.here (by simp [each1])), hd, hk⟩

theorem bindAt2 (r : Bool) :
    Pkg11Bindings02.BindAt (st r) comp2 el2 (eachFrame (st r) each2 :: rootEnv (st r) comp2) dirO :=
  ⟨.inEach (b := each2) (by simp [comp2]) (.here (by simp [each2])), by simp [el2], rfl⟩

theorem bindAt3 (r : Bool) {cl : AwaitClause} (hc : await1.thenClause = some cl) :
    Pkg11Bindings02.BindAt (st r) comp2 el3 (awaitFrame (st r) .thenValue cl :: rootEnv (st r) comp2) dirV := by
  refine ⟨.inThen (b := await1) (by simp [comp2]) hc (.here ?_), by simp [el3], rfl⟩
  cases hc; simp

/-- `bind:o` in the second each block assigns an each item: rejected in runes mode, and accepted in
    legacy mode (each.context-bindings). -/
example : (⟨.base .each_item_invalid_assignment, dirO.nameSpan⟩ : UDiag) ∈
      checkUnifiedFull (input2 true) comp2 ∧
    (⟨.base .each_item_invalid_assignment, dirO.nameSpan⟩ : UDiag) ∉
      checkUnifiedFull (input2 false) comp2 := by
  constructor
  · refine (each_item_iff _ _ (noDup true) (noClassAt_sound (by decide +kernel))).mpr
      ⟨mode2_runes, true, _, "o", root true, each2, _, ⟨"o", ⟨80, 81⟩⟩,
        .bind (bindAt2 true) (.inl ⟨rfl, by decide, rfl, rfl⟩), ⟨at2 true, rfl, by
          rw [bound_o]; exact .head _, rfl,
          sees_self _ _ _⟩⟩
  · intro h
    have := ((each_item_iff _ _ (noDup false) (noClassAt_sound (by decide +kernel))).mp h).1
    rw [mode2_legacy] at this; cases this

theorem ref_ident (r : Bool) {d : Directive} {e : Js} (hv : Pkg11Bindings02.ValueExpression d e) {n : String}
    (hs : (uSyn (input2 r).groups (input2 r).syntax).shape e = .identifier n) :
    Pkg11Bindings02.Reference (uSyn (input2 r).groups (input2 r).syntax) d n e.span :=
  .inr ⟨e, e, hv, .here (by simp [hs]) (by simp [hs]), hs, rfl⟩

/-- `bind:z={i}` assigns the index: `constant_binding` in both modes (each.index-binding). -/
example (r : Bool) : (⟨.base .constant_binding, ⟨57, 58⟩⟩ : UDiag) ∈ checkUnifiedFull (input2 r) comp2 :=
  each_index_constant (k := true) _ _ (noDup r) (at1 r) rfl
    (.bind (bindAt1 r (d := dirZ) (by simp [el1]) rfl)
      (ref_ident r (e := ⟨.expression, ⟨57, 58⟩, "i"⟩) ⟨_, _, rfl, rfl⟩ (by cases r <;> decide +kernel)))
    (sees_self _ _ _)

/-- `bind:v` assigns the value of the await block: `constant_binding` in both modes
    (await.value-binding). -/
example (r : Bool) : (⟨.base .constant_binding, dirV.nameSpan⟩ : UDiag) ∈ checkUnifiedFull (input2 r) comp2 :=
  await_value_constant (k := true) (form := .thenValue) (i := ⟨"v", ⟨115, 116⟩⟩) _ _ (noDup r) (.refl _) (at3 r)
    rfl rfl (by rw [bound_v]; exact .head _) (.bind (bindAt3 r rfl) (.inl ⟨rfl, by decide, rfl, rfl⟩))
    (sees_self _ _ _)

/-- `r` is declared inside the rest element of `[...r]` (each.bind-rest). -/
theorem rest_r (r : Bool) :
    RestItem (input2 r) comp2 (eachFrame (st r) each1 :: rootEnv (st r) comp2) "r" := by
  refine ⟨root r, each1, pat, ⟨"r", ⟨16, 17⟩⟩, ⟨at1 r, rfl, by rw [bound_r]; exact .head _,
    rfl, sees_self _ _ _⟩, _, List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨List.mem_singleton.mpr rfl, by decide⟩, List.mem_singleton.mpr rfl⟩, "r",
    .array List.mem_cons_self (.rest (.head _))⟩

theorem place1 (r : Bool) : Place (st r) comp2 [⟨[], .eachBlock each1⟩]
    (eachFrame (st r) each1 :: rootEnv (st r) comp2) ([] ++ .element el1 :: []) :=
  .nested (l := []) (n := .eachBlock each1) .root (.eachBody each1)

theorem not_ignored (rr : Bool) (code : String) :
    ¬ Ignored rr [⟨[], .element el1⟩, ⟨[], .eachBlock each1⟩] code := by
  rintro ⟨s, hs, d, h, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact Pkg91AnnexBLegacy02.ignoreData_nil _ h

/-- The member form `bind:x={r.a}` warns in both modes, and the identifier form `bind:y={r}` in legacy
    mode (each.bind-rest). -/
example : (∀ r, (⟨.ext .bind_invalid_each_rest, dirX.span⟩ : UDiag) ∈ checkBlocks (input2 r) comp2) ∧
    (⟨.ext .bind_invalid_each_rest, dirY.span⟩ : UDiag) ∈ checkBlocks (input2 false) comp2 := by
  constructor
  · intro r
    have hs : (uSyn (input2 r).groups (input2 r).syntax).shape ⟨.expression, ⟨33, 36⟩, "r.a"⟩ =
        .member ⟨.expression, ⟨33, 34⟩, "r"⟩ (.name "a") false := by cases r <;> decide +kernel
    have hr : (uSyn (input2 r).groups (input2 r).syntax).shape ⟨.expression, ⟨33, 34⟩, "r"⟩ =
        .identifier "r" := by cases r <;> decide +kernel
    refine (each_bind_rest _ _ (noDup r) (distinct r) _).mpr ⟨⟨_, _, [], el1, [], dirX, "r", place1 r,
      by simp [el1], rfl, rfl, .inr ⟨_, _, _, _, _, ⟨_, _, rfl, rfl⟩, .here (by simp [hs]) (by simp [hs]), hs,
        .member hs (by decide) (.here hr)⟩, rest_r r, not_ignored _ _⟩, by cases r <;> decide +kernel,
      by simp [input2]⟩
  · refine (each_bind_rest _ _ (noDup false) (distinct false) _).mpr ⟨⟨_, _, [], el1, [], dirY, "r",
      place1 false, by simp [el1], rfl, rfl, .inl ⟨by rw [mode2_legacy]; decide, _,
        ref_ident false (e := ⟨.expression, ⟨46, 47⟩, "r"⟩) ⟨_, _, rfl, rfl⟩ (by decide +kernel)⟩, rest_r false, not_ignored _ _⟩,
      by decide +kernel, by simp [input2]⟩

/-- `[a, ...[b]]` binds `b` and not `a` inside a rest element. -/
example : RestBound (.arrayPat [.ident "a" ⟨1, 2⟩, .rest (.arrayPat [.ident "b" ⟨8, 9⟩] ⟨7, 10⟩) ⟨4, 10⟩]
      ⟨0, 11⟩) "b" ⟨8, 9⟩ ∧
    ¬ RestBound (.arrayPat [.ident "a" ⟨1, 2⟩, .rest (.arrayPat [.ident "b" ⟨8, 9⟩] ⟨7, 10⟩) ⟨4, 10⟩]
      ⟨0, 11⟩) "a" ⟨1, 2⟩ := by
  rw [← restIds_iff, ← restIds_iff]; decide

/-- The hypotheses of `each_scope` and `await_scope` hold for the component. -/
example (r : Bool) : Pkg03Scoping01.Accepted (uSyn (input2 r).groups (input2 r).syntax) (st r)
      (CheckOptions.ofCompile (input2 r).compileOptions) comp2 ∧ DistinctDeclarations (st r) comp2 ∧
    EachAt (st r) comp2 (root r) each1 ∧ InTemplate (st r) comp2 (root r) ∧
    Node.awaitBlock await1 ∈ (root r).nodes :=
  ⟨(noDuplicate_iff _ _).mp (noDup r), distinct r, at1 r, .refl _, at3 r⟩

end SvelteStatic.Pkg09ControlFlow04.Examples
