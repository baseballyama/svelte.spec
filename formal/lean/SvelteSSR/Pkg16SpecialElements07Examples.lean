/-
  Annex D.7 (SvelteSSR), package 16-special-elements-07: a page that satisfies the hypotheses of the theorems on hydration, and
  what the definitions give for it.
-/
import SvelteSSR.Pkg16SpecialElements07Ident

namespace SvelteSSR.Pkg16SpecialElements07.Ex

open SvelteRender.Pkg16SpecialElements06 (Val)

/-- The component `I`: `<svelte:head><meta c={x}></svelte:head>`. -/
def inner : Node := .comp ['I'] [.head [.el ['m'] [(['c'], .ex "x")] []]]

/-- The component `A`: `<svelte:window onresize={w} /><p>{x}</p>`, two `I`, and
    `<svelte:head><title>{x}</title>{#each ks as k (k)}<link>{/each}</svelte:head>`. -/
def body : List Node :=
  [.glob .window [("onresize".toList, "w")], .el ['p'] [] [.text [.tag "x"]], inner, inner,
    .head [.title [.tag "x"], .block "ks" fun _ => [.el ['l'] [] []]]]

/-- Values. -/
def E (x : String) (ks : List Nat) : Env := ⟨fun e => if e = "x" then .str x else .undef, fun _ => ks, fun _ => []⟩

/-- The nodes that the server rendered for the values `E "1" [1]`, with identities from 10. -/
def F : List DN :=
  [.com 10 cO, .el 11 ['p'] [] [.com 12 tO, .text 13 ['1']], .com 14 cO, .com 15 cC, .com 16 cO, .com 17 cC, .com 18 cC]

/-- The head block of `A`. -/
def bA : Blk := ⟨['A'], 30, [.com 31 bO, .com 32 brO, .el 33 ['l'] [] [], .com 34 bC], 35⟩
/-- The head blocks of the two `I`. -/
def b1 : Blk := ⟨['I'], 40, [.el 41 ['m'] [(['c'], ['1'])] []], 42⟩
def b2 : Blk := ⟨['I'], 43, [.el 44 ['m'] [(['c'], ['1'])] []], 45⟩

/-- A node of another program. -/
def other : DN := .el 5 ['s'] [] []

/-- The head blocks are in the document, between other nodes, and in another order than the server wrote those of
    different components. -/
def K : List Chunk := [.host other, .blk b1, .blk bA, .host (.com 6 ['x']), .blk b2]

/-- The head block of the second `I` and that of `A` are missing. -/
def K' : List Chunk := [.host other, .blk b1]

/-- The document. -/
def P (K : List Chunk) : Doc := ⟨curK K, .el 1 ['q'] [] [] :: F ++ [.text 2 ['z']], some (3, ['1'])⟩

theorem out_heads : (outN (E "1" [1]) (.comp ['A'] body)).srv.heads =
    [(['A'], [.comment bO, .comment brO, .element .html ['l'] [] [] [], .comment bC]), (['I'], [.element .html ['m'] [(['c'], ['1'])] [] []]),
      (['I'], [.element .html ['m'] [(['c'], ['1'])] [] []])] := by rfl

theorem holds (full : Bool) (K : List Chunk) (hA : ∀ b ∈ opens K, b.h = ['A'] ∨ b.h = ['I'])
    (h1 : let a := (ofH ['A'] (opens K)).map fun b => erL b.B
      let c := [[.comment bO, .comment brO, .element .html ['l'] [] [] [], .comment bC]]
      if full then a = c else a <+: c)
    (h2 : let a := (ofH ['I'] (opens K)).map fun b => erL b.B
      let c := [[.element .html ['m'] [(['c'], ['1'])] [] []], [.element .html ['m'] [(['c'], ['1'])] [] []]]
      if full then a = c else a <+: c) : Holds full K (outN (E "1" [1]) (.comp ['A'] body)).srv.heads := by
  intro h
  rw [out_heads]
  by_cases e1 : h = ['A']
  · subst e1; exact h1
  · by_cases e2 : h = ['I']
    · subst e2; exact h2
    · have : ofH h (opens K) = [] := by
        simp only [ofH, List.filter_eq_nil_iff, decide_eq_true_eq]
        intro b hb e
        rcases hA b hb with h | h
        · exact e1 (e ▸ h)
        · exact e2 (e ▸ h)
      simp only [this, List.map_nil, List.filter_cons, List.filter_nil, Ne.symm e1, Ne.symm e2, decide_false]
      cases full <;> simp

/-- The hypotheses about the nodes of a page that contain numbers and markers only, as they are computed. -/
theorem page (full : Bool) (K : List Chunk) (h : Holds full K (outN (E "1" [1]) (.comp ['A'] body)).srv.heads)
    (ho : ∀ x, .host x ∈ K → x = other ∨ x = .com 6 ['x']) (hr : ∀ b, .done b ∉ K) (nd : (idsF (P K).head ++ idsF (P K).target).Nodup)
    (lt : ∀ x ∈ idsF (P K).head ++ idsF (P K).target, x < 100) :
    Page full (E "1" [1]) ['A'] body (P K) 100 [.el 1 ['q'] [] []] F [.text 2 ['z']] K := by
  obtain ⟨r, s, e, o, -⟩ := title_server_values (E "1" [1]) ['A'] body
  refine ⟨⟨r, s, e, by rw [o]; rfl, by rw [o]; exact h⟩, rfl, rfl, ?_, ?_, hr, nd, lt⟩
  · intro x hx i e; rw [List.mem_singleton.1 hx] at e; cases e
  · intro x hx p _ i e
    rcases ho x hx with rfl | rfl
    · cases e
    · simp [sO] at e

/-- `svelte_head_hydrate` has instances. -/
theorem full_page : Page true (E "1" [1]) ['A'] body (P K) 100 [.el 1 ['q'] [] []] F [.text 2 ['z']] K := by
  refine page true K (holds true K (by simp [K, opens, bA, b1, b2]) rfl rfl) (by simp [K]) (by simp [K]) (by decide) (by decide)

/-- `svelte_head_hydrate_missing` has instances. -/
theorem part_page : Page false (E "1" [1]) ['A'] body (P K') 100 [.el 1 ['q'] [] []] F [.text 2 ['z']] K' := by
  refine page false K' (holds false K' (by simp [K', opens, b1]) (by simp [K', opens, ofH, b1]) ?_) (by simp [K']) (by simp [K']) (by decide) (by decide)
  exact ⟨[_], rfl⟩

/-- The page without any head content, too. -/
theorem none_page : Page false (E "1" [1]) ['A'] body (P []) 100 [.el 1 ['q'] [] []] F [.text 2 ['z']] [] :=
  page false [] (holds false [] (by simp [opens]) (by simp [opens, ofH]) (by simp [opens, ofH])) (by simp) (by simp) (by decide) (by decide)

/-- The head block of the second `I`, with a marker of its place. -/
def b2' : Blk := ⟨"aaab".toList, 43, [.el 44 ['m'] [(['c'], ['1'])] []], 45⟩

/-- Only the head block of the second `I` is in the document: those of the first `I` and of `A` are missing. -/
def K2 : List Chunk := [.host other, .blk b2']

/-- `svelte_head_hydrate_missing_any` has instances, also when the head content of an earlier instance of a component is missing. -/
theorem any_page : PageAny (E "1" [1]) [] (label body) (P K2) 100 [.el 1 ['q'] [] []] F [.text 2 ['z']] K2 := by
  obtain ⟨r, s, e, o, -⟩ := title_server_values (E "1" [1]) [] (label body)
  refine ⟨⟨r, s, e, by rw [o]; rfl, ?_⟩, by decide, rfl, rfl, ?_, ?_, by simp [K2], by decide, by decide⟩
  · intro x hx
    have : x = b2' := by simpa [K2, opens] using hx
    subst this
    rw [o]
    exact .tail _ (.tail _ (.head _))
  · intro x hx i e; rw [List.mem_singleton.1 hx] at e; cases e
  · intro x hx p _ i e
    have : x = other := by simpa [K2] using hx
    subst this; cases e

/-- The template has one `svelte:head` element for each component. -/
theorem any_one : nHeads body ≤ 1 ∧ OneL body := by
  simp [body, inner, nHeads, OneL, OneN]

/-- The elements of a document: the identity and the value of the attributes of each. -/
partial def els : List DN → List (Nat × List String)
  | [] => []
  | .el i _ as cs :: r => (i, as.map fun a => String.ofList a.2) :: els cs ++ els r
  | _ :: r => els r

/-- The elements of `document.head` and of the target, and the title. -/
def look3 (W : World) : List (Nat × List String) × List (Nat × List String) × Option (Nat × String) :=
  (els W.doc.head, els W.doc.target, W.doc.title.map fun t => (t.1, String.ofList t.2))

/-- After hydration: every node is a node of the server. -/
def W : World := hydrate (E "1" [1]) ['A'] body (P K) 100
/-- With some head content missing. -/
def W' : World := hydrate (E "1" [1]) ['A'] body (P K') 100

/-- info: (([(5, []), (41, ["1"]), (33, []), (44, ["1"])], [(1, []), (11, [])], some (3, "1")), false) -/
#guard_msgs in #eval (look3 W, W.warned)
-- the updates apply to the same nodes; a new item of the block is created in its place
/-- info: ([(5, []), (41, ["2"]), (33, []), (101, []), (44, ["2"])], [(1, []), (11, [])], some (3, "2")) -/
#guard_msgs in #eval look3 (W.update (E "2" [1, 7]))
-- the missing content is new, after the nodes of the head, once
/-- info: (([(5, []), (41, ["1"]), (104, []), (106, ["1"])], [(1, []), (11, [])], some (3, "1")), false) -/
#guard_msgs in #eval (look3 W', W'.warned)
/-- info: ([(5, [])], [(1, [])], some (3, "2")) -/
#guard_msgs in #eval look3 (W'.update (E "2" [])).unmount

-- everything but the removed branch (32, 33) stays: the hypothesis `x ∈ stayL ..` of `Live.keeps`
/-- info: [10, 18, 35, 31, 34, 11, 12, 13, 14, 15, 42, 41, 16, 17, 45, 44] -/
#guard_msgs in #eval stayL (E "2" [7]) W.inst

/-- After hydration with the head block of the second `I` only. -/
def W2 : World := hydrate (E "1" [1]) [] (label body) (P K2) 100
-- the second `I` has its own nodes; the content of `A` and of the first `I` is new, after the nodes of the head
/-- info: (([(5, []), (44, ["1"]), (104, []), (106, ["1"])], [(1, []), (11, [])], some (3, "1")), false) -/
#guard_msgs in #eval (look3 W2, W2.warned)

/-- An oracle whose evaluations throw for the expression of `svelte:window`, and count. -/
def O : Orc Nat := ⟨fun e s => (if e = "w" then .error .undef else .ok (.str e), s + 1), fun _ s => (.ok [1, 2], s + 1), fun _ s => (.ok [], s + 1)⟩

/-- info: some ("<l></l><l></l><m c=\"x\"></m><m c=\"x\"></m><title>x</title>", 5) -/
#guard_msgs in #eval match render O ['A'] body 0 with
  | (.ok r, s) => some (String.ofList (serList ((r.out.heads.flatMap fun (h : Str × List D) => h.2).filter fun (d : D) => match d with | .comment _ => false | _ => true)
      ++ (match r.title with | some t => titleHtml t | none => [])), s.o)
  | _ => none

end SvelteSSR.Pkg16SpecialElements07.Ex
