/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: from the failures of Match at a
  continuation tag to the code of the source text for `syntaxErrorCont` (sec-blocks-syntax-errors):
  where the open block still allows a clause (`in_clause`), and where it allows none (`closed_tag`).
  The lifting from the tag to the source text is that of package 01 (`dead_of_at`, `run_of_J`).
-/
import SvelteSyntax.Pkg09ControlFlow02Classify
import SvelteSyntax.Pkg09ControlFlow02Blocks

namespace SvelteSyntax.Pkg09ControlFlow02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {fs : Stk} {i j j₀ k pm t u : Nat} {c : String}
  {Γ : Env} {XTs : Option Ext} {ts : Bool} {ex : Expected} {h : Bool} {a b : Expr} {L : Level}

/-! ## The code of a rejected source text -/

/-- The source text is rejected at `pm`, and its code is `c`, or what the retry with TypeScript
    syntax makes of `c` (sec-grammar-notation-syntax-errors, notation.syntax-error.ts-retry), as
    `Pkg09ControlFlow01.Rejected` for `syntaxErrorCont`. -/
def Rejects (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (c : String) (pm : Nat) : Prop :=
  ∃ e, syntaxErrorCont S X XTs D = some e ∧ e.pos = pm ∧ e.code = tsRetry S X XTs (fuel S.size) c

/-- The code of a source text that is rejected with a code to which the retry does not apply. -/
theorem Rejects.code (x : Rejects S X XTs D c pm) (h1 : c ≠ "expected_token")
    (h2 : c ≠ "js_parse_error") : (syntaxErrorCont S X XTs D).map (·.code) = some c := by
  obtain ⟨e, h3, -, h4⟩ := x
  rw [h3, Option.map_some, h4, tsRetry_other _ h1 h2]

set_option maxRecDepth 4000 in
/-- The code of a source text whose script is TypeScript, for which there is no retry
    (notation.syntax-error.ts-retry). -/
theorem Rejects.code_ts (x : Rejects S X none D c pm) :
    (syntaxErrorCont S X none D).map (·.code) = some c := by
  obtain ⟨e, h3, -, h4⟩ := x
  generalize fuel S.size = n at h4
  exact (congrArg (Option.map (·.code)) h3).trans (congrArg some (h4.trans (tsRetry_none _)))

set_option maxRecDepth 4000 in
/-- The code of a source text that TypeScript syntax does not make valid
    (notation.syntax-error.ts-retry). -/
theorem Rejects.code_js {XT : Ext} (x : Rejects S X (some XT) D c pm)
    (hn : ¬ ∃ Γ, Match grammar S XT (.ref goal) 0 [] (some (S.size, Γ))) :
    (syntaxErrorCont S X (some XT) D).map (·.code) = some c := by
  obtain ⟨e, h3, -, h4⟩ := x
  exact (congrArg (Option.map (·.code)) h3).trans (congrArg some (h4.trans
    (tsRetry_rejected _ (by rintro _ ⟨⟩; exact hn))))

/-! ## The failures and the code -/

/-- `v` is no code or `c`. -/
def Only (c : String) (v : Option String) : Prop := v = none ∨ v = some c

/-- The failures that the code `c` allows: before `pm`, or at `pm` with no code other than `c`
    (sec-grammar-notation-syntax-errors). -/
def May (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (pm : Nat) (c : String) : FailProp :=
  fun fs p ex => (p < pm ∨ p = pm ∧ (Only c (blockCode S X ts pm ⟨ex, fs⟩) ∧ Only c (tagWeak S pm ⟨ex, fs⟩) ∧
    Only c (contCode S pm ⟨ex, fs⟩))) ∧ DeclOk S X D ex

/-- A failure at `pm` that gives the code `c`. -/
def Has (S : Array Nat) (X : Ext) (ts : Bool) (pm : Nat) (c : String) : FailProp :=
  fun fs p ex => p = pm ∧ (blockCode S X ts pm ⟨ex, fs⟩ = some c ∨ contCode S pm ⟨ex, fs⟩ = some c)

theorem may_low : Low S X D pm (May S X D ts pm c) := ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

/-- **From the failures to the code** (sec-grammar-notation-syntax-errors), as
    `Pkg09ControlFlow01.code_of_root`. -/
theorem code_of_root (hA : Answers S X)
    (x : RootDead S X (May S X D XTs.isNone pm c) (Has S X XTs.isNone pm c)) : Rejects S X XTs D c pm := by
  obtain ⟨e, he, x⟩ := x
  obtain ⟨r', fl, h1, h2, h3, h4, h5, h6⟩ := run_of_J hA.sound x
  have hr : acceptedL S.size (some r') = false := by
    cases r' with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; exact he
  have hd : Int.declCodeInt S X D fl.decls = none := by
    unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl
  have hc : classifyCont S X XTs.isNone D fl = c := by
    unfold classifyCont
    rw [hd, h3]
    simp only
    obtain ⟨y, hy, h7⟩ := h5
    rcases findSome_all (l := fl.fails) (f := fun x => blockCode S X XTs.isNone pm x.fail) (c := c)
      (fun x hx => by exact (h4 x hx).1) with hb | hb
    · rcases findSome_all (l := fl.fails) (f := fun x => tagWeak S pm x.fail) (c := c)
        (fun x hx => by exact (h4 x hx).2.1) with hw | hw
      · rcases findSome_all (l := fl.fails) (f := fun x => contCode S pm x.fail) (c := c)
          (fun x hx => by exact (h4 x hx).2.2) with hk | hk
        · rw [List.findSome?_eq_none_iff] at hb hk
          rcases h7 with h7 | h7
          · have := hb y hy
            rw [show blockCode S X XTs.isNone pm y.fail = some c from h7] at this; cases this
          · have := hk y hy
            rw [show contCode S pm y.fail = some c from h7] at this; cases this
        · rw [hb, hw, hk]
      · rw [hb, hw]
    · rw [hb]
  refine ⟨{ code := tsRetry S X XTs (fuel S.size) c, pos := fl.pos,
            expected := fl.fails.map (·.fail.expected.describe),
            stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }, ?_, h3, rfl⟩
  unfold syntaxErrorCont syntaxErrorContWith
  rw [h1]
  simp only [hr, hc, Bool.false_eq_true, ite_false]

/-- The codes of the rules of package 01 are kept (`classifyCont_eq_blk`): from the failures that
    package 01 allows. -/
theorem code_of_root_blk (hA : Answers S X)
    (x : RootDead S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c)) : Rejects S X XTs D c pm := by
  obtain ⟨e, h1, h2, h3⟩ := Pkg09ControlFlow01.code_of_root hA x
  obtain ⟨e', he, x⟩ := x
  obtain ⟨r', fl, g1, -, g3, -, ⟨y, hy, g5⟩, -⟩ := run_of_J hA.sound x
  have heq : classifyCont S X XTs.isNone D fl = classifyBlk S X XTs.isNone D fl := by
    refine classifyCont_eq_blk _ _ _ _ _ (.inr (.inl ⟨y, hy, ?_⟩))
    rw [g3]
    rcases g5 with g5 | ⟨-, g5⟩
    · exact .inl (by rw [show blockCode S X XTs.isNone pm y.fail = _ from g5]; rfl)
    · exact .inr (by rw [show tagWeak S pm y.fail = _ from g5]; rfl)
  refine ⟨e, ?_, h2, h3⟩
  rw [← h1]
  unfold syntaxErrorCont syntaxErrorContWith syntaxErrorBlk syntaxErrorBlkWith
  rw [g1]
  simp only [heq]

/-! ## A clause that the open block allows -/

/-- **A continuation tag where the open block allows a clause and reads none**
    (sec-blocks-syntax-errors), as `Pkg09ControlFlow01.in_clause_tag`: at `t`, `{`, optional white
    space and `:`; `P` and `T` are the properties of the failures. -/
theorem in_clause {P T : FailProp} (hA : Answers S X) (hL : Low S X D pm P) (hx : At S X D t L Γ j₀ t t) {c' : Expr}
    (hc : L.clauses = some c') (ht : Tag S t u 58) (hp : u < pm)
    (hJ : ∀ s, Base pm s → J S X P T s c' t Γ (some (t, Γ)) true) : RootDead S X P T := by
  have htu := ht.space.1
  have hu := ht.marker
  have hne : S[t]? ≠ some 60 := by rw [ht.brace]; simp
  have hk : L.kind.isBlock = true := by cases L <;> first | rfl | cases hc
  refine (dead_of_at hA ⟨hL, by omega, fun h => by omega⟩ hx).2.2.2 (Nat.le_refl _) ?_
  intro s₁ s₂ s₃ hs1 hs2 hs3
  refine ⟨t, false, true, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s _ _ => node_marker hA hL ht.brace ht.space
    (.inr (.inl hu)) (by rw [hu]; simp) hp) hs1, ⟨t, true, false, by rw [hc]; exact hJ s₂ hs2.base, ?_, rfl⟩, rfl⟩
  rw [close_eq hk]
  obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
    cases L <;> first | exact ⟨_, rfl⟩ | cases hk
  exact .refN (hcs ▸ closer_rule hk) (tag_marker hL ht.brace ht.space (by rw [hu]; simp) hp)

/-- The stack `fs` is inside the tag at `t` of a clause nonterminal `k`, where the failures at `pm`
    have the code `c` (`clauseCode`) and no code of package 01. -/
structure InClause (S : Array Nat) (pm k t : Nat) (c : String) (fs : Stk) : Prop where
  ctx : TagCtx S pm k t fs
  out : inTag S pm ⟨.cls, [(k, t)]⟩ = false
  code : clauseCode S (markerOf S t) k = some c
  marker : cpAt S (markerOf S t) = 58
  lt : markerOf S t < pm
  eof : c = "expected_token" ∨ pm < S.size

/-- Every failure at `pm` in the tag gives the code. -/
theorem InClause.gives (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) (h1 : ex ≠ .notMatched)
    (h2 : DeclOk S X D ex) : May S X D ts pm c fs pm ex ∧ Has S X ts pm c fs pm ex := by
  have hi : inTag S pm ⟨ex, fs⟩ = false := (x.ctx.inTag hk).trans x.out
  have hb : blockCode S X ts pm ⟨ex, fs⟩ = none := by
    rw [x.ctx.code h1]; unfold tagStrong; rw [hi]; rfl
  have hw : Only c (tagWeak S pm ⟨ex, fs⟩) := by
    cases h : tagWeak S pm ⟨ex, fs⟩ with
    | none => exact .inl rfl
    | some d =>
      have hd := tagWeak_code h
      rcases x.eof with rfl | he
      · exact .inr (by rw [hd])
      · unfold tagWeak eofInClause at h
        rw [hi, show decide (pm ≥ S.size) = false by simp; omega] at h
        simp at h
  have hc : contCode S pm ⟨ex, fs⟩ = some c := by
    unfold contCode
    have : (ex == Expected.notMatched) = false := by
      cases ex <;> first | rfl | exact absurd rfl h1
    simp only [this, x.ctx.tag, x.marker, x.lt, x.code, Bool.false_eq_true, ite_false, beq_self_eq_true, decide_true, Bool.and_self, ite_true]
  exact ⟨⟨.inr ⟨rfl, .inl hb, hw, .inr hc⟩, h2⟩, rfl, .inr hc⟩

theorem InClause.push (x : InClause S pm k t c fs) {n p : Nat}
    (h1 : (n != 64 && n != 13 && (n != 3 && n != 18) && !isConstruct n && n != 16) = true)
    (h2 : (blockTags.contains n || contents.contains n) = false) : InClause S pm k t c ((n, p) :: fs) :=
  ⟨neutral_ok h1 h2 x.ctx, x.out, x.code, x.marker, x.lt, x.eof⟩

local notation "𝒫" => May S X D ts pm c
local notation "𝒯" => Has S X ts pm c

/-- White space that ends at or before `pm`. -/
theorem InClause.ws (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) (hw : WsRun S i j) (hj : j ≤ pm) :
    J S X 𝒫 𝒯 fs (.ref 0) i Γ (some (j, Γ)) false := by
  refine jws hw ?_ (by simp)
  rcases Nat.lt_or_eq_of_le hj with h | rfl
  · exact may_low.cls h
  · exact ((x.push (n := 0) rfl rfl).gives hk (by simp) (declOk_of fun _ h => by cases h)).1

theorem InClause.req (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) (hw : WsRun S i j) (hlt : i < j)
    (hj : j ≤ pm) : J S X 𝒫 𝒯 fs (.ref 1) i Γ (some (j, Γ)) false := by
  refine jreq hw hlt ?_ (by simp)
  rcases Nat.lt_or_eq_of_le hj with h | rfl
  · exact may_low.cls h
  · exact ((x.push (n := 1) rfl rfl).gives hk (by simp) (declOk_of fun _ h => by cases h)).1

/-- White space that is missing at `pm`. -/
theorem InClause.reqNo (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) (hw : ¬ WsAt S pm) :
    J S X 𝒫 𝒯 fs (.ref 1) pm Γ none true :=
  have h := (x.push (n := 1) (p := pm) rfl rfl).gives (X := X) (D := D) (ts := ts) hk (ex := .cls) (by simp) (declOk_of fun _ h => by cases h)
  jreqNo hw h.1 (fun _ => h.2)

/-- A literal that fails at or before `pm`; the flag says whether it fails at `pm`. -/
theorem InClause.lit (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) {cs : List Nat}
    (hl : litAt S false cs i = false) (hi : i + litFailAt S cs false i ≤ pm) :
    J S X 𝒫 𝒯 fs (.lit cs false) i Γ none (decide (i + litFailAt S cs false i = pm)) := by
  have hK : litK S fs cs false i = litFailAt S cs false i := by simp [litK, x.ctx.base.style]
  refine .litNo (litStep_none hl) ?_ ?_ <;> rw [hK]
  · rcases Nat.lt_or_eq_of_le hi with h | h
    · exact may_low.lit h
    · rw [h]; exact (x.gives hk (by simp) (declOk_of fun _ h => by cases h)).1
  · intro h
    rw [of_decide_eq_true h]; exact (x.gives (D := D) hk (by simp) (declOk_of fun _ h => by cases h)).2

/-- A literal whose first code point is not at `i`. -/
theorem InClause.head (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) {d : Nat} {cs : List Nat}
    (hc : S[i]? ≠ some d) (hi : i ≤ pm) : J S X 𝒫 𝒯 fs (.lit (d :: cs) false) i Γ none (decide (i = pm)) := by
  have h0 : litFailAt S (d :: cs) false i = 0 := by
    have := litK_zero (cs := cs) hc []
    simpa [litK, inStyle] using this
  have := x.lit (X := X) (D := D) (ts := ts) (Γ := Γ) hk (litAt_head (cs := cs) hc) (by omega)
  rwa [h0, Nat.add_zero] at this

/-- The beginning of the tag up to its keyword, which is read, and the rest. -/
theorem InClause.kw (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) {cs : List Nat} (ht : Tag S t u 58) (hu : u ≤ pm)
    (hl : litAt S false cs u = true) (hr : J S X 𝒫 𝒯 fs b (u + cs.length) Γ none h) :
    J S X 𝒫 𝒯 fs (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) b))) t Γ none h :=
  (J.seq (h₂ := h) (jlit1 ht.brace) (.seq (h₁ := false) (h₂ := h) (x.ws hk ht.space hu) (.seq (h₁ := false) (h₂ := h)
    (.lit (litStep_some hl)) hr))).flag (by simp)

/-- The keyword of the tag is not read. -/
theorem InClause.kwNo (x : InClause S pm k t c fs) (hk : blockTags.contains k = true) {cs : List Nat} (ht : Tag S t u 58) (hu : u ≤ pm)
    (hl : litAt S false cs u = false) (hp : u + litFailAt S cs false u ≤ pm) :
    J S X 𝒫 𝒯 fs (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) b))) t Γ none
      (decide (u + litFailAt S cs false u = pm)) :=
  (J.seq (h₂ := decide (u + litFailAt S cs false u = pm)) (jlit1 ht.brace) (.seq (h₁ := false)
    (h₂ := decide (u + litFailAt S cs false u = pm)) (x.ws hk ht.space hu) (.seqNo (x.lit hk hl hp)))).flag (by simp)

/-- The stack inside the nonterminal of a clause tried at `t`. -/
theorem inClause_mk (hs : Base pm fs) (ht : Tag S t u 58)
    (hk : (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true) (hk2 : blockTags.contains k = true)
    (hk3 : blocks.contains k = false) (ho : inTag S pm ⟨.cls, [(k, t)]⟩ = false) (hc : clauseCode S u k = some c)
    (hp : u < pm) (he : c = "expected_token" ∨ pm < S.size) : InClause S pm k t c ((k, t) :: fs) := by
  have hm := markerOf_eq ht.space
  exact ⟨clause_ctx hs hk hk2 hk3, ho, by rw [hm]; exact hc, by rw [hm]; exact cpAt_some ht.marker, by rw [hm]; exact hp, he⟩

/-! ## A block that allows no clause any more -/

theorem kind_nt {k : Nat} : (kindOfNT k = .ifBlock → k = NT.IfBlock) ∧ (kindOfNT k = .eachBlock → k = NT.EachBlock) ∧
    (kindOfNT k = .awaitBlock → k = NT.AwaitBlock) := by
  unfold kindOfNT
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h
    repeat' split at h
    all_goals first | (cases h; done) | (rename_i h1; exact beq_iff_eq.mp h1) | (simp_all)

/-- The nonterminal of the blocks with clauses (sec-if-block-syntax, sec-each-block-syntax,
    sec-await-block-syntax). -/
def blockNT : Kind → Nat
  | .ifBlock => NT.IfBlock
  | .eachBlock => NT.EachBlock
  | .awaitBlock => NT.AwaitBlock
  | _ => 0

/-- The levels at which a block with clauses allows none any more: after the else clause of an if or each
    block, and after the then and the catch clause of an await block. -/
def Closed (L : Level) : Prop := L = .ifElse ∨ L = .eachElse ∨ L = .awaitDone

theorem not_clause {k : Nat} (h : contents.contains k = true ∨ blocks.contains k = true ∨ closers.contains k = true) :
    ∀ u, clauseCode S u k = none := by
  intro u
  have key : ∀ k ∈ contents ++ blocks ++ closers, (k == NT.IfBlockElseIf || k == NT.IfBlockElse) = false ∧
      (k == NT.EachBlockElse) = false ∧ (k == NT.AwaitBlockThen) = false ∧ (k == NT.AwaitBlockCatch) = false := by decide
  obtain ⟨h1, h2, h3, h4⟩ := key k (by
    simp only [List.contains_iff_mem] at h
    simp only [List.mem_append]
    rcases h with h | h | h <;> simp [h])
  unfold clauseCode
  rw [h1, h2, h3, h4]; rfl

/-- **A continuation tag in a block that allows no clause any more** (if.else-duplicate,
    each.else-duplicate, await.clause-duplicate): the farthest failures are at `:`, and the code is
    that of `closedCode`. -/
theorem closed_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hL' : Closed L) (ht : Tag S t u 58)
    (hc : closedCode S u (blockNT L.kind) = some c) : Rejects S X XTs D c u := by
  have hb := ht.brace
  have hw := ht.space
  have hu := ht.marker
  have htu := hw.1
  have hus := (Array.getElem?_eq_some_iff.mp hu).1
  have h35 : S[u]? ≠ some 35 := by rw [hu]; simp
  have h47 : S[u]? ≠ some 47 := by rw [hu]; simp
  have hL : Low S X D u (May S X D XTs.isNone u c) := may_low
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have hk : L.kind.isBlock = true := by rcases hL' with rfl | rfl | rfl <;> rfl
  have hcl : L.clauses = none := by rcases hL' with rfl | rfl | rfl <;> rfl
  have hend : ∀ {x : Failure}, eofInClause S u x = false := by
    intro x; unfold eofInClause; rw [show decide (u ≥ S.size) = false by simp; omega]; rfl
  -- a failure with no code
  have quiet : ∀ {fs : Stk} {ex : Expected}, ex ≠ .notMatched → DeclOk S X D ex →
      blockCode S X XTs.isNone u ⟨ex, fs⟩ = none → inTag S u ⟨ex, fs⟩ = false →
      (∀ f, readTag fs = some f → ∀ u, clauseCode S u f.1 = none) → May S X D XTs.isNone u c fs u ex := by
    intro fs ex h1 h2 h3 h4 h5
    refine ⟨.inr ⟨rfl, .inl h3, .inl ?_, .inl ?_⟩, h2⟩
    · unfold tagWeak; rw [h4, hend]; rfl
    · unfold contCode
      have : (ex == Expected.notMatched) = false := by
        cases ex <;> first | rfl | exact absurd rfl h1
      simp only [this, Bool.false_eq_true, ite_false]
      cases hr : readTag fs with
      | none => rfl
      | some f => obtain ⟨k, t⟩ := f; simp only [h5 _ hr, ite_self]
  -- a tag with another marker
  have tg : ∀ {k d : Nat} {cs : List Nat} {e : Expr} {s : Stk}, TagCtx S u k t ((k, t) :: s) →
      blocks.contains k = true ∨ closers.contains k = true → blockTags.contains k = true →
      grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit (d :: cs) false) e))) →
      S[u]? ≠ some d → J S X (May S X D XTs.isNone u c) (Has S X XTs.isNone u c) s (.ref k) t Γ none false := by
    intro k d cs e s hc hk1 hk2 hk hd
    have hin : ∀ {fs ex}, TagCtx S u k t fs → inTag S u ⟨ex, fs⟩ = false := by
      intro fs ex x
      rw [x.inTag hk2]
      unfold inTag
      have h1 : readTag [(k, t)] = some (k, t) := by
        unfold readTag; rw [List.find?_cons_of_pos (by simp only [hk2, Bool.true_or])]
      have h2 : (blocks.contains k || closers.contains k) = true := by rcases hk1 with h | h <;> simp only [h, Bool.or_true, Bool.true_or]
      simp only [h1, markerOf_eq hw, h2, ite_true, Nat.lt_irrefl, decide_false, Bool.false_and]
    have q : ∀ {fs ex}, TagCtx S u k t fs → ex ≠ .notMatched → DeclOk S X D ex → May S X D XTs.isNone u c fs u ex := by
      intro fs ex x h1 h2
      refine quiet h1 h2 ?_ (hin x) ?_
      · rw [x.code h1]; unfold tagStrong; rw [hin x]; rfl
      · intro f hf; rw [x.tag] at hf; cases hf; exact not_clause (.inr hk1)
    refine .refN hk ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false)
      (jws hw (q (neutral_ok rfl rfl hc) (by simp) (declOk_of fun _ h => by cases h)) (by simp))
      (.seqNo (.litNo (litStep_none (litAt_head hd)) ?_ (by simp))))).flag (by simp))
    rw [litK_zero hd]
    exact q hc (by simp) (declOk_of fun _ h => by cases h)
  have node : ∀ s, Around u s → kindOf s = L.kind → J S X (May S X D XTs.isNone u c)
      (Has S X XTs.isNone u c) s (.ref 16) t Γ none true := by
    intro s hs hks
    have hs16 : Around u ((16, t) :: s) := hs.push (okFrame_lt rfl (by omega)) rfl
    have hs' : Around u ((65, t) :: (16, t) :: s) := hs16.push (okFrame_other rfl) rfl
    have hk16 : kindOf ((16, t) :: s) = L.kind := (kindOf_push rfl).trans hks
    -- the innermost open construct on the stack is the block
    have hin : ∃ p, innermost ((19, t) :: (16, t) :: s) = some (blockNT L.kind, p) := by
      rw [innermost_push rfl]
      cases hi : innermost ((16, t) :: s) with
      | none =>
        have : kindOf ((16, t) :: s) = .root := by simp [kindOf, hi]
        rw [hk16] at this; rw [this] at hk; cases hk
      | some f =>
        have hf := hk16 ▸ kindOf_some hi
        obtain ⟨f1, f2⟩ := f
        refine ⟨f2, ?_⟩
        rcases hL' with rfl | rfl | rfl
        · rw [show f1 = 66 from kind_nt.1 hf.symm]; rfl
        · rw [show f1 = 71 from kind_nt.2.1 hf.symm]; rfl
        · rw [show f1 = 79 from kind_nt.2.2 hf.symm]; rfl
    have cx : ∀ {k}, (k != 64 && k != 13 && (k != 3 && k != 18)) = true → blockTags.contains k = true →
        TagCtx S u k t ((k, t) :: (65, t) :: (16, t) :: s) := by
      intro k h1 h2
      refine ⟨hs'.base.push (okFrame_lt h1 (by omega)), ?_, .inr (.inr (by rw [markerOf_eq hw, cpAt_some hu]; simp))⟩
      unfold readTag
      rw [List.find?_cons_of_pos (by simp only [h2, Bool.true_or])]
    have h19 : Around u ((19, t) :: (16, t) :: s) := hs16.push (okFrame_other rfl) rfl
    have hbr : blockNT L.kind = NT.IfBlock ∨ blockNT L.kind = NT.EachBlock ∨ blockNT L.kind = NT.AwaitBlock := by
      rcases hL' with rfl | rfl | rfl <;> simp [blockNT, Level.kind]
    have hbc : blockCode S X XTs.isNone u ⟨.notMatched, (19, t) :: (16, t) :: s⟩ = none := by
      obtain ⟨p, hp⟩ := hin
      have hm : misplaced S u ⟨.notMatched, (19, t) :: (16, t) :: s⟩ = none := by
        unfold misplaced
        simp only [hp, cpAt_some hu]
        rcases hbr with h | h | h <;> rw [h] <;> rfl
      unfold blockCode
      rw [h19.outside.unknown, h19.base.no_ave, h19.base.no_unclosed, hm]
      unfold tagStrong
      rw [h19.outside.inTag]
      rfl
    have hcc : contCode S u ⟨.notMatched, (19, t) :: (16, t) :: s⟩ = some c := by
      obtain ⟨p, hp⟩ := hin
      unfold contCode
      simp only [hp, cpAt_some hu, ← hc]
      rfl
    refine (node_of_block (h₁ := false) (h₂ := true) hL (by omega) hb ?_ (tags_no (D := D) hA hb hw (.inr (.inl hu)) ?_ ?_)).flag (by simp)
    · exact .choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) (.inl rfl) rfl r66 h35)
        (.choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) (.inl rfl) rfl r71 h35)
        (.choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) (.inl rfl) rfl r79 h35)
        (.choiceR (h₁ := false) (h₂ := false) (tg (cx rfl rfl) (.inl rfl) rfl r77 h35) (tg (cx rfl rfl) (.inl rfl) rfl r87 h35))))
    · intro s' ex hs1 hd hnm
      by_cases he : ex = .notMatched
      · subst he
        rw [hnm rfl]
        refine ⟨.inr ⟨rfl, .inl hbc, .inl ?_, .inr hcc⟩, hd⟩
        unfold tagWeak
        rw [show [(19, t)] ++ (16, t) :: s = (19, t) :: (16, t) :: s from rfl, h19.outside.inTag, hend]; rfl
      · have ha : Around u (s' ++ (16, t) :: s) := by
          clear hnm
          induction s' with
          | nil => exact hs16
          | cons f s' ih =>
            have hf := hs1 f List.mem_cons_self
            have : (f.1 != 64 && f.1 != 13 && (f.1 != 3 && f.1 != 18) && !isConstruct f.1 && f.1 != 16) = true ∧
                (blockTags.contains f.1 && !contents.contains f.1) = false := by
              have hc : f.1 = 0 ∨ f.1 = 19 ∨ f.1 = 86 ∨ f.1 = 89 ∨ f.1 = 90 ∨ f.1 = 91 ∨ f.1 = 92 ∨ f.1 = 93 := by omega
              rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
            exact (ih fun g hg => hs1 g (List.mem_cons_of_mem _ hg)).push (okFrame_other this.1) this.2
        exact quiet he hd (ha.code (.inl he)) ha.outside.inTag fun f hf => not_clause (.inl (ha.outside f hf))
    · exact fun _ => ⟨rfl, .inr hcc⟩
  refine code_of_root hA ((dead_of_at hA ⟨hL, by omega, fun h => by omega⟩ hx).2.2.2 (Nat.le_refl _) ?_)
  intro s₁ s₂ s₃ h1 h2 h3
  refine ⟨t, true, false, content_ends hne (fun _ _ _ => hL.here (by omega)) node h1, ?_, rfl⟩
  obtain ⟨hcx, hc1, hc2⟩ := closer_ctx (S := S) (t := t) hk h3.base
  refine ⟨t, false, false, by rw [hcl]; exact ⟨rfl, rfl⟩, ?_, rfl⟩
  rw [close_eq hk]
  obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
    cases L <;> first | exact ⟨_, rfl⟩ | cases hk
  exact tg hcx (.inr hc2) hc1 (hcs ▸ closer_rule hk) h47

end SvelteSyntax.Pkg09ControlFlow02
