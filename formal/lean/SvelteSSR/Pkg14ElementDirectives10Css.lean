/-
  Annex D.7 (SvelteSSR), work package 14-element-directives-10: the text of a `style` attribute with
  `style:` directives, and what a CSS parser reads in it (style.server).

  The server does not write tokens, it writes text. `styleText` cuts the text of the base into the source
  texts of its declarations (`cut`), at the semicolons that end a declaration according to CSS Syntax, keeps
  those that no directive names, and appends the declarations of the directives. `style_text` states that the
  CSS tokenizer `CssTok.tok` and the parser of a declaration list `declsOf` read StyleDeclarations
  (sec-styledeclarations) in this text, so that pasting the pieces together joins no two tokens and moves no
  end of a declaration.

  The proof is about the tokenizer: `lex1` is one step of it, `lex1_cont` says what may follow the text of a
  token without a change of the token.
-/
import SvelteRender.Pkg14ElementDirectives04
import SvelteRender.Pkg12Events03Dom

namespace SvelteSSR.Pkg14ElementDirectives10

open SvelteRender (cssName isAsciiWs)
open SvelteRender.Integ
open SvelteRender.Pkg12Events03 (toLower_toNat toLower_idem)
open SvelteRender.Pkg14ElementDirectives04 (Css declarations baseDecls dirDecls NoWs cssName_eq
  cssName_ordinary)

/-! ## One step of the tokenizer -/

/-- White space of CSS Syntax. -/
def isW (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\x0c'

/-- Whether a comment is closed. -/
def commentT : List Char → Bool
  | [] => false
  | '*' :: '/' :: _ => true
  | _ :: cs => commentT cs

/-- Whether a string with the quote `q` is closed. -/
def strT (q : Char) : List Char → Bool
  | [] => false
  | '\\' :: _ :: cs => strT q cs
  | c :: cs => if c = q then true else strT q cs

/-- Whether an unquoted URL is closed. -/
def urlT : List Char → Bool
  | [] => false
  | ')' :: _ => true
  | _ :: cs => urlT cs

/-- Whether a quote follows, after spaces (CSS Syntax §4.3.4: `url(` before a quote is a function). -/
def probe (l : List Char) : Bool :=
  (l.dropWhile (· = ' ')).head? = some '"' || (l.dropWhile (· = ' ')).head? = some '\''

/-- The token that starts with the name `m`, before the text `x`: a URL, a function or an ident-token (CSS
    Syntax §4.3.4). -/
def nameTok (m x : List Char) : Option (List CTok × List Char × Bool) :=
  match x with
  | '(' :: rest =>
    if (String.ofList m).toLower == "url" && !probe rest then
      some ([.other (String.ofList (m ++ '(' :: (CssTok.url ['(', 'l', 'r', 'u'].reverse rest).1.drop 4))],
        (CssTok.url ['(', 'l', 'r', 'u'].reverse rest).2, urlT rest)
    else some ([.opn (String.ofList m ++ "(") ')'], rest, true)
  | rest => some ([.ident (String.ofList m)], rest, true)

theorem nameTok_paren (m x : List Char) : nameTok m ('(' :: x) =
    if ((String.ofList m).toLower == "url" && !probe x) = true then
      some ([.other (String.ofList (m ++ '(' :: (CssTok.url ['(', 'l', 'r', 'u'].reverse x).1.drop 4))],
        (CssTok.url ['(', 'l', 'r', 'u'].reverse x).2, urlT x)
    else some ([.opn (String.ofList m ++ "(") ')'], x, true) := rfl

theorem nameTok_other (m : List Char) {x : List Char} (hx : ¬∃ r', x = '(' :: r') :
    nameTok m x = some ([.ident (String.ofList m)], x, true) := by
  unfold nameTok
  split
  · exact absurd ⟨_, rfl⟩ hx
  · rfl

/-- One step of `CssTok.toks`: the token (none for a comment), the rest of the text, and whether the token
    is complete, that is, not a comment, string or URL that the end of the text ends. -/
def lex1 : List Char → Option (List CTok × List Char × Bool)
  | [] => none
  | c :: cs =>
    if isW c then some ([.ws], cs.dropWhile isW, true)
    else if c = '/' && cs.head? = some '*' then some ([], CssTok.skipComment cs.tail, commentT cs.tail)
    else if c = '"' || c = '\'' then
      some ([.other (String.ofList (CssTok.str c [c] cs).1)], (CssTok.str c [c] cs).2, strT c cs)
    else if c = ':' then some ([.colon], cs, true)
    else if c = ';' then some ([.semicolon], cs, true)
    else if c = '(' then some ([.opn "(" ')'], cs, true)
    else if c = '[' then some ([.opn "[" ']'], cs, true)
    else if c = '{' then some ([.opn "{" '}'], cs, true)
    else if c = ')' || c = ']' || c = '}' then some ([.cls c], cs, true)
    else if CssTok.nameChar c && !(c.isDigit) then
      nameTok (CssTok.name [c] cs).1 (CssTok.name [c] cs).2
    else if c.isDigit || c = '.' then
      some ([.other (String.ofList (CssTok.name [c] cs).1)], (CssTok.name [c] cs).2, true)
    else some ([.delim c], cs, true)

theorem toks_nil (n : Nat) : CssTok.toks n [] = [] := by cases n <;> rfl

/-- The tokens of a text after one step. -/
def emit (n : Nat) : Option (List CTok × List Char × Bool) → List CTok
  | none => []
  | some (ts, r, _) => ts ++ CssTok.toks n r

theorem ite_app {α β : Type} (f : α → β) {c : Prop} [Decidable c] {A B : β} {X Y : α} (h1 : c → A = f X)
    (h2 : ¬c → B = f Y) : (if c then A else B) = f (if c then X else Y) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem toks_lex (n : Nat) (cs : List Char) : CssTok.toks (n + 1) cs = emit n (lex1 cs) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => rfl) (fun _ => ?_)
    refine ite_app (emit n) (fun _ => ?_) (fun _ => ?_)
    · dsimp only
      cases (CssTok.name [c] cs).2 with
      | nil => rfl
      | cons d rest =>
        by_cases hd : d = '('
        · subst hd
          exact ite_app (emit n) (fun _ => rfl) (fun _ => rfl)
        · rw [nameTok_other _ (by rintro ⟨x, e⟩; cases e; exact hd rfl)]
          split
          · rename_i h; cases h; exact absurd rfl hd
          · rfl
    refine ite_app (emit n) (fun _ => rfl) (fun _ => rfl)

/-! ## The text of a token and what may follow it -/

/-- What may follow the text of a token in place of `r`: a text `r'` that starts as `r` does, or with `;` or
    `!`, or an empty one; and a quote follows after spaces in both or in neither. -/
def Cont (r r' : List Char) : Prop :=
  (∀ c, r'.head? = some c → r.head? = some c ∨ c = ';' ∨ c = '!') ∧ probe r' = probe r

theorem str_quote {q : Char} (hq : q ≠ '\\') (acc cs : List Char) :
    CssTok.str q acc (q :: cs) = ((q :: acc).reverse, cs) := by
  conv => lhs; unfold CssTok.str
  split
  · rename_i h; cases h
  · rename_i h; cases h; exact absurd rfl hq
  · rename_i h; cases h; simp

theorem str_other {q c : Char} (hc : c ≠ '\\') (hq : c ≠ q) (acc cs : List Char) :
    CssTok.str q acc (c :: cs) = CssTok.str q (c :: acc) cs := by
  conv => lhs; unfold CssTok.str
  split
  · rename_i h; cases h
  · rename_i h; cases h; exact absurd rfl hc
  · rename_i h; cases h; simp [hq]

theorem strT_quote {q : Char} (hq : q ≠ '\\') (cs : List Char) : strT q (q :: cs) = true := by
  unfold strT
  split
  · rename_i h; cases h
  · rename_i h; cases h; exact absurd rfl hq
  · rename_i h; cases h; simp

theorem strT_other {q c : Char} (hc : c ≠ '\\') (hq : c ≠ q) (cs : List Char) :
    strT q (c :: cs) = strT q cs := by
  conv => lhs; unfold strT
  split
  · rename_i h; cases h
  · rename_i h; cases h; exact absurd rfl hc
  · rename_i h; cases h; simp [hq]

theorem str_cont (q : Char) (hq : q ≠ '\\') (cs acc : List Char) : ∃ p, cs = p ++ (CssTok.str q acc cs).2 ∧
    (strT q cs = true → ∀ r', CssTok.str q acc (p ++ r') = ((CssTok.str q acc cs).1, r') ∧
      strT q (p ++ r') = true) := by
  match cs with
  | [] => exact ⟨[], rfl, fun h => by simp [strT] at h⟩
  | ['\\'] =>
    refine ⟨['\\'], ?_, fun h => ?_⟩
    · simp [CssTok.str, Ne.symm hq]
    · simp [strT, Ne.symm hq] at h
  | '\\' :: c :: cs =>
    obtain ⟨p, h1, h2⟩ := str_cont q hq cs (c :: '\\' :: acc)
    refine ⟨'\\' :: c :: p, by simp only [CssTok.str, List.cons_append]; rw [← h1], fun h r' => ?_⟩
    simp only [strT, CssTok.str, List.cons_append] at h ⊢
    exact h2 h r'
  | c :: cs =>
    by_cases hc : c = '\\'
    · subst hc
      cases cs with
      | nil => exact ⟨['\\'], by simp [CssTok.str, Ne.symm hq], fun h => by simp [strT, Ne.symm hq] at h⟩
      | cons c cs =>
        obtain ⟨p, h1, h2⟩ := str_cont q hq cs (c :: '\\' :: acc)
        refine ⟨'\\' :: c :: p, by simp only [CssTok.str, List.cons_append]; rw [← h1], fun h r' => ?_⟩
        simp only [strT, CssTok.str, List.cons_append] at h ⊢
        exact h2 h r'
    · by_cases he : c = q
      · subst he
        refine ⟨[c], by rw [str_quote hq]; rfl, fun _ r' => ?_⟩
        simp only [List.cons_append, List.nil_append]
        rw [str_quote hq, str_quote hq, strT_quote hq]
        exact ⟨rfl, rfl⟩
      · obtain ⟨p, h1, h2⟩ := str_cont q hq cs (c :: acc)
        refine ⟨c :: p, by rw [str_other hc he, List.cons_append, ← h1], fun h r' => ?_⟩
        rw [strT_other hc he] at h
        rw [List.cons_append, str_other hc he, str_other hc he, strT_other hc he]
        exact h2 h r'
termination_by cs.length

theorem comment_cont (cs : List Char) : ∃ p, cs = p ++ CssTok.skipComment cs ∧
    (commentT cs = true → ∀ r', CssTok.skipComment (p ++ r') = r' ∧ commentT (p ++ r') = true) := by
  induction cs using CssTok.skipComment.induct with
  | case1 => exact ⟨[], rfl, fun h => by simp [commentT] at h⟩
  | case2 cs => exact ⟨['*', '/'], rfl, fun _ r' => ⟨rfl, rfl⟩⟩
  | case3 c cs h ih =>
    obtain ⟨p, h1, h2⟩ := ih
    have e1 : CssTok.skipComment (c :: cs) = CssTok.skipComment cs := by rw [CssTok.skipComment]; exact h
    have e2 : commentT (c :: cs) = commentT cs := by rw [commentT]; exact h
    refine ⟨c :: p, by rw [e1, List.cons_append, ← h1], fun ht r' => ?_⟩
    rw [e2] at ht
    obtain ⟨h3, h4⟩ := h2 ht r'
    have h' : ∀ x, c = '*' → p ++ r' = '/' :: x → False := by
      intro x hc hx
      cases p with
      | nil =>
        have := (h2 ht []).2
        simp [commentT] at this
      | cons d p =>
        simp only [List.cons_append, List.cons.injEq] at hx
        rw [hx.1] at h1
        exact h _ hc h1
    rw [List.cons_append, CssTok.skipComment, commentT]
    · exact ⟨h3, h4⟩
    · exact h'
    · exact h'

theorem url_cont (cs acc : List Char) : ∃ p, cs = p ++ (CssTok.url acc cs).2 ∧
    (urlT cs = true → ∀ r', CssTok.url acc (p ++ r') = ((CssTok.url acc cs).1, r') ∧ urlT (p ++ r') = true) := by
  induction cs generalizing acc with
  | nil => exact ⟨[], rfl, fun h => by simp [urlT] at h⟩
  | cons c cs ih =>
    by_cases hc : c = ')'
    · subst hc
      exact ⟨[')'], rfl, fun _ r' => ⟨rfl, rfl⟩⟩
    · obtain ⟨p, h1, h2⟩ := ih (c :: acc)
      have e : ∀ x, CssTok.url acc (c :: x) = CssTok.url (c :: acc) x := by
        intro x; rw [CssTok.url]; exact hc
      have e2 : ∀ x, urlT (c :: x) = urlT x := by intro x; rw [urlT]; exact hc
      refine ⟨c :: p, by rw [e, List.cons_append, ← h1], fun h r' => ?_⟩
      rw [e2] at h
      rw [List.cons_append, e, e, e2]
      exact h2 h r'

/-- A text whose first character is not of a name. -/
def NoName (l : List Char) : Prop := ∀ c, l.head? = some c → CssTok.nameChar c = false

theorem name_stop {l : List Char} (h : NoName l) (acc : List Char) : CssTok.name acc l = (acc.reverse, l) := by
  cases l with
  | nil => rfl
  | cons c l => simp [CssTok.name, h c rfl]

theorem name_cont (cs acc : List Char) : ∃ p, cs = p ++ (CssTok.name acc cs).2 ∧
    NoName (CssTok.name acc cs).2 ∧ (CssTok.name acc cs).1 = acc.reverse ++ p ∧
    ∀ r', NoName r' → CssTok.name acc (p ++ r') = ((CssTok.name acc cs).1, r') := by
  induction cs generalizing acc with
  | nil => exact ⟨[], rfl, fun _ h => by simp [CssTok.name] at h, by simp [CssTok.name], fun r' h => name_stop h acc⟩
  | cons c cs ih =>
    by_cases hc : CssTok.nameChar c = true
    · obtain ⟨p, h1, h2, h3, h4⟩ := ih (c :: acc)
      have e : ∀ x, CssTok.name acc (c :: x) = CssTok.name (c :: acc) x := by intro x; simp [CssTok.name, hc]
      refine ⟨c :: p, by rw [e, List.cons_append, ← h1], by rw [e]; exact h2, by rw [e, h3]; simp, fun r' h => ?_⟩
      rw [List.cons_append, e, e]
      exact h4 r' h
    · have hn : NoName (c :: cs) := fun d h => by cases h; simpa using hc
      rw [name_stop hn]
      exact ⟨[], rfl, hn, by simp, fun r' h => name_stop h acc⟩

theorem ws_cont (cs : List Char) : ∃ p, cs = p ++ cs.dropWhile isW ∧
    ∀ r', (∀ c, r'.head? = some c → isW c = false) → (p ++ r').dropWhile isW = r' := by
  induction cs with
  | nil =>
    refine ⟨[], rfl, fun r' h => ?_⟩
    cases r' with
    | nil => rfl
    | cons c r' => simp [h c rfl]
  | cons c cs ih =>
    by_cases hc : isW c = true
    · obtain ⟨p, h1, h2⟩ := ih
      refine ⟨c :: p, by simp [hc, ← h1], fun r' h => ?_⟩
      simp [hc, h2 r' h]
    · refine ⟨[], by simp [hc], fun r' h => ?_⟩
      cases r' with
      | nil => rfl
      | cons c r' => simp [h c rfl]

theorem head_dropWhile (cs : List Char) : ∀ c, (cs.dropWhile isW).head? = some c → isW c = false := by
  induction cs with
  | nil => intro c h; simp at h
  | cons d cs ih =>
    intro c h
    by_cases hd : isW d = true
    · rw [List.dropWhile_cons_of_pos hd] at h; exact ih c h
    · rw [List.dropWhile_cons_of_neg hd] at h; cases h; simpa using hd

/-- What a predicate that `;` and `!` fulfil says about the first character of `r` it says about that of a
    text that may follow in place of `r`. -/
theorem Cont.head {r r' : List Char} (h : Cont r r') (P : Char → Prop) (h1 : P ';') (h2 : P '!')
    (hr : ∀ c, r.head? = some c → P c) : ∀ c, r'.head? = some c → P c := by
  intro c hc
  rcases h.1 c hc with h | rfl | rfl
  · exact hr c h
  · exact h1
  · exact h2

theorem probe_app {u : List Char} (h : ∃ c ∈ u, c ≠ ' ') (x y : List Char) : probe (u ++ x) = probe (u ++ y) := by
  induction u with
  | nil => obtain ⟨c, h, _⟩ := h; cases h
  | cons d u ih =>
    by_cases hd : d = ' '
    · subst hd
      obtain ⟨c, hc, hn⟩ := h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd rfl hn
      · have := ih ⟨c, hc, hn⟩
        simpa [probe] using this
    · simp [probe, hd]

theorem mem_of_urlT : ∀ {u : List Char}, urlT u = true → ')' ∈ u
  | [], h => by simp [urlT] at h
  | c :: u, h => by
    by_cases hc : c = ')'
    · simp [hc]
    · rw [urlT] at h
      · exact List.mem_cons_of_mem _ (mem_of_urlT h)
      · exact hc

/-- **A token stays the same token** when what follows it is replaced by what `Cont` allows. -/
theorem lex1_cont {cs r : List Char} {ts : List CTok} {ok : Bool} (h : lex1 cs = some (ts, r, ok)) :
    ∃ p, p ≠ [] ∧ cs = p ++ r ∧ (ok = true → ∀ r', Cont r r' → lex1 (p ++ r') = some (ts, r', true)) := by
  cases cs with
  | nil => cases h
  | cons c cs =>
    unfold lex1 at h
    dsimp only at h
    by_cases h1 : isW c = true
    · rw [ite_eq_left h1] at h
      cases h
      obtain ⟨p, h3, h2⟩ := ws_cont cs
      refine ⟨c :: p, by simp, by rw [List.cons_append, ← h3], fun _ r' hc => ?_⟩
      have := h2 r' (hc.head (fun c => isW c = false) (by decide) (by decide) (head_dropWhile cs))
      rw [List.cons_append]
      unfold lex1
      dsimp only
      rw [ite_eq_left h1, this]
    rw [ite_eq_right h1] at h
    by_cases h2 : (decide (c = '/') && decide (cs.head? = some '*')) = true
    · rw [ite_eq_left h2] at h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨rfl, h2⟩ := h2
      cases cs with
      | nil => cases h2
      | cons d cs =>
        cases h2
        obtain ⟨p, h3, h4⟩ := comment_cont cs
        refine ⟨'/' :: '*' :: p, by simp, by simp only [List.cons_append, List.tail_cons]; rw [← h3], fun ht r' _ => ?_⟩
        obtain ⟨h5, h6⟩ := h4 ht r'
        simp only [List.cons_append]
        unfold lex1
        dsimp only
        rw [ite_eq_right h1, ite_eq_left (by simp)]
        simp only [List.tail_cons]
        rw [h5, h6]
    rw [ite_eq_right h2] at h
    by_cases h3 : (decide (c = '"') || decide (c = '\'')) = true
    · rw [ite_eq_left h3] at h
      cases h
      have hq : c ≠ '\\' := by rintro rfl; revert h3; decide
      have hs : c ≠ '/' := by rintro rfl; revert h3; decide
      obtain ⟨p, h5, h4⟩ := str_cont c hq cs [c]
      refine ⟨c :: p, by simp, by rw [List.cons_append, ← h5], fun ht r' _ => ?_⟩
      obtain ⟨h5, h6⟩ := h4 ht r'
      rw [List.cons_append]
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_left h3, h5, h6]
    rw [ite_eq_right h3] at h
    -- a character that is a token by itself, except `/`
    have one : ∀ {t : CTok}, some ([t], cs, true) = some (ts, r, ok) → c ≠ '/' →
        (∀ x, lex1 (c :: x) = some ([t], x, true)) →
        ∃ p, p ≠ [] ∧ c :: cs = p ++ r ∧ (ok = true → ∀ r', Cont r r' → lex1 (p ++ r') = some (ts, r', true)) := by
      intro t e _ hx
      cases e
      exact ⟨[c], by simp, rfl, fun _ r' _ => hx r'⟩
    by_cases h4 : c = ':'
    · rw [ite_eq_left h4] at h
      have hs : c ≠ '/' := by rintro rfl; revert h4; decide
      refine one h hs (fun x => ?_)
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_left h4]
    rw [ite_eq_right h4] at h
    by_cases h5 : c = ';'
    · rw [ite_eq_left h5] at h
      have hs : c ≠ '/' := by rintro rfl; revert h5; decide
      refine one h hs (fun x => ?_)
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
    rw [ite_eq_right h5] at h
    by_cases h6 : c = '('
    · rw [ite_eq_left h6] at h
      have hs : c ≠ '/' := by rintro rfl; revert h6; decide
      refine one h hs (fun x => ?_)
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
    rw [ite_eq_right h6] at h
    by_cases h7 : c = '['
    · rw [ite_eq_left h7] at h
      have hs : c ≠ '/' := by rintro rfl; revert h7; decide
      refine one h hs (fun x => ?_)
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7]
    rw [ite_eq_right h7] at h
    by_cases h8 : c = '{'
    · rw [ite_eq_left h8] at h
      have hs : c ≠ '/' := by rintro rfl; revert h8; decide
      refine one h hs (fun x => ?_)
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_left h8]
    rw [ite_eq_right h8] at h
    by_cases h9 : (c = ')' || c = ']' || c = '}') = true
    · rw [ite_eq_left h9] at h
      have hs : c ≠ '/' := by rintro rfl; revert h9; decide
      refine one h hs (fun x => ?_)
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9]
    rw [ite_eq_right h9] at h
    by_cases h10 : (CssTok.nameChar c && !c.isDigit) = true
    · rw [ite_eq_left h10] at h
      have hs : c ≠ '/' := by rintro rfl; revert h10; decide
      obtain ⟨p, e1, e2, e3, e4⟩ := name_cont cs [c]
      generalize hn : CssTok.name [c] cs = w at h e1 e2 e3 e4
      obtain ⟨n, rest⟩ := w
      dsimp only at h e1 e2 e3 e4
      have hl : ∀ x, lex1 (c :: x) = nameTok (CssTok.name [c] x).1 (CssTok.name [c] x).2 := by
        intro x
        conv => lhs; unfold lex1; dsimp only
        rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_left h10]
      by_cases hp : ∃ rest', rest = '(' :: rest'
      · obtain ⟨rest', rfl⟩ := hp
        rw [nameTok_paren] at h
        have e5 : ∀ x, CssTok.name [c] (p ++ '(' :: x) = (n, '(' :: x) :=
          fun x => e4 _ (fun d hd => by cases hd; decide)
        by_cases hu : ((String.ofList n).toLower == "url" && !probe rest') = true
        · rw [ite_eq_left hu] at h
          cases h
          obtain ⟨u, h11, h12⟩ := url_cont rest' ['(', 'l', 'r', 'u'].reverse
          refine ⟨c :: (p ++ '(' :: u), by simp, ?_, fun ht r' hc => ?_⟩
          · rw [e1]; simp only [List.cons_append, List.append_assoc]; rw [← h11]
          · obtain ⟨h13, h14⟩ := h12 ht r'
            have hpr : probe (u ++ r') = probe rest' := by
              have hu : ')' ∈ u := mem_of_urlT (by simpa using (h12 ht []).2)
              rw [probe_app ⟨_, hu, by decide⟩ r' _, ← h11]
            rw [List.cons_append, List.append_assoc, List.cons_append, hl, e5]
            dsimp only
            rw [nameTok_paren, hpr, ite_eq_left hu, h13, h14]
        · rw [ite_eq_right hu] at h
          cases h
          refine ⟨c :: (p ++ ['(']), by simp, by rw [e1]; simp, fun _ r' hc => ?_⟩
          rw [List.cons_append, List.append_assoc, List.cons_append, List.nil_append, hl, e5]
          dsimp only
          rw [nameTok_paren, hc.2, ite_eq_right hu]
      · rw [nameTok_other n hp] at h
        cases h
        refine ⟨c :: p, by simp, by rw [e1]; rfl, fun _ r' hc => ?_⟩
        rw [List.cons_append, hl, e4 r' (hc.head _ (by decide) (by decide) e2)]
        refine nameTok_other n ?_
        rintro ⟨x, rfl⟩
        rcases hc.1 '(' rfl with h | h | h
        · cases r with
          | nil => cases h
          | cons d r => cases h; exact hp ⟨r, rfl⟩
        · cases h
        · cases h
    rw [ite_eq_right h10] at h
    by_cases h11 : (c.isDigit || decide (c = '.')) = true
    · rw [ite_eq_left h11] at h
      have hs : c ≠ '/' := by rintro rfl; revert h11; decide
      obtain ⟨p, e1, e2, e3, e4⟩ := name_cont cs [c]
      cases h
      refine ⟨c :: p, by simp, by rw [List.cons_append, ← e1], fun _ r' hc => ?_⟩
      rw [List.cons_append]
      unfold lex1
      dsimp only
      rw [ite_eq_right h1, ite_eq_right (by simp [hs]), ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_left h11,
        e4 r' (hc.head _ (by decide) (by decide) e2)]
    rw [ite_eq_right h11] at h
    cases h
    refine ⟨[c], by simp, rfl, fun _ r' hc => ?_⟩
    have h2' : ¬(decide (c = '/') && decide (r'.head? = some '*')) = true := by
      intro hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh h2
      rcases hc.1 '*' hh.2 with h | h | h
      · exact h2 ⟨hh.1, h⟩
      · cases h
      · cases h
    show lex1 (c :: r') = _
    unfold lex1
    dsimp only
    rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11]

/-! ## The tokens of a text -/

/-- The tokens of a text (`CssTok.tok`). -/
def tk (cs : List Char) : List CTok := CssTok.toks (cs.length + 1) cs

theorem tok_T (s : String) : CssTok.tok s = tk s.toList := by
  unfold CssTok.tok tk
  rw [String.length_toList]

theorem lex1_length {cs r : List Char} {ts : List CTok} {ok : Bool} (h : lex1 cs = some (ts, r, ok)) :
    r.length < cs.length := by
  obtain ⟨p, h1, h2, -⟩ := lex1_cont h
  have := List.length_pos_iff.mpr h1
  rw [h2, List.length_append]; omega

theorem toks_fuel : ∀ (n m : Nat) (cs : List Char), cs.length < n → cs.length < m →
    CssTok.toks n cs = CssTok.toks m cs
  | n + 1, m + 1, cs, h1, h2 => by
    rw [toks_lex, toks_lex]
    cases h : lex1 cs with
    | none => rfl
    | some x =>
      obtain ⟨ts, r, ok⟩ := x
      have := lex1_length h
      simp only [emit]
      rw [toks_fuel n m r (by omega) (by omega)]

theorem T_nil : tk [] = [] := rfl

theorem T_lex {cs r : List Char} {ts : List CTok} {ok : Bool} (h : lex1 cs = some (ts, r, ok)) :
    tk cs = ts ++ tk r := by
  have := lex1_length h
  unfold tk
  rw [toks_lex, h]
  simp only [emit]
  rw [toks_fuel _ (r.length + 1) r (by omega) (by omega)]

/-- Every comment, string and URL of a text is closed: the end of the text ends no token. -/
def cleanN : Nat → List Char → Bool
  | 0, _ => true
  | n + 1, cs => match lex1 cs with
    | none => true
    | some (_, r, ok) => ok && cleanN n r

/-- `cleanN` with enough fuel. -/
def clean (cs : List Char) : Bool := cleanN (cs.length + 1) cs

theorem cleanN_fuel : ∀ (n m : Nat) (cs : List Char), cs.length < n → cs.length < m → cleanN n cs = cleanN m cs
  | n + 1, m + 1, cs, h1, h2 => by
    unfold cleanN
    cases h : lex1 cs with
    | none => rfl
    | some x =>
      obtain ⟨ts, r, ok⟩ := x
      have := lex1_length h
      simp only
      rw [cleanN_fuel n m r (by omega) (by omega)]

theorem clean_lex {cs r : List Char} {ts : List CTok} {ok : Bool} (h : lex1 cs = some (ts, r, ok)) :
    clean cs = (ok && clean r) := by
  have := lex1_length h
  unfold clean
  rw [cleanN, h]
  simp only
  rw [cleanN_fuel _ (r.length + 1) r (by omega) (by omega)]

theorem isSome_ite {α : Type} {c : Prop} [Decidable c] {x y : Option α} (h1 : x.isSome = true)
    (h2 : y.isSome = true) : (if c then x else y).isSome = true := by split <;> assumption

theorem lex1_none {cs : List Char} (h : lex1 cs = none) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have : (lex1 (c :: cs)).isSome = true := by
      unfold lex1
      dsimp only
      iterate 9 refine isSome_ite rfl ?_
      refine isSome_ite ?_ (isSome_ite rfl rfl)
      unfold nameTok
      split
      · exact isSome_ite rfl rfl
      · rfl
    rw [h] at this; cases this

/-- Induction over the tokens of a text. -/
theorem lex_ind {P : List Char → Prop} (h0 : P [])
    (h1 : ∀ cs ts r ok, lex1 cs = some (ts, r, ok) → P r → P cs) (cs : List Char) : P cs := by
  match h : lex1 cs with
  | none => rw [lex1_none h]; exact h0
  | some (ts, r, ok) =>
    have := lex1_length h
    exact h1 cs ts r ok h (lex_ind h0 h1 r)
termination_by cs.length

/-! ## Joining texts -/

/-- A character that ends every complete token before it. -/
def Sep (c : Char) : Prop := c = ';' ∨ c = '!'

theorem probe_sep {c : Char} (hc : Sep c) (r y : List Char) : probe (r ++ c :: y) = probe r := by
  induction r with
  | nil => rcases hc with rfl | rfl <;> rfl
  | cons d r ih =>
    by_cases hd : d = ' '
    · subst hd; simpa [probe] using ih
    · simp [probe, hd]

theorem cont_sep {c : Char} (hc : Sep c) (r y : List Char) : Cont r (r ++ c :: y) := by
  refine ⟨fun d hd => ?_, probe_sep hc r y⟩
  cases r with
  | nil => cases hd; exact .inr hc
  | cons e r => exact .inl hd

theorem cont_sep' {c : Char} (hc : Sep c) (r y : List Char) : Cont (r ++ c :: y) r := by
  refine ⟨fun d hd => ?_, (probe_sep hc r y).symm⟩
  cases r with
  | nil => cases hd
  | cons e r => exact .inl hd

/-- The tokens of a text whose tokens are complete, before `;` or `!`. -/
theorem T_app {c : Char} (hc : Sep c) (y : List Char) (x : List Char) :
    clean x = true → tk (x ++ c :: y) = tk x ++ tk (c :: y) ∧ clean (x ++ c :: y) = clean (c :: y) := by
  induction x using lex_ind with
  | h0 => exact fun _ => ⟨rfl, rfl⟩
  | h1 cs ts r ok h ih =>
    intro hx
    rw [clean_lex h, Bool.and_eq_true] at hx
    obtain ⟨p, -, e, h2⟩ := lex1_cont h
    have h3 := h2 hx.1 _ (cont_sep hc r y)
    obtain ⟨h4, h5⟩ := ih hx.2
    rw [← List.append_assoc, ← e] at h3
    rw [T_lex h3, h4, T_lex h, clean_lex h3, h5, List.append_assoc]
    exact ⟨rfl, by simp⟩

theorem lex1_semi (y : List Char) : lex1 (';' :: y) = some ([.semicolon], y, true) := rfl

/-! ## Cutting a declaration list -/

/-- The closing characters of the open blocks after a token (CSS Syntax §5.4.8). -/
def stStep (st : List Char) : List CTok → List Char
  | [.opn _ c] => c :: st
  | [.cls c] => match st with
    | c' :: st' => if c = c' then st' else st
    | [] => []
  | _ => st

/-- Prepends a text to the first one. -/
def pre (p : List Char) : List (List Char) → List (List Char)
  | x :: xs => (p ++ x) :: xs
  | [] => [p]

/-- The source texts of a declaration list between the semicolons that are outside every block, string, URL
    and comment. -/
def cutN : Nat → List Char → List Char → List (List Char)
  | 0, _, cs => [cs]
  | n + 1, st, cs => match lex1 cs with
    | none => [[]]
    | some (ts, r, _) =>
      if ts = [.semicolon] ∧ st = [] then [] :: cutN n [] r
      else pre (cs.take (cs.length - r.length)) (cutN n (stStep st ts) r)

/-- `cutN` of a whole declaration list. -/
def cut (cs : List Char) : List (List Char) := cutN (cs.length + 1) [] cs

/-- Whether the blocks that a declaration list opens are closed at its end. -/
def closes : List Char → List CTok → Bool
  | st, [] => st.isEmpty
  | st, t :: ts => if t = .semicolon ∧ st = [] then closes [] ts else closes (stStep st [t]) ts

/-- `splitTop` with the first token of a segment outside of the accumulator. -/
def preT (p : List CTok) : List (List CTok) → List (List CTok)
  | x :: xs => (p ++ x) :: xs
  | [] => [p]

theorem splitTop_acc : ∀ (ts : List CTok) (st : List Char) (cur : List CTok),
    splitTop st cur ts = preT cur (splitTop st [] ts)
  | [], st, cur => by simp [splitTop, preT]
  | t :: ts, st, cur => by
    have h := fun st cur => splitTop_acc ts st cur
    have hp : ∀ st, preT (cur ++ [t]) (splitTop st [] ts) = preT cur (preT [t] (splitTop st [] ts)) := by
      intro st; cases splitTop st [] ts <;> simp [preT]
    cases t with
    | semicolon =>
      cases st with
      | nil => simp [splitTop, preT]
      | cons c st => simp only [splitTop, List.nil_append]; rw [h _ (cur ++ _), h _ [_], hp]
    | cls c =>
      cases st with
      | nil => simp only [splitTop, List.nil_append]; rw [h _ (cur ++ _), h _ [_], hp]
      | cons d st =>
        by_cases hd : c = d
        · subst hd; simp only [splitTop, List.nil_append, ite_true]; rw [h _ (cur ++ _), h _ [_], hp]
        · simp only [splitTop, List.nil_append, hd, ite_false]; rw [h _ (cur ++ _), h _ [_], hp]
    | _ => cases st <;> simp only [splitTop, List.nil_append] <;> rw [h _ (cur ++ _), h _ [_], hp]

theorem splitTop_cons (t : CTok) (ts : List CTok) (st : List Char) (h : ¬(t = .semicolon ∧ st = [])) :
    splitTop st [] (t :: ts) = preT [t] (splitTop (stStep st [t]) [] ts) := by
  cases t <;> cases st <;> simp only [splitTop, List.nil_append, stStep] <;>
    first
      | exact splitTop_acc _ _ _
      | (split <;> exact splitTop_acc _ _ _)
      | exact absurd ⟨rfl, rfl⟩ h

theorem runSt_cons (t : CTok) (ts : List CTok) (st : List Char) (h : ¬(t = .semicolon ∧ st = [])) :
    runSt st (t :: ts) = runSt (stStep st [t]) ts := by
  cases t <;> cases st <;> simp only [runSt, stStep] <;>
    first
      | rfl
      | (split <;> rfl)
      | exact absurd ⟨rfl, rfl⟩ h

theorem lex1_tokens {cs r : List Char} {ts : List CTok} {ok : Bool} (h : lex1 cs = some (ts, r, ok)) :
    ts = [] ∨ ∃ t, ts = [t] := by
  cases cs with
  | nil => cases h
  | cons c cs =>
    have key : ∀ x ∈ lex1 (c :: cs), x.1 = [] ∨ ∃ t, x.1 = [t] := by
      have hi : ∀ {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : Option α}, (∀ a ∈ x, P a) →
          (∀ a ∈ y, P a) → ∀ a ∈ (if c then x else y), P a := by
        intro α P c _ x y h1 h2; split <;> assumption
      have ho : ∀ (t : CTok) (r : List Char) (o : Bool), ∀ x ∈ some ([t], r, o), x.1 = [] ∨ ∃ t, x.1 = [t] := by
        rintro t r o x h; cases h; exact .inr ⟨t, rfl⟩
      unfold lex1
      dsimp only
      refine hi (ho _ _ _) (hi ?_ ?_)
      · rintro x h; cases h; exact .inl rfl
      iterate 7 refine hi (ho _ _ _) ?_
      refine hi ?_ (hi (ho _ _ _) (ho _ _ _))
      unfold nameTok
      split
      · exact hi (ho _ _ _) (ho _ _ _)
      · exact ho _ _ _
    exact key _ h

theorem semi_text {cs r : List Char} {ok : Bool} (h : lex1 cs = some ([.semicolon], r, ok)) : cs = ';' :: r := by
  cases cs with
  | nil => cases h
  | cons c cs =>
    have hi : ∀ {c : Prop} [Decidable c] {x y : Option (List CTok × List Char × Bool)} {P : Prop},
        (x = some ([.semicolon], r, ok) → P) → (y = some ([.semicolon], r, ok) → P) →
        (if c then x else y) = some ([.semicolon], r, ok) → P := by
      intro c _ x y P h1 h2; split <;> assumption
    revert h
    unfold lex1
    dsimp only
    refine hi (fun h => by cases h) (hi (fun h => by cases h) (hi (fun h => by cases h) (hi (fun h => by cases h) ?_)))
    by_cases hc : c = ';'
    · subst hc; intro h; cases h; rfl
    · rw [ite_eq_right hc]
      iterate 4 refine hi (fun h => by cases h) ?_
      refine hi (fun h => ?_) (hi (fun h => by cases h) (fun h => by cases h))
      exfalso
      revert h
      unfold nameTok
      split
      · exact hi (fun h => by cases h) (fun h => by cases h)
      · exact fun h => by cases h

theorem clean_semi (y : List Char) : clean (';' :: y) = clean y := by rw [clean_lex (lex1_semi y)]; rfl

/-- **What `cut` gives** (sec-styledeclarations step 3): the tokens of the pieces are the segments that CSS
    Syntax gives the declaration list, each token of a piece is complete, each piece closes its blocks, and the
    pieces with the semicolons are the text. -/
theorem cutN_spec : ∀ (n : Nat) (st : List Char) (cs : List Char), cs.length < n → clean cs = true →
    closes st (tk cs) = true →
    ∃ x xs, cutN n st cs = x :: xs ∧ tk x :: xs.map tk = splitTop st [] (tk cs) ∧ clean x = true ∧
      runSt st (tk x) = some [] ∧ (∀ y ∈ xs, clean y = true ∧ runSt [] (tk y) = some []) ∧
      ((xs = [] ∧ cs = x) ∨ ∃ b, cs = x ++ ';' :: b)
  | n + 1, st, cs, hn, hc, hb => by
    unfold cutN
    match h : lex1 cs with
    | none =>
      have := lex1_none h
      subst this
      have hs : st = [] := by simpa [T_nil, closes] using hb
      subst hs
      exact ⟨[], [], rfl, rfl, rfl, rfl, by simp, .inl ⟨rfl, rfl⟩⟩
    | some (ts, r, ok) =>
      have hl := lex1_length h
      rw [clean_lex h, Bool.and_eq_true] at hc
      obtain ⟨p, hp, e, h2⟩ := lex1_cont h
      have hT := T_lex h
      have htake : cs.take (cs.length - r.length) = p := by
        rw [e, List.length_append, Nat.add_sub_cancel]; simp
      simp only
      split
      · rename_i hs
        obtain ⟨rfl, rfl⟩ := hs
        have hcs := semi_text h
        rw [hT] at hb ⊢
        simp only [List.cons_append, List.nil_append, closes, and_self, ite_true] at hb
        obtain ⟨x, xs, h3, h4, h5, h6, h7, h8⟩ := cutN_spec n [] r (by omega) hc.2 hb
        refine ⟨[], cutN n [] r, rfl, ?_, rfl, rfl, ?_, .inr ⟨r, hcs⟩⟩
        · rw [h3, List.map_cons, h4]; rfl
        · rw [h3]
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨h5, h6⟩
          · exact h7 y hy
      · rename_i hs
        have hstep : closes (stStep st ts) (tk r) = true := by
          rcases lex1_tokens h with rfl | ⟨t, rfl⟩
          · rw [hT] at hb; exact hb
          · rw [hT] at hb
            simp only [List.cons_append, List.nil_append, closes] at hb
            rw [ite_eq_right (fun hh => hs ⟨by rw [hh.1], hh.2⟩)] at hb
            exact hb
        obtain ⟨x, xs, h3, h4, h5, h6, h7, h8⟩ := cutN_spec n (stStep st ts) r (by omega) hc.2 hstep
        have hcont : Cont r x := by
          rcases h8 with ⟨-, rfl⟩ | ⟨b, rfl⟩
          · exact ⟨fun c hc => .inl hc, rfl⟩
          · exact cont_sep' (.inl rfl) x b
        have hlex := h2 hc.1 x hcont
        rw [h3, htake]
        refine ⟨p ++ x, xs, rfl, ?_, ?_, ?_, h7, ?_⟩
        · rw [T_lex hlex, hT]
          rcases lex1_tokens h with rfl | ⟨t, rfl⟩
          · exact h4
          · rw [List.cons_append, List.nil_append, List.cons_append, List.nil_append, splitTop_cons _ _ _
              (fun hh => hs ⟨by rw [hh.1], hh.2⟩), ← h4]
            rfl
        · rw [clean_lex hlex, h5]; rfl
        · rw [T_lex hlex]
          rcases lex1_tokens h with rfl | ⟨t, rfl⟩
          · exact h6
          · rw [List.cons_append, List.nil_append, runSt_cons _ _ _ (fun hh => hs ⟨by rw [hh.1], hh.2⟩)]
            exact h6
        · rcases h8 with ⟨h8, rfl⟩ | ⟨b, rfl⟩
          · exact .inl ⟨h8, e⟩
          · exact .inr ⟨b, by rw [e, List.append_assoc]⟩

/-! ## The text of the attribute -/

/-- The source texts of the declarations of the base whose property is not in `reserved`
    (sec-styledeclarations step 3.b). -/
def kept (base : List Char) (reserved : List String) : List (List Char) :=
  (cut base).filter fun x => match declOf (tk x) with
    | some d => !reserved.contains d.1
    | none => false

/-- The text of the declaration of a directive (sec-styledeclarations steps 4 and 5). -/
def dirText (d : String × String × Bool) : List Char :=
  d.1.toList ++ ':' :: d.2.1.toList ++ (if d.2.2 then "!important".toList else [])

/-- The declarations of the directives, those without `important` first. -/
def dirsOut (ds : List (String × Option String × Bool)) : List (String × String × Bool) :=
  dirDecls ds false ++ dirDecls ds true

/-- Texts, each with a semicolon. -/
def semis (xs : List (List Char)) : List Char := xs.flatMap (· ++ [';'])

/-- **The text of the `style` attribute** of an element with `style:` directives, or none (style.server);
    `base` is the String of the `style` attribute, `ds` the directives with their CSS names. -/
def styleText (base : Option String) (ds : List (String × Option String × Bool)) : Option String :=
  match kept (base.getD "").toList (ds.map (·.1)) ++ (dirsOut ds).map dirText with
  | [] => none
  | xs => some (String.ofList (semis xs))

/-- A base that the requirement is about: a declaration list whose comments, strings, URLs and blocks are
    closed. What another one gives is implementation-defined (Annex E). -/
def BaseOK (base : Option String) : Prop :=
  ∀ s, base = some s → clean s.toList = true ∧ closes [] (tk s.toList) = true

/-- A name that is an identifier of CSS. -/
def NameOK (n : String) : Prop :=
  ∃ c cs, n.toList = c :: cs ∧ (CssTok.nameChar c && !c.isDigit) = true ∧ ∀ d ∈ cs, CssTok.nameChar d = true

/-- The value of a directive contains no declaration-list syntax (sec-style-directive-invalid): its comments,
    strings, URLs and blocks are closed, it has no semicolon outside them, and it does not end with
    `!important`. -/
def ValueOK (v : String) : Prop :=
  clean v.toList = true ∧ runSt [] (tk v.toList) = some [] ∧ (valuePrio (tk v.toList)).2 = false

/-- The value that CSS reads in the text of a value: without the white space around it and without comments. -/
def valueText (v : String) : String := String.join ((trimWs (tk v.toList)).map CTok.text)

/-- A directive with the value as CSS reads it. -/
def readDir (d : String × Option String × Bool) : String × Option String × Bool := (d.1, d.2.1.map valueText, d.2.2)

/-! ## What CSS reads in it -/

theorem lex1_name {c : Char} (h : (CssTok.nameChar c && !c.isDigit) = true) (x : List Char) :
    lex1 (c :: x) = nameTok (CssTok.name [c] x).1 (CssTok.name [c] x).2 := by
  have ne : ∀ d, (CssTok.nameChar d && !d.isDigit) = false → c ≠ d := by
    rintro d hd rfl; rw [h] at hd; cases hd
  have h1 : ¬isW c = true := by
    simp [isW, ne ' ' (by decide), ne '\t' (by decide), ne '\n' (by decide), ne '\r' (by decide), ne '\x0c' (by decide)]
  unfold lex1
  dsimp only
  rw [ite_eq_right h1, ite_eq_right (by simp [ne '/' (by decide)]),
    ite_eq_right (by simp [ne '"' (by decide), ne '\'' (by decide)]), ite_eq_right (ne _ (by decide)),
    ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
    ite_eq_right (ne _ (by decide)),
    ite_eq_right (by simp [ne ')' (by decide), ne ']' (by decide), ne '}' (by decide)]), ite_eq_left h]

theorem name_all : ∀ (cs acc r : List Char), (∀ d ∈ cs, CssTok.nameChar d = true) → NoName r →
    CssTok.name acc (cs ++ r) = (acc.reverse ++ cs, r)
  | [], acc, r, _, hr => by rw [List.nil_append, name_stop hr, List.append_nil]
  | c :: cs, acc, r, h, hr => by
    have hc := h c List.mem_cons_self
    rw [List.cons_append, CssTok.name, ite_eq_left hc, name_all cs _ r (fun d hd => h d (List.mem_cons_of_mem _ hd)) hr]
    simp

/-- An identifier before a text that does not start with a character of a name or `(` is one token. -/
theorem lex1_ident {n : String} (hn : NameOK n) {r : List Char} (hr : NoName r) (hp : ¬∃ r', r = '(' :: r') :
    lex1 (n.toList ++ r) = some ([.ident n], r, true) := by
  obtain ⟨c, cs, e, h1, h2⟩ := hn
  rw [e, List.cons_append, lex1_name h1, name_all cs [c] r h2 hr]
  dsimp only
  rw [nameTok_other _ hp]
  have : ([c].reverse ++ cs) = n.toList := by rw [e]; rfl
  rw [this, String.ofList_toList]

theorem T_important : tk "!important".toList = [.delim '!', .ident "important"] := by decide

/-- The tokens of the text of a declaration of a directive. -/
theorem T_dirText {d : String × String × Bool} (hn : NameOK d.1) (hv : ValueOK d.2.1) :
    tk (dirText d) = .ident d.1 :: .colon :: (tk d.2.1.toList ++
        (if d.2.2 then [.delim '!', .ident "important"] else [])) ∧ clean (dirText d) = true := by
  obtain ⟨n, v, i⟩ := d
  obtain ⟨hv, -⟩ := hv
  dsimp only at hn hv
  have h1 : lex1 (dirText (n, v, i)) = some ([.ident n], ':' :: (v.toList ++ (if i then "!important".toList else [])), true) := by
    unfold dirText
    dsimp only
    rw [List.append_assoc]
    exact lex1_ident hn (fun c h => by cases h; decide) (by rintro ⟨x, h⟩; cases h)
  have h2 : ∀ x, lex1 (':' :: x) = some ([.colon], x, true) := fun _ => rfl
  rw [T_lex h1, List.cons_append, List.nil_append, T_lex (h2 _), clean_lex h1, clean_lex (h2 _)]
  cases i with
  | false => simp [hv]
  | true =>
    have := T_app (c := '!') (.inr rfl) "important".toList v.toList hv
    simp only [ite_true]
    show _ :: _ :: tk (v.toList ++ '!' :: "important".toList) = _ ∧ (true && (true && clean (v.toList ++ '!' :: "important".toList))) = true
    rw [this.1, this.2]
    exact ⟨by rw [show tk ('!' :: "important".toList) = _ from T_important], by decide⟩

theorem dropWhile_idem {α : Type} (p : α → Bool) (l : List α) : (l.dropWhile p).dropWhile p = l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a = true
    · rw [List.dropWhile_cons_of_pos h, ih]
    · rw [List.dropWhile_cons_of_neg h, List.dropWhile_cons_of_neg h]

theorem dropWhile_app {α : Type} (p : α → Bool) {b : α} (hb : p b = false) (l r : List α) :
    (l ++ b :: r).dropWhile p = l.dropWhile p ++ b :: r := by
  induction l with
  | nil => simp [hb]
  | cons a l ih =>
    by_cases h : p a = true
    · rw [List.cons_append, List.dropWhile_cons_of_pos h, List.dropWhile_cons_of_pos h, ih]
    · rw [List.cons_append, List.dropWhile_cons_of_neg h, List.dropWhile_cons_of_neg h]; rfl

theorem isImportant_self : isImportant "important" = true := by
  unfold isImportant
  rw [beq_iff_eq]
  apply String.toList_inj.mp
  have : "important".toLower.toList = "important".toList.map Char.toLower := String.toList_map
  rw [this]; decide

/-- A trailing `!important` is the priority and not a part of the value. -/
theorem valuePrio_important (vs : List CTok) :
    valuePrio (vs ++ [.delim '!', .ident "important"]) = (trimWs vs, true) := by
  have h1 : trimWs (vs ++ [.delim '!', .ident "important"]) =
      vs.dropWhile (· == .ws) ++ [.delim '!', .ident "important"] := by
    unfold trimWs
    rw [dropWhile_app _ (by decide)]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [List.dropWhile_cons_of_neg (by decide)]
    simp
  unfold valuePrio
  rw [h1]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [List.dropWhile_cons_of_neg (by decide)]
  show (if isImportant "important" = true then
    (trimWs (vs.dropWhile (fun x => x == CTok.ws)).reverse.reverse, true) else _) = _
  rw [ite_eq_left isImportant_self, List.reverse_reverse]
  unfold trimWs
  rw [dropWhile_idem]

theorem valuePrio_normal {vs : List CTok} (h : (valuePrio vs).2 = false) : valuePrio vs = (trimWs vs, false) := by
  unfold valuePrio at h ⊢
  split
  · rename_i e
    simp only [e] at h
    split
    · rename_i e2
      simp only [e2] at h
      split
      · rename_i e3; rw [ite_eq_left e3] at h; cases h
      · rfl
    · rfl
  · rfl

/-- The declaration that CSS reads in the text of the declaration of a directive. -/
theorem declOf_dirText {d : String × String × Bool} (hn : NameOK d.1) (hv : ValueOK d.2.1) :
    declOf (tk (dirText d)) = some (cssName d.1, valueText d.2.1, d.2.2) := by
  rw [(T_dirText hn hv).1]
  obtain ⟨n, v, i⟩ := d
  unfold declOf
  rw [List.dropWhile_cons_of_neg (by simp)]
  dsimp only
  rw [List.dropWhile_cons_of_neg (by simp)]
  dsimp only
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.append_nil]
    rw [valuePrio_normal hv.2.2]; rfl
  | true =>
    simp only [ite_true]
    rw [valuePrio_important]; rfl

theorem runSt_app : ∀ (A B : List CTok) (st : List Char) , runSt st A = some [] →
    runSt st (A ++ B) = runSt [] B
  | [], B, st, h => by simp only [runSt, Option.some.injEq] at h; subst h; rfl
  | t :: A, B, st, h => by
    by_cases hs : t = .semicolon ∧ st = []
    · obtain ⟨rfl, rfl⟩ := hs; simp [runSt] at h
    · rw [runSt_cons _ _ _ hs] at h
      rw [List.cons_append, runSt_cons _ _ _ hs]
      exact runSt_app A B _ h

theorem run_dirText {d : String × String × Bool} (hn : NameOK d.1) (hv : ValueOK d.2.1) :
    runSt [] (tk (dirText d)) = some [] := by
  rw [(T_dirText hn hv).1]
  show runSt [] (tk d.2.1.toList ++ _) = _
  rw [runSt_app _ _ _ hv.2.1]
  split <;> rfl

/-- The segments of texts with semicolons: each text is a declaration of its own. -/
theorem declsOf_semis : ∀ (xs : List (List Char)), (∀ x ∈ xs, clean x = true ∧ runSt [] (tk x) = some []) →
    declsOf (tk (semis xs)) = xs.filterMap (fun x => declOf (tk x))
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have e : semis (x :: xs) = x ++ ';' :: semis xs := by simp [semis]
    have ih := declsOf_semis xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold declsOf at ih ⊢
    rw [e, (T_app (.inl rfl) _ _ hx.1).1, T_lex (lex1_semi _), List.cons_append, List.nil_append,
      splitTop_semicolon _ _ _ _ hx.2, List.nil_append, List.filterMap_cons, List.filterMap_cons, ih]

theorem filterMap_ext {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_ext (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem dirsOut_read (ds : List (String × Option String × Bool)) :
    dirsOut (ds.map readDir) = (dirsOut ds).map (fun d => (d.1, valueText d.2.1, d.2.2)) := by
  have h : ∀ imp, dirDecls (ds.map readDir) imp = (dirDecls ds imp).map (fun d => (d.1, valueText d.2.1, d.2.2)) := by
    intro imp
    unfold dirDecls
    rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext ⟨n, v, i⟩
    cases i <;> cases imp <;> cases v <;> rfl
  unfold dirsOut
  rw [h, h, List.map_append]

theorem mem_dirsOut {ds : List (String × Option String × Bool)} {d : String × String × Bool} (h : d ∈ dirsOut ds) :
    (d.1, some d.2.1, d.2.2) ∈ ds := by
  unfold dirsOut at h
  rcases List.mem_append.mp h with h | h <;>
    · obtain ⟨h1, h2⟩ := SvelteRender.Pkg14ElementDirectives04.mem_dirDecls.mp h
      rw [h2]; exact h1

/-- The declarations of the kept pieces are those of the base whose property no directive names. -/
theorem kept_decls {base : Option String} (hb : BaseOK base) (reserved : List String) (css : Css)
    (hcss : css.tok = CssTok.tok) :
    (kept (base.getD "").toList reserved).filterMap (fun x => declOf (tk x)) =
        (baseDecls css base).filter (fun d => !reserved.contains d.1) ∧
      ∀ x ∈ kept (base.getD "").toList reserved, clean x = true ∧ runSt [] (tk x) = some [] := by
  have hb' : clean (base.getD "").toList = true ∧ closes [] (tk (base.getD "").toList) = true := by
    cases base with
    | none => exact ⟨rfl, rfl⟩
    | some s => exact hb s rfl
  obtain ⟨x, xs, h1, h2, h3, h4, h5, -⟩ := cutN_spec _ [] _ (Nat.lt_succ_self _) hb'.1 hb'.2
  have hd : baseDecls css base = (cut (base.getD "").toList).filterMap (fun x => declOf (tk x)) := by
    have : (cut (base.getD "").toList).filterMap (fun x => declOf (tk x)) = declsOf (tk (base.getD "").toList) := by
      unfold cut declsOf
      rw [h1, ← h2, ← List.map_cons, List.filterMap_map]; rfl
    rw [this]
    unfold baseDecls
    rw [hcss]
    cases base with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rename_i e; subst e; rfl
      · rw [tok_T]; rfl
  constructor
  · rw [hd]
    unfold kept
    rw [List.filterMap_filter]
    generalize cut (base.getD "").toList = L
    induction L with
    | nil => rfl
    | cons y L ih =>
      rw [List.filterMap_cons, List.filterMap_cons]
      cases hy : declOf (tk y) with
      | none => simpa using ih
      | some d =>
        dsimp only
        by_cases hr : d.1 ∈ reserved
        · rw [List.filter_cons_of_neg (by simpa using hr)]
          simpa [hr] using ih
        · rw [List.filter_cons_of_pos (by simpa using hr), ← ih]
          simp [hr]
  · intro y hy
    have hy := (List.mem_filter.mp hy).1
    unfold cut at hy
    rw [h1] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h3, h4⟩
    · exact h5 y hy

/-- **style.server, for the String of the attribute**: for a well-formed base and directives whose names are
    identifiers and whose values contain no declaration-list syntax, the attribute is omitted exactly when
    StyleDeclarations(base, directives) is empty, and otherwise its value, parsed as a CSS declaration
    list, gives exactly StyleDeclarations(base, directives), in order and with the priorities; the value of
    a directive as CSS reads it. -/
theorem style_text (css : Css) (hcss : css.tok = CssTok.tok) {base : Option String} (hb : BaseOK base)
    {ds : List (String × Option String × Bool)} (hn : ∀ d ∈ ds, NameOK d.1 ∧ cssName d.1 = d.1)
    (hv : ∀ d ∈ ds, ∀ v, d.2.1 = some v → ValueOK v) :
    (styleText base ds = none ↔ declarations css base (ds.map readDir) = []) ∧
      ∀ s, styleText base ds = some s → declsOf (css.tok s) = declarations css base (ds.map readDir) := by
  obtain ⟨h1, h2⟩ := kept_decls hb (ds.map (·.1)) css hcss
  have hd : declarations css base (ds.map readDir) =
      (kept (base.getD "").toList (ds.map (·.1)) ++ (dirsOut ds).map dirText).filterMap (fun x => declOf (tk x)) := by
    rw [List.filterMap_append, h1, List.filterMap_map]
    have hr : (ds.map readDir).map (·.1) = ds.map (·.1) := by rw [List.map_map]; rfl
    have hs : (dirsOut ds).filterMap ((fun x => declOf (tk x)) ∘ dirText) = dirsOut (ds.map readDir) := by
      rw [dirsOut_read, ← List.filterMap_eq_map]
      apply filterMap_ext
      intro d hd
      have hm := mem_dirsOut hd
      have hnd := hn _ hm
      show declOf (tk (dirText d)) = _
      rw [declOf_dirText hnd.1 (hv _ hm _ rfl), hnd.2]; rfl
    unfold declarations
    rw [hr, hs, List.append_assoc]; rfl
  have hall : ∀ x ∈ kept (base.getD "").toList (ds.map (·.1)) ++ (dirsOut ds).map dirText,
      clean x = true ∧ runSt [] (tk x) = some [] := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have hm := mem_dirsOut hd
      exact ⟨(T_dirText (hn _ hm).1 (hv _ hm _ rfl)).2, run_dirText (hn _ hm).1 (hv _ hm _ rfl)⟩
  have hsome : ∀ x ∈ kept (base.getD "").toList (ds.map (·.1)) ++ (dirsOut ds).map dirText,
      (declOf (tk x)).isSome = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := (List.mem_filter.mp hx).2
      cases h : declOf (tk x) with
      | none => rw [h] at this; cases this
      | some _ => rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have hm := mem_dirsOut hd
      rw [declOf_dirText (hn _ hm).1 (hv _ hm _ rfl)]; rfl
  rw [hd]
  unfold styleText
  generalize kept (base.getD "").toList (ds.map (·.1)) ++ (dirsOut ds).map dirText = L at hall hsome
  cases L with
  | nil => exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun s h => (by cases h)⟩
  | cons x L =>
    refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun s h => ?_⟩
    · have := hsome x List.mem_cons_self
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp this
      rw [List.filterMap_cons, hd] at h; cases h
    · cases h
      rw [hcss, tok_T, String.toList_ofList, declsOf_semis _ hall]

/-! ## The names -/

theorem lower_cases (c : Char) : c.toLower = c ∨ (97 ≤ c.toLower.toNat ∧ c.toLower.toNat ≤ 122) := by
  have h := toLower_toNat c
  split at h
  · right; omega
  · left; exact Char.toNat_inj.mp h

theorem lower_name {c : Char} (h : CssTok.nameChar c = true) : CssTok.nameChar c.toLower = true := by
  rcases lower_cases c with e | ⟨h1, h2⟩
  · rw [e]; exact h
  · have : c.toLower.isLower = true := by
      simp only [Char.isLower, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UInt32.le_iff_toNat_le.mpr h1, UInt32.le_iff_toNat_le.mpr h2⟩
    simp [CssTok.nameChar, Char.isAlphanum, Char.isAlpha, this]

theorem lower_digit {c : Char} (h : c.isDigit = false) : c.toLower.isDigit = false := by
  rcases lower_cases c with e | ⟨h1, h2⟩
  · rw [e]; exact h
  · rw [Bool.eq_false_iff]
    intro hd
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have : c.toLower.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp hd.2
    omega

/-- The CSS name of an identifier is an identifier, and its own CSS name. -/
theorem cssName_ok {n : String} (h : NameOK n) : NameOK (cssName n) ∧ cssName (cssName n) = cssName n := by
  obtain ⟨c, cs, e, h1, h2⟩ := h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hws : ∀ l : List Char, (∀ d ∈ l, CssTok.nameChar d = true) → NoWs l := by
    intro l hl d hd
    have := hl d hd
    cases hw : isAsciiWs d with
    | false => rfl
    | true =>
      simp only [isAsciiWs, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact absurd this (by decide)
  have hall : ∀ d ∈ n.toList, CssTok.nameChar d = true := by
    rw [e]; intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1.1
    · exact h2 d hd
  have hl : n.toLower.toList = n.toList.map Char.toLower := String.toList_map
  rw [cssName_eq (hws _ hall)]
  split
  · rename_i hs
    exact ⟨⟨c, cs, e, by simp [h1.1, h1.2], h2⟩, by rw [cssName_eq (hws _ hall), ite_eq_left hs]⟩
  · rename_i hs
    have hall' : ∀ d ∈ n.toLower.toList, CssTok.nameChar d = true := by
      rw [hl]; intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact lower_name (hall x hx)
    have ho := cssName_ordinary (hws _ hall) (by simpa using hs)
    rw [cssName_eq (hws _ hall), ite_eq_right hs] at ho
    refine ⟨⟨c.toLower, cs.map Char.toLower, by rw [hl, e]; rfl, by simp [lower_name h1.1, lower_digit h1.2],
      fun d hd => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact lower_name (h2 x hx)
    · rw [cssName_eq (hws _ hall'), ite_eq_right (by simp [ho])]
      apply String.toList_inj.mp
      have : n.toLower.toLower.toList = n.toLower.toList.map Char.toLower := String.toList_map
      rw [this, hl, List.map_map]
      apply List.map_congr_left
      intro d _
      exact toLower_idem d

end SvelteSSR.Pkg14ElementDirectives10
