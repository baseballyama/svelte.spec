/-
  Annex D.7 (SvelteSSR), work package 00-front-28: reading the HTML text of nodes back (conformance.profile.hydration).

  `Reads anc pt A F`: in every state with the open elements `anc` the parser makes the nodes `F` of the HTML text of the nodes `A`, and
  goes on after them as before them. `A` is what the server writes, with the markup of `{@html}` tags; `F` has the nodes of this markup.
  `pt` says whether there may be a text before, to which the parser would add a text at the start.

  The lemmas say it for a text, a comment, each kind of element, a list, and the markup between two comments.
-/
import SvelteSSR.Pkg00Front28End

namespace SvelteSSR.Pkg00Front28

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The tokenizer -/

theorem go_append (p : PS) (a b : Str) : go p (a ++ b) = go (go p a) b := by simp [go, List.foldl_append]

/-- The token starts no element. -/
def notStart : Token → Bool
  | .startTag .. => false
  | _ => true

/-- The tokenizer takes only steps of `step`: the text has none of the characters for which `unusual` says what the standard does. -/
def quiet : St → Str → Bool
  | _, [] => true
  | st, c :: s => !leaves st c && quiet (step st c).1 s

theorem quiet_cons {st st' : St} {c : Char} {s : Str} {o : List Token} (h : step st c = (st', o)) (hl : leaves st c = false) (hs : quiet st' s = true) :
    quiet st (c :: s) = true := by simp only [quiet, hl, h, hs]; rfl

theorem quiet_app : ∀ {a b : Str} {st st' : St} {o : List Token}, steps st a = (st', o) → quiet st a = true → quiet st' b = true → quiet st (a ++ b) = true
  | [], _, _, _, _, h, _, hb => by cases h; exact hb
  | c :: a, b, st, st', o, h, ha, hb => by
    rw [steps_cons] at h
    simp only [quiet, Bool.and_eq_true, List.cons_append] at ha ⊢
    exact ⟨ha.1, quiet_app (o := (steps (step st c).1 a).2) (by rw [← (Prod.mk.inj h).1]) ha.2 hb⟩

/-- Without start tags the tokenizer does not depend on the tree. -/
theorem go_steps : ∀ (s : Str) (st st' : St) (ts : List Token) (b : TB), steps st s = (st', ts) → quiet st s = true → ts.all notStart = true →
    go ⟨.st st, b⟩ s = ⟨.st st', ts.foldl feedT b⟩
  | [], st, st', ts, b, h, _, _ => by cases h; rfl
  | c :: s, st, st', ts, b, h, hq, ht => by
    rw [steps_cons] at h
    cases h
    rw [List.all_append, Bool.and_eq_true] at ht
    simp only [quiet, Bool.and_eq_true, Bool.not_eq_true'] at hq
    have hp : pstep ⟨.st st, b⟩ c = ⟨.st (step st c).1, (step st c).2.foldl feedT b⟩ := by
      simp only [pstep, lex, hq.1, Bool.false_eq_true, ite_false, PS.after]
      have : ∀ n as sc, (step st c).2.getLast? ≠ some (.startTag n as sc) := fun n as sc e => by
        have := List.all_eq_true.mp ht.1 _ (List.mem_of_getLast? e)
        cases this
      split
      · rename_i n as sc e; exact absurd e (this n as sc)
      · rfl
    show go (pstep _ c) s = _
    rw [hp, go_steps s _ _ _ _ rfl hq.2 ht.2, List.foldl_append]

theorem quiet_refs (r : Ret) : quiet (.charRef [] r) ['a', 'm', 'p', ';'] = true ∧ quiet (.charRef [] r) ['l', 't', ';'] = true ∧
    quiet (.charRef [] r) ['g', 't', ';'] = true ∧ quiet (.charRef [] r) ['q', 'u', 'o', 't', ';'] = true ∧
    quiet (.charRef [] r) ['#', '1', '3', ';'] = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Escaped text has only references of `refs`. -/
theorem quiet_text : ∀ d : Str, quiet .data (escText d) = true
  | [] => rfl
  | c :: d => by
    have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
    rw [this]
    refine quiet_app (steps_data_escTextC c) ?_ (quiet_text d)
    unfold escTextC
    split
    · exact quiet_cons (st' := .charRef [] .data) (o := []) rfl rfl (quiet_refs _).1
    · split
      · exact quiet_cons (st' := .charRef [] .data) (o := []) rfl rfl (quiet_refs _).2.1
      · split
        · exact quiet_cons (st' := .charRef [] .data) (o := []) rfl rfl (quiet_refs _).2.2.2.2
        · rfl

theorem quiet_value : ∀ (v : Str) (t : TagB), noNul v = true → quiet (.attrValue .dq t) (escAttr v) = true
  | [], _, _ => rfl
  | c :: v, t, h => by
    simp [noNul] at h
    have h1 : c ≠ '\x00' := fun e => h.1 (e ▸ rfl)
    have : escAttr (c :: v) = escAttrC c ++ escAttr v := by simp [escAttr]
    rw [this]
    refine quiet_app (steps_dq_escAttrC t c h1) ?_ (quiet_value v _ (by simp [noNul]; exact h.2))
    unfold escAttrC
    split
    · exact quiet_cons (step_dq_amp t) rfl (quiet_refs _).1
    · split
      · exact quiet_cons (step_dq_amp t) rfl (quiet_refs _).2.2.2.1
      · split
        · exact quiet_cons (step_dq_amp t) rfl (quiet_refs _).2.1
        · split
          · exact quiet_cons (step_dq_amp t) rfl (quiet_refs _).2.2.2.2
          · rfl

/-- A state in which no character leaves `step`. -/
def still : St → Bool
  | .tagName _ | .attrName _ | .comment _ | .commentStart _ => true
  | _ => false

theorem quiet_still {st st' : St} {o : List Token} : ∀ {s : Str}, steps st s = (st', o) → (∀ a b, s = a ++ b → still (steps st a).1 = true) → quiet st s = true
  | [], _, _ => rfl
  | c :: s, h, hs => by
    have h0 := hs [] (c :: s) rfl
    have hl : leaves st c = false := by cases st <;> first | rfl | cases h0
    refine quiet_cons (o := (step st c).2) rfl hl (quiet_still (o := (steps (step st c).1 s).2) rfl fun a b e => ?_)
    have := hs (c :: a) b (by rw [e]; rfl)
    rwa [steps_cons] at this

theorem quiet_name (t : TagB) {n : Str} (h : n.all isNameCharU = true) : quiet (.tagName t) n = true := by
  refine quiet_still (steps_tagName t n h) fun a b e => ?_
  subst e
  rw [List.all_append, Bool.and_eq_true] at h
  rw [steps_tagName t a h.1]; rfl

theorem quiet_comment : ∀ {d acc : Str}, commentOK d = true → quiet (.comment acc) (d ++ ['-', '-', '>']) = true
  | [], _, _ => rfl
  | c :: d, acc, h => by
    simp only [commentOK, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, -, -, h2, -⟩ : c ≠ '-' ∧ c ≠ '>' ∧ c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by simpa [commentCharOK, and_assoc] using h.1
    exact quiet_cons (st' := .comment (acc ++ [c])) (o := []) (by simp [step, stepComment, h1, h2]) rfl (quiet_comment h.2)

theorem quiet_comment0 {d : Str} (h : commentOK d = true) : quiet .data (['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']) = true := by
  have key : quiet (.commentStart []) (d ++ ['-', '-', '>']) = true := by
    cases d with
    | nil => rfl
    | cons c d =>
      simp only [commentOK, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨h1, h3, -, h2, -⟩ : c ≠ '-' ∧ c ≠ '>' ∧ c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by simpa [commentCharOK, and_assoc] using h.1
      exact quiet_cons (st' := .comment [c]) (o := []) (by simp [step, stepCommentStart, stepComment, h1, h2, h3]) rfl (quiet_comment h.2)
  rw [List.append_assoc]
  exact quiet_app (st' := .commentStart []) (o := []) rfl rfl key

theorem quiet_end {m : Str} (hn : nameOKU m = true) : quiet .data ('<' :: '/' :: m ++ ['>']) = true := by
  match m, hn with
  | c :: m, hn =>
    simp only [nameOKU, Bool.and_eq_true, List.all_cons] at hn
    have hal : c.isAlpha = true := isAlpha_of_start c hn.1
    have h0 : c ≠ '\x00' := by rintro rfl; cases hal
    have h1 : leaves .endTagOpen c = false := by simp [leaves, h0]
    refine quiet_cons (st' := .tagOpen) (o := []) rfl rfl (quiet_cons (st' := .endTagOpen) (o := []) rfl rfl
      (quiet_cons (st' := .tagName ⟨true, [lowerC c], [], none⟩) (o := []) (by simp [step, stepEndTagOpen, hal]) h1 ?_))
    exact quiet_app (steps_tagName _ m hn.2.2) (quiet_name _ hn.2.2) rfl

/-- A code point of an attribute name. -/
def keyChar (c : Char) : Bool := !isWS c && c != '/' && c != '>' && c != '=' && c != '\x00' && c != '\r'

/-- The parser reads the name of an attribute back: it is written in lower case, but for the names of SVG and MathML that the parser
    restores. -/
def keyOK (ns : Ns) (k : Str) : Bool := !k.isEmpty && k.all keyChar && decide (adjAttr ns (lowerS k) = k)

/-- The attributes of an element that the parser reads back: names (`keyOK`), each once, and values without U+0000. -/
def attrsFine (ns : Ns) (as : List (Str × Str)) : Bool := as.all (fun a => keyOK ns a.1 && noNul a.2) && decide (as.map Prod.fst).Nodup

/-- The attributes as the tokenizer gives them. -/
def lowAttrs (as : List (Str × Str)) : List (Str × Str) := as.map fun a => (lowerS a.1, a.2)

theorem keyChar_facts {c : Char} (h : keyChar c = true) : isWS c = false ∧ c ≠ '/' ∧ c ≠ '>' ∧ c ≠ '=' ∧ c ≠ '\x00' ∧ c ≠ '\r' := by
  simpa [keyChar, and_assoc] using h

theorem read_key (t : TagB) (n v k : Str) (h : k.all keyChar = true) :
    steps (.attrName { t with cur := some (n, v) }) k = (.attrName { t with cur := some (n ++ lowerS k, v) }, []) := by
  induction k generalizing n with
  | nil => simp [steps_nil, lowerS]
  | cons c k ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hw, h1, h2, h3, h4, -⟩ := keyChar_facts h.1
    have hs : step (.attrName { t with cur := some (n, v) }) c = (.attrName { t with cur := some (n ++ [lowerC c], v) }, []) := by
      simp [step, stepAttrName, hw, h1, h2, h3, h4, TagB.appName]
    rw [steps_cons_of hs (ih _ h.2)]
    simp [lowerS]

theorem quiet_key (t : TagB) (n v : Str) {k : Str} (h : k.all keyChar = true) : quiet (.attrName { t with cur := some (n, v) }) k = true := by
  refine quiet_still (read_key t n v k h) fun a b e => ?_
  subst e
  rw [List.all_append, Bool.and_eq_true] at h
  rw [read_key t n v a h.1]; rfl

/-- One attribute. -/
theorem read_attr (t : TagB) (k v : Str) (hk : k ≠ [] ∧ k.all keyChar = true) (hv : noNul v = true) :
    steps (.beforeAttrName t) (k ++ '=' :: '"' :: escAttr v ++ ['"']) =
      (.afterAttrValueQuoted { t.commit with cur := some (lowerS k, v) }, []) := by
  match k, hk with
  | [], hk => exact absurd rfl hk.1
  | c :: k', hk =>
    have hk := hk.2
    simp only [Bool.and_eq_true, List.all_cons] at hk
    obtain ⟨hc, hk'⟩ := hk
    obtain ⟨hw, h1, h2, h3, h4, -⟩ := keyChar_facts hc
    have s1 : step (.beforeAttrName t) c = (.attrName { t.commit with cur := some ([lowerC c], []) }, []) := by
      simp [step, stepBeforeAttrName, hw, h1, h2, TagB.start]
    have s2 := read_key t.commit [lowerC c] [] k' hk'
    have e0 : [lowerC c] ++ lowerS k' = lowerS (c :: k') := by simp [lowerS]
    rw [e0] at s2
    have s3 : step (.attrName { t.commit with cur := some (lowerS (c :: k'), []) }) '=' =
        (.beforeAttrValue { t.commit with cur := some (lowerS (c :: k'), []) }, []) := by simp [step, stepAttrName, isWS]
    have s4 : step (.beforeAttrValue { t.commit with cur := some (lowerS (c :: k'), []) }) '"' =
        (.attrValue .dq { t.commit with cur := some (lowerS (c :: k'), []) }, []) := by simp [step, stepBeforeAttrValue, isWS]
    have s5 := steps_dq_escAttr { t.commit with cur := some (lowerS (c :: k'), []) } v hv
    have s6 : step (.attrValue .dq ({ t.commit with cur := some (lowerS (c :: k'), []) }.appValue v)) '"' =
        (.afterAttrValueQuoted { t.commit with cur := some (lowerS (c :: k'), v) }, []) := by
      simp [step, stepAttrValue, stepQuoted, TagB.appValue]
    have e : (c :: k') ++ '=' :: '"' :: escAttr v ++ ['"'] = c :: (k' ++ ('=' :: '"' :: (escAttr v ++ ['"']))) := by simp
    rw [e, steps_cons_of s1 (steps_append_of s2 (steps_cons_of s3 (steps_cons_of s4 (steps_append_of s5 (steps_single_of s6)))))]
    simp

theorem quiet_attr (t : TagB) (k v : Str) (hk : k ≠ [] ∧ k.all keyChar = true) (hv : noNul v = true) :
    quiet (.beforeAttrName t) (k ++ '=' :: '"' :: escAttr v ++ ['"']) = true := by
  match k, hk with
  | [], hk => exact absurd rfl hk.1
  | c :: k', hk =>
    have hk := hk.2
    simp only [Bool.and_eq_true, List.all_cons] at hk
    obtain ⟨hw, h1, h2, h3, h4, -⟩ := keyChar_facts hk.1
    have e : (c :: k') ++ '=' :: '"' :: escAttr v ++ ['"'] = c :: (k' ++ ('=' :: '"' :: (escAttr v ++ ['"']))) := by simp
    rw [e]
    refine quiet_cons (st' := .attrName { t.commit with cur := some ([lowerC c], []) }) (o := []) (by
      simp [step, stepBeforeAttrName, hw, h1, h2, TagB.start]) (by simp [leaves, h4]) ?_
    refine quiet_app (read_key t.commit [lowerC c] [] k' hk.2) (quiet_key _ _ _ hk.2) ?_
    refine quiet_cons (st' := .beforeAttrValue { t.commit with cur := some ([lowerC c] ++ lowerS k', []) }) (o := []) (by simp [step, stepAttrName, isWS]) rfl ?_
    refine quiet_cons (st' := .attrValue .dq { t.commit with cur := some ([lowerC c] ++ lowerS k', []) }) (o := []) (by simp [step, stepBeforeAttrValue, isWS]) rfl ?_
    exact quiet_app (steps_dq_escAttr _ v hv) (quiet_value v _ hv) rfl

theorem quiet_space {s : St} {t : TagB} (h : tagRest s = some t) : leaves s ' ' = false := by cases s <;> first | rfl | cases h

theorem quiet_attrs : ∀ (as : List (Str × Str)) (s : St) (t : TagB), tagRest s = some t →
    (∀ a ∈ as, (a.1 ≠ [] ∧ a.1.all keyChar = true) ∧ noNul a.2 = true) → quiet s (serAttrs as) = true
  | [], _, _, _, _ => rfl
  | a :: as, s, t, hs, h => by
    obtain ⟨hk, hv⟩ := h a List.mem_cons_self
    have : serAttrs (a :: as) = ' ' :: ((a.1 ++ '=' :: '"' :: escAttr a.2 ++ ['"']) ++ serAttrs as) := by simp [serAttrs, serAttr]
    rw [this]
    exact quiet_cons (step_tagRest_space hs) (quiet_space hs) (quiet_app (read_attr t a.1 a.2 hk hv) (quiet_attr t a.1 a.2 hk hv)
      (quiet_attrs as _ _ rfl fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem read_attrs (as : List (Str × Str)) (s : St) (t : TagB) (hs : tagRest s = some t)
    (h : ∀ a ∈ as, (a.1 ≠ [] ∧ a.1.all keyChar = true) ∧ noNul a.2 = true) :
    ∃ s' t', steps s (serAttrs as) = (s', []) ∧ tagRest s' = some t' ∧ t'.commit.isEnd = t.isEnd ∧ t'.commit.name = t.name ∧
      t'.commit.attrs = (lowAttrs as).foldl addAttr t.commit.attrs := by
  induction as generalizing s t with
  | nil => exact ⟨s, t, by simp [serAttrs, steps_nil], hs, TagB.commit_isEnd t, TagB.commit_name t, rfl⟩
  | cons a as ih =>
    obtain ⟨hk, hv⟩ := h a List.mem_cons_self
    let t1 : TagB := { t.commit with cur := some (lowerS a.1, a.2) }
    obtain ⟨s', t', e1, e2, e3, e4, e5⟩ := ih (.afterAttrValueQuoted t1) t1 rfl fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨s', t', ?_, e2, ?_, ?_, ?_⟩
    · have : serAttrs (a :: as) = ' ' :: (a.1 ++ '=' :: '"' :: escAttr a.2 ++ ['"']) ++ serAttrs as := by simp [serAttrs, serAttr]
      rw [this, steps_append_of (steps_cons_of (step_tagRest_space hs) (read_attr t a.1 a.2 hk hv)) e1]
      simp
    · rw [e3]; simp [t1, TagB.commit_isEnd]
    · rw [e4]; simp [t1, TagB.commit_name]
    · rw [e5]
      have hc : t1.commit.attrs = addAttr t.commit.attrs (lowerS a.1, a.2) := by simp [t1, TagB.commit]
      simp [hc, lowAttrs]

theorem fine_facts {ns : Ns} {as : List (Str × Str)} (h : attrsFine ns as = true) :
    (∀ a ∈ as, (a.1 ≠ [] ∧ a.1.all keyChar = true) ∧ noNul a.2 = true) ∧ adjAttrs ns (lowAttrs as) = as ∧ ((lowAttrs as).map Prod.fst).Nodup := by
  simp only [attrsFine, keyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  refine ⟨fun a ha => ⟨⟨(h.1 a ha).1.1.1, List.all_eq_true.mpr (h.1 a ha).1.1.2⟩, (h.1 a ha).2⟩, ?_, ?_⟩
  · unfold adjAttrs lowAttrs
    rw [List.map_map]
    conv => rhs; rw [← List.map_id as]
    exact List.map_congr_left fun a ha => by simp only [Function.comp, (h.1 a ha).1.2, id]
  · have h2 := h.2
    have h1 : ∀ a ∈ as, adjAttr ns (lowerS a.1) = a.1 := fun a ha => (h.1 a ha).1.2
    clear h
    induction as with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      simp only [lowAttrs, List.map_cons, List.nodup_cons, List.map_map] at h2 ⊢
      refine ⟨fun hm => h2.1 ?_, by simpa [lowAttrs] using ih h2.2 fun a ha => h1 a (List.mem_cons_of_mem _ ha)⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have e : lowerS x.1 = lowerS a.1 := e
      have := h1 x (List.mem_cons_of_mem _ hx)
      rw [e, h1 a List.mem_cons_self] at this
      exact List.mem_map.mpr ⟨x, hx, this.symm⟩

/-- A start tag: one token, and then the tokenizer goes on as the new current node requires. -/
theorem go_open {m : Str} {ns : Ns} {as : List (Str × Str)} (hn : nameOKU m = true) (ha : attrsFine ns as = true) (b : TB) :
    go ⟨.st .data, b⟩ ('<' :: m ++ serAttrs as ++ ['>']) =
      ⟨lexAfter (lowerS m) (feedT b (.startTag (lowerS m) (lowAttrs as) false)).cur, feedT b (.startTag (lowerS m) (lowAttrs as) false)⟩ := by
  obtain ⟨h1, -, h3⟩ := fine_facts ha
  match m, hn with
  | c :: n', hn =>
    simp only [nameOKU, Bool.and_eq_true, List.all_cons] at hn
    obtain ⟨hc0, hc, hn'⟩ := hn
    have hal : c.isAlpha = true := isAlpha_of_start c hc0
    have hne1 : c ≠ '!' := by rintro rfl; simp [isLowerAlpha, isUpperAlpha] at hc0
    have hne2 : c ≠ '/' := by rintro rfl; simp [isLowerAlpha, isUpperAlpha] at hc0
    have s0 : step .data '<' = (.tagOpen, []) := rfl
    have s1 : step .tagOpen c = (.tagName ⟨false, [lowerC c], [], none⟩, []) := by simp [step, stepTagOpen, hne1, hne2, hal]
    have s2 := steps_tagName ⟨false, [lowerC c], [], none⟩ n' hn'
    have hln : [lowerC c] ++ lowerS n' = lowerS (c :: n') := by simp [lowerS]
    simp only [hln] at s2
    obtain ⟨s', t', e1, e2, e3, e4, e5⟩ := read_attrs as (.tagName ⟨false, lowerS (c :: n'), [], none⟩) ⟨false, lowerS (c :: n'), [], none⟩ rfl h1
    have e5' : t'.commit.attrs = lowAttrs as := by
      rw [e5, foldl_addAttr]
      · rfl
      · exact h3
    have e : '<' :: (c :: n') ++ serAttrs as ++ ['>'] = ('<' :: c :: (n' ++ serAttrs as)) ++ ['>'] := by simp
    have hs : steps .data ('<' :: c :: (n' ++ serAttrs as)) = (s', []) := by
      rw [steps_cons_of s0 (steps_cons_of s1 (steps_append_of s2 e1))]; rfl
    have hq : quiet .data ('<' :: c :: (n' ++ serAttrs as)) = true := quiet_cons s0 rfl (quiet_cons s1 rfl
      (quiet_app s2 (quiet_name _ hn') (quiet_attrs as _ _ rfl h1)))
    have hg : leaves s' '>' = false := by cases s' <;> first | rfl | cases e2
    rw [e, go_append, go_steps _ _ _ _ b hs hq rfl]
    have h9 : step s' '>' = ((if isRaw (lowerS (c :: n')) then .raw (lowerS (c :: n')) else .data), [.startTag (lowerS (c :: n')) (lowAttrs as) false]) := by
      rw [step_tagRest_gt e2]; simp [emit, e3, e4, e5']
    simp only [go, List.foldl_cons, List.foldl_nil, pstep, lex, hg, Bool.false_eq_true, ite_false, h9, PS.after, List.getLast?_singleton]

/-- An end tag. -/
theorem go_close {m : Str} (hn : nameOKU m = true) (b : TB) :
    go ⟨.st .data, b⟩ ('<' :: '/' :: m ++ ['>']) = ⟨.st .data, feedT b (.endTag (lowerS m))⟩ := go_steps _ _ _ _ b (steps_endTag m hn) (quiet_end hn) rfl

/-! ## The RCDATA state -/

theorem rc_text (n : Str) : ∀ (d : Str) (b : TB), noNul d = true → go ⟨.rc n, b⟩ (escText d) = ⟨.rc n, (chars d).foldl feedT b⟩
  | [], _, _ => rfl
  | c :: d, b, hd => by
    simp [noNul] at hd
    have hc : c ≠ '\x00' := fun h => hd.1 (h ▸ rfl)
    have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
    have h1 : go ⟨.rc n, b⟩ (escTextC c) = ⟨.rc n, feedT b (.char c)⟩ := by
      unfold escTextC
      split
      · subst_vars; rfl
      · split
        · subst_vars; rfl
        · split
          · subst_vars; rfl
          · rename_i g1 g2 _
            simp [go, pstep, lex, rcStep, g1, g2, hc, PS.after]
    rw [this, go_append, h1, rc_text n d _ (by simp [noNul]; exact hd.2)]
    rfl

/-- Text of an element with text only. -/
theorem only_text {b : TB} (hk : isTextOnly b.cur = true) : ∀ d : Str, (chars d).foldl feedT b = d.foldl (fun b c => b.text c) b := by
  intro d
  induction d generalizing b with
  | nil => rfl
  | cons c d ih =>
    simp only [chars, List.map_cons, List.foldl_cons, feed_only hk]
    refine ih ?_
    have : (b.text c).cur = b.cur := by
      simp only [TB.cur, TB.keys, TB.text]
      cases b.stk with
      | nil => rfl
      | cons f fs => simp only [addCh]; split <;> rfl
    rw [this]; exact hk

/-! ## What is read back -/

/-- Whether a text may come before what follows the nodes `F`. -/
def endsText (pt : Bool) (F : List (DNode Unit)) : Bool := match F.getLast? with
  | some n => n.isText
  | none => pt

/-- **The HTML text of the nodes `A` is read back as the nodes `F`** in content with the open elements `anc`. -/
structure Reads (anc : List Key) (pt : Bool) (A F : List (DNode Unit)) : Prop where
  cr : '\r' ∉ serList A
  lf : (serList A).head? = some '\n' → startsWithLF A = true
  emp : serList A = [] → A = []
  run : ∀ b, At anc b → (pt = false → b.onText = false) → ∃ b', go ⟨.st .data, b⟩ (serList A) = ⟨.st .data, b'⟩ ∧ Adds F b b'

theorem ser_append (A B : List (DNode Unit)) : serList (A ++ B) = serList A ++ serList B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, serList, ih, List.append_assoc]

theorem Reads.nil (anc : List Key) (pt : Bool) : Reads anc pt [] [] := ⟨by simp [serList], by simp [serList], fun _ => rfl, fun b _ _ => ⟨b, rfl, .refl b⟩⟩

theorem onText_adds {F : List (DNode Unit)} {b b' : TB} (h : Adds F b b') {pt : Bool} (hp : pt = false → b.onText = false) :
    endsText pt F = false → b'.onText = false := by
  intro he
  rw [TB.onText, h.stk]
  cases hb : b.stk with
  | nil => rfl
  | cons f fs =>
    simp only [addAll]
    rcases List.eq_nil_or_concat F with rfl | ⟨G, n, rfl⟩
    · have := hp he
      simpa [TB.onText, hb] using this
    · simpa [endsText, headIsText] using he

theorem starts_lf {A : List (DNode Unit)} (h : startsWithLF A = true) : ∃ d R, A = .text ('\n' :: d) :: R := by
  unfold startsWithLF at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

theorem Reads.append {anc : List Key} {pt : Bool} {A B F G : List (DNode Unit)} (h : Reads anc pt A F) (k : Reads anc (endsText pt F) B G) :
    Reads anc pt (A ++ B) (F ++ G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ser_append, List.mem_append, not_or]; exact ⟨h.cr, k.cr⟩
  · intro hl
    rw [ser_append] at hl
    cases hs : serList A with
    | nil => rw [hs] at hl; rw [h.emp hs]; exact k.lf hl
    | cons c s =>
      rw [hs] at hl
      have := h.lf (by rw [hs]; exact hl)
      obtain ⟨d, R, rfl⟩ := starts_lf this
      rfl
  · intro he
    rw [ser_append, List.append_eq_nil_iff] at he
    rw [h.emp he.1, k.emp he.2]; rfl
  · intro b hb hp
    obtain ⟨b1, e1, a1⟩ := h.run b hb hp
    obtain ⟨b2, e2, a2⟩ := k.run b1 (hb.adds a1) (onText_adds a1 hp)
    exact ⟨b2, by rw [ser_append, go_append, e1, e2], a1.trans a2⟩

theorem Reads.cons {anc : List Key} {pt : Bool} {a f : DNode Unit} {B G : List (DNode Unit)} (h : Reads anc pt [a] [f])
    (k : Reads anc f.isText B G) : Reads anc pt (a :: B) (f :: G) := h.append (A := [a]) (F := [f]) k

theorem ser_one (a : DNode Unit) : serList [a] = serNode a := by simp [serList]

/-- The characters of a text one after the other. -/
theorem feed_all {anc : List Key} (h3 : okText anc = true) :
    ∀ (d : Str) (b : TB), noNul d = true → At anc b → (d.map Token.char).foldl feedT b = d.foldl (fun b c => b.text c) b := by
  intro d
  induction d with
  | nil => intros; rfl
  | cons c d ih =>
    intro b hd hb
    simp [noNul] at hd
    have hc : c ≠ '\x00' := fun h => hd.1 (h ▸ rfl)
    simp only [List.map_cons, List.foldl_cons, feed_text hb h3 hc]
    refine ih _ (by simp [noNul]; exact hd.2) ?_
    have hk : ∀ s : List Fr, ((addCh c s).map Fr.key = s.map Fr.key) ∧ (∀ f ∈ addCh c s, ∃ g ∈ s, g.id = f.id) ∧
        ∀ g ∈ s, ∃ f ∈ addCh c s, f.id = g.id ∧ f.key = g.key := fun s => by
      cases s with
      | nil => exact ⟨rfl, by simp [addCh], by simp⟩
      | cons f fs =>
        have : ∃ ks, addCh c (f :: fs) = { f with kids := ks } :: fs := by simp only [addCh]; split <;> exact ⟨_, rfl⟩
        obtain ⟨ks, e⟩ := this
        rw [e]
        refine ⟨rfl, fun g hg => ?_, fun g hg => ?_⟩ <;> rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨f, List.mem_cons_self, rfl⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, rfl, rfl⟩
    obtain ⟨k1, k2, k3⟩ := hk b.stk
    exact ⟨k1.trans hb.keys, hb.ne, hb.pend, hb.form, hb.tmp, fun f hf => by obtain ⟨g, hg, e⟩ := k2 f hf; rw [← e]; exact hb.lt g hg,
      fun i n as he => by
        obtain ⟨g, hg, e, e'⟩ := hb.held i n as he
        obtain ⟨f, hf, a, b⟩ := k3 g hg
        exact ⟨f, hf, a.trans e, b.trans e'⟩⟩

/-- A text. -/
theorem Reads.text {anc : List Key} {d : Str} (h1 : d ≠ []) (h2 : noNul d = true) (h3 : okText anc = true) : Reads anc false [.text d] [.text d] := by
  have he : serList [(.text d : DNode Unit)] = escText d := by simp [ser_one, serNode]
  refine ⟨by rw [he]; exact cr_not_mem_escText d, ?_, ?_, ?_⟩
  · intro hl
    rw [he] at hl
    match d, h1 with
    | c :: d, _ =>
      have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
      rw [this] at hl
      by_cases hc : c = '\n'
      · subst hc; rfl
      · exfalso
        unfold escTextC at hl
        split at hl
        · cases hl
        · split at hl
          · cases hl
          · split at hl
            · cases hl
            · simp at hl; exact hc hl
  · intro hl
    rw [he] at hl
    match d, h1 with
    | c :: d, _ =>
      have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
      rw [this, List.append_eq_nil_iff] at hl
      have := hl.1
      unfold escTextC at this
      split at this
      · cases this
      · split at this
        · cases this
        · split at this <;> cases this
  · intro b hb hp
    rw [he, go_steps _ _ _ _ b (steps_data_escText d) (quiet_text d) (by simp [notStart])]
    rw [feed_all h3 d b h2 hb, text_node h1 (at_stk hb) (hp rfl)]
    exact ⟨_, rfl, ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩⟩

theorem flush_id {b : TB} (h : b.pend = []) : b.flush = b := by simp [TB.flush, h]

/-- A comment. -/
theorem Reads.comment {anc : List Key} {d : Str} (h : commentOK d = true) (pt : Bool) : Reads anc pt [.comment d] [.comment d] := by
  have he : serList [(.comment d : DNode Unit)] = ['<', '!', '-', '-'] ++ d ++ ['-', '-', '>'] := by simp [ser_one, serNode]
  refine ⟨?_, by rw [he]; simp, by rw [he]; simp, fun b hb _ => ?_⟩
  · have := cr_not_mem_serNode .html (.comment d : DNode Unit) (by simpa [wfNode] using h)
    rwa [ser_one]
  · rw [he, go_steps _ _ _ _ b (steps_comment d h) (quiet_comment0 h) rfl]
    refine ⟨_, rfl, ?_⟩
    simp only [List.foldl_cons, List.foldl_nil, feedT, flush_id hb.pend, addTo_all]
    exact ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩

/-! ## Elements -/

/-- The start tag token of an element that stands where it may. -/
theorem feed_start {anc : List Key} {b : TB} (h : At anc b) {ns : Ns} {m : Str} (hs : okStart anc ns m = true) (as : List (Str × Str)) (sc : Bool) :
    feedT b (.startTag (lowerS m) as sc) = start (lowerS m) as sc (b.stk.length + 2 + 1) b := by
  have hi : (if lowerS m = "image".toList && asHtml b.cur b.curAttrs (some (lowerS m)) then "img".toList else lowerS m) = lowerS m := by
    split
    · rename_i hx
      exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨h1, h2⟩ := hx
      have hk : curOf anc ≠ (.mathml, "annotation-xml".toList) := by
        simp only [okStart, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.2
      rw [h.curAttrs hk] at h2
      cases ns with
      | html =>
        obtain ⟨hl, hm⟩ := okStart_html hs
        rw [hl] at h1
        subst h1
        rcases hm with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
        · have : clsOf "image".toList = .other := by decide
          rw [this] at hx; simp only [okBody] at hx; revert hx; decide
        all_goals (revert hx; decide)
      | svg =>
        simp only [okStart, h2, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [hs.2.1] at h1; revert h1; decide
      | mathml =>
        simp only [okStart, h2, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [hs.2.1] at h1; revert h1; decide
    · rfl
  simp only [feedT, flush_id h.pend, hi]

/-- An HTML element without an end tag has the attributes of its token. -/
theorem feed_tag {anc : List Key} {b : TB} (h : At anc b) {ns : Ns} {m : Str} (hs : okStart anc ns m = true) {as as' : List (Str × Str)}
    (ha : adjAttrs ns as' = as) {sc : Bool} (hsc : sc = true → ns = .html) : feedT b (.startTag (lowerS m) as' sc) =
      if isEmptyEl ns m then b.leaf false (voidEl m as) else opened ns m as b := by
  rw [feed_start h hs, start_ok h hs _ sc hsc, ha]
  split
  · rename_i he
    have : ns = .html := by simp only [isEmptyEl, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1
    subst this
    have h3 : adjAttrs .html as' = as' := by simp [adjAttrs, adjAttr]
    rw [h3] at ha; rw [ha]
  · rfl

theorem feed_open {anc : List Key} {b : TB} (h : At anc b) {ns : Ns} {m : Str} (hs : okStart anc ns m = true) {as : List (Str × Str)}
    (ha : attrsFine ns as = true) : feedT b (.startTag (lowerS m) (lowAttrs as) false) =
      if isEmptyEl ns m then b.leaf false (voidEl m as) else opened ns m as b := feed_tag h hs (fine_facts ha).2.1 (by simp)

/-- No `plaintext` element opens where the text goes on after it. -/
theorem okStart_plain {anc : List Key} {m : Str} (hs : okStart anc .html m = true) : clsOf m ≠ .plain := by
  intro e
  have hm : m = "plaintext".toList := by
    have := cls_mem (n := m) (by rw [e]; decide)
    rw [e] at this
    have h2 : clsNames .plain = ["plaintext".toList] := by decide
    rw [h2] at this; simpa using this
  subst hm
  rcases (okStart_html hs).2 with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
  · rw [e] at hx; cases hx
  all_goals (revert hx; decide)

/-- What a name needs for the tokenizer. -/
theorem cr_open {m : Str} (hn : nameOKU m = true) {ns : Ns} {as : List (Str × Str)} (ha : attrsFine ns as = true) : '\r' ∉ m ∧ '\r' ∉ serAttrs as := by
  refine ⟨cr_not_mem_name m hn, ?_⟩
  simp only [serAttrs, serAttr, List.mem_flatMap, not_exists, not_and]
  intro a hm hc
  have := ((fine_facts ha).1 a hm).1.2
  have hk : '\r' ∉ a.1 := fun hx => (keyChar_facts (List.all_eq_true.mp this _ hx)).2.2.2.2.2 rfl
  simp [hk, cr_not_mem_escAttr] at hc

/-- An element without an end tag. -/
theorem Reads.void {anc : List Key} {m : Str} {as : List (Str × Str)} (hs : okStart anc .html m = true) (hn : nameOKU m = true)
    (ha : attrsFine .html as = true) (hv : isVoid m = true) (he : isEmptyEl .html m = true) (pt : Bool) :
    Reads anc pt [.element .html m as [] []] [.element .html m as [] []] := by
  have hx : serList [(.element .html m as [] [] : DNode Unit)] = '<' :: m ++ serAttrs as ++ ['>'] := by simp [ser_one, serNode, voidIn, hv]
  obtain ⟨c1, c2⟩ := cr_open hn ha
  refine ⟨by rw [hx]; simp [c1, c2], by rw [hx]; simp, by rw [hx]; simp, fun b hb _ => ?_⟩
  rw [hx, go_open hn ha, feed_open hb hs ha]
  simp only [he, ite_true, TB.leaf, Bool.false_and, Bool.false_eq_true, ite_false, voidEl, addTo_all]
  refine ⟨{ b with stk := addAll [.element .html m as [] []] b.stk }, ?_, ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩⟩
  congr 1
  have hl := (okStart_html hs).1
  rw [hl]
  unfold lexAfter
  split
  · simp only [isEmptyEl, decide_true, Bool.true_and] at he
    cases hc : clsOf m <;> simp only [hc] at he ⊢ <;>
      (have e : m = "col".toList := of_decide_eq_true he
       subst e; revert hc; decide)
  · rfl

/-- An element with content. A line feed at the start of a `pre` element is written twice (`preLF`). -/
theorem Reads.el {anc : List Key} {ns : Ns} {m : Str} {as : List (Str × Str)} {A F : List (DNode Unit)} (hs : okStart anc ns m = true)
    (hn : nameOKU m = true) (ha : attrsFine ns as = true) (hv : voidIn ns m = false) (he : isEmptyEl ns m = false)
    (ht : isTextOnly (ns, m) = false) (hr : rawIn ns m = false) (hl : (ns, m) ≠ (.html, "listing".toList))
    (h : Reads ((ns, m) :: anc) false A F) (pt : Bool) : Reads anc pt [.element ns m as [] A] [.element ns m as [] F] := by
  have hx : serList [(.element ns m as [] A : DNode Unit)] = ('<' :: m ++ serAttrs as ++ ['>']) ++ ((preLF ns m A ++ serList A) ++ ('<' :: '/' :: m ++ ['>'])) := by
    simp [ser_one, serNode, hv, hr]
  obtain ⟨c1, c2⟩ := cr_open hn ha
  have c3 := cr_not_mem_preLF ns m A
  have c4 := h.cr
  refine ⟨by rw [hx]; simp [c1, c2, c3, c4], by rw [hx]; simp, by rw [hx]; simp, fun b hb _ => ?_⟩
  have ho := opened_stk ns m as b
  have hot : (opened ns m as b).onText = false := by simp [TB.onText, ho.1, headIsText]
  obtain ⟨b1, e1, a1⟩ := h.run _ (open_at hb hs as) (fun _ => hot)
  have hcur : (opened ns m as b).cur = (ns, m) := by simp [TB.cur, TB.keys, ho.1, Fr.key]
  have hfin := finish_ok hb hs he (inside_of a1) (b1.stk.length + 2)
  have hp1 : b1.pend = [] := a1.pend.trans (ho.2.2.trans hb.pend)
  have hend : go ⟨.st .data, b1⟩ ('<' :: '/' :: m ++ ['>']) = ⟨.st .data, finish (lowerS m) (b1.stk.length + 2 + 1) b1⟩ := by
    rw [go_close hn, feedT, flush_id hp1]
  have hfin' : Adds [.element ns m as [] F] b (finish (lowerS m) (b1.stk.length + 2 + 1) b1) := by
    have := hfin; unfold Closed at this; rwa [List.reverse_reverse] at this
  refine ⟨_, ?_, hfin'⟩
  rw [hx, go_append, go_open hn ha, feed_open hb hs ha]
  simp only [he, Bool.false_eq_true, ite_false, hcur]
  -- the content and the end tag, from the data state
  have hdata : go ⟨.st .data, opened ns m as b⟩ (serList A ++ ('<' :: '/' :: m ++ ['>'])) = ⟨.st .data, finish (lowerS m) (b1.stk.length + 2 + 1) b1⟩ := by
    rw [go_append, e1, hend]
  have hnp : (ns, m) ≠ (.html, preName) → lexAfter (lowerS m) (ns, m) = .st .data ∧ preLF ns m A = [] := fun hne => by
    refine ⟨?_, by unfold preLF; rw [ite_eq_right]; rintro ⟨rfl, rfl, -⟩; exact hne rfl⟩
    unfold lexAfter
    split
    · rename_i hq
      have hns : ns = .html := (Prod.mk.inj hq).1
      have hlm : lowerS m = m := (Prod.mk.inj hq).2.symm
      subst hns
      rw [hlm]
      simp only [isTextOnly, decide_true, Bool.true_and] at ht
      have hpl := okStart_plain hs
      cases hc : clsOf m <;> simp only [hc, reduceCtorEq, ne_eq, not_true_eq_false] at ht hpl ⊢
      have := cls_mem (n := m) (by rw [hc]; decide)
      rw [hc] at this
      have h2 : clsNames .pre = [preName, "listing".toList] := by decide
      rw [h2] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact absurd rfl hne
      · exact absurd rfl hl
    · rfl
  by_cases hpre : (ns, m) = (.html, preName)
  · cases hpre
    have h1 : lexAfter (lowerS preName) (.html, preName) = .lf := by decide
    rw [h1]
    unfold preLF
    by_cases hlf : startsWithLF A = true
    · simp only [hlf, and_self, ite_true]
      rw [List.append_assoc, go_append]
      exact hdata
    · have hlf' : (serList A).head? ≠ some '\n' := fun e => hlf (h.lf e)
      simp only [hlf, Bool.false_eq_true, and_false, ite_false, List.nil_append]
      rw [← hdata]
      have hstep : ∀ (c : Char) (s : Str), c ≠ '\n' → go ⟨.lf, opened .html preName as b⟩ (c :: s) = go ⟨.st .data, opened .html preName as b⟩ (c :: s) := fun c s hc => by
        show go (pstep _ c) s = go (pstep _ c) s
        congr 1
        simp only [pstep, lex, hc, show leaves .data c = false from rfl, Bool.false_eq_true, ite_false]
      cases hq : serList A with
      | nil => exact hstep '<' _ (by decide)
      | cons c s => rw [hq] at hlf'; exact hstep c _ (by simpa using hlf')
  · obtain ⟨h1, h2⟩ := hnp hpre
    rw [h1, h2, List.nil_append]
    exact hdata

/-- The content of an element with text only that is read back: nothing, or one text. In `script` and `style` it is written as it is, and
    must not contain the end tag; in `textarea` and `title` it is escaped, and a line feed at the start of a `textarea` is lost; the others
    must be empty. -/
def onlyOK (m : Str) : List (DNode Unit) → Bool
  | [] => true
  | [.text d] => !d.isEmpty && noNul d &&
      (if isRaw m then !d.contains '\r' && decide (steps (.raw m) d = (.raw m, d.map .char)) && quiet (.raw m) d
       else match clsOf m with
         | .title => true
         | .textarea => d.head? != some '\n'
         | _ => false)
  | _ => false

theorem cr_ref {d : Str} (_ : '\r' ∉ d) : '\r' ∉ escText d := cr_not_mem_escText d

theorem raw_end : ∀ m ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"],
    steps (.raw m) ('<' :: '/' :: m ++ ['>']) = (.data, [.endTag m]) ∧ quiet (.raw m) ('<' :: '/' :: m ++ ['>']) = true := by decide

/-- The content of an element with text only as the server writes it. -/
def onlyStr (m : Str) (A : List (DNode Unit)) : Str := if isRaw m then rawText A else serList A

theorem rc_title (b : TB) : go ⟨.rc "title".toList, b⟩ ('<' :: '/' :: "title".toList ++ ['>']) = ⟨.st .data, feedT b (.endTag "title".toList)⟩ := by
  have h : lowerS ['t', 'i', 't', 'l', 'e'] = ['t', 'i', 't', 'l', 'e'] := by decide
  simp [go, pstep, lex, rcStep, PS.after, h]

theorem rc_area (b : TB) : go ⟨.rc "textarea".toList, b⟩ ('<' :: '/' :: "textarea".toList ++ ['>']) = ⟨.st .data, feedT b (.endTag "textarea".toList)⟩ := by
  have h : lowerS ['t', 'e', 'x', 't', 'a', 'r', 'e', 'a'] = ['t', 'e', 'x', 't', 'a', 'r', 'e', 'a'] := by decide
  simp [go, pstep, lex, rcStep, PS.after, h]

theorem rc_area0 (b : TB) : go ⟨.rcLf "textarea".toList, b⟩ ('<' :: '/' :: "textarea".toList ++ ['>']) = ⟨.st .data, feedT b (.endTag "textarea".toList)⟩ := by
  have h : lowerS ['t', 'e', 'x', 't', 'a', 'r', 'e', 'a'] = ['t', 'e', 'x', 't', 'a', 'r', 'e', 'a'] := by decide
  simp [go, pstep, lex, rcStep, PS.after, h]

theorem esc_cons (c : Char) (d : Str) : ∃ x s, escText (c :: d) = x :: s ∧ (c ≠ '\n' → x ≠ '\n') := by
  have : escText (c :: d) = escTextC c ++ escText d := by simp [escText]
  rw [this]
  unfold escTextC
  split
  · exact ⟨_, _, rfl, fun _ => by decide⟩
  · split
    · exact ⟨_, _, rfl, fun _ => by decide⟩
    · split
      · exact ⟨_, _, rfl, fun _ => by decide⟩
      · exact ⟨_, _, rfl, id⟩

/-- The elements with text only. -/
theorem only_names {m : Str} (ht : isTextOnly (.html, m) = true) :
    m ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"] ∨ m = "title".toList ∨ m = "textarea".toList := by
  have hcl : clsOf m = .raw ∨ clsOf m = .iframe ∨ clsOf m = .xmp ∨ clsOf m = .title ∨ clsOf m = .textarea := by
    simp only [isTextOnly, decide_true, Bool.true_and] at ht
    cases hx : clsOf m <;> simp [hx] at ht ⊢
  have h1 := cls_mem (n := m) (by intro e; rw [e] at hcl; simp at hcl)
  have h2 : ∀ c, (c = .raw ∨ c = .iframe ∨ c = .xmp ∨ c = .title ∨ c = .textarea) → ∀ n ∈ clsNames c,
      n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"] ∨ n = "title".toList ∨ n = "textarea".toList := by
    rintro c (rfl | rfl | rfl | rfl | rfl) <;> decide
  exact h2 _ hcl _ h1

/-- The content of an element with text only is read back, and its end tag is a token. -/
theorem only_content {m : Str} {A : List (DNode Unit)} (ht : isTextOnly (.html, m) = true) (hA : onlyOK m A = true) {b : TB}
    (hc : b.cur = (.html, m)) (hs : b.stk ≠ []) (ho : b.onText = false) :
    ∃ b1 lx, go ⟨lexAfter m (.html, m), b⟩ (onlyStr m A) = ⟨lx, b1⟩ ∧ Adds A b b1 ∧
      ∀ b1 : TB, go ⟨lx, b1⟩ ('<' :: '/' :: m ++ ['>']) = ⟨.st .data, feedT b1 (.endTag m)⟩ := by
  have htx : ∀ d : Str, d ≠ [] → (chars d).foldl feedT b = { b with stk := addAll [.text d] b.stk } := fun d hd => by
    rw [only_text (by rw [hc]; exact ht), text_node hd hs ho]
  have hadd : ∀ d : Str, Adds [.text d] b { b with stk := addAll [.text d] b.stk } := fun d => ⟨rfl, .refl _, Nat.le_refl _, rfl, rfl⟩
  rcases only_names ht with hraw | rfl | rfl
  · have hlx : lexAfter m (.html, m) = .st (.raw m) := by
      have : ∀ n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"], lexAfter n (.html, n) = .st (.raw n) := by decide
      exact this m hraw
    have hend : ∀ b1 : TB, go ⟨.st (.raw m), b1⟩ ('<' :: '/' :: m ++ ['>']) = ⟨.st .data, feedT b1 (.endTag m)⟩ := fun b1 =>
      go_steps _ _ _ _ b1 (raw_end m hraw).1 (raw_end m hraw).2 rfl
    rw [hlx]
    match A, hA with
    | [], _ =>
      have hs0 : onlyStr m [] = [] := by unfold onlyStr; split <;> rfl
      rw [hs0]; exact ⟨_, _, rfl, .refl _, hend⟩
    | [.text d], hA =>
      simp only [onlyOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hA
      have hnt : clsOf m ≠ .title ∧ clsOf m ≠ .textarea := by
        have : ∀ n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"], clsOf n ≠ .title ∧ clsOf n ≠ .textarea := by decide
        exact this m hraw
      have h4 := hA.2
      split at h4
      · rename_i hir
        have hsd : onlyStr m [.text d] = d := by simp [onlyStr, hir, rawText]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        rw [hsd, go_steps _ _ _ _ _ h4.1.2 h4.2 (by simp [notStart])]
        have := htx d hA.1.1
        simp only [chars] at this
        rw [this]; exact ⟨_, _, rfl, hadd d, hend⟩
      · split at h4
        · rename_i e; exact absurd e hnt.1
        · rename_i e; exact absurd e hnt.2
        · cases h4
  · have hlx : lexAfter "title".toList (.html, "title".toList) = .rc "title".toList := by decide
    rw [hlx]
    match A, hA with
    | [], _ => exact ⟨b, _, rfl, .refl _, rc_title⟩
    | [.text d], hA =>
      simp only [onlyOK, Bool.and_eq_true, List.isEmpty_eq_false_iff, Bool.not_eq_true'] at hA
      have hsd : onlyStr "title".toList [.text d] = escText d := by
        have : isRaw "title".toList = false := by decide
        simp only [onlyStr, this, Bool.false_eq_true, ite_false, ser_one, serNode]
      rw [hsd, rc_text _ d _ hA.1.2, htx d hA.1.1]
      exact ⟨_, _, rfl, hadd d, rc_title⟩
  · have hlx : lexAfter "textarea".toList (.html, "textarea".toList) = .rcLf "textarea".toList := by decide
    rw [hlx]
    match A, hA with
    | [], _ => exact ⟨b, _, rfl, .refl _, rc_area0⟩
    | [.text d], hA =>
      have hcx : clsOf "textarea".toList = .textarea := by decide
      have hrx : isRaw "textarea".toList = false := by decide
      simp only [onlyOK, Bool.and_eq_true, List.isEmpty_eq_false_iff, Bool.not_eq_true', hrx, Bool.false_eq_true, ite_false, hcx] at hA
      have hsd : onlyStr "textarea".toList [.text d] = escText d := by simp only [onlyStr, hrx, Bool.false_eq_true, ite_false, ser_one, serNode]
      have hfirst : go ⟨.rcLf "textarea".toList, b⟩ (escText d) = go ⟨.rc "textarea".toList, b⟩ (escText d) := by
        cases d with
        | nil => exact absurd rfl hA.1.1
        | cons c d =>
          have hc : c ≠ '\n' := by intro e; subst e; exact absurd hA.2 (by simp)
          obtain ⟨x, s, e, hx⟩ := esc_cons c d
          rw [e]
          show go (pstep _ x) s = go (pstep _ x) s
          congr 1
          simp only [pstep, lex, hx hc, ite_false]
      rw [hsd, hfirst, rc_text _ d _ hA.1.2, htx d hA.1.1]
      exact ⟨_, _, rfl, hadd d, rc_area⟩

theorem cr_only {m : Str} {A : List (DNode Unit)} (hA : onlyOK m A = true) : '\r' ∉ onlyStr m A := by
  unfold onlyStr
  match A, hA with
  | [], _ => split <;> simp [rawText, serList]
  | [.text d], hA =>
    simp only [onlyOK, Bool.and_eq_true, Bool.not_eq_true'] at hA
    split
    · rename_i hir
      have := hA.2
      simp only [hir, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at this
      simpa [rawText] using this.1.1
    · simpa [ser_one, serNode] using cr_not_mem_escText d

/-- An element with text only. -/
theorem Reads.only {anc : List Key} {m : Str} {as : List (Str × Str)} {A : List (DNode Unit)} (hs : okStart anc .html m = true)
    (hn : nameOKU m = true) (ha : attrsFine .html as = true) (ht : isTextOnly (.html, m) = true) (hA : onlyOK m A = true) (pt : Bool) :
    Reads anc pt [.element .html m as [] A] [.element .html m as [] A] := by
  have hl := (okStart_html hs).1
  have hf : ∀ n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp", "title", "textarea"], isVoid n = false ∧ isEmptyEl .html n = false ∧
      n ≠ preName := by decide
  have hm : m ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp", "title", "textarea"] := by
    rcases only_names ht with h | rfl | rfl
    · have : ∀ n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp"],
        n ∈ names ["style", "script", "noframes", "iframe", "noembed", "xmp", "title", "textarea"] := by decide
      exact this m h
    · decide
    · decide
  obtain ⟨hv, he, hpn⟩ := hf m hm
  have hpre : preLF .html m A = [] := by
    unfold preLF; rw [ite_eq_right]; rintro ⟨-, h, -⟩; exact hpn h
  have hx : serList [(.element .html m as [] A : DNode Unit)] = ('<' :: m ++ serAttrs as ++ ['>']) ++ (onlyStr m A ++ ('<' :: '/' :: m ++ ['>'])) := by
    simp only [ser_one, serNode, voidIn, hv, rawIn, hpre, List.nil_append, onlyStr, Bool.false_eq_true, ite_false]
    split <;> simp
  obtain ⟨c1, c2⟩ := cr_open hn ha
  have c3 := cr_only hA
  refine ⟨by rw [hx]; simp [c1, c2, c3], by rw [hx]; simp, by rw [hx]; simp, fun b hb _ => ?_⟩
  have ho := opened_stk .html m as b
  have hcur : (opened .html m as b).cur = (.html, m) := by simp [TB.cur, TB.keys, ho.1, Fr.key]
  obtain ⟨b1, lx, e1, a1, hend⟩ := only_content ht hA hcur (by rw [ho.1]; simp) (by simp [TB.onText, ho.1, headIsText])
  have hp1 : b1.pend = [] := a1.pend.trans (ho.2.2.trans hb.pend)
  have hfin := finish_ok hb hs he (inside_of a1) (b1.stk.length + 2)
  have hfin' : Adds [.element .html m as [] A] b (finish (lowerS m) (b1.stk.length + 2 + 1) b1) := by
    have := hfin; unfold Closed at this; rwa [List.reverse_reverse] at this
  refine ⟨_, ?_, hfin'⟩
  rw [hx, go_append, go_open hn ha, feed_open hb hs ha]
  simp only [he, Bool.false_eq_true, ite_false, hcur]
  rw [hl, go_append, e1, hend, feedT, flush_id hp1]

end SvelteSSR.Pkg00Front28
