/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: HandleStartTag and HandleEndTag
  (sec-closed-by-end-tag) on an explicit stack of open nodes, over the tags of a template in source
  order, and the simulation of this machine by `XCtx.autoClosed`, the function that `checkAll` runs
  for the warnings `element_implicitly_closed` (html.autoclose.warning-start,
  html.autoclose.warning-end).

  `Closing src c` lists what the grammar guarantees about the elements that are closed implicitly
  (html.autoclose.start-tag, html.autoclose.end-tag, html.autoclose.direct-only); Pkg02Markup06Source.lean
  proves it for the abstract syntax of every source text. `run_tags` is the simulation.
-/
import SvelteStatic.CodesTheorems

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx

/-! ## The fragments of a template -/

/-- The entry of a node in the list of the constructs that enclose its fragments
    (sec-content-restrictions). -/
def ancOf : Node → Anc
  | .element e => .element e.form e.name (attrNames e.attributes)
  | .ifBlock _ => .block .if_
  | .eachBlock _ => .block .each
  | .awaitBlock _ => .block .await
  | .keyBlock _ => .block .key
  | _ => .block .snippet

/-- **The fragments of the template with the constructs around them**, innermost first
    (sec-fragments-syntax): the template itself, and the fragments of a node of such a fragment. -/
inductive FragAt (c : Component) : List Anc → List Node → Prop
  | root : FragAt c [] c.fragment
  | inside {anc l n f} : FragAt c anc l → n ∈ l → f ∈ childFragments n → FragAt c (ancOf n :: anc) f

/-- Whether an element is a regular element as ClassifyElement defines it (sec-classifyelement): not
    a title element of `svelte:head` and not a legacy slot element. -/
def isRegular (anc : List Anc) (e : Element) : Bool :=
  e.form == .regular && !Ctx.isSlotElement anc e && !Ctx.isTitleElement anc e

/-! ## The machine -/

/-- An entry of the stack of open nodes (sec-closed-by-end-tag): an element, with whether it is a
    regular element, or the root of the component or a block, which have no name. -/
inductive Open where
  | element (regular : Bool) (name : String) (span : Span)
  | other
deriving Repr, DecidableEq

/-- What HandleEndTag throws (html.autoclose.end-tag-error, html.autoclose.end-tag-error-autoclosed):
    `element_invalid_closing_tag` or `element_invalid_closing_tag_autoclosed`; `unclosed` for an
    element that is open at the end of its block. -/
inductive CloseError where
  | invalid
  | autoclosed
  | unclosed
deriving Repr, DecidableEq

/-- The state: the stack of open nodes, *lastAutoClosed*, and the elements for which the warning
    `element_implicitly_closed` was emitted (sec-closed-by-end-tag). -/
structure St where
  stack : List Open
  last : Option (String × Nat)
  out : List Span
deriving Repr, DecidableEq

/-- Whether lastAutoClosed is not empty and lastAutoClosed.tag is `n` (HandleEndTag, steps 3.a.i and
    3.b, sec-closed-by-end-tag). -/
def named (last : Option (String × Nat)) (n : String) : Bool := last.any (·.1 == n)

/-- **HandleStartTag(stack, name)** (sec-closed-by-end-tag). -/
def handleStartTag (s : St) (name : String) : St :=
  match s.stack with
  | .element true p sp :: stack =>
    if closesByStartTag p name then
      { stack, last := some (p, stack.length), out := s.out ++ [sp] }
    else s
  | _ => s

/-- HandleEndTag(stack, name), steps 2 to 4 (sec-closed-by-end-tag): the elements for which the
    warning is emitted, innermost first, and the stack without the element that the end tag closes. -/
def closeTo (last : Option (String × Nat)) (name : String) :
    List Open → Except CloseError (List Span × List Open)
  | .element regular p sp :: stack =>
    if p == name then .ok ([], stack)
    else if regular then
      match closeTo last name stack with
      | .ok (ws, stack') => .ok ((if named last name then [] else [sp]) ++ ws, stack')
      | .error e => .error e
    else .error (if named last name then .autoclosed else .invalid)
  | _ => .error (if named last name then .autoclosed else .invalid)

/-- **HandleEndTag(stack, name)** (sec-closed-by-end-tag), without step 1, which is about the names of
    void elements: no accepted source text has such an end tag (markup.void.end-tag). -/
def handleEndTag (s : St) (name : String) : Except CloseError St :=
  match closeTo s.last name s.stack with
  | .ok (ws, stack) => .ok
      { stack, last := if s.last.any (fun l => stack.length < l.2) then none else s.last,
        out := s.out ++ ws }
  | .error e => .error e

/-- What the machine reads (sec-closed-by-end-tag): a start tag, with whether its element is a regular
    element and whether it becomes an open node; an end tag; the beginning and the end of a fragment
    of a block. -/
inductive Tag where
  | start (name : String) (regular : Bool) (span : Span) (opens : Bool)
  | stop (name : String)
  | enter
  | leave
deriving Repr, DecidableEq

/-- One tag (sec-closed-by-end-tag). After HandleStartTag, the new element is put on the stack. -/
def step (s : St) : Tag → Except CloseError St
  | .start name regular span opens =>
    let s := handleStartTag s name
    .ok (if opens then { s with stack := .element regular name span :: s.stack } else s)
  | .stop name => handleEndTag s name
  | .enter => .ok { s with stack := .other :: s.stack }
  | .leave => match s.stack with
    | .other :: stack => .ok { s with stack }
    | _ => .error .unclosed

/-- A sequence of tags, from left to right (sec-closed-by-end-tag). -/
def run (s : St) : List Tag → Except CloseError St
  | [] => .ok s
  | t :: ts => match step s t with
    | .ok s => run s ts
    | .error e => .error e

/-- The state before the first tag: only the root is open (sec-closed-by-end-tag). -/
def start : St := ⟨[.other], none, []⟩

/-! ## The tags of a template -/

/-- Whether the start tag of an element makes it an open node, until its end tag or until it is
    closed implicitly (sec-elements-syntax): not a void or self-closing element, and not a nested raw
    text element or a `textarea`, which is read as a whole (sec-raw-text-elements). Only a regular
    element is closed implicitly. -/
def opens (e : Element) : Bool :=
  !readWhole e && (e.ending == .endTag || e.ending == .implicit && e.form == .regular)

/-- The tags of a node, from the tags of its fragments (sec-closed-by-end-tag). An element that is
    closed implicitly has no end tag. -/
def nodeTags (anc : List Anc) (n : Node) (content : List (List Tag)) : List Tag :=
  match n with
  | .element e =>
    .start e.name (isRegular anc e) e.span (opens e) ::
      (if opens e then content.flatten ++ (if e.ending == .endTag then [.stop e.name] else []) else [])
  | _ => content.flatMap fun ts => .enter :: ts ++ [.leave]

/-- **The tags of the nodes of a fragment in source order** (sec-closed-by-end-tag), below the
    constructs `anc`. -/
def tags (anc : List Anc) : List Node → List Tag
  | [] => []
  | n :: ns =>
    nodeTags anc n ((childFragments n).attach.map fun f => tags (ancOf n :: anc) f.1) ++ tags anc ns
termination_by ns => sizeOf ns
decreasing_by
  · have := childFragments_size f.2
    simp; omega
  · simp; omega

/-- **The machine on a component** (sec-closed-by-end-tag). -/
def closing (c : Component) : Except CloseError St := run start (tags [] c.fragment)

/-! ## What the grammar guarantees -/

/-- A regular element without its own end tag, that a tag closes implicitly
    (sec-implicitly-closed-elements). -/
def Implicit (e : Element) : Prop := e.form = .regular ∧ e.ending = .implicit

/-- A fragment of the template (sec-fragments-syntax). -/
def Frag (c : Component) (l : List Node) : Prop := ∃ anc, FragAt c anc l

/-- **The implicitly closed elements of a component** (sec-implicitly-closed-elements), in terms of
    the source text `src` and the abstract syntax. -/
structure Closing (src : String) (c : Component) : Prop where
  /-- an element that does not become an open node has no nested tags and is not closed implicitly -/
  leaf : ∀ {l e}, Frag c l → .element e ∈ l → opens e = false →
    ¬ Implicit e ∧ ∀ n ∈ e.children, (∃ t, n = .text t) ∨ ∃ t, n = .expressionTag t
  /-- html.autoclose.start-tag, html.autoclose.end-tag: an implicitly closed element is followed by the
      element whose start tag closes it, which then closes no element inside it, or it is the last
      node of its fragment -/
  next : ∀ {l1 e l2}, Frag c (l1 ++ .element e :: l2) → Implicit e →
    (∃ f l3, l2 = .element f :: l3 ∧ closesByStartTag e.name f.name = true ∧
      ∀ l e', e.children = l ++ [.element e'] → ¬ Implicit e') ∨ l2 = []
  /-- an implicitly closed element that is the last node of a fragment is in the content of an
      element, which its end tag closes, or the end tag of an element around it -/
  tail : ∀ {l p f l1 e}, Frag c l → p ∈ l → f ∈ childFragments p → f = l1 ++ [.element e] → Implicit e →
    e.name ≠ endTagName src e.span.stop ∧ ∃ q, p = .element q ∧
      ((q.ending = .endTag ∧ endTagName src e.span.stop = q.name) ∨
        (Implicit q ∧ endTagName src e.span.stop = endTagName src q.span.stop))
  /-- html.autoclose.unclosed: no element is open at the end of the source text -/
  root : ∀ {l1 e}, c.fragment = l1 ++ [.element e] → ¬ Implicit e
  /-- html.autoclose.direct-only: a start tag that would close an element is in its content only
      directly after a child that it closed -/
  inner : ∀ {l p l1 f l2}, Frag c l → .element p ∈ l → p.form = .regular → opens p = true →
    p.children = l1 ++ .element f :: l2 → closesByStartTag p.name f.name = true →
    ∃ l3 e, l1 = l3 ++ [.element e] ∧ Implicit e

/-! ## The simulation -/

theorem run_append (ts us : List Tag) (s : St) :
    run s (ts ++ us) = match run s ts with
      | .ok s => run s us
      | .error e => .error e := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.cons_append, run]
    cases step s t with
    | ok s => exact ih s
    | error e => rfl

/-- The elements `P` on the top of the stack are regular and have other names than `N`: an end tag
    with the name `N` closes them all (html.autoclose.end-tag). -/
def Pending (P : List Open) (N : String) : Prop :=
  ∀ o ∈ P, ∃ m sp, o = .element true m sp ∧ m ≠ N

/-- The span of an entry. -/
def Open.at : Open → Span
  | .element _ _ sp => sp
  | .other => noSpan

/-- **An end tag closes the elements above its own element** (html.autoclose.end-tag,
    html.autoclose.warning-end): the warning is emitted for each of them, unless the end tag names
    the element most recently closed by a start tag. -/
theorem closeTo_pending {last : Option (String × Nat)} {N : String} {P : List Open} (hP : Pending P N)
    (r : Bool) (sp : Span) (stk : List Open) :
    closeTo last N (P ++ .element r N sp :: stk) =
      .ok (if named last N then [] else P.map Open.at, stk) := by
  induction P with
  | nil => simp [closeTo]
  | cons o P ih =>
    obtain ⟨m, sp', rfl, hm⟩ := hP o List.mem_cons_self
    have ih := ih fun o ho => hP o (List.mem_cons_of_mem _ ho)
    have hm : (m == N) = false := by simpa using hm
    simp only [List.cons_append, closeTo, hm, ih, Bool.false_eq_true, ite_false, ite_true]
    cases named last N <;> simp [Open.at]

/-- The state after HandleStartTag for the first node of a list, if it is an element. -/
def entered (s : St) : List Node → St
  | .element f :: _ => handleStartTag s f.name
  | _ => s

/-- The state in which the top of the stack is no regular element. -/
theorem entered_other {s : St} {stk : List Open} (h : s.stack = .other :: stk) (ns : List Node) :
    entered s ns = s := by
  unfold entered
  split
  · unfold handleStartTag; rw [h]
  · rfl

theorem autoClosed_leaf (src : String) (depth : Nat) (last : Option (String × Nat)) : ∀ (l : List Node),
    (∀ n ∈ l, (∃ t, n = .text t) ∨ ∃ t, n = .expressionTag t) → autoClosed src depth last l = ([], last) := by
  intro l
  induction l with
  | nil => intro _; rw [autoClosed]
  | cons n l ih =>
    intro h
    have ih := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
    rw [autoClosed]
    rcases h n List.mem_cons_self with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [childFragments, ih]

/-- The last node of a fragment is an implicitly closed element, and the end tag that follows it has
    the name `N`. -/
def EndsAt (src : String) (ns : List Node) (N : String) : Prop :=
  ∃ l e, ns = l ++ [.element e] ∧ Implicit e ∧ endTagName src e.span.stop = N

/-- The warnings for the elements `P` when an end tag with the name `N` closes them. -/
def pendingWarnings (last : Option (String × Nat)) (N : String) (P : List Open) : List Span :=
  if named last N then [] else P.map Open.at

/-- The result of the machine on the tags of `ns` from the state `s`, compared with the result `r` of
    `autoClosed`: the elements `P` that are still open are those that the next end tag closes, and
    `autoClosed` has their warnings already. -/
def Agrees (src : String) (anc : List Anc) (s0 s : St) (ns : List Node)
    (r : List Span × Option (String × Nat)) : Prop :=
  ∃ P N ws, run s (tags anc ns) = .ok ⟨P ++ s0.stack, r.2, s0.out ++ ws⟩ ∧ Pending P N ∧
    (P = [] ∨ EndsAt src ns N) ∧ r.1 = ws ++ pendingWarnings r.2 N P

/-- What `autoClosed` adds for the node `n` itself, when the next node of the fragment is the first
    of `ns` (sec-closed-by-end-tag). -/
def ownWarnings (src : String) (depth : Nat) (last1 : Option (String × Nat)) (n : Node) (ns : List Node) :
    List Span × Option (String × Nat) :=
  match n with
  | .element e =>
    match e.ending with
    | .endTag => ([], if !readWhole e && last1.any (fun l => depth < l.2) then none else last1)
    | .implicit =>
      if e.form == .regular && (match ns.head? with
          | some (.element f) => some f.name
          | _ => none).any (closesByStartTag e.name) then
        ([e.span], some (e.name, depth))
      else
        (if e.form == .regular && !last1.any (·.1 == endTagName src e.span.stop) then [e.span] else [], last1)
    | _ => ([], last1)
  | _ => ([], last1)

/-- The fragments of a node, one after the other, as `autoClosed` reads them. -/
def innerClosed (src : String) (depth : Nat) (last : Option (String × Nat)) (fs : List (List Node)) :
    List Span × Option (String × Nat) :=
  fs.foldl (fun a f => (a.1 ++ (autoClosed src depth a.2 f).1, (autoClosed src depth a.2 f).2)) ([], last)

theorem autoClosed_cons (src : String) (depth : Nat) (last : Option (String × Nat)) (n : Node) (ns : List Node) :
    autoClosed src depth last (n :: ns) =
      let i := innerClosed src (depth + 1) last (childFragments n)
      let o := ownWarnings src depth i.2 n ns
      let r := autoClosed src depth o.2 ns
      (i.1 ++ o.1 ++ r.1, r.2) := by
  rw [autoClosed]
  have h : innerClosed src (depth + 1) last (childFragments n) =
      (childFragments n).attach.foldl (fun a f =>
        (a.1 ++ (autoClosed src (depth + 1) a.2 f.1).1, (autoClosed src (depth + 1) a.2 f.1).2)) ([], last) := by
    unfold innerClosed
    conv => lhs; rw [← List.attach_map_subtype_val (childFragments n)]
    rw [List.foldl_map]
  rw [h]
  rfl

theorem inner_cons (src : String) (depth : Nat) (last : Option (String × Nat)) (f : List Node) (fs : List (List Node)) :
    innerClosed src depth last (f :: fs) =
      let a := autoClosed src depth last f
      let r := innerClosed src depth a.2 fs
      (a.1 ++ r.1, r.2) := by
  have key : ∀ (fs : List (List Node)) (ws : List Span) (last : Option (String × Nat)),
      fs.foldl (fun a f => (a.1 ++ (autoClosed src depth a.2 f).1, (autoClosed src depth a.2 f).2)) (ws, last) =
        (ws ++ (innerClosed src depth last fs).1, (innerClosed src depth last fs).2) := by
    intro fs
    induction fs with
    | nil => intro ws last; simp [innerClosed]
    | cons f fs ih =>
      intro ws last
      rw [List.foldl_cons, ih]
      conv => rhs; unfold innerClosed; rw [List.foldl_cons, ih]
      simp
  show List.foldl _ _ _ = _
  rw [List.foldl_cons, key]
  simp

/-- The tags of a fragment of a block. -/
def blockTags (anc : List Anc) (fs : List (List Node)) : List Tag :=
  fs.flatMap fun f => .enter :: tags anc f ++ [.leave]

theorem tags_cons (anc : List Anc) (n : Node) (ns : List Node) :
    tags anc (n :: ns) = nodeTags anc n ((childFragments n).map (tags (ancOf n :: anc))) ++ tags anc ns := by
  rw [tags]
  congr 2
  conv => rhs; rw [← List.attach_map_subtype_val (childFragments n), List.map_map]
  rfl

theorem tags_element (anc : List Anc) (e : Element) (ns : List Node) :
    tags anc (.element e :: ns) =
      .start e.name (isRegular anc e) e.span (opens e) ::
        ((if opens e then tags (ancOf (.element e) :: anc) e.children ++
          (if e.ending == .endTag then [.stop e.name] else []) else []) ++ tags anc ns) := by
  rw [tags_cons]
  simp [nodeTags, childFragments]

theorem tags_block (anc : List Anc) {n : Node} (ns : List Node) (hn : ∀ e, n ≠ .element e) :
    tags anc (n :: ns) = blockTags (ancOf n :: anc) (childFragments n) ++ tags anc ns := by
  rw [tags_cons]
  unfold blockTags
  cases n with
  | element e => exact absurd rfl (hn e)
  | _ => simp [nodeTags, List.flatMap_map]

/-! ### One fragment -/

variable {src : String} {c : Component}

/-- Every element of the template that is closed implicitly is a regular element as ClassifyElement
    defines it (sec-classifyelement). The process of html.autoclose.end-tag-error stops at a title
    element or a legacy slot element, so a component without this property is rejected. -/
def RegularImplicit (c : Component) : Prop :=
  ∀ anc l e, FragAt c anc l → .element e ∈ l → Implicit e → isRegular anc e = true

/-- The top of the stack is the innermost open node around a fragment `f` of the node `p`. -/
def Top (anc : List Anc) (p : Option Node) (stk : List Open) : Prop :=
  ∃ stk', match p with
    | some (.element e) => stk = .element (isRegular anc e) e.name e.span :: stk' ∧ opens e = true
    | _ => stk = .other :: stk'

/-- What the simulation knows of a fragment: it is that of the root (`none`) or of the node `p`. -/
inductive Of (c : Component) : List Anc → Option Node → List Node → Prop
  | root : Of c [] none c.fragment
  | inside {anc l n f} : FragAt c anc l → n ∈ l → f ∈ childFragments n → Of c anc (some n) f

theorem Of.frag {anc : List Anc} {p : Option Node} {l : List Node} (h : Of c anc p l) : ∃ anc', FragAt c anc' l := by
  cases h with
  | root => exact ⟨_, .root⟩
  | inside h1 h2 h3 => exact ⟨_, .inside h1 h2 h3⟩

/-- HandleStartTag does nothing for a node of a fragment that does not follow an implicitly closed
    element (html.autoclose.direct-only). -/
theorem entered_same (H : Closing src c) {anc : List Anc} {p : Option Node} {l1 ns : List Node}
    (hl : Of c anc p (l1 ++ ns)) {s : St} (ht : Top anc p s.stack)
    (hp : ∀ l3 e, l1 = l3 ++ [.element e] → ¬ Implicit e) : entered s ns = s := by
  obtain ⟨stk, ht⟩ := ht
  generalize hf : l1 ++ ns = f0 at hl
  cases hl with
  | root => exact entered_other ht ns
  | @inside anc l n f h1 h2 h3 =>
    cases n with
    | element q =>
      obtain ⟨ht, ho⟩ := ht
      cases ns with
      | nil => rfl
      | cons m ns =>
        cases m with
        | element g =>
          simp only [entered, handleStartTag, ht]
          cases hr : isRegular anc q with
          | false => rfl
          | true =>
            simp only
            split
            · rename_i hc
              have hr : q.form = .regular := by
                have : (q.form == .regular) = true := by
                  unfold isRegular at hr; simp only [Bool.and_eq_true] at hr; exact hr.1.1
                cases hq : q.form <;> rw [hq] at this <;> first | rfl | exact absurd this (by decide) | skip
                rename_i k; cases k <;> exact absurd this (by decide)
              obtain ⟨l3, e, h, hi⟩ := H.inner ⟨_, h1⟩ h2 hr ho ((List.mem_singleton.mp h3).symm.trans hf.symm) hc
              exact absurd hi (hp _ _ h)
            · rfl
        | _ => rfl
    | _ => exact entered_other ht ns

/-- The constructs around the nodes of a fragment, from those around its owner. -/
def around (anc : List Anc) : Option Node → List Anc
  | none => anc
  | some n => ancOf n :: anc

theorem Of.around {anc : List Anc} {p : Option Node} {l : List Node} (h : Of c anc p l) :
    FragAt c (around anc p) l := by
  cases h with
  | root => exact .root
  | inside h1 h2 h3 => exact .inside h1 h2 h3

theorem form_beq {f : ElementForm} : (f == .regular) = true ↔ f = .regular := by
  cases f with
  | special k => cases k <;> simp <;> decide
  | _ => simp <;> decide

theorem regular_beq : (ElementForm.regular == ElementForm.regular) = true := rfl

theorem ending_beq {a b : ElementEnd} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp <;> decide

theorem opens_eq {e : Element} (h : opens e = true) :
    readWhole e = false ∧ (e.ending = .endTag ∨ Implicit e) := by
  unfold opens at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ending_beq, form_beq] at h
  exact ⟨h.1, h.2.imp id fun h => ⟨h.2, h.1⟩⟩

/-- An element that does not become an open node has no warning and leaves lastAutoClosed. -/
theorem own_leaf {src : String} {depth : Nat} {last : Option (String × Nat)} {e : Element} {ns : List Node}
    (h : opens e = false) (hi : ¬ Implicit e) :
    ownWarnings src depth last (.element e) ns = ([], last) := by
  unfold ownWarnings
  unfold opens at h
  cases he : e.ending <;> simp only [he] at h ⊢
  · cases hr : readWhole e with
    | true => simp
    | false => rw [hr] at h; simp at h; exact absurd h.1 (by decide)
  · cases hf : e.form == .regular with
    | false => simp
    | true => exact absurd ⟨form_beq.mp hf, he⟩ hi

theorem run_cons_ok {s s' : St} {t : Tag} (ts : List Tag) (h : step s t = .ok s') :
    run s (t :: ts) = run s' ts := by
  simp only [run, h]

theorem run_append_ok {s s' : St} {ts : List Tag} (us : List Tag) (h : run s ts = .ok s') :
    run s (ts ++ us) = run s' us := by
  rw [run_append, h]

theorem entered_eq (s : St) (e : Element) (ns : List Node) :
    entered s (.element e :: ns) = handleStartTag s e.name := rfl

/-- **The machine on a fragment is `autoClosed`** (sec-closed-by-end-tag): from the state `s`, in
    which the start tag of the first node may still close an element, the machine reads the tags of
    the fragment, and its warnings, together with those of the elements that the following end tag
    closes, are those of `autoClosed`; lastAutoClosed is the same. -/
theorem run_tags (H : Closing src c) (hR : RegularImplicit c) : ∀ (k : Nat) (ns : List Node), sizeOf ns ≤ k →
    ∀ {anc : List Anc} {p : Option Node} {l1 : List Node} {s0 s : St}, Of c anc p (l1 ++ ns) →
      Top anc p s0.stack → entered s ns = s0 →
      Agrees src (around anc p) s0 s ns (autoClosed src s0.stack.length s0.last ns) := by
  intro k
  induction k with
  | zero => intro ns h; cases ns <;> simp at h
  | succ k ih =>
    intro ns hk anc p l1 s0 s hl ht hs
    cases ns with
    | nil =>
      cases hs
      refine ⟨[], "", [], ?_, by simp [Pending], .inl rfl, ?_⟩
      · rw [tags, autoClosed]; simp [run, entered]
      · rw [autoClosed]; simp [pendingWarnings]
    | cons n ns =>
      have hl' : Of c anc p ((l1 ++ [n]) ++ ns) := by simpa using hl
      have hn : n ∈ l1 ++ n :: ns := by simp
      have hns : sizeOf ns ≤ k := by simp at hk; omega
      have hF := hl.around
      -- the rest of the fragment after a node that is not closed implicitly
      have rest : ∀ {last out}, (∀ e, n = .element e → ¬ Implicit e) →
          Agrees src (around anc p) ⟨s0.stack, last, out⟩ ⟨s0.stack, last, out⟩ ns
            (autoClosed src s0.stack.length last ns) := by
        intro last out hi
        refine ih ns hns hl' ht (entered_same H hl' ht ?_)
        intro l3 e h
        obtain ⟨-, h⟩ := List.append_inj' h rfl
        exact hi e (List.cons.inj h).1
      rw [autoClosed_cons]
      by_cases he : ∃ e, n = .element e
      · obtain ⟨e, rfl⟩ := he
        rw [entered_eq] at hs
        simp only [childFragments, innerClosed, List.foldl_cons, List.foldl_nil, List.nil_append]
        cases ho : opens e with
        | false =>
          obtain ⟨hi, hc⟩ := H.leaf ⟨_, hF⟩ hn ho
          rw [autoClosed_leaf _ _ _ _ hc]
          simp only [own_leaf ho hi, List.nil_append]
          obtain ⟨P, N, ws, h1, h2, h3, h4⟩ := rest (last := s0.last) (out := s0.out) (by
            intro e' he; cases he; exact hi)
          refine ⟨P, N, ws, ?_, h2, h3.imp id ?_, h4⟩
          · rw [tags_element, ho, run_cons_ok (s' := s0) _ (by simp [step, hs])]
            exact h1
          · rintro ⟨l, e', rfl, h⟩; exact ⟨.element e :: l, e', rfl, h⟩
        | true =>
          obtain ⟨hw, hend⟩ := opens_eq ho
          have hc : Of c (around anc p) (some (.element e)) ([] ++ e.children) :=
            .inside hF hn List.mem_cons_self
          have hck : sizeOf e.children ≤ k := by
            have := childFragments_size (n := .element e) (f := e.children) List.mem_cons_self
            simp at hk this; omega
          have htop : Top (around anc p) (some (.element e))
              (Open.element (isRegular (around anc p) e) e.name e.span :: s0.stack) := ⟨_, rfl, ho⟩
          have hin := ih e.children hck (s0 := ⟨.element (isRegular (around anc p) e) e.name e.span :: s0.stack, s0.last, s0.out⟩)
            hc htop (entered_same H hc htop (by simp))
          obtain ⟨P, N, ws, h1, h2, h3, h4⟩ := hin
          simp only [List.length_cons] at h1 h4
          generalize autoClosed src (s0.stack.length + 1) s0.last e.children = r at h1 h4 ⊢
          have hrun : ∀ us, run s (.start e.name (isRegular (around anc p) e) e.span (opens e) ::
              (tags (around (around anc p) (some (.element e))) e.children ++ us)) =
              run ⟨P ++ .element (isRegular (around anc p) e) e.name e.span :: s0.stack, r.2, s0.out ++ ws⟩ us := by
            intro us
            rw [run_cons_ok (s' := ⟨.element (isRegular (around anc p) e) e.name e.span :: s0.stack, s0.last, s0.out⟩) _
              (by simp [step, hs, ho])]
            exact run_append_ok _ h1
          rw [ho] at hrun
          rcases hend with hend | hi
          · -- its own end tag
            have hN : P = [] ∨ N = e.name := by
              refine h3.imp id ?_
              rintro ⟨l, e', h5, h6, rfl⟩
              obtain ⟨-, q, hq, ⟨-, h7⟩ | ⟨h7, -⟩⟩ := H.tail ⟨_, hF⟩ hn List.mem_cons_self h5 h6
              · cases hq; exact h7
              · cases hq; rw [h7.2] at hend; cases hend
            have hclose : closeTo r.2 e.name (P ++ .element (isRegular (around anc p) e) e.name e.span :: s0.stack) =
                .ok (pendingWarnings r.2 N P, s0.stack) := by
              rcases hN with rfl | rfl
              · rw [closeTo_pending (by simp [Pending])]; simp [pendingWarnings]
              · exact closeTo_pending h2 _ _ _
            have hown : ownWarnings src s0.stack.length r.2 (.element e) ns =
                ([], if r.2.any (fun l => s0.stack.length < l.2) then none else r.2) := by
              simp [ownWarnings, hend, hw]
            have hni : ∀ e', Node.element e = .element e' → ¬ Implicit e' := by
              intro e' h h'; cases h; rw [h'.2] at hend; cases hend
            obtain ⟨P', N', ws', h5, h6, h7, h8⟩ := rest
              (last := if r.2.any (fun l => s0.stack.length < l.2) then none else r.2)
              (out := s0.out ++ r.1) hni
            simp only [hown]
            refine ⟨P', N', r.1 ++ ws', ?_, h6, h7.imp id ?_, ?_⟩
            · rw [tags_element]
              simp only [ho, ite_true, hend, show (ElementEnd.endTag == ElementEnd.endTag) = true from rfl,
                List.append_assoc]
              rw [show ancOf (.element e) :: around anc p = around (around anc p) (some (.element e)) from rfl, hrun]
              rw [List.singleton_append, run_cons_ok (s' := ⟨s0.stack, if r.2.any (fun l => s0.stack.length < l.2) then none else r.2, s0.out ++ r.1⟩) _
                (by simp only [step, handleEndTag, hclose, h4, List.append_assoc]), h5]
              simp
            · rintro ⟨l, e', rfl, h⟩; exact ⟨.element e :: l, e', rfl, h⟩
            · simp [h8]
          · have hrg := hR _ _ _ hF hn hi
            have hne : (e.ending == .endTag) = false := by rw [hi.2]; decide
            rcases H.next ⟨_, hF⟩ hi with ⟨f, l3, rfl, hcl, hno⟩ | rfl
            · -- the start tag of the next node
              have hP : P = [] := by
                rcases h3 with h3 | ⟨l, e', h5, h6, -⟩
                · exact h3
                · exact absurd h6 (hno _ _ h5)
              subst hP
              have hown : ownWarnings src s0.stack.length r.2 (.element e) (.element f :: l3) =
                  ([e.span], some (e.name, s0.stack.length)) := by
                simp [ownWarnings, hi.2, hi.1, hcl, regular_beq]
              have hr : r.1 = ws := by rw [h4]; simp [pendingWarnings]
              obtain ⟨P', N', ws', h5, h6, h7, h8⟩ := ih (.element f :: l3) hns
                (s0 := ⟨s0.stack, some (e.name, s0.stack.length), s0.out ++ r.1 ++ [e.span]⟩)
                (s := ⟨.element (isRegular (around anc p) e) e.name e.span :: s0.stack, r.2, s0.out ++ ws⟩) hl' ht
                (by simp [entered, handleStartTag, hrg, hcl, hr])
              simp only [hown]
              refine ⟨P', N', r.1 ++ [e.span] ++ ws', ?_, h6, h7.imp id ?_, ?_⟩
              · rw [tags_element]
                simp only [ho, ite_true, hne, Bool.false_eq_true, ite_false, List.append_nil]
                rw [show ancOf (.element e) :: around anc p = around (around anc p) (some (.element e)) from rfl, hrun]
                rw [List.nil_append, h5]
                simp
              · rintro ⟨l, e', h, h'⟩; exact ⟨.element e :: l, e', by rw [h]; rfl, h'⟩
              · simp [h8]
            · -- the end tag of an element around it
              have hown : ownWarnings src s0.stack.length r.2 (.element e) [] =
                  (if named r.2 (endTagName src e.span.stop) then [] else [e.span], r.2) := by
                simp only [ownWarnings, hi.2, hi.1, List.head?_nil, Option.any_none, Bool.and_false, named,
                  regular_beq, Bool.true_and]
                by_cases hx : r.2.any (·.1 == endTagName src e.span.stop) = true <;> simp [hx]
              have hN : P = [] ∨ N = endTagName src e.span.stop := by
                refine h3.imp id ?_
                rintro ⟨l, e', h5, h6, rfl⟩
                obtain ⟨-, q, hq, ⟨h7, -⟩ | ⟨-, h7⟩⟩ := H.tail ⟨_, hF⟩ hn List.mem_cons_self h5 h6
                · cases hq; rw [hi.2] at h7; cases h7
                · cases hq; exact h7
              have hname : e.name ≠ endTagName src e.span.stop := by
                generalize hg : l1 ++ [Node.element e] = g at hl
                cases hl with
                | root => exact absurd hi (H.root hg.symm)
                | inside a1 a2 a3 => exact (H.tail ⟨_, a1⟩ a2 a3 hg.symm hi).1
              refine ⟨P ++ [.element true e.name e.span], endTagName src e.span.stop, ws, ?_, ?_,
                .inr ⟨[], e, rfl, hi, rfl⟩, ?_⟩
              · rw [tags_element, tags]
                simp only [ho, ite_true, hne, Bool.false_eq_true, ite_false]
                rw [show ancOf (.element e) :: around anc p = around (around anc p) (some (.element e)) from rfl,
                  List.append_assoc, hrun, hown, autoClosed]
                simp [run, hrg]
              · intro o ho
                rcases List.mem_append.mp ho with ho | ho
                · rcases hN with rfl | rfl
                  · cases ho
                  · exact h2 o ho
                · cases List.mem_singleton.mp ho; exact ⟨_, _, rfl, hname⟩
              · simp only [hown, autoClosed, h4, pendingWarnings]
                rcases hN with rfl | rfl <;> cases named r.2 (endTagName src e.span.stop) <;> simp [Open.at]
      · -- a node that is not an element
        have he : ∀ e, n ≠ .element e := fun e h => he ⟨e, h⟩
        have hs' : s = s0 := by
          rw [← hs]; unfold entered
          split
          · rename_i h; exact absurd (List.cons.inj h).1 (he _)
          · rfl
        subst hs'
        have hown : ∀ last, ownWarnings src s.stack.length last n ns = ([], last) := by
          intro last
          unfold ownWarnings
          split
          · exact absurd rfl (he _)
          · rfl
        have blocks : ∀ (fs : List (List Node)), (∀ f ∈ fs, f ∈ childFragments n) → ∀ (last : Option (String × Nat)) (out : List Span),
            run ⟨s.stack, last, out⟩ (blockTags (ancOf n :: around anc p) fs) =
              .ok ⟨s.stack, (innerClosed src (s.stack.length + 1) last fs).2,
                out ++ (innerClosed src (s.stack.length + 1) last fs).1⟩ := by
          intro fs
          induction fs with
          | nil => intro _ last out; simp [blockTags, run, innerClosed]
          | cons f fs ih2 =>
            intro hfs last out
            have hf := hfs f List.mem_cons_self
            have hfk : sizeOf f ≤ k := by
              have := childFragments_size hf
              simp at hk; omega
            have hO : Of c (around anc p) (some n) ([] ++ f) := .inside hF hn hf
            have htop : Top (around anc p) (some n) (Open.other :: s.stack) := by
              refine ⟨s.stack, ?_⟩
              cases n with
              | element e => exact absurd rfl (he e)
              | _ => rfl
            obtain ⟨P, N, ws, h1, h2, h3, h4⟩ := ih f hfk (s0 := ⟨.other :: s.stack, last, out⟩) hO htop
              (entered_same H hO htop (by simp))
            have hP : P = [] := by
              rcases h3 with h3 | ⟨l, e', h5, h6, -⟩
              · exact h3
              · obtain ⟨-, q, hq, -⟩ := H.tail ⟨_, hF⟩ hn hf h5 h6
                exact absurd hq (he q)
            subst hP
            simp only [List.length_cons, List.nil_append] at h1 h4
            have hr : (autoClosed src (s.stack.length + 1) last f).1 = ws := by rw [h4]; simp [pendingWarnings]
            simp only [inner_cons, hr]
            unfold blockTags
            rw [List.flatMap_cons, List.append_assoc, List.cons_append,
              run_cons_ok (s' := ⟨.other :: s.stack, last, out⟩) _ rfl,
              run_append_ok _ (show run _ (tags (ancOf n :: around anc p) f) = _ from h1), List.singleton_append,
              run_cons_ok (s' := ⟨s.stack, (autoClosed src (s.stack.length + 1) last f).2, out ++ ws⟩) _ rfl]
            have := ih2 (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) (autoClosed src (s.stack.length + 1) last f).2 (out ++ ws)
            unfold blockTags at this
            rw [this]; simp
        have hb := blocks (childFragments n) (fun _ h => h) s.last s.out
        generalize innerClosed src (s.stack.length + 1) s.last (childFragments n) = r at hb ⊢
        obtain ⟨P, N, ws, h1, h2, h3, h4⟩ := rest (last := r.2) (out := s.out ++ r.1) (fun e h => absurd h (he e))
        simp only [hown]
        refine ⟨P, N, r.1 ++ ws, ?_, h2, h3.imp id ?_, ?_⟩
        · rw [tags_block _ _ he, run_append_ok _ hb, h1]; simp
        · rintro ⟨l, e', rfl, h⟩; exact ⟨n :: l, e', rfl, h⟩
        · simp [h4]

/-- **The machine of sec-closed-by-end-tag and `autoClosed` agree on a component**: the machine reads
    the tags of the whole template without an error, no element is left open, and its warnings are
    those of `autoClosed`, in the same order. -/
theorem closing_eq (H : Closing src c) (hR : RegularImplicit c) :
    closing c = .ok ⟨[.other], (autoClosed src 1 none c.fragment).2, (autoClosed src 1 none c.fragment).1⟩ := by
  have ht : Top [] none start.stack := ⟨[], rfl⟩
  obtain ⟨P, N, ws, h1, h2, h3, h4⟩ := run_tags H hR _ c.fragment (Nat.le_refl _) (l1 := []) (s0 := start)
    .root ht (entered_other rfl _)
  have hP : P = [] := by
    rcases h3 with h3 | ⟨l, e, h, hi, -⟩
    · exact h3
    · exact absurd hi (H.root h)
  subst hP
  have hr : (autoClosed src 1 none c.fragment).1 = ws := h4.trans (by simp [pendingWarnings])
  show run start (tags [] c.fragment) = _
  rw [hr]
  exact h1

end SvelteStatic.Pkg02Markup06
