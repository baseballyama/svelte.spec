/-
  Annex D.6 (SvelteRender), work package 02-markup-14: customizable `select` elements (sec-customizable-select).

  * `RNode`: the content of a component in one state; `isRich`: whether an element has rich content; `treeL`: the DOM nodes that the
    template describes.
  * `parseL`: what an HTML parser makes of these nodes; a host that does not support elements inside `option` drops them.
  * `createL`: the creation on the client, by HTML templates, and by DOM operations for rich content on such a host; `hydL`: the
    hydration of the parsed server output, which creates rich content anew on such a host.
  * `rich_created`, `rich_hydrated`: html.customizable-select.rich.
  * `SC`, `srun`: a page with a `selectedcontent` element; `selected_clone`, `selected_plain`:
    html.customizable-select.selectedcontent.

  The command `form-controls` runs these definitions.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-02-14.
-/
import SvelteRender.Pkg02Markup14Select

namespace SvelteRender.Pkg02Markup14

open SvelteRender.Pkg11Bindings05 (JsOps Store DNode)
open SvelteRender.Pkg11Bindings06

/-! ## Rich content -/

/-- A node of the content of a component in one state: text of the template, an expression tag with the characters that it shows, a
    regular element, the nodes that a block or a `svelte:boundary` renders, or those of another node: a component, a render tag, an
    html tag, another special element. Comments, const, declaration and debug tags and snippet blocks render nothing and are not
    rich, so the content does not have them. -/
inductive RNode where
  | text (s : String)
  | expr (s : String)
  | el (tag : String) (attrs : List (String × String)) (kids : List RNode)
  | block (kids : List RNode)
  | other (kids : List RNode)

/-- The elements that can have rich content. -/
def isSel (tag : String) : Bool := tag = "select" || tag = "optgroup" || tag = "option"

/-- The elements that the classic content model allows in a `select`, an `optgroup` and an `option`. -/
def classic (tag : String) : List String :=
  if tag = "select" then ["option", "optgroup"] else if tag = "optgroup" then ["option"] else []

/-- Whether a text consists of white space (sec-whitespace). -/
def blank (s : String) : Bool := s.toList.all fun c => c = ' ' || c = '\t' || c = '\n' || c = '\r'

mutual
/-- Whether a node makes the content of the element `tag` rich: another node (`other`), an element that the classic content model
    does not allow, or in a `select` or an `optgroup` a text that is not white space; the search goes through blocks. An expression
    tag never does. -/
def richN (tag : String) : RNode → Bool
  | .text s => tag != "option" && !blank s
  | .expr _ => false
  | .el t _ _ => !(classic tag).contains t
  | .block ks => richL tag ks
  | .other _ => true
/-- Whether one of the nodes makes the content rich. -/
def richL (tag : String) : List RNode → Bool
  | [] => false
  | k :: ks => richN tag k || richL tag ks
end

/-- Whether an element has rich content (sec-customizable-select). -/
def isRich (tag : String) (kids : List RNode) : Bool := isSel tag && richL tag kids

mutual
/-- The DOM nodes that a node of the template describes. -/
def treeN : RNode → List DNode
  | .text s | .expr s => [.text s]
  | .el t as ks => [.el t as (treeL ks)]
  | .block ks => treeL ks
  | .other ks => treeL ks
/-- The DOM nodes that the nodes describe. -/
def treeL : List RNode → List DNode
  | [] => []
  | k :: ks => treeN k ++ treeL ks
end

/-! ## The HTML parser -/

/-- The insertion modes of the HTML parser that matter: outside a `select`, in a `select`, in an `optgroup` or in an `option` of
    one. -/
inductive PCtx where
  | body
  | select
  | optgroup
  | option

/-- Whether the parser keeps an element: a host without support for customizable select elements drops the tags of elements that
    the classic content model does not allow, and keeps their content. -/
def keeps (sup : Bool) (c : PCtx) (t : String) : Bool :=
  sup || (match c with
    | .body => true
    | .select => (classic "select").contains t
    | .optgroup => (classic "optgroup").contains t
    | .option => false)

/-- The mode inside an element. -/
def inner (c : PCtx) (t : String) : PCtx :=
  if t = "select" then .select else
  match c with
  | .body => .body
  | _ => if t = "optgroup" then .optgroup else if t = "option" then .option else .body

mutual
/-- What the parser makes of the HTML of a node (HTML; text next to dropped tags is not merged). -/
def parseN (sup : Bool) (c : PCtx) : DNode → List DNode
  | .text s => [.text s]
  | .el t as ks => if keeps sup c t then [.el t as (parseL sup (inner c t) ks)] else parseL sup c ks
/-- What the parser makes of the HTML of nodes. -/
def parseL (sup : Bool) (c : PCtx) : List DNode → List DNode
  | [] => []
  | k :: ks => parseN sup c k ++ parseL sup c ks
end

/-! ## Creation and hydration -/

mutual
/-- The nodes that the client creates for a node (html.customizable-select.rich). A template is HTML and goes through the parser;
    the content of a block or of another node has a template of its own. On a host without support, rich content also has one, and
    is inserted by DOM operations. -/
def createN (sup : Bool) (c : PCtx) : RNode → List DNode
  | .text s | .expr s => [.text s]
  | .el t as ks =>
    let kids := if isRich t ks && !sup then createL sup .body ks else createL sup (inner c t) ks
    if keeps sup c t then [.el t as kids] else kids
  | .block ks => createL sup .body ks
  | .other ks => createL sup .body ks
/-- The nodes that the client creates for the nodes of a fragment. -/
def createL (sup : Bool) (c : PCtx) : List RNode → List DNode
  | [] => []
  | k :: ks => createN sup c k ++ createL sup c ks
end

mutual
/-- Hydrates a node with the nodes that the parser has created from the server output: the nodes after it and the ones that are
    left, or none for a mismatch (sec-hydration). On a host without support the content of an element with rich content is
    discarded and created anew. -/
def hydN (sup : Bool) : RNode → List DNode → Option (List DNode × List DNode)
  | .text s, .text _ :: ds | .expr s, .text _ :: ds => some ([.text s], ds)
  | .el t as ks, .el t' _ ks' :: ds =>
    if t = t' then
      if isRich t ks && !sup then some ([.el t as (createL sup .body ks)], ds)
      else match hydL sup ks ks' with
        | some (r, []) => some ([.el t as r], ds)
        | _ => none
    else none
  | .block ks, ds => hydL sup ks ds
  | .other ks, ds => hydL sup ks ds
  | _, _ => none
/-- Hydrates the nodes of a fragment. -/
def hydL (sup : Bool) : List RNode → List DNode → Option (List DNode × List DNode)
  | [], ds => some ([], ds)
  | k :: ks, ds => match hydN sup k ds with
    | some (r, ds') => (hydL sup ks ds').map (fun x => (r ++ x.1, x.2))
    | none => none
end

mutual
/-- Whether the parser keeps the elements that a node has at its top, through blocks. -/
def okN (sup : Bool) (c : PCtx) : RNode → Bool
  | .text _ | .expr _ => true
  | .el t _ _ => keeps sup c t
  | .block ks => okL sup c ks
  | .other ks => okL sup c ks
/-- Whether the parser keeps the elements of nodes. -/
def okL (sup : Bool) (c : PCtx) : List RNode → Bool
  | [] => true
  | k :: ks => okN sup c k && okL sup c ks
end

theorem keeps_free {sup : Bool} {c : PCtx} (h : sup = true ∨ c = .body) (t : String) : keeps sup c t = true := by
  unfold keeps; rcases h with h | h <;> subst h
  · rfl
  · simp

mutual
theorem okN_free {sup : Bool} {c : PCtx} (h : sup = true ∨ c = .body) : ∀ n, okN sup c n = true
  | .text _ | .expr _ => by rw [okN]
  | .el t _ _ => by rw [okN]; exact keeps_free h t
  | .block ks => by rw [okN]; exact okL_free h ks
  | .other ks => by rw [okN]; exact okL_free h ks
theorem okL_free {sup : Bool} {c : PCtx} (h : sup = true ∨ c = .body) : ∀ ks, okL sup c ks = true
  | [] => by rw [okL]
  | k :: ks => by rw [okL, okN_free h k, okL_free h ks]; rfl
end

mutual
theorem okN_classic {sup : Bool} {c : PCtx} {tag : String} (h : ∀ t, (classic tag).contains t = true → keeps sup c t = true) :
    ∀ n, richN tag n = false → okN sup c n = true
  | .text _, _ | .expr _, _ => by rw [okN]
  | .el t _ _, hr => by rw [richN] at hr; rw [okN]; exact h t (by simpa using hr)
  | .block ks, hr => by rw [richN] at hr; rw [okN]; exact okL_classic h ks hr
  | .other _, hr => by rw [richN] at hr; cases hr
theorem okL_classic {sup : Bool} {c : PCtx} {tag : String} (h : ∀ t, (classic tag).contains t = true → keeps sup c t = true) :
    ∀ ks, richL tag ks = false → okL sup c ks = true
  | [], _ => by rw [okL]
  | k :: ks, hr => by
    rw [richL, Bool.or_eq_false_iff] at hr
    rw [okL, okN_classic h k hr.1, okL_classic h ks hr.2]; rfl
end

/-- **Content that is not rich survives the parser**: the elements in an element that the parser has kept and that has no rich
    content are kept, on both kinds of hosts. -/
theorem not_rich_ok {sup : Bool} {c : PCtx} {t : String} {ks : List RNode} (hk : keeps sup c t = true)
    (hr : (isRich t ks && !sup) = false) : okL sup (inner c t) ks = true := by
  cases sup with
  | true => exact okL_free (.inl rfl) ks
  | false =>
    have hr' : isRich t ks = false := by simpa using hr
    unfold isRich at hr'
    by_cases h1 : t = "select"
    · subst h1
      refine okL_classic (tag := "select") (fun t h => ?_) ks (by simpa [isSel] using hr')
      unfold inner keeps; simpa using h
    · cases c with
      | body => exact okL_free (.inr (by unfold inner; rw [ite_eq_right h1])) ks
      | select =>
        have h2 : t = "option" ∨ t = "optgroup" := by simpa [keeps, classic] using hk
        rcases h2 with h2 | h2 <;> subst h2
        · exact okL_classic (tag := "option") (fun t h => by simp [classic] at h) ks (by simpa [isSel] using hr')
        · exact okL_classic (tag := "optgroup") (fun t h => by simpa [inner, keeps] using h) ks (by simpa [isSel] using hr')
      | optgroup =>
        have h2 : t = "option" := by simpa [keeps, classic] using hk
        subst h2
        exact okL_classic (tag := "option") (fun t h => by simp [classic] at h) ks (by simpa [isSel] using hr')
      | option => simp [keeps] at hk

mutual
theorem createN_eq (sup : Bool) : ∀ (n : RNode) (c : PCtx), okN sup c n = true → createN sup c n = treeN n
  | .text _, _, _ | .expr _, _, _ => by rw [createN, treeN]
  | .el t as ks, c, h => by
    rw [okN] at h
    rw [createN, treeN]
    rw [ite_eq_left h]
    split
    · rw [createL_eq sup ks .body (okL_free (.inr rfl) ks)]
    · rename_i hr
      rw [createL_eq sup ks (inner c t) (not_rich_ok h (by simpa using hr))]
  | .block ks, _, _ => by rw [createN, treeN, createL_eq sup ks .body (okL_free (.inr rfl) ks)]
  | .other ks, _, _ => by rw [createN, treeN, createL_eq sup ks .body (okL_free (.inr rfl) ks)]
theorem createL_eq (sup : Bool) : ∀ (ks : List RNode) (c : PCtx), okL sup c ks = true → createL sup c ks = treeL ks
  | [], _, _ => by rw [createL, treeL]
  | k :: ks, c, h => by
    rw [okL, Bool.and_eq_true] at h
    rw [createL, treeL, createN_eq sup k c h.1, createL_eq sup ks c h.2]
end

theorem parseL_append (sup : Bool) (c : PCtx) (a b : List DNode) : parseL sup c (a ++ b) = parseL sup c a ++ parseL sup c b := by
  induction a with
  | nil => simp [parseL]
  | cons k ks ih => rw [List.cons_append, parseL, parseL, ih, List.append_assoc]

mutual
theorem hydN_eq (sup : Bool) : ∀ (n : RNode) (c : PCtx) (ds : List DNode), okN sup c n = true →
    hydN sup n (parseL sup c (treeN n) ++ ds) = some (treeN n, ds)
  | .text s, c, ds, _ | .expr s, c, ds, _ => by rw [treeN]; simp [parseL, parseN, hydN]
  | .el t as ks, c, ds, h => by
    rw [okN] at h
    rw [treeN]
    simp only [parseL, parseN, h, ite_true, List.append_nil, List.cons_append, List.nil_append]
    rw [hydN, ite_eq_left rfl]
    split
    · rw [createL_eq sup ks .body (okL_free (.inr rfl) ks)]
    · rename_i hr
      have h1 := hydL_eq sup ks (inner c t) [] (not_rich_ok h (by simpa using hr))
      rw [List.append_nil] at h1
      rw [h1]
  | .block ks, c, ds, h => by
    rw [okN] at h; rw [treeN]
    have h1 := hydL_eq sup ks c ds h
    unfold hydN; exact h1
  | .other ks, c, ds, h => by
    rw [okN] at h; rw [treeN]
    have h1 := hydL_eq sup ks c ds h
    unfold hydN; exact h1
theorem hydL_eq (sup : Bool) : ∀ (ks : List RNode) (c : PCtx) (ds : List DNode), okL sup c ks = true →
    hydL sup ks (parseL sup c (treeL ks) ++ ds) = some (treeL ks, ds)
  | [], c, ds, _ => by rw [treeL]; simp [parseL, hydL]
  | k :: ks, c, ds, h => by
    rw [okL, Bool.and_eq_true] at h
    rw [treeL, parseL_append, List.append_assoc, hydL, hydN_eq sup k c _ h.1]
    dsimp only
    rw [hydL_eq sup ks c ds h.2]; rfl
end

/-- **html.customizable-select.rich**, creation: on both kinds of hosts, the client creates for every content exactly the DOM nodes
    that the template describes, with the elements of rich content inside `select`, `optgroup` and `option`. -/
theorem rich_created (sup : Bool) (ks : List RNode) : createL sup .body ks = treeL ks :=
  createL_eq sup ks .body (okL_free (.inr rfl) ks)

/-- **html.customizable-select.rich**, hydration: on both kinds of hosts, the hydration of what the parser has made of the server
    output succeeds, uses all of it, and gives the same DOM nodes. -/
theorem rich_hydrated (sup : Bool) (ks : List RNode) : hydL sup ks (parseL sup .body (treeL ks)) = some (treeL ks, []) := by
  have h := hydL_eq sup ks .body [] (okL_free (.inr rfl) ks)
  rwa [List.append_nil] at h

mutual
/-- The number of elements among nodes. -/
def elemsN : DNode → Nat
  | .text _ => 0
  | .el _ _ ks => elemsL ks + 1
/-- The number of elements among nodes. -/
def elemsL : List DNode → Nat
  | [] => 0
  | k :: ks => elemsN k + elemsL ks
end

/-- Why the content must be created anew: on a host without support the parser leaves no element at all in an `option` of a `select`,
    whatever its content is. -/
theorem option_stripped (ds : List DNode) : elemsL (parseL false .option ds) = 0 := by
  have happ : ∀ a b, elemsL (a ++ b) = elemsL a + elemsL b := by
    intro a b; induction a with
    | nil => simp [elemsL]
    | cons k ks ih => rw [List.cons_append, elemsL, elemsL, ih]; omega
  have key : ∀ n, (∀ d : DNode, sizeOf d ≤ n → elemsL (parseN false .option d) = 0) ∧
      ∀ ds : List DNode, sizeOf ds ≤ n → elemsL (parseL false .option ds) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨fun d h => by cases d <;> simp at h, fun ds h => by cases ds <;> simp at h⟩
    | succ n ih =>
      constructor
      · intro d h
        cases d with
        | text s => simp [parseN, elemsL, elemsN]
        | el t as ks =>
          rw [parseN, ite_eq_right (by simp [keeps])]
          exact ih.2 ks (by simp at h; omega)
      · intro ds h
        cases ds with
        | nil => simp [parseL, elemsL]
        | cons k ks =>
          simp at h
          rw [parseL, happ, ih.1 k (by omega), ih.2 ks (by omega)]
  exact (key _).2 ds (Nat.le_refl _)

/-! ## selectedcontent -/

/-- A `select` with a `selectedcontent` element: the content of the option with a key in each state, the content that the template
    gives the `selectedcontent` element, and no content. `K` is the type of contents. -/
structure SC (V K : Type) where
  T : SelT V
  cont : Store V → V → K
  own : Store V → K
  empty : K

/-- A page with a `selectedcontent` element: its content, and whether the content of the selected option has changed since the
    runtime has looked. -/
structure SPg (V K : Type) where
  pg : Pg V
  clone : K
  due : Bool

variable {V K : Type}

/-- The key of the selected option. -/
def selKey (os : List (Opt V)) : Option V := (os.find? (·.sel)).map (·.key)

/-- The content of the selected option, or no content. -/
def SC.selCont (C : SC V K) (p : Pg V) : K := match selKey p.st.opts with
  | some k => C.cont p.seen k
  | none => C.empty

section
variable [DecidableEq V] [DecidableEq K]

/-- The page after the mount: a host with support clones the content of the selected option. -/
def smount (sup : Bool) (S : SelOps V) (C : SC V K) (σ : Store V) : SPg V K :=
  let p := mount S C.T σ
  ⟨p, if sup then C.selCont p else C.own σ, false⟩

/-- Whether a step renders the contents again. -/
def Step.renders : Step V → Bool
  | .flush => true
  | .tick => true
  | _ => false

/-- A step. A host with support clones the content of an option when it becomes the selected one, not when its content changes; the
    runtime clones it again in the microtask after such a change. Without support an update changes only what the template gives
    the element. -/
def sstep (sup : Bool) (S : SelOps V) (C : SC V K) (q : SPg V K) (x : Step V) : SPg V K :=
  let p := step S C.T q.pg x
  match sup with
  | false => ⟨p, if x.renders then C.own p.seen else q.clone, false⟩
  | true =>
  let moved : Bool := decide (selKey p.st.opts ≠ selKey q.pg.st.opts)
  let clone := if moved then C.selCont p else q.clone
  let due := !moved && (q.due || decide (C.selCont p ≠ C.selCont q.pg))
  match x with
  | .tick => ⟨p, if due then C.selCont p else clone, false⟩
  | _ => ⟨p, clone, due⟩

/-- A run. -/
def srun (sup : Bool) (S : SelOps V) (C : SC V K) (σ : Store V) (l : List (Step V)) : SPg V K :=
  l.foldl (sstep sup S C) (smount sup S C σ)

theorem srun_append (sup : Bool) (S : SelOps V) (C : SC V K) (σ : Store V) (l : List (Step V)) (x : Step V) :
    srun sup S C σ (l ++ [x]) = sstep sup S C (srun sup S C σ l) x := by unfold srun; rw [List.foldl_append]; rfl

theorem srun_inv {sup : Bool} {S : SelOps V} {C : SC V K} {σ : Store V} (P : SPg V K → Prop) (h0 : P (smount sup S C σ))
    (hs : ∀ q x, P q → P (sstep sup S C q x)) (l : List (Step V)) : P (srun sup S C σ l) := by
  have : ∀ (l : List (Step V)) q, P q → P (l.foldl (sstep sup S C) q) := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun q h => ih _ (hs q x h)
  exact this l _ h0

/-- The rest of the page does not depend on the `selectedcontent` element. -/
theorem srun_page (sup : Bool) (S : SelOps V) (C : SC V K) (σ : Store V) (l : List (Step V)) :
    (srun sup S C σ l).pg = after S C.T σ l := by
  unfold srun after run smount
  have : ∀ (l : List (Step V)) (q : SPg V K), (l.foldl (sstep sup S C) q).pg = l.foldl (step S C.T) q.pg := by
    intro l; induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro q; rw [List.foldl_cons, List.foldl_cons, ih]
      congr 1
      unfold sstep; dsimp only; split
      · rfl
      · split <;> rfl
  rw [this]

/-- **html.customizable-select.selectedcontent**, a host with support: in every run, after changes of the variables, of the options and
    of their contents and after choices of the user, once a tick has run, the content of the `selectedcontent` element is the content
    of the selected option in the current state. -/
theorem selected_clone (S : SelOps V) (C : SC V K) (σ : Store V) (l : List (Step V)) :
    (srun true S C σ (l ++ [.tick])).clone = C.selCont (after S C.T σ (l ++ [.tick])) := by
  have hinv : (srun true S C σ l).due = true ∨ (srun true S C σ l).clone = C.selCont (srun true S C σ l).pg := by
    refine srun_inv (fun q => q.due = true ∨ q.clone = C.selCont q.pg) (.inr rfl) (fun q x h => ?_) l
    unfold sstep; dsimp only
    by_cases hm : selKey (step S C.T q.pg x).st.opts = selKey q.pg.st.opts
    · by_cases hc : C.selCont (step S C.T q.pg x) = C.selCont q.pg
      · cases hd : q.due with
        | true => cases x <;> simp [hm]
        | false =>
          rcases h with h | h
          · rw [hd] at h; cases h
          · cases x <;> (right; simp [hm, hc]; exact h)
      · cases x <;> simp [hm, hc]
    · cases x <;> (right; simp [hm])
  have hp := srun_page true S C σ (l ++ [Step.tick])
  rw [← hp, srun_append]
  generalize srun true S C σ l = q at hinv
  unfold sstep; dsimp only
  by_cases hm : selKey (step S C.T q.pg .tick).st.opts = selKey q.pg.st.opts
  · by_cases hc : C.selCont (step S C.T q.pg .tick) = C.selCont q.pg
    · cases hd : q.due with
      | true => simp [hm]
      | false =>
        rcases hinv with h | h
        · rw [hd] at h; cases h
        · simp [hm, hc]; exact h
    · simp [hm, hc]
  · simp [hm]

/-- **html.customizable-select.selectedcontent**, a host without support: in every run the element has the content that the template
    gives it in the state of the last update, whatever is selected. -/
theorem selected_plain (S : SelOps V) (C : SC V K) (σ : Store V) (l : List (Step V)) :
    (srun false S C σ l).clone = C.own (after S C.T σ l).seen := by
  rw [← srun_page false S C σ l]
  refine srun_inv (fun q => q.clone = C.own q.pg.seen) rfl (fun q x h => ?_) l
  unfold sstep; dsimp only
  cases x <;> first | rfl | exact h

end

end SvelteRender.Pkg02Markup14
