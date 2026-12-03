/-
  Annex D.12 (SvelteElements), area "ce-int": several custom element hosts in one document, with the
  style elements of their components in shared root nodes (sec-custom-elements,
  sec-css-output-injected-client, sec-annex-d-elements-ce-int).

  `XHost` of `ExtCompose.lean` is one element; its `styled` flag says whether the root node of its
  target holds the style element of its component. In a document, that flag is not a property of
  one element: elements without a shadow root render into the tree that contains them, whose root
  node is the document or the shadow root of another element, and AppendStyles
  (sec-css-output-injected-client step 5) adds the style element of a component to that root
  node (the `head` for the document) unless an element added it before, for any element of any
  component; an element with a shadow root has its own root node. `Doc` holds several composed
  hosts, each an element of a class (`Cls`: its component, template slots and whether it has a
  style sheet) with its container (the document or the shadow root of another element), whether
  it is inserted there, and the set of pairs (root node, class) whose style element is in the root
  node. Inserting or removing an element runs connectedCallback or disconnectedCallback for it and
  for the connected elements of its shadow-including subtree, as DOM does (`dstep`); every other
  operation is an operation of one host, run by `xstep` with the `styled` flag of its pair
  (`dstep1`). The log of the document records, in order, the entries of the hosts' logs.

  Main theorems, for every sequence of operations on any hosts from a new document
  (`drun`): the style elements of a root node are, in document order, exactly the classes with a
  style sheet in the order in which an instance of each was first flushed in that root node
  (`doc_style_order`), so each is added at most once per root node (`doc_style_once`), and every
  first run of effects of an instance comes after the style element of its class is in its root
  node, whichever element added it and at whichever creation (`doc_style_before`).

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ce-int).
-/
import SvelteElements.CEIntHost

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.CEInt

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## One step of a host: the shape of its log -/

/-- The entries that one operation of a composed host adds to its log, and its `styled` flag
    (sec-annex-d-elements-ext): either destructions only, with `styled` unchanged; or, at the first
    flush of an instance, the style element when the component has a style sheet and the root node
    does not hold it (AppendStyles step 5), then the first effects of the instance
    (ce.compile.css-before-effects, ce.lifecycle.no-flush). -/
theorem xpost_shape (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V) (h' : Host V)
    (op : XOp V) :
    (∃ ds : List Nat, (xpost C tpl css xs h' op).log = xs.log ++ ds.map XLog.destroyed ∧
        (xpost C tpl css xs h' op).styled = xs.styled) ∨
    (∃ g : Nat, (xpost C tpl css xs h' op).log =
        xs.log ++ ((if css && !xs.styled then [XLog.style] else []) ++ [XLog.effects g]) ∧
        (xpost C tpl css xs h' op).styled = (xs.styled || css)) := by
  obtain ⟨ds, hl⟩ := xlife_log tpl xs h' (xmid xs h' op)
  rw [xmid_log] at hl
  have hs : (xlife tpl xs h' (xmid xs h' op)).styled = xs.styled := by simp
  unfold xpost xfirst
  split
  · rename_i hf
    have hi : h'.inst.isSome = true := ((Bool.and_eq_true _ _).mp hf).2
    obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.mp hi
    have hl0 : (xlife tpl xs h' (xmid xs h' op)).log = xs.log := by
      unfold xlife
      split
      · simp
      · split
        · rename_i _ hd
          simp [hi'] at hd
        · simp
    refine Or.inr ⟨i.gen, ?_, ?_⟩
    · simp only [hl0, hs, hi', Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
        List.append_assoc]
    · simp only [hs]
  · exact Or.inl ⟨ds, hl, hs⟩

/-! ## Documents -/

/-- A class of custom elements of the document (sec-createcustomelementclass): its component (the
    props part, `Comp` and the oracle), the `slot` elements of its template, and whether the
    component has a style sheet injected by `css: 'injected'` (ce.compile.css-injected). -/
structure Cls (V : Type) where
  C : Comp V
  O : Oracle V
  tpl : List SlotEl
  css : Bool

/-- A root node that can hold style elements (sec-css-output-injected-client step 4): the document
    (its `head`), or the shadow root of element `i`. It is also where an element is inserted: in
    the document, or in the shadow root of another element of the document (its container). -/
inductive Root where
  | doc
  | own (i : Nat)
deriving DecidableEq, Repr

/-- The root node of the target of element `i` whose container is `c` (sec-host-connected step 10,
    sec-css-output-injected-client step 4: `getRootNode()` of the target): its own shadow root when
    it has one, otherwise the root node of the tree that contains it, the document or the shadow
    root of another element (the element is connected when its instance is created). -/
def rootOf (i : Nat) (xs : XHost V) (c : Root) : Root := if xs.shadow.isSome then .own i else c

/-- A document with custom elements (sec-annex-d-elements-ce-int): the elements, each with the index
    of its class; the container of each element (the document, or the shadow root of an earlier
    element); whether each element is inserted in its container; the pairs (root node, class)
    whose style element is in the root node; and the log of the document, the entries of the
    elements' logs with the index of the element. -/
structure Doc (V : Type) where
  hosts : List (Nat × XHost V)
  cont : List Root
  placed : List Bool
  styled : List (Root × Nat)
  log : List (Nat × XLog)

/-- The container of element `i`. -/
def contOf (d : Doc V) (i : Nat) : Root := d.cont.getD i .doc

/-- A new document with new elements of the given classes, shadow root configurations and
    containers, none inserted, no style element of a component yet, and an empty log. -/
def Doc.new (hs : List (Nat × ShadowCfg × Root)) : Doc V :=
  { hosts := hs.map fun p => (p.1, XHost.new p.2.1 false), cont := hs.map (·.2.2),
    placed := hs.map fun _ => false, styled := [], log := [] }

/-- An operation of element `i` of the document (sec-annex-d-elements-ce-int): the operation of
    the composed host, whose `styled` flag is that of its root node and class (AppendStyles step 5:
    whether the root node already holds the style element). The style element that the operation
    adds is recorded for the pair. An index without an element does nothing. -/
def dstep1 (cls : Nat → Cls V) (d : Doc V) (i : Nat) (op : XOp V) : Except V (Doc V) :=
  match d.hosts[i]? with
  | none => pure d
  | some (k, xs) => do
    let b := d.styled.contains (rootOf i xs (contOf d i), k)
    let xs' ← xstep (cls k).C (cls k).O (cls k).tpl (cls k).css { xs with styled := b } op
    pure { hosts := d.hosts.set i (k, xs'), cont := d.cont, placed := d.placed,
           styled := if xs'.styled && !b then d.styled ++ [(rootOf i xs (contOf d i), k)] else d.styled,
           log := d.log ++ (xs'.log.drop xs.log.length).map fun e => (i, e) }

/-- Whether element `i` is connected ([DOM](https://dom.spec.whatwg.org/#connected), an external
    standard): it is inserted in its container, and the container is the document or the shadow
    root of a connected element (`f` bounds the depth). -/
def connF (d : Doc V) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, i => d.placed.getD i false && match contOf d i with
    | .doc => true
    | .own j => connF d f j

def isConn (d : Doc V) (i : Nat) : Bool := connF d (d.hosts.length + 1) i

/-- Whether element `k` is in the shadow-including subtree of element `i` (`f` bounds the depth). -/
def underF (d : Doc V) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, k, i => match contOf d k with
    | .doc => false
    | .own p => p == i || underF d f p i

/-- Element `i` and the elements of its shadow-including subtree that are connected in `c`, in
    index order (DOM: the custom element reactions of an insertion or a removal are enqueued for
    the shadow-including inclusive descendants, [DOM insert](https://dom.spec.whatwg.org/#concept-node-insert)
    step 7.7, [DOM remove](https://dom.spec.whatwg.org/#concept-node-remove) step 15). -/
def subtree (d : Doc V) (i : Nat) (c : Doc V) : List Nat :=
  i :: (List.range d.hosts.length).filter fun k => k != i && underF d d.hosts.length k i && isConn c k

/-- The operation `op` on the elements `ks`, in order. -/
def dfold (cls : Nat → Cls V) (op : XOp V) : Doc V → List Nat → Except V (Doc V)
  | d, [] => pure d
  | d, k :: ks => do
    let d' ← dstep1 cls d k op
    dfold cls op d' ks

/-- An operation of a program on element `i` of the document. `connect` inserts the element in its
    container; when that makes it connected, connectedCallback (sec-host-connected) runs for it
    and for the connected elements of its shadow-including subtree. `disconnect` removes it; when
    it was connected, disconnectedCallback (sec-host-disconnected) runs for it and for the elements
    of its subtree that were connected. Any other operation is that of element `i` (`dstep1`). -/
def dstep (cls : Nat → Cls V) (d : Doc V) (i : Nat) (op : XOp V) : Except V (Doc V) :=
  match op with
  | .connect =>
    let d1 := { d with placed := d.placed.set i true }
    if isConn d1 i then dfold cls .connect d1 (subtree d1 i d1) else pure d1
  | .disconnect =>
    let d1 := { d with placed := d.placed.set i false }
    if isConn d i then dfold cls .disconnect d1 (subtree d i d) else pure d1
  | op => dstep1 cls d i op

/-- Run a program of operations on elements of the document. An exception ends the run. -/
def drun (cls : Nat → Cls V) : Doc V → List (Nat × XOp V) → Except V (Doc V)
  | d, [] => pure d
  | d, (i, op) :: ops => do
    let d' ← dstep cls d i op
    drun cls d' ops

/-- The root node and class of element `i`, which no operation changes. -/
def sig (d : Doc V) (i : Nat) : Option (Root × Nat) :=
  d.hosts[i]?.map fun p => (rootOf i p.2 (contOf d i), p.1)

/-! ## Style elements in document order -/

/-- The first occurrences of the elements of a list, in order, after those of `acc`. -/
def firsts : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, x :: l => firsts (if x ∈ acc then acc else acc ++ [x]) l

theorem firsts_append : ∀ (acc a b : List Nat), firsts acc (a ++ b) = firsts (firsts acc a) b
  | _, [], _ => rfl
  | _, _ :: a, b => firsts_append _ a b

theorem mem_firsts : ∀ (acc l : List Nat) (x : Nat), x ∈ firsts acc l ↔ x ∈ acc ∨ x ∈ l
  | acc, [], x => by simp [firsts]
  | acc, y :: l, x => by
    simp only [firsts]
    rw [mem_firsts]
    by_cases hy : y ∈ acc
    · simp only [hy, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hy
        · exact Or.inr h
    · simp only [hy, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem firsts_nodup : ∀ (acc l : List Nat), acc.Nodup → (firsts acc l).Nodup
  | _, [], h => h
  | acc, y :: l, h => by
    simp only [firsts]
    apply firsts_nodup
    split
    · exact h
    · rename_i hy
      rw [List.nodup_append]
      refine ⟨h, by simp, ?_⟩
      intro a ha b hb e; rw [List.mem_singleton] at hb; subst hb; subst e; exact hy ha

theorem firsts_one (acc : List Nat) (x : Nat) :
    firsts acc [x] = if x ∈ acc then acc else acc ++ [x] := rfl

/-- The classes whose style element is added to root node `r`, in the order of the log, which is
    the order of the style elements in the root node (AppendStyles step 5 appends the element to
    the root node, and no step removes it; whether an element added to a shadow root is removed at
    a destruction is implementation-defined, sec-host-disconnected, and the model keeps it). -/
def styleSeq (σ : Nat → Option (Root × Nat)) (r : Root) (log : List (Nat × XLog)) : List Nat :=
  log.filterMap fun p => match p.2, σ p.1 with
    | .style, some (r', k) => if r' = r then some k else none
    | _, _ => none

/-- The classes with a style sheet of the first runs of effects of instances in root node `r`, in
    the order of the log (`effK`), and their first occurrences (`effSeq`): the order in which an
    instance of each class was first flushed in that root node. -/
def effK (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (r : Root) (log : List (Nat × XLog)) :
    List Nat :=
  log.filterMap fun p => match p.2, σ p.1 with
    | .effects _, some (r', k) => if r' = r ∧ css k = true then some k else none
    | _, _ => none

def effSeq (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (r : Root)
    (log : List (Nat × XLog)) : List Nat :=
  firsts [] (effK css σ r log)

/-- The invariant of a document (sec-annex-d-elements-ce-int): every element keeps its root node and
    class (`σ`); a root node holds the style element of a class exactly when an instance of the
    class, which has a style sheet, was flushed in it; and the style elements of every root node
    are, in order, those classes in the order of their first flush there. -/
def DInv (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (d : Doc V) : Prop :=
  (∀ i, sig d i = σ i) ∧ (∀ r k, (r, k) ∈ d.styled ↔ k ∈ effSeq css σ r d.log) ∧
    ∀ r, styleSeq σ r d.log = effSeq css σ r d.log

theorem filterMap_map_pair {β : Type} (f : Nat × XLog → Option β) (i : Nat) (l : List XLog) :
    (l.map fun e => (i, e)).filterMap f = l.filterMap fun e => f (i, e) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, List.filterMap_cons, ih]

theorem styleSeq_append (σ : Nat → Option (Root × Nat)) (r : Root) (a b : List (Nat × XLog)) :
    styleSeq σ r (a ++ b) = styleSeq σ r a ++ styleSeq σ r b := by
  simp [styleSeq, List.filterMap_append]

theorem effSeq_append (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (r : Root)
    (a b : List (Nat × XLog)) :
    effSeq css σ r (a ++ b) = firsts (effSeq css σ r a) (effK css σ r b) := by
  simp [effSeq, effK, List.filterMap_append, firsts_append]

/-- The invariant of the style elements is kept by the entries that one operation of element `i`
    (of class `k`, in root node `r0`) adds to the log (`xpost_shape`); `b` says whether the root
    node held the style element of the class before the operation, and `s'` is the `styled` flag
    after it. -/
theorem inv_entries (css : Nat → Bool) (σ : Nat → Option (Root × Nat))
    (styled : List (Root × Nat)) (log : List (Nat × XLog)) (i k : Nat) (r0 : Root)
    (hσ : σ i = some (r0, k)) (b : Bool) (hb : b = true ↔ k ∈ effSeq css σ r0 log)
    (i2 : ∀ r k, (r, k) ∈ styled ↔ k ∈ effSeq css σ r log)
    (i3 : ∀ r, styleSeq σ r log = effSeq css σ r log)
    (E : List XLog) (s' : Bool)
    (hE : (∃ ds : List Nat, E = ds.map XLog.destroyed ∧ s' = b) ∨
      (∃ g : Nat, E = (if css k && !b then [XLog.style] else []) ++ [XLog.effects g] ∧
        s' = (b || css k))) :
    (∀ r k', (r, k') ∈ (if s' && !b then styled ++ [(r0, k)] else styled) ↔
        k' ∈ effSeq css σ r (log ++ E.map fun e => (i, e))) ∧
      ∀ r, styleSeq σ r (log ++ E.map fun e => (i, e)) =
        effSeq css σ r (log ++ E.map fun e => (i, e)) := by
  rcases hE with ⟨ds, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
  · have e1 : ∀ r, styleSeq σ r ((ds.map XLog.destroyed).map fun e => (i, e)) = [] := by
      intro r; simp [styleSeq, List.filterMap_map, hσ]
    have e2 : ∀ r, effK css σ r ((ds.map XLog.destroyed).map fun e => (i, e)) = [] := by
      intro r; simp [effK, List.filterMap_map, hσ]
    refine ⟨fun r k' => ?_, fun r => ?_⟩
    · simp only [Bool.and_not_self, Bool.false_eq_true, ↓reduceIte, effSeq_append, e2]
      exact i2 r k'
    · rw [styleSeq_append, effSeq_append, e1, e2, List.append_nil, i3]; rfl
  · refine ⟨fun r k' => ?_, fun r => ?_⟩
    · rw [effSeq_append]
      by_cases hrr : r = r0
      · subst hrr
        cases hc : css k <;> cases hbb : b
        · -- no style sheet
          simp only [hc, hbb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            Bool.or_false, Bool.and_self, List.nil_append]
          simp [effK, hσ, hc, firsts, i2]
        · simp only [hc, hbb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Bool.or_false, List.nil_append]
          simp [effK, hσ, hc, firsts, i2]
        · -- the style element is added now
          have hk : k ∉ effSeq css σ r log := fun h => by simpa [hbb] using hb.mpr h
          simp only [hc, hbb, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.or_true,
            List.singleton_append, List.map_cons, List.map_nil]
          simp only [effK, List.filterMap_cons, hσ, hc, and_self, ↓reduceIte, List.filterMap_nil]
          rw [firsts_one]
          simp only [hk, ↓reduceIte, List.mem_append, i2, List.mem_singleton]
          simp
        · have hk : k ∈ effSeq css σ r log := hb.mp hbb
          simp only [hc, hbb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Bool.or_true, List.nil_append, List.map_cons, List.map_nil]
          simp only [effK, List.filterMap_cons, hσ, hc, and_self, ↓reduceIte, List.filterMap_nil]
          rw [firsts_one]
          simp only [hk, ↓reduceIte]
          exact i2 r k'
      · have e2 : effK css σ r (((if css k && !b then [XLog.style] else []) ++
            [XLog.effects g]).map fun e => (i, e)) = [] := by
          split <;> simp [effK, hσ, Ne.symm hrr]
        rw [e2]
        simp only [firsts]
        split
        · rw [List.mem_append, List.mem_singleton, i2]
          simp [Ne.symm hrr, hrr]
        · exact i2 r k'
    · rw [styleSeq_append, effSeq_append, i3]
      by_cases hrr : r = r0
      · subst hrr
        cases hc : css k <;> cases hbb : b
        · simp [styleSeq, effK, hσ, hc, firsts]
        · simp [styleSeq, effK, hσ, hc, firsts]
        · have hk : k ∉ effSeq css σ r log := fun h => by simpa [hbb] using hb.mpr h
          simp only [hc, hbb, Bool.not_false, Bool.and_self, ↓reduceIte, List.singleton_append,
            List.map_cons, List.map_nil]
          simp only [styleSeq, effK, List.filterMap_cons, hσ, hc, and_self, ↓reduceIte,
            List.filterMap_nil]
          rw [firsts_one]
          simp only [hk, ↓reduceIte]
        · have hk : k ∈ effSeq css σ r log := hb.mp hbb
          simp only [hc, hbb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.map_cons, List.map_nil]
          simp only [styleSeq, effK, List.filterMap_cons, hσ, hc, and_self, ↓reduceIte,
            List.filterMap_nil, List.append_nil]
          rw [firsts_one]
          simp only [hk, ↓reduceIte]
      · split <;> simp [styleSeq, effK, hσ, Ne.symm hrr, firsts, effSeq]

theorem dstep1_inv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) (d d' : Doc V) (i : Nat)
    (op : XOp V) (hi : DInv (fun k => (cls k).css) σ d) (h : dstep1 cls d i op = .ok d') :
    DInv (fun k => (cls k).css) σ d' := by
  obtain ⟨i1, i2, i3⟩ := hi
  unfold dstep1 at h
  cases hh : d.hosts[i]? with
  | none => rw [hh] at h; cases h; exact ⟨i1, i2, i3⟩
  | some p =>
    obtain ⟨k, xs⟩ := p
    rw [hh] at h
    simp only [bind, Except.bind] at h
    generalize hb : d.styled.contains (rootOf i xs (contOf d i), k) = b at h
    cases hx : xstep (cls k).C (cls k).O (cls k).tpl (cls k).css { xs with styled := b } op with
    | error e => rw [hx] at h; cases h
    | ok xs' =>
      rw [hx] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h', _, rfl⟩ := xstep_ok hx
      have hσ : σ i = some (rootOf i xs (contOf d i), k) := by rw [← i1 i]; simp [sig, hh]
      have hroot : ∀ c, rootOf i (xpost (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op) c =
          rootOf i xs c := by intro c; simp [rootOf, xpost]
      have hbk : b = true ↔ k ∈ effSeq (fun k => (cls k).css) σ (rootOf i xs (contOf d i)) d.log := by
        rw [← hb, List.contains_iff_mem]; exact i2 _ _
      have hE : ∃ E, (xpost (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op).log =
          xs.log ++ E ∧
          ((∃ ds : List Nat, E = ds.map XLog.destroyed ∧
            (xpost (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op).styled = b) ∨
          (∃ g : Nat, E = (if (cls k).css && !b then [XLog.style] else []) ++ [XLog.effects g] ∧
            (xpost (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op).styled =
              (b || (cls k).css))) := by
        rcases xpost_shape (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op with
          ⟨ds, hl, hs⟩ | ⟨g, hl, hs⟩
        · exact ⟨_, hl, Or.inl ⟨ds, rfl, hs⟩⟩
        · exact ⟨_, hl, Or.inr ⟨g, rfl, hs⟩⟩
      obtain ⟨E, hl, hE⟩ := hE
      have hdrop : (xpost (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op).log.drop
          xs.log.length = E := by rw [hl]; simp
      generalize hs' : (xpost (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op).styled
        = s' at hE
      have := inv_entries (fun k => (cls k).css) σ d.styled d.log i k (rootOf i xs (contOf d i)) hσ b hbk i2 i3
        E s' hE
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [← i1 j]
        unfold sig
        by_cases hj : j = i
        · subst hj
          obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hh
          simp [List.getElem?_set, hlt, hroot, hget, contOf]
        · simp only [contOf]
          rw [List.getElem?_set_ne (Ne.symm hj)]
      · simp only [hdrop]; exact this.1
      · simp only [hdrop]; exact this.2


theorem dinv_placed (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (d : Doc V) (p : List Bool)
    (hi : DInv css σ d) : DInv css σ { d with placed := p } := hi

theorem dfold_inv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) (op : XOp V) :
    ∀ (ks : List Nat) (d d' : Doc V), DInv (fun k => (cls k).css) σ d →
      dfold cls op d ks = .ok d' → DInv (fun k => (cls k).css) σ d'
  | [], d, d', hi, h => by
    simp only [dfold, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hi
  | k :: ks, d, d', hi, h => by
    simp only [dfold] at h
    obtain ⟨d1, h1, h2⟩ := except_bind_ok h
    exact dfold_inv cls σ op ks d1 d' (dstep1_inv cls σ d d1 k op hi h1) h2

theorem dstep_inv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) (d d' : Doc V) (i : Nat)
    (op : XOp V) (hi : DInv (fun k => (cls k).css) σ d) (h : dstep cls d i op = .ok d') :
    DInv (fun k => (cls k).css) σ d' := by
  cases op with
  | connect =>
    simp only [dstep] at h
    split at h
    · exact dfold_inv cls σ _ _ _ _ (dinv_placed _ σ d _ hi) h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact dinv_placed _ σ d _ hi
  | disconnect =>
    simp only [dstep] at h
    split at h
    · exact dfold_inv cls σ _ _ _ _ (dinv_placed _ σ d _ hi) h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact dinv_placed _ σ d _ hi
  | _ => exact dstep1_inv cls σ d d' i _ hi h

theorem drun_inv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) :
    ∀ (ops : List (Nat × XOp V)) (d d' : Doc V), DInv (fun k => (cls k).css) σ d →
      drun cls d ops = .ok d' → DInv (fun k => (cls k).css) σ d'
  | [], d, d', hi, h => by
    simp only [drun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hi
  | (i, op) :: ops, d, d', hi, h => by
    simp only [drun, bind, Except.bind] at h
    cases h1 : dstep cls d i op with
    | error e => rw [h1] at h; cases h
    | ok d1 =>
      rw [h1] at h
      exact drun_inv cls σ ops d1 d' (dstep_inv cls σ d d1 i op hi h1) h

theorem dinv_new (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root)) :
    DInv (fun k => (cls k).css) (sig (Doc.new hs : Doc V)) (Doc.new hs : Doc V) := by
  refine ⟨fun _ => rfl, fun r k => ?_, fun r => ?_⟩
  · simp [Doc.new, effSeq, effK, firsts]
  · simp [Doc.new, effSeq, effK, styleSeq, firsts]

/-- ce.compile.css-injected and css.injected.once, with AppendStyles
    (sec-css-output-injected-client step 5) and ce.lifecycle.no-flush, for several elements of
    several classes in one document: for every program of operations on any of the elements of a
    new document (attribute and property writes, insertions and removals, also of elements in the
    shadow root of another element, microtasks, flushes, listeners and child nodes, in any
    interleaving), the style elements that the components add to a root node (the document's
    `head`, or the shadow root of one element, which also receives the style elements of the
    elements without a shadow root inserted in it) are, in document order, the classes with a
    style sheet in the order in which an instance of each was first flushed with that root node,
    whichever element of the class it was. -/
theorem doc_style_order (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root))
    (ops : List (Nat × XOp V)) (d : Doc V) (h : drun cls (Doc.new hs) ops = .ok d) (r : Root) :
    styleSeq (sig (Doc.new hs : Doc V)) r d.log =
      effSeq (fun k => (cls k).css) (sig (Doc.new hs : Doc V)) r d.log :=
  (drun_inv cls _ ops _ d (dinv_new cls hs) h).2.2 r

/-- css.injected.once for several elements: each root node gets the style element of a class at
    most once, however many elements of the class it contains and however often their instances
    are destroyed and re-created; and it holds the style element of a class exactly when an
    instance of the class was flushed in it. -/
theorem doc_style_once (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root))
    (ops : List (Nat × XOp V)) (d : Doc V) (h : drun cls (Doc.new hs) ops = .ok d) (r : Root) :
    (styleSeq (sig (Doc.new hs : Doc V)) r d.log).Nodup ∧
      ∀ k, (r, k) ∈ d.styled ↔ k ∈ effSeq (fun k => (cls k).css) (sig (Doc.new hs : Doc V)) r d.log := by
  obtain ⟨_, i2, i3⟩ := drun_inv cls _ ops _ d (dinv_new cls hs) h
  refine ⟨?_, fun k => i2 r k⟩
  rw [i3]; exact firsts_nodup _ _ List.nodup_nil

/-! ## The style element before the first effects -/

/-- Every first run of effects in the log comes after the style element of the class of its
    element in the root node of that element (ce.compile.css-before-effects). -/
def BInv (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (log : List (Nat × XLog)) : Prop :=
  ∀ pre i g suf, log = pre ++ (i, .effects g) :: suf → ∀ r k, σ i = some (r, k) → css k = true →
    k ∈ styleSeq σ r pre

theorem split_mid {α : Type} (a b pre suf : List α) (x : α) (h : a ++ b = pre ++ x :: suf) :
    (∃ suf', a = pre ++ x :: suf') ∨ (∃ b1 b2, b = b1 ++ x :: b2 ∧ pre = a ++ b1) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact Or.inr ⟨a', suf, h2, h1⟩
  · cases c' with
    | nil => simp only [List.nil_append] at h2; exact Or.inr ⟨[], suf, h2.symm, by simp [h1]⟩
    | cons y c'' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact Or.inl ⟨c'', h1⟩

theorem binv_entries (css : Nat → Bool) (σ : Nat → Option (Root × Nat)) (log : List (Nat × XLog))
    (i k : Nat) (r0 : Root) (hσ : σ i = some (r0, k)) (b : Bool)
    (hb : b = true ↔ k ∈ styleSeq σ r0 log) (hB : BInv css σ log) (E : List XLog)
    (hE : (∃ ds : List Nat, E = ds.map XLog.destroyed) ∨
      (∃ g : Nat, E = (if css k && !b then [XLog.style] else []) ++ [XLog.effects g])) :
    BInv css σ (log ++ E.map fun e => (i, e)) := by
  intro pre i' g' suf he r k' hσ' hc
  rcases split_mid _ _ _ _ _ he with ⟨suf', h1⟩ | ⟨b1, b2, h1, h2⟩
  · exact hB pre i' g' suf' h1 r k' hσ' hc
  · have hx : (i', XLog.effects g') ∈ E.map fun e => (i, e) := by rw [h1]; simp
    simp only [List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨e0, he0, rfl, rfl⟩ := hx
    rw [hσ] at hσ'
    simp only [Option.some.injEq, Prod.mk.injEq] at hσ'
    obtain ⟨rfl, rfl⟩ := hσ'
    rcases hE with ⟨ds, rfl⟩ | ⟨g, rfl⟩
    · simp at he0
    · rw [h2, styleSeq_append]
      by_cases hs : (css k && !b) = true
      · simp only [hs, ↓reduceIte, List.singleton_append, List.map_cons, List.map_nil] at h1
        -- the style entry is the first new entry
        cases b1 with
        | nil => simp at h1
        | cons y b1' =>
          simp only [List.cons_append, List.cons.injEq] at h1
          obtain ⟨rfl, _⟩ := h1
          simp [styleSeq, hσ]
      · have hbt : b = true := by
          cases hb' : b
          · simp [hc, hb'] at hs
          · rfl
        exact List.mem_append_left _ (hb.mp hbt)

theorem dstep1_binv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) (d d' : Doc V) (i : Nat)
    (op : XOp V) (hi : DInv (fun k => (cls k).css) σ d) (hB : BInv (fun k => (cls k).css) σ d.log)
    (h : dstep1 cls d i op = .ok d') : BInv (fun k => (cls k).css) σ d'.log := by
  obtain ⟨i1, i2, i3⟩ := hi
  unfold dstep1 at h
  cases hh : d.hosts[i]? with
  | none => rw [hh] at h; cases h; exact hB
  | some p =>
    obtain ⟨k, xs⟩ := p
    rw [hh] at h
    simp only [bind, Except.bind] at h
    generalize hb : d.styled.contains (rootOf i xs (contOf d i), k) = b at h
    cases hx : xstep (cls k).C (cls k).O (cls k).tpl (cls k).css { xs with styled := b } op with
    | error e => rw [hx] at h; cases h
    | ok xs' =>
      rw [hx] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h', _, rfl⟩ := xstep_ok hx
      have hσ : σ i = some (rootOf i xs (contOf d i), k) := by rw [← i1 i]; simp [sig, hh]
      have hbk : b = true ↔ k ∈ styleSeq σ (rootOf i xs (contOf d i)) d.log := by
        rw [← hb, List.contains_iff_mem, i3]; exact i2 _ _
      rcases xpost_shape (cls k).C (cls k).tpl (cls k).css { xs with styled := b } h' op with
        ⟨ds, hl, _⟩ | ⟨g, hl, _⟩
      · simp only [hl, List.drop_left']
        exact binv_entries _ σ d.log i k _ hσ b hbk hB _ (Or.inl ⟨ds, rfl⟩)
      · simp only [hl, List.drop_left']
        exact binv_entries _ σ d.log i k _ hσ b hbk hB _ (Or.inr ⟨g, rfl⟩)

theorem dfold_binv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) (op : XOp V) :
    ∀ (ks : List Nat) (d d' : Doc V), DInv (fun k => (cls k).css) σ d →
      BInv (fun k => (cls k).css) σ d.log → dfold cls op d ks = .ok d' →
      BInv (fun k => (cls k).css) σ d'.log
  | [], d, d', _, hB, h => by
    simp only [dfold, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hB
  | k :: ks, d, d', hi, hB, h => by
    simp only [dfold] at h
    obtain ⟨d1, h1, h2⟩ := except_bind_ok h
    exact dfold_binv cls σ op ks d1 d' (dstep1_inv cls σ d d1 k op hi h1)
      (dstep1_binv cls σ d d1 k op hi hB h1) h2

theorem drun_binv (cls : Nat → Cls V) (σ : Nat → Option (Root × Nat)) :
    ∀ (ops : List (Nat × XOp V)) (d d' : Doc V), DInv (fun k => (cls k).css) σ d →
      BInv (fun k => (cls k).css) σ d.log → drun cls d ops = .ok d' →
      BInv (fun k => (cls k).css) σ d'.log
  | [], d, d', _, hB, h => by
    simp only [drun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hB
  | (i, op) :: ops, d, d', hi, hB, h => by
    simp only [drun] at h
    obtain ⟨d1, h1, h2⟩ := except_bind_ok h
    have hB1 : BInv (fun k => (cls k).css) σ d1.log := by
      cases op with
      | connect =>
        simp only [dstep] at h1
        split at h1
        · exact dfold_binv cls σ _ _ _ _ (dinv_placed _ σ d (d.placed.set i true) hi) hB h1
        · simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact hB
      | disconnect =>
        simp only [dstep] at h1
        split at h1
        · exact dfold_binv cls σ _ _ _ _ (dinv_placed _ σ d (d.placed.set i false) hi) hB h1
        · simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact hB
      | _ => exact dstep1_binv cls σ d d1 i _ hi hB h1
    exact drun_binv cls σ ops d1 d' (dstep_inv cls σ d d1 i op hi h1) hB1 h2

/-- ce.compile.css-before-effects with AppendStyles (sec-css-output-injected-client step 5) for
    several elements of several classes in one document: for every program, every first run of
    the effects of an instance (`onMount`, `$effect`) of a class with a style sheet comes after
    the style element of that class is in the root node of its element, whichever element of the
    class added it and at whichever earlier creation (the style element added for an earlier
    instance or another element serves; css.injected.once). -/
theorem doc_style_before (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root))
    (ops : List (Nat × XOp V)) (d : Doc V) (h : drun cls (Doc.new hs) ops = .ok d)
    (pre : List (Nat × XLog)) (i g : Nat) (suf : List (Nat × XLog))
    (he : d.log = pre ++ (i, .effects g) :: suf) (r : Root) (k : Nat)
    (hσ : sig (Doc.new hs : Doc V) i = some (r, k)) (hc : (cls k).css = true) :
    k ∈ styleSeq (sig (Doc.new hs : Doc V)) r pre :=
  drun_binv cls _ ops _ d (dinv_new cls hs) (fun pre i g suf h => by cases pre <;> simp [Doc.new] at h)
    h pre i g suf he r k hσ hc

end SvelteElements.CE.CEInt
