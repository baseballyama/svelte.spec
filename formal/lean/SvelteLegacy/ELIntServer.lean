/-
  Annex D (SvelteLegacy, area "el-int", sec-annex-d-legacy-el-int): the server side of lifecycle
  callbacks and of `svelte:self` (legacy.lifecycle.server, lifecycle.onmount.server,
  lifecycle.ondestroy.server, legacy.svelte-self.render, sec-legacy-lifecycle-server).

  Server rendering (sec-render) builds a tree of renderers: every component instance has a
  renderer of its body, other renderers (blocks) are transparent, and `onDestroy` (the only
  lifecycle function that does something on the server: lifecycle.onmount.server,
  legacy.lifecycle.server) registers its callback on the current renderer. After the tree is
  rendered the callbacks run (lifecycle.ondestroy.server). `visit` is the traversal that runs
  them, with one list of callbacks per component instance that the transparent renderers inside
  it append to (the order of registration); `post` is the order that lifecycle.ondestroy.server
  requires (descendants before ancestors, siblings in document order, within an instance in
  registration order). Theorem `visit_post`: the traversal runs the callbacks in that order, for
  every renderer tree, whatever the nesting of transparent renderers.

  `rTop` renders a recursive legacy component (the template language `SNode` of
  SvelteLegacy/LegacyFullDynamic.lean, with `svelte:self`, legacy.svelte-self.render) on the
  server, with the lifecycle callbacks that its script registers for each value of the prop.
  `iTop` is the instance tree that the specification gives for the same component and prop
  (legacy.svelte-self.render, sec-renderinstance: one instance per rendered `svelte:self`, with
  the `onDestroy` callbacks of its script), defined from the template alone, without renderers.
  Theorems:
  - `server_self`: the HTML of `rTop` is the one of `renderSelf` (the model of
    legacy.svelte-self.render).
  - `server_order`: `rTop` exists exactly when `iTop` does, and the callbacks that `visit` runs
    are `post (iTop …)`: the order of lifecycle.ondestroy.server on the instance tree of the
    specification, not only relative to the renderer tree.
  - `server_render`: through `SvelteSSR.Api.renderComponent` (sec-rendercomponent, the model of
    SvelteSSR/FullApi.lean), the callbacks are called in that order before the abort, the render
    fails with the first exception in that order (ssr.render.ondestroy-throw), and otherwise the
    `body` is `renderSelf` and the `head` is empty (ssr.output.head-empty).
  - `post_num`: numbering the instances in the order their scripts run (`numI`, pre-order,
    sec-component-instantiation-server) does not change the order; the generated tests log the
    number, so siblings with the same prop are distinguishable.
  - `server_only_ondestroy` is a consequence of the definition `odOf` (which keeps only the
    `onDestroy` registrations, lifecycle.onmount.server, legacy.lifecycle.server): it checks that
    the traversal neither drops nor invents callbacks, but the exclusion of the other lifecycle
    functions is assumed, not derived.
-/
import SvelteLegacy.LegacyFullDynamic
import SvelteSSR.FullApi

namespace SvelteLegacy.LegacyFull
namespace ELIntServer

/-! ## Renderer trees and the order of the `onDestroy` callbacks -/

/-- A renderer of server rendering (sec-render): a piece of HTML, or a renderer with the
    callbacks registered on it with `onDestroy` (`od`, in registration order) and its output,
    in document order; `comp` says whether it is the body of a component instance. -/
inductive R (X : Type) where
  | str (s : String)
  | node (comp : Bool) (od : List X) (out : List (R X))

/-- A component instance with its callbacks (in registration order) and its child instances
    (in document order). -/
inductive IT (X : Type) where
  | inst (od : List X) (kids : List (IT X))

variable {X : Type}

mutual
/-- The order of lifecycle.ondestroy.server: the callbacks of the descendants, each child
    subtree in document order, then those of the instance in registration order. -/
def post : IT X → List X
  | .inst od kids => postL kids ++ od
def postL : List (IT X) → List X
  | [] => []
  | t :: ts => post t ++ postL ts
end

mutual
/-- The callbacks of the enclosing instance that a renderer contributes: those registered on it
    and on the transparent renderers inside it, in order; nothing for the body of another
    instance. -/
def own : R X → List X
  | .str _ => []
  | .node true _ _ => []
  | .node false od out => od ++ ownL out
def ownL : List (R X) → List X
  | [] => []
  | r :: rs => own r ++ ownL rs
end

mutual
/-- The instances whose bodies a renderer contains, outermost first, in document order. -/
def kids : R X → List (IT X)
  | .str _ => []
  | .node true od out => [.inst (od ++ ownL out) (kidsL out)]
  | .node false _ out => kidsL out
def kidsL : List (R X) → List (IT X)
  | [] => []
  | r :: rs => kids r ++ kidsL rs
end

mutual
/-- The traversal that runs the callbacks (sec-render, lifecycle.ondestroy.server): `acc` is the
    list of callbacks of the enclosing instance; a transparent renderer appends its callbacks to
    it; the body of an instance starts a new list, visits its output, and then runs its list.
    Returns the list of the enclosing instance and the callbacks run, in order. -/
def visit : R X → List X → List X × List X
  | .str _, acc => (acc, [])
  | .node true od out, acc =>
    let r := visitL out od
    (acc, r.2 ++ r.1)
  | .node false od out, acc => visitL out (acc ++ od)
def visitL : List (R X) → List X → List X × List X
  | [], acc => (acc, [])
  | r :: rs, acc =>
    let a := visit r acc
    let b := visitL rs a.1
    (b.1, a.2 ++ b.2)
end

mutual
theorem visit_eq : ∀ (r : R X) (acc : List X), visit r acc = (acc ++ own r, postL (kids r))
  | .str _, acc => by simp [visit, own, kids, postL]
  | .node true od out, acc => by
    simp only [visit, own, kids, postL, post, List.append_nil, visitL_eq out od]
  | .node false od out, acc => by
    simp only [visit, own, kids, visitL_eq out (acc ++ od), List.append_assoc]
theorem visitL_eq : ∀ (rs : List (R X)) (acc : List X), visitL rs acc = (acc ++ ownL rs, postL (kidsL rs))
  | [], acc => by simp [visitL, ownL, kidsL, postL]
  | r :: rs, acc => by
    simp only [visitL, ownL, kidsL, visit_eq r acc, visitL_eq rs (acc ++ own r), List.append_assoc]
    rw [postL_append]
theorem postL_append : ∀ (a b : List (IT X)), postL (a ++ b) = postL a ++ postL b
  | [], b => by simp [postL]
  | t :: a, b => by simp only [List.cons_append, postL, postL_append a b, List.append_assoc]
end

/-- **The `onDestroy` callbacks run in the order of lifecycle.ondestroy.server**: for every tree
    of renderers whose root is the body of an instance, the traversal runs exactly the callbacks
    registered on its renderers, the callbacks of the descendants before those of their
    ancestors, sibling instances in document order, and the callbacks of each instance in
    registration order, also when they were registered on transparent renderers inside it. -/
theorem visit_post (od : List X) (out : List (R X)) :
    (visit (.node true od out) []).2 = post (.inst (od ++ ownL out) (kidsL out)) := by
  rw [visit_eq]; simp [kids, postL]

/-! ## Server rendering of a recursive legacy component -/

/-- A lifecycle callback that a component script registers (sec-legacy-lifecycle,
    sec-component-lifecycle), with an identifier. -/
inductive LCb where
  | beforeUpdate (k : Nat)
  | afterUpdate (k : Nat)
  | onMount (k : Nat)
  | onDestroy (k : Nat)
deriving DecidableEq, Repr

/-- The callbacks that the registrations of an instance with prop `n` leave on its renderer on
    the server: `onDestroy` registers (lifecycle.ondestroy.server); `onMount`, `beforeUpdate` and
    `afterUpdate` do nothing (lifecycle.onmount.server, legacy.lifecycle.server). The callback is
    identified by the prop of its instance and its identifier. -/
def odOf (reg : Int → List LCb) (n : Int) : List (Int × Nat) :=
  (reg n).filterMap fun
    | .onDestroy k => some (n, k)
    | _ => none

/-- The repetition of a list of renderers. -/
def rep (o : List (R (Int × Nat))) : Nat → List (R (Int × Nat))
  | 0 => []
  | k + 1 => o ++ rep o k

mutual
/-- The renderers that a node of the template of a component outputs on the server, when the
    prop is `n` (the server counterpart of `renderN`): HTML for text, `{n}` and elements, the
    branch of an if block, the repeated body of an each block, a transparent renderer for a key
    block, and for `<svelte:self n={n - d}>` the body of a new instance of the component with
    its callbacks (legacy.svelte-self.render). `none` when more than `fuel` nested instances are
    needed. -/
def rN (tpl : List SNode) (reg : Int → List LCb) : Nat → Int → SNode → Option (List (R (Int × Nat)))
  | _, _, .text s => some [.str s]
  | _, n, .showN => some [.str (toString n)]
  | f, n, .elem t cs => (rL tpl reg f n cs).map fun o => [.str ("<" ++ t ++ ">")] ++ o ++ [.str ("</" ++ t ++ ">")]
  | f, n, .ifGt k y no => if n > k then rL tpl reg f n y else rL tpl reg f n no
  | _, _, .each 0 _ => some []
  | f, n, .each (k + 1) b => (rL tpl reg f n b).map fun o => rep o (k + 1)
  | f, n, .key b => (rL tpl reg f n b).map fun o => [.node false [] o]
  | 0, _, .self _ => none
  | f + 1, n, .self d => (rL tpl reg f (n - d) tpl).map fun o => [.node true (odOf reg (n - d)) o]
def rL (tpl : List SNode) (reg : Int → List LCb) : Nat → Int → List SNode → Option (List (R (Int × Nat)))
  | _, _, [] => some []
  | f, n, c :: cs => match rN tpl reg f n c, rL tpl reg f n cs with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-- The renderer of the root instance with prop `n`. -/
def rTop (tpl : List SNode) (reg : Int → List LCb) (f : Nat) (n : Int) : Option (R (Int × Nat)) :=
  (rL tpl reg f n tpl).map fun o => .node true (odOf reg n) o

mutual
/-- The HTML of a renderer: its pieces in document order. -/
def ser : R X → String
  | .str s => s
  | .node _ _ out => serL out
def serL : List (R X) → String
  | [] => ""
  | r :: rs => ser r ++ serL rs
end

theorem serL_append (a b : List (R X)) : serL (a ++ b) = serL a ++ serL b := by
  induction a with
  | nil => simp [serL]
  | cons r a ih => simp [serL, ih, String.append_assoc]

theorem serL_rep (o : List (R (Int × Nat))) : ∀ k, serL (rep o k) = strRep (serL o) k
  | 0 => by simp [rep, serL, strRep]
  | k + 1 => by simp [rep, strRep, serL_append, serL_rep o k]

mutual
theorem rN_ser (tpl : List SNode) (reg : Int → List LCb) :
    ∀ (f : Nat) (n : Int) (c : SNode), (rN tpl reg f n c).map serL = renderN tpl f n c
  | _, _, .text s => by simp [rN, renderN, serL, ser]
  | _, n, .showN => by simp [rN, renderN, serL, ser]
  | f, n, .elem t cs => by
    rw [rN, renderN, ← rL_ser tpl reg f n cs]
    cases rL tpl reg f n cs <;> simp [serL_append, serL, ser, String.append_assoc]
  | f, n, .ifGt k y no => by
    rw [rN, renderN]; split
    · exact rL_ser tpl reg f n y
    · exact rL_ser tpl reg f n no
  | _, _, .each 0 _ => by simp [rN, renderN, serL]
  | f, n, .each (k + 1) b => by
    rw [rN, renderN, ← rL_ser tpl reg f n b]
    cases rL tpl reg f n b <;> simp [serL_rep]
  | f, n, .key b => by
    rw [rN, renderN, ← rL_ser tpl reg f n b]
    cases rL tpl reg f n b <;> simp [serL, ser]
  | 0, _, .self _ => by simp [rN, renderN]
  | f + 1, n, .self d => by
    rw [rN, renderN, ← rL_ser tpl reg f (n - d) tpl]
    cases rL tpl reg f (n - d) tpl <;> simp [serL, ser]
theorem rL_ser (tpl : List SNode) (reg : Int → List LCb) :
    ∀ (f : Nat) (n : Int) (cs : List SNode), (rL tpl reg f n cs).map serL = renderL tpl f n cs
  | _, _, [] => by simp [rL, renderL, serL]
  | f, n, c :: cs => by
    rw [rL, renderL, ← rN_ser tpl reg f n c, ← rL_ser tpl reg f n cs]
    cases rN tpl reg f n c <;> cases rL tpl reg f n cs <;> simp [serL_append]
end

/-- The callbacks that run are `onDestroy` callbacks (`odOf` keeps only those). -/
theorem odOf_onDestroy (reg : Int → List LCb) (n : Int) (x : Int × Nat) (h : x ∈ odOf reg n) :
    x.1 = n ∧ LCb.onDestroy x.2 ∈ reg n := by
  simp only [odOf, List.mem_filterMap] at h
  obtain ⟨c, hc, he⟩ := h
  cases c <;> simp at he
  cases he; exact ⟨rfl, hc⟩

/-- **Server rendering of `svelte:self` with lifecycle callbacks** (legacy.svelte-self.render,
    legacy.lifecycle.server, lifecycle.onmount.server, lifecycle.ondestroy.server): when the
    server renders the component with prop `n` (with at most `f` nested instances), its HTML is
    the HTML of `renderSelf` (the model of legacy.svelte-self.render that `guarded_terminates`
    and `unguarded_diverges` are about), and the callbacks that run after the rendering are the
    `onDestroy` callbacks of the instance tree in the order of lifecycle.ondestroy.server; every
    callback that runs is an `onDestroy` callback that the script of its instance registered, so
    no `beforeUpdate`, `afterUpdate` or `onMount` callback runs. -/
theorem server_self (tpl : List SNode) (reg : Int → List LCb) (f : Nat) (n : Int) :
    (rTop tpl reg f n).map ser = renderSelf tpl f n ∧
    ∀ r, rTop tpl reg f n = some r →
      ∃ od out, r = .node true od out ∧ (visit r []).2 = post (.inst (od ++ ownL out) (kidsL out)) := by
  refine ⟨?_, ?_⟩
  · unfold rTop renderSelf
    rw [← rL_ser tpl reg f n tpl]
    cases rL tpl reg f n tpl <;> simp [ser]
  · intro r hr
    unfold rTop at hr
    cases h : rL tpl reg f n tpl with
    | none => rw [h] at hr; cases hr
    | some o =>
      rw [h] at hr; cases hr
      exact ⟨_, _, rfl, visit_post _ _⟩

/-! ### Every callback that runs is an `onDestroy` callback of its instance -/

/-- The renderers that the server rendering builds carry only `onDestroy` callbacks registered
    by the script of the instance whose prop they name (`odOf`), on the bodies of instances, and
    none on transparent renderers. -/
inductive OK (reg : Int → List LCb) : R (Int × Nat) → Prop
  | str (s : String) : OK reg (.str s)
  | comp (m : Int) (out : List (R (Int × Nat))) : (∀ r ∈ out, OK reg r) → OK reg (.node true (odOf reg m) out)
  | blk (out : List (R (Int × Nat))) : (∀ r ∈ out, OK reg r) → OK reg (.node false [] out)

theorem rep_ok (reg : Int → List LCb) (o : List (R (Int × Nat))) (h : ∀ r ∈ o, OK reg r) :
    ∀ k, ∀ r ∈ rep o k, OK reg r
  | 0 => by simp [rep]
  | k + 1 => by
    intro r hr
    simp only [rep, List.mem_append] at hr
    rcases hr with hr | hr
    · exact h r hr
    · exact rep_ok reg o h k r hr

mutual
theorem rN_ok (tpl : List SNode) (reg : Int → List LCb) :
    ∀ (f : Nat) (n : Int) (c : SNode) (o : List (R (Int × Nat))), rN tpl reg f n c = some o → ∀ r ∈ o, OK reg r
  | _, _, .text s, o, h => by
    rw [rN] at h; cases h; intro r hr; simp at hr; subst hr; exact .str s
  | _, n, .showN, o, h => by
    rw [rN] at h; cases h; intro r hr; simp at hr; subst hr; exact .str _
  | f, n, .elem t cs, o, h => by
    rw [rN] at h
    cases hc : rL tpl reg f n cs with
    | none => rw [hc] at h; cases h
    | some o' =>
      rw [hc] at h; cases h
      intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | hr) | hr
      · subst hr; exact .str _
      · exact rL_ok tpl reg f n cs o' hc r hr
      · subst hr; exact .str _
  | f, n, .ifGt k y no, o, h => by
    rw [rN] at h; split at h
    · exact rL_ok tpl reg f n y o h
    · exact rL_ok tpl reg f n no o h
  | _, _, .each 0 _, o, h => by
    rw [rN] at h; cases h; simp
  | f, n, .each (k + 1) b, o, h => by
    rw [rN] at h
    cases hc : rL tpl reg f n b with
    | none => rw [hc] at h; cases h
    | some o' =>
      rw [hc] at h; cases h
      exact rep_ok reg o' (rL_ok tpl reg f n b o' hc) (k + 1)
  | f, n, .key b, o, h => by
    rw [rN] at h
    cases hc : rL tpl reg f n b with
    | none => rw [hc] at h; cases h
    | some o' =>
      rw [hc] at h; cases h
      intro r hr; simp at hr; subst hr
      exact .blk o' (rL_ok tpl reg f n b o' hc)
  | 0, _, .self _, o, h => by rw [rN] at h; cases h
  | f + 1, n, .self d, o, h => by
    rw [rN] at h
    cases hc : rL tpl reg f (n - d) tpl with
    | none => rw [hc] at h; cases h
    | some o' =>
      rw [hc] at h; cases h
      intro r hr; simp at hr; subst hr
      exact .comp (n - d) o' (rL_ok tpl reg f (n - d) tpl o' hc)
theorem rL_ok (tpl : List SNode) (reg : Int → List LCb) :
    ∀ (f : Nat) (n : Int) (cs : List SNode) (o : List (R (Int × Nat))), rL tpl reg f n cs = some o → ∀ r ∈ o, OK reg r
  | _, _, [], o, h => by rw [rL] at h; cases h; simp
  | f, n, c :: cs, o, h => by
    rw [rL] at h
    cases h1 : rN tpl reg f n c with
    | none => rw [h1] at h; cases h
    | some a =>
      cases h2 : rL tpl reg f n cs with
      | none => rw [h1, h2] at h; cases h
      | some b =>
        rw [h1, h2] at h; cases h
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact rN_ok tpl reg f n c a h1 r hr
        · exact rL_ok tpl reg f n cs b h2 r hr
end

/-- Every callback that the traversal of a well-formed renderer runs is an `onDestroy`
    callback registered by the script of the instance whose prop it carries. -/
theorem visit_onDestroy (reg : Int → List LCb) :
    ∀ (r : R (Int × Nat)), OK reg r → ∀ (acc : List (Int × Nat)),
      (∀ x ∈ acc, LCb.onDestroy x.2 ∈ reg x.1) → ∀ x ∈ (visit r acc).2 ++ (visit r acc).1, LCb.onDestroy x.2 ∈ reg x.1 := by
  intro r hr acc hacc x hx
  rw [visit_eq] at hx
  have key : ∀ r, OK reg r → (∀ x ∈ own r, LCb.onDestroy x.2 ∈ reg x.1) ∧ (∀ x ∈ postL (kids r), LCb.onDestroy x.2 ∈ reg x.1) := by
    intro r hr
    induction hr with
    | str s => simp [own, kids, postL]
    | comp m out hout ih =>
      have hl : ∀ (l : List (R (Int × Nat))), (∀ r ∈ l, (∀ x ∈ own r, LCb.onDestroy x.2 ∈ reg x.1) ∧
          ∀ x ∈ postL (kids r), LCb.onDestroy x.2 ∈ reg x.1) →
          (∀ x ∈ ownL l, LCb.onDestroy x.2 ∈ reg x.1) ∧ ∀ x ∈ postL (kidsL l), LCb.onDestroy x.2 ∈ reg x.1 := by
        intro l hl
        induction l with
        | nil => simp [ownL, kidsL, postL]
        | cons a l ihl =>
          have ha := hl a (List.mem_cons_self ..)
          have hl' := ihl (fun r hr => hl r (List.mem_cons_of_mem _ hr))
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · simp only [ownL, List.mem_append] at hx
            rcases hx with hx | hx
            · exact ha.1 x hx
            · exact hl'.1 x hx
          · simp only [kidsL] at hx; rw [postL_append] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact ha.2 x hx
            · exact hl'.2 x hx
      have h2 := hl out ih
      refine ⟨by simp [own], fun x hx => ?_⟩
      simp only [kids, postL, post, List.append_nil, List.mem_append] at hx
      rcases hx with hx | hx | hx
      · exact h2.2 x hx
      · have := odOf_onDestroy reg m x hx; rw [this.1]; exact this.2
      · exact h2.1 x hx
    | blk out hout ih =>
      have hl : ∀ (l : List (R (Int × Nat))), (∀ r ∈ l, (∀ x ∈ own r, LCb.onDestroy x.2 ∈ reg x.1) ∧
          ∀ x ∈ postL (kids r), LCb.onDestroy x.2 ∈ reg x.1) →
          (∀ x ∈ ownL l, LCb.onDestroy x.2 ∈ reg x.1) ∧ ∀ x ∈ postL (kidsL l), LCb.onDestroy x.2 ∈ reg x.1 := by
        intro l hl
        induction l with
        | nil => simp [ownL, kidsL, postL]
        | cons a l ihl =>
          have ha := hl a (List.mem_cons_self ..)
          have hl' := ihl (fun r hr => hl r (List.mem_cons_of_mem _ hr))
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · simp only [ownL, List.mem_append] at hx
            rcases hx with hx | hx
            · exact ha.1 x hx
            · exact hl'.1 x hx
          · simp only [kidsL] at hx; rw [postL_append] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact ha.2 x hx
            · exact hl'.2 x hx
      have h2 := hl out ih
      exact ⟨by simpa [own] using h2.1, by simpa [kids] using h2.2⟩
  have k := key r hr
  simp only [List.mem_append] at hx
  rcases hx with hx | hx | hx
  · exact k.2 x hx
  · exact hacc x hx
  · exact k.1 x hx

/-- **No `beforeUpdate`, `afterUpdate` or `onMount` callback runs on the server**
    (legacy.lifecycle.server, lifecycle.onmount.server): every callback that runs after the
    server rendering of the recursive component is an `onDestroy` callback that the script of
    an instance registered for its prop. The exclusion of the other lifecycle functions is the
    definition `odOf`; the content of the theorem is that the renderers and their traversal carry
    no other callback. -/
theorem server_only_ondestroy (tpl : List SNode) (reg : Int → List LCb) (f : Nat) (n : Int)
    (r : R (Int × Nat)) (hr : rTop tpl reg f n = some r) (x : Int × Nat) (hx : x ∈ (visit r []).2) :
    LCb.onDestroy x.2 ∈ reg x.1 := by
  unfold rTop at hr
  cases h : rL tpl reg f n tpl with
  | none => rw [h] at hr; cases hr
  | some o =>
    rw [h] at hr; cases hr
    exact visit_onDestroy reg _ (.comp n o (rL_ok tpl reg f n tpl o h)) [] (by simp) x (List.mem_append_left _ hx)

/-! ## The instance tree of the specification -/

/-- The repetition of a list of instances. -/
def repI (o : List (IT (Int × Nat))) : Nat → List (IT (Int × Nat))
  | 0 => []
  | k + 1 => o ++ repI o k

mutual
/-- The component instances that a node of the template creates on the server, in document order,
    when the prop is `n` (legacy.svelte-self.render: `<svelte:self n={n - d}>` instantiates the
    component with prop `n - d`, like a component element; sec-renderinstance: the child
    instances are rendered at the position of their component elements): those of the branch of
    an if block, of each iteration of an each block, of a key block, and for `svelte:self` a new
    instance with the `onDestroy` callbacks that its script registers, in registration order
    (`onMount`, `beforeUpdate` and `afterUpdate` register nothing on the server,
    lifecycle.onmount.server, legacy.lifecycle.server), with its own child instances. `none` when
    more than `fuel` nested instances are needed. -/
def iN (tpl : List SNode) (reg : Int → List LCb) : Nat → Int → SNode → Option (List (IT (Int × Nat)))
  | _, _, .text _ => some []
  | _, _, .showN => some []
  | f, n, .elem _ cs => iL tpl reg f n cs
  | f, n, .ifGt k y no => if n > k then iL tpl reg f n y else iL tpl reg f n no
  | _, _, .each 0 _ => some []
  | f, n, .each (k + 1) b => (iL tpl reg f n b).map fun o => repI o (k + 1)
  | f, n, .key b => iL tpl reg f n b
  | 0, _, .self _ => none
  | f + 1, n, .self d => (iL tpl reg f (n - d) tpl).map fun ks => [.inst (odOf reg (n - d)) ks]
def iL (tpl : List SNode) (reg : Int → List LCb) : Nat → Int → List SNode → Option (List (IT (Int × Nat)))
  | _, _, [] => some []
  | f, n, c :: cs => match iN tpl reg f n c, iL tpl reg f n cs with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-- The instance tree of the server rendering of the component with prop `n`: the root instance
    with its `onDestroy` callbacks and its child instances. -/
def iTop (tpl : List SNode) (reg : Int → List LCb) (f : Nat) (n : Int) : Option (IT (Int × Nat)) :=
  (iL tpl reg f n tpl).map fun ks => .inst (odOf reg n) ks

theorem ownL_append (a b : List (R X)) : ownL (a ++ b) = ownL a ++ ownL b := by
  induction a with
  | nil => simp [ownL]
  | cons r a ih => simp [ownL, ih]

theorem kidsL_append (a b : List (R X)) : kidsL (a ++ b) = kidsL a ++ kidsL b := by
  induction a with
  | nil => simp [kidsL]
  | cons r a ih => simp [kidsL, ih]

theorem rep_own (o : List (R (Int × Nat))) (h : ownL o = []) : ∀ k, ownL (rep o k) = []
  | 0 => by simp [rep, ownL]
  | k + 1 => by simp [rep, ownL_append, h, rep_own o h k]

theorem rep_kids (o : List (R (Int × Nat))) : ∀ k, kidsL (rep o k) = repI (kidsL o) k
  | 0 => by simp [rep, repI, kidsL]
  | k + 1 => by simp [rep, repI, kidsL_append, rep_kids o k]

mutual
/-- The renderers of a node contribute no callback to the enclosing instance (only the bodies of
    instances carry callbacks), and the instances whose bodies they contain are those of the
    specification (`iN`). -/
theorem rN_tree (tpl : List SNode) (reg : Int → List LCb) :
    ∀ (f : Nat) (n : Int) (c : SNode),
      (rN tpl reg f n c).map kidsL = iN tpl reg f n c ∧ ∀ o, rN tpl reg f n c = some o → ownL o = []
  | _, _, .text s => by simp [rN, iN, kidsL, kids, ownL, own]
  | _, n, .showN => by simp [rN, iN, kidsL, kids, ownL, own]
  | f, n, .elem t cs => by
    obtain ⟨h1, h2⟩ := rL_tree tpl reg f n cs
    rw [rN, iN, ← h1]
    refine ⟨?_, ?_⟩
    · cases rL tpl reg f n cs <;> simp [kidsL_append, kidsL, kids]
    · intro o ho
      cases e : rL tpl reg f n cs with
      | none => rw [e] at ho; cases ho
      | some o' =>
        rw [e] at ho; cases ho
        simp [ownL_append, ownL, own, h2 o' e]
  | f, n, .ifGt k y no => by
    rw [rN, iN]; split
    · exact rL_tree tpl reg f n y
    · exact rL_tree tpl reg f n no
  | _, _, .each 0 _ => by simp [rN, iN, kidsL, ownL]
  | f, n, .each (k + 1) b => by
    obtain ⟨h1, h2⟩ := rL_tree tpl reg f n b
    rw [rN, iN, ← h1]
    refine ⟨?_, ?_⟩
    · cases rL tpl reg f n b <;> simp [rep_kids]
    · intro o ho
      cases e : rL tpl reg f n b with
      | none => rw [e] at ho; cases ho
      | some o' =>
        rw [e] at ho; cases ho
        exact rep_own o' (h2 o' e) (k + 1)
  | f, n, .key b => by
    obtain ⟨h1, h2⟩ := rL_tree tpl reg f n b
    rw [rN, iN, ← h1]
    refine ⟨?_, ?_⟩
    · cases rL tpl reg f n b <;> simp [kidsL, kids]
    · intro o ho
      cases e : rL tpl reg f n b with
      | none => rw [e] at ho; cases ho
      | some o' =>
        rw [e] at ho; cases ho
        simp [ownL, own, h2 o' e]
  | 0, _, .self _ => by simp [rN, iN]
  | f + 1, n, .self d => by
    obtain ⟨h1, h2⟩ := rL_tree tpl reg f (n - d) tpl
    rw [rN, iN, ← h1]
    refine ⟨?_, ?_⟩
    · cases e : rL tpl reg f (n - d) tpl with
      | none => simp
      | some o' => simp [kidsL, kids, h2 o' e]
    · intro o ho
      cases e : rL tpl reg f (n - d) tpl with
      | none => rw [e] at ho; cases ho
      | some o' => rw [e] at ho; cases ho; simp [ownL, own]
theorem rL_tree (tpl : List SNode) (reg : Int → List LCb) :
    ∀ (f : Nat) (n : Int) (cs : List SNode),
      (rL tpl reg f n cs).map kidsL = iL tpl reg f n cs ∧ ∀ o, rL tpl reg f n cs = some o → ownL o = []
  | _, _, [] => by simp [rL, iL, kidsL, ownL]
  | f, n, c :: cs => by
    obtain ⟨a1, a2⟩ := rN_tree tpl reg f n c
    obtain ⟨b1, b2⟩ := rL_tree tpl reg f n cs
    rw [rL, iL, ← a1, ← b1]
    refine ⟨?_, ?_⟩
    · cases rN tpl reg f n c <;> cases rL tpl reg f n cs <;> simp [kidsL_append]
    · intro o ho
      cases e1 : rN tpl reg f n c with
      | none => rw [e1] at ho; cases ho
      | some a =>
        cases e2 : rL tpl reg f n cs with
        | none => rw [e1, e2] at ho; cases ho
        | some b =>
          rw [e1, e2] at ho; cases ho
          simp [ownL_append, a2 a e1, b2 b e2]
end

/-- **The traversal of the renderers runs the `onDestroy` callbacks in the order of
    lifecycle.ondestroy.server on the instance tree of the specification**: for every template,
    registration and prop, the server rendering succeeds exactly when the instance tree exists
    (`iTop`, legacy.svelte-self.render), and the callbacks that `visit` runs after it are `post` of
    that tree: the callbacks of the descendants before those of their ancestors, sibling instances
    in document order, and the callbacks of each instance in registration order, whatever block
    renderers lie between an instance and its child instances. -/
theorem server_order (tpl : List SNode) (reg : Int → List LCb) (f : Nat) (n : Int) :
    (rTop tpl reg f n).isSome = (iTop tpl reg f n).isSome ∧
    ∀ r, rTop tpl reg f n = some r → ∃ t, iTop tpl reg f n = some t ∧ (visit r []).2 = post t := by
  obtain ⟨h1, h2⟩ := rL_tree tpl reg f n tpl
  refine ⟨?_, fun r hr => ?_⟩
  · unfold rTop iTop; rw [← h1]; cases rL tpl reg f n tpl <;> rfl
  · unfold rTop at hr
    cases e : rL tpl reg f n tpl with
    | none => rw [e] at hr; cases hr
    | some o =>
      rw [e] at hr; cases hr
      refine ⟨.inst (odOf reg n) (kidsL o), ?_, ?_⟩
      · unfold iTop; rw [← h1, e]; rfl
      · rw [visit_post]; simp [h2 o e]

/-! ## The instances in the order their scripts run -/

mutual
/-- Each instance of the tree numbered in the order in which RenderInstance runs the instance
    scripts (sec-renderinstance: the script of an instance runs before its template, and a child
    instance is rendered at the position of its component element): the pre-order, from `i`.
    Each callback is paired with the number of its instance. Returns the next number. -/
def numI : IT X → Nat → IT (Nat × X) × Nat
  | .inst od ks, i =>
    let r := numL ks (i + 1)
    (.inst (od.map fun x => (i, x)) r.1, r.2)
def numL : List (IT X) → Nat → List (IT (Nat × X)) × Nat
  | [], i => ([], i)
  | t :: ts, i =>
    let a := numI t i
    let b := numL ts a.2
    (a.1 :: b.1, b.2)
end

mutual
theorem post_numI : ∀ (t : IT X) (i : Nat), (post (numI t i).1).map (·.2) = post t
  | .inst od ks, i => by
    simp only [numI, post, List.map_append, List.map_map, Function.comp_def, List.map_id']
    rw [post_numL ks (i + 1)]
theorem post_numL : ∀ (ts : List (IT X)) (i : Nat), (postL (numL ts i).1).map (·.2) = postL ts
  | [], i => by simp [numL, postL]
  | t :: ts, i => by
    simp only [numL, postL, List.map_append]
    rw [post_numI t i, post_numL ts _]
end

/-- Numbering the instances does not change the order of the callbacks. -/
theorem post_num (t : IT X) : (post (numI t 0).1).map (·.2) = post t := post_numI t 0

/-! ## The server rendering through `render` -/

/-- The recursive legacy component as a component of the server API (sec-annex-d-ssr-full-api,
    `SvelteSSR.Api.Component`), for the renderer tree `r` of its root instance: step 5 of
    RenderComponent completes with the HTML of the renderers in [[Body]] and nothing in [[Head]],
    [[Title]] or [[Styles]] (the template has neither `svelte:head` nor styles), and starts no
    asynchronous work; the callbacks are those that `visit` runs, each with the outcome that the
    oracle `out` gives for it (`none` when it returns, `some e` when it throws `e`). -/
def ssrComp {E : Type} (r : R (Int × Nat)) (out : Int × Nat → Option E) : SvelteSSR.Api.Component E Unit where
  run _ := .ok { head := [], body := [ser r], title := "", styles := [], hydratables := () }
  started _ := false
  callbacks _ := (visit r []).2.map out

/-- **`render` of the recursive legacy component** (sec-rendercomponent,
    lifecycle.ondestroy.server, ssr.render.ondestroy-throw, legacy.svelte-self.render): when the
    server rendering succeeds, RenderComponent calls the `onDestroy` callbacks in the post order of
    the instance tree of the specification (`iTop`) and then aborts its signal; the render fails
    with the exception of the first callback in that order that throws, and otherwise its `body`
    is the HTML of `renderSelf` and its `head` is empty. `H` is any SerializeHydratables that maps
    the empty table to no script (sec-serializehydratables step 1). -/
theorem server_render {E : Type} (H : SvelteSSR.Api.Hydr Unit) (hH : H.serialize () = .ok none)
    (o : SvelteSSR.Api.RenderOpts) (hp : (o.idPrefix.map SvelteSSR.Api.hasDashDash).getD false = false)
    (m : SvelteSSR.Api.Mode) (tpl : List SNode) (reg : Int → List LCb) (f : Nat) (n : Int)
    (out : Int × Nat → Option E) (r : R (Int × Nat)) (hr : rTop tpl reg f n = some r) :
    ∃ t s, iTop tpl reg f n = some t ∧ renderSelf tpl f n = some s ∧
      (SvelteSSR.Api.renderComponent H (ssrComp r out) o m).2 =
        SvelteSSR.Api.destroyEvents ((post t).map out) ∧
      (SvelteSSR.Api.renderComponent H (ssrComp r out) o m).1 =
        match SvelteSSR.Api.firstThrow ((post t).map out) with
        | some e => .error (.user e)
        | none => .ok { head := "", body := s, hashes := [] } := by
  obtain ⟨_, h2⟩ := server_order tpl reg f n
  obtain ⟨t, ht, hv⟩ := h2 r hr
  have hs : (rTop tpl reg f n).map ser = renderSelf tpl f n := (server_self tpl reg f n).1
  rw [hr] at hs
  refine ⟨t, ser r, ht, hs.symm, ?_, ?_⟩
  · rw [SvelteSSR.Api.render_events H (ssrComp r out) o m hp]
    simp [ssrComp, hv]
  · have hc : SvelteSSR.Api.completion H (ssrComp r out) m =
        .ok ({ head := [], body := [ser r], title := "", styles := [], hydratables := () }, none) := by
      cases m <;> simp [SvelteSSR.Api.completion, ssrComp, hH]
    simp only [SvelteSSR.Api.renderComponent, hp]
    simp only [Bool.false_eq_true, ↓reduceIte, hc, SvelteSSR.Api.finish]
    have hcb : (ssrComp r out).callbacks m = (post t).map out := by simp [ssrComp, hv]
    rw [hcb]
    cases SvelteSSR.Api.firstThrow ((post t).map out) with
    | some e => rfl
    | none => simp [SvelteSSR.Api.resultOf]

end ELIntServer
end SvelteLegacy.LegacyFull
