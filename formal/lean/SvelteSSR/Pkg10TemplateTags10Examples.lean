/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: the hypotheses of the theorems can be satisfied together.
  The component, with the values of the subcommand `raw-snippets`, is

    let n = $state(1); let show = $state(true);
    const counter = createRawSnippet((count) => ({
      render: () => ' <p>' + count() + '</p> ',
      setup: (el) => { $effect(() => { el.textContent = 'n' + count(); return () => log('h'); }); return () => log('t'); }
    }));

    <i>{n}</i>{#if show}<div>{@render counter(n)}</div>{/if}

  and it is mounted, hydrated, flushed with another `n`, and flushed with `show` false.
-/
import SvelteSSR.Pkg10TemplateTags10Command

namespace SvelteSSR.Pkg10TemplateTags10.Examples

open SvelteRender (R)
open SvelteRender.Tiny
open SvelteRender.Pkg10TemplateTags06 (Rd Env eval)
open SvelteRender.Pkg10TemplateTags06.Cmd (ops)
open SvelteStatic.Pkg00Front09 (SingleElement trim)

set_option autoImplicit false

/-- The call of the first getter. -/
def call0 (gs : List (Rd TV TV)) : Rd TV TV := (gs[0]?).getD (.err .undef)
/-- `count`: what the effect does. -/
def eff (gs : List (Rd TV TV)) : Rd TV (Op TV) :=
  (Rd.ret ()).bind fun _ => (call0 gs).bind fun v => .ret ⟨v, Cmd.setText ("n" ++ toStr v), some (.str "h")⟩
/-- The function given to `createRawSnippet`. -/
def counter : RawFn TV := fun gs => .ret {
  render := (call0 gs).bind fun v => .ret (" <p>" ++ toStr v ++ "</p> ").toList
  setup := some fun _ => .ret ⟨.str "", id, [eff gs], some (.str "t")⟩ }

/-- The name `s` as an expression. -/
def rv (s : String) : Rd TV TV := .read s .ret
/-- The content of the `div`. -/
def inner : List (Nd TV) := [.render (rv "counter") false [rv "n"]]
/-- The template. -/
def tmpl : List (Nd TV) := [.el "i" [] [.text (rv "n")], .ifb (rv "show") [.el "div" [] inner] []]
/-- The component. -/
def P : Prog TV := ⟨true, [.raw counter], [("n", .cell 0), ("show", .cell 1), ("counter", .snip 0)]⟩
/-- The state cells after the mount, after the first flush and after the second one. -/
def σ0 : List TV := [.num 1, .bool true]
/-- `σ0` with another `n`. -/
def σ1 : List TV := [.num 2, .bool true]
/-- Then `show` is false. -/
def σ2 : List TV := [.num 2, .bool false]

/-- Whether a computation completes. -/
def done {α : Type} : R TV α → Bool | .ok _ => true | .error _ => false
/-- The result of a computation. -/
def res {α : Type} (d : α) : R TV α → α | .ok a => a | .error _ => d
theorem done_ok {α : Type} (d : α) : ∀ {r : R TV α}, done r = true → r = .ok (res d r)
  | .ok _, _ => rfl
  | .error _, h => by cases h
theorem done_pair {α β : Type} (d : α × β) {r : R TV (α × β)} (h : done r = true) :
    r = .ok ((res d r).1, (res d r).2) := done_ok d h

/-- No instance. -/
def none0 : List (In TV) × St TV := ([], ⟨0, []⟩)
/-- The mount. -/
def m0 := res none0 (mountC ops σ0 P 20 tmpl none ⟨0, []⟩)
/-- The flush with another `n`. -/
def m1 := res none0 (flushC ops σ1 P 20 tmpl m0.1 m0.2)
/-- The flush that removes the snippet. -/
def m2 := res none0 (flushC ops σ2 P 20 tmpl m1.1 m1.2)
theorem m0_eq : mountC ops σ0 P 20 tmpl none ⟨0, []⟩ = .ok (m0.1, m0.2) := done_pair _ (by decide +kernel)
theorem m1_eq : flushC ops σ1 P 20 tmpl m0.1 m0.2 = .ok (m1.1, m1.2) := done_pair _ (by decide +kernel)
theorem m2_eq : flushC ops σ2 P 20 tmpl m1.1 m1.2 = .ok (m2.1, m2.2) := done_pair _ (by decide +kernel)

/-- All three are reachable. -/
theorem r0 : Reach ops P tmpl none σ0 m0.1 m0.2 := .mount m0_eq
theorem r1 : Reach ops P tmpl none σ1 m1.1 m1.2 := .flush r0 m1_eq
theorem r2 : Reach ops P tmpl none σ2 m2.1 m2.2 := .flush r1 m2_eq
theorem steps : Steps ops P tmpl σ0 m0.1 m0.2 σ2 m2.1 m2.2 := .flush (.flush .refl m1_eq) m2_eq

/- The DOM of the three instances: the effect replaced the content, first with the old and then with the new
   argument; then the snippet is gone. (The kernel does not evaluate the HTML parser and the
   comparison of the names of elements: `#guard` runs the definitions.) -/
#guard Cmd.html (viewL m0.1) = "<i>1</i><div><p>n1</p></div>"
#guard Cmd.html (viewL m1.1) = "<i>2</i><div><p>n2</p></div>"
#guard Cmd.html (viewL m2.1) = "<i>2</i>"

/-- The kind of an event, with the element of `setup` and of the insertion. -/
def kind : Ev TV → Nat × Nat
  | .call _ n => (0, n)
  | .render _ => (1, 0)
  | .warn _ => (2, 0)
  | .insert _ e => (3, e)
  | .adopt _ e => (4, e)
  | .setup _ e _ => (5, e.el)
  | .run _ _ _ => (6, 0)
  | .halt _ _ _ => (7, 0)
  | .stop _ _ => (8, 0)

/- The events of the whole run, in order: call, render, insertion, setup, effect; then the effect again, twice for
    two flushes, the second of which only cleans up; at last the cleanup of `setup`. -/
#guard (m2.2.log.map kind).map (·.1) = [0, 1, 3, 5, 6, 7, 6, 7, 8]

/-! ## Places -/

/-- The parts of the instance: the content of the `div`, its scope and the rendered raw snippet. -/
def dig (xs : List (In TV)) : Env TV × List (In TV) := match xs with
  | [_, .blk 1 [.fr e [.el _ _ _ _ ks]]] => (e, ks)
  | _ => ([], [])
/-- The rendered raw snippet, if any. -/
def raw1 (xs : List (In TV)) : Option (Nat × RawIn TV) := match (dig xs).2 with
  | [.tag a 1 [.raw r]] => some (a, r)
  | _ => none

/-- Whether the instance has the form that `Frag` and `Flushed` need. -/
def formed (xs : List (In TV)) : Bool := match xs with
  | [_, .blk 1 [.fr _ [.el _ _ _ _ _]]] => true
  | _ => false
theorem formed_eq : ∀ {xs : List (In TV)}, formed xs = true → ∃ id t e' acts, xs[1]? =
    some (.blk 1 [.fr (dig xs).1 [.el id t e' acts (dig xs).2]])
  | [_, .blk 1 [.fr _ [.el _ _ _ _ _]]], _ => ⟨_, _, _, _, rfl⟩
theorem raw1_eq {xs : List (In TV)} (h : (raw1 xs).isSome = true) :
    ∃ a r, raw1 xs = some (a, r) ∧ (dig xs).2 = [.tag a 1 [.raw r]] := by
  unfold raw1 at h ⊢
  split at h
  · rename_i a r he; exact ⟨a, r, rfl, he⟩
  · cases h

/-- `Frag`: the content of the `div`, two levels below the root. -/
theorem frag0 {xs : List (In TV)} (h : formed xs = true) :
    Frag P P.root tmpl xs (dig xs).1 ([] ++ .render (rv "counter") false [rv "n"] :: []) (dig xs).2 := by
  obtain ⟨id, t, e', acts, h1⟩ := formed_eq h
  exact .ifb (j := 1) (t := rv "show") (c := [.el "div" [] inner]) (a := []) rfl h1
    (.el (j := 0) (tag := "div") (acts := []) (kids := inner) rfl rfl .here)

/-- `Flushed`: the same place in two instances. -/
theorem flushed0 {xs xs' : List (In TV)} (h : formed xs = true) (h' : formed xs' = true) :
    Flushed P P.root tmpl xs xs' (dig xs).1 inner (dig xs).2 (dig xs').2 := by
  obtain ⟨id, t, e0, acts, h1⟩ := formed_eq h
  obtain ⟨id', t', e1, acts', h2⟩ := formed_eq h'
  exact .ifb (j := 1) (t := rv "show") (c := [.el "div" [] inner]) (a := []) rfl h1 h2
    (.el (j := 0) (tag := "div") (acts := []) (kids := inner) rfl rfl rfl .here)

/-- What the callee evaluates to: a decidable form of the hypotheses `hv` and `hi`. -/
def calls (σ : List TV) (E : Env TV) (e : Rd TV TV) (i : Nat) : Bool := match (eval ops σ E e).2 with
  | .ok v => ops.snip? v == some i
  | .error _ => false
theorem calls_eq {σ : List TV} {E : Env TV} {e : Rd TV TV} {i : Nat} (h : calls σ E e i = true) :
    ∃ v, (eval ops σ E e).2 = .ok v ∧ ops.snip? v = some i := by
  unfold calls at h; split at h
  · rename_i v hv; exact ⟨v, hv, eq_of_beq h⟩
  · cases h

/-- The hypotheses of `raw_tag`, `raw_inserted`, `raw_getters`, `raw_setup`. -/
example : ∃ a r, RawS ops P (Is ops σ1) (dig m1.1).1 a [rv "n"] counter r := by
  obtain ⟨v, h1, h2⟩ := calls_eq (σ := σ1) (E := (dig m1.1).1) (e := rv "counter") (i := 0) (by decide +kernel)
  obtain ⟨_, a, r, _, _, _, h⟩ := raw_tag r1 (frag0 (by decide +kernel)) h1 h2 rfl
  exact ⟨a, r, h⟩

/-- The hypotheses of `raw_kept`: the first flush keeps the place, and `n` changed. -/
example : ∃ (r r' : RawIn TV), r'.b = r.b ∧ lifeOf r.b.id m1.2.log = lifeOf r.b.id m0.2.log := by
  obtain ⟨v, h1, h2⟩ := calls_eq (σ := σ1) (E := (dig m0.1).1) (e := rv "counter") (i := 0) (by decide +kernel)
  obtain ⟨a, r, _, h3⟩ := raw1_eq (xs := m0.1) (by decide +kernel)
  obtain ⟨r', _, _, h4, _, h5⟩ := raw_kept r0 m1_eq (flushed0 (by decide +kernel) (by decide +kernel)) (j := 0)
    (callee := rv "counter") (opt := false) (args := [rv "n"]) rfl (r := r) (a := a) (i := 0) (by rw [h3]; rfl) h1 h2 rfl
  exact ⟨r, r', h4, h5⟩

/-- The hypotheses of `torn_down` and `silent`: the raw snippet of the mount is gone after the second flush. -/
example : ∃ i, i < m2.2.next ∧ i ∉ (rawsL m2.1).map (·.b.id) ∧ (about i m2.2.log).length > 0 :=
  ⟨4, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The hypothesis of `effect_reads`: what the argument reads changed. -/
def changed (σ σ' : List TV) (E : Env TV) (e : Rd TV TV) : Bool :=
  !decide ((eval ops σ E e).1 = (eval ops σ' E e).1)
example : (eval ops σ1 (dig m0.1).1 (rv "n")).1 ≠ (eval ops σ0 (dig m0.1).1 (rv "n")).1 := by
  have h : changed σ1 σ0 (dig m0.1).1 (rv "n") = true := by decide +kernel
  intro he; simp [changed, he] at h

/-- The effect is one that `effect_reads` is about. -/
example (gs : List (Rd TV TV)) : ∃ (pre : Rd TV Unit) (k : Unit → TV → Rd TV (Op TV)),
    eff gs = pre.bind fun x => (call0 gs).bind (k x) := ⟨_, fun _ v => .ret ⟨v, _, _⟩, rfl⟩

/-! ## A callee that changes -/

/-- `{@render (n === 1 ? counter : undefined)?.(n)}`. -/
def tmpl2 : List (Nd TV) :=
  [.render (.read "n" fun v => if strictEq v (.num 1) then rv "counter" else .ret .undef) true [rv "n"]]
/-- Its mount. -/
def c0 := res none0 (mountC ops σ0 P 20 tmpl2 none ⟨0, []⟩)
/-- Its flush with another `n`. -/
def c1 := res none0 (flushC ops σ1 P 20 tmpl2 c0.1 c0.2)
theorem c0_eq : mountC ops σ0 P 20 tmpl2 none ⟨0, []⟩ = .ok (c0.1, c0.2) := done_pair _ (by decide +kernel)
theorem c1_eq : flushC ops σ1 P 20 tmpl2 c0.1 c0.2 = .ok (c1.1, c1.2) := done_pair _ (by decide +kernel)
/-- The rendered raw snippet of `tmpl2`. -/
def raw2 (xs : List (In TV)) : Option (Nat × RawIn TV) := match xs with
  | [.tag a 1 [.raw r]] => some (a, r)
  | _ => none
theorem raw2_eq {xs : List (In TV)} (h : (raw2 xs).isSome = true) : ∃ a r, xs = [.tag a 1 [.raw r]] := by
  unfold raw2 at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- The hypotheses of `raw_removed`. -/
example : ∃ r : RawIn TV, r ∈ rawsL c0.1 ∧ r.b.id ∉ (rawsL c1.1).map (·.b.id) := by
  obtain ⟨a, r, h3⟩ := raw2_eq (xs := c0.1) (by decide +kernel)
  have h4 : calls σ1 P.root (.read "n" fun v => if strictEq v (.num 1) then rv "counter" else .ret .undef) 0 = false := by
    decide +kernel
  have h5 := raw_removed (.mount c0_eq) c1_eq .here (j := 0) (E := P.root) (N := tmpl2) (a := a) (i := 0) (opt := true)
    (args := [rv "n"]) rfl (r := r) (by rw [h3]; rfl) (fun v h1 h2 => by simp [calls, h1, h2] at h4)
  exact ⟨r, by rw [h3]; simp [rawsL, raws], h5.2.1⟩

/-! ## The server and the hydration -/

/-- The server output. -/
def s0 := res ([], []) (sL ops σ0 P 20 P.root tmpl)
theorem s0_eq : sL ops σ0 P 20 P.root tmpl = .ok (s0.1, s0.2) := done_pair _ (by decide +kernel)
/-- The hydration of the server output: the hypotheses of `adopt_order`, `hydrated` and `hydrate_same`. -/
def h0 := res none0 (mountC ops σ0 P 20 tmpl (some (numberL 0 s0.1).1) ⟨(numberL 0 s0.1).2, []⟩)
theorem h0_eq : mountC ops σ0 P 20 tmpl (some (numberL 0 s0.1).1) ⟨(numberL 0 s0.1).2, []⟩ = .ok (h0.1, h0.2) :=
  done_pair _ (by decide +kernel)
#guard Cmd.html (markupL s0.1) = "<i>1</i><div><p>1</p></div>"
/- The events on the server; and the events of the hydration, without a call of `render`, where the element 3 of
    the server-rendered DOM is adopted. -/
#guard s0.2.map kind = [(0, 1), (1, 0)]
#guard (h0.2.log.map kind).map (·.1) = [0, 4, 5, 6]
#guard (rawsL h0.1).map (·.b.el) = [3]

/-- The hypotheses of `server_tag`: a render tag between two nodes. -/
example : ∃ hs l, sL ops σ0 P 20 P.root ([.text (rv "n")] ++ .render (rv "counter") false [rv "n"] :: [.text (rv "n")]) =
    .ok (hs, l) := ⟨_, _, done_pair ([], []) (by decide +kernel)⟩

/-! ## One element, and more -/

/-- What `SingleElement` says, for texts: decided by the parser. -/
def single (s : String) : Bool := match parseHtml (L := Unit) (trim s.toList) with
  | [.element ..] => true
  | _ => false
theorem single_iff (s : String) : SingleElement s.toList ↔ single s = true := by
  unfold SingleElement single
  constructor
  · rintro ⟨_, _, _, _, _, h⟩; rw [h]
  · intro h; split at h
    · rename_i h1; exact ⟨_, _, _, _, _, h1⟩
    · cases h
#guard single " <b>x</b> "
#guard !single "<b></b><i></i>" && !single " x " && !single "<!-- --><b></b>" && !single ""

end SvelteSSR.Pkg10TemplateTags10.Examples
