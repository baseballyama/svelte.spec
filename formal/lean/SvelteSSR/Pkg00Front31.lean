/-
  Annex D.7 (SvelteSSR), work package 00-front-31: the output of `render` is read back for the joined language
  (conformance.profile.hydration, conformance.runtime.client).

  * `AppZ.reads` is the condition of package 00-front-28 for a component of the joined language (package 00-front-27), with bindings, titles,
    attachments, `{#await}`, exceptions and boundaries: a decidable condition on its source with its props. It is about the translation of
    the component by its nodes in the server output only. `$state` variables have the values of their initial values (`declT`);
  * `runReadZ` hydrates with the HTML parser of package 00-front-28. `hydrate_reads_z`, `reads_settled_z`, `render_reads_z` are
    `hydrate_html_z`, `hydrate_settled_z` and `render_source_z` without the hypothesis that the output is read back;
  * `AppZ.out`: an attachment or an action with a value that changes stands before a void element and not in it, so such a component can be
    read back (`void_toE`, `out_same`).
-/
import SvelteSSR.Pkg00Front27Same
import SvelteSSR.Pkg00Front28Recover

namespace SvelteSSR.Pkg00Front31

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Part HA encL attrsY ordered renderY renderHeadY bodyY headY cliL propsL stampL srvL titlesL)
open SvelteSSR.Pkg00Front26 (W serverThrow)
open SvelteSSR.Pkg00Front27
open SvelteSSR.Pkg00Front28 (parseBody parseHead)

set_option autoImplicit false

/-! ## What stands in a void element -/

mutual
/-- `innerE` of package 00-front-27 as nodes of the joined language. -/
def innerZ : Sx → List Yz
  | .comp ps sc body => [.comp ps (sc.map .old) (innerZL body)]
  | .ifb c a b => [.ifb c (innerZL a) (innerZL b)]
  | .key e body => [.key e (innerZL body)]
  | _ => []

/-- `innerZ` of each node. -/
def innerZL : List Sx → List Yz
  | [] => []
  | n :: ns => innerZ n ++ innerZL ns
end

/-- The part puts nothing into the element. -/
def bare (p : Part) : Bool := p.inner.isEmpty

mutual
/-- The node with the effects of attachments and actions of a void element before it: an element without content cannot have them in it. They keep
    their order among the effects, since the element has no other one before them. -/
def outN : Yz → List Yz
  | .el tag ps kids => if isVoid tag.toList && kids.isEmpty then innerZL (ps.flatMap Part.inner) ++ [.el tag (ps.filter bare) []] else [.el tag ps (outNL kids)]
  | .dyn e ps kids => [.dyn e ps (outNL kids)]
  | .ifb c a b => [.ifb c (outNL a) (outNL b)]
  | .each keyed e body => [.each keyed e (outNL body)]
  | .key e body => [.key e (outNL body)]
  | .const e rest => [.const e (outNL rest)]
  | .snippet n body rest => [.snippet n (outNL body) (outNL rest)]
  | .srec n body rest => [.srec n (outNL body) (outNL rest)]
  | .comp props script body => [.comp props script (outNL body)]
  | .two n a b rest => [.two n (outNL a) (outNL b) (outNL rest)]
  | .await e pend tn ct has => [.await e (outNL pend) (outNL tn) (outNL ct) has]
  | .boundary kids onerror hasF failed hasP pending => [.boundary (outNL kids) onerror hasF (outNL failed) hasP (outNL pending)]
  | .latch c rest => [.latch c (outNL rest)]
  | .text e => [.text e]
  | .html e => [.html e]
  | .render i args => [.render i args]
  | .title e => [.title e]
  | .pick c i j args => [.pick c i j args]
  | .renderTwo i first n args => [.renderTwo i first n args]

/-- `outN` of a fragment. -/
def outNL : List Yz → List Yz
  | [] => []
  | n :: ns => outN n ++ outNL ns
end

/-- The component with these effects before its void elements. -/
def _root_.SvelteSSR.Pkg00Front27.AppZ.out (p : AppZ) : AppZ := { p with body := outNL p.body }

theorem toEL_append (m : Nat) : ∀ a b : List Yz, toEL m (a ++ b) = toEL m a ++ toEL m b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, toEL, toEL_append m a b, List.append_assoc]

/-- A script without effects with statements is that of package 00-front-26. -/
theorem script_old (n : Nat) (sc : List Stmt) (b : List Pkg00Front26.Yx) : scriptE n (sc.map .old) b = (sc, b) := by
  have h1 : ∀ sc : List Stmt, hasProg (sc.map .old) = false := by
    intro sc; induction sc with
    | nil => rfl
    | cons s ss ih => exact ih
  have h2 : ∀ sc : List Stmt, olds (sc.map .old) = sc := by
    intro sc; induction sc with
    | nil => rfl
    | cons s ss ih => exact congrArg (s :: ·) ih
  unfold scriptE; rw [h1, h2]; rfl

mutual
theorem inner_toE : ∀ (n : Sx) (m : Nat), toEL m (innerZ n) = innerE n
  | .comp ps sc body, m => by simp only [innerZ, toEL, Yz.toE, innerE, innerL_toE body, script_old, List.append_nil]
  | .ifb c a b, m => by simp only [innerZ, toEL, Yz.toE, innerE, innerL_toE a, innerL_toE b, List.append_nil]
  | .key e body, m => by simp only [innerZ, toEL, Yz.toE, innerE, innerL_toE body, List.append_nil]
  | .text _, _ | .html .., _ | .el .., _ | .dyn .., _ | .each .., _ | .const .., _ | .snippet .., _ | .srec .., _ | .render .., _ | .boundary .., _ => rfl

theorem innerL_toE : ∀ (ns : List Sx) (m : Nat), toEL m (innerZL ns) = innerL ns
  | [], _ => rfl
  | n :: ns, m => by simp only [innerZL, innerL, toEL_append, inner_toE n, innerL_toE ns]
end

/-- A part that puts something into the element is nothing else: it has no attribute, listener or attachment. -/
theorem inner_only (tag : String) {p : Part} (h : bare p = false) : p.attrs = [] ∧ p.hnds tag = [] ∧ p.hooks = [] ∧ p.isBind = false := by
  cases p <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | cases h

theorem flatMap_filter {α β : Type} {f : α → List β} {q : α → Bool} (h : ∀ x, q x = false → f x = []) : ∀ xs : List α, (xs.filter q).flatMap f = xs.flatMap f
  | [] => rfl
  | x :: xs => by
    cases hq : q x with
    | true => rw [List.filter_cons_of_pos hq, List.flatMap_cons, List.flatMap_cons, flatMap_filter h xs]
    | false => rw [List.filter_cons_of_neg (by simp [hq]), List.flatMap_cons, h x hq, flatMap_filter h xs]; rfl

theorem inner_bare : ∀ ps : List Part, (ps.filter bare).flatMap Part.inner = []
  | [] => rfl
  | p :: ps => by
    cases h : bare p with
    | true =>
      rw [List.filter_cons_of_pos h, List.flatMap_cons, inner_bare ps, List.append_nil]
      exact List.isEmpty_iff.mp h
    | false => rw [List.filter_cons_of_neg (by simp [h])]; exact inner_bare ps

theorem ordered_bare (tag : String) (ps : List Part) : (ordered (ps.filter bare)).flatMap (Part.hnds tag) = (ordered ps).flatMap (Part.hnds tag) := by
  unfold ordered
  simp only [List.flatMap_append, List.filter_filter]
  congr 1
  · rw [← flatMap_filter (q := bare) (f := Part.hnds tag) (fun p h => (inner_only tag h).2.1) (ps.filter Part.isBind), List.filter_filter]
    simp only [Bool.and_comm]
  · rw [← flatMap_filter (q := bare) (f := Part.hnds tag) (fun p h => (inner_only tag h).2.1) (ps.filter fun p => !p.isBind), List.filter_filter]
    simp only [Bool.and_comm]

/-- **The translation of a void element with attachments and actions that change** (conformance.profile.hydration, attach.change): `outN` gives the
    nodes that `Yz.toE` puts into the element, in the same order, and after them the same element with nothing in it. The nodes `focusE` for `autofocus` are behind it in both. -/
theorem void_toE (m : Nat) (tag : String) (ps : List Part) (h : isVoid tag.toList = true) :
    ∃ x : List Pkg00Front26.Yx → Pkg00Front26.Yx, (Yz.el tag ps []).toE m = x (innersE ps) :: focusE ps ∧ toEL m (outN (.el tag ps [])) = innersE ps ++ x [] :: focusE ps := by
  refine ⟨fun kids => .el tag (attrsY tag false ps) ((ordered ps).flatMap (Part.hnds tag)) (ps.flatMap Part.hooks) kids, rfl, ?_⟩
  have ha : attrsY tag false (ps.filter bare) = attrsY tag false ps := by
    unfold attrsY; rw [flatMap_filter fun p h => (inner_only tag h).1]
  have hf : focusE (ps.filter bare) = focusE ps := by
    unfold focusE; rw [flatMap_filter fun p h => (inner_only tag h).1]
  simp only [outN, h, hf, List.isEmpty_nil, Bool.and_self, ite_true, toEL_append, innerL_toE, toEL, Yz.toE, onlyHtmlZ, ha, ordered_bare,
    flatMap_filter (q := bare) (f := Part.hooks) (fun p h => (inner_only tag h).2.2.1), innersE, inner_bare, innerL, List.append_nil, List.singleton_append]

mutual
/-- No void element has an attachment or an action that changes. -/
def dryN : Yz → Bool
  | .el tag ps kids => (!(isVoid tag.toList && kids.isEmpty) || ps.all bare) && dryL kids
  | .dyn _ _ kids => dryL kids
  | .ifb _ a b => dryL a && dryL b
  | .each _ _ body => dryL body
  | .key _ body => dryL body
  | .const _ rest => dryL rest
  | .snippet _ body rest | .srec _ body rest => dryL body && dryL rest
  | .comp _ _ body => dryL body
  | .latch _ rest => dryL rest
  | .two _ a b rest => dryL a && dryL b && dryL rest
  | .await _ pend tn ct _ => dryL pend && dryL tn && dryL ct
  | .boundary kids _ _ failed _ pending => dryL kids && dryL failed && dryL pending
  | _ => true

/-- `dryN` of each node. -/
def dryL : List Yz → Bool
  | [] => true
  | n :: ns => dryN n && dryL ns
end

theorem inners_nil : ∀ {ps : List Part}, ps.all bare = true → ps.flatMap Part.inner = []
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, inners_nil h.2, List.isEmpty_iff.mp h.1]; rfl

mutual
theorem out_dry : ∀ n : Yz, dryN n = true → outN n = [n]
  | .el tag ps kids, h => by
    simp only [dryN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [outN]
    split
    · rename_i hv
      rw [hv] at h
      have hb := h.1.resolve_left (by simp)
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hv
      rw [inners_nil hb, List.filter_eq_self.mpr (List.all_eq_true.mp hb), hv.2]; rfl
    · rw [out_dryL kids h.2]
  | .dyn e ps kids, h => by simp only [dryN] at h; simp only [outN, out_dryL kids h]
  | .ifb c a b, h => by simp only [dryN, Bool.and_eq_true] at h; simp only [outN, out_dryL a h.1, out_dryL b h.2]
  | .each keyed e body, h => by simp only [dryN] at h; simp only [outN, out_dryL body h]
  | .key e body, h => by simp only [dryN] at h; simp only [outN, out_dryL body h]
  | .const e rest, h => by simp only [dryN] at h; simp only [outN, out_dryL rest h]
  | .snippet n body rest, h => by simp only [dryN, Bool.and_eq_true] at h; simp only [outN, out_dryL body h.1, out_dryL rest h.2]
  | .srec n body rest, h => by simp only [dryN, Bool.and_eq_true] at h; simp only [outN, out_dryL body h.1, out_dryL rest h.2]
  | .comp props script body, h => by simp only [dryN] at h; simp only [outN, out_dryL body h]
  | .latch c rest, h => by simp only [dryN] at h; simp only [outN, out_dryL rest h]
  | .two n a b rest, h => by simp only [dryN, Bool.and_eq_true] at h; simp only [outN, out_dryL a h.1.1, out_dryL b h.1.2, out_dryL rest h.2]
  | .await e pend tn ct has, h => by simp only [dryN, Bool.and_eq_true] at h; simp only [outN, out_dryL pend h.1.1, out_dryL tn h.1.2, out_dryL ct h.2]
  | .boundary kids onerror hasF failed hasP pending, h => by
    simp only [dryN, Bool.and_eq_true] at h; simp only [outN, out_dryL kids h.1.1, out_dryL failed h.1.2, out_dryL pending h.2]
  | .text _, _ | .html _, _ | .render .., _ | .title _, _ | .pick .., _ | .renderTwo .., _ => rfl

theorem out_dryL : ∀ ns : List Yz, dryL ns = true → outNL ns = ns
  | [], _ => rfl
  | n :: ns, h => by
    simp only [dryL, Bool.and_eq_true] at h
    simp only [outNL, out_dry n h.1, out_dryL ns h.2, List.singleton_append]
end

/-- Other components stay as they are. -/
theorem out_same {p : AppZ} (h : dryL p.body = true) : p.out = p := by
  unfold AppZ.out; rw [out_dryL _ h]

/-! ## The output of `render` is read back -/

/-- **The server output of the component with its props is read back** (conformance.profile.hydration): a condition on the source, computed from its translation
    (`goodT` of package 00-front-28). `thr` says whether some expression can throw. -/
def _root_.SvelteSSR.Pkg00Front27.AppZ.reads (thr : Bool) (p : AppZ) : Bool := (p.prog true thr).lower.reads

/-- A component that is hydrated: `hydrate` on what the HTML parser of package 00-front-28 makes of the two strings, then the operations. -/
def runReadZ (M : Markers) (thr : Bool) (p : AppZ) (body head : Str) (ops : List OpZ) : Option (StZ × List StepZ) :=
  (hydrateW M thr p (parseBody body) (parseHead head)).map fun w =>
    let m := startZ w
    let r := opsZ ops m.1
    (r.1, m.1.see m.2 :: r.2)

/-- On the nodes of the server output `hydrate` leaves the machine of `mount` for the hydrated program. -/
theorem adopted_z (M : Markers) (thr : Bool) (p : AppZ) :
    hydrateW M thr p (bodyY true M (p.prog true thr).lower) (headY true M (p.prog true thr).lower) = some (p.mount true thr) := by
  obtain ⟨r, h1, h2, h3, -, h5⟩ := Pkg00Front22.hydrate_runs M (p.prog true thr).lower [] [] (fun _ h => by cases h) []
  simp only [List.nil_append, List.append_nil, Pkg00Front22.runHydrate, Option.map_eq_some_iff] at h1
  obtain ⟨x, hx, rfl⟩ := h1
  have he : x.2 = (Pkg00Front22.mountApp (p.prog true thr).lower).2 := by
    simp only [Pkg00Front22.runOps, Pkg00Front22.runClient, plain, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at h5
    exact h5.1.1
  have h2 : x.1.S = (Pkg00Front22.mountApp (p.prog true thr).lower).1.S := h2
  have h3 : x.1.tree = some (Pkg00Front22.inst (p.prog true thr).lower.tm [] [] .empty).n := h3
  unfold hydrateW
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl⟩, hx, Option.bind_some, h3, Option.map_some, h2, he]
  rfl

/-- The parser reads the two strings of `render` back. It can be decided for a component with its props; `reads_back` proves it from `AppZ.reads`, which
    refuses some components for which it holds, such as those with an `{@html}` string in which the parser implies end tags. -/
def BackZ (M : Markers) (thr : Bool) (p : AppZ) : Prop :=
  parseBody (renderY M (p.prog true thr).lower) = bodyY true M (p.prog true thr).lower ∧
    parseHead (renderHeadY M (p.prog true thr).lower) = headY true M (p.prog true thr).lower

instance (M : Markers) (thr : Bool) (p : AppZ) : Decidable (BackZ M thr p) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The condition on the source is enough** (conformance.profile.hydration). -/
theorem reads_back {M : Markers} (hM : M.OK) {thr : Bool} {p : AppZ} (h : p.reads thr = true) : BackZ M thr p :=
  ⟨Pkg00Front28.read_body hM h, Pkg00Front28.read_head hM h⟩

/-- `hydrate_reads_z` for a component whose output was checked. -/
theorem hydrate_back_z (M : Markers) (thr : Bool) (p : AppZ) (h : BackZ M thr p) (ops : List OpZ) :
    runReadZ M thr p (renderY M (p.prog true thr).lower) (renderHeadY M (p.prog true thr).lower) ops = some (runZ true thr p ops) := by
  unfold runReadZ
  rw [h.1, h.2, adopted_z M thr p]; rfl

/-- **`hydrate` on the HTML of `render`, for any component of the joined language that satisfies the condition on its source**
    (conformance.profile.hydration, sec-hydrate): it succeeds, and for all operations, also events with inputs of the user, promises that settle and a
    `reset()`, each step has the same side effects in the same order, the same nodes, properties, head, title and focus and the same
    outcome as the hydrated program that is started without a document. -/
theorem hydrate_reads_z {M : Markers} (hM : M.OK) (thr : Bool) (p : AppZ) (h : p.reads thr = true) (ops : List OpZ) :
    runReadZ M thr p (renderY M (p.prog true thr).lower) (renderHeadY M (p.prog true thr).lower) ops = some (runZ true thr p ops) :=
  hydrate_back_z M thr p (reads_back hM h) ops

/-- **Any component of the joined language after hydration** (conformance.profile.hydration, conformance.runtime.client): `render` returns two strings, `hydrate` runs
    on what the parser makes of them, and any operations follow. If the next `flushSync()` returns and throws nothing, no task is
    left, and the nodes and the properties of the elements are the views of what the source means for the current values. -/
theorem reads_settled_z {M : Markers} (hM : M.OK) (thr : Bool) (p : AppZ) (h : p.reads thr = true) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops : List OpZ) :
    ∃ r, runReadZ M thr p s.1 s.2 ops = some r ∧ ReachedZ true thr p r.1 ∧
      ∀ k, (opZ (.flush k) r.1).1.w.dead = false → (opZ (.flush k) r.1).1.w.halt = none →
        let z' := (opZ (.flush k) r.1).1
        let m := (p.prog true thr).sem (seeA z'.w.S)
        z'.w.tasks = [] ∧ m.cur ∧ z'.y.body = cliL (stampL z'.y.ovsAt 0 (liveL true m.dom)) ∧ z'.y.props = propsL (stampL z'.y.ovsAt 0 (liveL true m.dom)) := by
  have hs' : s = (renderY M (p.prog true thr).lower, renderHeadY M (p.prog true thr).lower) := by
    unfold renderZ at hs; dsimp only at hs; split at hs
    · cases hs
    · exact (Except.ok.inj hs).symm
  subst hs'
  have hr : ReachedZ true thr p (runZ true thr p ops).1 := reachedZ_ops ops .start
  refine ⟨_, hydrate_reads_z hM thr p h ops, hr, fun k hd hn => ?_⟩
  obtain ⟨⟨a, _, b⟩, c, d, _⟩ := client_all_z hr k hd hn
  exact ⟨a, b, c, d⟩

/-- **What the browser sees of `render`** (conformance.profile.hydration): if `render` returns, the parser makes of its two strings the server view of the nodes of
    the translation, and these are, without comments and empty texts, those that the source means for the first values. -/
theorem render_reads_z {M : Markers} (hM : M.OK) (thr : Bool) (p : AppZ) (h : p.reads thr = true) {s : Str × Str} (hs : renderZ M thr p = .ok s) :
    parseBody s.1 = srvL none (liveL true (Pkg00Front22.outNodes M (p.prog true thr).lower)) ∧
      parseHead s.2 = headY true M (p.prog true thr).lower ∧
      stripList (showL (Pkg00Front22.outNodes M (p.prog true thr).lower)) =
        trimL ((p.prog true thr).sem (seeA (Pkg00Front22.mountApp (p.prog true thr).lower).1.S)).dom := by
  have hs' : s = (renderY M (p.prog true thr).lower, renderHeadY M (p.prog true thr).lower) := by
    unfold renderZ at hs; dsimp only at hs; split at hs
    · cases hs
    · exact (Except.ok.inj hs).symm
  subst hs'
  refine ⟨Pkg00Front28.read_body hM h, Pkg00Front28.read_head hM h, ?_⟩
  obtain ⟨n, g1, g2, _⟩ := Pkg00Front22.client_mount (p.prog true thr)
  rw [← g2]
  cases g1
  simp only [Pkg00Front22.outNodes, rootOut, showL, showN, showL_append, stripList, stripNode, List.cons_append, List.nil_append, stripList_append,
    List.append_nil, Pkg00Front22.srv_dom]

/-- **A hydrated component and a mounted one** (conformance.profile.hydration): `hydrate` runs on what the parser makes of the output of `render`, and `mount`
    creates the same component elsewhere; each has its own operations and then a `flushSync()` that returns and throws nothing. If the
    expressions of the source now have the same values in both, both have the same nodes, effects and elements with handlers. -/
theorem reads_agree_z {M : Markers} (hM : M.OK) (thr : Bool) (p : AppZ) (h : p.reads thr = true) {s : Str × Str} (hs : renderZ M thr p = .ok s) (ops ops' : List OpZ) :
    ∃ r, runReadZ M thr p s.1 s.2 ops = some r ∧ ∀ k k',
      let z := (opZ (.flush k) r.1).1
      let y := (opZ (.flush k') (runZ false thr p ops').1).1
      z.w.dead = false → z.w.halt = none → y.w.dead = false → y.w.halt = none → agree thr p z.w.S y.w.S = true →
        z.y.raw = y.y.raw ∧ z.w.t.ends.map (·.spec) = y.w.t.ends.map (·.spec) ∧ z.y.rows.map Pkg00Front25.bare = y.y.rows.map Pkg00Front25.bare ∧
          z.w.tasks = [] ∧ y.w.tasks = [] := by
  obtain ⟨r, h1, h2, _⟩ := reads_settled_z hM thr p h hs ops
  refine ⟨r, h1, ?_⟩
  intro k k' z y hz hz' hy hy' ha
  have h3 : ReachedZ false thr p (runZ false thr p ops').1 := reachedZ_ops ops' .start
  obtain ⟨a1, a2, a3⟩ := agree_same ha
  obtain ⟨⟨b1, _⟩, _, _, ⟨b2, _⟩, b3⟩ := client_all_z h2 k hz hz'
  obtain ⟨⟨c1, _⟩, _, _, ⟨c2, _⟩, c3⟩ := client_all_z h3 k' hy hy'
  have g1 := (settled_source (settled_z h2 k hz hz').2.2.1).1
  have g2 := (settled_source (settled_z h3 k' hy hy').2.2.1).1
  refine ⟨?_, b2.trans (a2.trans c2.symm), b3.trans ((congrFun a3 []).trans c3.symm), b1, c1⟩
  rw [raw_of hz g1, raw_of hy g2]
  exact congrArg (liveL true) a1

end SvelteSSR.Pkg00Front31
