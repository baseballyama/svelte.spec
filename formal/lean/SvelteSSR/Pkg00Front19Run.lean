/-
  Annex D.7 (SvelteSSR), work package 00-front-19: runs of components with the constructs of `Sx`, on the client
  and after hydration (conformance.runtime.client, conformance.profile.hydration).

  `RunsX` says what a run does with the meaning of the source alone (`Sx.sem`, `semA`): neither the machine nor the
  translation occurs in it. `client_runs`, `client_dom`, `hydrate_runs` and `hydrate_html` are about the machine that
  the command runs. The last part says what the meaning of each new construct is.
-/
import SvelteSSR.Pkg00Front19
import SvelteSSR.Pkg00Front11Server

namespace SvelteSSR.Pkg00Front19

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The specification of a run -/

/-- What `mount` does (sec-mount, component.instance.order): the scripts of the instances run in document order and
    give the `$state` variables their first values `S`; no user effect, attachment or action runs yet. -/
structure CreatedX (p : AppX) (S : Store) (evs : List Ev) : Prop where
  evs : evs = logOf S (p.at false S S).insts
  init : ∀ I ∈ (p.at false S S).insts, InitOk S I

/-- What a flush does that starts with the sources `S` and leaves `S'`, when the last one left `S0`
    (sec-flush, sec-processbatch): the instances that it creates get their first values and nothing else is
    written; the user effects take their turns after all other effects and see the document for `S'`. The order of the
    turns depends on whether the batch traversed the tree twice, which the sources at the start decide (`redo`). -/
structure FlushedX (p : AppX) (late : Bool) (S0 S S' : Store) (evs : List Ev) : Prop where
  init : ∀ I ∈ (p.at late S0 S').news, InitOk S' I
  frame : Same (fun s => ∀ I ∈ (p.at late S0 S').news, s.1 ≠ I.L) S S'
  evs : evs = (p.at late S0 S').upd ++ ((p.at late S0 S').turns (p.at late S0 S).redo).flatMap (uev S0 S' (p.view S'))

/-- A run of a component after `mount`, as `Pkg00Front11.Runs`, by the meaning of the component. The first
    argument is whether the effects have run, with the sources that the last flush left, or nothing after
    `unmount`; the second one are the current sources. -/
inductive RunsX (p : AppX) : Option (Bool × Store) → Store → List Op → List (List Ev × List (DNode Unit)) → Prop
  | nil {d : Option (Bool × Store)} {S : Store} : RunsX p d S [] []
  /-- An event calls handlers on its path at once (`dispatch`); the document waits. -/
  | event {late : Bool} {S0 S : Store} {o : Op} {e : Event} {ops : List Op} {tr : List (List Ev × List (DNode Unit))}
      {r : Ran} : o.fires = some e → r = runActs none true (dispatch e ((p.at late S0 S).clicks [])).flatten S →
      RunsX p (some (late, S0)) r.1 ops tr → RunsX p (some (late, S0)) S (o :: ops) ((r.2.1, p.view S0) :: tr)
  /-- A write runs nothing at once. -/
  | write {late : Bool} {S0 S : Store} {s : Src} {v : Val} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      RunsX p (some (late, S0)) (S.set s v) ops tr → RunsX p (some (late, S0)) S (.write s v :: ops) (([], p.view S0) :: tr)
  /-- `flushSync()`: afterwards the document shows the current sources. -/
  | flush {late : Bool} {S0 S S' : Store} {k : Nat} {ops : List Op} {evs : List Ev}
      {tr : List (List Ev × List (DNode Unit))} : FlushedX p late S0 S S' evs → RunsX p (some (true, S')) S' ops tr →
      RunsX p (some (late, S0)) S (.flush (k + 1) :: ops) ((evs, p.view S') :: tr)
  /-- A flush that may not run any batch. -/
  | none {late : Bool} {S0 S : Store} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      RunsX p (some (late, S0)) S ops tr → RunsX p (some (late, S0)) S (.flush 0 :: ops) (([], p.view S0) :: tr)
  /-- `unmount` empties the target and calls the teardowns of the effects that have run, in tree order. -/
  | unmount {late : Bool} {S0 S : Store} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      RunsX p .none S ops tr →
      RunsX p (some (late, S0)) S (.unmount :: ops) ((stopsOf late (p.at late S0 S).effs0, []) :: tr)
  /-- After `unmount` only writes do something. -/
  | goneWrite {S : Store} {s : Src} {v : Val} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} :
      RunsX p .none (S.set s v) ops tr → RunsX p .none S (.write s v :: ops) (([], []) :: tr)
  | gone {S : Store} {o : Op} {ops : List Op} {tr : List (List Ev × List (DNode Unit))} : (∀ s v, o ≠ .write s v) →
      RunsX p .none S ops tr → RunsX p .none S (o :: ops) (([], []) :: tr)

/-! ## The machine does it -/

theorem view_lower (p : AppX) (S : Store) : p.lower.view S = p.view S := by rw [AppX.view, app_sem]

theorem runs_lower {p : AppX} {d : Option (Bool × Store)} {S : Store} {ops : List Op}
    {tr : List (List Ev × List (DNode Unit))} (h : Runs p.lower d S ops tr) : RunsX p d S ops tr := by
  induction h with
  | nil => exact .nil
  | @event late S0 S o e ops tr r ho hr _ ih =>
    rw [view_lower]
    exact .event ho (by rw [app_sem]; exact hr) ih
  | write _ ih => rw [view_lower]; exact .write ih
  | @flush late S0 S S' k ops evs tr hf _ ih =>
    rw [view_lower]
    exact .flush ⟨by rw [app_sem]; exact hf.init, by rw [app_sem]; exact hf.frame,
      by rw [app_sem, app_sem, ← view_lower]; exact hf.evs⟩ ih
  | none _ ih => rw [view_lower]; exact .none ih
  | @unmount late S0 S ops tr _ ih =>
    have := RunsX.unmount (late := late) (S0 := S0) ih
    rw [app_sem] at this
    exact this
  | goneWrite _ ih => exact .goneWrite ih
  | gone ho _ ih => exact .gone ho ih

/-! ### Effects that do not write -/

/-- The attachment or action assigns nothing. -/
def Hook.quiet (h : Hook) : Bool := h.fn.all Act.quiet

mutual
/-- No effect, attachment or action of a template node assigns a variable. The handlers of events may. -/
def Sx.quiet : Sx → Bool
  | .text _ | .html .. | .render .. => true
  | .el _ _ _ hooks kids | .dyn _ _ _ _ hooks kids => hooks.all Hook.quiet && sxQuiet kids
  | .ifb _ a b => sxQuiet a && sxQuiet b
  | .each _ _ kids | .key _ kids | .const _ kids | .boundary kids => sxQuiet kids
  | .snippet _ body rest | .srec _ body rest => sxQuiet body && sxQuiet rest
  | .comp _ script body => script.all Stmt.quiet && sxQuiet body

/-- `Sx.quiet` of a fragment. -/
def sxQuiet : List Sx → Bool
  | [] => true
  | t :: ts => t.quiet && sxQuiet ts
end

/-- No effect of the component writes. -/
def AppX.quiet (p : AppX) : Bool := p.script.all Stmt.quiet && sxQuiet p.body

theorem hooks_quiet {hs : List Hook} (h : hs.all Hook.quiet = true) : (hs.map Hook.stmt).all Stmt.quiet = true := by
  simpa [List.all_map, Function.comp_def, Hook.stmt, Stmt.quiet, Hook.quiet] using h

theorem iter_quiet {z : List Exp → Tm} {f : (List Exp → Tm) → List Exp → Tm} (hz : ∀ as, (z as).quiet = true)
    (hf : ∀ g : List Exp → Tm, (∀ as, (g as).quiet = true) → ∀ as, (f g as).quiet = true) : ∀ k as, (iter z f k as).quiet = true
  | 0, as => hz as
  | k + 1, as => hf _ (iter_quiet hz hf k) as

mutual
theorem lower_quiet (fuel : Nat) : ∀ (t : Sx) (m : Nat) (sn : List (List Exp → Tm)), (∀ f ∈ sn, ∀ as, (f as).quiet = true) →
    t.quiet = true → (t.lower fuel m sn).quiet = true
  | .text _, _, _, _, _ | .html .., _, _, _, _ => by simp only [Sx.lower, Tm.quiet]
  | .el tag as click hooks kids, m, sn, hs, h => by
    simp only [Sx.quiet, Bool.and_eq_true] at h
    have := lower_quietL fuel kids m sn hs h.2
    simp only [Sx.lower]
    split
    · simpa [Tm.quiet] using this
    · simp only [Tm.quiet, quietL, hooks_quiet h.1, this, Bool.and_self]
  | .dyn ns e as click hooks kids, m, sn, hs, h => by
    simp only [Sx.quiet, Bool.and_eq_true] at h
    simp only [Sx.lower, Tm.quiet, quietL, hooks_quiet h.1, lower_quietL fuel kids (m + 1) sn hs h.2, Bool.and_self]
  | .ifb c a b, m, sn, hs, h => by
    simp only [Sx.quiet, Bool.and_eq_true] at h
    simp only [Sx.lower, Tm.quiet, lower_quietL fuel a m sn hs h.1, lower_quietL fuel b m sn hs h.2, Bool.and_self]
  | .each keyed e body, m, sn, hs, h => by
    simp only [Sx.lower, Tm.quiet, lower_quietL fuel body (m + 1) sn hs (by simpa [Sx.quiet] using h)]
  | .key e body, m, sn, hs, h => by
    simp only [Sx.lower, Tm.quiet, lower_quietL fuel body (m + 1) sn hs (by simpa [Sx.quiet] using h)]
  | .const e rest, m, sn, hs, h => by
    simp [Sx.lower, Tm.quiet, lower_quietL fuel rest (m + 1) sn hs (by simpa [Sx.quiet] using h), Stmt.quiet]
  | .snippet n body rest, m, sn, hs, h => by
    simp only [Sx.quiet, Bool.and_eq_true] at h
    have hb := lower_quietL fuel body (m + n) sn hs h.1
    simp only [Sx.lower, Tm.quiet, List.all_nil, Bool.true_and]
    refine lower_quietL fuel rest m _ (fun f hf as => ?_) h.2
    rcases List.mem_append.mp hf with hf | hf
    · exact hs f hf as
    · cases List.mem_singleton.mp hf
      simp only [Tm.quiet, List.all_nil, hb, Bool.and_self]
  | .srec n body rest, m, sn, hs, h => by
    simp only [Sx.quiet, Bool.and_eq_true] at h
    simp only [Sx.lower, Tm.quiet, List.all_nil, Bool.true_and]
    refine lower_quietL fuel rest m _ (fun f hf as => ?_) h.2
    rcases List.mem_append.mp hf with hf | hf
    · exact hs f hf as
    · cases List.mem_singleton.mp hf
      refine iter_quiet (fun _ => by simp [Tm.quiet, quietL, deepStmt, Stmt.quiet]) (fun g hg as => ?_) fuel as
      simp only [Tm.quiet, List.all_nil, Bool.true_and]
      refine lower_quietL fuel body (m + n) _ (fun f hf as => ?_) h.1
      rcases List.mem_append.mp hf with hf | hf
      · exact hs f hf as
      · cases List.mem_singleton.mp hf; exact hg as
  | .render i args, m, sn, hs, _ => by
    simp only [Sx.lower]
    cases hi : sn[i]? with
    | none => simp [Tm.quiet, quietL]
    | some f => exact hs f (List.mem_of_getElem? hi) args
  | .boundary kids, m, sn, hs, h => by
    simp [Sx.lower, Tm.quiet, lower_quietL fuel kids m sn hs (by simpa [Sx.quiet] using h)]
  | .comp props script body, m, sn, hs, h => by
    simp only [Sx.quiet, Bool.and_eq_true] at h
    simp only [Sx.lower, Tm.quiet, h.1, lower_quietL fuel body _ sn hs h.2, Bool.and_self]

theorem lower_quietL (fuel : Nat) : ∀ (ts : List Sx) (m : Nat) (sn : List (List Exp → Tm)), (∀ f ∈ sn, ∀ as, (f as).quiet = true) →
    sxQuiet ts = true → quietL (lowerL fuel m sn ts) = true
  | [], _, _, _, _ => by simp only [lowerL, quietL]
  | t :: ts, m, sn, hs, h => by
    simp only [sxQuiet, Bool.and_eq_true] at h
    simp only [lowerL, quietL, lower_quiet fuel t m sn hs h.1, lower_quietL fuel ts m sn hs h.2, Bool.and_self]
end

theorem app_quiet {p : AppX} (h : p.quiet = true) : p.lower.tm.quiet = true := by
  simp only [AppX.quiet, Bool.and_eq_true] at h
  simp only [App.tm, AppX.lower, Tm.quiet, h.1, lower_quietL p.fuel p.body _ [] (by simp) h.2, Bool.and_self]

/-! ## The client -/

/-- **A component on the client** (conformance.runtime.client), with `{#key}`, `<svelte:element>`, `{@const}`,
    snippets, boundaries without errors, attachments, actions, and the constructs that this package names, nested without limit: if no effect writes, then
    for all operations `mount` runs the scripts in document order and makes the DOM for the first values, and each
    operation has the side effects, in their order, and leaves the DOM that `RunsX` says. -/
theorem client_runs (p : AppX) (hq : p.quiet = true) (ops : List Op) :
    ∃ (S : Store) (evs : List Ev) (tr : List (List Ev × List (DNode Unit))),
      plain (runClient p.lower ops).2 = (evs, p.view S) :: tr ∧ CreatedX p S evs ∧ RunsX p (some (false, S)) S ops tr := by
  obtain ⟨S, evs, tr, h1, h2, h3⟩ := Pkg00Front11.client_runs p.lower (app_quiet hq) ops
  refine ⟨S, evs, tr, by rw [h1, view_lower], ⟨?_, ?_⟩, runs_lower h3⟩
  · rw [app_sem]; exact h2.evs
  · rw [app_sem]; exact h2.init

/-- **The DOM on the client** (conformance.runtime.client), also when effects write: after `mount`, and after each
    flush that ends in a state that the component reaches, the document is that of the source for the current
    values. -/
theorem client_dom (p : AppX) :
    stripList (mountApp p.lower).1.dom = p.view (mountApp p.lower).1.S ∧
      ∀ {st : Pkg00Front11.St}, Reach p.lower st → ∀ (k : Nat) (n : Node), st.tree = some n → (flushN k st.S n).2 = true →
        stripList ((Op.flush k).run st).1.dom = p.view ((Op.flush k).run st).1.S := by
  refine ⟨by rw [client_mount]; exact view_lower p _, fun h k n hn he => ?_⟩
  rw [← view_lower]
  exact client_flush h k n hn he

/-- **A batch of any component** (conformance.runtime.client, effect.order.siblings, effect.order-update,
    effect.dom.up-to-date): also when effects write, in every state that the component reaches, the document is that of
    the sources `S0` that the last traversal left. A batch first does what the meaning of the source says for the
    sources `S'` that its traversal leaves (the current ones but for the first values of the new instances); then the
    user effects, attachments and actions that run are among its turns and run in their order (`re`: whether there was
    a second round of the traversal), each at most once;
    and each sees the finished document. -/
theorem client_batch {p : AppX} {st : Pkg00Front11.St} (h : Reach p.lower st) (n : Node) (hn : st.tree = some n) :
    ∃ (re late : Bool) (S0 S' : Store) (u : List Ev), stripList (domN n) = p.view S0 ∧ Ext S0 st.S ∧ Ext st.S S' ∧
      (∀ I ∈ (p.at late S0 S').news, InitOk S' I) ∧ Same (fun s => ∀ I ∈ (p.at late S0 S').news, s.1 ≠ I.L) st.S S' ∧
      (batch st.S n).2.1 = (p.at late S0 S').upd ++ u ∧
      (runsOf u).Sublist (((p.at late S0 S').turns re).map (·.1.t)) ∧ ∀ t l d, .run t l d ∈ u → d = p.view S' := by
  obtain ⟨re, late, S0, S', u, h⟩ := Pkg00Front11.client_batch h n hn
  refine ⟨re, late, S0, S', u, ?_⟩
  rw [app_sem, ← view_lower, ← view_lower]
  exact h

/-! ## Hydration -/

/-- **A hydrated component behaves as a mounted one** (conformance.profile.hydration): from the nodes that the
    server renders for the component with the same props, between any other nodes, `hydrate` succeeds, and every
    operation then has the side effects that it has for the mounted component, in the same order, and leaves the same DOM
    between the other nodes, but for comments. Effects may write. -/
theorem hydrate_runs (M : Markers) (p : AppX) (pre post : List (DNode Unit))
    (hpre : ∀ n ∈ pre, n ≠ .comment (M.opening .root)) (ops : List Op) (hs : List (List (DNode Unit)) := []) :
    ∃ r, runHydrate M p.lower (pre ++ bodyNodes M p.lower ++ post) ops (headPieces M p.lower ++ hs) = some r ∧
      r.1.S = (runClient p.lower ops).1.S ∧
      plain r.2 = (plain (runClient p.lower ops).2).map fun s => (s.1, stripList pre ++ s.2 ++ stripList post) :=
  Pkg00Front11.hydrate_runs M p.lower pre post hpre ops hs

/-- What the HTML parser has to make of the output of `render`: the body has the nodes that hydration expects, with those of the
    `{@html}` tags, and the head has the contents of the `<svelte:head>` elements. Markup that `{@html}` inserts can close the
    element around it, and element names of `<svelte:element>` are values, so it is a condition on the output; the command
    checks it. `readBack_of` gives it for output without such values. -/
def ReadBack (M : Markers) (p : AppX) : Prop :=
  parseHtml (Pkg00Front11.render M p.lower) = bodyNodes M p.lower ∧
    splitHeads (M.opening .head) (parseHtml (renderHead M p.lower)) = headPieces M p.lower

instance (M : Markers) (p : AppX) : Decidable (ReadBack M p) := inferInstanceAs (Decidable (_ ∧ _))

/-- `hydrate` with the nodes of `body` in the target and those of `head` in `document.head` (sec-render, sec-hydrate). -/
def hydrateOn (M : Markers) (p : AppX) (body head : Str) (ops : List Op) : Option (Pkg00Front11.St × Trace) :=
  runHydrate M p.lower (parseHtml body) ops (splitHeads (M.opening .head) (parseHtml head))

/-- `ReadBack` for a body that is made of what the serialization can express (`wfList`) in the text of `render`, and a head
    without content. -/
theorem readBack_of {M : Markers} {p : AppX} (h : wfList .html (bodyNodes M p.lower) = true)
    (hs : serList (bodyNodes M p.lower) = Pkg00Front11.render M p.lower) (hh : headPieces M p.lower = [])
    (hr : renderHead M p.lower = []) : ReadBack M p :=
  ⟨by rw [← hs]; exact parse_serialize _ h, by
    rw [hh, hr, show parseHtml ([] : Str) = ([] : List (DNode Unit)) from parse_serialize [] rfl]; rfl⟩

/-- **`hydrate` on the HTML of `render`** (conformance.profile.hydration): if the HTML parser reads the output back
    (`ReadBack`), then `hydrate` on the parsed output succeeds and the component behaves from
    then on as the mounted one. -/
theorem hydrate_html (M : Markers) (p : AppX) (h : ReadBack M p) (ops : List Op) :
    ∃ r, hydrateOn M p (Pkg00Front11.render M p.lower) (renderHead M p.lower) ops = some r ∧
      plain r.2 = plain (runClient p.lower ops).2 := by
  obtain ⟨r, h1, -, h2⟩ := hydrate_runs M p [] [] (fun _ h => by cases h) ops
  refine ⟨r, ?_, h2.trans ?_⟩
  · unfold hydrateOn
    rw [h.1, h.2]
    simpa using h1
  · simp [stripList]

/-- Both together: after `hydrate` on the HTML of `render`, a component whose effects do not write runs as the
    source says (`RunsX`). -/
theorem hydrate_spec (M : Markers) (p : AppX) (h : ReadBack M p) (hq : p.quiet = true)
    (ops : List Op) : ∃ r S evs tr, hydrateOn M p (Pkg00Front11.render M p.lower) (renderHead M p.lower) ops = some r ∧
      plain r.2 = (evs, p.view S) :: tr ∧ CreatedX p S evs ∧ RunsX p (some (false, S)) S ops tr := by
  obtain ⟨r, h1, h2⟩ := hydrate_html M p h ops
  obtain ⟨S, evs, tr, h3, h4, h5⟩ := client_runs p hq ops
  exact ⟨r, S, evs, tr, h1, h2.trans h3, h4, h5⟩

/-! ## Keys of values -/

theorem two_pow (x n : Nat) : 2 ^ (x + 1) * n = 2 * (2 ^ x * n) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ x) 2, Nat.mul_assoc]

theorem decode_code : ∀ (f : Nat) (x c : Nat) (xs : List Nat), 2 ^ x * (2 * codeL xs + 1) ≤ f →
    decodeL f c (2 ^ x * (2 * codeL xs + 1)) = (c + x) :: xs
  | 0, x, c, xs, h => by
    have := Nat.mul_pos (Nat.two_pow_pos x) (Nat.succ_pos (2 * codeL xs))
    simp only [Nat.succ_eq_add_one] at this; omega
  | f + 1, 0, c, xs, h => by
    simp only [Nat.pow_zero, Nat.one_mul] at h ⊢
    have h1 : (2 * codeL xs + 1) % 2 = 1 := by omega
    have h2 : (2 * codeL xs + 1) / 2 = codeL xs := by omega
    have h0 : decodeL f 0 (codeL xs) = xs := by
      cases xs with
      | nil => cases f <;> simp [decodeL, codeL]
      | cons y ys =>
        have := decode_code f y 0 ys (by simp only [codeL] at h; omega)
        simpa [codeL] using this
    simp [decodeL, h1, h2, h0]
  | f + 1, x + 1, c, xs, h => by
    rw [two_pow] at h ⊢
    have hp := Nat.mul_pos (Nat.two_pow_pos x) (Nat.succ_pos (2 * codeL xs))
    simp only [Nat.succ_eq_add_one] at hp
    generalize hn : 2 ^ x * (2 * codeL xs + 1) = n at h hp ⊢
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    have h3 : 2 * n ≠ 0 := by omega
    have := decode_code f x (c + 1) xs (by omega)
    rw [hn] at this
    simp only [decodeL, h1, h2, h3, ite_true, ite_false, this]
    congr 1
    omega

theorem decode_list (xs : List Nat) : decodeL (codeL xs) 0 (codeL xs) = xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa [codeL] using decode_code _ x 0 xs (Nat.le_refl _)

/-- A key stands for one value. -/
theorem ofCode_code (v : Val) : Val.ofCode v.code = v := by
  cases v with
  | undef => rfl
  | prom n =>
    have h1 : (5 * (n + 1)) % 5 = 0 := by omega
    have h2 : 5 * (n + 1) / 5 - 1 = n := by omega
    have h3 : 5 * (n + 1) ≠ 0 := by omega
    simp only [Val.code, Val.ofCode, h1, h2, h3, ite_false]
  | bool b => cases b <;> rfl
  | num n =>
    have h1 : (5 * n + 2) % 5 = 2 := by omega
    have h2 : (5 * n + 2) / 5 = n := by omega
    simp only [Val.code, Val.ofCode, h1, h2]
  | str s =>
    have h1 : (5 * codeL (s.toList.map Char.toNat) + 3) % 5 = 3 := by omega
    have h2 : (5 * codeL (s.toList.map Char.toNat) + 3) / 5 = codeL (s.toList.map Char.toNat) := by omega
    simp only [Val.code, Val.ofCode, h1, h2, decode_list, List.map_map, Function.comp_def, Char.ofNat_toNat, List.map_id',
      String.ofList_toList]
  | list xs =>
    have h1 : (5 * codeL xs + 4) % 5 = 4 := by omega
    have h2 : (5 * codeL xs + 4) / 5 = codeL xs := by omega
    simp only [Val.code, Val.ofCode, h1, h2, decode_list]

theorem code_inj {v w : Val} : v.code = w.code ↔ v = w :=
  ⟨fun h => by rw [← ofCode_code v, h, ofCode_code], fun h => by rw [h]⟩

theorem one_key (k : Nat) : keysOf true (.list [k]) = [k] := by
  simp [keysOf, Val.items, List.eraseDups_cons]

/-! ## What the new constructs mean -/

variable {R : Type} {fuel : Nat} {ns : Ns} {rd : Spec → List Dep} {late : Bool} {S0 S : Store}

theorem each_one {e : CE} {k0 k : Nat} (h0 : e.eval S0 = .list [k0]) (h : e.eval S = .list [k]) (f : Nat → Sem) :
    (semA rd late S0 S).each true e f = if k0 = k then f k else
      { dom := (f k).dom, effs0 := (f k0).effs0, effs := (f k).effs, insts := (f k).insts, clicks := (f k0).clicks
        upd := logOf S (f k).insts ++ stopsOf late (f k0).effs0, news := (f k).insts, used := (f k0).used, redo := false,
        turns := fun _ => fresh (f k).effs } := by
  simp only [semA, h0, h, one_key, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton]
  by_cases hk : k0 = k
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- **`{#key e}`** (key.initial, key.change, key.same): if the value of `e` is the one that it had at the last
    flush, the content stays and is updated; otherwise its scripts, elements and effects are created anew for the
    new key, and then those of the old content are destroyed, whatever else changed. -/
theorem sem_key (e : Exp) (body : List Sx) (L : Path) (env : Env) (sn : List (List CE → Path → Sem)) :
    let c := fun k => semL fuel (semA rd late S0 S) body (L ++ [k]) 0 (env ++ [keyVar k]) sn
    let k0 := ((e.close env).eval S0).code
    let k := ((e.close env).eval S).code
    (Sx.key e body).sem fuel (semA rd late S0 S) L env sn =
      if (e.close env).eval S0 = (e.close env).eval S then c k else
        { dom := (c k).dom, effs0 := (c k0).effs0, effs := (c k).effs, insts := (c k).insts, clicks := (c k0).clicks
          upd := logOf S (c k).insts ++ stopsOf late (c k0).effs0, news := (c k).insts, used := (c k0).used, redo := false,
          turns := fun _ => fresh (c k).effs } := by
  simp only [Sx.sem]
  rw [each_one (e := .un .key (e.close env)) rfl rfl]
  simp only [code_inj]

/-- The element and its attachments and actions, which `<svelte:element>` has for a key. -/
def elemOf (fuel : Nat) (ns : Ns) (A : Alg R) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (kids : List Sx)
    (L : Path) (env : Env) (sn : List (List CE → Path → R)) (k : Nat) : R :=
  A.cons (A.comp (L ++ [k] ++ [0]) (env ++ [keyVar k]) (hookScript hooks) A.nil)
    (A.cons (A.el (dynName ns (Val.ofCode k).text) (closeAttrs (env ++ [keyVar k]) (cook true as)) (closeOn (env ++ [keyVar k]) click)
      (semL fuel A kids (L ++ [k] ++ [1]) 0 (env ++ [keyVar k]) sn)) A.nil)

theorem sem_dyn (e : Exp) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook)
    (kids : List Sx) (L : Path) (env : Env) (sn : List (List CE → Path → Sem)) :
    (Sx.dyn ns e as click hooks kids).sem fuel (semA rd late S0 S) L env sn =
      (semA rd late S0 S).each true (.un .elem (e.close env)) (elemOf fuel ns (semA rd late S0 S) as click hooks kids L env sn) := by
  simp only [Sx.sem]; rfl

/-- **`<svelte:element this={e}>`** (svelte-element.create, svelte-element.falsy): nothing for a falsy value;
    otherwise one element with the name that the value gives, its attributes and its content. -/
theorem dyn_dom (e : Exp) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook)
    (kids : List Sx) (L : Path) (env : Env) (sn : List (List CE → Path → Sem)) :
    ((Sx.dyn ns e as click hooks kids).sem fuel (semA rd late S0 S) L env sn).dom =
      let v := (e.close env).eval S
      let k := (Val.str v.text).code
      if v.truthy then
        [.element (dynName ns v.text).ns v.text.toList (attrsDom ((closeAttrs (env ++ [keyVar k]) (cook true as)).map fun a => (a.1, a.2.eval S))) []
          (semL fuel (semA rd late S0 S) kids (L ++ [k] ++ [1]) 0 (env ++ [keyVar k]) sn).dom]
      else [] := by
  rw [sem_dyn]
  by_cases h : ((e.close env).eval S).truthy = true
  · simp [semA, CE.eval, Un.app, h, one_key, elemOf, ofCode_code]
    exact ⟨rfl, rfl⟩
  · simp [semA, CE.eval, Un.app, h, keysOf, Val.items]

/-- (svelte-element.tag-same, svelte-element.tag-change): with the same name the element stays and is updated; with
    another one its content is created anew and then the old one is destroyed. -/
theorem dyn_change (e : Exp) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook)
    (kids : List Sx) (L : Path) (env : Env) (sn : List (List CE → Path → Sem))
    (h0 : ((e.close env).eval S0).truthy = true) (h : ((e.close env).eval S).truthy = true) :
    let c := elemOf fuel ns (semA rd late S0 S) as click hooks kids L env sn
    let k0 := (Val.str ((e.close env).eval S0).text).code
    let k := (Val.str ((e.close env).eval S).text).code
    (Sx.dyn ns e as click hooks kids).sem fuel (semA rd late S0 S) L env sn =
      if ((e.close env).eval S0).text = ((e.close env).eval S).text then c k else
        { dom := (c k).dom, effs0 := (c k0).effs0, effs := (c k).effs, insts := (c k).insts, clicks := (c k0).clicks
          upd := logOf S (c k).insts ++ stopsOf late (c k0).effs0, news := (c k).insts, used := (c k0).used, redo := false,
          turns := fun _ => fresh (c k).effs } := by
  simp only
  rw [sem_dyn, each_one (e := .un .elem (e.close env)) (k0 := (Val.str ((e.close env).eval S0).text).code)
    (k := (Val.str ((e.close env).eval S).text).code) (by simp [CE.eval, Un.app, h0]) (by simp [CE.eval, Un.app, h])]
  simp only [code_inj, Val.str.injEq]

/-- (svelte-element.tag-toggle): from a falsy value to a name the element is created, and from a name to a falsy
    value it is destroyed. -/
theorem dyn_toggle (e : Exp) (as : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook)
    (kids : List Sx) (L : Path) (env : Env) (sn : List (List CE → Path → Sem)) :
    let c := elemOf fuel ns (semA rd late S0 S) as click hooks kids L env sn
    let x := (Sx.dyn ns e as click hooks kids).sem fuel (semA rd late S0 S) L env sn
    (((e.close env).eval S0).truthy = false → ((e.close env).eval S).truthy = true →
      let k := (Val.str ((e.close env).eval S).text).code
      x.upd = logOf S (c k).insts ∧ x.news = (c k).insts ∧ x.turns = fun _ => fresh (c k).effs) ∧
    (((e.close env).eval S0).truthy = true → ((e.close env).eval S).truthy = false →
      let k0 := (Val.str ((e.close env).eval S0).text).code
      x.upd = stopsOf late (c k0).effs0 ∧ x.news = [] ∧ x.turns = (fun _ => []) ∧ x.dom = []) := by
  simp only
  rw [sem_dyn]
  constructor <;> intro h0 h <;>
    simp [semA, CE.eval, Un.app, h0, h, keysOf, Val.items, List.eraseDups_cons, stopsOf]

/-- **`{@const x = e}`** (const.derived): the fragment has the meaning that it has with a derived `x` in its scope. -/
theorem sem_const (e : Exp) (rest : List Sx) (L : Path) (env : Env) (sn : List (List CE → Path → Sem)) :
    let r := semL fuel (semA rd late S0 S) rest L 0 (env ++ [.memo (L, env.length) (e.close env)]) sn
    let x := (Sx.const e rest).sem fuel (semA rd late S0 S) L env sn
    x.dom = r.dom ∧ x.effs = r.effs ∧ x.clicks = r.clicks ∧ x.upd = r.upd ∧ x.news = r.news ∧ x.turns = r.turns ∧
      logOf S x.insts = logOf S r.insts := by
  simp [Sx.sem, semA, scriptEffs, logOf, scriptLog]

/-- **`{@render s(args)}`** (render.renders, snippet.scope.closure, snippet.params.reactive): next to its snippet block, or
    anywhere below it in a scope `env ++ e`, the DOM is that of the body of the snippet in the scope `env` of the snippet
    block, with each parameter reading the expression of the render tag in the scope of the tag. -/
theorem render_dom (n : Nat) (body : List Sx) (args : List Exp) (L L' : Path) (env e : Env)
    (sn : List (List CE → Path → Sem)) :
    let s : List CE → Path → Sem := fun args L' =>
      (semA rd late S0 S).comp L' (env ++ paramEnv n args) [] (semL fuel (semA rd late S0 S) body L' 0 (env ++ paramEnv n args) sn)
    let x := (Sx.render sn.length args).sem fuel (semA rd late S0 S) L' (env ++ e) (sn ++ [s])
    let r := semL fuel (semA rd late S0 S) body L' 0 (env ++ paramEnv n (args.map (·.close (env ++ e)))) sn
    (∀ rest, (Sx.snippet n body rest).sem fuel (semA rd late S0 S) L env sn =
      (semA rd late S0 S).comp L env [] (semL fuel (semA rd late S0 S) rest L 0 env (sn ++ [s]))) ∧
      x.dom = r.dom ∧ x.effs = r.effs ∧ x.upd = r.upd ∧ x.turns = r.turns ∧ x.news = r.news := by
  simp [Sx.sem, semA, scriptEffs]

/-- The turns of the attachments and actions of one element: in the order of the source text (use.order.element). -/
def hookTurns (late : Bool) (L : Path) (env : Env) (hooks : List Hook) : List (Spec × Bool) :=
  (scriptEffs false L 0 env (hookScript hooks)).map (·, !late)

theorem hooks_late (L : Path) (env : Env) : ∀ (hooks : List Hook) (j : Nat),
    scriptEffs true L j env (hookScript hooks) = [] ∧
      (scriptEffs false L j env (hookScript hooks)).map (fun x => (x.k, x.l, x.fn, x.td)) =
        hooks.map fun h => (if h.use then .mount else .user, h.l, h.fn.map (Act.close env), h.td)
  | [], _ => ⟨rfl, rfl⟩
  | h :: hs, j => by
    obtain ⟨h1, h2⟩ := hooks_late L env hs (j + 1)
    simp only [hookScript] at h1 h2
    obtain ⟨u, l, fn, td⟩ := h
    cases u <;> simp [hookScript, scriptEffs, Hook.stmt, Stmt.bind, h1, h2, specOf]

/-- **The order of attachments and actions** (use.order.tree, use.order.svelte-element): those of an element take
    their turns after all effects, attachments and actions of its content; those of a new element of
    `<svelte:element>` before them. -/
theorem hook_order (tag : EName) (as : List AttrX) (click : List (Hnd (List Act)))
    (hooks : List Hook) (hh : hooks ≠ []) (re : Bool) (kids : List Sx) (L : Path) (env : Env)
    (sn : List (List CE → Path → Sem)) :
    ((Sx.el tag as click hooks kids).sem fuel (semA rd late S0 S) L env sn).turns re =
      (semL fuel (semA rd late S0 S) kids (L ++ [0]) 0 env sn).turns re ++ hookTurns late L env hooks ∧
    ∀ k, (elemOf fuel ns (semA rd late S0 S) as click hooks kids L env sn k).turns re =
      hookTurns late (L ++ [k] ++ [0]) (env ++ [keyVar k]) hooks ++
        (semL fuel (semA rd late S0 S) kids (L ++ [k] ++ [1]) 0 (env ++ [keyVar k]) sn).turns re := by
  have hh : hooks.isEmpty = false := by cases hooks <;> simp_all
  constructor
  · simp [Sx.sem, hh, semA, hookTurns]
  · intro k; simp [elemOf, semA, hookTurns]

end SvelteSSR.Pkg00Front19
