/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: the requirements on `<svelte:boundary>` on the client
  (sec-svelte-boundary-client), stated on the definitions that the command `boundary` runs.

  Each theorem holds for every template, every function of a reaction (`Ex`), every value of the properties, every type of
  values and exceptions, and every state. The way from the node that throws to the boundary is `Cr`/`CrL` (creation) or
  `Wk`/`WkL` (walks of a flush, code outside the rendering process); `create_*`, `rerun_*`, `effect_fails`, `handler_fails` and
  `timer_fails` say which functions throw at such a node.
-/
import SvelteRender.Pkg16SpecialElements11Content
import SvelteRender.Pkg16SpecialElements11Props
import SvelteRender.Pkg16SpecialElements11Throws

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type} [Vals V] (cfg : Cfg V X) (env : Env V)

/-! ## Content and properties -/

/-- svelte-boundary.content: a run in which no boundary takes an exception (and none shows a pending snippet) has the
    outcomes, the events of user code and the document of the run of the template in which each boundary is replaced by its
    content as a group of nodes: the same nodes, with the same identity, in the same places. -/
theorem content_in_place (n : Nat) (ts : List (Tm V X)) (ops : List (Op V)) (hq : Quiet (run cfg n env (lowerL ts) ops).st.log)
    (sv : V → String) (sx : X → String) :
    (run cfg n env (stripL (lowerL ts)) ops).outs = (run cfg n env (lowerL ts) ops).outs ∧
    (run cfg n env (stripL (lowerL ts)) ops).st.log.filter Ev.user = (run cfg n env (lowerL ts) ops).st.log.filter Ev.user ∧
    domL sv sx (run cfg n env (stripL (lowerL ts)) ops).kids = domL sv sx (run cfg n env (lowerL ts) ops).kids := by
  have h := run_strip env cfg n (lowerL ts) ops hq
  exact ⟨h.outs, h.st.log, by rw [h.kids]; exact domL_strip sv sx _ h.shown⟩

section
variable {pre post body : List (Tm V X)}

omit [Vals V] in
/-- svelte-boundary.snippet-props, for the content: a snippet block `failed` or `pending` that is a direct child is no part of
    the content: the content that is created is that of the other children. -/
theorem snippet_not_content {n : String} (hn : n = "failed" ∨ n = "pending") (as : Attrs V) (o : List (Tm V X)) :
    ∃ oe fu ftbl pu pt, lower (.bnd as o (pre ++ .snip n body :: post)) = .bnd oe fu ftbl pu pt (content (lowerL (pre ++ post))) :=
  ⟨_, _, _, _, _, by simp only [lower, content_child hn]; rfl⟩

/-- svelte-boundary.snippet-props, svelte-boundary.snippet-wins, for `failed` on the client: whatever the attribute `failed` is,
    a boundary with a direct child snippet `failed` handles the exceptions of its content, and its boundary task
    renders the body of that snippet with the exception, after `onerror`. -/
theorem snippet_failed (h : ∀ t ∈ pre, t.isSnip "failed" = false) (as : Attrs V) (o : List (Tm V X)) :
    ∃ oe fu ftbl pu pt cs, lower (.bnd as o (pre ++ .snip "failed" body :: post)) = .bnd oe fu ftbl pu pt cs ∧
      (∀ id, B.able env ⟨id, oe, fu⟩ = true) ∧
      ∀ (b : B V) (x : X) (main alt : List (Inst V X)) (ds : List (D V X)) (S : List (B V)) (s s1 : St V X),
        callOnerror cfg env b x S s = (s1, none) →
        failB cfg env b ftbl x (fu env) main alt ds S s =
          match mkL cfg env (lowerL body) ds S (some x) s1 with
          | (s, .ok ks) => (.bnd b ftbl (.failed x) [] ks, s, none)
          | (s, .error e) => (.bnd b ftbl (.hold x (fu env)) main alt, s, some e) := by
  obtain ⟨h1, h2⟩ := use_child (body := body) (post := post) h as.failed (lowerL o)
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_⟩
  · intro id
    simp only [B.able, h1, PV.truthy, Bool.or_true]
  · intro b x main alt ds S s s1 hc
    simp only [failB, hc, h1, h2]
    rcases mkL cfg env (lowerL body) ds S (some x) s1 with ⟨s2, r⟩
    cases r <;> rfl

/-- svelte-boundary.snippet-props, svelte-boundary.snippet-wins, for `pending` on the client: in async mode, a boundary whose
    content has a pending await expression shows the body of the direct child snippet `pending`, whatever the
    attribute is. -/
theorem snippet_pending (h : ∀ t ∈ pre, t.isSnip "pending" = false) (as : Attrs V) (o : List (Tm V X)) (ha : cfg.async = true) :
    ∃ oe fu ftbl pu pt cs, lower (.bnd as o (pre ++ .snip "pending" body :: post)) = .bnd oe fu ftbl pu pt cs ∧
      ∀ (ds : List (D V X)) (S : List (B V)) (ev : Option X) (s s1 s2 : St V X) (main alt : List (Inst V X)),
        mkL cfg env cs ds (⟨s.nb, oe, fu⟩ :: S) ev { s with nb := s.nb + 1 } = (s1, .ok main) → waitsL main = true →
        mkL cfg env (lowerL body) ds (⟨s.nb, oe, fu⟩ :: S) ev (s1.emit (.pend s.nb)) = (s2, .ok alt) →
        mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s = (s2, .ok (.bnd ⟨s.nb, oe, fu⟩ ftbl .pending main alt)) := by
  obtain ⟨h1, h2⟩ := use_child (body := body) (post := post) h as.pending (lowerL o)
  refine ⟨_, _, _, _, _, _, rfl, ?_⟩
  intro ds S ev s s1 s2 main alt h3 hw h4
  simp only [mkN, h3, mkB, ha, hw, h1, PV.truthy, Bool.and_self, ite_true, mkT_lookup, h2, h4]

variable (sv : V → String) (sx : X → String) (tf : Option (X → X))

/-- svelte-boundary.snippet-props, svelte-boundary.snippet-wins, for `failed` on the server: with a `transformError`, a
    boundary without a `pending` property whose content throws renders the body of the direct child snippet `failed`,
    whatever the attribute is. -/
theorem snippet_failed_server (h : ∀ t ∈ pre, t.isSnip "failed" = false) (as : Attrs V) (o : List (Tm V X)) (f : X → X)
    (ds : List (Except X V)) (ev : Option X) (x : X)
    (hp : use "pending" as.pending (lowerL (pre ++ .snip "failed" body :: post)) env = .nullish)
    (hx : srvL cfg env sv sx (some f) (content (lowerL (pre ++ post))) ds ev = .error x) :
    srvN cfg env sv sx (some f) (lower (.bnd as o (pre ++ .snip "failed" body :: post))) ds ev =
      srvL cfg env sv sx (some f) (lowerL body) ds (some (f x)) := by
  obtain ⟨h1, h2⟩ := use_child (body := body) (post := post) h as.failed (lowerL o)
  rw [← content_child (.inl rfl) pre post body] at hx
  simp only [lower, srvN, hp, hx, h1, PV.truthy, srvCall, srvT_lookup, h2]

/-- svelte-boundary.snippet-props, svelte-boundary.snippet-wins, for `pending` on the server: the body of the direct child
    snippet `pending` is rendered instead of the content, whatever the attribute is. -/
theorem snippet_pending_server (h : ∀ t ∈ pre, t.isSnip "pending" = false) (as : Attrs V) (o : List (Tm V X))
    (ds : List (Except X V)) (ev : Option X) :
    srvN cfg env sv sx tf (lower (.bnd as o (pre ++ .snip "pending" body :: post))) ds ev =
      srvL cfg env sv sx tf (lowerL body) ds ev := by
  obtain ⟨h1, h2⟩ := use_child (body := body) (post := post) h as.pending (lowerL o)
  simp only [lower, srvN, h1, srvCall, srvT_lookup, h2]
end

/-- svelte-boundary.snippet-wins: in a whole program, the attributes that a direct child snippet overrides (`own` removes them)
    make no difference, on the client and on the server. -/
theorem snippet_wins (n : Nat) (ts : List (Tm V X)) (ops : List (Op V)) (sv : V → String) (sx : X → String) (tf : Option (X → X)) :
    run cfg n env (lowerL (ownL ts)) ops = run cfg n env (lowerL ts) ops ∧
    srvL cfg env sv sx tf (lowerL (ownL ts)) [] none = srvL cfg env sv sx tf (lowerL ts) [] none := by
  rw [lowerL_own]
  exact ⟨rfl, rfl⟩

/-- svelte-boundary.pending-sync: outside async mode, a boundary whose content is created shows the content. -/
theorem pending_sync_create (ha : cfg.async = false) {oe fu pu : Env V → PV} {ftbl pt cs : List (Cm V X)} {ds : List (D V X)} {S : List (B V)}
    {ev : Option X} {s s1 : St V X} {main : List (Inst V X)}
    (h : mkL cfg env cs ds (⟨s.nb, oe, fu⟩ :: S) ev { s with nb := s.nb + 1 } = (s1, .ok main)) :
    mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s = (s1, .ok (.bnd ⟨s.nb, oe, fu⟩ ftbl .content main [])) := by
  simp only [mkN, h, mkB, ha, Bool.false_and, Bool.false_eq_true, ite_false]

/-- svelte-boundary.pending-sync: outside async mode, a program has the outcomes, the events and the document of the program
    whose boundaries have no `pending` property (`drop`), also when the content has an await expression. -/
theorem pending_sync (ha : cfg.async = false) (n : Nat) (ts : List (Tm V X)) (ops : List (Op V)) (sv : V → String) (sx : X → String) :
    (run cfg n env (lowerL (dropL ts)) ops).outs = (run cfg n env (lowerL ts) ops).outs ∧
    (run cfg n env (lowerL (dropL ts)) ops).st = (run cfg n env (lowerL ts) ops).st ∧
    domL sv sx (run cfg n env (lowerL (dropL ts)) ops).kids = domL sv sx (run cfg n env (lowerL ts) ops).kids := by
  rw [lowerL_drop, run_nop cfg ha env n (lowerL ts) ops]
  exact ⟨rfl, rfl, domL_nop sv sx _⟩

/-! ## Which boundary takes an exception -/

/-- svelte-boundary.able, when the content is created with an exception for the next enclosing boundary: the boundary takes it
    exactly if `onerror` or `failed` is truthy; with both falsy the exception goes on, unchanged. -/
theorem able_create {oe fu pu : Env V → PV} {ftbl pt cs : List (Cm V X)} {ds : List (D V X)} {S : List (B V)} {ev : Option X}
    {s s1 : St V X} {x : X} (h : mkL cfg env cs ds (⟨s.nb, oe, fu⟩ :: S) ev { s with nb := s.nb + 1 } = (s1, .error (.up x))) :
    ((oe env).truthy = true ∨ (fu env).truthy = true → mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s =
      (s1.take ⟨s.nb, oe, fu⟩ x, .ok (.bnd ⟨s.nb, oe, fu⟩ ftbl (.hold x (fu env)) [] []))) ∧
    ((oe env).truthy = false ∧ (fu env).truthy = false → mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s = (s1, .error (.up x))) := by
  rw [mkN_bnd_error cfg env h]
  constructor
  · intro h1
    have : B.able env ⟨s.nb, oe, fu⟩ = true := by simpa [B.able] using h1
    simp only [catches, this, ite_true]
  · intro h1
    have : B.able env ⟨s.nb, oe, fu⟩ = false := by simp [B.able, h1.1, h1.2]
    simp only [catches, this, Bool.false_eq_true, ite_false]

/-- svelte-boundary.able, in an update of the content: the values of the properties are those of the current state `env`. -/
theorem able_update {p : Phase} {b : B V} {ftbl : List (Cm V X)} {main main' alt : List (Inst V X)} {ds : List (D V X)} {S : List (B V)}
    {s s1 : St V X} {x : X} (h : stepL cfg env p main ds (b :: S) s = (main', s1, some (.up x))) :
    ((b.onerr env).truthy = true ∨ (b.fuse env).truthy = true → stepN cfg env p (.bnd b ftbl .content main alt) ds S s =
      (.bnd b ftbl (.hold x (b.fuse env)) [] [], s1.take b x, none)) ∧
    ((b.onerr env).truthy = false ∧ (b.fuse env).truthy = false → stepN cfg env p (.bnd b ftbl .content main alt) ds S s =
      (.bnd b ftbl .content main' alt, s1, some (.up x))) := by
  constructor
  · intro h1
    have : B.able env b = true := by simpa [B.able] using h1
    simp only [stepN, h, guardB, catches, this, ite_true]
  · intro h1
    have : B.able env b = false := by simp [B.able, h1.1, h1.2]
    simp only [stepN, h, guardB, catches, this, Bool.false_eq_true, ite_false]

/-- svelte-boundary.catch.render, svelte-boundary.nested: when the creation of a node `T` inside the content of an able boundary
    throws, at any depth and with only boundaries that are not able between them (`CrL`), the boundary takes the
    exception: its creation completes, so nothing outside is affected and `mount` does not throw. -/
theorem catch_render {oe fu pu : Env V → PV} {ftbl pt cs : List (Cm V X)} {ds : List (D V X)} {S : List (B V)} {ev : Option X}
    {s s1 : St V X} {x : X} {T : At V X} (hb : B.able env ⟨s.nb, oe, fu⟩ = true)
    (hT : CrL cfg env (.up x) cs ds (⟨s.nb, oe, fu⟩ :: S) ev { s with nb := s.nb + 1 } T)
    (hx : mkN cfg env T.node T.ds T.S T.ev T.st = (s1, .error (.up x))) :
    mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s =
      (s1.take ⟨s.nb, oe, fu⟩ x, .ok (.bnd ⟨s.nb, oe, fu⟩ ftbl (.hold x (fu env)) [] [])) :=
  (able_create cfg env (hT.fails cfg env hx)).1 (by simpa [B.able] using hb)

/-- svelte-boundary.catch.update, svelte-boundary.catch.effect, svelte-boundary.nested: when a walk of a flush over the content
    of an able boundary comes to a node `T` that throws, at any depth and with only boundaries that are not able between
    them (`WkL`), the boundary takes the exception: its content is gone, and the walk goes on outside. -/
theorem catch_update {p : Phase} {b : B V} {ftbl : List (Cm V X)} {main alt : List (Inst V X)} {ds : List (D V X)} {S : List (B V)}
    {s s1 : St V X} {x : X} {T : In V X} (hb : b.able env = true) (hT : WkL cfg env p (.up x) main ds (b :: S) s T)
    (hx : Fails cfg env p (.up x) T s1) :
    stepN cfg env p (.bnd b ftbl .content main alt) ds S s = (.bnd b ftbl (.hold x (b.fuse env)) [] [], s1.take b x, none) := by
  obtain ⟨main', h⟩ := hT.fails cfg env hx
  exact (able_update cfg env h).1 (by simpa [B.able] using hb)

/-- svelte-boundary.catch.update, the pending snippet: an exception of an update of the pending snippet of a boundary `b'` is
    not taken by `b'`, even when it is able: the next enclosing able boundary takes it. -/
theorem pending_update {p : Phase} {b b' : B V} {ftbl ftbl' : List (Cm V X)} {main main' main1 alt alt' : List (Inst V X)}
    {ds ds' : List (D V X)} {S S' : List (B V)} {s s' s1 s2 : St V X} {x : X} {T : In V X} (hb : b.able env = true)
    (hB : WkL cfg env p (.up x) main ds (b :: S) s ⟨.bnd b' ftbl' .pending main' alt', ds', S', s'⟩)
    (hm : (if p = .effects then (main', s', none) else stepL cfg env p main' ds' (b' :: S') s') = (main1, s1, none))
    (hT : WkL cfg env p (.up x) alt' ds' S' s1 T) (hx : Fails cfg env p (.up x) T s2) :
    stepN cfg env p (.bnd b ftbl .content main alt) ds S s = (.bnd b ftbl (.hold x (b.fuse env)) [] [], s2.take b x, none) :=
  catch_update cfg env hb hB (Wk.fails cfg env (.pending hm hT) hx)

/-- svelte-boundary.catch.update, the pending snippet: an exception while the pending snippet is created is taken by its own
    boundary, if that is able. -/
theorem pending_create {oe fu pu : Env V → PV} {ftbl pt cs : List (Cm V X)} {ds : List (D V X)} {S : List (B V)} {ev : Option X}
    {s s1 s2 : St V X} {x : X} {main : List (Inst V X)} {m : String} {T : At V X} (hb : B.able env ⟨s.nb, oe, fu⟩ = true)
    (ha : cfg.async = true) (hp : pu env = .fn m)
    (h : mkL cfg env cs ds (⟨s.nb, oe, fu⟩ :: S) ev { s with nb := s.nb + 1 } = (s1, .ok main)) (hw : waitsL main = true)
    (hT : CrL cfg env (.up x) (lookup m pt) ds (⟨s.nb, oe, fu⟩ :: S) ev (s1.emit (.pend s.nb)) T)
    (hx : mkN cfg env T.node T.ds T.S T.ev T.st = (s2, .error (.up x))) :
    mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s =
      (s2.take ⟨s.nb, oe, fu⟩ x, .ok (.bnd ⟨s.nb, oe, fu⟩ ftbl (.hold x (fu env)) [] [])) := by
  simp only [mkN, h, mkB, ha, hw, hp, PV.truthy, Bool.and_self, ite_true, mkT_lookup, hT.fails cfg env hx, catches, hb]

/-- svelte-boundary.catch.effect: an exception of an `$effect` of a component anywhere in the content, in its first or a later
    run, is taken by the innermost able boundary around the component. -/
theorem catch_effect {b : B V} {ftbl : List (Cm V X)} {main alt : List (Inst V X)} {ds dsT : List (D V X)} {S ST : List (B V)}
    {s sT s0 s1 s2 s3 : St V X} {x : X} (hb : b.able env = true) {pre pre' post : List (Item V X)} {e : Ex V X} {l : Option (Seen V)}
    {ks ks' : List (Inst V X)}
    (hT : WkL cfg env .effects (.up x) main ds (b :: S) s ⟨.comp (pre ++ .effect e l :: post) ks, dsT, ST, sT⟩)
    (h0 : stepL cfg env .effects ks (scopeOf ST (pre ++ .effect e l :: post) dsT) ST sT = (ks', s0, none))
    (h1 : stepS env .effects ST pre dsT s0 = (pre', s1, none)) (hr : Reruns env (scopeOf ST pre dsT) l s1 s2)
    (hx : Throws env (scopeOf ST pre dsT) e s2 s3 x) :
    stepN cfg env .effects (.bnd b ftbl .content main alt) ds S s =
      (.bnd b ftbl (.hold x (b.fuse env)) [] [], (s3.emit (.threw .effect x ST)).take b x, none) :=
  catch_update cfg env hb hT (effect_fails cfg h0 h1 hr hx)

/-- svelte-boundary.catch.effect, for `$effect.pre`: its first run, while the component is instantiated in the content. -/
theorem catch_pre_create {oe fu pu : Env V → PV} {ftbl pt cs cs' : List (Cm V X)} {ds dsT ds1 : List (D V X)} {S ST : List (B V)}
    {ev evT : Option X} {s sT s1 s2 : St V X} {x : X} (hb : B.able env ⟨s.nb, oe, fu⟩ = true) {pre post : List (Decl V X)}
    {its : List (Item V X)} {e : Ex V X}
    (hT : CrL cfg env (.up x) cs ds (⟨s.nb, oe, fu⟩ :: S) ev { s with nb := s.nb + 1 } ⟨.comp (pre ++ .pre e :: post) cs', dsT, ST, evT, sT⟩)
    (h1 : mkS env ST pre dsT sT = (s1, .ok (its, ds1))) (hx : Throws env ds1 e s1 s2 x) :
    mkN cfg env (.bnd oe fu ftbl pu pt cs) ds S ev s =
      ((s2.emit (.threw .pre x ST)).take ⟨s.nb, oe, fu⟩ x, .ok (.bnd ⟨s.nb, oe, fu⟩ ftbl (.hold x (fu env)) [] [])) :=
  catch_render cfg env hb hT (create_pre cfg h1 hx cs' evT)

/-- svelte-boundary.catch.effect, for `$effect.pre`: a later run. -/
theorem catch_pre_update {b : B V} {ftbl : List (Cm V X)} {main alt : List (Inst V X)} {ds dsT : List (D V X)} {S ST : List (B V)}
    {s sT s1 s2 s3 : St V X} {x : X} (hb : b.able env = true) {pre pre' post : List (Item V X)} {e : Ex V X} {l : Seen V}
    {ks : List (Inst V X)} (hT : WkL cfg env .render (.up x) main ds (b :: S) s ⟨.comp (pre ++ .pre e l :: post) ks, dsT, ST, sT⟩)
    (h1 : stepS env .render ST pre dsT sT = (pre', s1, none)) (hr : Reruns env (scopeOf ST pre dsT) (some l) s1 s2)
    (hx : Throws env (scopeOf ST pre dsT) e s2 s3 x) :
    stepN cfg env .render (.bnd b ftbl .content main alt) ds S s =
      (.bnd b ftbl (.hold x (b.fuse env)) [] [], (s3.emit (.threw .pre x ST)).take b x, none) :=
  catch_update cfg env hb hT (rerun_pre cfg h1 hr hx ks)

variable {env} in
omit [Vals V] in
/-- In a list of events that are handled, each exception is followed by the boundary that takes it. -/
theorem Closed.next {A L : List (Ev V X)} {k : Kind} {x : X} {bs : List (B V)} (h : Closed env (A ++ .threw k x bs :: L)) :
    ∃ inner b outer L', bs = inner ++ b :: outer ∧ (∀ c ∈ inner, c.able env = false) ∧ b.able env = true ∧ L = .took b.id x :: L' := by
  generalize hl : A ++ .threw k x bs :: L = l at h
  induction h generalizing A with
  | nil => simp at hl
  | @plain e l he h ih =>
    cases A with
    | nil => simp only [List.nil_append, List.cons.injEq] at hl; rw [← hl.1] at he; simp [Ev.plain] at he
    | cons a A => simp only [List.cons_append, List.cons.injEq] at hl; exact ih hl.2
  | unhandled hb h ih =>
    cases A with
    | nil => simp at hl
    | cons a A => simp only [List.cons_append, List.cons.injEq] at hl; exact ih hl.2
  | @took k' x' bs' b n l hb h ih =>
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Ev.threw.injEq] at hl
      obtain ⟨⟨_, rfl, rfl⟩, rfl⟩ := hl
      obtain ⟨inner, outer, h1, h2, h3, _⟩ := firstAble_some.mp hb
      exact ⟨inner, b, outer, l, h1, h2, h3, rfl⟩
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at hl
      cases A with
      | nil => simp at hl
      | cons a' A => simp only [List.cons_append, List.cons.injEq] at hl; exact ih hl.2.2

/-- What is recorded after the exception `x` was thrown inside the boundaries `bs`: the innermost able one takes it, next;
    or none is able, the exception is the last event, and it is the one that leaves `mount` or the flush. -/
def Handled (env : Env V) (x : X) (bs : List (B V)) (L : List (Ev V X)) (out : Out X) : Prop :=
  (∃ inner b outer L', bs = inner ++ b :: outer ∧ (∀ c ∈ inner, c.able env = false) ∧ b.able env = true ∧ L = .took b.id x :: L') ∨
  ((∀ c ∈ bs, c.able env = false) ∧ L = [] ∧ (out = .mountThrew x ∨ out = .flushThrew x))

variable {env} in
omit [Vals V] in
theorem Ends.handled {A L : List (Ev V X)} {k : Kind} {x : X} {bs : List (B V)} {out : Out X} (h : Ends env (A ++ .threw k x bs :: L) out) :
    Handled env x bs L out := by
  generalize hl : A ++ .threw k x bs :: L = l at h
  cases h with
  | closed h _ => rw [← hl] at h; exact .inl h.next
  | check h => rw [← hl] at h; exact .inl h.next
  | @threw M k' x' bs' _ h hb ho =>
    rcases List.eq_nil_or_concat L with rfl | ⟨L0, a, rfl⟩
    · have h1 := List.append_inj' hl rfl
      simp only [List.cons.injEq, Ev.threw.injEq, and_true] at h1
      obtain ⟨_, _, rfl, rfl⟩ := h1
      exact .inr ⟨firstAble_none.mp hb, rfl, ho⟩
    · have h1 : (A ++ .threw k x bs :: L0) ++ [a] = M ++ [.threw k' x' bs'] := by simpa using hl
      have h2 := List.append_inj' h1 rfl
      rw [← h2.1] at h
      obtain ⟨inner, b, outer, L', h3, h4, h5, h6⟩ := h.next
      exact .inl ⟨inner, b, outer, L' ++ [a], h3, h4, h5, by simp [h6]⟩

/-- svelte-boundary.nested, svelte-boundary.no-handler, svelte-boundary.catch.render, svelte-boundary.catch.update,
    svelte-boundary.catch.effect, for a whole `mount`: every exception that a function of the rendering process throws, or a
    derived for a boundary around its owner, is taken by the innermost able boundary; without one it leaves `mount`, or
    the flush after it, and nothing happens after it. -/
theorem mount_handled (n : Nat) (cs : List (Cm V X)) {A L : List (Ev V X)} {k : Kind} {x : X} {bs : List (B V)}
    (h : (mount cfg env n cs).st.log = A ++ .threw k x bs :: L) :
    ∃ out, (mount cfg env n cs).outs = [out] ∧ Handled env x bs L out := by
  obtain ⟨out, h1, h2⟩ := mount_fits cfg env n cs
  rw [h] at h2
  exact ⟨out, h1, h2.handled⟩

/-- The same for every operation after the mount. -/
theorem step_handled (n : Nat) (p : Page V X) (o : Op V) (ho : p.over = false) {A L : List (Ev V X)} {k : Kind} {x : X} {bs : List (B V)}
    (h : (p.step cfg n o).st.log = p.st.log ++ (A ++ .threw k x bs :: L)) :
    ∃ out, (p.step cfg n o).outs = out :: p.outs ∧ Handled (p.step cfg n o).env x bs L out := by
  obtain ⟨M, out, h1, h2, h3⟩ := step_ends cfg n p o ho
  rw [h] at h1
  rw [← List.append_cancel_left h1] at h3
  exact ⟨out, h2, h3.handled⟩

/-- svelte-boundary.no-handler: an exception of a node with no able boundary around it leaves `mount`. -/
theorem no_handler_mount (n : Nat) {cs : List (Cm V X)} {T : At V X} {s1 : St V X} {x : X} (hT : CrL cfg env (.up x) cs [] [] none St.init T)
    (hx : mkN cfg env T.node T.ds T.S T.ev T.st = (s1, .error (.up x))) :
    (mount cfg env n cs).outs = [.mountThrew x] ∧ (∀ b ∈ T.S, b.able env = false) := by
  refine ⟨by simp only [mount, hT.fails cfg env hx]; rfl, ?_⟩
  obtain ⟨inner, h1, h2⟩ := hT.up
  rw [h1, List.append_nil]
  exact h2

/-- svelte-boundary.no-handler: a boundary that is not able, around content that throws, lets the exception through to the next
    enclosing boundary `b` that is able. -/
theorem no_handler_next {p : Phase} {b b' : B V} {ftbl ftbl' : List (Cm V X)} {main' alt alt' pre pre' post : List (Inst V X)}
    {ds : List (D V X)} {S : List (B V)} {s s0 s1 : St V X} {x : X} {T : In V X} (hb : b.able env = true) (hb' : b'.able env = false)
    (hp : stepL cfg env p pre ds (b :: S) s = (pre', s0, none)) (hT : WkL cfg env p (.up x) main' ds (b' :: b :: S) s0 T)
    (hx : Fails cfg env p (.up x) T s1) :
    stepN cfg env p (.bnd b ftbl .content (pre ++ .bnd b' ftbl' .content main' alt' :: post) alt) ds S s =
      (.bnd b ftbl (.hold x (b.fuse env)) [] [], s1.take b x, none) :=
  catch_update cfg env hb (.mk hp (.content (by simp only [catches, hb', Bool.false_eq_true, ite_false]) hT)) hx

/-- svelte-boundary.no-handler: an exception in an update, with no able boundary around the node, leaves the flush
    (`flushSync()`). -/
theorem no_handler_flush (n : Nat) {p : Page V X} {env : Env V} {T : In V X} {s1 : St V X} {x : X} (ho : p.over = false)
    (ht : p.st.tasks = []) (hT : WkL cfg env .render (.up x) p.kids [] [] p.st T) (hx : Fails cfg env .render (.up x) T s1) :
    (p.step cfg (n + 1) (.set env)).outs = .flushThrew x :: p.outs ∧ (∀ b ∈ T.S, b.able env = false) := by
  obtain ⟨k, h⟩ := hT.fails cfg env hx
  refine ⟨by simp only [Page.step, ho, Bool.false_eq_true, ite_false, settle, ht, h]; rfl, ?_⟩
  obtain ⟨inner, h1, h2⟩ := hT.up
  rw [h1, List.append_nil]
  exact h2

/-- svelte-boundary.no-handler-update: a boundary with falsy `onerror` and `failed`, whose content throws in an update, shows its
    content: the nodes before the failing one were updated, those after it are as before, and so is the failing effect
    (`Cut.here`), also inside further boundaries (`Cut.boundary`). -/
theorem no_handler_keeps {p : Phase} {b : B V} {ftbl : List (Cm V X)} {main main' alt : List (Inst V X)} {ds : List (D V X)} {S : List (B V)}
    {s s1 : St V X} {x : X} (hb : (b.onerr env).truthy = false ∧ (b.fuse env).truthy = false)
    (h : stepL cfg env p main ds (b :: S) s = (main', s1, some (.up x))) :
    stepN cfg env p (.bnd b ftbl .content main alt) ds S s = (.bnd b ftbl .content main' alt, s1, some (.up x)) ∧
      CutAt cfg env p ds (b :: S) s main main' :=
  ⟨(able_update cfg env h).2 hb, stepL_cut cfg env p main ds (b :: S) s h⟩

/-- svelte-boundary.no-handler-update: when an exception leaves a flush, the page is the one that the completed walks of the flush
    gave (`Rounds`), up to the failing effect in the last walk: no boundary around that effect is another one or shows
    something else (`CutL`). The document is the one before that walk, except that the parts which the walk completed before the
    failing effect are updated (`DCut`): the nodes at the failing effect, those after it and the elements around it are the
    same. With no change in the completed parts it is the same document (`DCut.eq`). -/
theorem no_handler_update (n : Nat) {p : Page V X} {env : Env V} {x : X} (ho : p.over = false)
    (h : (p.step cfg n (.set env)).outs = .flushThrew x :: p.outs) :
    ∃ ph k0 s0, Rounds cfg env p.kids p.st k0 s0 ∧ CutL (Done cfg env ph) k0 (p.step cfg n (.set env)).kids ∧
      ∀ sv sx, DCut (Doms sv sx (Done cfg env ph)) (domL sv sx k0) (domL sv sx (p.step cfg n (.set env)).kids) := by
  simp only [Page.step, ho, Bool.false_eq_true, ite_false] at h ⊢
  rcases hr : settle cfg env n p.kids p.st with ⟨k, s, out⟩
  rw [hr] at h
  simp only [List.cons.injEq, and_true] at h
  subst h
  obtain ⟨ph, k0, s0, s1, h1, _, h2⟩ := settle_throws cfg env n _ _ hr
  exact ⟨ph, k0, s0, h1, h2.cut, fun sv sx => h2.cut.doc sv sx⟩

/-! ## Deriveds of outside -/

/-- svelte-boundary.catch.update-outside-derived: an exception that is thrown to the check of a reaction in the content of
    boundary `b` is not handled by `b`, able or not, unless `b` is around the owner of the derived that throws: here the
    owners of the deriveds in scope are outside `b` or have another boundary as the first able one. It goes to the first able
    boundary around the owner of the derived, or to no boundary. -/
theorem outside_check {ds : List (D V X)} {l : Seen V} {s s1 : St V X} {e' : Exn X} (h : dirty env (touch env ds) l s = (s1, .error e'))
    (k : Kind) (S : List (B V)) (e : Ex V X) :
    ∃ e'', react env k ds S e (some l) s = (s1, .error e'') ∧ e''.val = e'.val ∧
      ((∀ b n, catches env b n e'' = none) ∨
        ∃ d ∈ ds, d.ran = true ∧ ∃ inner b outer, d.stk = inner ++ b :: outer ∧ (∀ c ∈ inner, c.able env = false) ∧ b.able env = true ∧
          catches env b outer.length e'' = some e'.val ∧
          ∀ b' S', d.stk <:+ S' → catches env b' S'.length e'' = none) := by
  rcases react_owner h k S e with h1 | ⟨d, hd, hr, b, n, hb, h1⟩
  · exact ⟨_, h1, rfl, .inl fun _ _ => rfl⟩
  · obtain ⟨inner, outer, h2, h3, h4, h5⟩ := firstAble_some.mp hb
    refine ⟨_, h1, rfl, .inr ⟨d, hd, hr, inner, b, outer, h2, h3, h4, by simp only [catches, h5, ite_true], ?_⟩⟩
    intro b' S' hS
    have h6 := hS.length_le
    rw [h2] at h6
    simp only [List.length_append, List.length_cons] at h6
    have : ¬ n = S'.length := by omega
    simp only [catches, this, ite_false]

/-- svelte-boundary.catch.update-outside-derived: a check of a text, a block or an effect in the content of `b`, when all the
    deriveds in scope are of outside, for a boundary `b` that is able: the exception passes `b`, which keeps its content. -/
theorem outside_passes {p : Phase} {b : B V} {ftbl : List (Cm V X)} {main main' alt : List (Inst V X)} {ds : List (D V X)} {S : List (B V)}
    {s s1 : St V X} {e : Exn X} (h : stepL cfg env p main ds (b :: S) s = (main', s1, some e)) (he : catches env b S.length e = none) :
    stepN cfg env p (.bnd b ftbl .content main alt) ds S s = (.bnd b ftbl .content main' alt, s1, some e) := by
  simp only [stepN, h, guardB, he]

/-- svelte-boundary.catch.update-outside-derived, end to end for a text in the content of an able boundary with deriveds of
    outside (`OkScope`): the check throws, the boundary keeps its content, and the exception goes on outside. -/
theorem outside_text {b : B V} {ftbl : List (Cm V X)} {pre pre' post alt : List (Inst V X)} {ds : List (D V X)} {S : List (B V)}
    {s s0 s1 : St V X} {id : Nat} {e : Ex V X} {l : Seen V} {v : V} {e' : Exn X} (hd : OkScope S ds)
    (hp : stepL cfg env .render pre ds (b :: S) s = (pre', s0, none)) (h : dirty env (touch env ds) l s0 = (s1, .error e')) :
    ∃ e'', e''.val = e'.val ∧ catches env b S.length e'' = none ∧
      stepN cfg env .render (.bnd b ftbl .content (pre ++ .text id e l v :: post) alt) ds S s =
        (.bnd b ftbl .content (pre' ++ .text id e l v :: post) alt, s1, some e'') := by
  obtain ⟨e'', h1, h2, h3⟩ := outside_check env h .text (b :: S) e
  have hc : catches env b S.length e'' = none := by
    rcases h3 with h3 | ⟨d, hm, _, _, _, _, _, _, _, _, h3⟩
    · exact h3 b _
    · exact h3 b S (hd d hm)
  refine ⟨e'', h2, hc, outside_passes cfg env (stepL_split cfg env hp ?_) hc⟩
  simp only [stepN, ite_true, h1]

/-- svelte-boundary.catch.update-outside-derived: with no able boundary around the owner of a derived whose function throws, and
    which the check of a reaction brings up to date first, the exception is one that no boundary catches. -/
theorem outside_uncaught {ds0 ds : List (D V X)} {d : D V X} {r : Seen V} {v : Option V} {s s1 : St V X} {seen : Seen V} {x : X}
    (hs : ((.der ds0.length, v) :: r).any (srcChanged env) = false) (hm : ∀ m, s.memo d.id = some m → m.seen.any (srcChanged env) = true)
    (hran : d.ran = true) (hb : ∀ b ∈ d.stk, b.able env = false) (h : runEx (readSig env (touch env ds)) d.body s = (s1, seen, .error (.up x)))
    (k : Kind) (S : List (B V)) (e : Ex V X) :
    ∃ s2, react env k (ds0 ++ d :: ds) S e (some ((.der ds0.length, v) :: r)) s = (s2, .error (.out x)) := by
  have h1 : ∀ ds0 : List (D V X), touch env (ds0 ++ d :: ds) ds0.length s = touch env (d :: ds) 0 s := by
    intro ds0
    induction ds0 with
    | nil => rfl
    | cons c ds0 ih => exact ih
  have h2 : ∃ s2, touch env (d :: ds) 0 s = (s2, .error (.up x)) := by
    have h3 : evalD env (readSig env (touch env ds)) d s = ((s1.emit (.unhandled x d.stk)).put d.id ⟨.error x, seen⟩, .error (.up x)) := by
      simp only [evalD, h, hran, ite_true, firstAble_none.mpr hb]
    refine ⟨(s1.emit (.unhandled x d.stk)).put d.id ⟨.error x, seen⟩, ?_⟩
    · simp only [touch]
      split
      · exact h3
      · rename_i m hs
        simp only [dirty, hm m hs, ite_true]
        exact h3
  obtain ⟨s2, h2⟩ := h2
  exact ⟨s2, by simp only [react, dirty, hs, Bool.false_eq_true, ite_false, chk, h1, h2]⟩

/-- svelte-boundary.catch.update-outside-derived: an exception that no boundary catches leaves the flush. -/
theorem outside_flush (n : Nat) {p : Page V X} {env : Env V} {T : In V X} {s1 : St V X} {x : X} (ho : p.over = false) (ht : p.st.tasks = [])
    (hT : WkL cfg env .render (.out x) p.kids [] [] p.st T) (hx : Fails cfg env .render (.out x) T s1) :
    (p.step cfg (n + 1) (.set env)).outs = .flushThrew x :: p.outs := by
  obtain ⟨k, h⟩ := hT.fails cfg env hx
  simp only [Page.step, ho, Bool.false_eq_true, ite_false, settle, ht, h]; rfl

/-- Where HandleError sends the exception of a derived whose function throws while a reaction is checked, when the boundaries around
    its owner are `stk`: to the first able one, or to no boundary. -/
def route (env : Env V) (stk : List (B V)) (x : X) : Exn X :=
  match firstAble env stk with
  | some (_, n) => .to n x
  | none => .out x

/-- svelte-boundary.catch.update-outside-derived: the check of a reaction with the dependencies `l0`, which are unchanged, and then a
    derived `d` whose function runs again and throws `x`: the exception goes where HandleError sends it from the owner of `d`,
    whatever the boundaries `S` around the reaction are. -/
theorem outside_route {ds0 ds : List (D V X)} {d : D V X} {l0 r : Seen V} {v : Option V} {s s0 s1 s2 : St V X} {seen : Seen V} {x : X}
    (hs : (l0 ++ (.der ds0.length, v) :: r).any (srcChanged env) = false)
    (h0 : chk (touch env (ds0 ++ d :: ds)) l0 s = (s0, .ok false)) (hr : Reruns env ds ((s0.memo d.id).map Memo.seen) s0 s1)
    (hran : d.ran = true) (h : runEx (readSig env (touch env ds)) d.body s1 = (s2, seen, .error (.up x)))
    (k : Kind) (S : List (B V)) (e : Ex V X) :
    ∃ s3, react env k (ds0 ++ d :: ds) S e (some (l0 ++ (.der ds0.length, v) :: r)) s = (s3, .error (route env d.stk x)) := by
  have h1 : ∀ ds0 : List (D V X), touch env (ds0 ++ d :: ds) ds0.length s0 = touch env (d :: ds) 0 s0 := by
    intro ds0
    induction ds0 with
    | nil => rfl
    | cons c ds0 ih => exact ih
  have h2 : touch env (d :: ds) 0 s0 = evalD env (readSig env (touch env ds)) d s1 := by
    simp only [touch]
    cases hm : s0.memo d.id with
    | none =>
      rw [hm] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, h3, _⟩
      · rfl
      · simp at h3
    | some m =>
      rw [hm] at hr
      rcases hr with ⟨h3, _⟩ | ⟨_, h3, h4⟩
      · simp at h3
      · simp only [Option.map_some, Option.some.injEq] at h3
        rw [← h3] at h4
        simp only [h4]
  simp only [react, dirty, hs, Bool.false_eq_true, ite_false, chk_append h0, chk, h1, h2, evalD, h, hran, ite_true, route]
  cases firstAble env d.stk with
  | none => exact ⟨_, rfl⟩
  | some bn => exact ⟨_, rfl⟩

/-- svelte-boundary.catch.update-outside-derived, MUST NOT be handled by the boundary: when a reaction anywhere in the content of
    `b` (`hT`: at any depth, inside any boundaries; `visit_text`, `visit_block`, `visit_pre`, `visit_effect`) ends with the exception
    of a derived whose owner is outside `b`, then `b`, able or not, keeps its content and the exception goes on outside. -/
theorem outside_not_handled {p : Phase} {b : B V} {ftbl : List (Cm V X)} {main alt : List (Inst V X)} {ds : List (D V X)}
    {S stk : List (B V)} {s s1 : St V X} {x : X} {T : In V X} (hS : stk <:+ S) (hT : WkL cfg env p (.out x) main ds (b :: S) s T)
    (hx : Fails cfg env p (route env stk x) T s1) :
    ∃ main', stepN cfg env p (.bnd b ftbl .content main alt) ds S s = (.bnd b ftbl .content main' alt, s1, some (route env stk x)) := by
  unfold route at hx ⊢
  cases hf : firstAble env stk with
  | none =>
    simp only [hf] at hx ⊢
    obtain ⟨main', h⟩ := hT.fails cfg env hx
    exact ⟨main', outside_passes cfg env h rfl⟩
  | some bn =>
    obtain ⟨b', n⟩ := bn
    simp only [hf] at hx ⊢
    obtain ⟨inner, outer, h1, _, _, h2⟩ := firstAble_some.mp hf
    have h3 := hS.length_le
    rw [h1] at h3
    simp only [List.length_append, List.length_cons] at h3
    obtain ⟨main', h⟩ := (hT.route cfg env (n := n) (by simp only [List.length_cons]; omega)).fails cfg env hx
    exact ⟨main', outside_passes cfg env h (ite_eq_right (by omega))⟩

/-- svelte-boundary.catch.update-outside-derived, unless the boundary is around the owner of the derived: the innermost able boundary
    `b` around the owner takes the exception, wherever in its content the reaction is and whatever boundaries are between. -/
theorem outside_taken {p : Phase} {b : B V} {ftbl : List (Cm V X)} {main alt : List (Inst V X)} {ds : List (D V X)}
    {inner outer : List (B V)} {s s1 : St V X} {x : X} {T : In V X} (hi : ∀ c ∈ inner, c.able env = false) (hb : b.able env = true)
    (hT : WkL cfg env p (.out x) main ds (b :: outer) s T) (hx : Fails cfg env p (route env (inner ++ b :: outer) x) T s1) :
    stepN cfg env p (.bnd b ftbl .content main alt) ds outer s = (.bnd b ftbl (.hold x (b.fuse env)) [] [], s1.take b x, none) := by
  have hf : firstAble env (inner ++ b :: outer) = some (b, outer.length) := firstAble_some.mpr ⟨inner, outer, rfl, hi, hb, rfl⟩
  simp only [route, hf] at hx
  obtain ⟨main', h⟩ := (hT.route cfg env (n := outer.length) (by simp)).fails cfg env hx
  simp only [stepN, h, guardB, catches, ite_true]

/-- svelte-boundary.catch.update-outside-derived, the last sentence: when a source that the reaction read has changed, the reaction
    runs without a check, the derived throws to its function, and the able boundary around it takes the exception, also
    when the owner of the derived is outside it. (`hx`: the function throws; for a derived with an able boundary around
    its owner HandleError passes the exception there instead, `outside_owner`.) -/
theorem outside_known_dirty {b : B V} {ftbl : List (Cm V X)} {main alt : List (Inst V X)} {ds dsT : List (D V X)} {S ST : List (B V)}
    {s sT s1 : St V X} {id : Nat} {e : Ex V X} {l : Seen V} {v : V} {x : X} (hb : b.able env = true)
    (hT : WkL cfg env .render (.up x) main ds (b :: S) s ⟨.text id e l v, dsT, ST, sT⟩) (hl : l.any (srcChanged env) = true)
    (hx : Throws env dsT e sT s1 x) :
    stepN cfg env .render (.bnd b ftbl .content main alt) ds S s =
      (.bnd b ftbl (.hold x (b.fuse env)) [] [], (s1.emit (.threw .text x ST)).take b x, none) :=
  catch_update cfg env hb hT (rerun_text cfg (.inr ⟨l, rfl, by simp only [dirty, hl, ite_true]⟩) hx id v ST)

omit [Vals V] in
/-- svelte-boundary.catch.update-outside-derived, HandleError: the exception of a derived whose owner has completed its first run
    goes to the first able boundary around the owner; without one it is thrown to the code that reads or checks the
    derived. -/
theorem outside_owner {rd : Sig → St V X → St V X × Except (Exn X) V} {d : D V X} {s s1 : St V X} {seen : Seen V} {x : X}
    (hran : d.ran = true) (h : runEx rd d.body s = (s1, seen, .error (.up x))) :
    (∀ inner b outer, d.stk = inner ++ b :: outer → (∀ c ∈ inner, c.able env = false) → b.able env = true →
      evalD env rd d s = (s1.emit (.threw .derived x d.stk), .error (.to outer.length x))) ∧
    ((∀ b ∈ d.stk, b.able env = false) → (evalD env rd d s).2 = .error (.up x)) := by
  constructor
  · intro inner b outer h1 h2 h3
    have := firstAble_some.mpr ⟨inner, outer, h1, h2, h3, rfl⟩
    simp only [evalD, h, hran, ite_true, this]
  · intro h1
    simp only [evalD, h, hran, ite_true, firstAble_none.mpr h1]

/-! ## Code outside the rendering process -/

/-- svelte-boundary.not-caught: an event handler, or a callback of a timer, that throws `x` anywhere in the page (`handler_fails`,
    `timer_fails`): the exception is reported as an uncaught one, whatever boundaries are around it, and no
    boundary around the code is asked. -/
theorem not_caught (n : Nat) {p : Page V X} {c : Code} {T : In V X} {s1 : St V X} {x : X} (ho : p.over = false)
    (hT : WkL cfg p.env (.code c) (.out x) p.kids [] [] p.st T) (hx : Fails cfg p.env (.code c) (.out x) T s1) :
    (p.step cfg n (.code c)).outs = .reported x :: p.outs ∧ (p.step cfg n (.code c)).st = s1 := by
  obtain ⟨k, h⟩ := hT.fails cfg p.env hx
  simp only [Page.step, ho, Bool.false_eq_true, ite_false, h, Exn.val, and_self]

/-- svelte-boundary.not-caught: after an exception that is reported, the instance, with the content of every boundary, and the
    queue of boundary tasks are unchanged, and no `onerror` was called; unless a derived threw to a boundary around its
    owner, which is the only exception that a boundary takes while such code runs. -/
theorem not_caught_unchanged (n : Nat) {p : Page V X} {c : Code} {x : X} (ho : p.over = false)
    (h : (p.step cfg n (.code c)).outs = .reported x :: p.outs) :
    ∃ L, (p.step cfg n (.code c)).st.log = p.st.log ++ L ∧ (∀ v ∈ L, v.outer = true) ∧
      ((∀ b y, Ev.took b y ∉ L) → (p.step cfg n (.code c)).kids = p.kids ∧ (p.step cfg n (.code c)).st.tasks = p.st.tasks) := by
  have h1 := stepL_outer cfg p.env c p.kids [] [] p.st
  simp only [Page.step, ho, Bool.false_eq_true, ite_false] at h ⊢
  rcases hr : stepL cfg p.env (.code c) p.kids [] [] p.st with ⟨k, s, r⟩
  rw [hr] at h h1
  cases r with
  | some e =>
    obtain ⟨L, h2, h3, h4, _⟩ := h1
    exact ⟨L, h2, h3, h4⟩
  | none =>
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨M, _, h3⟩ := settle_fits cfg p.env n k s
    rw [h] at h3
    exfalso
    exact settle_not_reported cfg p.env n k s h

end SvelteRender.Pkg16SpecialElements11
