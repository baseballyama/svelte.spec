/-
  Annex D.7 (SvelteSSR), work package 00-front-25: events, inputs of the user and `unmount`, stated for the source
  (conformance.runtime.client).

  `client_event_y` speaks about the elements that `StY.rows` finds in the tree and about statements of the machine. Here:

  * `rows_source`: after a flush that ends these are the elements of the source for the current values, with its handlers, in document
    order, each below its ancestors; `event_rows`: events change none of them before the next flush;
  * `fire_source`: a dispatch calls the functions of the source: it leaves the signals and the event, and logs and throws, as
    `HA.ex` says for the statements of the handlers, one station after the other;
  * `resync_ok` and `flush_bound`: which inputs of the user are left after a flush;
  * `client_ends_y`: the document after `mount`, and what `unmount` does.
-/
import SvelteSSR.Pkg00Front25Hydrate
import SvelteSSR.Pkg00Front22Mount

namespace SvelteSSR.Pkg00Front25

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The elements of the source -/

/-- An element with its handlers, and its ancestors, without the records of the machine. -/
def bare (r : List El) : Row (List CAct) := r.map fun x => (x.name, x.hs)

mutual
theorem leafN_bare (k : Key) : ∀ (n : DNode Unit) (up : List El), (leafN k up n).map bare = Pkg00Front23.rowsN (bare up) n
  | .element _ _ _ _ cs, up => by simp only [leafN, List.map_cons, Pkg00Front23.rowsN, leafL_bare k cs]; rfl
  | .text _, _ | .comment _, _ | .raw _, _ => rfl

theorem leafL_bare (k : Key) : ∀ (ns : List (DNode Unit)) (up : List El), (leafL k up ns).map bare = Pkg00Front23.rowsL (bare up) ns
  | [], _ => rfl
  | n :: ns, up => by simp only [leafL, List.map_append, Pkg00Front23.rowsL, leafN_bare k n, leafL_bare k ns]
end

theorem numbered_bare (rows : List (List El)) : (numbered rows).map bare = rows.map bare := by
  have h : ∀ (rows : List (List El)) (i : Nat), ((rows.zipIdx i).map fun r => bare (match r.1 with
      | x :: up => { x with key := (x.key.1, r.2) } :: up
      | [] => [])) = rows.map bare := by
    intro rows
    induction rows with
    | nil => intro _; rfl
    | cons r rows ih =>
      intro i
      simp only [List.zipIdx_cons, List.map_cons, ih]
      cases r <;> rfl
  rw [numbered, List.map_map]
  exact h rows 0

mutual
/-- Every branch in the tree is in the document. -/
def inDocN : Nd → Bool
  | .text _ => true
  | .el _ _ _ kids => inDocL kids
  | .blk _ _ _ _ _ _ items => inDocL items
  | .item _ _ s _ kids => s && inDocL kids
  | .inst _ _ _ tpl _ => inDocL tpl

/-- `inDocN` of each node. -/
def inDocL : List Nd → Bool
  | [] => true
  | n :: ns => inDocN n && inDocL ns
end

mutual
/-- The elements that `StY.rows` finds are those with the handlers of the tree. -/
theorem rows_bare : ∀ (n : Nd) (L : Path) (b : Nat) (up : List El), inDocN n = true → (Nd.rows L b up n).map bare = n.handlers (bare up)
  | .text r, L, b, up, _ => by simp only [Nd.rows, Nd.handlers, numbered_bare, leafL_bare]
  | .el _ _ _ kids, L, b, up, h => by
    simp only [Nd.rows, Nd.handlers, List.map_cons, rows_bareL kids L 0 b _ h]; rfl
  | .blk _ _ _ _ _ _ items, L, b, up, h => rows_bareI items L b up h
  | .item _ born s _ kids, L, b, up, h => by
    simp only [inDocN, Bool.and_eq_true] at h
    simp only [Nd.rows, Nd.handlers, h.1, ite_true, rows_bareL kids L 0 born up h.2]
  | .inst _ born _ tpl _, L, b, up, h => rows_bareL tpl L 0 born up h

theorem rows_bareL : ∀ (ns : List Nd) (L : Path) (i b : Nat) (up : List El), inDocL ns = true →
    (rowsL' L i b up ns).map bare = Pkg00Front22.handlersL (bare up) ns
  | [], _, _, _, _, _ => rfl
  | n :: ns, L, i, b, up, h => by
    simp only [inDocL, Bool.and_eq_true] at h
    simp only [rowsL', List.map_append, Pkg00Front22.handlersL, rows_bare n _ b up h.1, rows_bareL ns L (i + 1) b up h.2]

theorem rows_bareI : ∀ (ns : List Nd) (L : Path) (b : Nat) (up : List El), inDocL ns = true →
    (rowsI L b up ns).map bare = Pkg00Front22.handlersL (bare up) ns
  | [], _, _, _, _ => rfl
  | n :: ns, L, b, up, h => by
    simp only [inDocL, Bool.and_eq_true] at h
    simp only [rowsI, List.map_append, Pkg00Front22.handlersL, rows_bare n _ b up h.1, rows_bareI ns L b up h.2]
end

theorem inDoc_items {G : Nat → List Nd → Prop} (hG : ∀ k kids, G k kids → pendsL kids = false → inDocL kids = true) :
    ∀ items : List Nd, (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) →
      (∀ n ∈ items, n.hd.2.1 = true) → pendsL items = false → inDocL items = true
  | [], _, _, _ => rfl
  | n :: ns, h, hs, hp => by
    simp only [pendsL, Bool.or_eq_false_iff] at hp
    obtain ⟨k, born, s, h0, kids, rfl, g⟩ := h n List.mem_cons_self
    have h1 : s = true := hs _ List.mem_cons_self
    simp only [inDocL, inDocN, h1, Bool.true_and, Bool.and_eq_true]
    exact ⟨hG k kids g hp.1, inDoc_items hG ns (fun m hm => h m (List.mem_cons_of_mem _ hm)) (fun m hm => hs m (List.mem_cons_of_mem _ hm)) hp.2⟩

theorem inDoc_blk {u : Bool} {S : Sto} {b : Blk} {L : Path} {e : CE} {G : Nat → List Nd → Prop} {p : Bool} {r : Rec} {items : List Nd}
    (h : BI u S b L e G p r items) (hG : ∀ k kids, G k kids → pendsL kids = false → inDocL kids = true) (hp : (p || pendsL items) = false) :
    inDocL items = true := by
  simp only [Bool.or_eq_false_iff] at hp
  refine inDoc_items hG items h.each (fun n hn => ?_) hp.2
  have : n.hd ∈ items.map Nd.hd := List.mem_map.mpr ⟨n, hn, rfl⟩
  rw [h.sel.done hp.1] at this
  obtain ⟨k, _, he⟩ := List.mem_map.mp this
  rw [← he]

mutual
/-- A good tree in which no block waits for the commit has all its branches in the document. -/
theorem good_inDoc {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), Good u S t L env n → n.pends = false → inDocN n = true
  | .text _, _, _, n, h, _ => by obtain ⟨r, rfl, _⟩ := h; rfl
  | .el _ _ _ kids, L, env, n, h, hp => by
    obtain ⟨rs, ns, rfl, _, h2⟩ := h
    exact good_inDocL kids L 0 env ns h2 hp
  | .ifb c a b, L, env, n, h, hp => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine inDoc_blk h (fun k kids hk hq => ?_) hp
    by_cases h0 : k = 0
    · simp only [h0, ite_true] at hk; exact good_inDocL a _ 0 env kids hk hq
    · simp only [h0, ite_false] at hk; exact good_inDocL b _ 0 env kids hk hq
  | .each _ _ body, L, env, n, h, hp => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    exact inDoc_blk h (fun k kids hk hq => good_inDocL body _ 0 _ kids hk hq) hp
  | .comp _ _ body, L, env, n, h, hp => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h5⟩ := h
    exact good_inDocL body L 0 _ ns h5 hp

theorem good_inDocL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), GoodL u S ts L i env ns →
    pendsL ns = false → inDocL ns = true
  | [], _, _, _, ns, h, _ => by subst h; rfl
  | t :: ts, L, i, env, ns, h, hp => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    simp only [pendsL, Bool.or_eq_false_iff] at hp
    simp only [inDocL, Bool.and_eq_true]
    exact ⟨good_inDoc t _ env n h1 hp.1, good_inDocL ts L (i + 1) env ns' h2 hp.2⟩
end

/-- **The elements that an event can reach are those of the source** (conformance.runtime.client, sec-event-attributes-client): after a
    flush that ends, `StY.rows` has exactly the elements that the source means for the current values, in document order, each below its
    ancestors, with the handlers that the source has for them. -/
theorem rows_source (p : AppY) {s : StY} (h : ReachedY p.lower.lower s) {n : Nd} (hn : s.st.tree = some n) (k : Nat)
    (he : (opY (.flush k) s).2 = true) :
    let s' := (opY (.flush k) s).1.1
    s'.rows.map bare = (p.lower.sem (seeA s'.st.S)).hands [] := by
  obtain ⟨g1, g2⟩ := flush_ok k k ((reachY_ok h).2 n hn)
  obtain ⟨n', h1, h2⟩ := settled_y h hn k he
  simp only [opY, opRun, hn] at he h1
  have hw := g2 he
  simp only [Nd.waits, Bool.or_eq_false_iff] at hw
  have hd := good_inDoc _ _ _ _ g1.good hw.2
  cases h1
  have hh := h2.hands []
  rw [app_ok] at hh
  show (StY.rows (opY (.flush k) s).1.1).map bare = _
  refine Eq.trans ?_ hh
  simp only [StY.rows, opY, opRun, hn]
  exact rows_bare _ [] 0 [] hd

mutual
theorem rows_mark (p : Phase) (S : Sto) (ws : List CE) : ∀ (n : Nd) (L : Path) (b : Nat) (up : List El),
    Nd.rows L b up (n.map (markM p S ws)) = Nd.rows L b up n
  | .text _, _, _, _ => rfl
  | .el tag as click kids, L, b, up => by
    have h1 : attrsOf (as.map (markM p S ws).r) = attrsOf as := by simp only [attrsOf, List.map_map]; rfl
    have h2 : (as.map (markM p S ws).r).map (fun r => (r.name, r.x.deps)) = as.map fun r => (r.name, r.x.deps) := by
      rw [List.map_map]; exact List.map_congr_left fun r _ => by simp only [Function.comp, markM, mark_deps]
    simp only [Nd.map, Nd.rows, h1, h2, rows_markL p S ws kids]
  | .blk _ _ _ _ _ _ items, L, b, up => rows_markI p S ws items L b up
  | .item _ born _ _ kids, L, _, up => by simp only [Nd.map, Nd.rows, rows_markL p S ws kids]
  | .inst _ born _ tpl _, L, _, up => rows_markL p S ws tpl L 0 born up

theorem rows_markL (p : Phase) (S : Sto) (ws : List CE) : ∀ (ns : List Nd) (L : Path) (i b : Nat) (up : List El),
    rowsL' L i b up (mapL (markM p S ws) ns) = rowsL' L i b up ns
  | [], _, _, _, _ => rfl
  | n :: ns, L, i, b, up => by simp only [mapL, rowsL', rows_mark p S ws n, rows_markL p S ws ns]

theorem rows_markI (p : Phase) (S : Sto) (ws : List CE) : ∀ (ns : List Nd) (L : Path) (b : Nat) (up : List El),
    rowsI L b up (mapL (markM p S ws) ns) = rowsI L b up ns
  | [], _, _, _ => rfl
  | n :: ns, L, b, up => by
    have hk : (n.map (markM p S ws)).key = n.key := by cases n <;> rfl
    simp only [mapL, rowsI, hk, rows_mark p S ws n, rows_markI p S ws ns]
end

/-- Until the next flush an event leaves the elements, their attributes and their handlers as they are. -/
theorem event_rows (s : StY) (e : Event) : (fireSt s e).1.rows = s.rows := by
  simp only [StY.rows, fireSt]
  cases s.st.tree with
  | none => rfl
  | some n => simp only [Option.map_some, rows_mark]

/-! ## A dispatch of the source -/

/-- A handler of the source: its statements and the scope of its place. -/
abbrev Fn := Env × List HA

/-- Its statements on the machine. -/
def Fn.mach (f : Fn) : List CAct := (encL f.2).map (Act.close f.1)

/-- What the functions of one station do, by the meaning of the source (`exL`): each finds the signals and the event as the one before left them,
    also if that one threw, and after `stopImmediatePropagation` none is called. For each call its logs and its error. -/
def says (F : Bool → Nat → Val) (pas : Bool) : List Fn → Evt → Sto → Sto × Evt × List (List (Nat × Val) × Option Nat)
  | [], q, S => (S, q, [])
  | f :: fs, q, S => if q.now then (S, q, []) else
    let r := exL f.1 F pas f.2 q S
    let y := says F pas fs r.q r.S
    (y.1, y.2.1, (r.logs, r.err) :: y.2.2)

/-- What the stations do one after the other: after `stopPropagation` none is reached. -/
def saysAll (pas : Bool) : List ((Bool → Nat → Val) × List Fn) → Evt → Sto → Sto × Evt × List (List (Nat × Val) × Option Nat)
  | [], q, S => (S, q, [])
  | st :: sts, q, S => if q.stop then (S, q, []) else
    let r := says st.1 pas st.2 q S
    let y := saysAll pas sts r.2.1 r.1
    (y.1, y.2.1, r.2.2 ++ y.2.2)

/-- The logs and the error of each call. -/
def Acc.said (a : Acc) : List (List (Nat × Val) × Option Nat) := a.parts.map fun c => (c.logs, c.err)

theorem runHs_source (F : Fields) (pas : Bool) (st : Station) : ∀ (fs : List Fn) (a : Acc),
    let r := runHs F pas st (fs.map Fn.mach) a
    let y := says (F st) pas fs a.q a.S
    r.S = y.1 ∧ r.q = y.2.1 ∧ r.said = a.said ++ y.2.2
  | [], a => ⟨rfl, rfl, (List.append_nil _).symm⟩
  | f :: fs, a => by
    simp only [List.map_cons, runHs, says]
    split
    · exact ⟨rfl, rfl, (List.append_nil _).symm⟩
    · obtain ⟨h1, h2, h3, h4⟩ := enc_ok f.1 (F st) pas f.2 a.q a.S
      obtain ⟨g1, g2, g3⟩ := runHs_source F pas st fs ⟨(exec (F st) pas 0 f.mach a.q a.S).S, (exec (F st) pas 0 f.mach a.q a.S).q,
        a.parts ++ [⟨(exec (F st) pas 0 f.mach a.q a.S).done, visible (runFn none true (exec (F st) pas 0 f.mach a.q a.S).done a.S).evs,
          (exec (F st) pas 0 f.mach a.q a.S).err, st.deleg⟩]⟩
      simp only [Fn.mach] at g1 g2 g3 ⊢
      rw [h1, h2] at g1 g2 g3 ⊢
      refine ⟨g1, g2, g3.trans ?_⟩
      simp only [Acc.said, List.map_append, List.map_cons, List.map_nil, h3, h4, List.append_assoc, List.cons_append, List.nil_append]

theorem runSts_source (F : Fields) (pas : Bool) : ∀ (sts : List (Station × List Fn)) (a : Acc), (∀ x ∈ sts, x.1.fns = x.2.map Fn.mach) →
    let r := runSts F pas (sts.map (·.1)) a
    let y := saysAll pas (sts.map fun x => (F x.1, x.2)) a.q a.S
    r.S = y.1 ∧ r.q = y.2.1 ∧ r.said = a.said ++ y.2.2
  | [], a, _ => ⟨rfl, rfl, (List.append_nil _).symm⟩
  | x :: sts, a, h => by
    simp only [List.map_cons, runSts, saysAll]
    split
    · exact ⟨rfl, rfl, (List.append_nil _).symm⟩
    · obtain ⟨h1, h2, h3⟩ := runHs_source F pas x.1 x.2 a
      rw [← h x List.mem_cons_self] at h1 h2 h3
      obtain ⟨g1, g2, g3⟩ := runSts_source F pas sts (runHs F pas x.1 x.1.fns a) fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [h1, h2] at g1 g2 g3
      exact ⟨g1, g2, by rw [g3, h3, List.append_assoc]⟩

/-- **A dispatch does what the handlers of the source mean** (conformance.runtime.client, event.delegate.path-order, event.delegate.stop,
    event.delegate.errors): if `src` gives the functions of the source for the stations of the event, the signals after the
    event, and what each call logs and throws, are those of `saysAll`, which runs the statements of the source (`HA.ex`) and
    does not mention the machine's statements. -/
theorem fire_source (s : StY) (e : Event) (src : List (Station × List Fn)) (h : src.map (·.1) = stations e s.rows)
    (hf : ∀ x ∈ src, x.1.fns = x.2.map Fn.mach) :
    let y := saysAll (passiveTypes.contains e.type) (src.map fun x => (fieldsOf s e x.1, x.2)) {} s.st.S
    (fireSt s e).1.st.S = y.1 ∧ (fire s e).said = y.2.2 := by
  have := runSts_source (fieldsOf s e) (passiveTypes.contains e.type) src ⟨s.st.S, {}, []⟩ hf
  rw [h] at this
  exact ⟨this.1, by simpa [Acc.said, fire] using this.2.2⟩

/-! ## Every handler of the machine is one of the source -/

/-- The handlers are translations of functions of the source. -/
def FromH (hs : List (Hnd (List Act))) : Prop := ∀ h ∈ hs, ∃ f : List HA, h.fn = encL f

mutual
/-- `FromH` for all elements of a template node. -/
def handN : Sx → Prop
  | .el _ _ click _ kids => FromH click ∧ handL kids
  | .dyn _ _ _ click _ kids => FromH click ∧ handL kids
  | .ifb _ a b => handL a ∧ handL b
  | .each _ _ b | .key _ b | .const _ b | .boundary b | .comp _ _ b => handL b
  | .snippet _ a b | .srec _ a b => handL a ∧ handL b
  | .text _ | .html .. | .render .. => True

/-- `handN` of each node. -/
def handL : List Sx → Prop
  | [] => True
  | t :: ts => handN t ∧ handL ts
end

theorem handL_mem : ∀ ts : List Sx, handL ts ↔ ∀ t ∈ ts, handN t
  | [] => by simp [handL]
  | t :: ts => by simp [handL, handL_mem ts]

theorem handL_append (a b : List Sx) : handL (a ++ b) ↔ handL a ∧ handL b := by
  simp only [handL_mem, List.mem_append, or_imp, forall_and]

theorem hnds_from (tag : String) (ps : List Part) : FromH ((ordered ps).flatMap (Part.hnds tag)) := by
  intro h hh
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
  cases p <;> simp only [Part.hnds, List.mem_singleton, List.not_mem_nil] at hp <;> exact ⟨_, by rw [hp]⟩

theorem inner_hand (ps : List Part) : handL (ps.flatMap Part.inner) := by
  rw [handL_mem]
  intro t ht
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp ht
  cases p <;> simp only [Part.inner, List.mem_singleton, List.not_mem_nil] at hp <;> subst hp <;> simp [handN, handL]

mutual
theorem lower_hand (m : Nat) : ∀ t : Yx, handL (t.lower m)
  | .text _ | .html _ | .render .. | .renderTwo .. => by simp [Yx.lower, handL, handN]
  | .title _ => by simp [Yx.lower, handL, handN, FromH]
  | .pick .. => by simp [Yx.lower, handL, handN]
  | .el tag ps kids => by
    simp only [Yx.lower, handL, handN, handL_append, and_true]
    exact ⟨hnds_from _ _, lowerY_hand m kids, inner_hand ps⟩
  | .dyn e ps kids => by
    simp only [Yx.lower, handL, handN, handL_append, and_true]
    exact ⟨hnds_from _ _, lowerY_hand _ kids, inner_hand ps⟩
  | .ifb c a b => by simp only [Yx.lower, handL, handN, and_true]; exact ⟨lowerY_hand _ a, lowerY_hand _ b⟩
  | .each _ _ b | .key _ b | .const _ b | .boundary b | .comp _ _ b => by
    simp only [Yx.lower, handL, handN, and_true]; exact lowerY_hand _ b
  | .snippet _ a b | .srec _ a b => by
    simp only [Yx.lower, handL, handN, and_true]; exact ⟨lowerY_hand _ a, lowerY_hand _ b⟩
  | .two _ a b rest => by
    simp only [Yx.lower, handL, handN, and_true]; exact ⟨⟨lowerY_hand _ a, lowerY_hand _ b⟩, lowerY_hand _ rest⟩

theorem lowerY_hand (m : Nat) : ∀ ts : List Yx, handL (lowerY m ts)
  | [] => trivial
  | t :: ts => by rw [lowerY, handL_append]; exact ⟨lower_hand m t, lowerY_hand m ts⟩
end

mutual
theorem frontN_hand : ∀ t : Sx, handN t → handN (frontN t)
  | .snippet _ _ rest, h | .srec _ _ rest, h => ⟨h.1, front_hand rest h.2⟩
  | .const _ rest, h => by simp only [frontN, handN] at h ⊢; exact front_hand rest h
  | .text _, h | .html .., h | .el .., h | .dyn .., h | .ifb .., h | .each .., h | .key .., h | .render .., h | .boundary _, h | .comp .., h => h

theorem front_hand : ∀ ts : List Sx, handL ts → handL (front ts)
  | [], h => h
  | [t], h => ⟨frontN_hand t h.1, trivial⟩
  | t :: u :: ts, h => by
    simp only [front]
    rw [handL_mem] at h ⊢
    exact fun x hx => h x ((sorted_ok _).1.subset hx)
end

mutual
theorem hoistN_hand : ∀ t : Sx, handN t → handN (hoistN t)
  | .el _ _ _ _ kids, h | .dyn _ _ _ _ _ kids, h => ⟨h.1, hoistL_hand kids h.2⟩
  | .ifb _ a b, h | .snippet _ a b, h | .srec _ a b, h => ⟨hoistL_hand a h.1, hoistL_hand b h.2⟩
  | .each _ _ b, h | .key _ b, h | .const _ b, h | .boundary b, h => by simp only [hoistN, handN] at h ⊢; exact hoistL_hand b h
  | .comp _ _ b, h => by simp only [hoistN, handN] at h ⊢; exact front_hand _ (hoistL_hand b h)
  | .text _, h | .html .., h | .render .., h => h

theorem hoistL_hand : ∀ ts : List Sx, handL ts → handL (hoistL ts)
  | [], h => h
  | t :: ts, h => ⟨hoistN_hand t h.1, hoistL_hand ts h.2⟩
end

mutual
theorem placeN_hand : ∀ (t : Sx) (c : Spot), handN t → handN (placeN c t)
  | .el _ _ _ _ kids, c, h => by simp only [placeN]; split <;> exact ⟨h.1, placeL_hand kids _ h.2⟩
  | .dyn _ _ _ _ _ kids, c, h => ⟨h.1, placeL_hand kids _ h.2⟩
  | .ifb _ a b, c, h | .snippet _ a b, c, h | .srec _ a b, c, h => ⟨placeL_hand a _ h.1, placeL_hand b _ h.2⟩
  | .each _ _ b, c, h | .key _ b, c, h | .const _ b, c, h | .boundary b, c, h | .comp _ _ b, c, h => by
    simp only [placeN, handN] at h ⊢; exact placeL_hand b _ h
  | .text _, _, h | .html .., _, h | .render .., _, h => h

theorem placeL_hand : ∀ (ts : List Sx) (c : Spot), handL ts → handL (placeL c ts)
  | [], _, h => h
  | t :: ts, c, h => ⟨placeN_hand t c h.1, placeL_hand ts c h.2⟩
end

mutual
/-- `FromH` for all elements of a template node of the machine. -/
def handT : Tm → Prop
  | .text _ => True
  | .el _ _ click kids => FromH click ∧ handTs kids
  | .ifb _ a b => handTs a ∧ handTs b
  | .each _ _ b | .comp _ _ b => handTs b

/-- `handT` of each node. -/
def handTs : List Tm → Prop
  | [] => True
  | t :: ts => handT t ∧ handTs ts
end

/-- `handT` for all snippets of a scope. -/
def SnH (sn : List (List Exp → Tm)) : Prop := ∀ f ∈ sn, ∀ args, handT (f args)

theorem SnH.snoc {sn : List (List Exp → Tm)} (h : SnH sn) {f : List Exp → Tm} (hf : ∀ args, handT (f args)) : SnH (sn ++ [f]) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · rw [List.mem_singleton.mp hg]; exact hf

mutual
theorem tm_hand (fuel : Nat) : ∀ (t : Sx) (m : Nat) (sn : List (List Exp → Tm)), handN t → SnH sn → handT (t.lower fuel m sn)
  | .text _, _, _, _, _ | .html .., _, _, _, _ => trivial
  | .el _ _ _ _ kids, m, sn, h, hs => by
    simp only [Sx.lower]
    split
    · exact ⟨h.1, tm_handL fuel kids m sn h.2 hs⟩
    · exact ⟨⟨h.1, tm_handL fuel kids m sn h.2 hs⟩, trivial⟩
  | .dyn _ _ _ _ _ kids, m, sn, h, hs => ⟨trivial, ⟨h.1, tm_handL fuel kids _ sn h.2 hs⟩, trivial⟩
  | .ifb _ a b, m, sn, h, hs => ⟨tm_handL fuel a m sn h.1 hs, tm_handL fuel b m sn h.2 hs⟩
  | .each _ _ b, m, sn, h, hs | .key _ b, m, sn, h, hs | .const _ b, m, sn, h, hs | .boundary b, m, sn, h, hs | .comp _ _ b, m, sn, h, hs => by
    simp only [Sx.lower, handT, handN] at h ⊢; exact tm_handL fuel b _ sn h hs
  | .snippet n a b, m, sn, h, hs => by
    simp only [Sx.lower, handT]
    exact tm_handL fuel b m _ h.2 (hs.snoc fun args => by simp only [handT]; exact tm_handL fuel a _ sn h.1 hs)
  | .srec n a b, m, sn, h, hs => by
    simp only [Sx.lower, handT]
    refine tm_handL fuel b m _ h.2 (hs.snoc ?_)
    have : ∀ k args, handT (iter (fun _ => Tm.comp (pass m) [deepStmt] [])
        (fun g (args : List Exp) => Tm.comp (pass m ++ argsOf n args) [] (lowerL fuel (m + n) (sn ++ [g]) a)) k args) := by
      intro k
      induction k with
      | zero => intro _; trivial
      | succ k ih => intro args; simp only [iter, handT]; exact tm_handL fuel a _ _ h.1 (hs.snoc ih)
    exact this fuel
  | .render i args, m, sn, _, hs => by
    simp only [Sx.lower]
    split
    · rename_i f hf; exact hs f (List.mem_of_getElem? hf) args
    · trivial

theorem tm_handL (fuel : Nat) : ∀ (ts : List Sx) (m : Nat) (sn : List (List Exp → Tm)), handL ts → SnH sn → handTs (lowerL fuel m sn ts)
  | [], _, _, _, _ => trivial
  | t :: ts, m, sn, h, hs => ⟨tm_hand fuel t m sn h.1 hs, tm_handL fuel ts m sn h.2 hs⟩
end

/-- The handlers of a component on the machine are those of its source. -/
theorem app_hand (p : AppY) : handT p.lower.lower.tm := by
  simp only [App.tm, AppX.lower, handT]
  exact tm_handL _ _ _ _ (placeL_hand _ _ (front_hand _ (hoistL_hand _ (lowerY_hand _ p.body)))) fun f hf => by cases hf

/-- The functions are functions of the source. -/
def FromC (hs : List (Hnd (List CAct))) : Prop := ∀ h ∈ hs, ∃ f : Fn, h.fn = f.mach

mutual
/-- `FromC` for all elements of a tree. -/
def handNd : Nd → Prop
  | .text _ => True
  | .el _ _ click kids => FromC click ∧ handNds kids
  | .blk _ _ _ _ _ _ items => handNds items
  | .item _ _ _ _ kids => handNds kids
  | .inst _ _ _ tpl _ => handNds tpl

/-- `handNd` of each node. -/
def handNds : List Nd → Prop
  | [] => True
  | n :: ns => handNd n ∧ handNds ns
end

theorem close_from {env : Env} {hs : List (Hnd (List Act))} (h : FromH hs) : FromC (closeOn env hs) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨f, hf⟩ := h y hy
  exact ⟨(env, f), by simp only [hf, Fn.mach]⟩

theorem items_hand {G : Nat → List Nd → Prop} (hG : ∀ k kids, G k kids → handNds kids) : ∀ items : List Nd,
    (∀ n ∈ items, ∃ k born s h kids, n = .item k born s h kids ∧ G k kids) → handNds items
  | [], _ => trivial
  | n :: ns, h => by
    obtain ⟨k, born, s, h0, kids, rfl, g⟩ := h n List.mem_cons_self
    exact ⟨hG k kids g, items_hand hG ns fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

mutual
theorem good_hand {u : Bool} {S : Sto} : ∀ (t : Tm) (L : Path) (env : Env) (n : Nd), handT t → Good u S t L env n → handNd n
  | .text _, _, _, n, _, h => by obtain ⟨r, rfl, _⟩ := h; trivial
  | .el _ _ _ kids, L, env, n, ht, h => by
    obtain ⟨rs, ns, rfl, _, h2⟩ := h
    exact ⟨close_from ht.1, good_handL kids L 0 env ns ht.2 h2⟩
  | .ifb c a b, L, env, n, ht, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    refine items_hand (fun k kids hk => ?_) items h.each
    by_cases h0 : k = 0
    · simp only [h0, ite_true] at hk; exact good_handL a _ 0 env kids ht.1 hk
    · simp only [h0, ite_false] at hk; exact good_handL b _ 0 env kids ht.2 hk
  | .each _ _ body, L, env, n, ht, h => by
    obtain ⟨born, p, r, items, rfl, h⟩ := h
    simp only [handT] at ht
    exact items_hand (fun k kids hk => good_handL body _ 0 _ kids ht hk) items h.each
  | .comp _ _ body, L, env, n, ht, h => by
    obtain ⟨born, pres, ns, lates, rfl, _, _, _, _, h5⟩ := h
    simp only [handT] at ht
    exact good_handL body L 0 _ ns ht h5

theorem good_handL {u : Bool} {S : Sto} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Nd), handTs ts → GoodL u S ts L i env ns →
    handNds ns
  | [], _, _, _, ns, _, h => by subst h; trivial
  | t :: ts, L, i, env, ns, ht, h => by
    obtain ⟨n, ns', rfl, h1, h2⟩ := h
    exact ⟨good_hand t _ env n ht.1 h1, good_handL ts L (i + 1) env ns' ht.2 h2⟩
end

/-- `FromC` for the elements of a list. -/
def FromE (up : List El) : Prop := ∀ x ∈ up, FromC x.hs

theorem FromE.cons {x : El} {up : List El} (h : FromC x.hs) (hu : FromE up) : FromE (x :: up) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hu y hy

mutual
theorem leafN_hand (k : Key) : ∀ (n : DNode Unit) (up : List El), FromE up → ∀ r ∈ leafN k up n, FromE r
  | .element ns n as _ cs, up, hu, r, hr => by
    have h' : FromE (⟨⟨ns, String.ofList n⟩, as, [], k, []⟩ :: up) := FromE.cons (fun x (h : x ∈ []) => by cases h) hu
    simp only [leafN, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact h'
    · exact leafL_hand k cs _ h' r hr
  | .text _, _, _, _, hr | .comment _, _, _, _, hr | .raw _, _, _, _, hr => by cases hr

theorem leafL_hand (k : Key) : ∀ (ns : List (DNode Unit)) (up : List El), FromE up → ∀ r ∈ leafL k up ns, FromE r
  | [], _, _, _, hr => by cases hr
  | n :: ns, up, hu, r, hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact leafN_hand k n up hu r hr
    · exact leafL_hand k ns up hu r hr
end

theorem numbered_hand {rows : List (List El)} (h : ∀ r ∈ rows, FromE r) : ∀ r ∈ numbered rows, FromE r := by
  intro r hr
  obtain ⟨⟨r0, i⟩, h0, rfl⟩ := List.mem_map.mp hr
  have := h r0 (List.fst_mem_of_mem_zipIdx h0)
  cases r0 with
  | nil => exact this
  | cons x up => exact FromE.cons (this x List.mem_cons_self) fun y hy => this y (List.mem_cons_of_mem _ hy)

mutual
theorem rows_hand : ∀ (n : Nd) (L : Path) (b : Nat) (up : List El), handNd n → FromE up → ∀ r ∈ Nd.rows L b up n, FromE r
  | .text _, L, b, up, _, hu => numbered_hand (leafL_hand _ _ up hu)
  | .el tag _ click kids, L, b, up, h, hu => by
    intro r hr
    simp only [Nd.rows, List.mem_cons] at hr
    have h' := fun k d a => FromE.cons (x := ⟨tag, a, click, k, d⟩) h.1 hu
    rcases hr with rfl | hr
    · exact h' _ _ _
    · exact rows_handL kids L 0 b _ h.2 (h' _ _ _) r hr
  | .blk _ _ _ _ _ _ items, L, b, up, h, hu => rows_handI items L b up h hu
  | .item _ born s _ kids, L, b, up, h, hu => by
    intro r hr
    simp only [Nd.rows] at hr
    split at hr
    · exact rows_handL kids L 0 born up h hu r hr
    · cases hr
  | .inst _ born _ tpl _, L, b, up, h, hu => rows_handL tpl L 0 born up h hu

theorem rows_handL : ∀ (ns : List Nd) (L : Path) (i b : Nat) (up : List El), handNds ns → FromE up → ∀ r ∈ rowsL' L i b up ns, FromE r
  | [], _, _, _, _, _, _, _, hr => by cases hr
  | n :: ns, L, i, b, up, h, hu, r, hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact rows_hand n _ b up h.1 hu r hr
    · exact rows_handL ns L (i + 1) b up h.2 hu r hr

theorem rows_handI : ∀ (ns : List Nd) (L : Path) (b : Nat) (up : List El), handNds ns → FromE up → ∀ r ∈ rowsI L b up ns, FromE r
  | [], _, _, _, _, _, _, hr => by cases hr
  | n :: ns, L, b, up, h, hu, r, hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact rows_hand n _ b up h.1 hu r hr
    · exact rows_handI ns L b up h.2 hu r hr
end

theorem fns_from {x : El} (h : FromC x.hs) (type : String) (cap deleg : Bool) : ∀ g ∈ x.fns type cap deleg, ∃ f : Fn, g = f.mach := by
  intro g hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  exact h y (List.mem_filter.mp hy).1

/-- The functions of all stations of an event are functions of the source. -/
theorem stations_from {rows : List (List El)} (h : ∀ r ∈ rows, FromE r) (e : Event) : ∀ st ∈ stations e rows, ∀ g ∈ st.fns, ∃ f : Fn, g = f.mach := by
  have hg : ∀ (cap : Bool) (n : String), ∀ g ∈ (globalAt rows e.type cap n).fns, ∃ f : Fn, g = f.mach := by
    intro cap n g hg
    obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hg
    have hx := (globals_ok n rows).1.mem_iff.mp hx
    obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
    refine fns_from ?_ _ _ _ g hg
    cases r with
    | nil => cases he
    | cons y up =>
      simp only at he
      split at he
      · cases he; exact h _ hr _ List.mem_cons_self
      · cases he
  have hm : ∀ (cap : Bool) (l : List String), ∀ st ∈ l.map (globalAt rows e.type cap), ∀ g ∈ st.fns, ∃ f : Fn, g = f.mach := by
    intro cap l st hst
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hst
    exact hg cap n
  unfold stations
  simp only
  split
  · split
    · rename_i i _ x up hx
      have hr : FromE (x :: up) := h _ (List.mem_filter.mp (List.mem_of_getElem? hx)).1
      have hl : ∀ (cap deleg : Bool) (l : List El), (∀ y ∈ l, y ∈ x :: up) →
          ∀ st ∈ l.map (fun y => (⟨y.name.name, some y.key, deleg, y.fns e.type cap deleg, cap⟩ : Station)), ∀ g ∈ st.fns, ∃ f : Fn, g = f.mach := by
        intro cap deleg l hl st hst
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hst
        exact fns_from (hr y (hl y hy)) _ _ _
      intro st hst
      rcases List.mem_append.mp hst with hst | hst
      · rcases List.mem_append.mp hst with hst | hst
        · exact hm _ _ st hst
        · exact hl _ _ _ (fun y hy => List.mem_reverse.mp hy) st hst
      · split at hst
        · rcases List.mem_append.mp hst with hst | hst
          · rcases List.mem_append.mp hst with hst | hst
            · exact hl _ _ _ (fun y hy => hy) st hst
            · refine hl _ _ (x :: up.filter fun y => !y.disabled) (fun y hy => ?_) st hst
              rcases List.mem_cons.mp hy with rfl | hy
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_filter.mp hy).1
          · exact hm _ _ st hst
        · exact hl _ _ [x] (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self) st hst
    · intro st hst; cases hst
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact hm _ _ st hst
    · exact hm _ _ st hst
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact hm _ _ st hst
    · exact hm _ _ st hst
  · intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact hg _ _
    · exact hg _ _

theorem pick_fns : ∀ gs : List (List CAct), (∀ g ∈ gs, ∃ f : Fn, g = f.mach) → ∃ fs : List Fn, gs = fs.map Fn.mach
  | [], _ => ⟨[], rfl⟩
  | g :: gs, h => by
    obtain ⟨f, rfl⟩ := h g List.mem_cons_self
    obtain ⟨fs, rfl⟩ := pick_fns gs fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact ⟨f :: fs, rfl⟩

theorem pick_src : ∀ sts : List Station, (∀ st ∈ sts, ∀ g ∈ st.fns, ∃ f : Fn, g = f.mach) →
    ∃ src : List (Station × List Fn), src.map (·.1) = sts ∧ ∀ x ∈ src, x.1.fns = x.2.map Fn.mach
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | st :: sts, h => by
    obtain ⟨fs, hf⟩ := pick_fns st.fns (h st List.mem_cons_self)
    obtain ⟨src, h1, h2⟩ := pick_src sts fun s hs => h s (List.mem_cons_of_mem _ hs)
    refine ⟨(st, fs) :: src, by simp only [List.map_cons, h1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf
    · exact h2 x hx

/-- **An event on any component, by the meaning of its handlers** (conformance.runtime.client, sec-event-attributes-client): in every
    state that a component reaches, the functions of the stations of an event are functions `src` of its source, and the
    signals after the event, and what each call logs and throws, are those of `saysAll`, which runs the statements of the source one
    after the other and does not mention the machine. -/
theorem client_event_source (p : AppY) {s : StY} (h : ReachedY p.lower.lower s) (e : Event) :
    ∃ src : List (Station × List Fn), src.map (·.1) = stations e s.rows ∧ (∀ x ∈ src, x.1.fns = x.2.map Fn.mach) ∧
      let y := saysAll (passiveTypes.contains e.type) (src.map fun x => (fieldsOf s e x.1, x.2)) {} s.st.S
      (fireSt s e).1.st.S = y.1 ∧ (fire s e).said = y.2.2 := by
  have hr : ∀ r ∈ s.rows, FromE r := by
    unfold StY.rows
    cases ht : s.st.tree with
    | none => intro r hr; cases hr
    | some n =>
      exact rows_hand n [] 0 [] (good_hand _ _ _ _ (app_hand p) ((reachY_ok h).2 n ht).good) fun _ h => by cases h
  obtain ⟨src, h1, h2⟩ := pick_src _ (stations_from hr e)
  exact ⟨src, h1, h2, fire_source s e src h1 h2⟩

/-! ## The inputs of the user after a flush -/

/-- **Which inputs of the user are left after a flush** (attr.runtime.update, bind.value.resync): each comes from one before the flush, its
    element is still there, and `Ov.keep` has kept it for the attributes and the content that the element has now. -/
theorem resync_ok (s : StY) (k : Nat) {key : Key} {o : Ov} (h : (key, o) ∈ (opY (.flush k) s).1.1.ovs) :
    let s' := (opY (.flush k) s).1.1
    ∃ o0 i n as cs, (key, o0) ∈ s.ovs ∧ s'.keyAt i = some key ∧ (StY.values.elemsL s'.raw)[i]? = some (n, as, cs) ∧
      o0.keep n as cs = some o := by
  simp only [opY, resync, List.mem_filterMap] at h
  obtain ⟨⟨k0, o0⟩, h0, h⟩ := h
  split at h
  · rename_i n as cs hx
    split at h
    · cases h
    · obtain ⟨o', h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨i, hi, he⟩ := Option.bind_eq_some_iff.mp hx
      refine ⟨o0, i, n, as, cs, h0, ?_, he, h1⟩
      obtain ⟨hlt, hk, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Option.any_eq_true, decide_eq_true_eq] at hk
      obtain ⟨x, hx1, hx2⟩ := hk
      show StY.keyAt _ i = _
      unfold StY.keyAt
      rw [Option.bind_eq_some_iff]
      exact ⟨_, List.getElem?_eq_getElem hlt, by rw [hx1]; exact congrArg some hx2⟩
  · cases h

/-- **After a flush a control with `bind:value` shows the bound value** (bind.value.resync, bind.value.number-same): an input of the user is
    left only where no text binding of `value` is, and beside a number binding only if it is another text of the bound number. -/
theorem flush_bound (s : StY) (k : Nat) {key : Key} {o : Ov} (h : (key, o) ∈ (opY (.flush k) s).1.1.ovs) (hp : o.prop = "value") :
    let s' := (opY (.flush k) s).1.1
    ∃ i n as cs, s'.keyAt i = some key ∧ (StY.values.elemsL s'.raw)[i]? = some (n, as, cs) ∧
      (n ≠ "select".toList → match attrOf as (propName .number "value") with
        | some v => numOf (o.val.getD "") = numOf v
        | none => attrOf as (propName .bound "value") = none) := by
  obtain ⟨o0, i, n, as, cs, _, h1, h2, h3⟩ := resync_ok s k h
  refine ⟨i, n, as, cs, h1, h2, fun hn => ?_⟩
  have hq : o0.prop = "value" ∧ (∀ v, attrOf as (propName .number "value") = some v → numOf (o0.val.getD "") = numOf v → o0.val = o.val) := by
    unfold Ov.keep at h3
    split at h3
    · rename_i hc
      refine ⟨hc.1, fun v hv hw => ?_⟩
      rw [hv] at h3
      cases hb : attrOf as (propName .bound "value") <;> simp only [hb, hw, ite_true, Option.some.injEq] at h3 <;> rw [← h3]
    · split at h3
      · cases h3; exact ⟨hp, fun _ _ _ => rfl⟩
      · cases h3
  cases hv : attrOf as (propName .number "value") with
  | some v =>
    have := keep_number (as := as) cs hq.1 hn hv
    rw [h3] at this
    split at this
    · rename_i hw; simp only; rw [← hq.2 v hv hw]; exact hw
    · cases this
  | none =>
    cases hb : attrOf as (propName .bound "value") with
    | none => rfl
    | some v => rw [keep_bound cs hq.1 hn hb hv] at h3; cases h3

/-! ## Mount and unmount -/

/-- **`mount` and `unmount`** (conformance.runtime.client): `mount` shows the view of the source for the first values. After a flush
    that ends, `unmount` calls the teardown functions of all effects of the source in tree order, and leaves nothing in the target and
    in `document.head`. -/
theorem client_ends_y (p : AppY) :
    (let s := (startY (Pkg00Front22.mountApp p.lower.lower)).1
     s.body = cliL (liveL true (p.lower.sem (seeA s.st.S)).dom) ∧ s.props = propsL (liveL true (p.lower.sem (seeA s.st.S)).dom)) ∧
    ∀ s, ReachedY p.lower.lower s → ∀ n, s.st.tree = some n → ∀ k, (opY (.flush k) s).2 = true →
      let s' := (opY (.flush k) s).1.1
      let u := opY .unmount s'
      u.1.2 = (seenEvs s'.ups (Pkg00Front22.teardowns (p.lower.sem (seeA s'.st.S)).effs)).2 ∧ u.1.1.body = [] ∧ u.1.1.props = [] ∧ u.1.1.head = [] := by
  constructor
  · obtain ⟨n, h1, h2, _⟩ := Pkg00Front22.client_mount p.lower
    have hr : (startY (Pkg00Front22.mountApp p.lower.lower)).1.raw =
        liveL true (p.lower.sem (seeA (startY (Pkg00Front22.mountApp p.lower.lower)).1.st.S)).dom := by
      simp only [startY, StY.raw, h1, h2]
    have := page_plain (s := (startY (Pkg00Front22.mountApp p.lower.lower)).1) rfl
    rw [hr] at this
    exact this
  · intro s h n hn k he
    obtain ⟨n', h1, h2⟩ := settled_y h hn k he
    obtain ⟨g1, g2⟩ := Pkg00Front22.client_unmount (s := (opY (.flush k) s).1.1.st) h1 h2
    refine ⟨by simp only [← g1]; rfl, ?_, ?_, ?_⟩
    · simp only [StY.body, StY.now, StY.raw]
      rw [show (opY .unmount (opY (.flush k) s).1.1).1.1.st.tree = none from g2]; rfl
    · simp only [StY.props, StY.now, StY.raw]
      rw [show (opY .unmount (opY (.flush k) s).1.1).1.1.st.tree = none from g2]; rfl
    · simp only [StY.head, StY.headPieces]
      rw [show (opY .unmount (opY (.flush k) s).1.1).1.1.st.tree = none from g2]; rfl

end SvelteSSR.Pkg00Front25
