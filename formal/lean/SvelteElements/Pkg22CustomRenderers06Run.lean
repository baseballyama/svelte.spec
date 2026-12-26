/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-06": the machine implements the declarative
  rules (`run_ok`): for every program, goal, world and recursion bound that suffices, the nodes that a run
  inserts before its anchor show the content of `Sem`, no other node changes, the log grows by the log of the
  content, and the current renderer is restored, also when the run throws.
-/
import SvelteElements.Pkg22CustomRenderers06Store

namespace SvelteElements.Pkg22CustomRenderers06

open SvelteElements

set_option autoImplicit false

/-! ## The log -/

/-- The calls of `embed` and `host` in a log. -/
def callsOf (es : List Ev) : List Call := es.filterMap fun e => match e with
  | .connect c => some c
  | _ => none

/-- From `w` to `w'` the log grew by `es`, whose calls are numbered in order. -/
structure LogE (w w' : World) (es : List Ev) : Prop where
  log : w'.log = w.log ++ es
  nth : (callsOf es).map (·.nth) = List.range' w.calls (callsOf es).length
  calls : w'.calls = w.calls + (callsOf es).length

theorem LogE.refl {w w' : World} (h : w'.log = w.log) (h' : w'.calls = w.calls) : LogE w w' [] :=
  ⟨by simp [h], rfl, h'⟩

theorem LogE.trans {w w1 w2 : World} {a b : List Ev} (h : LogE w w1 a) (h' : LogE w1 w2 b) : LogE w w2 (a ++ b) where
  log := by rw [h'.log, h.log]; simp
  nth := by
    have e : callsOf (a ++ b) = callsOf a ++ callsOf b := by simp [callsOf]
    rw [e, List.map_append, h.nth, h'.nth, h.calls, List.length_append, ← List.range'_append_1]
  calls := by
    have e : callsOf (a ++ b) = callsOf a ++ callsOf b := by simp [callsOf]
    rw [h'.calls, h.calls, e, List.length_append]; omega

theorem LogE.left {w v w' : World} {es : List Ev} (h : LogE w w' es) (h1 : v.log = w.log) (h2 : v.calls = w.calls) :
    LogE v w' es := ⟨by rw [h.log, h1], by rw [h.nth, h2], by rw [h.calls, h2]⟩

theorem LogE.right {w v w' : World} {es : List Ev} (h : LogE w w' es) (h1 : v.log = w'.log) (h2 : v.calls = w'.calls) :
    LogE w v es := ⟨by rw [h1, h.log], h.nth, by rw [h2, h.calls]⟩

/-! ## What a run does to the stores -/

/-- From `w` to `w'` the nodes `L` were inserted before `a`; after a run without exception they show `ts`. -/
structure Geo (w w' : World) (p a : Nat) (pre post : List Nat) (ts : List XT) (err : Option Err) (L : List Nat) : Prop where
  grow : Grow w w' p a pre post L
  direct : Direct p ts
  shows : err = none → showL w'.st w'.reg w.next w'.next w.cur ts L

theorem geo_empty {w : World} (h : w.WF) {p : Nat} (hp : p < w.next) (a : Nat) (pre post : List Nat) :
    Geo w w p a pre post [] none [] :=
  ⟨(Quiet.refl h).grow hp, direct_none (by simp), fun _ => rfl⟩

theorem Geo.seq {w w1 w2 : World} {p a : Nat} {pre post L M : List Nat} {ts us : List XT} {err : Option Err}
    (g : Geo w w1 p a pre post ts none L) (g' : Geo w1 w2 p a (pre ++ L) post us err M) (hp : p < w.next) :
    Geo w w2 p a pre post (ts ++ us) err (L ++ M) where
  grow := g.grow.trans g'.grow hp
  direct := direct_append g.direct g'.direct
  shows he := by
    refine showL_append (g'.grow.keep hp (Nat.le_refl _) (Nat.le_refl _) (g.shows rfl)) ?_
    have := g'.shows he
    rw [g.grow.cur] at this
    exact showL_mono g.grow.le (Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ h => h) _ _ _ this

/-- The marker that `add` inserts is an anchor after `pre`. -/
theorem add_at {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) (k : NewKind) :
    At (w.add k a) p w.next pre (a :: post) := by
  obtain ⟨g, _, hn⟩ := add_grow h k
  obtain ⟨_, _, k', ks, e⟩ := g.new w.next List.mem_cons_self
  have hp := h.hp
  refine ⟨g.wf, ⟨k', ks, by rw [g.cur]; exact e⟩, ?_, by omega, by omega, by omega, ?_⟩
  · obtain ⟨kp, pp, e⟩ := h.kids
    exact ⟨kp, pp, by rw [g.cur, g.kids kp pp e]; simp⟩
  · intro x hx
    have := (h.hpre x hx).1
    exact ⟨by omega, by omega⟩

theorem add_geo {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) (k : NewKind) {t : XT}
    (ht : (t = .mark ∧ k = cm) ∨ ∃ s, t = .text s ∧ k = .text s) :
    Geo w (w.add k a) p a pre post [t] none [w.next] := by
  obtain ⟨g, hk, hn⟩ := add_grow h k
  refine ⟨g, direct_none ?_, fun _ => showL_one.mpr ?_⟩
  · rcases ht with ⟨rfl, _⟩ | ⟨s, rfl, _⟩ <;> simp
  · rcases ht with ⟨rfl, rfl⟩ | ⟨s, rfl, rfl⟩ <;>
      exact ⟨w.next, rfl, Nat.le_refl _, by omega, hk⟩

/-- Content before a new marker, which stays after it. -/
theorem Geo.site {w w2 : World} {p a : Nat} {pre post L : List Nat} {ts : List XT} {err : Option Err}
    (h : At w p a pre post) (g : Geo (w.add cm a) w2 p w.next pre (a :: post) ts err L) :
    Geo w w2 p a pre post (ts ++ fin err) err (L ++ [w.next]) := by
  obtain ⟨g0, hk, hn⟩ := add_grow h cm
  refine ⟨g0.site g.grow h.hp, direct_append g.direct (direct_fin _ _), fun he => ?_⟩
  subst he
  have h1 := g.shows rfl
  rw [g0.cur] at h1
  refine showL_append (showL_mono g0.le (Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ h => h) _ _ _ h1) ?_
  refine showL_one.mpr ⟨w.next, rfl, Nat.le_refl _, Nat.lt_of_lt_of_le (by omega) g.grow.le, ?_⟩
  have hp := h.hp
  unfold kc
  rw [g.grow.frame _ _ (by omega) (fun e => by omega)]
  exact hk

/-- The content of a boundary is removed: the parent has only the two markers again. -/
theorem cut_geo {w w' : World} {h : H} {p : Nat} {pre post L : List Nat} (hat : At w p h.m (pre ++ [h.s]) post)
    (g : Grow w w' p h.m (pre ++ [h.s]) post L) (hc : h.rd = w.cur) (hs : h.s ∉ pre) :
    Geo w (w'.cut h) p h.m (pre ++ [h.s]) post [] none [] ∧ LogE w' (w'.cut h) [] := by
  have hat' := g.at hat
  obtain ⟨kp, pp, ep⟩ := hat.kids
  have ep' := g.kids kp pp ep
  have hcur := g.cur
  let w1 : World := { w' with cur := h.rd, pend := w'.pend.filter fun q => !(q.hs.any (·.m == h.m)) }
  have hpar : w1.parent h.m = p := by
    have := hat'.parent
    unfold World.parent at this ⊢
    show ((w'.st h.rd h.m).bind _).getD 0 = p
    rw [hc, ← hcur]; exact this
  have hkids : w1.kids p = pre ++ h.s :: (L ++ h.m :: post) := by
    show ((w'.st h.rd p).map _).getD [] = _
    rw [hc, ep']; simp
  have hbt : between h.s h.m (w1.kids (w1.parent h.m)) = L := by
    rw [hpar, hkids]
    refine between_at h.s h.m L post (fun hm => ?_) pre hs
    have := (g.new _ hm).1; have := hat.ha; omega
  have hcut : w'.cut h = w1.drop L := by
    show w1.drop (between h.s h.m (w1.kids (w1.parent h.m))) = _
    rw [hbt]
  have hp := hat.hp
  obtain ⟨i1, i2, i3, i4, i5, i6, _, i8⟩ := drop_st (p := p) (pre := pre ++ [h.s]) (rest := h.m :: post) (kp := kp)
    (pp := pp) w.cur L w1 hc (by show w'.st w.cur p = _; rw [ep']; simp) (fun x hx => by
      obtain ⟨h1, _, h3⟩ := g.new x hx
      refine ⟨by omega, fun hm => ?_, h3⟩
      have := (hat.hpre x hm).1; omega) g.nodup
  rw [← hcut] at i1 i2 i3 i4 i5 i6 i8
  have hfr : ∀ r n, n < w.next → ¬(r = w.cur ∧ n = p) → (w'.cut h).st r n = w.st r n := by
    intro r n hn hne
    rw [i8 r n (by
      by_cases hr : r = w.cur
      · exact .inr ⟨fun hm => by have := (g.new _ hm).1; omega, fun e => hne ⟨hr, e⟩⟩
      · exact .inl hr)]
    exact g.frame r n hn hne
  have hnx : (w'.cut h).next = w'.next := i3
  refine ⟨⟨⟨by rw [hnx]; exact g.le, ?_, i2, hfr, ?_, by simp, .nil, by rw [i4]; exact g.reg⟩,
    direct_none (by simp), fun _ => rfl⟩, LogE.refl i5 i6⟩
  · intro r n hn
    rw [hnx] at hn
    rw [i8 r n (by
      by_cases hr : r = w.cur
      · exact .inr ⟨fun hm => by have := (g.new _ hm).2.1; omega, fun e => by have := g.le; omega⟩
      · exact .inl hr)]
    exact g.wf r n hn
  · intro k pp' e
    rw [ep] at e; cases e
    rw [i1]; simp

theorem recover_not {go : Goal → Nat → World → Res} {h : H} (hf : able h.on h.failed = false) (e : Err) (w : World) :
    recover go h e w = (w, some e) := by simp [recover, hf]

theorem recover_able {go : Goal → Nat → World → Res} {h : H} (hf : able h.on h.failed = true) (e : Err) (w : World) :
    recover go h e w = go (.value none h.failed) h.m (w.take h e) := by simp [recover, hf]

theorem callsOf_onEv (on : Option String) (e : Err) : callsOf (onEv on e) = [] := by cases on <;> rfl

/-- The call of `onerror` is one entry of the log, or none, and no call of `embed` or `host`. -/
theorem take_log (w : World) (h : H) (e : Err) : LogE (w.cut h) (w.take h e) (onEv h.on e) :=
  ⟨rfl, by rw [callsOf_onEv]; rfl, by rw [callsOf_onEv]; rfl⟩

theorem take_at {w : World} {h : H} {p a : Nat} {pre post : List Nat} (hc : At (w.cut h) p a pre post) (e : Err) :
    At (w.take h e) p a pre post := ⟨hc.wf, hc.par, hc.kids, hc.hp, hc.ha, hc.ne, hc.hpre⟩

/-! ## One run -/

/-- **What a run does**: the nodes `L` were inserted before the anchor, the content `ts` and the exception
    `err` follow from the rules, and the log grew by the log of `ts`. -/
structure Done (P : Prog) (G : Goal) (w w' : World) (p a : Nat) (pre post : List Nat) (ts : List XT) (err : Option Err)
    (L : List Nat) : Prop where
  geo : Geo w w' p a pre post ts err L
  sem : Sem P w.cur G ts err
  log : LogE w w' (traceL ts)

/-- The runs of a goal before any anchor do what `Done` says. -/
def Ok (P : Prog) (G : Goal) (go : Nat → World → Res) : Prop :=
  ∀ (a : Nat) (w : World) (p : Nat) (pre post : List Nat), At w p a pre post → (∀ m, (go a w).2 ≠ some (.model m)) →
    ∃ ts L, Done P G w (go a w).1 p a pre post ts (go a w).2 L

/-- A run that stops at once. -/
theorem leaf {w w' : World} {p : Nat} (h : w.WF) (hp : p < w.next) (a : Nat) (pre post : List Nat) {ts : List XT}
    {err : Option Err} (hw : w' = w) (hd : ∀ who g how kk, .place who g how kk ∉ ts) (he : err = none → ts = []) :
    Geo w w' p a pre post ts err [] := by
  subst hw
  exact ⟨(Quiet.refl h).grow hp, direct_none hd, fun e => by rw [he e]; rfl⟩

/-- **CrossRenderers** (sec-crossrenderers): when the renderer throws, no store changes; otherwise one node of
    the host is inserted, and the content is in the new container, between the two markers. -/
theorem cross_ok {P : Prog} {go : Nat → World → Res} {who : Who} {g : Rd} {env : Env} {ts : List Tm}
    (ho : Ok P (.frag env ts) go) {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) (hne : g ≠ w.cur)
    {c : Call} (hc : CallOk w.cur g c) (hpar : ("parent", Arg.node (some p)) ∈ c.args) (hnth : c.nth = w.calls)
    (hm : ∀ m, (cross P go who g c a w).2 ≠ some (.model m)) :
    ∃ how ks L, how.call? = some c ∧
      Done P (.content who g env ts) w (cross P go who g c a w).1 p a pre post [.place who g how ks] (cross P go who g c a w).2 L := by
  have hdir : ∀ how kk, how.call? = some c → Direct p [.place who g how kk] := by
    intro how kk e who' g' how' kk' hmem c' hc'
    simp only [List.mem_singleton, XT.place.injEq] at hmem
    obtain ⟨_, _, rfl, _⟩ := hmem
    rw [e] at hc'; cases hc'
    exact hpar
  cases hk : P.conn c with
  | error e =>
    have e1 : cross P go who g c a w = ({ w with log := w.log ++ [.connect c], calls := w.calls + 1 }, some (.user e)) := by
      simp only [cross, hk]
    rw [e1]
    refine ⟨.refused c e, [], [], rfl, ⟨⟨?_, hdir _ _ rfl, by simp⟩, .refused _ _ _ _ _ _ _ hne hc hk, ?_⟩⟩
    · have q : Quiet w { w with log := w.log ++ [.connect c], calls := w.calls + 1 } :=
        ⟨Nat.le_refl _, h.wf, rfl, fun _ _ _ => rfl, fun _ h => h⟩
      exact q.grow h.hp
    · exact ⟨by simp [traceL, traceT, How.trace], by simp [traceL, traceT, How.trace, callsOf, hnth],
        by simp [traceL, traceT, How.trace, callsOf]⟩
  | ok k =>
    let w0 : World := { w with log := w.log ++ [.connect c], calls := w.calls + 1 }
    have h0 : At w0 p a pre post := ⟨h.wf, h.par, h.kids, h.hp, h.ha, h.ne, h.hpre⟩
    let w1 := w0.add (k.node.getD (markerKind w.cur)) a
    obtain ⟨g1, k1, n1⟩ : Grow w w1 p a pre post [w.next] ∧ kc w1.st w.cur w.next = some ((k.node.getD (markerKind w.cur)).kind, []) ∧
        w1.next = w.next + 1 := by
      obtain ⟨x, y, z⟩ := add_grow h0 (k.node.getD (markerKind w.cur))
      exact ⟨⟨x.le, x.wf, x.cur, x.frame, x.kids, x.new, x.nodup, x.reg⟩, y, z⟩
    let v1 : World := { w1 with cur := g }
    have hwf1 : v1.WF := g1.wf
    let v2 := ((v1.new k.box).new (markerKind g)).app v1.next (v1.next + 1)
    obtain ⟨a2, q2, n2, b2, s2⟩ := box_at hwf1 k.box (markerKind g)
    let v3 := (v2.new (markerKind g)).app v1.next v2.next
    have hv2 : v2.next = v1.next + 2 := n2
    obtain ⟨a3, n3, b3, z3, f3⟩ := end_at (w := v2) a2.wf (b := v1.next) (K := [v1.next + 1]) b2 (by omega)
      (by simp only [List.mem_singleton, forall_eq]; omega) (markerKind g)
    let v4 : World := { v3 with log := v3.log ++ [.enter who g], reg := v3.reg ++ [⟨w.cur, g, w.next, v1.next, v1.next + 1, v1.next + 2⟩] }
    have a4 : At v4 v1.next v2.next [v1.next + 1] [] := ⟨a3.wf, a3.par, a3.kids, a3.hp, a3.ha, a3.ne, a3.hpre⟩
    have ecr : cross P go who g c a w = ({ (go (v1.next + 2) v4).1 with cur := w.cur }, (go (v1.next + 2) v4).2) := by
      simp only [cross, hk]; rfl
    rw [ecr] at hm ⊢
    rw [hv2] at a4 z3
    obtain ⟨us, L, d⟩ := ho (v1.next + 2) v4 v1.next [v1.next + 1] [] a4 hm
    generalize go (v1.next + 2) v4 = res at d
    obtain ⟨w5, err⟩ := res
    obtain ⟨⟨gg, _, gs⟩, sm, lg⟩ := d
    have hv1 : v1.next = w.next + 1 := n1
    have hv3 : v3.next = v2.next + 1 := n3
    have hv4 : v4.next = v3.next := rfl
    have hle : v4.next ≤ w5.next := gg.le
    have q : Quiet w1 { w5 with cur := w.cur } := by
      refine ⟨by show w1.next ≤ w5.next; have : v1.next = w1.next := rfl; omega, gg.wf, g1.cur.symm, ?_, ?_⟩
      · intro r n hn
        have hn' : n < v1.next := hn
        show w5.st r n = w1.st r n
        rw [gg.frame r n (by omega) (fun e => by omega)]
        show v3.st r n = _
        rw [f3 r n (by omega) (fun e => by omega)]
        exact q2.frame r n hn'
      · intro x hx
        refine gg.reg x ?_
        show x ∈ v3.reg ++ _
        exact List.mem_append_left _ hx
    refine ⟨.across c k, us, [w.next], rfl, ⟨⟨?_, hdir _ _ rfl, ?_⟩, .across _ _ _ _ _ _ _ _ _ hne hc hk sm, ?_⟩⟩
    · have := g1.trans (q.grow (Nat.lt_of_lt_of_le h.hp g1.le) (a := a)) h.hp
      simpa using this
    · intro he
      refine showL_one.mpr ?_
      have fr : ∀ r n, n < v4.next → n ≠ v1.next → w5.st r n = v4.st r n := fun r n h1 h2 => gg.frame r n h1 (fun e => h2 e.2)
      refine ⟨w.next, v1.next, v1.next + 1, v1.next + 2, L, rfl, Nat.le_refl _, ?_, ?_, by omega, ?_, ?_,
        ⟨by omega, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩, ?_, ?_⟩
      · show w.next < w5.next; omega
      · show kc w5.st w.cur w.next = _
        rw [← k1]; unfold kc
        rw [q.frame _ _ (by omega)]
      · show v1.next < w5.next; omega
      · show kc w5.st g v1.next = _
        unfold kc
        have := gg.kids k.box.kind none (b3.trans (by rw [hv2]))
        have hcg : v4.cur = g := rfl
        rw [hcg] at this
        rw [this]; simp
      · show v1.next + 1 < w5.next; omega
      · show kc w5.st g (v1.next + 1) = _
        unfold kc
        rw [fr _ _ (by omega) (by omega)]
        show (v3.st g (v1.next + 1)).map _ = _
        rw [f3 _ _ (by omega) (fun e => by omega)]
        exact s2
      · show v1.next + 2 < w5.next; omega
      · show kc w5.st g (v1.next + 2) = _
        unfold kc
        rw [fr _ _ (by omega) (by omega)]
        exact z3
      · exact gg.reg _ (List.mem_append_right _ List.mem_cons_self)
      · exact showL_mono (by omega) (Nat.le_refl _) (fun _ _ _ _ => rfl) (fun _ h => h) _ _ _ (gs he)
    · have l1 : LogE w v4 [.connect c, .enter who g] := by
        refine ⟨?_, by simp [callsOf, hnth], by simp only [callsOf, List.filterMap_cons, List.filterMap_nil]; rfl⟩
        show (w.log ++ [.connect c]) ++ [.enter who g] = _
        simp
      have := l1.trans lg
      simpa [traceL, traceT, How.trace] using this.right (v := { w5 with cur := w.cur }) rfl rfl

theorem embed_ok {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) {g : Rd} (he : g.embed? = true) :
    CallOk w.cur g (embedCall w g a) ∧ ("parent", Arg.node (some p)) ∈ (embedCall w g a).args := by
  refine ⟨⟨p, a, ?_, .inl ⟨he, rfl, rfl, by simp [embedCall, h.parent]⟩⟩, by simp [embedCall, h.parent]⟩
  show a ∈ w.kids (w.parent a)
  rw [h.parent, h.kidsEq]; simp

theorem host_ok {w : World} {p a : Nat} {pre post : List Nat} (h : At w p a pre post) {g : Rd} (he : g.embed? = false)
    (hh : w.cur.host? = true) :
    CallOk w.cur g (hostCall w g a) ∧ ("parent", Arg.node (some p)) ∈ (hostCall w g a).args := by
  refine ⟨⟨p, a, ?_, .inr ⟨he, hh, rfl, rfl, by simp [hostCall, h.parent]⟩⟩, by simp [hostCall, h.parent]⟩
  show a ∈ w.kids (w.parent a)
  rw [h.parent, h.kidsEq]; simp

theorem place_embed_inv {r g : Rd} (h : place r g = .embed) : g ≠ r ∧ g.embed? = true := by
  unfold place at h
  split at h
  · cases h
  · split at h
    · exact ⟨by assumption, by assumption⟩
    · split at h <;> cases h

theorem place_host_inv {r g : Rd} (h : place r g = .host) : g ≠ r ∧ g.embed? = false ∧ r.host? = true := by
  unfold place at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i h1 h2 h3; exact ⟨h1, by simpa using h2, h3⟩
      · cases h

/-- Two runs, one after the other. -/
theorem seq_ok {P : Prog} {G1 G2 : Goal} {f1 f2 : Nat → World → Res} (h1 : Ok P G1 f1) (h2 : Ok P G2 f2)
    {a : Nat} {w : World} {p : Nat} {pre post : List Nat} (h : At w p a pre post)
    (hm : ∀ m, (Res.seq (f1 a w) (f2 a)).2 ≠ some (.model m)) :
    (∃ e ts L, (f1 a w).2 = some e ∧ Res.seq (f1 a w) (f2 a) = f1 a w ∧ Done P G1 w (f1 a w).1 p a pre post ts (some e) L) ∨
      ∃ ts us L M, Res.seq (f1 a w) (f2 a) = f2 a (f1 a w).1 ∧ Sem P w.cur G1 ts none ∧
        Sem P w.cur G2 us (f2 a (f1 a w).1).2 ∧
        Geo w (f2 a (f1 a w).1).1 p a pre post (ts ++ us) (f2 a (f1 a w).1).2 (L ++ M) ∧
        LogE w (f2 a (f1 a w).1).1 (traceL (ts ++ us)) := by
  unfold Res.seq at hm ⊢
  cases he : (f1 a w).2 with
  | some e =>
    rw [he] at hm
    simp only at hm ⊢
    obtain ⟨ts, L, d⟩ := h1 a w p pre post h (fun m hx => hm m (by exact hx))
    rw [he] at d
    exact .inl ⟨e, ts, L, rfl, trivial, d⟩
  | none =>
    rw [he] at hm
    simp only at hm ⊢
    obtain ⟨ts, L, d⟩ := h1 a w p pre post h (fun m hx => by rw [he] at hx; cases hx)
    rw [he] at d
    obtain ⟨us, M, d'⟩ := h2 a (f1 a w).1 p _ post (d.geo.grow.at h) hm
    have hs := d'.sem
    rw [d.geo.grow.cur] at hs
    refine .inr ⟨ts, us, L, M, trivial, d.sem, hs, d.geo.seq d'.geo h.hp, ?_⟩
    rw [traceL_append]
    exact d.log.trans d'.log

/-- **The machine implements the rules**: for every program, recursion bound, list of boundaries, goal, world
    and anchor, a run that does not end at a limit of the model does what `Done` says. -/
theorem run_ok (P : Prog) : ∀ (n : Nat) (hs : List H) (G : Goal), Ok P G (run P n hs G)
  | 0, hs, G => by intro a w p pre post _ hm; exact absurd rfl (hm _)
  | n + 1, hs, G => by
    have ih := run_ok P n
    intro a w p pre post h hm
    -- content before a new marker
    have site : ∀ (G' : Goal) (G : Goal), (∀ ts err, Sem P w.cur G' ts err → Sem P w.cur G (ts ++ fin err) err) →
        (∀ m, (run P n hs G' w.next (w.add cm a)).2 ≠ some (.model m)) →
        ∃ ts L, Done P G w (run P n hs G' w.next (w.add cm a)).1 p a pre post ts (run P n hs G' w.next (w.add cm a)).2 L := by
      intro G' G hG hm
      obtain ⟨ts, L, d⟩ := ih hs G' w.next (w.add cm a) p pre (a :: post) (add_at h cm) hm
      refine ⟨_, _, d.geo.site h, hG _ _ d.sem, ?_⟩
      rw [traceL_append, traceL_fin, List.append_nil]
      exact d.log.left rfl rfl
    cases G with
    | nodes env ts =>
      cases ts with
      | nil =>
        simp only [run] at hm ⊢
        exact ⟨[], [], geo_empty h.wf h.hp _ _ _, .nil _ _, .refl rfl rfl⟩
      | cons t ts =>
        simp only [run] at hm ⊢
        rcases seq_ok (ih hs (.node env t)) (ih hs (.nodes env ts)) h hm with ⟨e, us, L, e1, e2, d⟩ | ⟨us, vs, L, M, e2, s1, s2, d, l⟩
        · rw [e2, e1]
          exact ⟨us, L, d.geo, .stop _ _ _ _ _ _ d.sem, d.log⟩
        · rw [e2]
          exact ⟨_, _, d, .cons _ _ _ _ _ _ _ s1 s2, l⟩
    | reps env k ts =>
      cases k with
      | zero =>
        simp only [run] at hm ⊢
        exact ⟨[], [], geo_empty h.wf h.hp _ _ _, .reps0 _ _ _, .refl rfl rfl⟩
      | succ k =>
        simp only [run] at hm ⊢
        rcases seq_ok (ih hs (.frag env ts)) (ih hs (.reps env k ts)) h hm with ⟨e, us, L, e1, e2, d⟩ | ⟨us, vs, L, M, e2, s1, s2, d, l⟩
        · rw [e2, e1]
          exact ⟨us, L, d.geo, .repsStop _ _ _ _ _ _ d.sem, d.log⟩
        · rw [e2]
          exact ⟨_, _, d, .reps _ _ _ _ _ _ _ s1 s2, l⟩
    | frag env ts =>
      simp only [run] at hm ⊢
      by_cases hb : P.buf = true
      · simp only [hb, ite_true] at hm ⊢
        obtain ⟨a1, q1, n1, b1, z1⟩ := box_at h.wf .fragment cm
        have hd : ∀ us : List XT, Direct p [.blk us] := fun us => direct_none (by simp)
        have hl : ∀ us : List XT, traceL [.blk us] = traceL us := fun us => by simp [traceL, traceT]
        unfold Res.seq at hm ⊢
        cases he : (run P n hs (.nodes (scope env ts) ts) (w.next + 1) (((w.new .fragment).new cm).app w.next (w.next + 1))).2 with
        | some e =>
          simp only [he] at hm ⊢
          obtain ⟨us, L, d⟩ := ih hs _ _ _ _ _ _ a1 (fun m hx => hm m (by rw [he] at hx; exact hx))
          rw [he] at d
          exact ⟨[.blk us], [], ⟨(d.geo.grow.quiet q1 (Nat.le_refl _)).grow h.hp, hd _, by simp⟩, .frag _ _ _ _ _ d.sem,
            by rw [hl]; exact d.log.left rfl rfl⟩
        | none =>
          simp only [he] at hm ⊢
          obtain ⟨us, L, d⟩ := ih hs _ _ _ _ _ _ a1 (fun m hx => by rw [he] at hx; cases hx)
          rw [he] at d
          have q2 := d.geo.grow.quiet q1 (Nat.le_refl _)
          have hle := d.geo.grow.le
          have hz := d.geo.grow.frame w.cur (w.next + 1) (by omega) (fun e => by omega)
          have hf := d.geo.grow.kids .fragment none b1
          simp only [List.nil_append] at hf
          obtain ⟨kz, ksz, ez⟩ := a1.par
          have ez : (((w.new .fragment).new cm).app w.next (w.next + 1)).st w.cur (w.next + 1) = some ⟨kz, ksz, some w.next⟩ := ez
          have hk0 : ksz = [] := by
            unfold kc at z1
            rw [ez] at z1
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at z1
            exact z1.2
          subst hk0
          obtain ⟨le, gr, hkc⟩ := flush_grow h q2 (Nat.le_refl _) (Nat.le_succ _) (by omega) (by omega) (by omega) hf (hz.trans ez)
            (fun x hx => by
              obtain ⟨h1, h2, h3⟩ := d.geo.grow.new x hx
              exact ⟨by omega, h2, by omega, by omega, h3⟩) d.geo.grow.nodup
          refine ⟨[.blk us], L, ⟨gr, hd _, fun _ => showL_one.mpr ?_⟩, .frag _ _ _ _ _ d.sem, ?_⟩
          · simp only [showT]
            refine showL_mono (lo := (((w.new .fragment).new cm).app w.next (w.next + 1)).next) (by omega) (Nat.le_of_eq le.2.2.1.symm) (fun r n h1 h2 => hkc r n (Nat.le_trans (by omega) h1) (.inr (fun e => absurd h1 (by omega)))) (by rw [le.2.2.2]; exact fun _ h => h) _ _ _ (d.geo.shows rfl)
          · rw [hl]; exact (d.log.left (v := w) rfl rfl).right le.1 le.2.1
      · simp only [hb] at hm ⊢
        obtain ⟨us, L, d⟩ := ih hs _ _ _ _ _ _ h hm
        refine ⟨[.blk us], L, ⟨d.geo.grow, direct_none (by simp), fun he => showL_one.mpr ?_⟩, .frag _ _ _ _ _ d.sem, ?_⟩
        · simp only [showT]; exact d.geo.shows he
        · simp only [traceL, traceT, List.append_nil]; exact d.log
    | content who g env ts =>
      simp only [run] at hm ⊢
      cases hp : place w.cur g with
      | inPlace =>
        simp only [hp] at hm ⊢
        have hg := (place_inPlace_iff _ _).mp hp
        have h' : At { w with log := w.log ++ [.enter who g] } p a pre post := ⟨h.wf, h.par, h.kids, h.hp, h.ha, h.ne, h.hpre⟩
        obtain ⟨us, L, d⟩ := ih hs _ _ _ _ _ _ h' hm
        refine ⟨[.place who g .inPlace us], L, ⟨⟨d.geo.grow.le, d.geo.grow.wf, d.geo.grow.cur, d.geo.grow.frame, d.geo.grow.kids,
          d.geo.grow.new, d.geo.grow.nodup, d.geo.grow.reg⟩, ?_, fun he => showL_one.mpr ?_⟩, ?_, ?_⟩
        · intro who' g' how' kk' hmem c' hc'
          simp only [List.mem_singleton, XT.place.injEq] at hmem
          obtain ⟨_, _, rfl, _⟩ := hmem
          cases hc'
        · simp only [showT]; exact d.geo.shows he
        · have := d.sem
          have hc : ({ w with log := w.log ++ [.enter who g] } : World).cur = g := hg.symm
          rw [hc] at this
          rw [← hg]
          exact .inPlace _ _ _ _ _ _ this
        · have l1 : LogE w { w with log := w.log ++ [.enter who g] } [.enter who g] := ⟨rfl, rfl, rfl⟩
          simpa [traceL, traceT, How.trace] using l1.trans d.log
      | cannotCross =>
        simp only [hp] at hm ⊢
        obtain ⟨h1, h2, h3⟩ := (place_cannotCross_iff _ _).mp hp
        refine ⟨[.place who g .impossible []], [], ⟨(Quiet.refl h.wf).grow h.hp, ?_, by simp⟩, .impossible _ _ _ _ _ h1 h2 h3, ?_⟩
        · intro who' g' how' kk' hmem c' hc'
          simp only [List.mem_singleton, XT.place.injEq] at hmem
          obtain ⟨_, _, rfl, _⟩ := hmem
          cases hc'
        · simpa [traceL, traceT, How.trace] using LogE.refl (w := w) rfl rfl
      | embed =>
        simp only [hp] at hm ⊢
        obtain ⟨h1, h2⟩ := place_embed_inv hp
        obtain ⟨c1, c2⟩ := embed_ok h h2
        obtain ⟨_, _, L, _, d⟩ := cross_ok (who := who) (ih hs _) h h1 c1 c2 rfl hm
        exact ⟨_, L, d⟩
      | host =>
        simp only [hp] at hm ⊢
        obtain ⟨h1, h2, h3⟩ := place_host_inv hp
        obtain ⟨c1, c2⟩ := host_ok h h2 h3
        obtain ⟨_, _, L, _, d⟩ := cross_ok (who := who) (ih hs _) h h1 c1 c2 rfl hm
        exact ⟨_, L, d⟩
    | value tag v =>
      have lf : ∀ (e : Err), Sem P w.cur (.value tag v) [.err e] (some e) →
          ∃ ts L, Done P (.value tag v) w w p a pre post ts (some e) L := fun e s =>
        ⟨[.err e], [], leaf h.wf h.hp _ _ _ rfl (by simp) (by simp), s, by simp only [traceL, traceT, List.append_nil]; exact LogE.refl rfl rfl⟩
      cases v with
      | nul =>
        simp only [run] at hm ⊢
        split
        · exact lf _ (.nullCall _ _)
        · rename_i hx
          exact ⟨[], [], geo_empty h.wf h.hp _ _ _, .nullish _ _ (fun r e => hx r (by rw [e])), .refl rfl rfl⟩
      | snip d name rd vars body =>
        simp only [run] at hm ⊢
        obtain ⟨ts, L, dn⟩ := ih hs _ _ _ _ _ _ h hm
        exact ⟨ts, L, dn.geo, .snip _ _ _ _ _ _ _ _ _ dn.sem, dn.log⟩
      | fn =>
        simp only [run] at hm ⊢
        by_cases hf : foreign tag = true
        · simp only [hf, ite_true]
          exact lf _ (.mismatch _ _ _ hf (.inl rfl))
        · simp only [hf]
          exact ⟨[], [], geo_empty h.wf h.hp _ _ _, .fn _ _ (by simpa using hf), .refl rfl rfl⟩
      | other b =>
        simp only [run] at hm ⊢
        by_cases hf : foreign tag = true
        · simp only [hf, ite_true]
          exact lf _ (.mismatch _ _ _ hf (.inr (.inl ⟨b, rfl⟩)))
        · have hf : foreign tag = false := by simpa using hf
          cases b with
          | true => simp only [hf, Bool.false_eq_true, ite_false, ite_true]; exact lf _ (.noCall _ _ hf)
          | false =>
            simp only [hf, Bool.false_eq_true, ite_false]
            exact ⟨[], [], geo_empty h.wf h.hp _ _ _, .falsy _ _ hf, .refl rfl rfl⟩
      | raw t x =>
        simp only [run] at hm ⊢
        by_cases hf : foreign tag = true
        · simp only [hf, ite_true]
          exact lf _ (.mismatch _ _ _ hf (.inr (.inr ⟨t, x, rfl⟩)))
        · have hf : foreign tag = false := by simpa using hf
          simp only [hf, Bool.false_eq_true, ite_false]
          by_cases hd : w.cur = .dom
          · simp only [hd, ite_true]
            obtain ⟨_, q1, n1, b1, z1⟩ := box_at h.wf (.element t) (.text x)
            obtain ⟨gr, hk⟩ := before_grow h q1 (Nat.le_refl _) (by omega) b1
            refine ⟨[.elem w.next t [.text x]], [w.next], ⟨gr, direct_none (by simp), fun _ => showL_one.mpr ?_⟩, ?_, ?_⟩
            · have hp := h.hp
              have hn : ((((w.new (.element t)).new (.text x)).app w.next (w.next + 1)).before a w.next).next = w.next + 2 := n1
              have e1 := hk w.cur w.next (Nat.le_refl _)
              have e2 := hk w.cur (w.next + 1) (by omega)
              refine ⟨rfl, Nat.le_refl _, by omega, [w.next + 1], ?_, showL_one.mpr ⟨w.next + 1, rfl, by omega, by omega, ?_⟩⟩
              · rw [e1]; unfold kc; rw [b1]; rfl
              · rw [e2]; exact z1
            · rw [hd]; exact .raw _ _ _ _ hf
            · simp only [traceL, traceT, List.append_nil]; exact LogE.refl rfl rfl
          · simp only [hd, ite_false]
            exact lf _ (.rawCustom _ _ _ _ hf hd)
    | node env t =>
      cases t with
      | text s =>
        simp only [run] at hm ⊢
        exact ⟨[.text s], _, add_geo h _ (.inr ⟨s, rfl, rfl⟩), .text _ _ _, by simp only [traceL, traceT, List.append_nil]; exact LogE.refl rfl rfl⟩
      | elem name kids =>
        simp only [run] at hm ⊢
        obtain ⟨a1, q1, n1, b1, z1⟩ := box_at h.wf (.element name) cm
        have hl : ∀ us err, traceL [.elem w.next name (us ++ fin err)] = traceL us := fun us err => by
          simp [traceL, traceT, traceL_append, traceL_fin]
        unfold Res.seq at hm ⊢
        cases he : (run P n hs (.nodes (scope env kids) kids) (w.next + 1) (((w.new (.element name)).new cm).app w.next (w.next + 1))).2 with
        | some e =>
          simp only [he] at hm ⊢
          obtain ⟨us, L, d⟩ := ih hs _ _ _ _ _ _ a1 (fun m hx => hm m (by rw [he] at hx; exact hx))
          rw [he] at d
          exact ⟨_, [], ⟨(d.geo.grow.quiet q1 (Nat.le_refl _)).grow h.hp, direct_none (by simp), by simp⟩, .elem _ _ _ _ _ _ _ d.sem d.geo.direct,
            by rw [hl]; exact d.log.left rfl rfl⟩
        | none =>
          simp only [he] at hm ⊢
          obtain ⟨us, L, d⟩ := ih hs _ _ _ _ _ _ a1 (fun m hx => by rw [he] at hx; cases hx)
          rw [he] at d
          have q2 := d.geo.grow.quiet q1 (Nat.le_refl _)
          have hle := d.geo.grow.le
          have hz := d.geo.grow.frame w.cur (w.next + 1) (by omega) (fun e => by omega)
          have hf := d.geo.grow.kids (.element name []) none b1
          simp only [List.nil_append] at hf
          obtain ⟨gr, hk⟩ := before_grow h q2 (Nat.le_refl _) (by omega) hf
          have hp := h.hp
          refine ⟨_, [w.next], ⟨gr, direct_none (by simp), fun _ => showL_one.mpr ?_⟩, .elem _ _ _ _ _ _ _ d.sem d.geo.direct, ?_⟩
          · refine ⟨rfl, Nat.le_refl _, Nat.lt_of_lt_of_le (by omega) hle, L ++ [w.next + 1], ?_, showL_append ?_ (showL_one.mpr ?_)⟩
            · rw [hk _ _ (Nat.le_refl _)]; unfold kc; exact congrArg _ hf
            · exact showL_mono (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_eq n1.symm)) (Nat.le_refl _) (fun r n h1 h2 => hk r n (Nat.le_trans (by omega) h1)) (fun _ h => h) _ _ _ (d.geo.shows rfl)
            · refine ⟨_, rfl, by omega, Nat.lt_of_lt_of_le (by omega) hle, ?_⟩
              rw [hk _ _ (by omega)]
              refine Eq.trans ?_ z1; unfold kc; exact congrArg _ hz
          · rw [hl]; exact (d.log.left (v := w) rfl rfl).right rfl rfl
      | comp c props kids =>
        simp only [run] at hm ⊢
        cases hC : P.comp c with
        | none => simp only [hC] at hm; exact absurd rfl (hm _)
        | some C =>
          simp only [hC] at hm ⊢
          exact site _ _ (fun _ _ s => .comp _ _ _ _ _ C _ _ hC s) hm
      | snippet nm b =>
        simp only [run] at hm ⊢
        exact ⟨[], [], geo_empty h.wf h.hp _ _ _, .snippet _ _ _ _, .refl rfl rfl⟩
      | render e opt =>
        simp only [run] at hm ⊢
        exact site _ _ (fun _ _ s => .render _ _ _ _ _ _ s) hm
      | when_ id now kids =>
        cases now with
        | true =>
          simp only [run, ite_true] at hm ⊢
          exact site _ _ (fun _ _ s => .whenNow _ _ _ _ _ _ s) hm
        | false =>
          simp only [run, Bool.false_eq_true, ite_false] at hm ⊢
          have g := add_geo h cm (.inl ⟨rfl, rfl⟩)
          exact ⟨[.mark], _, ⟨⟨g.grow.le, g.grow.wf, g.grow.cur, g.grow.frame, g.grow.kids, g.grow.new, g.grow.nodup, g.grow.reg⟩, g.direct,
            g.shows⟩, .whenLater _ _ _ _, by simp only [traceL, traceT, List.append_nil]; exact LogE.refl rfl rfl⟩
      | each k kids =>
        simp only [run] at hm ⊢
        exact site _ _ (fun _ _ s => .each _ _ _ _ _ _ s) hm
      | key kids =>
        simp only [run] at hm ⊢
        exact site _ _ (fun _ _ s => .key _ _ _ _ _ s) hm
      | oops msg =>
        simp only [run] at hm ⊢
        exact ⟨[.err (.user msg)], [], leaf h.wf h.hp _ _ _ rfl (by simp) (by simp), .oops _ _ _, by simp only [traceL, traceT, List.append_nil]; exact LogE.refl rfl rfl⟩
      | boundary f on kids =>
        simp only [run] at hm ⊢
        have g1 := add_geo h cm (.inl ⟨rfl, rfl⟩)
        have a1 := g1.grow.at h
        have a2 := add_at a1 cm
        have hn1 : (w.add cm a).next = w.next + 1 := rfl
        rw [hn1] at a2
        -- a run between the two markers
        have wrap : ∀ {w' : World} {us : List XT} {err : Option Err} {L : List Nat},
            Geo ((w.add cm a).add cm a) w' p (w.next + 1) (pre ++ [w.next]) (a :: post) us err L →
            Geo w w' p a pre post (.mark :: us ++ fin err) err ([w.next] ++ (L ++ [w.next + 1])) := by
          intro w' us err L g
          have := g1.seq (Geo.site a1 g) h.hp
          rw [hn1] at this
          simpa using this
        cases he : (run P n (⟨w.cur, w.next, w.next + 1, eval env f, on⟩ :: hs) (.frag env kids) (w.next + 1) ((w.add cm a).add cm a)).2 with
        | none =>
          simp only [he] at hm ⊢
          obtain ⟨us, L, d⟩ := ih (⟨w.cur, w.next, w.next + 1, eval env f, on⟩ :: hs) _ _ _ _ _ _ a2 (fun m hx => by rw [he] at hx; cases hx)
          rw [he] at d
          refine ⟨_, _, wrap d.geo, .boundary _ _ _ _ _ _ d.sem, ?_⟩
          simp only [fin, List.cons_append, traceL, traceT, List.nil_append, traceL_append, List.append_nil]
          exact d.log.left rfl rfl
        | some e =>
          simp only [he] at hm ⊢
          by_cases hmod : e.isModel = true
          · simp only [hmod, ite_true] at hm
            cases e with
            | model m => exact absurd he (hm m)
            | _ => cases hmod
          · simp only [hmod, Bool.false_eq_true, ite_false] at hm ⊢
            obtain ⟨us, L, d⟩ := ih (⟨w.cur, w.next, w.next + 1, eval env f, on⟩ :: hs) _ _ _ _ _ _ a2
              (fun m hx => by rw [he] at hx; cases hx; exact hmod rfl)
            rw [he] at d
            generalize hr : (run P n (⟨w.cur, w.next, w.next + 1, eval env f, on⟩ :: hs) (.frag env kids) (w.next + 1) ((w.add cm a).add cm a)).1 = w3 at d hm ⊢
            obtain ⟨gc, lc⟩ := cut_geo (h := ⟨w.cur, w.next, w.next + 1, eval env f, on⟩) a2 d.geo.grow rfl
              (fun hx => Nat.lt_irrefl _ (h.hpre _ hx).1)
            cases hv : able on (eval env f) with
            | false =>
              rw [recover_not hv] at hm ⊢
              refine ⟨[.blk us], _, ⟨(wrap d.geo).grow, direct_none (by simp), by simp⟩, .rethrow _ _ _ _ _ _ _ d.sem hv, ?_⟩
              simpa [traceL, traceT] using d.log.left (v := w) rfl rfl
            | true =>
              rw [recover_able hv] at hm ⊢
              have a4 := gc.grow.at a2
              have tl := take_log w3 ⟨w.cur, w.next, w.next + 1, eval env f, on⟩ e
              have gc' : Geo ((w.add cm a).add cm a) (w3.take ⟨w.cur, w.next, w.next + 1, eval env f, on⟩ e) p (w.next + 1)
                  (pre ++ [w.next]) (a :: post) [] none [] :=
                ⟨⟨gc.grow.le, gc.grow.wf, gc.grow.cur, gc.grow.frame, gc.grow.kids, gc.grow.new, gc.grow.nodup, gc.grow.reg⟩,
                  gc.direct, fun _ => rfl⟩
              obtain ⟨vs, M, d'⟩ := ih hs _ _ _ _ _ _ (take_at a4 e) hm
              have gg := gc'.seq d'.geo a2.hp
              simp only [List.nil_append] at gg
              have gw := wrap gg
              have hsm := d'.sem
              rw [gc'.grow.cur] at hsm
              refine ⟨[.caught us e on (.mark :: vs ++ fin _)], _, ⟨gw.grow, direct_none (by simp), fun hx => showL_one.mpr ?_⟩,
                .caught _ _ _ _ _ _ _ _ _ d.sem hv hsm, ?_⟩
              · simp only [showT]; exact gw.shows hx
              · have := (((d.log.left (v := w) rfl rfl).trans lc).trans tl).trans d'.log
                simpa [traceL, traceT, traceL_append, traceL_fin] using this

end SvelteElements.Pkg22CustomRenderers06
