/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: the invariant of the machine of
  `Pkg18SsrHydration03.lean` (sec-hydratable-server, sec-serializehydratables).

  `Inv` relates the state to the two records that the machine only writes, the origins of the
  frames and the log: the render context that a call finds is the owner of its origin; the
  hydratable data of a render is what its own calls, in order, make from the empty table
  (`replay`); the content of a render is produced exactly when no piece of work awaited by it is
  left; and a result is `complete` for the calls made until then. `reach_inv`: every state that
  any interleaving reaches satisfies it.
-/
import SvelteSSR.Pkg18SsrHydration03

namespace SvelteSSR.Pkg18SsrHydration03

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

set_option linter.unusedSectionVars false

section
variable {W V S E : Type} [DecidableEq S] (Z : TSer V S) (dev : Bool)

/-! ## The calls of one render, replayed -/

/-- One call of `hydratable` with a current render, from the completion of its function
    (sec-hydratable-server). -/
def callD (d : HData V S) (c : Call V E) : Except (Err E) V × HData V S :=
  match d.table.find c.key with
  | some ent =>
    if dev then
      match c.fn with
      | .error e => (.error (.user (some e)), d)
      | .ok other => match Z.ser other with
        | none => (.error (.user none), d)
        | some _ => (.ok ent.value, { d with cmps := d.cmps ++ [(ent.value, other)] })
    else (.ok ent.value, d)
  | none =>
    match c.fn with
    | .error e => (.error (.user (some e)), d)
    | .ok v => match Z.ser v with
      | none => (.error (.user none), d)
      | some s => (.ok v, { d with table := d.table ++ [(c.key, ⟨v, s⟩)] })

/-- The calls of one render in order, from the empty table: the data and the outcomes. -/
def replay (cs : List (Call V E)) : HData V S × List (Except (Err E) V) :=
  cs.foldl (fun p c => ((callD Z dev p.1 c).2, p.2 ++ [(callD Z dev p.1 c).1])) ({}, [])

theorem replay_snoc (cs : List (Call V E)) (c : Call V E) :
    replay Z dev (cs ++ [c]) = ((callD Z dev (replay Z dev cs).1 c).2,
      (replay Z dev cs).2 ++ [(callD Z dev (replay Z dev cs).1 c).1]) := by
  simp [replay, List.foldl_append]

/-- With a current render, `hydratable` has the outcome and the data of `callD`. -/
theorem hydratable_some (d : HData V S) (key : String) (f : Fn W V E) (now : Nat) (h : Heap W) :
    (hydratable Z dev (some d) key f now h).1 = (callD Z dev d ⟨key, (f now h.1).1⟩).1 ∧
      (hydratable Z dev (some d) key f now h).2.1 = some (callD Z dev d ⟨key, (f now h.1).1⟩).2 := by
  unfold hydratable callD callFn
  generalize f now h.1 = r
  obtain ⟨c, w⟩ := r
  simp only
  cases d.table.find key with
  | some ent =>
    cases dev
    · simp
    · cases c with
      | error e => simp
      | ok v => simp only [ite_true]; cases Z.ser v <;> simp
  | none =>
    cases c with
    | error e => simp
    | ok v => simp only; cases Z.ser v <;> simp

theorem hydratable_none (key : String) (f : Fn W V E) (now : Nat) (h : Heap W) :
    hydratable Z dev none key f now h = (.error (.svelte "server_context_required"), none, h) := rfl

/-! ## The invariant -/

/-- What holds for a frame, running or waiting, when `n` renders were started: the store of its
    execution context is the owner of its origin, which is one of them, and only the content of
    that render awaits it. -/
structure FrameOK (n : Nat) (fr : Frame W V E) : Prop where
  als : fr.als = owner fr.path
  lt : ∀ r, fr.als = some r → r < n
  awaited : fr.awaitedBy = none ∨ fr.awaitedBy = fr.als

/-- The module variable `context` while these frames run: it is set exactly while the outermost
    frame is the synchronous part of RenderComponent. -/
def startsOK (ctx : Option RId) : List (Frame W V E) → Prop
  | [] => ctx = none
  | [fr] => ctx = if fr.kind = .start then fr.als else none
  | fr :: g :: fs => fr.kind ≠ .start ∧ startsOK ctx (g :: fs)

/-- The number of the pieces of work that the content of `r` awaits. -/
def awaiting (r : RId) (stack : List (Frame W V E)) (tasks : List (Wait × Frame W V E)) : Nat :=
  stack.countP (·.awaitedBy == some r) + tasks.countP (·.2.awaitedBy == some r)

/-- The invariant of the machine. -/
structure Inv (s : St W V S E) : Prop where
  same : ∀ fr ∈ s.stack, ∀ gr ∈ s.stack, fr.als = gr.als
  starts : startsOK s.ctx s.stack
  frames : ∀ fr ∈ s.stack, FrameOK s.renders.length fr
  tasks : ∀ t ∈ s.tasks, FrameOK s.renders.length t.2
  cur : ∀ e ∈ s.log, e.cur = owner e.path ∧ ∀ r, e.cur = some r → r < s.renders.length
  event : ∀ pre e post, s.log = pre ++ e :: post →
    (hydratable Z dev (e.cur.map fun r => (replay Z dev (callsOf r pre)).1) e.key e.f e.now e.before).1 = e.out ∧
    (hydratable Z dev (e.cur.map fun r => (replay Z dev (callsOf r pre)).1) e.key e.f e.now e.before).2.2 = e.after
  data : ∀ (r : RId) (x : Render V S E), s.renders[r]? = some x →
    x.data = (replay Z dev (callsOf r s.log)).1 ∧ outsOf r s.log = (replay Z dev (callsOf r s.log)).2
  live : ∀ (r : RId) (x : Render V S E), s.renders[r]? = some x →
    x.live = awaiting r s.stack s.tasks ∧ (x.live = 0 ↔ x.result.isSome = true)
  result : ∀ (r : RId) (x : Render V S E) (y : Result V S E), s.renders[r]? = some x → x.result = some y →
    y.contentAt ≤ s.now ∧ y.contentCalls ≤ y.calls ∧ y.calls ≤ s.log.length ∧
      y = complete Z y.contentAt y.contentCalls (replay Z dev (callsOf r (s.log.take y.contentCalls))).1.table
        y.calls y.err (replay Z dev (callsOf r (s.log.take y.calls))).1

theorem startsOK_ctx (ctx : Option RId) (a : Option RId) : ∀ (l : List (Frame W V E)), (∀ fr ∈ l, fr.als = a) →
    startsOK ctx l → ctx = none ∨ ctx = a
  | [], _, h => .inl h
  | [fr], ha, h => by
    simp only [startsOK] at h
    split at h
    · exact .inr (h.trans (ha fr (by simp)))
    · exact .inl h
  | fr :: g :: fs, ha, h => startsOK_ctx ctx a (g :: fs) (fun x hx => ha x (List.mem_cons_of_mem _ hx)) h.2

/-- **The render context that a call finds is the owner of its origin.** -/
theorem Inv.context {s : St W V S E} (h : Inv Z dev s) {fr : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) : getRenderContext s fr = owner fr.path := by
  have hf := (h.frames fr (by simp [hs])).als
  have := startsOK_ctx s.ctx fr.als s.stack (fun g hg => h.same g hg fr (by simp [hs])) h.starts
  rw [getRenderContext, ← hf]
  rcases this with h1 | h1 <;> rw [h1] <;> cases fr.als <;> rfl

theorem startsOK_tail {ctx : Option RId} {fr : Frame W V E} {fs : List (Frame W V E)}
    (h : startsOK ctx (fr :: fs)) : startsOK (leave fr.kind ctx) fs := by
  cases fs with
  | nil =>
    simp only [startsOK, leave] at h ⊢
    split <;> simp_all
  | cons g fs =>
    obtain ⟨h1, h2⟩ := h
    simpa [leave, h1] using h2

theorem startsOK_push {ctx : Option RId} {fr g : Frame W V E} {fs : List (Frame W V E)}
    (h : startsOK ctx (fr :: fs)) (hg : g.kind ≠ .start) : startsOK ctx (g :: fr :: fs) := ⟨hg, h⟩

theorem startsOK_code {ctx : Option RId} {fr fr' : Frame W V E} {fs : List (Frame W V E)}
    (h : startsOK ctx (fr :: fs)) (hk : fr'.kind = fr.kind) (ha : fr'.als = fr.als) :
    startsOK ctx (fr' :: fs) := by
  cases fs with
  | nil => simpa [startsOK, hk, ha] using h
  | cons g fs => exact ⟨by rw [hk]; exact h.1, h.2⟩

theorem release_length (now calls : Nat) (r : Option RId) (e : Option (Err E)) (rs : List (Render V S E)) :
    (release Z now calls r e rs).length = rs.length := by
  cases r <;> simp [release]

theorem retain_length (r : Option RId) (rs : List (Render V S E)) : (retain r rs).length = rs.length := by
  cases r <;> simp [retain]

/-- The code of the running frame does not matter for the invariant. -/
theorem Inv.code {s : St W V S E} (h : Inv Z dev s) {fr : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) (c : List (Stm W V E)) :
    Inv Z dev { s with stack := { fr with code := c } :: fs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [hs] at h1 h2 h3 h8
  refine ⟨?_, startsOK_code h2 rfl rfl, ?_, h4, h5, h6, h7, ?_, h9⟩
  · simpa using h1
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · have := h3 fr (by simp); exact ⟨this.als, this.lt, this.awaited⟩
    · exact h3 g (List.mem_cons_of_mem _ hg)
  · intro r x hx
    have := h8 r x hx
    simpa [awaiting, List.countP_cons] using this

/-- A frame that ends, normally or with an exception, keeps the invariant. -/
theorem Inv.leave {s : St W V S E} {fr : Frame W V E} {fs : List (Frame W V E)}
    (h : Inv Z dev { s with stack := fr :: fs }) (e : Option (Err E)) :
    Inv Z dev { s with ctx := leave fr.kind s.ctx, stack := fs,
                       renders := release Z s.now s.log.length fr.awaitedBy e s.renders } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  -- the entry of a render before the release
  have key : ∀ (r : RId) (x : Render V S E), (release Z s.now s.log.length fr.awaitedBy e s.renders)[r]? = some x →
      ∃ x0, s.renders[r]? = some x0 ∧ x.data = x0.data ∧
        ((fr.awaitedBy ≠ some r ∧ x = x0) ∨ (fr.awaitedBy = some r ∧ x.live = x0.live - 1 ∧
          x.result = if x0.live = 1 then
            some (complete Z s.now s.log.length x0.data.table s.log.length (x0.err.or e) x0.data) else x0.result)) := by
    intro r x hx
    cases ha : fr.awaitedBy with
    | none =>
      rw [ha] at hx
      exact ⟨x, hx, rfl, .inl ⟨by simp, rfl⟩⟩
    | some i =>
      rw [ha] at hx
      simp only [release, List.getElem?_modify] at hx
      cases h0 : s.renders[r]? with
      | none => rw [h0] at hx; simp at hx
      | some x0 =>
        rw [h0] at hx
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
        by_cases hi : i = r
        · subst hi
          simp only [ite_true] at hx
          subst hx
          exact ⟨x0, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
        · simp only [hi, ite_false] at hx
          subst hx
          exact ⟨x0, rfl, rfl, .inl ⟨by simpa using hi, rfl⟩⟩
  refine ⟨?_, startsOK_tail h2, ?_, ?_, ?_, h6, ?_, ?_, ?_⟩
  · intro a ha b hb
    exact h1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  · intro g hg
    simp only [release_length]
    exact h3 g (List.mem_cons_of_mem _ hg)
  · simpa only [release_length] using h4
  · simpa only [release_length] using h5
  · intro r x hx
    obtain ⟨x0, h0, hd, -⟩ := key r x hx
    rw [hd]; exact h7 r x0 h0
  · intro r x hx
    obtain ⟨x0, h0, -, hc⟩ := key r x hx
    have hl := h8 r x0 h0
    simp only [awaiting, List.countP_cons] at hl ⊢
    rcases hc with ⟨hn, rfl⟩ | ⟨hy, hlive, hres⟩
    · have : (fr.awaitedBy == some r) = false := by simpa using hn
      simpa [this] using hl
    · simp only [hy, BEq.rfl, ite_true] at hl
      refine ⟨by omega, ?_⟩
      rw [hres, hlive]
      by_cases h1' : x0.live = 1
      · simp [h1']
      · simp only [h1', ite_false]
        rw [← hl.2]; omega
  · intro r x y hx hy
    obtain ⟨x0, h0, hd, hc⟩ := key r x hx
    rcases hc with ⟨-, rfl⟩ | ⟨-, hlive, hres⟩
    · exact h9 r x y h0 hy
    · rw [hres] at hy
      split at hy
      · simp only [Option.some.injEq] at hy
        subst hy
        refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
        simp only [complete, List.take_length, (h7 r x0 h0).1]
      · exact h9 r x0 y h0 hy

/-- An exception keeps the invariant. -/
theorem Inv.raise (e : Err E) : ∀ (fs : List (Frame W V E)) (s : St W V S E),
    Inv Z dev { s with stack := fs } → Inv Z dev (raise Z e fs s)
  | [], s, h => h
  | fr :: fs, s, h => by
    have := h.leave Z dev (some e)
    unfold Pkg18SsrHydration03.raise
    simp only
    split
    · exact Inv.raise e fs _ this
    · exact this

theorem callsOf_snoc (r : RId) (log : List (Event W V E)) (e : Event W V E) :
    callsOf r (log ++ [e]) = callsOf r log ++
      (if e.cur = some r then [⟨e.key, (e.f e.now e.before.1).1⟩] else []) := by
  simp only [callsOf, List.filter_append, List.map_append]
  by_cases h : e.cur = some r <;> simp [h]

theorem outsOf_snoc (r : RId) (log : List (Event W V E)) (e : Event W V E) :
    outsOf r (log ++ [e]) = outsOf r log ++ (if e.cur = some r then [e.out] else []) := by
  simp only [outsOf, List.filter_append, List.map_append]
  by_cases h : e.cur = some r <;> simp [h]

theorem snoc_split {α : Type} {l pre post : List α} {a e : α} (h : l ++ [a] = pre ++ e :: post) :
    (pre = l ∧ e = a ∧ post = []) ∨ ∃ post', l = pre ++ e :: post' ∧ post = post' ++ [a] := by
  rcases List.eq_nil_or_concat post with rfl | ⟨p, b, rfl⟩
  · have := List.append_inj' h (by simp)
    exact .inl ⟨this.1.symm, by simpa using this.2.symm, rfl⟩
  · rw [List.concat_eq_append] at h ⊢
    have h' : l ++ [a] = (pre ++ e :: p) ++ [b] := by simpa using h
    have := List.append_inj' h' (by simp)
    have hb : a = b := by simpa using this.2
    exact .inr ⟨p, this.1, by rw [hb]⟩

/-- The state after a call of `hydratable` before its outcome is given to the program: the data
    of the current render, the heap and the log. -/
def called (s : St W V S E) (fr : Frame W V E) (key : String) (f : Fn W V E) : St W V S E :=
  let cur := getRenderContext s fr
  let r := hydratable Z dev ((cur.bind (s.renders[·]?)).map (·.data)) key f s.now s.heap
  { s with
    heap := r.2.2
    renders := match cur, r.2.1 with
      | some i, some d => s.renders.modify i fun x =>
          { x with data := d, result := x.result.map (extend Z s.now (s.log.length + 1) d) }
      | _, _ => s.renders
    log := s.log ++ [⟨fr.path, cur, key, f, s.now, s.heap, r.1, r.2.2⟩] }

theorem doCall_eq (s : St W V S E) (fr : Frame W V E) (fs : List (Frame W V E)) (rest : List (Stm W V E))
    (key : String) (f : Fn W V E) (caught : Bool) :
    doCall Z dev s fr fs rest key f caught =
      match (hydratable Z dev (((getRenderContext s fr).bind (s.renders[·]?)).map (·.data)) key f s.now s.heap).1,
        caught with
      | .error e, false => Pkg18SsrHydration03.raise Z e (fr :: fs) (called Z dev s fr key f)
      | _, _ => { called Z dev s fr key f with stack := { fr with code := rest } :: fs } := rfl

/-- The data of the current render of a call are the replay of its calls so far. -/
theorem Inv.curData {s : St W V S E} (h : Inv Z dev s) {fr : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) :
    ((getRenderContext s fr).bind (s.renders[·]?)).map (·.data) =
      (getRenderContext s fr).map fun r => (replay Z dev (callsOf r s.log)).1 := by
  have hc := h.context Z dev hs
  have hf := h.frames fr (by simp [hs])
  cases hg : getRenderContext s fr with
  | none => rfl
  | some r =>
    have hlt : r < s.renders.length := hf.lt r (by rw [hf.als, ← hc, hg])
    have hx : s.renders[r]? = some s.renders[r] := List.getElem?_eq_getElem hlt
    simp only [Option.bind_some, hx, Option.map_some, (h.data r _ hx).1]

/-- A call of `hydratable` keeps the invariant. -/
theorem Inv.called {s : St W V S E} (h : Inv Z dev s) {fr : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) (key : String) (f : Fn W V E) :
    Inv Z dev (called Z dev s fr key f) := by
  have hcd := h.curData Z dev hs
  have hc := h.context Z dev hs
  have hf := h.frames fr (by simp [hs])
  -- the renders after the call: the data of the current render are the replay of its calls
  have hlen : (Pkg18SsrHydration03.called Z dev s fr key f).renders.length = s.renders.length := by
    simp only [Pkg18SsrHydration03.called]
    split <;> simp
  have key' : ∀ (r : RId) (x : Render V S E), (Pkg18SsrHydration03.called Z dev s fr key f).renders[r]? = some x →
      ∃ x0, s.renders[r]? = some x0 ∧ x.live = x0.live ∧ x.result.isSome = x0.result.isSome ∧
        (getRenderContext s fr ≠ some r → x.data = x0.data ∧ x.result = x0.result) ∧
        (getRenderContext s fr = some r →
          x.data = (callD Z dev x0.data ⟨key, (f s.now s.heap.1).1⟩).2 ∧
          x.result = x0.result.map (extend Z s.now (s.log.length + 1) x.data)) := by
    intro r x hx
    simp only [Pkg18SsrHydration03.called] at hx
    cases hg : getRenderContext s fr with
    | none => rw [hg] at hx; exact ⟨x, hx, rfl, rfl, fun _ => ⟨rfl, rfl⟩, by simp⟩
    | some i =>
      rw [hg] at hx
      have hlt : i < s.renders.length := hf.lt i (by rw [hf.als, ← hc, hg])
      have hi : s.renders[i]? = some s.renders[i] := List.getElem?_eq_getElem hlt
      simp only [Option.bind_some, hi, Option.map_some, (hydratable_some Z dev _ key f s.now s.heap).2,
        List.getElem?_modify] at hx
      cases h0 : s.renders[r]? with
      | none => rw [h0] at hx; simp at hx
      | some x0 =>
        rw [h0] at hx
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
        by_cases hir : i = r
        · subst hir
          rw [hi] at h0; cases h0
          simp only [ite_true] at hx
          subst hx
          exact ⟨_, rfl, rfl, by simp, by simp, fun _ => ⟨rfl, rfl⟩⟩
        · simp only [hir, ite_false] at hx
          subst hx
          exact ⟨_, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, by simp [hir]⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact h3
  · rw [hlen]; exact h4
  · rw [hlen]
    intro e he
    simp only [Pkg18SsrHydration03.called, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h5 e he
    · exact ⟨hc, fun r hr => hf.lt r (by rw [hf.als, ← hc]; exact hr)⟩
  · intro pre e post hl
    simp only [Pkg18SsrHydration03.called] at hl
    rcases snoc_split hl with ⟨rfl, rfl, rfl⟩ | ⟨post', hl', rfl⟩
    · simp only [← hcd]; exact ⟨trivial, trivial⟩
    · exact h6 pre e post' hl'
  · intro r x hx
    obtain ⟨x0, h0, -, -, hn, hy⟩ := key' r x hx
    have hd := h7 r x0 h0
    simp only [Pkg18SsrHydration03.called, callsOf_snoc, outsOf_snoc]
    by_cases hg : getRenderContext s fr = some r
    · simp only [hg, ite_true, replay_snoc]
      rw [(hy hg).1, hd.1, hd.2]
      refine ⟨rfl, ?_⟩
      simp only [Option.bind_some, h0, Option.map_some, (hydratable_some Z dev _ key f s.now s.heap).1, hd.1]
    · simp only [hg, ite_false, List.append_nil]
      rw [(hn hg).1]; exact hd
  · intro r x hx
    obtain ⟨x0, h0, hl, hr, -⟩ := key' r x hx
    rw [hl, hr]; exact h8 r x0 h0
  · intro r x y hx hy
    obtain ⟨x0, h0, -, -, hn, hyy⟩ := key' r x hx
    -- a result that the call does not change
    have old : x0.result = some y → y.contentAt ≤ s.now ∧ y.contentCalls ≤ y.calls ∧
        y.calls ≤ (Pkg18SsrHydration03.called Z dev s fr key f).log.length ∧
        y = complete Z y.contentAt y.contentCalls (replay Z dev (callsOf r
          ((Pkg18SsrHydration03.called Z dev s fr key f).log.take y.contentCalls))).1.table y.calls y.err
          (replay Z dev (callsOf r ((Pkg18SsrHydration03.called Z dev s fr key f).log.take y.calls))).1 := by
      intro hy0
      obtain ⟨a, b, c, d⟩ := h9 r x0 y h0 hy0
      refine ⟨a, b, ?_, ?_⟩
      · simp only [Pkg18SsrHydration03.called, List.length_append]; omega
      · simp only [Pkg18SsrHydration03.called, List.take_append_of_le_length c,
          List.take_append_of_le_length (Nat.le_trans b c)]
        exact d
    by_cases hg : getRenderContext s fr = some r
    · obtain ⟨hdat, hres⟩ := hyy hg
      rw [hres, Option.map_eq_some_iff] at hy
      obtain ⟨y0, hy0, rfl⟩ := hy
      by_cases hlt : s.now < y0.at_
      · obtain ⟨a, b, c, d⟩ := h9 r x0 y0 h0 hy0
        simp only [extend, hlt, ite_true]
        have hfull : (Pkg18SsrHydration03.called Z dev s fr key f).log.length = s.log.length + 1 := by
          simp [Pkg18SsrHydration03.called]
        have hct : y0.contentTable = (replay Z dev (callsOf r (s.log.take y0.contentCalls))).1.table := by
          rw [d]; rfl
        have hx' : x.data = (replay Z dev (callsOf r (Pkg18SsrHydration03.called Z dev s fr key f).log)).1 := by
          rw [hdat, (h7 r x0 h0).1]
          simp only [Pkg18SsrHydration03.called, callsOf_snoc, hg, ite_true, replay_snoc]
        refine ⟨a, ?_, ?_, ?_⟩
        · show y0.contentCalls ≤ s.log.length + 1; omega
        · show s.log.length + 1 ≤ _; omega
        · show complete Z y0.contentAt y0.contentCalls y0.contentTable (s.log.length + 1) y0.err x.data =
            complete Z y0.contentAt y0.contentCalls (replay Z dev (callsOf r
              ((Pkg18SsrHydration03.called Z dev s fr key f).log.take y0.contentCalls))).1.table (s.log.length + 1)
              y0.err (replay Z dev (callsOf r ((Pkg18SsrHydration03.called Z dev s fr key f).log.take
                (s.log.length + 1)))).1
          rw [← hfull, List.take_length, ← hx', hct]
          simp only [Pkg18SsrHydration03.called, List.take_append_of_le_length (Nat.le_trans b c)]
      · have he : extend Z s.now (s.log.length + 1) x.data y0 = y0 := by simp [extend, hlt]
        rw [he]
        rw [he] at old
        exact old hy0
    · rw [(hn hg).2] at hy
      exact old hy

theorem countP_eraseIdx {α : Type} (p : α → Bool) : ∀ (l : List α) (n : Nat) (a : α), l[n]? = some a →
    l.countP p = (l.eraseIdx n).countP p + (if p a then 1 else 0)
  | [], n, a, h => by simp at h
  | b :: l, 0, a, h => by simp at h; subst h; simp [List.countP_cons]
  | b :: l, n + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.eraseIdx_cons_succ, List.countP_cons, countP_eraseIdx p l n a h]
    omega

/-- A frame that suspends keeps the invariant. -/
theorem Inv.suspend {s : St W V S E} (h : Inv Z dev s) {fr : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) (w : Wait) (rest : List (Stm W V E)) :
    Inv Z dev { s with ctx := Pkg18SsrHydration03.leave fr.kind s.ctx, stack := fs,
                       tasks := s.tasks ++ [(w, { fr with code := rest, kind := .task, path := .cont :: fr.path })] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [hs] at h1 h2 h3 h8
  refine ⟨?_, startsOK_tail h2, ?_, ?_, h5, h6, h7, ?_, h9⟩
  · exact fun a ha b hb => h1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  · exact fun g hg => h3 g (List.mem_cons_of_mem _ hg)
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h4 t ht
    · simp at ht; subst ht
      have := h3 fr (by simp)
      exact ⟨this.als, this.lt, this.awaited⟩
  · intro r x hx
    have := h8 r x hx
    simp only [awaiting, List.countP_cons, List.countP_append, List.countP_nil] at this ⊢
    exact ⟨by omega, this.2⟩

/-- A new running frame that no render awaits keeps the invariant. -/
theorem Inv.push {s : St W V S E} (h : Inv Z dev s) {fr g : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) (hk : g.kind ≠ .start) (ha : g.als = fr.als) (hw : g.awaitedBy = none)
    (hp : owner g.path = owner fr.path) : Inv Z dev { s with stack := g :: fr :: fs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [hs] at h1 h2 h3 h8
  have hf := h3 fr (by simp)
  refine ⟨?_, startsOK_push h2 hk, ?_, h4, h5, h6, h7, ?_, h9⟩
  · have : ∀ a ∈ g :: fr :: fs, a.als = fr.als := by
      intro a ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact ha
      · exact h1 a ha' fr (by simp)
    exact fun a ha b hb => (this a ha).trans (this b hb).symm
  · intro a ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨by rw [ha, hp]; exact hf.als, by rw [ha]; exact hf.lt, .inl hw⟩
    · exact h3 a ha'
  · intro r x hx
    have := h8 r x hx
    simpa [awaiting, List.countP_cons, hw] using this

/-- A child instance keeps the invariant. -/
theorem Inv.child {s : St W V S E} (h : Inv Z dev s) {fr : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) (b : List (Stm W V E)) :
    Inv Z dev { s with stack := ⟨b, .inner, fr.als, fr.awaitedBy, fr.sync, .comp :: fr.path⟩ :: fr :: fs,
                       renders := retain fr.awaitedBy s.renders } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [hs] at h1 h2 h3 h8
  have hf := h3 fr (by simp)
  have key : ∀ (r : RId) (x : Render V S E), (retain fr.awaitedBy s.renders)[r]? = some x →
      ∃ x0, s.renders[r]? = some x0 ∧ x.data = x0.data ∧ x.result = x0.result ∧
        x.live = x0.live + (if fr.awaitedBy = some r then 1 else 0) := by
    intro r x hx
    cases ha : fr.awaitedBy with
    | none => rw [ha] at hx; exact ⟨x, hx, rfl, rfl, by simp⟩
    | some i =>
      rw [ha] at hx
      simp only [retain, List.getElem?_modify] at hx
      cases h0 : s.renders[r]? with
      | none => rw [h0] at hx; simp at hx
      | some x0 =>
        rw [h0] at hx
        simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
        subst hx
        refine ⟨x0, rfl, ?_, ?_, ?_⟩ <;> by_cases hi : i = r <;> simp [hi]
  refine ⟨?_, startsOK_push h2 (by simp), ?_, ?_, ?_, h6, ?_, ?_, ?_⟩
  · have : ∀ a ∈ (⟨b, .inner, fr.als, fr.awaitedBy, fr.sync, .comp :: fr.path⟩ : Frame W V E) :: fr :: fs,
        a.als = fr.als := by
      intro a ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · rfl
      · exact h1 a ha' fr (by simp)
    exact fun a ha b hb => (this a ha).trans (this b hb).symm
  · simp only [retain_length]
    intro a ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨hf.als, hf.lt, hf.awaited⟩
    · exact h3 a ha'
  · simpa only [retain_length] using h4
  · simpa only [retain_length] using h5
  · intro r x hx
    obtain ⟨x0, h0, hd, -⟩ := key r x hx
    rw [hd]; exact h7 r x0 h0
  · intro r x hx
    obtain ⟨x0, h0, -, hr, hl⟩ := key r x hx
    have h8' := h8 r x0 h0
    simp only [awaiting, List.countP_cons] at h8' ⊢
    rw [hl, hr]
    by_cases ha : fr.awaitedBy = some r
    · simp only [ha, BEq.rfl, ite_true] at h8' ⊢
      refine ⟨by omega, ?_⟩
      rw [← h8'.2]; omega
    · have : (fr.awaitedBy == some r) = false := by simpa using ha
      simpa [ha, this] using h8'
  · intro r x y hx hy
    obtain ⟨x0, h0, -, hr, -⟩ := key r x hx
    rw [hr] at hy
    exact h9 r x0 y h0 hy

/-- A reaction keeps the invariant. -/
theorem Inv.queue {s : St W V S E} (h : Inv Z dev s) {fr g : Frame W V E} {fs : List (Frame W V E)}
    (hs : s.stack = fr :: fs) (w : Wait) (ha : g.als = fr.als) (hw : g.awaitedBy = none)
    (hp : owner g.path = owner fr.path) : Inv Z dev { s with tasks := s.tasks ++ [(w, g)] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hf := h3 fr (by simp [hs])
  refine ⟨h1, h2, h3, ?_, h5, h6, h7, ?_, h9⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h4 t ht
    · simp at ht; subst ht
      exact ⟨by rw [ha, hp]; exact hf.als, by rw [ha]; exact hf.lt, .inl hw⟩
  · intro r x hx
    have := h8 r x hx
    simpa [awaiting, List.countP_append, hw] using this

theorem FrameOK.mono {n m : Nat} {fr : Frame W V E} (h : FrameOK n fr) (hnm : n ≤ m) : FrameOK m fr :=
  ⟨h.als, fun r hr => Nat.lt_of_lt_of_le (h.lt r hr) hnm, h.awaited⟩

theorem countP_none {fs : List (Frame W V E)} {n : Nat} (h : ∀ fr ∈ fs, FrameOK n fr) :
    fs.countP (·.awaitedBy == some n) = 0 := by
  rw [List.countP_eq_zero]
  intro fr hfr hb
  have hw : fr.awaitedBy = some n := by simpa using hb
  have := h fr hfr
  rcases this.awaited with h1 | h1
  · rw [h1] at hw; cases hw
  · exact Nat.lt_irrefl n (this.lt n (h1 ▸ hw))

/-- The start of an asynchronous render keeps the invariant. -/
theorem Inv.newRender {s : St W V S E} (h : Inv Z dev s) (path : List Origin) (b : List (Stm W V E)) :
    Inv Z dev { s with renders := s.renders ++ [{}],
                       tasks := s.tasks ++ [(.time s.now, ⟨b, .start, some s.renders.length, some s.renders.length, false,
        .render s.renders.length :: path⟩)] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have key : ∀ (r : Nat) (x : Render V S E), (s.renders ++ [({} : Render V S E)])[r]? = some x →
      s.renders[r]? = some x ∧ r < s.renders.length ∨ r = s.renders.length ∧ x = {} := by
    intro r x hx
    by_cases hr : r < s.renders.length
    · rw [List.getElem?_append_left hr] at hx; exact .inl ⟨hx, hr⟩
    · rw [List.getElem?_append_right (by omega)] at hx
      have : r - s.renders.length = 0 := by
        rcases Nat.eq_zero_or_pos (r - s.renders.length) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
      rw [this] at hx; simp at hx
      exact .inr ⟨by omega, hx.symm⟩
  have hlog : ∀ e ∈ s.log, e.cur ≠ some s.renders.length := fun e he hc =>
    Nat.lt_irrefl _ ((h5 e he).2 _ hc)
  have hnil : s.log.filter (·.cur == some s.renders.length) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; simpa using hlog e he
  refine ⟨h1, h2, ?_, ?_, ?_, h6, ?_, ?_, ?_⟩
  · exact fun fr hfr => (h3 fr hfr).mono (by simp)
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact (h4 t ht).mono (by simp)
    · simp at ht; subst ht
      exact ⟨rfl, fun r hr => by simp at hr; simp [← hr], .inr rfl⟩
  · exact fun e he => ⟨(h5 e he).1, fun r hr => Nat.lt_of_lt_of_le ((h5 e he).2 r hr) (by simp)⟩
  · intro r x hx
    rcases key r x hx with ⟨h0, -⟩ | ⟨rfl, rfl⟩
    · exact h7 r x h0
    · simp [callsOf, outsOf, hnil, replay]
  · intro r x hx
    rcases key r x hx with ⟨h0, hlt⟩ | ⟨rfl, rfl⟩
    · have := h8 r x h0
      have hne : (some s.renders.length == some r) = false := by
        simpa using Nat.ne_of_gt hlt
      simpa [awaiting, List.countP_append, hne] using this
    · have h10 := countP_none h3
      have h11 : s.tasks.countP (fun t => t.2.awaitedBy == some s.renders.length) = 0 := by
        have := countP_none (fs := s.tasks.map (·.2)) (n := s.renders.length) (by
          intro fr hfr
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hfr
          exact h4 t ht)
        rwa [List.countP_map] at this
      simp [awaiting, List.countP_append, h10, h11]
  · intro r x y hx hy
    rcases key r x hx with ⟨h0, -⟩ | ⟨rfl, rfl⟩
    · exact h9 r x y h0 hy
    · simp at hy

theorem raise_stack (e : Err E) (fs gs : List (Frame W V E)) (s : St W V S E) :
    Pkg18SsrHydration03.raise Z e fs { s with stack := gs } = Pkg18SsrHydration03.raise Z e fs s := by
  cases fs <;> rfl

/-- **Every step keeps the invariant.** -/
theorem Inv.step {s : St W V S E} (h : Inv Z dev s) (n : Nat) : Inv Z dev (step Z dev n s) := by
  unfold Pkg18SsrHydration03.step
  split
  · rename_i hs
    split
    · exact h
    · rename_i w fr ht
      split
      · exact h
      · rename_i t _
        have hmem : (w, fr) ∈ s.tasks := List.mem_of_getElem? ht
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
        rw [hs] at h2 h8
        have h2' : s.ctx = none := h2
        refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, ?_, ?_⟩
        · intro a ha b hb; simp at ha hb; rw [ha, hb]
        · simp only [startsOK]; rw [h2']
        · intro a ha; simp at ha; subst ha; exact h4 _ hmem
        · exact fun t ht => h4 t (List.mem_of_mem_eraseIdx ht)
        · intro r x hx
          have := h8 r x hx
          rw [awaiting, countP_eraseIdx _ _ _ _ ht] at this
          simp only [awaiting, List.countP_cons, List.countP_nil] at this ⊢
          exact ⟨by omega, this.2⟩
        · intro r x y hx hy
          obtain ⟨a, b⟩ := h9 r x y hx hy
          exact ⟨Nat.le_trans a (Nat.le_max_left _ _), b⟩
  · rename_i fr fs hs
    have hself : ({ s with stack := fr :: fs } : St W V S E) = s := by rw [← hs]
    have hstack : Inv Z dev { s with stack := fr :: fs } := by rw [hself]; exact h
    split
    · exact hstack.leave Z dev none
    · rename_i c rest hcode
      have hcd := h.code Z dev hs rest
      cases c with
      | call key f caught =>
        simp only [exec, doCall_eq]
        have hc := h.called Z dev hs key f
        have hc' : (Pkg18SsrHydration03.called Z dev s fr key f).stack = fr :: fs := hs
        split
        · refine Inv.raise Z dev _ _ _ ?_
          have : ({ Pkg18SsrHydration03.called Z dev s fr key f with stack := fr :: fs } : St W V S E) =
            Pkg18SsrHydration03.called Z dev s fr key f := by rw [← hc']
          rw [this]; exact hc
        · exact hc.code Z dev hc' rest
      | await d =>
        simp only [exec]
        split
        · exact Inv.raise Z dev _ _ _ hstack
        · exact h.suspend Z dev hs _ rest
      | join r =>
        simp only [exec]
        split
        · exact Inv.raise Z dev _ _ _ hstack
        · exact h.suspend Z dev hs _ rest
      | comp b => exact hcd.child Z dev rfl b
      | fork b => exact hcd.push Z dev rfl (by simp) rfl rfl rfl
      | react d b => exact hcd.queue Z dev rfl _ rfl rfl rfl
      | render b => exact hcd.newRender Z dev _ b
      | syncRender b => exact hcd.push Z dev rfl (by simp) rfl rfl rfl
      | define g b =>
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcd
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      | invoke g =>
        simp only [exec]
        split
        · exact hcd.push Z dev rfl (by simp) rfl rfl rfl
        · exact Inv.raise Z dev _ _ _ hstack
      | throw e => exact Inv.raise Z dev _ _ _ hstack

theorem init_inv (prog : List (Stm W V E)) (w : W) : Inv Z dev (init (S := S) prog w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init, startsOK]
  exact ⟨rfl, by simp, .inl rfl⟩

/-- **Every state of every interleaving of a program satisfies the invariant.** -/
theorem reach_inv (prog : List (Stm W V E)) (w : W) (s : St W V S E)
    (h : Reach Z dev (init prog w) s) : Inv Z dev s := by
  induction h with
  | refl => exact init_inv Z dev prog w
  | step n _ ih => exact ih.step Z dev n

end

end SvelteSSR.Pkg18SsrHydration03
