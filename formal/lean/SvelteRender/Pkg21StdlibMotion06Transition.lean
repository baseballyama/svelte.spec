/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: TransitionIn and TransitionOut for a directive
  during a flush.
-/
import SvelteRender.Pkg21StdlibMotion06Request

namespace SvelteRender
namespace Pkg21StdlibMotion06

open SvelteStdlib.Pkg21StdlibMotion01 (Dbl)
open Pkg21StdlibMotion03 (Val World Js transition config_shape)
open Pkg21StdlibMotion05 (keyOf normKey at_put Obj)

variable {C : Ctx}

theorem LibFn.mem_six (f : LibFn) : f.name ∈ Pkg21StdlibMotion03.six := by cases f <;> simp [LibFn.name, Pkg21StdlibMotion03.six]

/-- A function of the module returns a configuration. (lib.transition.config) -/
theorem lib_some (J : Js) (W : World) (f : LibFn) (n : Nat) (o : Obj) : ∃ c, transition J W f.name n (.obj o.get) = some c := by
  obtain ⟨c, h, _⟩ := config_shape J W f.name f.mem_six n (.obj o.get) (by simp)
  exact ⟨c, h⟩

/-- The configuration that a run has at its request. (sec-runtransition, step 2) -/
def Got.cf? : Got → Option Cf
  | .now cf => some cf
  | .later _ _ => none

/-- The run of a request. (sec-runtransition, step 1) -/
def newRun (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) : Run :=
  { node, src, intro, got := g, called, cf := g.cf?, cp, req := S.now, phase := .task, frames := [], active := true, aborted := none }

/-- The state in which a run has been appended and not been launched. -/
def appended (S : St) (x : Run) : St :=
  { S with runs := S.runs ++ [x], tasks := match x.got with | .now _ => S.tasks | .later _ _ => S.tasks ++ [.deferred S.runs.length] }

theorem runTransition_eq (S : St) (node : Nat) (src : Src) (intro : Bool) (g : Got) (called : Bool) (cp : Option Nat) :
    runTransition C S node src intro g called cp = match g with
      | .now cf => launch C (appended S (newRun S node src intro g called cp)) S.runs.length cf cp
      | .later _ _ => appended S (newRun S node src intro g called cp) := by
  cases g <;> rfl

theorem Core.append {S : St} (h : Core C S) (x : Run) (ok : RunOk C S S.runs.length x) :
    Core C { S with runs := S.runs ++ [x] } ∧ Le S { S with runs := S.runs ++ [x] } := by
  have l : Le S { S with runs := S.runs ++ [x] } := ⟨Rat.le_refl, Nat.le_refl _, fun r y e => ⟨y, by
    show (S.runs ++ [x])[r]? = _
    rw [List.getElem?_append_left (run_lt e)]; exact e, .refl y⟩, fun _ _ h => .inl h⟩
  refine ⟨⟨h.bi.same ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun r y e => ?_, fun b i hi => (h.items b i hi).mono C l, h.shown, h.out⟩, l⟩
  by_cases hr : r < S.runs.length
  · have e : (S.runs ++ [x])[r]? = some y := e
    rw [List.getElem?_append_left hr] at e
    exact (h.runs r y e).mono C l
  · have e : (S.runs ++ [x])[r]? = some y := e
    have := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : r = S.runs.length := by simp at this; omega
    rw [List.getElem?_concat_length] at e
    obtain rfl := Option.some.inj e
    exact ok.mono C l

/-- What the function of a directive returns, and what the call does to the maps. (sec-gettransitionconfiguration) -/
theorem callDir_eq (S : St) (node : Nat) (d : Dir) (k : Nat) (hs : ∃ b, node ∈ (S.blocks b).dom) : ∃ mp g, callDir C S node d k = ({ S with maps := mp }, g) ∧
    GotOk C d k node g S.now ∧ ((mp = S.maps ∧ ∃ cf, g = .now cf) ∨ ∃ i w, d.fn = .cross i w ∧ g = .later i (clos w node (d.par k)) ∧
      mp = fun i' => if i' = i then (S.maps i).put w (keyOf C.H (d.par k)) (some node) else S.maps i') := by
  unfold callDir GotOk
  cases hf : d.fn with
  | lib f =>
    obtain ⟨c, hc⟩ := lib_some C.J (C.world S) f node (C.H (d.par k))
    have hc : transition C.J (C.world S) f.name node (C.arg (d.par k)) = some c := hc
    dsimp only
    rw [hc]
    exact ⟨S.maps, _, rfl, ⟨S, c, ⟨Rat.le_refl, hs⟩, hc, rfl⟩, .inl ⟨rfl, _, rfl⟩⟩
  | cross i w =>
    dsimp only
    rw [callT_eq]
    exact ⟨_, _, rfl, rfl, .inr ⟨i, w, rfl, rfl, rfl⟩⟩

theorem modify_append {α : Type} (l : List α) (x : α) (a : Nat) (f : α → α) (h : a < l.length) : (l ++ [x]).modify a f = l.modify a f ++ [x] := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_modify, List.getElem?_append, List.getElem?_append, List.length_modify, List.getElem?_modify]
  by_cases hn : n < l.length
  · simp [hn]
  · have : ¬ a = n := by omega
    simp [hn, this]

theorem abort_soft (w : Why) (y : Run) : Soft y (y.abort w) := by
  unfold Run.abort
  cases ha : y.aborted with
  | some w => exact .refl y
  | none => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ e => e, fun w e => by rw [ha] at e; cases e⟩, rfl, rfl, fun e => by cases e⟩

/-- The runs after an AbortRun. (sec-abortrun) -/
theorem abortOpt_old {S : St} {w : Why} {o : Option Nat} {r : Nat} {y : Run} (hy : (abortOpt S w o).runs[r]? = some y) :
    ∃ z, S.runs[r]? = some z ∧ (y = z ∨ (o = some r ∧ Soft z y)) := by
  cases o with
  | none => exact ⟨y, hy, .inl rfl⟩
  | some a =>
    replace hy : (S.onRun a (Run.abort w)).runs[r]? = some y := hy
    rw [onRun_get] at hy
    split at hy
    · next e =>
      subst e
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨z, hz, .inr ⟨rfl, abort_soft w z⟩⟩
    · exact ⟨y, hy, .inl rfl⟩

/-- The item and the directive of a request. The outro is requested for an item that waits for it. -/
def ReqOk (C : Ctx) (I0 : Nat → Nat → Item) (S : St) (q : Req) (d : Dir) : Prop :=
  (C.dirs q.blk)[q.j]? = some d ∧ if q.intro then ∃ n, (q.key, n) ∈ S.shownIds q.blk
    else d.isOut = true ∧ (∃ n, (q.key, n) ∈ S.outIds q.blk) ∧ ∃ g l, (I0 q.blk q.key).out = some (g, l) ∧ q.j ∈ l

/-- TransitionIn or TransitionOut during the update. (sec-transitionin, sec-transitionout) -/
theorem Mid.request {M : Nat} {I0 : Nat → Nat → Item} {D : List Req} {S : St} (h : Mid C M I0 D [] none S) {q : Req} {d : Dir}
    (hq : ¬ Asked D q.blk q.key q.j) (hr : ReqOk C I0 S q d) (he : Ent C S) :
    let S' := request C S q
    Mid C M I0 (q :: D) [] none S' ∧ Le S S' ∧ SameSkel S S' ∧ S'.now = S.now ∧ S'.groups = S.groups ∧ Ent C S' ∧
      (∀ b, b ≠ q.blk → S'.blocks b = S.blocks b) ∧ (∀ t ∈ S.tasks, t ∈ S'.tasks) ∧
      ∀ b mv, Task.apply b mv ∈ S'.tasks → Task.apply b mv ∈ S.tasks := by
  intro S'
  obtain ⟨hd, hr⟩ := hr
  -- the item
  obtain ⟨it, hit, hmem, hkey, hside⟩ : ∃ it, (if q.intro then (S.blocks q.blk).find q.key else (S.blocks q.blk).findOut q.key) = some it ∧
      it ∈ (S.blocks q.blk).items ∧ it.key = q.key ∧ if q.intro then it ∈ (S.blocks q.blk).shown else it ∈ (S.blocks q.blk).leaving := by
    cases hi : q.intro with
    | true =>
      rw [hi] at hr
      obtain ⟨n, hn⟩ := hr
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hn
      have e : i.key = q.key := congrArg Prod.fst e
      exact ⟨i, by rw [← e]; exact h.core.bi.find hi, mem_items.2 (.inl hi), e, hi⟩
    | false =>
      rw [hi] at hr
      obtain ⟨_, ⟨n, hn⟩, _⟩ := hr
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hn
      have e : i.key = q.key := congrArg Prod.fst e
      exact ⟨i, by rw [← e]; exact h.core.bi.findOut hi, mem_items.2 (.inr hi), e, hi⟩
  have iok := h.core.items q.blk it hmem
  have notM : ∀ r, ((it.mans q.j).introRun = some r ∨ (it.mans q.j).outroRun = some r) → r < M := fun r e => Nat.lt_of_not_le fun hM =>
    hq (hkey ▸ h.refs q.blk it hmem q.j r e hM)
  have hS' : S' = if q.intro && !d.isIn then abortOpt S .resumed (it.mans q.j).outroRun else
      let S1 := if q.intro && !d.isOut then abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S
      let g := match (it.mans q.j).got with | some g => (S1, g) | none => callDir C S1 it.node d q.key
      runTransition C (g.1.onItem q.blk q.key it.node fun i => i.onMan q.j fun m =>
        if q.intro then { m with got := some g.2, introRun := some S.runs.length } else { m with got := some g.2, outroRun := some S.runs.length })
        it.node (.dir q.blk q.key q.j) q.intro g.2 (it.mans q.j).got.isNone (if q.intro then (it.mans q.j).outroRun else (it.mans q.j).introRun) := by
    show Pkg21StdlibMotion06.request C S q = _
    unfold Pkg21StdlibMotion06.request
    dsimp only
    rw [hit, hd]
    rfl
  have subD : ∀ x ∈ D, x ∈ q :: D := fun x hx => List.mem_cons_of_mem _ hx
  by_cases hcase : (q.intro && !d.isIn) = true
  · -- the item is selected again and the directive has no intro
    rw [hcase, ite_eq_left rfl] at hS'
    have hin : q.intro = true ∧ d.isIn = false := by simpa using hcase
    obtain ⟨c, l⟩ := h.core.abortOpt C .resumed (it.mans q.j).outroRun fun r x ho hx _ => by
      obtain ⟨y, hy, e1, e2, e3⟩ := iok.outroRun q.j r ho
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      exact ⟨e3, _, _, _, d, e1, hd, hin.2⟩
    rw [← hS'] at c l
    have hrest : S'.tasks = S.tasks ∧ S'.maps = S.maps ∧ S'.blocks = S.blocks ∧ S'.next = S.next ∧ S'.now = S.now ∧ S'.groups = S.groups ∧
        S'.runs.length = S.runs.length := by
      rw [hS']; cases (it.mans q.j).outroRun <;> simp [Pkg21StdlibMotion06.abortOpt, St.onRun]
    obtain ⟨ht, hm, hb, hx, hn, hg, hl⟩ := hrest
    have sk : SameSkel S S' := ⟨hx, fun b => by simp only [St.shownIds, hb], fun b => by simp only [St.outIds, hb], fun b => by rw [hb]⟩
    refine ⟨h.step c l hn none [] (by rw [ht, List.append_nil]) (by rw [hl]; rfl) (fun r y hr hy => ?_) (List.getElem?_eq_none (by omega)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ e => by cases e) subD (fun _ _ _ _ e => by cases e) (fun q' hq' hD d' hd' hi => ?_) sk.shown
      (fun b i hi => ⟨i, by rw [← hb]; exact hi, rfl, rfl, fun _ => .inl rfl⟩) (fun b i hi => ⟨i, by rw [hb]; exact hi, rfl, rfl⟩), l, sk, hn, hg, ?_, fun b _ => by rw [hb], fun t h => by rw [ht]; exact h, fun b mv h => by rw [ht] at h; exact h⟩
    · rw [hS'] at hy
      obtain ⟨z, hz, e⟩ := abortOpt_old hy
      exact ⟨z, hz, e.imp id fun e => ⟨.inl (notM _ (.inr e.1)), e.2⟩⟩
    · obtain rfl : q' = q := by
        rcases List.mem_cons.1 hq' with e | e
        · exact e
        · exact absurd e hD
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      have := hi hin.1; rw [hin.2] at this; cases this
    · exact he.keep l hm (fun r hr => by rw [ht]; exact hr) fun r y hr hy _ => by
        rw [ht] at hr
        obtain ⟨_, x, hx, _⟩ := h.pend r hr
        exact ⟨x, hr, hx⟩
  · -- the function is called, if the manager has no configuration, and a run is appended
    rw [ite_eq_right hcase] at hS'
    generalize hab : (if q.intro && !d.isOut then (it.mans q.j).introRun else none) = ab
    have hS1 : (if q.intro && !d.isOut then abortOpt S (.replaced S.runs.length) (it.mans q.j).introRun else S) = abortOpt S (.replaced S.runs.length) ab := by
      rw [← hab]; split <;> rfl
    rw [hS1] at hS'
    have habM : ∀ a, ab = some a → a < M ∧ Ref S a (.dir q.blk q.key q.j) it.node true ∧ q.intro = true := fun a e => by
      rw [← hab] at e
      split at e
      · next hc => exact ⟨notM a (.inl e), hkey ▸ iok.introRun q.j a e, by simp at hc; exact hc.1⟩
      · cases e
    generalize hcp : (if q.intro then (it.mans q.j).outroRun else (it.mans q.j).introRun) = cp at hS'
    have hcpM : ∀ c, cp = some c → c < M ∧ Ref S c (.dir q.blk q.key q.j) it.node (!q.intro) := fun c e => by
      rw [← hcp] at e
      split at e
      · next hc => exact ⟨notM c (.inr e), by rw [hc]; exact hkey ▸ iok.outroRun q.j c e⟩
      · next hc => exact ⟨notM c (.inl e), by rw [Bool.not_eq_true] at hc; rw [hc]; exact hkey ▸ iok.introRun q.j c e⟩
    -- the state after the abort
    have s1 : (abortOpt S (.replaced S.runs.length) ab).blocks = S.blocks ∧ (abortOpt S (.replaced S.runs.length) ab).now = S.now ∧
        (abortOpt S (.replaced S.runs.length) ab).next = S.next ∧ (abortOpt S (.replaced S.runs.length) ab).maps = S.maps ∧
        (abortOpt S (.replaced S.runs.length) ab).tasks = S.tasks ∧ (abortOpt S (.replaced S.runs.length) ab).groups = S.groups ∧
        (abortOpt S (.replaced S.runs.length) ab).runs.length = S.runs.length ∧
        ∀ x, (abortOpt S (.replaced S.runs.length) ab).runs ++ [x] = (abortOpt { S with runs := S.runs ++ [x] } (.replaced S.runs.length) ab).runs := by
      cases hc : ab with
      | none => simp [Pkg21StdlibMotion06.abortOpt]
      | some a =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Pkg21StdlibMotion06.abortOpt, St.onRun], fun x => ?_⟩
        obtain ⟨_, ⟨y, hy, _⟩, _⟩ := habM a hc
        exact (modify_append _ _ _ _ (run_lt hy)).symm
    have old1 : ∀ (r : Nat) (y : Run), (abortOpt S (.replaced S.runs.length) ab).runs[r]? = some y → ∃ z, S.runs[r]? = some z ∧ (y = z ∨ (r < M ∧ Soft z y)) := fun r y hy => by
      obtain ⟨z, hz, e⟩ := abortOpt_old hy
      exact ⟨z, hz, e.imp id fun e => ⟨(habM _ e.1).1, e.2⟩⟩
    generalize abortOpt S (.replaced S.runs.length) ab = S1 at *
    obtain ⟨b1, n1, x1, m1, t1, g1, l1, a1⟩ := s1
    -- the configuration
    have hdom : it.node ∈ (S.blocks q.blk).dom := h.core.bi.dom q.blk it.id (mem_ids.2 ⟨it, hmem, rfl⟩)
    obtain ⟨mp, g, hg, gok, hmaps⟩ : ∃ mp g, (match (it.mans q.j).got with | some g => (S1, g) | none => callDir C S1 it.node d q.key) = ({ S1 with maps := mp }, g) ∧
        GotOk C d q.key it.node g S.now ∧ ((mp = S.maps ∧ ((it.mans q.j).got.isNone = false ∨ ∃ cf, g = .now cf)) ∨ ((it.mans q.j).got.isNone = true ∧ ∃ i w,
          g = .later i (clos w it.node (d.par q.key)) ∧ mp = fun i' => if i' = i then (S.maps i).put w (keyOf C.H (d.par q.key)) (some it.node) else S.maps i')) := by
      cases hgot : (it.mans q.j).got with
      | some g => exact ⟨S1.maps, g, rfl, hkey ▸ iok.got q.j d g hd hgot, .inl ⟨m1, .inl rfl⟩⟩
      | none =>
        obtain ⟨mp, g, e1, e2, e3⟩ := callDir_eq (C := C) S1 it.node d q.key ⟨q.blk, by rw [b1]; exact hdom⟩
        refine ⟨mp, g, e1, n1 ▸ e2, ?_⟩
        rcases e3 with ⟨e3, e4⟩ | ⟨i, w, _, e4, e5⟩
        · exact .inl ⟨e3.trans m1, .inr e4⟩
        · exact .inr ⟨rfl, i, w, e4, by rw [e5, m1]⟩
    dsimp only at hS'
    rw [hg] at hS'
    dsimp only at hS'
    rw [runTransition_eq] at hS'
    generalize hfm : (fun i : Item => i.onMan q.j fun m => if q.intro then { m with got := some g, introRun := some S.runs.length }
      else { m with got := some g, outroRun := some S.runs.length }) = fm at hS'
    have fid : ∀ i, (fm i).id = i.id := fun i => by rw [← hfm]; rfl
    have fout : ∀ i, (fm i).out = i.out := fun i => by rw [← hfm]; rfl
    have fman : ∀ i j, (fm i).mans j = i.mans j ∨ j = q.j := fun i j => by
      rw [← hfm]; simp only [Item.onMan]; split
      · next e => exact .inr e
      · exact .inl rfl
    have x0def : ∀ (T : St), T.now = S.now → newRun T it.node (.dir q.blk q.key q.j) q.intro g (it.mans q.j).got.isNone cp =
        newRun S it.node (.dir q.blk q.key q.j) q.intro g (it.mans q.j).got.isNone cp := fun T e => by unfold newRun; rw [e]
    rw [x0def _ (by exact n1)] at hS'
    generalize hx0 : newRun S it.node (.dir q.blk q.key q.j) q.intro g (it.mans q.j).got.isNone cp = x0 at hS'
    have rlen : ({ S1 with maps := mp }.onItem q.blk q.key it.node fm).runs.length = S.runs.length := l1
    rw [rlen] at hS'
    have hdir : (if q.intro then d.isIn else d.isOut) = true := by
      cases hi : q.intro with
      | true => simpa [hi] using hcase
      | false => rw [hi] at hr; exact hr.1
    -- the appended state
    generalize hS3 : appended ({ S1 with maps := mp }.onItem q.blk q.key it.node fm) x0 = S3 at hS'
    have x0ok : RunOk C S S.runs.length x0 := by
      rw [← hx0]
      refine ⟨h.core.bi.fresh q.blk it.id (mem_ids.2 ⟨it, hmem, rfl⟩), Rat.le_refl, ⟨d, hd, hdir, gok⟩, ?_, fun c hc => ⟨Nat.lt_of_lt_of_le (hcpM c hc).1 h.len, (hcpM c hc).2⟩, rfl, trivial⟩
      unfold CfOk newRun
      cases g with
      | now cf => rfl
      | later i c => exact fun _ e => by cases e
    obtain ⟨c0, l0⟩ := h.core.append x0 x0ok
    obtain ⟨c1, l2⟩ := c0.abortOpt C (.replaced S.runs.length) ab fun a x e hx _ => by
      obtain ⟨a1, ⟨y, hy, y1, y2, y3⟩, a3⟩ := habM a e
      have ha := run_lt hy
      have hx : (S.runs ++ [x0])[a]? = some x := hx
      rw [List.getElem?_append_left ha] at hx
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      exact ⟨ha, ⟨_, _, _, y1⟩, x0, by show (S.runs ++ [x0])[S.runs.length]? = _; simp, by rw [y1, ← hx0]; rfl, by rw [y2, ← hx0]; rfl, .inr ⟨y3, by rw [← hx0]; exact a3⟩⟩
    generalize hA : abortOpt { S with runs := S.runs ++ [x0] } (.replaced S.runs.length) ab = A at *
    have a1x : S1.runs ++ [x0] = A.runs := by rw [← hA]; exact a1 x0
    have Ab : A.blocks = S.blocks ∧ A.now = S.now ∧ A.next = S.next := by
      rw [← hA]; cases ab <;> exact ⟨rfl, rfl, rfl⟩
    have newRef : Ref A S.runs.length (.dir q.blk q.key q.j) it.node q.intro := by
      refine Ref.mono l2 ⟨x0, by show (S.runs ++ [x0])[S.runs.length]? = _; simp, ?_⟩
      rw [← hx0]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨c2, l3⟩ := c1.onItem C q.blk q.key it.node fm fid
      (fun i _ hk hn ok => by
        rw [← hfm]
        refine onMan_ok C ok q.j _ (fun r e => ?_) (fun r e => ?_) (fun d' g' hd' e => ?_) (fun g' e => ?_)
        · split at e
          · next hi => injection e with e; subst e; rw [hk, hn]; exact hi ▸ newRef
          · exact ok.introRun q.j r e
        · split at e
          · exact ok.outroRun q.j r e
          · next hi => injection e with e; subst e; rw [hk, hn]; exact (Bool.not_eq_true _ ▸ hi) ▸ newRef
        · rw [hd] at hd'
          obtain rfl := Option.some.inj hd'
          have : g' = g := by split at e <;> exact (Option.some.inj e).symm
          subst this
          rw [hk, hn, Ab.2.1]; exact gok
        · have : g' = g := by split at e <;> exact (Option.some.inj e).symm
          subst this
          obtain ⟨y, hy, ky⟩ := l2.runs S.runs.length x0 (by show (S.runs ++ [x0])[S.runs.length]? = _; simp)
          refine ⟨S.runs.length, y, ?_, hy, ky.got.trans (by rw [← hx0]; rfl)⟩
          split
          · exact .inl rfl
          · exact .inr rfl)
      (fun i hi hk _ j d' hd' h1 _ h3 => by
        rcases fman i j with e | rfl
        · rw [e]; exact h3
        · rw [hd] at hd'
          obtain rfl := Option.some.inj hd'
          cases hq' : q.intro with
          | true => rw [hq'] at hdir; rw [show d.isIn = true from hdir] at h1; cases h1
          | false =>
            rw [hq'] at hside
            rw [Ab.1] at hi
            exact absurd (hk.trans hkey.symm) (h.core.bi.disjoint hi hside))
      (fun i hi hk _ j d' hd' h1 h3 => by
        rcases fman i j with e | rfl
        · rw [e]; exact h3
        · rw [hd] at hd'
          obtain rfl := Option.some.inj hd'
          cases hq' : q.intro with
          | false => rw [hq'] at hdir; rw [show d.isOut = true from hdir] at h1; cases h1
          | true =>
            rw [hq'] at hside
            rw [Ab.1] at hi
            exact absurd (hkey.trans hk.symm) (h.core.bi.disjoint hside hi))
    have S3b : S3.blocks = (A.onItem q.blk q.key it.node fm).blocks := by
      rw [← hS3]
      show (fun b' => if b' = q.blk then (S1.blocks q.blk).onItem q.key it.node fm else S1.blocks b') = _
      rw [b1, ← Ab.1]; rfl
    have S3r : S3.runs = A.runs := by rw [← hS3]; exact a1x
    have S3n : S3.now = S.now ∧ S3.next = S.next ∧ S3.maps = mp ∧ S3.groups = S.groups := by rw [← hS3]; exact ⟨n1, x1, rfl, g1⟩
    obtain ⟨c3, l4⟩ := c2.congr C (S' := S3) (by rw [S3n.1]; show A.now ≤ S.now; rw [Ab.2.1]; exact Rat.le_refl) (S3n.2.1.trans Ab.2.2.symm) S3b S3r
    have lS3 : Le S S3 := ((l0.trans l2).trans l3).trans l4
    have sk3 : SameSkel S S3 := by
      have := onItem_skel A q.blk q.key it.node fm fid
      refine ⟨S3n.2.1, fun b => ?_, fun b => ?_, fun b => ?_⟩
      · have e := this.shown b; simp only [St.shownIds, S3b] at e ⊢; rw [e, Ab.1]
      · have e := this.out b; simp only [St.outIds, S3b] at e ⊢; rw [e, Ab.1]
      · have e := this.dom b; rw [S3b, e, Ab.1]
    have x0got : x0.got = g := by rw [← hx0]; rfl
    have x0cf : x0.cf = g.cf? := by rw [← hx0]; rfl
    have get3 : S3.runs[S.runs.length]? = some x0 := by
      rw [← hS3]; show (S1.runs ++ [x0])[S.runs.length]? = _
      rw [← l1]; simp
    have mem3 : ∀ b, ∀ i' ∈ (S3.blocks b).items, ∃ i ∈ (S.blocks b).items, i'.id = i.id ∧ i'.out = i.out ∧ ∀ j, i'.mans j = i.mans j ∨ Asked (q :: D) b i.key j := by
      intro b i' hi'
      rw [S3b] at hi'
      rw [Blk.items, onItem_shown, onItem_leaving, ← List.map_append, Ab.1] at hi'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
      refine ⟨i, hi, ?_⟩
      split
      · next e =>
        refine ⟨fid i, fout i, fun j => ?_⟩
        rcases fman i j with e' | rfl
        · exact .inl e'
        · exact .inr ⟨q, List.mem_cons_self, e.1.symm, e.2.1.symm, rfl⟩
      · exact ⟨rfl, rfl, fun _ => .inl rfl⟩
    have fwd3 : ∀ b, ∀ i ∈ (S.blocks b).leaving, ∃ i' ∈ (S3.blocks b).leaving, i'.id = i.id ∧ i'.out = i.out := by
      intro b i hi
      rw [S3b, onItem_leaving, Ab.1]
      refine ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
      split
      · exact ⟨fid i, fout i⟩
      · exact ⟨rfl, rfl⟩
    have other3 : ∀ b, b ≠ q.blk → S3.blocks b = S.blocks b := fun b hb => by
      rw [S3b]
      show (if b = q.blk then _ else A.blocks b) = _
      rw [ite_eq_right hb, Ab.1]
    have srcx : x0.src = .dir q.blk q.key q.j ∧ x0.intro = q.intro ∧ x0.node = it.node ∧ x0.called = (it.mans q.j).got.isNone ∧ x0.cp = cp ∧ x0.req = S.now ∧
        x0.phase = .task ∧ x0.aborted = none := by rw [← hx0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨sx1, sx2, sx3, sx4, sx5, sx6, sx7, sx8⟩ := srcx
    obtain ⟨bs1, bs2, bs3⟩ := h.base q.blk it hmem
    rw [hkey] at bs1 bs2 bs3
    have mid : ∀ (extra : List Task) (hole : Option Nat), S3.tasks = S.tasks ++ extra → ((x0.cf ≠ none ∧ extra = [] ∧ hole = some S.runs.length) ∨
        (x0.cf = none ∧ extra = [.deferred S.runs.length] ∧ hole = none ∧ ∃ i c, x0.got = .later i c)) → Mid C M I0 (q :: D) [] hole S3 := by
      intro extra hole ht hx
      refine h.step c3 lS3 S3n.1 (some x0) extra ht (by rw [S3r, ← a1x]; simp [l1]) (fun r y hr hy => ?_) get3 (fun e => by cases e)
        (fun x e => ?_) subD (fun x b k j e hs => ?_) (fun q' hq' hD d' hd' hi => ?_) sk3.shown mem3 fwd3
      · rw [S3r, ← a1x, List.getElem?_append_left (by rw [l1]; exact hr)] at hy
        obtain ⟨z, hz, e⟩ := old1 r y hy
        exact ⟨z, hz, e.imp id fun e => ⟨.inl e.1, e.2⟩⟩
      · obtain rfl := Option.some.inj e
        exact ⟨sx7, sx8, sx6, fun c hc => (hcpM c (sx5 ▸ hc)).1, hx⟩
      · obtain rfl := Option.some.inj e
        rw [sx1] at hs
        injection hs with e1 e2 e3
        subst e1; subst e2; subst e3
        refine ⟨by rw [sx2]; exact List.mem_cons_self, hq, fun _ => ?_⟩
        rw [sx2, sx3]
        cases hi : q.intro with
        | true => rw [hi] at hside; exact List.mem_map.2 ⟨it, hside, Prod.ext hkey rfl⟩
        | false =>
          rw [hi] at hside hr
          obtain ⟨_, _, g', l', e1, e2⟩ := hr
          obtain ⟨m', e3, e4⟩ := bs3 g' l' e1
          exact ⟨it, hside, Prod.ext hkey rfl, g', m', e3, e4 q.j e2 hq⟩
      · obtain rfl : q' = q := by
          rcases List.mem_cons.1 hq' with e | e
          · exact e
          · exact absurd e hD
        exact ⟨x0, rfl, sx1, sx2, by rw [sx4, bs2 q'.j hq], by rw [sx3, bs1]⟩
    cases hgv : g with
    | now cf =>
      rw [hgv] at hS' x0got
      dsimp only at hS'
      have ht : S3.tasks = S.tasks ++ [] := by rw [← hS3, List.append_nil]; show (match x0.got with | .now _ => S1.tasks | .later _ _ => _) = _; rw [x0got]; exact t1
      have hc : x0.cf = some cf := by rw [x0cf, hgv]; rfl
      have m := mid [] (some S.runs.length) ht (.inl ⟨by rw [hc]; exact fun e => (by cases e), rfl, rfl⟩)
      rw [← sx5] at hS'
      obtain ⟨m', l5, sk5, mp5, n5, len5, g5, bl5, ex, ht5, hex⟩ := m.launch get3 h.len sx8 hc (sx6.trans S3n.1.symm)
      rw [← hS'] at m' l5 sk5 mp5 n5 len5 g5 bl5 ht5
      have hmp : S'.maps = S.maps := by
        rw [mp5, S3n.2.2.1]
        rcases hmaps with ⟨e, _⟩ | ⟨_, i, w, e, _⟩
        · exact e
        · rw [hgv] at e; cases e
      refine ⟨m', lS3.trans l5, sk3.trans sk5, n5.trans S3n.1, g5.trans S3n.2.2.2, he.keep (lS3.trans l5) hmp (fun r hr => ?_) fun r y hr hy hcl => ?_, fun b hb => ?_, fun t h => by rw [ht5, ht, List.append_nil]; exact List.mem_append_left _ h, fun b mv h => ?_⟩
      · rw [ht5, ht, List.append_nil]; exact List.mem_append_left _ hr
      · rw [ht5, ht, List.append_nil] at hr
        rcases List.mem_append.1 hr with hr | hr
        · obtain ⟨_, x, hx, _⟩ := h.pend r hr
          exact ⟨x, hr, hx⟩
        · cases hex _ hr
      · rw [bl5 b fun k j e => by rw [sx1] at e; injection e with e; exact hb e.symm]
        exact other3 b hb
      · rw [ht5, ht, List.append_nil] at h
        rcases List.mem_append.1 h with h | h
        · exact h
        · cases hex _ h
    | later i0 cl =>
      rw [hgv] at hS' x0got
      dsimp only at hS'
      have ht : S3.tasks = S.tasks ++ [.deferred S.runs.length] := by
        rw [← hS3]; show (match x0.got with | .now _ => S1.tasks | .later _ _ => S1.tasks ++ [Task.deferred S1.runs.length]) = _; rw [x0got, t1, l1]
      have m := mid [.deferred S.runs.length] none ht (.inr ⟨by rw [x0cf, hgv]; rfl, rfl, rfl, i0, cl, x0got⟩)
      rw [hS']
      refine ⟨m, lS3, sk3, S3n.1, S3n.2.2.2, ?_, other3, fun t h => by rw [ht]; exact List.mem_append_left _ h, fun b mv h => by rw [ht] at h; simpa using h⟩
      rcases hmaps with ⟨e, e'⟩ | ⟨e', i, w, e, e2⟩
      · refine he.keep lS3 (S3n.2.2.1.trans e) (fun r hr => by rw [ht]; exact List.mem_append_left _ hr) fun r y hr hy hcl => ?_
        rw [ht] at hr
        rcases List.mem_append.1 hr with hr | hr
        · obtain ⟨_, x, hx, _⟩ := h.pend r hr
          exact ⟨x, hr, hx⟩
        · have := List.mem_singleton.1 hr
          injection this with this
          subst this
          obtain rfl : y = x0 := Option.some.inj (hy.symm.trans get3)
          rcases e' with e' | ⟨cf, e'⟩
          · rw [sx4, e'] at hcl; cases hcl
          · rw [hgv] at e'; cases e'
      · refine he.call lS3 i w it.node (d.par q.key) S.runs.length x0 (S3n.2.2.1.trans e2) (fun r => ?_) get3 (sx4.trans e') (by rw [x0got, ← hgv, e]) fun r hr => ?_
        · rw [ht]; simp
        · obtain ⟨_, x, hx, _⟩ := h.pend r hr
          exact ⟨x, hx⟩

end Pkg21StdlibMotion06
end SvelteRender
