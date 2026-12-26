/-
  Annex D.1, package 05-derived-effects-07: which effects a flush runs.
  * `reruns`: if a source changed after the last run of an effect read it, the flush in the microtask calls the function
    of the effect again (or destroys the effect), also when an earlier flush has thrown an exception.
  * `not_dependency`: a write to a source that no dependency of an effect uses leaves nothing to do for the effect, and
    the flush passes over it (effect.deps.sync: what is read later, or by a teardown function, is not a dependency).
-/
import SvelteReactivity.Pkg05DerivedEffects07Reqs
import SvelteReactivity.Pkg05DerivedEffects07Examples

namespace SvelteReactivity.Pkg05DerivedEffects07

/-! ### The machine does not look at `bad` -/

/-- The state with another value of `bad`. -/
def sb (b : Bool) (st : St) : St := { st with bad := b }

/-- The results are the same up to `bad`. -/
def Same (r r' : Res) : Prop := ∃ b, r' = (sb b r.1, r.2)

theorem sub_sb (b : Bool) (st : St) : ∀ (n e : Nat), (sb b st).sub n e = st.sub n e
  | 0, _ => rfl
  | n + 1, e => by
    simp only [St.sub]
    have h : (fun k => if ((sb b st).effs k).kind = .root then [] else (sb b st).sub n k) =
        fun k => if (st.effs k).kind = .root then [] else st.sub n k := funext fun k => by rw [sub_sb b st n k]; rfl
    rw [h]; rfl

theorem order_sb (b : Bool) (st : St) : order (sb b st) = order st := by
  simp only [order]
  have h : (sb b st).sub (sb b st).ne = st.sub st.ne := funext (sub_sb b st st.ne)
  rw [h]; rfl

section
variable {rec : Task → St → Res} (ih : ∀ t st b, Same (rec t st) (rec t (sb b st)))
include ih

omit ih in
theorem same_then {r r' : Res} (h : Same r r') {f : Out → St → Res} (hf : ∀ o st b, Same (f o st) (f o (sb b st))) :
    Same (andThen r f) (andThen r' f) := by
  obtain ⟨b, rfl⟩ := h
  rcases r with ⟨st, x | o⟩
  · exact ⟨b, rfl⟩
  · exact hf o st b

theorem exec_same (c : Ctx) (p : Prog) (st : St) (b : Bool) :
    Same (body rec (.exec c p) st) (body rec (.exec c p) (sb b st)) := by
  cases p with
  | ret v => exact ⟨b, rfl⟩
  | throw x => exact ⟨b, rfl⟩
  | say p next => exact ih _ (st.emit (.say p)) b
  | read s k =>
    obtain ⟨b1, h1⟩ := ih (.get c s) st b
    simp only [body, h1]; exact ih _ _ b1
  | write i v k =>
    simp only [body]
    have e1 : (sb b st).ns = st.ns := rfl
    have e2 : mayWrite c i (sb b st) = mayWrite c i st := rfl
    have e3 : (sb b st).sval = st.sval := rfl
    rw [e1, e2, e3]
    split
    · split
      · split
        · exact ih _ _ b
        · exact ih _ (setSrc i v st) b
      · exact ih _ _ b
    · exact ih _ _ b
  | mkSrc v k => exact ih _ (newSrc c v st) b
  | mkDer fn k => exact ih _ (newDer c fn st) b
  | mkEff kind fn k =>
    obtain ⟨b1, h1⟩ := ih (.mk c kind fn) st b
    simp only [body, h1]; exact ih _ _ b1
  | stop e k =>
    simp only [body]
    have e1 : (sb b st).effs = st.effs := rfl
    rw [e1]
    split
    · obtain ⟨b1, h1⟩ := ih (.destroy c e) st b
      rw [h1]; exact ih _ _ b1
    · exact ih _ _ b
  | tracking k => exact ih _ (st.emit (.tracked c.tracks)) b
  | pending k =>
    simp only [body]
    have e1 : (sb b st).effs = st.effs := rfl
    have e2 : (sb b st).cval = st.cval := rfl
    rw [e1, e2]
    split
    · split
      · exact ih _ (st.emit (.pend (some 0))) b
      · exact ih _ (st.emit (.pend none)) b
    · split
      · exact ih _ (st.emit (.pend (some 0))) b
      · next e _ b0 _ => exact ih _ ((note c (.cnt b0) st).emit (.pend (some (st.cval b0)))) b
  | call u f cl k =>
    simp only [body]
    split
    · obtain ⟨b1, h1⟩ := ih (.exec (ctxU c) (bodyOf f cl)) (st.emit (.enter .untrack cl)) b
      have e1 : (sb b st).emit (.enter .untrack cl) = sb b (st.emit (.enter .untrack cl)) := rfl
      rw [e1, h1]
      exact ih _ ((rec (.exec (ctxU c) (bodyOf f cl)) (st.emit (.enter .untrack cl))).1.emit _) b1
    · obtain ⟨b1, h1⟩ := ih (.exec c (bodyOf f cl)) st b
      rw [h1]; exact ih _ _ b1
  | await k => exact ⟨b, rfl⟩
  | micro f k => exact ih _ { st with jobs := st.jobs ++ [.call f] } b
  | on f k => exact ih _ { st with cbs := st.cbs ++ [f] } b
  | start k =>
    have e1 : startWork c (sb b st) = sb b (startWork c st) := by
      unfold startWork
      have e2 : curB c (sb b st) = curB c st := rfl
      rw [e2]; cases curB c st <;> rfl
    simp only [body, e1]; exact ih _ (startWork c st) b
  | flushSync k =>
    obtain ⟨b1, h1⟩ := ih (.flush true) st b
    simp only [body, h1]; exact ih _ _ b1

omit ih in
theorem newEff_sb (c : Ctx) (kind : EKind) (fn : Val) (st : St) (b : Bool) :
    newEff c kind fn (sb b st) = sb b (newEff c kind fn st) := by
  unfold newEff addKid
  cases c.ae <;> (simp only []; split <;> rfl)

theorem body_same (t : Task) (st : St) (b : Bool) : Same (body rec t st) (body rec t (sb b st)) := by
  cases t with
  | exec c p => exact exec_same ih c p st b
  | get c s =>
    cases s with
    | src i =>
      simp only [body]
      have e1 : (sb b st).ns = st.ns := rfl
      rw [e1]; split <;> exact ⟨b, rfl⟩
    | der d =>
      obtain ⟨b1, h1⟩ := ih (.update c d) st b
      simp only [body, h1]; exact ⟨b1, rfl⟩
    | cnt _ => exact ⟨b, rfl⟩
  | update c d =>
    simp only [body]
    have e1 : (sb b st).nd = st.nd := rfl
    have e2 : (sb b st).evals = st.evals := rfl
    have e3 : (sb b st).ders = st.ders := rfl
    rw [e1, e2, e3]
    split
    · exact ⟨true, rfl⟩
    · split
      · exact ⟨true, rfl⟩
      · have hr : Same (if (st.ders d).val.isNone then (push d st, .ok (.dirty true)) else rec (.check c (st.ders d).deps) (push d st))
            (if (st.ders d).val.isNone then (push d (sb b st), .ok (.dirty true))
              else rec (.check c (st.ders d).deps) (push d (sb b st))) := by
          split
          · exact ⟨b, rfl⟩
          · exact ih _ (push d st) b
        obtain ⟨b1, h1⟩ := hr
        rw [h1]
        generalize (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
          else rec (.check c (st.ders d).deps) (push d st) : Res) = r
        rcases r with ⟨st1, x | o⟩
        · exact ⟨b1, rfl⟩
        · cases o with
          | dirty q =>
            cases q with
            | false => exact ⟨b1, rfl⟩
            | true =>
              obtain ⟨b2, h2⟩ := ih (.exec (ctxD c (st1.ders d).owner st1.nr) (bodyOf (st1.ders d).fn .plain)) (beginD d st1) b1
              have e : evalD rec c d (sb b1 st1) = (pop (endD d st1.acc
                  (rec (.exec (ctxD c (st1.ders d).owner st1.nr) (bodyOf (st1.ders d).fn .plain)) (sb b1 (beginD d st1))).2
                  (rec (.exec (ctxD c (st1.ders d).owner st1.nr) (bodyOf (st1.ders d).fn .plain)) (sb b1 (beginD d st1))).1),
                  .ok .unit) := rfl
              show Same (evalD rec c d st1) (evalD rec c d (sb b1 st1))
              rw [e, h2]; exact ⟨b2, rfl⟩
          | _ => exact ⟨b1, rfl⟩
  | check c ps =>
    cases ps with
    | nil => exact ⟨b, rfl⟩
    | cons p ps =>
      have rest : ∀ (st : St) (b : Bool), Same (if st.ver p.sig = p.ver then rec (.check c ps) st else (st, .ok (.dirty true)))
          (if (sb b st).ver p.sig = p.ver then rec (.check c ps) (sb b st) else (sb b st, .ok (.dirty true))) := by
        intro st b
        have e1 : (sb b st).ver = st.ver := rfl
        rw [e1]; split
        · exact ih _ _ b
        · exact ⟨b, rfl⟩
      simp only [body]
      split
      · next k _ => exact same_then (ih (.update c k) st b) (fun _ st b => rest st b)
      · exact rest st b
  | runE c e =>
    simp only [body]
    refine same_then (ih (.destroyL { c with ae := some e } (st.effs e).kids) (clearKids e st) b) (fun _ st b => ?_)
    refine same_then (ih (.tear { c with ae := some e } e) st b) (fun _ st b => ?_)
    have e1 : (sb b st).effs = st.effs := rfl
    rw [e1]; split
    · exact ⟨b, rfl⟩
    · exact ih _ _ b
  | runF c e =>
    simp only [body]
    obtain ⟨b1, h1⟩ := ih (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st) b
    have e1 : rec (.exec (ctxE c e ((sb b st).effs e).kind (sb b st).nr) (bodyOf ((sb b st).effs e).fn .plain)) (beginE e (sb b st)) =
        rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (sb b (beginE e st)) := rfl
    rw [e1, h1]
    generalize rec (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st) = q
    rcases q with ⟨st1, x | o⟩
    · exact ⟨b1, rfl⟩
    · simp only []
      have e2 : endE e (sb b st).acc ((sb b st).effs e).running (.ok o) (sb b1 st1) =
          sb b1 (endE e st.acc (st.effs e).running (.ok o) st1) := rfl
      rw [e2]
      have e3 : ∀ s, (sb b1 s).effs = s.effs := fun _ => rfl
      rw [e3]; split
      · exact ih _ _ b1
      · exact ⟨b1, rfl⟩
  | mk c kind fn =>
    simp only [body, newEff_sb]
    split
    · exact ⟨b, rfl⟩
    · split
      · exact ⟨b, rfl⟩
      · split
        · exact ⟨b, rfl⟩
        · obtain ⟨b1, h1⟩ := ih (.runF c st.ne) (newEff c kind fn st) b
          have e1 : (sb b st).ne = st.ne := rfl
          rw [e1, h1]
          generalize rec (.runF c st.ne) (newEff c kind fn st) = q
          rcases q with ⟨st1, x | o⟩
          · exact same_then (ih (.destroy c st.ne) st1 b1) (fun _ st b => ⟨b, rfl⟩)
          · exact ⟨b1, rfl⟩
  | destroy c e =>
    simp only [body]
    have e1 : (sb b st).effs = st.effs := rfl
    have e2 : (sb b st).ne = st.ne := rfl
    rw [e1, e2]; split
    · exact ⟨b, rfl⟩
    · exact same_then (ih (.destroyL c (st.effs e).kids) (kill e st) b) (fun _ st b => ih _ st b)
  | destroyL c es =>
    cases es with
    | nil => exact ⟨b, rfl⟩
    | cons e es =>
      simp only [body]
      have e1 : (sb b st).effs = st.effs := rfl
      rw [e1]; split
      · exact ih _ _ b
      · exact same_then (ih (.destroy c e) st b) (fun _ st b => ih _ st b)
  | tear c e =>
    simp only [body]
    have e1 : (sb b st).effs = st.effs := rfl
    rw [e1]; split
    · exact ⟨b, rfl⟩
    · next f _ =>
      obtain ⟨b1, h1⟩ := ih (.exec (ctxT c) (f .teardown)) (beginT e c.ae st) b
      have e2 : beginT e c.ae (sb b st) = sb b (beginT e c.ae st) := rfl
      rw [e2, h1]; exact ⟨b1, rfl⟩
  | visit u es =>
    cases es with
    | nil => exact ⟨b, rfl⟩
    | cons e es =>
      simp only [body]
      have e1 : (sb b st).effs = st.effs := rfl
      rw [e1]; split
      · exact ih _ _ b
      · split
        · exact same_then (ih (.runE .top e) st b) (fun _ st b => ih _ st b)
        · refine same_then (ih (.check .top (st.effs e).deps) st b) (fun o st b => ?_)
          split
          · exact same_then (ih (.runE .top e) st b) (fun _ st b => ih _ st b)
          · exact ih _ _ b
  | loop =>
    simp only [body, order_sb]
    refine same_then (ih (.visit false (order st)) st b) (fun _ st1 b => ?_)
    simp only [order_sb]
    refine same_then (ih (.visit true (order st1)) st1 b) (fun _ st2 b => ?_)
    show Same (if st2.wc = st.wc then _ else _) (if st2.wc = st.wc then _ else _)
    split
    · exact ⟨b, rfl⟩
    · exact ih _ _ b
  | flush sync =>
    simp only [body]
    obtain ⟨b1, h1⟩ := ih .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain)) b
    have e1 : rec .loop ({ sb b st with armed := false }.emit (.enter (.flush sync) .plain)) =
        rec .loop (sb b ({ st with armed := false }.emit (.enter (.flush sync) .plain))) := rfl
    rw [e1, h1]
    generalize rec .loop ({ st with armed := false }.emit (.enter (.flush sync) .plain)) = q
    rcases q with ⟨st1, x | o⟩
    · exact ⟨true, rfl⟩
    · exact ⟨b1, rfl⟩

end

theorem go_same : ∀ (n : Nat) (t : Task) (st : St) (b : Bool), Same (go n t st) (go n t (sb b st))
  | 0, _, _, _ => ⟨true, rfl⟩
  | n + 1, t, st, b => body_same (go_same n) t st b

/-! ### New effects have new numbers -/

/-- From before an operation to after it: the log grows, and the effects created have new numbers. -/
structure N (st st' : St) : Prop where
  ne : st.ne ≤ st'.ne
  log : ∃ es, st'.log = st.log ++ es ∧ ∀ e k, .madeE e k ∈ es → st.ne ≤ e

theorem N.same {st st' : St} (h1 : st'.ne = st.ne) (h2 : st'.log = st.log) : N st st' :=
  ⟨Nat.le_of_eq h1.symm, [], by rw [h2, List.append_nil], nofun⟩

theorem N.refl (st : St) : N st st := .same rfl rfl

theorem N.trans {a b c : St} (h : N a b) (h' : N b c) : N a c := by
  obtain ⟨n1, e1, h1, h2⟩ := h
  obtain ⟨n2, e2, h3, h4⟩ := h'
  refine ⟨Nat.le_trans n1 n2, e1 ++ e2, by rw [h3, h1, List.append_assoc], fun e k hm => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact h2 e k hm
  · exact Nat.le_trans n1 (h4 e k hm)

theorem N.one {st st' : St} (ev : Ev) (h1 : st'.ne = st.ne) (h2 : st'.log = st.log ++ [ev]) (h3 : ∀ e k, ev ≠ .madeE e k) :
    N st st' :=
  ⟨Nat.le_of_eq h1.symm, [ev], h2, fun e k hm => absurd (List.mem_singleton.mp hm).symm (h3 e k)⟩

theorem N.snoc {a b c : St} (h : N a b) (ev : Ev) (h1 : c.ne = b.ne) (h2 : c.log = b.log ++ [ev])
    (h3 : ∀ e k, ev ≠ .madeE e k) : N a c := h.trans (.one ev h1 h2 h3)

theorem n_newEff (c : Ctx) (kind : EKind) (fn : Val) (st : St) : N st (newEff c kind fn st) := by
  have h1 : (newEff c kind fn st).ne = st.ne + 1 ∧ (newEff c kind fn st).log = st.log ++ [.madeE st.ne kind] := by
    unfold newEff addKid
    cases c.ae <;> (simp only []; split <;> exact ⟨rfl, rfl⟩)
  refine ⟨by rw [h1.1]; exact Nat.le_succ _, _, h1.2, fun e k hm => ?_⟩
  cases List.mem_singleton.mp hm; exact Nat.le_refl _

theorem n_startWork (c : Ctx) (st : St) : N st (startWork c st) := by
  have h : N st ({ st with nw := st.nw + 1 }.emit (.work st.nw)) := .one _ rfl rfl nofun
  unfold startWork
  split
  · exact h.trans (.one (.wrote _) rfl rfl nofun)
  · exact h

theorem n_endWork (w : Nat) (st : St) : N st (endWork w st) := by
  unfold endWork
  split
  · next w b _ =>
    exact ⟨Nat.le_refl _, [.done w b, .wrote (.cnt b)], by simp [St.emit, bump], fun e k h => by simp at h⟩
  · exact .refl _

section
variable {rec : Task → St → Res} (ih : ∀ t st, N st (rec t st).1)
include ih

omit ih in
theorem n_then {st : St} {r : Res} (h : N st r.1) {f : Out → St → Res} (hf : ∀ o s, N s (f o s).1) :
    N st (andThen r f).1 := by
  rcases r with ⟨s, x | o⟩
  · exact h
  · exact h.trans (hf o s)

theorem body_n (t : Task) (st : St) : N st (body rec t st).1 := by
  cases t with
  | exec c p =>
    cases p with
    | ret v => exact .refl _
    | throw x => exact .refl _
    | say p next => exact (N.one (st := st) (st' := st.emit (.say p)) _ rfl rfl nofun).trans (ih _ _)
    | read s k => exact (ih (.get c s) st).trans (ih _ _)
    | write i v k =>
      simp only [body]
      split
      · split
        · split
          · exact ih _ _
          · exact (N.one (st := st) (st' := setSrc i v st) (.wrote (.src i)) rfl rfl nofun).trans (ih _ _)
        · exact ih _ _
      · exact ih _ _
    | mkSrc v k => exact (N.one (st := st) (st' := newSrc c v st) (.made (.src st.ns)) rfl rfl nofun).trans (ih _ _)
    | mkDer fn k => exact (N.one (st := st) (st' := newDer c fn st) (.made (.der st.nd)) rfl rfl nofun).trans (ih _ _)
    | mkEff kind fn k => exact (ih (.mk c kind fn) st).trans (ih _ _)
    | stop e k =>
      simp only [body]
      split
      · exact (ih (.destroy c e) st).trans (ih _ _)
      · exact ih _ _
    | tracking k => exact (N.one (st := st) (st' := st.emit (.tracked c.tracks)) _ rfl rfl nofun).trans (ih _ _)
    | pending k =>
      simp only [body]
      split
      · split
        · exact (N.one (st := st) (st' := st.emit (.pend (some 0))) _ rfl rfl nofun).trans (ih _ _)
        · exact (N.one (st := st) (st' := st.emit (.pend none)) _ rfl rfl nofun).trans (ih _ _)
      · split
        · exact (N.one (st := st) (st' := st.emit (.pend (some 0))) _ rfl rfl nofun).trans (ih _ _)
        · next b _ =>
          exact ((N.one (st := st) (st' := note c (.cnt b) st) (.read (.cnt b)) rfl rfl nofun).snoc
            (c := (note c (.cnt b) st).emit (.pend (some (st.cval b)))) (.pend (some (st.cval b))) rfl rfl nofun).trans (ih _ _)
    | call u f cl k =>
      simp only [body]
      split
      · have h1 := (N.one (st := st) (st' := st.emit (.enter .untrack cl)) _ rfl rfl nofun).trans
          (ih (.exec (ctxU c) (bodyOf f cl)) _)
        have h2 := fun r => h1.snoc (c := St.emit _ (.leave r)) (.leave r) rfl rfl nofun
        exact (h2 _).trans (ih _ _)
      · exact (ih _ st).trans (ih _ _)
    | await k => exact .same rfl rfl
    | micro f k => exact (N.same (st := st) (st' := { st with jobs := st.jobs ++ [.call f] }) rfl rfl).trans (ih _ _)
    | on f k => exact (N.same (st := st) (st' := { st with cbs := st.cbs ++ [f] }) rfl rfl).trans (ih _ _)
    | start k => exact (n_startWork c st).trans (ih _ _)
    | flushSync k => exact (ih (.flush true) st).trans (ih _ _)
  | get c s =>
    cases s with
    | src i =>
      simp only [body]; split
      · exact .one (.read (.src i)) rfl rfl nofun
      · exact .refl _
    | der d => exact (ih (.update c d) st).trans (.one (.read (.der d)) rfl rfl nofun)
    | cnt _ => exact .refl _
  | update c d =>
    simp only [body]
    split
    · exact .same rfl rfl
    · split
      · exact .same rfl rfl
      · have hr : N st (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
            else rec (.check c (st.ders d).deps) (push d st) : Res).1 := by
          split
          · exact .same rfl rfl
          · exact (N.same (st := st) (st' := push d st) rfl rfl).trans (ih _ _)
        generalize (if (st.ders d).val.isNone then (push d st, .ok (.dirty true))
            else rec (.check c (st.ders d).deps) (push d st) : Res) = r at hr ⊢
        split
        · exact hr.trans (.same rfl rfl)
        · exact ((hr.trans (.one (st' := beginD d r.1) (.enter (.derived d r.1.nr) .plain) rfl rfl nofun)).trans (ih _ _)).trans
            (.one (.leave _) rfl rfl nofun)
        · exact hr.trans (.same rfl rfl)
  | check c ps =>
    cases ps with
    | nil => exact .refl _
    | cons p ps =>
      simp only [body]
      split
      · next k _ =>
        refine n_then (ih (.update c k) st) (fun _ s => ?_)
        split
        · exact ih _ _
        · exact .refl _
      · split
        · exact ih _ _
        · exact .refl _
  | runE c e =>
    simp only [body]
    refine n_then ((N.same (st := st) (st' := clearKids e st) rfl rfl).trans (ih _ _)) (fun _ s => ?_)
    refine n_then (ih _ _) (fun _ s => ?_)
    split
    · exact .refl _
    · exact ih _ _
  | runF c e =>
    simp only [body]
    have h1 := (N.one (st := st) (st' := beginE e st) (.enter (.effect e st.nr) .plain) rfl rfl nofun).trans
      (ih (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) _)
    have h2 := fun r => h1.snoc (c := endE e st.acc (st.effs e).running r _) (.leave (endOf r)) rfl rfl nofun
    split
    · exact h2 _
    · split
      · exact (h2 _).trans (ih _ _)
      · exact h2 _
  | mk c kind fn =>
    simp only [body]
    split
    · exact .refl _
    · split
      · exact .refl _
      · split
        · exact n_newEff c kind fn st
        · have h1 := (n_newEff c kind fn st).trans (ih (.runF c st.ne) _)
          split
          · exact h1
          · exact n_then (h1.trans (ih _ _)) (fun _ _ => .refl _)
  | destroy c e =>
    simp only [body]
    split
    · exact .refl _
    · exact n_then ((N.same (st := st) (st' := kill e st) rfl rfl).trans (ih _ _)) (fun _ _ => ih _ _)
  | destroyL c es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]
      split
      · exact ih _ _
      · exact n_then (ih _ _) (fun _ _ => ih _ _)
  | tear c e =>
    simp only [body]
    split
    · exact .refl _
    · exact ((N.one (st := st) (st' := beginT e c.ae st) (.enter (.teardown e c.ae) .teardown) rfl rfl nofun).trans (ih _ _)).trans
        (.one (.leave _) rfl rfl nofun)
  | visit u es =>
    cases es with
    | nil => exact .refl _
    | cons e es =>
      simp only [body]
      split
      · exact ih _ _
      · split
        · exact n_then (ih _ _) (fun _ _ => ih _ _)
        · refine n_then (ih _ _) (fun o s => ?_)
          split
          · exact n_then (ih _ _) (fun _ _ => ih _ _)
          · exact ih _ _
  | loop =>
    simp only [body]
    refine n_then (ih _ _) (fun _ s => n_then (ih _ _) (fun _ s => ?_))
    split
    · exact .refl _
    · exact ih _ _
  | flush sync =>
    simp only [body]
    have h1 := (N.one (st := st) (st' := { st with armed := false }.emit (.enter (.flush sync) .plain)) (.enter (.flush sync) .plain) rfl rfl nofun).trans
      (ih .loop _)
    split
    · exact h1.snoc (.leave _) rfl rfl nofun
    · exact h1.snoc (.leave _) rfl rfl nofun

end

theorem go_n : ∀ (n : Nat) (t : Task) (st : St), N st (go n t st).1
  | 0, _, _ => .same rfl rfl
  | n + 1, t, st => body_n (go_n n) t st

/-! ### Views: the versions that were read, and the runs of an effect -/

/-- No read is of a later version than the current one. -/
structure Past (v : View) : Prop where
  last : ∀ e, ∀ x ∈ v.last e, x.2 ≤ v.writes x.1
  stack : ∀ f ∈ v.stack, ∀ x ∈ f.reads, x.2 ≤ v.writes x.1

theorem frame_reads (v : View) (f : Fr) : (v.frame f).reads = [] := by cases f <;> rfl

theorem vstep_writes (v : View) (ev : Ev) (s : Sig) : v.writes s ≤ (vstep v ev).writes s := by
  cases ev with
  | enter f c => cases f <;> exact Nat.le_refl _
  | leave x =>
    simp only [vstep]; split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  | made s => cases s <;> exact Nat.le_refl _
  | wrote s' =>
    simp only [vstep, upd]; split
    · next h => rw [h]; exact Nat.le_succ _
    · exact Nat.le_refl _
  | work w => simp only [vstep]; split <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem after_writes (l : List Ev) : ∀ (v : View) (s : Sig), v.writes s ≤ (v.after l).writes s := by
  induction l with
  | nil => exact fun _ _ => Nat.le_refl _
  | cons ev l ih => exact fun v s => Nat.le_trans (vstep_writes v ev s) (ih (vstep v ev) s)

theorem Past.step {v : View} (h : Past v) (ev : Ev) : Past (vstep v ev) := by
  have old : ∀ x : Rd, x.2 ≤ v.writes x.1 → x.2 ≤ (vstep v ev).writes x.1 := fun x hx =>
    Nat.le_trans hx (vstep_writes v ev x.1)
  -- only `leave`, `madeE` and `read` change the reads
  have keep : (vstep v ev).last = v.last → (vstep v ev).stack = v.stack → Past (vstep v ev) := fun h1 h2 =>
    ⟨fun e x hx => old x (h.last e x (h1 ▸ hx)), fun f hf x hx => old x (h.stack f (h2 ▸ hf) x hx)⟩
  cases ev with
  | enter f c =>
    refine ⟨fun e x hx => old x (h.last e x ?_), fun g hg x hx => ?_⟩
    · cases f <;> exact hx
    · rw [vstep_enter_stack] at hg
      cases hg with
      | head => rw [frame_reads] at hx; cases hx
      | tail _ hg => exact old x (h.stack g hg x hx)
  | leave r =>
    cases hs : v.stack with
    | nil => exact keep (by simp only [vstep, hs]) (by simp only [vstep, hs])
    | cons f fs =>
      refine ⟨fun e x hx => old x ?_, fun g hg x hx => old x (h.stack g ?_ x hx)⟩
      · simp only [vstep, hs] at hx
        split at hx
        · simp only [upd] at hx
          split at hx
          · exact h.stack f (by rw [hs]; exact .head _) x hx
          · exact h.last e x hx
        · exact h.last e x hx
      · rw [vstep_leave_stack hs] at hg; rw [hs]; exact .tail _ hg
  | made s => exact keep (by cases s <;> rfl) (by cases s <;> rfl)
  | madeE e k =>
    refine ⟨fun e' x hx => old x ?_, fun f hf x hx => old x (h.stack f hf x hx)⟩
    simp only [vstep, upd] at hx
    split at hx
    · cases hx
    · exact h.last e' x hx
  | read s =>
    refine ⟨fun e x hx => h.last e x hx, fun f hf x hx => ?_⟩
    simp only [vstep] at hf
    split at hf
    · cases hs : v.stack with
      | nil => rw [hs] at hf; cases hf
      | cons g gs =>
        rw [hs] at hf
        cases hf with
        | head =>
          rcases List.mem_append.mp hx with hx | hx
          · exact h.stack g (by rw [hs]; exact .head _) x hx
          · cases List.mem_singleton.mp hx
            cases s with
            | der d => exact Nat.zero_le _
            | _ => exact Nat.le_refl _
        | tail _ hf => exact h.stack f (by rw [hs]; exact .tail _ hf) x hx
    · exact h.stack f hf x hx
  | work w => exact keep (by simp only [vstep]; split <;> rfl) (by simp only [vstep]; split <;> rfl)
  | _ => exact keep rfl rfl

theorem past_view (l : List Ev) : Past (view l) := by
  have : ∀ (l : List Ev) (v : View), Past v → Past (v.after l) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons ev l ih => exact fun v h => ih (vstep v ev) (h.step ev)
  exact this l {} ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- If no run of effect `e` is in progress, and `e` is neither created nor called, its last run stays the same. -/
theorem no_run_last {e : Nat} : ∀ (l : List Ev) (v : View), (∀ f ∈ v.stack, ∀ r, f.fr ≠ .effect e r) →
    (∀ k, .madeE e k ∉ l) → (∀ r c, .enter (.effect e r) c ∉ l) → (v.after l).last e = v.last e
  | [], _, _, _, _ => rfl
  | ev :: l, v, h1, h2, h3 => by
    have h4 : (∀ f ∈ (vstep v ev).stack, ∀ r, f.fr ≠ .effect e r) ∧ (vstep v ev).last e = v.last e := by
      cases ev with
      | enter f c =>
        refine ⟨fun g hg r => ?_, by cases f <;> rfl⟩
        rw [vstep_enter_stack] at hg
        cases hg with
        | head =>
          rw [frame_fr]
          intro hh; subst hh; exact h3 r c (.head _)
        | tail _ hg => exact h1 g hg r
      | leave r =>
        cases hs : v.stack with
        | nil => simp only [vstep, hs]; exact ⟨nofun, trivial⟩
        | cons f fs =>
          refine ⟨fun g hg => h1 g ?_, ?_⟩
          · rw [vstep_leave_stack hs] at hg; rw [hs]; exact .tail _ hg
          · have hf := h1 f (by rw [hs]; exact .head _)
            simp only [vstep, hs]
            split
            · next e' r' hh =>
              have : e ≠ e' := fun h => hf r' (h ▸ hh)
              simp only [upd, this, ite_false]
            · rfl
      | madeE e' k =>
        have : e ≠ e' := fun h => h2 k (by rw [h]; exact .head _)
        exact ⟨h1, by simp only [vstep, upd, this, ite_false]⟩
      | read s =>
        refine ⟨fun g hg => ?_, rfl⟩
        simp only [vstep] at hg
        split at hg
        · cases hs : v.stack with
          | nil => rw [hs] at hg; cases hg
          | cons f fs =>
            rw [hs] at hg
            cases hg with
            | head => exact h1 f (by rw [hs]; exact .head _)
            | tail _ hg => exact h1 g (by rw [hs]; exact .tail _ hg)
        · exact h1 g hg
      | made s => cases s <;> exact ⟨h1, rfl⟩
      | work w => simp only [vstep]; split <;> exact ⟨h1, rfl⟩
      | _ => exact ⟨h1, rfl⟩
    refine (no_run_last l (vstep v ev) h4.1 (fun k hk => h2 k (.tail _ hk)) (fun r c hk => h3 r c (.tail _ hk))).trans h4.2

/-! ### effect.timing.microtask: the effect runs again -/

/-- A changed value puts a flush into the queue, whatever happened before (`Armed` holds in every reachable state, and
  every operation keeps it: `armed_kept`). -/
theorem write_queues {st : St} (h : Armed st) (i : Nat) (v : Prim) : Job.flush ∈ (setSrc i v st).jobs := by
  have hj : (setSrc i v st).jobs = if st.armed then st.jobs else st.jobs ++ [.flush] := rfl
  rw [hj]
  cases ha : st.armed with
  | true => simpa using h ha
  | false => simp

theorem armed_kept {n : Nat} {st : St} (h : Reach n st) : Armed st ∧
    ∀ (m : Nat) (t : Task) (s : St), Armed s → Armed (go m t s).1 ∧ ∃ l, (go m t s).1.jobs = s.jobs ++ l :=
  ⟨(reach_live h).arm, fun m t s hs => ⟨(go_live m t s).1.arm hs, (go_live m t s).1.jobs⟩⟩

/-- effect.timing.microtask: source `i` changed after the last run of effect `e` read it directly, and the microtask of
  the flush is the next one. If this flush throws no exception, it calls the function of `e` again, unless `e` is
  destroyed. (That it throws nothing is said of the same flush from the state in which `bad` is cleared: an earlier flush
  may have thrown.) -/
theorem reruns {n : Nat} {st : St} {js : List Job} (h : Reach n st) (hj : st.jobs = .flush :: js)
    (hb : (step n .job (sb false st)).bad = false) {e i k : Nat} (he : e < st.ne)
    (hs : (.src i, k) ∈ (view st.log).last e) (hw : k ≠ (view st.log).writes (.src i)) :
    ((step n .job st).effs e).dead = true ∨
    ∃ a r c b, (step n .job st).log = st.log ++ (a ++ .enter (.effect e r) c :: b) := by
  have hstep : ∀ b, step n .job (sb b st) = (go n (.flush false) (sb b { st with jobs := js, armed := false })).1.emit
      (.out (outOf (go n (.flush false) (sb b { st with jobs := js, armed := false })).2)) := by
    intro b
    show (match st.jobs with | [] => _ | .flush :: js => _ | .call f :: js => _) = _
    rw [hj]; rfl
  have hstep0 : step n .job st = (go n (.flush false) { st with jobs := js, armed := false }).1.emit
      (.out (outOf (go n (.flush false) { st with jobs := js, armed := false }).2)) := hstep st.bad
  -- the flush leaves nothing to do
  have hset : Settled (step n .job st) := by
    obtain ⟨b1, h1⟩ := go_same n (.flush false) { st with jobs := js, armed := false } false
    have h2 := job_settles (n := n) (st := sb false st) (js := js) hj hb
    rw [hstep, h1] at h2
    rw [hstep0]
    exact settled_same h2 rfl rfl rfl rfl rfl rfl
  have hr' : Reach n (step n .job st) := h.step .job
  -- what it adds to the log
  have hn : N st (step n .job st) := by
    rw [hstep0]
    exact ((N.same (st := st) (st' := { st with jobs := js, armed := false }) rfl rfl).trans (go_n n _ _)).trans (.one (.out _) rfl rfl nofun)
  obtain ⟨es, h1, h2⟩ := hn.log
  cases hd : ((step n .job st).effs e).dead with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    by_cases hx : ∃ r c, Ev.enter (.effect e r) c ∈ es
    · obtain ⟨r, c, hx⟩ := hx
      obtain ⟨a, b, hab⟩ := List.append_of_mem hx
      exact ⟨a, r, c, b, by rw [h1, hab]⟩
    · exfalso
      have hv : (step n .job st).view = (view st.log).after es := by
        show view (step n .job st).log = _
        rw [h1, view_append]
      have hl : (step n .job st).view.last e = (view st.log).last e := by
        rw [hv]
        refine no_run_last es _ ?_ (fun k hk => absurd (h2 e k hk) (Nat.not_le_of_lt he)) (fun r c hk => hx ⟨r, c, hk⟩)
        have : (view st.log).stack = [] := (reach_inv h).2
        rw [this]; exact nofun
      have hi := (reach_inv hr').1
      have hm : (.src i, k) ∈ ((step n .job st).effs e).deps.map Dp.rd := by rw [← hi.last e hd, hl]; exact hs
      obtain ⟨p, hp, hq⟩ := List.mem_map.mp hm
      have hf : ∀ p ∈ ((step n .job st).effs e).deps, Fresh (step n .job st) p := by
        rcases hset e (Nat.lt_of_lt_of_le he hn.ne) with h3 | h3 | h3
        · rw [hd] at h3; cases h3
        · rw [(reach_live hr').run e] at h3; cases h3
        · exact h3.2
      have hver := (hf p hp).ver
      have hwr : (step n .job st).view.writes (.src i) = (step n .job st).ver (.src i) := congrArg Prod.snd (hi.rd (.src i))
      have hk : k = (step n .job st).view.writes (.src i) := by
        rw [hwr]
        cases p with
        | mk s v =>
          simp only [Dp.rd, Prod.mk.injEq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          exact hver.symm
      have h3 : k ≤ (view st.log).writes (.src i) := (past_view st.log).last e _ hs
      have h4 : (view st.log).writes (.src i) ≤ k := by rw [hk, hv]; exact after_writes es _ _
      exact hw (Nat.le_antisymm h3 h4)

/-! ### effect.deps.sync: what is not a dependency does not run the effect -/

/-- Dependency `p` uses source `i`: it is the source, or a derived that read, in its last evaluation, a signal that uses it. -/
inductive Uses (st : St) (i : Nat) : Dp → Prop
  | src {p : Dp} : p.sig = .src i → Uses st i p
  | der {p q : Dp} {d : Nat} : p.sig = .der d → q ∈ (st.ders d).deps → Uses st i q → Uses st i p

theorem fresh_setSrc {st : St} {i : Nat} (v : Prim) : ∀ {n : Nat} {p : Dp}, ¬ Uses st i p → FreshN st n p →
    FreshN (setSrc i v st) n p
  | 0, _, _, h => h.elim
  | n + 1, p, hu, h => by
    refine ⟨?_, fun d hd => ?_⟩
    · have hne : p.sig ≠ .src i := fun hh => hu (.src hh)
      show upd st.ver (.src i) _ p.sig = _
      rw [upd_ne hne]; exact h.1
    · obtain ⟨a, b, c, e⟩ := h.2 d hd
      exact ⟨a, b, c, fun q hq => fresh_setSrc v (fun hh => hu (.der hd hq hh)) (e q hq)⟩

/-- An effect that is up to date is passed over by a flush: neither it nor anything else runs in its turn. -/
theorem fresh_not_run (n : Nat) (u : Bool) (e : Nat) (es : List Nat) (st : St) (h1 : (st.effs e).pending = false)
    (h2 : ∀ p ∈ (st.effs e).deps, Fresh st p) (hb : (go n (.check .top (st.effs e).deps) st).1.bad = false) :
    go (n + 1) (.visit u (e :: es)) st = go n (.visit u es) st := by
  show body (go n) _ _ = _
  simp only [body]
  split
  · rfl
  · rcases (go_live n (.check .top (st.effs e).deps) st).2.2.2.2 h2 with h3 | h3
    · rw [h3] at hb; cases hb
    · rw [h1, h3]; rfl

/-- effect.deps.sync: a write to source `i` that no dependency of `e` uses (for example a source that only code after an
  `await`, a callback or a teardown function of `e` reads: `deps_sync`) does not run `e`: when it had nothing to do
  before the write, it is up to date after it, and the flush passes over it. -/
theorem not_dependency (n : Nat) (u : Bool) (e : Nat) (es : List Nat) (st : St) (i : Nat) (v : Prim)
    (h1 : (st.effs e).pending = false) (h2 : ∀ p ∈ (st.effs e).deps, Fresh st p)
    (h3 : ∀ p ∈ (st.effs e).deps, ¬ Uses st i p)
    (hb : (go n (.check .top (st.effs e).deps) (setSrc i v st)).1.bad = false) :
    EffOk (setSrc i v st) e ∧
    go (n + 1) (.visit u (e :: es)) (setSrc i v st) = go n (.visit u es) (setSrc i v st) := by
  have hf : ∀ p ∈ (st.effs e).deps, Fresh (setSrc i v st) p := fun p hp => by
    obtain ⟨m, hm⟩ := h2 p hp
    exact ⟨m, fresh_setSrc v (h3 p hp) hm⟩
  exact ⟨.inr (.inr ⟨h1, hf⟩), fresh_not_run n u e es (setSrc i v st) h1 hf hb⟩

/-! ### effect.not-callable: from the call to the end of the run -/

/-- Whether a `$effect` call throws, and what, does not depend on its argument, in any context. -/
theorem create_same (n : Nat) (c : Ctx) (fn fn' : Val) (st : St) :
    (go n (.mk c .user fn) st).2 = (go n (.mk c .user fn') st).2 := by
  cases n with
  | zero => rfl
  | succ n =>
    show (body (go n) _ _).2 = (body (go n) _ _).2
    simp only [body]
    split
    · rfl
    · split
      · rfl
      · rfl

/-- The new effect waits for a flush, with the value as its function, no children and no teardown function. -/
theorem create_waits (c : Ctx) (fn : Val) (st : St) (h : ∀ p, c.ae = some p → p < st.ne) :
    ((newEff c .user fn st).effs st.ne) = { kind := .user, fn := fn, bnd := curB c st, pending := true } := by
  cases ha : c.ae with
  | none =>
    simp only [newEff, addKid, ha]
    show upd st.effs st.ne _ st.ne = _
    rw [upd_same]; simp [newER]
  | some p =>
    have hp : st.ne ≠ p := Nat.ne_of_gt (h p ha)
    simp only [newEff, addKid, ha]
    show upd (upd st.effs st.ne _) p _ st.ne = _
    rw [upd_ne hp, upd_same]; simp [newER]

/-- effect.not-callable: when the flush comes to an effect that waits for its first run (`create_waits`) and whose
  function is not callable, the run throws a `TypeError`, and the exception ends the phase of the flush: the effects
  after it (`es`) do not run. `loop_throws` and `flushSync_throws` take it from there. -/
theorem not_callable_visit (n : Nat) (e : Nat) (es : List Nat) (st : St) {p : Prim} (h1 : (st.effs e).fn = .prim p)
    (h2 : (st.effs e).pending = true) (h3 : (st.effs e).dead = false) (h4 : (st.effs e).running = false)
    (h5 : (st.effs e).kids = []) (h6 : (st.effs e).td = none) (h7 : (st.effs e).kind = .user) :
    ∃ st1, go (n + 4) (.visit true (e :: es)) st = (st1, .error .typeError) ∧
      st1.log = st.log ++ [.enter (.effect e st.nr) .plain, .leave (.threw .typeError)] := by
  have hc : (clearKids e st).effs e = { st.effs e with kids := [] } := upd_same _ _ _
  have hr : go (n + 3) (.runE .top e) st = (endE e st.acc false (.error .typeError) (beginE e (clearKids e st)), .error .typeError) := by
    have a : go (n + 2) (.destroyL { Ctx.top with ae := some e } (st.effs e).kids) (clearKids e st) =
        (clearKids e st, .ok .unit) := by rw [h5]; rfl
    have b : go (n + 2) (.tear { Ctx.top with ae := some e } e) (clearKids e st) = (clearKids e st, .ok .unit) := by
      show body _ _ _ = _
      simp only [body, hc, h6]
    have d : go (n + 2) (.runF .top e) (clearKids e st) =
        (endE e st.acc false (.error .typeError) (beginE e (clearKids e st)), .error .typeError) := by
      have := not_callable_run n .top e (clearKids e st) (p := p) (by rw [hc]; exact h1)
      rw [this, hc, h4]; rfl
    show body (go (n + 2)) _ _ = _
    simp only [body, a, b, andThen, hc, h3, d]; rfl
  exact ⟨_, visit_throws (n + 3) true e es st h3 (by simp [h7]) h4 h2 hr, by simp [endE, beginE, clearKids, St.emit, St.setE, endOf]⟩

/-! ### The hypotheses can be satisfied -/

namespace Examples

/-- An earlier flush threw a `TypeError` (`bad`), and then the dependency of another effect changed: the flush runs it. -/
def progT : Prog := .mkEff .root (f (.mkEff .user (.prim .undef) fun _ => done)) fun _ => .flushSync fun _ => done
def stT : St := steps 60 [.run progA, .job, .run progT, .job, .run writeA] init
example : stT.bad = true ∧ (step 60 .job (sb false stT)).bad = false ∧ 1 < stT.ne ∧
    (.src 0, 0) ∈ (view stT.log).last 1 ∧ 0 ≠ (view stT.log).writes (.src 0) ∧
    stT.jobs.length = 1 := by decide +kernel
example : stT.jobs = [.flush] := rfl
/-- `not_dependency`: the effect of `progL` reads source 1 after an `await`. -/
def stL : St := steps 40 [.run progL, .job, .job] init
example : (stL.effs 1).pending = false ∧ (stL.effs 1).deps = [⟨.src 0, 0⟩] ∧
    (go 40 (.check .top (stL.effs 1).deps) (setSrc 1 (.num 5) stL)).1.bad = false := by decide +kernel
example : ∀ p ∈ (stL.effs 1).deps, Fresh stL p ∧ ¬ Uses stL 1 p := by
  have hd : (stL.effs 1).deps = [⟨.src 0, 0⟩] := by decide +kernel
  intro p hp
  rw [hd] at hp
  cases List.mem_singleton.mp hp
  refine ⟨⟨1, by decide +kernel, fun d h => (nomatch h)⟩, fun h => ?_⟩
  cases h with
  | src h => cases h
  | der h _ _ => cases h

end Examples

end SvelteReactivity.Pkg05DerivedEffects07
