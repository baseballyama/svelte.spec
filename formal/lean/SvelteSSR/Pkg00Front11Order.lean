/-
  Annex D.7 (SvelteSSR), work package 00-front-11: the side effects of a component on the client and their order
  (conformance.runtime.client, sec-effect-ordering, sec-processbatch).

  The declarative side says what happens in a flush as a function of the program, of the sources `S0` that the
  last flush left and of the current sources `S`: `upd` (scripts of new instances, teardowns of removed effects,
  `pre` effects that run again) and `turns` with `uev` (the user effects, those of a child before those of its
  parent). Neither has nodes, dependencies or versions of its own. `trav_ev` and `userEs_ev` prove that the machine
  does exactly this when the effects do not write; `user_order` and `user_sound` are about all effects.
-/
import SvelteSSR.Pkg00Front11Dom

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## The declarative side -/

/-- The effects other than `pre` effects, in the order of the effect tree. -/
def lateEffs (S : Store) (t : Tm) (L : Path) (env : Env) : List Spec := (effs S t L env).filter (·.k != .pre)

/-- `lateEffs` of a fragment. -/
def lateEffsL (S : Store) (ts : List Tm) (L : Path) (i : Nat) (env : Env) : List Spec :=
  (effsL S ts L i env).filter (·.k != .pre)

/-- The teardown functions that the destruction of effects calls (reactivity.effect.teardown). Only with `late`
    have the effects run that are not `pre` effects. -/
def stopsOf (late : Bool) (xs : List Spec) : List Ev :=
  xs.flatMap fun x => if ((x.k == .pre) || late) && (x.td || x.k == .destroy) then [.stop x.t x.l] else []

/-- A `pre` effect in a flush: it runs again, after its teardown, iff something that its function reads for the
    sources `S0` changed (effect.pre.timing, effect.teardown.before-rerun). -/
def prev (S0 S : Store) (x : Spec) : List Ev :=
  if stale S (fnReads S0 x.fn) then stopsOf true [x] ++ .pre x.t x.l :: logsOf (some x.t) S x.fn else []

mutual
/-- What a flush does before the user effects, for the sources `S0` of the last flush and the current ones: in
    document order, the `pre` effects of an instance before the content of its template. If a block changes its
    branch, the new content is created, then the old one is destroyed. An each block creates the items of the new
    keys, then destroys those of the removed keys, then updates the others (sec-reconcileeachitems). -/
def upd (late : Bool) (S0 S : Store) : Tm → Path → Env → List Ev
  | .text _, _, _ => []
  | .el _ _ _ kids, L, env => updL late S0 S kids L 0 env
  | .ifb c a b, L, env =>
    match ((c.close env).eval S0).truthy, ((c.close env).eval S).truthy with
    | true, true => updL late S0 S a (L ++ [0]) 0 env
    | false, false => updL late S0 S b (L ++ [1]) 0 env
    | false, true => logOf S (instsL S a (L ++ [0]) 0 env) ++ stopsOf late (effsL S0 b (L ++ [1]) 0 env)
    | true, false => logOf S (instsL S b (L ++ [1]) 0 env) ++ stopsOf late (effsL S0 a (L ++ [0]) 0 env)
  | .each keyed c body, L, env =>
    let e := c.close env
    let old := keysOf keyed (e.eval S0)
    let ks := keysOf keyed (e.eval S)
    (ks.flatMap fun k => if k ∈ old then [] else logOf S (instsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]))) ++
      (old.flatMap fun k => if k ∈ ks then [] else stopsOf late (effsL S0 body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]))) ++
      (ks.flatMap fun k => if k ∈ old then updL late S0 S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) else [])
  | .comp props script body, L, env =>
    (scriptEffs true L 0 (propEnv env props) script).flatMap (prev S0 S) ++
      updL late S0 S body L 0 (scriptEnv L (propEnv env props) script)

/-- `upd` of a fragment. -/
def updL (late : Bool) (S0 S : Store) : List Tm → Path → Nat → Env → List Ev
  | [], _, _, _ => []
  | t :: ts, L, i, env => upd late S0 S t (L ++ [i]) env ++ updL late S0 S ts L (i + 1) env
end

mutual
/-- The instances that a flush creates. -/
def news (S0 S : Store) : Tm → Path → Env → List Instance
  | .text _, _, _ => []
  | .el _ _ _ kids, L, env => newsL S0 S kids L 0 env
  | .ifb c a b, L, env =>
    match ((c.close env).eval S0).truthy, ((c.close env).eval S).truthy with
    | true, true => newsL S0 S a (L ++ [0]) 0 env
    | false, false => newsL S0 S b (L ++ [1]) 0 env
    | false, true => instsL S a (L ++ [0]) 0 env
    | true, false => instsL S b (L ++ [1]) 0 env
  | .each keyed c body, L, env =>
    let e := c.close env
    (keysOf keyed (e.eval S)).flatMap fun k =>
      if k ∈ keysOf keyed (e.eval S0) then newsL S0 S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])
      else instsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])
  | .comp props script body, L, env => newsL S0 S body L 0 (scriptEnv L (propEnv env props) script)

/-- `news` of a fragment. -/
def newsL (S0 S : Store) : List Tm → Path → Nat → Env → List Instance
  | [], _, _, _ => []
  | t :: ts, L, i, env => news S0 S t (L ++ [i]) env ++ newsL S0 S ts L (i + 1) env
end

mutual
/-- The effects other than `pre` effects in the order in which their turns come in a flush, each with whether it
    has not run yet: the effects of the components in the template of an instance, in document order, then its
    own, in the order of the script (sec-effect-ordering). Those of the new items of an each block come before
    those of the items that stay (reactivity.effect.order-update), unless the batch traverses the tree again before its
    user effects (`re`, sec-processbatch step 5.d). With `late` those that the last flush left have run. -/
def turns (re late : Bool) (S0 S : Store) : Tm → Path → Env → List (Spec × Bool)
  | .text _, _, _ => []
  | .el _ _ _ kids, L, env => turnsL re late S0 S kids L 0 env
  | .ifb c a b, L, env =>
    match ((c.close env).eval S0).truthy, ((c.close env).eval S).truthy with
    | true, true => turnsL re late S0 S a (L ++ [0]) 0 env
    | false, false => turnsL re late S0 S b (L ++ [1]) 0 env
    | false, true => (lateEffsL S a (L ++ [0]) 0 env).map (·, true)
    | true, false => (lateEffsL S b (L ++ [1]) 0 env).map (·, true)
  | .each keyed c body, L, env =>
    let e := c.close env
    if re then (keysOf keyed (e.eval S)).flatMap fun k =>
      if k ∈ keysOf keyed (e.eval S0) then turnsL re late S0 S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])
      else (lateEffsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])).map (·, true)
    else ((keysOf keyed (e.eval S)).flatMap fun k => if k ∈ keysOf keyed (e.eval S0) then []
      else (lateEffsL S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])).map (·, true)) ++
    (keysOf keyed (e.eval S)).flatMap fun k =>
      if k ∈ keysOf keyed (e.eval S0) then turnsL re late S0 S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) else []
  | .comp props script body, L, env =>
    turnsL re late S0 S body L 0 (scriptEnv L (propEnv env props) script) ++
      (scriptEffs false L 0 (propEnv env props) script).map (·, !late)

/-- `turns` of a fragment. -/
def turnsL (re late : Bool) (S0 S : Store) : List Tm → Path → Nat → Env → List (Spec × Bool)
  | [], _, _, _ => []
  | t :: ts, L, i, env => turns re late S0 S t (L ++ [i]) env ++ turnsL re late S0 S ts L (i + 1) env
end

/-- What the function of an effect that has run depends on: only a `$effect` has dependencies. -/
def Spec.sees (x : Spec) (S : Store) : List Dep := if x.k = .user then fnReads S x.fn else []

/-- The dependencies of the user effects after a flush (`late`) in which they saw the sources `S0`, or after `mount`. -/
def readsAt (late : Bool) (S0 : Store) (x : Spec) : List Dep := if late then x.sees S0 else []

mutual
/-- Whether an effect that the last flush left in a template node read the variable of the item `k` of the each block
    without keys over `e`, which has another value for `S`. `rd` are the dependencies of the last run of each
    user effect. -/
def used (rd : Spec → List Dep) (S0 S : Store) (e : CE) (k : Nat) : Tm → Path → Env → Bool
  | .text x, _, env => ((x.close env).reads S0).any (·.renewed S e k)
  | .el _ as _ kids, L, env =>
    as.any (fun a => ((a.2.close env).reads S0).any (·.renewed S e k)) || usedL rd S0 S e k kids L 0 env
  | .ifb c a b, L, env =>
    if ((c.close env).eval S0).truthy then usedL rd S0 S e k a (L ++ [0]) 0 env
    else usedL rd S0 S e k b (L ++ [1]) 0 env
  | .each keyed c body, L, env =>
    (keysOf keyed ((c.close env).eval S0)).any fun j =>
      usedL rd S0 S e k body (L ++ [j]) 0 (env ++ [itemOf L keyed (c.close env) j])
  | .comp props script body, L, env =>
    usedL rd S0 S e k body L 0 (scriptEnv L (propEnv env props) script) ||
      (scriptEffs false L 0 (propEnv env props) script).any fun x => (rd x).any (·.renewed S e k)

/-- `used` for some node of a fragment. -/
def usedL (rd : Spec → List Dep) (S0 S : Store) (e : CE) (k : Nat) : List Tm → Path → Nat → Env → Bool
  | [], _, _, _ => false
  | t :: ts, L, i, env => used rd S0 S e k t (L ++ [i]) env || usedL rd S0 S e k ts L (i + 1) env
end

mutual
/-- Whether the batch traverses the tree again before its user effects (sec-processbatch step 5.d): an each block without
    keys that stays gives another value to the variable of an item that stays, and an effect of the item has
    read it. `S` are the sources when the flush starts. -/
def redo (rd : Spec → List Dep) (S0 S : Store) : Tm → Path → Env → Bool
  | .text _, _, _ => false
  | .el _ _ _ kids, L, env => redoL rd S0 S kids L 0 env
  | .ifb c a b, L, env =>
    match ((c.close env).eval S0).truthy, ((c.close env).eval S).truthy with
    | true, true => redoL rd S0 S a (L ++ [0]) 0 env
    | false, false => redoL rd S0 S b (L ++ [1]) 0 env
    | _, _ => false
  | .each keyed c body, L, env =>
    let e := c.close env
    (keysOf keyed (e.eval S0)).any fun k => (keysOf keyed (e.eval S)).contains k &&
      ((!keyed && usedL rd S0 S e k body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])) ||
        redoL rd S0 S body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]))
  | .comp props script body, L, env => redoL rd S0 S body L 0 (scriptEnv L (propEnv env props) script)

/-- `redo` for some node of a fragment. -/
def redoL (rd : Spec → List Dep) (S0 S : Store) : List Tm → Path → Nat → Env → Bool
  | [], _, _, _ => false
  | t :: ts, L, i, env => redo rd S0 S t (L ++ [i]) env || redoL rd S0 S ts L (i + 1) env
end

/-- What an effect does at its turn, with the document `d`: at its first turn it runs (`onDestroy` waits for the
    destruction); later a `$effect` runs again, after its teardown, iff something that its function reads for the
    sources `S0` changed (sec-runusereffects, effect.teardown.before-rerun, lifecycle.onmount.untracked). -/
def uev (S0 S : Store) (d : List (DNode Unit)) (x : Spec × Bool) : List Ev :=
  if x.1.k = .destroy then []
  else if x.2 then .run x.1.t x.1.l d :: logsOf (some x.1.t) S x.1.fn
  else if x.1.k = .user ∧ stale S (fnReads S0 x.1.fn) = true then
    stopsOf true [x.1] ++ .run x.1.t x.1.l d :: logsOf (some x.1.t) S x.1.fn
  else []

/-! ## Effects that do not write -/

/-- The statement is no assignment. -/
def Act.quiet : Act → Bool
  | .set .. => false
  | _ => true

/-- The functions of the effects of the statement assign nothing. -/
def Stmt.quiet : Stmt → Bool
  | .eff _ _ fn _ => fn.all Act.quiet
  | _ => true

mutual
/-- No effect of a template node assigns a variable. The handlers of events may. -/
def Tm.quiet : Tm → Bool
  | .text _ => true
  | .el _ _ _ kids => quietL kids
  | .ifb _ a b => quietL a && quietL b
  | .each _ _ body => quietL body
  | .comp _ script body => script.all Stmt.quiet && quietL body

/-- `Tm.quiet` of a fragment. -/
def quietL : List Tm → Bool
  | [] => true
  | t :: ts => t.quiet && quietL ts
end

/-- A function without assignments. -/
def Quiet (fn : List CAct) : Prop := ∀ a ∈ fn, ∀ s e, a ≠ .set s e

theorem runActs_noset (t : Option Tag) (w : Bool) (S : Store) : ∀ {fn : List CAct}, Quiet fn →
    runActs t w fn S = (S, logsOf t S fn, fnReads S fn)
  | [], _ => rfl
  | .log l e :: as, h => by
    simp [runActs, runActs_noset t w S (fn := as) fun a ha => h a (List.mem_cons_of_mem _ ha), logsOf, fnReads]
  | .set s e :: as, h => absurd rfl (h _ List.mem_cons_self s e)
  | .skip :: as, h => by
    simp [runActs, runActs_noset t w S (fn := as) fun a ha => h a (List.mem_cons_of_mem _ ha), logsOf, fnReads]

theorem quiet_close {env : Env} {fn : List Act} (h : fn.all Act.quiet = true) : Quiet (fn.map (Act.close env)) := by
  intro a ha s e
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have := List.all_eq_true.mp h b hb
  cases b with
  | log l e => simp [Act.close]
  | set x e => simp [Act.quiet] at this

theorem quiet_script {pre : Bool} {L : Path} : ∀ {ss : List Stmt} {j : Nat} {env : Env}, ss.all Stmt.quiet = true →
    ∀ x ∈ scriptEffs pre L j env ss, Quiet x.fn
  | [], _, _, _, x, hx => by simp [scriptEffs] at hx
  | s :: ss, j, env, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [scriptEffs, List.mem_append] at hx
    rcases hx with hx | hx
    · cases s with
      | eff k l fn td =>
        simp only at hx
        split at hx
        · cases List.mem_singleton.mp hx
          exact quiet_close h.1
        · cases hx
      | _ => simp at hx
    · exact quiet_script h.2 x hx

mutual
theorem quiet_effs (S : Store) : ∀ (t : Tm) (L : Path) (env : Env), t.quiet = true → ∀ x ∈ effs S t L env, Quiet x.fn
  | .text _, _, _, _, x, hx => by simp [effs] at hx
  | .el _ _ _ kids, L, env, h, x, hx => quiet_effsL S kids L 0 env (by simpa [Tm.quiet] using h) x (by simpa [effs] using hx)
  | .ifb c a b, L, env, h, x, hx => by
    simp only [Tm.quiet, Bool.and_eq_true] at h
    simp only [effs] at hx
    split at hx
    · exact quiet_effsL S a _ 0 env h.1 x hx
    · exact quiet_effsL S b _ 0 env h.2 x hx
  | .each keyed c body, L, env, h, x, hx => by
    simp only [effs, List.mem_flatMap] at hx
    obtain ⟨k, _, hx⟩ := hx
    exact quiet_effsL S body _ 0 _ (by simpa [Tm.quiet] using h) x hx
  | .comp props script body, L, env, h, x, hx => by
    simp only [Tm.quiet, Bool.and_eq_true] at h
    simp only [effs, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact quiet_script h.1 x hx
    · exact quiet_effsL S body L 0 _ h.2 x hx
    · exact quiet_script h.1 x hx

theorem quiet_effsL (S : Store) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env), quietL ts = true →
    ∀ x ∈ effsL S ts L i env, Quiet x.fn
  | [], _, _, _, _, x, hx => by simp [effsL] at hx
  | t :: ts, L, i, env, h, x, hx => by
    simp only [quietL, Bool.and_eq_true] at h
    simp only [effsL, List.mem_append] at hx
    rcases hx with hx | hx
    · exact quiet_effs S t _ env h.1 x hx
    · exact quiet_effsL S ts L (i + 1) env h.2 x hx
end

/-! ## The effects of a tree -/

mutual
/-- The user effects, `onMount` and `onDestroy` callbacks of a node, in tree order. -/
def lateN : Node → List ENode
  | .text .. => []
  | .el _ _ _ kids => lateL kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => lateL kids
  | .each _ _ _ _ _ _ _ _ items => lateL items
  | .item _ _ _ kids => lateL kids
  | .inst _ _ _ tpl lates => lateL tpl ++ lates

/-- `lateN` of a list. -/
def lateL : List Node → List ENode
  | [] => []
  | n :: ns => lateN n ++ lateL ns
end

mutual
/-- The effects of `lateN` in the order in which they take their turns: those of new items first, unless `re`. -/
def queueN (re : Bool) : Node → List ENode
  | .text .. => []
  | .el _ _ _ kids => queueL re kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => queueL re kids
  | .each _ _ _ _ _ _ _ _ items => if re then queueL re items else queueI re true items ++ queueI re false items
  | .item _ _ _ kids => queueL re kids
  | .inst _ _ _ tpl lates => queueL re tpl ++ lates

/-- `queueN` of a list. -/
def queueL (re : Bool) : List Node → List ENode
  | [] => []
  | n :: ns => queueN re n ++ queueL re ns

/-- `queueN` of the new items (`b`) or of the others. -/
def queueI (re b : Bool) : List Node → List ENode
  | [] => []
  | n :: ns => (if n.isNew = b then queueN re n else []) ++ queueI re b ns
end

mutual
/-- The turns are those of the effects of the tree. -/
theorem queue_mem (re : Bool) : ∀ (n : Node) (x : ENode), x ∈ queueN re n ↔ x ∈ lateN n
  | .text .., _ => .rfl
  | .el _ _ _ kids, x => queue_memL re kids x
  | .ifb _ _ _ _ _ _ _ _ _ kids, x => queue_memL re kids x
  | .each _ _ _ _ _ _ _ _ items, x => by
    simp only [queueN, lateN]
    split
    · exact queue_memL re items x
    · simp only [List.mem_append]; exact queue_memI re items x
  | .item _ _ _ kids, x => queue_memL re kids x
  | .inst _ _ _ tpl lates, x => by simp only [queueN, lateN, List.mem_append, queue_memL re tpl x]

theorem queue_memL (re : Bool) : ∀ (ns : List Node) (x : ENode), x ∈ queueL re ns ↔ x ∈ lateL ns
  | [], _ => .rfl
  | n :: ns, x => by simp only [queueL, lateL, List.mem_append, queue_mem re n x, queue_memL re ns x]

theorem queue_memI (re : Bool) : ∀ (ns : List Node) (x : ENode), (x ∈ queueI re true ns ∨ x ∈ queueI re false ns) ↔ x ∈ lateL ns
  | [], _ => by simp [queueI, lateL]
  | n :: ns, x => by
    have h1 := queue_mem re n x
    have h2 := queue_memI re ns x
    simp only [queueI, lateL, List.mem_append, ← h1, ← h2]
    cases n.isNew <;> simp <;> grind
end

mutual
theorem queue_late : ∀ n : Node, queueN true n = lateN n
  | .text .. => rfl
  | .el _ _ _ kids => queue_lateL kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => queue_lateL kids
  | .each _ _ _ _ _ _ _ _ items => by simp only [queueN, lateN, ite_true, queue_lateL items]
  | .item _ _ _ kids => queue_lateL kids
  | .inst _ _ _ tpl lates => by simp only [queueN, lateN, queue_lateL tpl]

theorem queue_lateL : ∀ ns : List Node, queueL true ns = lateL ns
  | [] => rfl
  | n :: ns => by simp only [queueL, lateL, queue_late n, queue_lateL ns]
end

mutual
theorem calm_queue : ∀ n : Node, queueN false (calm n) = lateN n
  | .text .. => rfl
  | .el _ _ _ kids => calm_queueL kids
  | .ifb _ _ _ _ _ _ _ _ _ kids => calm_queueL kids
  | .each _ _ _ _ _ _ _ _ items => by simp only [calm, queueN, lateN, Bool.false_eq_true, ite_false, calm_queueI items, List.nil_append]
  | .item _ _ _ kids => calm_queueL kids
  | .inst _ _ _ tpl lates => by simp only [calm, queueN, lateN, calm_queueL tpl]

theorem calm_queueL : ∀ ns : List Node, queueL false (calmL ns) = lateL ns
  | [] => rfl
  | n :: ns => by simp only [calmL, queueL, lateL, calm_queue n, calm_queueL ns]

theorem calm_queueI : ∀ ns : List Node, queueI false true (calmL ns) = [] ∧ queueI false false (calmL ns) = lateL ns
  | [] => ⟨rfl, rfl⟩
  | n :: ns => by
    have h : (calm n).isNew = false := by cases n <;> rfl
    simp only [calmL, queueI, lateL, h, calm_queue n, calm_queueI ns, Bool.false_eq_true, ite_false, ite_true, List.nil_append,
      and_self]
end

/-- The user effects of the tree that `batch` gives to `user`. -/
theorem calm_if (re : Bool) (n : Node) : queueN false (if re then calm n else n) = queueN re n := by
  cases re
  · rfl
  · exact (calm_queue n).trans (queue_late n).symm

theorem lateL_flat : ∀ ns : List Node, lateL ns = ns.flatMap lateN
  | [] => rfl
  | n :: ns => by simp [lateL, lateL_flat ns]

theorem stopL_flat : ∀ ns : List Node, stopL ns = ns.flatMap stopN
  | [] => rfl
  | n :: ns => by simp [stopL, stopL_flat ns]

theorem All2.append {α β : Type} {R : α → β → Prop} {as as' : List α} {bs bs' : List β} (h : All2 R as bs)
    (h' : All2 R as' bs') : All2 R (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem All2.flat2 {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    {as : List α} {bs : List β} (h : All2 R as bs) : (∀ a ∈ as, ∀ b ∈ bs, R a b → All2 Q (f a) (g b)) →
    All2 Q (as.flatMap f) (bs.flatMap g) := by
  induction h with
  | nil => exact fun _ => .nil
  | cons h _ ih =>
    exact fun hf => (hf _ List.mem_cons_self _ List.mem_cons_self h).append
      (ih fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem All2.map_left {α α' β : Type} {R : α' → β → Prop} {f : α → α'} {as : List α} {bs : List β}
    (h : All2 (fun a b => R (f a) b) as bs) : All2 R (as.map f) bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem scriptEffs_k {pre : Bool} {L : Path} : ∀ {ss : List Stmt} {j : Nat} {env : Env},
    ∀ x ∈ scriptEffs pre L j env ss, (x.k == .pre) = pre
  | [], _, _, x, hx => by simp [scriptEffs] at hx
  | s :: ss, j, env, x, hx => by
    simp only [scriptEffs, List.mem_append] at hx
    rcases hx with hx | hx
    · cases s with
      | eff k l fn td =>
        simp only at hx
        split at hx
        · rename_i h
          cases List.mem_singleton.mp hx
          simpa [specOf] using h
        · cases hx
      | _ => simp at hx
    · exact scriptEffs_k x hx

theorem late_script {pre : Bool} {L : Path} {ss : List Stmt} {j : Nat} {env : Env} :
    (scriptEffs pre L j env ss).filter (·.k != .pre) = if pre then [] else scriptEffs pre L j env ss := by
  cases pre
  · refine List.filter_eq_self.mpr fun x hx => ?_
    have := scriptEffs_k x hx
    simp only [bne, this, Bool.not_false]
  · refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    have := scriptEffs_k x hx
    simp only [bne, this, Bool.not_true, Bool.false_eq_true, not_false_eq_true]

mutual
/-- The effects of a tree whose blocks show the content for `S` are those of the program for `S`, in the same
    order. -/
theorem late_ok {K : Seen} {S : Store} (hK : ∀ ds e v, K.e ds e v → v = e.eval S) :
    ∀ (t : Tm) (L : Path) (env : Env) (n : Node), Rep K t L env n → All2 (RepE K) (lateEffs S t L env) (lateN n)
  | .text e, L, env, n, h => by cases n <;> simp only [Rep] at h; exact .nil
  | .el tag as click kids, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    exact late_okL hK kids L 0 env _ h.2.2.2
  | .ifb c a b, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    rename_i on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    rw [hK _ _ _ h1] at h2
    simp only [lateEffs, effs, ← h2, lateN]
    cases on
    · exact late_okL hK b _ 0 env _ (h4 rfl)
    · exact late_okL hK a _ 0 env _ (h3 rfl)
  | .each keyed c body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    simp only [lateEffs, effs, ← hK _ _ _ h1, lateN, lateL_flat, List.filter_flatMap]
    refine h2.flat2 fun k _ x _ hx => ?_
    obtain ⟨m, kids, rfl, h⟩ := hx
    exact late_okL hK body _ 0 _ _ h
  | .comp props script body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    simp only [lateEffs, effs, List.filter_append, late_script, ite_true, List.nil_append, Bool.false_eq_true, ite_false, lateN]
    exact (late_okL hK body L 0 _ _ h.2.1).append h.2.2

theorem late_okL {K : Seen} {S : Store} (hK : ∀ ds e v, K.e ds e v → v = e.eval S) :
    ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node), RepL K ts L i env ns →
      All2 (RepE K) (lateEffsL S ts L i env) (lateL ns)
  | [], _, _, _, ns, h => by simp only [RepL] at h; subst h; exact .nil
  | t :: ts, L, i, env, ns, h => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    simp only [lateEffsL, effsL, List.filter_append, lateL]
    exact (late_ok hK t _ env x h1).append (late_okL hK ts L (i + 1) env xs h2)
end

theorem stopsOf_append (late : Bool) (xs ys : List Spec) : stopsOf late (xs ++ ys) = stopsOf late xs ++ stopsOf late ys :=
  List.flatMap_append

theorem stopsOf_flat {α : Type} (late : Bool) (f : α → List Spec) (as : List α) :
    stopsOf late (as.flatMap f) = as.flatMap fun a => stopsOf late (f a) := List.flatMap_assoc

mutual
/-- The destruction of a tree calls the teardowns of the effects of the program that have run, in tree order. -/
theorem stop_ok {K : Seen} {S : Store} {late : Bool} (hK : ∀ ds e v, K.e ds e v → v = e.eval S)
    (hg : ∀ x, K.g x → x.ran = late) : ∀ (t : Tm) (L : Path) (env : Env) (n : Node), Rep K t L env n →
      stopN n = stopsOf late (effs S t L env)
  | .text e, L, env, n, h => by cases n <;> simp only [Rep] at h; rfl
  | .el tag as click kids, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    exact stop_okL hK hg kids L 0 env _ h.2.2.2
  | .ifb c a b, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    rename_i on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    rw [hK _ _ _ h1] at h2
    simp only [effs, ← h2, stopN]
    cases on
    · exact stop_okL hK hg b _ 0 env _ (h4 rfl)
    · exact stop_okL hK hg a _ 0 env _ (h3 rfl)
  | .each keyed c body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    simp only [effs, ← hK _ _ _ h1, stopN, stopL_flat, stopsOf_flat]
    refine (h2.flat fun k _ x _ hx => ?_).symm
    obtain ⟨m, kids, rfl, h⟩ := hx
    exact (stop_okL hK hg body _ 0 _ _ h).symm
  | .comp props script body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    simp only [effs, stopN, stopsOf_append, stop_okL hK hg body L 0 _ _ h.2.1]
    congr 1
    · congr 1
      refine (h.1.flat fun x hx y _ hy => ?_).symm
      obtain ⟨rfl, h2, -, -⟩ := hy
      simp [ENode.stop, h2, scriptEffs_k _ hx]
    · refine (h.2.2.flat fun x hx y _ hy => ?_).symm
      obtain ⟨rfl, h2⟩ := hy
      simp [ENode.stop, hg _ h2, scriptEffs_k _ hx]

theorem stop_okL {K : Seen} {S : Store} {late : Bool} (hK : ∀ ds e v, K.e ds e v → v = e.eval S)
    (hg : ∀ x, K.g x → x.ran = late) : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node),
      RepL K ts L i env ns → stopL ns = stopsOf late (effsL S ts L i env)
  | [], _, _, _, ns, h => by simp only [RepL] at h; subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    simp only [stopL, effsL, stopsOf_append, stop_ok hK hg t _ env x h1, stop_okL hK hg ts L (i + 1) env xs h2]
end

/-! ## The user effects as a list -/

theorem userEs_append (S1 : Store) (d : List (DNode Unit)) : ∀ (xs ys : List ENode) (S : Store),
    userEs S1 d (xs ++ ys) S = ((userEs S1 d ys (userEs S1 d xs S).1).1,
      (userEs S1 d xs S).2.1 ++ (userEs S1 d ys (userEs S1 d xs S).1).2.1,
      (userEs S1 d xs S).2.2 ++ (userEs S1 d ys (userEs S1 d xs S).1).2.2)
  | [], ys, S => by simp [userEs]
  | x :: xs, ys, S => by simp [userEs, userEs_append S1 d xs ys]

theorem user_new (S1 : Store) (d : List (DNode Unit)) (n : Node) (S : Store) : (user S1 d n S).2.2.isNew = n.isNew := by
  cases n <;> rfl

theorem userI_new (S1 : Store) (d : List (DNode Unit)) (b : Bool) : ∀ (ns : List Node) (S : Store),
    (userI S1 d b ns S).2.2.map Node.isNew = ns.map Node.isNew
  | [], _ => rfl
  | n :: ns, S => by
    simp only [userI, List.map_cons, userI_new S1 d b ns]
    split
    · rw [user_new]
    · rfl

theorem merge_queue : ∀ (as bs : List Node), as.map Node.isNew = bs.map Node.isNew →
    queueI false true (mergeI as bs) = queueI false true as ∧ queueI false false (mergeI as bs) = queueI false false bs
  | [], [], _ => ⟨rfl, rfl⟩
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := merge_queue as bs h.2
    simp only [mergeI] at h1 h2
    simp only [mergeI, List.zipWith_cons_cons, queueI, h1, h2]
    cases hb : b.isNew <;> simp [hb, h.1]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

mutual
/-- **The user effects of a tree take their turns one after the other** (sec-runusereffects): what `user` does
    is what `userEs` does with the list `queueN`. -/
theorem user_flat (S1 : Store) (d : List (DNode Unit)) : ∀ (n : Node) (S : Store),
    (user S1 d n S).1 = (userEs S1 d (queueN false n) S).1 ∧ (user S1 d n S).2.1 = (userEs S1 d (queueN false n) S).2.1 ∧
      queueN false (user S1 d n S).2.2 = (userEs S1 d (queueN false n) S).2.2
  | .text .., S => ⟨rfl, rfl, rfl⟩
  | .el _ _ _ kids, S => user_flatL S1 d kids S
  | .ifb _ _ _ _ _ _ _ _ _ kids, S => user_flatL S1 d kids S
  | .each _ _ _ _ _ _ _ _ items, S => by
    obtain ⟨h1, h2, h3⟩ := user_flatI S1 d true items S
    obtain ⟨g1, g2, g3⟩ := user_flatI S1 d false items (userI S1 d true items S).1
    obtain ⟨m1, m2⟩ := merge_queue _ _ ((userI_new S1 d true items S).trans
      (userI_new S1 d false items (userI S1 d true items S).1).symm)
    rw [h1] at g1 g2 g3 m1 m2
    simp only [user, queueN, Bool.false_eq_true, ite_false, m1, m2, userEs_append, h1, h2, h3, g1, g2, g3, true_and]
  | .item _ _ _ kids, S => user_flatL S1 d kids S
  | .inst _ _ _ tpl lates, S => by
    obtain ⟨h1, h2, h3⟩ := user_flatL S1 d tpl S
    simp only [user, queueN, userEs_append, h1, h2, h3, true_and]

theorem user_flatL (S1 : Store) (d : List (DNode Unit)) : ∀ (ns : List Node) (S : Store),
    (userL S1 d ns S).1 = (userEs S1 d (queueL false ns) S).1 ∧ (userL S1 d ns S).2.1 = (userEs S1 d (queueL false ns) S).2.1 ∧
      queueL false (userL S1 d ns S).2.2 = (userEs S1 d (queueL false ns) S).2.2
  | [], S => ⟨rfl, rfl, rfl⟩
  | n :: ns, S => by
    obtain ⟨h1, h2, h3⟩ := user_flat S1 d n S
    obtain ⟨g1, g2, g3⟩ := user_flatL S1 d ns (user S1 d n S).1
    rw [h1] at g1 g2 g3
    simp only [userL, queueL, userEs_append, h1, h2, h3, g1, g2, g3, true_and]

theorem user_flatI (S1 : Store) (d : List (DNode Unit)) (b : Bool) : ∀ (ns : List Node) (S : Store),
    (userI S1 d b ns S).1 = (userEs S1 d (queueI false b ns) S).1 ∧ (userI S1 d b ns S).2.1 = (userEs S1 d (queueI false b ns) S).2.1 ∧
      queueI false b (userI S1 d b ns S).2.2 = (userEs S1 d (queueI false b ns) S).2.2
  | [], S => ⟨rfl, rfl, rfl⟩
  | n :: ns, S => by
    by_cases hb : n.isNew = b
    · obtain ⟨h1, h2, h3⟩ := user_flat S1 d n S
      obtain ⟨g1, g2, g3⟩ := user_flatI S1 d b ns (user S1 d n S).1
      rw [h1] at g1 g2 g3
      simp only [userI, queueI, hb, ite_true, user_new, userEs_append, h1, h2, h3, g1, g2, g3, true_and]
    · obtain ⟨g1, g2, g3⟩ := user_flatI S1 d b ns S
      simp only [userI, queueI, hb, ite_false, List.nil_append, g1, g2, g3, true_and]
end

end SvelteSSR.Pkg00Front11
