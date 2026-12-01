/-
  Annex D.1: executable sanity checks of the model on small programs (checked at build
  time with `#guard`). They mirror examples given in spec/07-reactivity.
-/
import SvelteReactivity.Effects

namespace SvelteReactivity.Examples

/-- A diamond `a → b, a → c, (b, c) → d` (reactivity.derived.glitch-free), an effect that
  reads `d`, and an effect `if (count < 3) count++` on the same source
  (the NOTE under reactivity.set.self-invalidation). Values are natural numbers. -/
def diamond : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun a => .pure (a * 2))          -- b = a * 2
    | 1 => .read (.src 0) (fun a => .pure (a % 2))          -- c = a % 2
    | 2 => .read (.der 0) (fun b => .read (.der 1) (fun c => .pure (b + c)))  -- d = b + c
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.der 2) (fun _ => .done)
    | 1 => .read (.src 0) (fun a => if a < 3 then .write 0 (a + 1) .done else .done)
    | _ => .done
  nEff := 2

def okState : Outcome Nat → Option (St Nat)
  | .ok st => some st
  | .depthExceeded _ => none

def afterMount : Option (St Nat) := okState (flush diamond 1000 (init diamond (fun _ => 0)))

-- The self-incrementing effect runs four times (count = 0, 1, 2, 3), and the flush completes.
#guard (afterMount.map fun st => (st.log.filter (· == 1)).length) == some 4
#guard (afterMount.map fun st => st.src.val 0) == some 3
-- The consistent value of d = 3 * 2 + 3 % 2 = 7.
#guard (afterMount.map fun st => st.ds.val 2) == some (some 7)

-- Writing the current value is not a change: nothing is scheduled.
#guard (afterMount.map fun st => (set diamond st 0 3).sched) == some []

-- Writing a new value: within one Get of d, each derived of the diamond runs once.
#guard (afterMount.map fun st =>
  let st' := set diamond st 0 10
  let ds' := (get diamond st'.src (.der 2) st'.ds).1
  [ds'.runs 0 - st.ds.runs 0, ds'.runs 1 - st.ds.runs 1, ds'.runs 2 - st.ds.runs 2]) == some [1, 1, 1]

-- A derived whose value does not change keeps its version, so its dependents are not re-run:
-- 3 → 5 leaves c = a % 2 unchanged.
#guard (afterMount.map fun st =>
  let st' := set diamond st 0 5
  let ds' := (get diamond st'.src (.der 1) st'.ds).1
  ds'.ver 1 == st.ds.ver 1) == some true

-- With a round limit of 1, the self-incrementing effect exceeds the update depth.
#guard (match flush diamond 1 (init diamond (fun _ => 0)) with
  | .ok _ => false | .depthExceeded _ => true)

end SvelteReactivity.Examples
