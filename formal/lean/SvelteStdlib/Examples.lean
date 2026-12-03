/-
  Annex D (SvelteStdlib): examples, checked when the library is built (`#guard`).
-/
import SvelteStdlib.Command
import SvelteStdlib.CommandMotion
import SvelteStdlib.Subscriber
import SvelteStdlib.CommandDate

namespace SvelteStdlib.Examples

open Lean

def runCmd (f : Json → Except String Json) (s : String) : String :=
  match Json.parse s with
  | .ok j => match f j with
    | .ok out => out.compress
    | .error e => "error: " ++ e
  | .error e => "parse error: " ++ e

/-! The finding of sec-annex-d-stdlib-findings (lib.store.derived.glitch-free): the subscriber of
    `a` that sets `a` to 2 when it receives 1 runs before the derived store `d = derived(a, x => x)`
    gets its value 1; the callback of `d` is then called with 1 although `a` is already 2. -/
#guard runCmd Cmd.storeCmd
  "{\"stores\":[{\"writable\":{\"init\":0,\"start\":[],\"stop\":false}},{\"derived\":{\"deps\":[0],\"init\":0,\"fn\":{\"op\":\"sum\",\"k\":0},\"single\":true}}],\"callbacks\":[[{\"when\":1,\"act\":{\"set\":[0,2]}}],[]],\"program\":[{\"subscribe\":[0,0]},{\"subscribe\":[1,1]},{\"set\":[0,1]}]}"
  = "{\"done\":true,\"log\":[{\"start\":0},{\"call\":[0,0,0]},{\"fn\":[1,[0]]},{\"call\":[1,1,0]},{\"call\":[0,0,1]},{\"fn\":[1,[1]]},{\"call\":[0,0,2]},{\"fn\":[1,[2]]},{\"call\":[1,1,1]},{\"call\":[1,1,2]}],\"safeNeqMatters\":false}"

/-! A writable store is started by its first subscriber and stopped by the last unsubscribe; `get`
    subscribes and unsubscribes. -/
#guard runCmd Cmd.storeCmd
  "{\"stores\":[{\"writable\":{\"init\":5,\"start\":[6],\"stop\":true}}],\"callbacks\":[[]],\"program\":[{\"subscribe\":[0,0]},{\"subscribe\":[0,0]},{\"unsubscribe\":0},{\"unsubscribe\":1},{\"get\":0}]}"
  = "{\"done\":true,\"log\":[{\"start\":0},{\"call\":[0,0,6]},{\"call\":[1,0,6]},{\"stop\":0},{\"start\":0},{\"stop\":0},{\"got\":[0,6]}],\"safeNeqMatters\":false}"

/-! A write of the current value does not notify (lib.store.safe-not-equal); the command reports
    that the log depends on SafeNotEqual. -/
#guard runCmd Cmd.storeCmd
  "{\"stores\":[{\"writable\":{\"init\":0,\"start\":[],\"stop\":false}}],\"callbacks\":[[]],\"program\":[{\"subscribe\":[0,0]},{\"set\":[0,0]},{\"set\":[0,1]}]}"
  = "{\"done\":true,\"log\":[{\"start\":0},{\"call\":[0,0,0]},{\"call\":[0,0,1]}],\"safeNeqMatters\":true}"

/-! A `SvelteMap` reaction that read `get(1)` re-runs when key 1 changes, not when key 2 is added. -/
#guard runCmd Cmd.mapCmd "{\"init\":[[1,10]],\"reads\":[{\"get\":1}],\"writes\":[{\"set\":[2,20]},{\"set\":[1,11]}]}"
  = "{\"agree\":true,\"runs\":[[-1,0,10],[1,0,11]]}"

/-! Exact values of easing functions. -/
#guard Cmd.ratStr (Motion.bounceOut (1/2 : Rat)) = "0.7187500000000000000000000"
#guard Cmd.ratStr (Motion.quadInOut (1/2 : Rat)) = "0.5000000000000000000000000"
#guard Cmd.ratStr (Motion.backInOut (3/10 : Rat)) = "-0.0788334840000000000000000"

/-! A spring from 0 to 10 with the default parameters and 16 ms frames settles at frame 33. -/
#guard (runCmd Cmd.springCmd "{\"from\":0,\"to\":10,\"stiffness\":[3,20],\"damping\":[4,5],\"precision\":[1,100],\"frame\":16}").length > 0
#guard (match Json.parse (runCmd Cmd.springCmd "{\"from\":0,\"to\":10,\"stiffness\":[3,20],\"damping\":[4,5],\"precision\":[1,100],\"frame\":16}") with
  | .ok j => j.getObjValD "settled" == Json.num 33
  | .error _ => false)

/-! createSubscriber: a re-run keeps the subscription; destroying the last reaction stops it. -/
#guard (Subscriber.run Subscriber.CS.init [.sub true, .teardown, .sub true, .flush]).log == [.start]
#guard (Subscriber.run Subscriber.CS.init [.sub true, .teardown, .sub true, .flush, .teardown, .flush]).log == [.start, .stop]
#guard (Subscriber.run Subscriber.CS.init [.sub false, .flush]).log == []

/-! SvelteDate (sec-annex-d-stdlib-findings, lib.reactivity.date.getter-isolated): an effect read
    `getUTCHours()` (10). `setUTCHours(11)`, a call of `getUTCHours()` outside any reaction
    (which re-evaluates the shared derived: 11), then `setUTCHours(10)`: at the flush the derived
    is 10 again, which is not 11, so the effect is notified and re-runs, although it reads 10
    again. Without the intermediate call it is not notified. (The time value is the hour; the
    oracle's `getUTCHours` is the identity.) -/
def hoursO : SDate.Oracle Int Int Nat := ⟨fun a b => a == b, fun a b => a == b, fun _ t => t⟩
#guard
  let r := SDate.readNo hoursO (SDate.create 10) 0
  let σ := SDate.write hoursO (SDate.refresh hoursO (SDate.write hoursO r.2.2 11) 0).1 10
  SDate.notifiedB hoursO σ r.2.1 && (SDate.readNo hoursO σ 0).1 == r.1
#guard
  let r := SDate.readNo hoursO (SDate.create 10) 0
  let σ := SDate.write hoursO (SDate.write hoursO r.2.2 11) 10
  !SDate.notifiedB hoursO σ r.2.1

/-! The `date` command: a reader of `getTime()` (method 0) on an invalid date is notified by
    `setTime(NaN)` (NaN is not IsStrictlyEqual to NaN), a reader of `toString()` (method 1,
    "Invalid Date") is not (lib.reactivity.date.invalid). -/
#guard runCmd Cmd.dateCmd
  "{\"init\":null,\"methods\":[\"getTime\",\"toString\"],\"readers\":[0,1],\"batches\":[[null]],\"res\":[[[null,null]],[[null,\"Invalid Date\"]]]}"
  = "{\"runs\":[[-1,0,null],[-1,1,\"Invalid Date\"],[0,0,null]]}"

end SvelteStdlib.Examples
