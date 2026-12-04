---
id: sec-annex-d-stdlib
title: Lean model of the standard library
---

The library `SvelteStdlib` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models parts of the standard library: the classes `SvelteMap`, `SvelteSet` and `SvelteDate` and the function `createSubscriber` of `svelte/reactivity` ([[ref:sec-svelte-reactivity]]), with the uses of `createSubscriber` by `MediaQuery` ([[ref:sec-mediaquery]]) and `fromStore` ([[ref:sec-store-fromstore]]); the stores `writable`, `readable` and `derived`, `get` and the store notification queue of `svelte/store` ([[ref:sec-svelte-store]]); and the easing functions of `svelte/easing` ([[ref:sec-svelte-easing]]), the frames of `Tween` ([[ref:sec-tween]]) and the steps of `Spring` ([[ref:sec-spring]]). Its main theorems say that a reaction that read a reactive class and is not notified has not missed a change of what it read, for any later reads and writes, and that particular writes made right after the read notify it or not; that a store is started exactly while it has subscribers and delivers its notifications in order; and that the easing functions, tweens and springs reach their end values. A reaction can also be notified when what it read is unchanged (a value written and written back in one batch, the increment of step 8.b of `set` of a `SvelteMap`, and the cases of [[ref:sec-annex-d-stdlib-findings]]). [[ref:sec-annex-d-stdlib-theorems]] states what is proved and what is not, and [[ref:sec-annex-d-stdlib-findings]] the places where the model shows that a statement of this document says more than its algorithms do. An executable runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-stdlib-files}

| File | Content |
|---|---|
| `SvelteStdlib/Sources.lean` | sources observed through their value and version (`Cell`, `Heap`, `alloc`, `iset`), the dependencies a read records (`Dep`), `Valid`, `Notified`, `Recorded` |
| `SvelteStdlib/Assoc.lean` | association lists: [[MapData]] and the key sources, with keys compared by an equality that stands for SameValueZero (`alookup`, `aset`, `aerase`) |
| `SvelteStdlib/Map.lean` | `SvelteMap` (`SMap.St`, `create`, `keySource`, `read`, `write`, `run`, the invariant `Inv`), `incr` (IncrementSource) |
| `SvelteStdlib/MapProofs.lean` | the invariant is preserved; reads return the result of the built-in `Map` method (`read_builtin`) |
| `SvelteStdlib/MapTrack.lean` | `no_lost_change` for `SvelteMap` |
| `SvelteStdlib/MapReq.lean` | the theorems on which writes notify which reads of a `SvelteMap` |
| `SvelteStdlib/SetReq.lean` | `SvelteSet` as a map to `undefined`, and its theorems |
| `SvelteStdlib/Date.lean` | `SvelteDate` (`SDate.St`, `write`, `refresh`, `readNo`, `readArgs`, `notified`, the invariant `Good`) over the oracle of the host's `Date`, and its theorems |
| `SvelteStdlib/Subscriber.lean` | `createSubscriber` as a counting model (`CS`, `SOp`, `step`), and its theorems |
| `SvelteStdlib/Store.lean` | the store machine: configurations (`Cfg`), subscriptions, the periods of DerivedStart, the store notification queue, StoreSet, StoreSubscribe, the unsubscriber, `step`, `run`, `Reach` |
| `SvelteStdlib/StoreProofs.lean` | the invariant of the machine and the theorems on starting, stopping and the queue |
| `SvelteStdlib/StoreGlitch.lean` | `sync_calls_fn`, `glitch_counterexample`, `diamond_example`, `unequal_paths_example` |
| `SvelteStdlib/Motion.lean` | the easing functions over an ordered field, `MathOracle`, `lerp` and `tweenFrame`, `springD` and `springStep`, and their theorems |
| `SvelteStdlib/SpringConv.lean` | the convergence of a `Spring` with the default parameters (`spring_converges`) |
| `SvelteStdlib/Command.lean`, `CommandDate.lean`, `CommandMotion.lean` | the subcommands `store`, `map`, `date`, `easing`, `tween` and `spring` ([[ref:sec-annex-d-stdlib-executable]]) |
| `SvelteStdlib/Examples.lean` | `#guard` checks of the commands and of the findings |
| `SvelteStdlib/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem of the library |
| `tools/stdlib-model.lean` | a runner of the subcommands through `lake env lean --run`, used when the executable is not built |
| `tools/gen-lean-stdlib-tests.js` | the test generator ([[ref:sec-annex-d-stdlib-tests]]) |
| `tests/suite/90-formal-stdlib/` | the generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models. `SvelteStdlib` imports `SvelteCore` (for the command registry) and adds nothing to it.

## JavaScript {#sec-annex-d-stdlib-javascript}

JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). It enters the model as parameters, never as axioms:

- the keys of a `SvelteMap` and the elements of a `SvelteSet`: a type with a decidable equality, which stands for SameValueZero; the values of a map: a type with a Boolean function `seq` that stands for IsStrictlyEqual (the theorem `no_lost_change` assumes that it is transitive, as IsStrictlyEqual is; it need not be reflexive, since `NaN` is not IsStrictlyEqual to itself);
- the host's `Date` (`SDate.Oracle`): IsStrictlyEqual on time values and on the results of the reading methods, and the result of each reading method for each time value; a writing method is given by the time value it leaves in [[DateValue]];
- the values of stores: an abstract type with SafeNotEqual as a parameter; the callbacks of derived stores are functions of the list of the values of their dependencies; the subscriber callbacks of user code are functions from the value they receive to a list of store actions (`Act`);
- numbers in `svelte/easing` and `svelte/motion`: an ordered field `F` (the executable uses `Rat`), with the functions of the host's `Math` object that the formulas use (`sin`, `cos`, `sqrt`, powers of 2 and `PI`) as the parameter `MathOracle`.

## The model {#sec-annex-d-stdlib-model}

**Reactive classes.** A class instance owns sources that its reading methods read with Get and its writing methods write with InternalSet or IncrementSource ([[ref:sec-reactive-builtins]]). The model observes them through their versions: a read records, for each source it reads, the version it saw (`Dep`), and a reaction is **notified** by a sequence of operations when one of these versions has changed (`Notified`). That a notified reaction is re-run, and that a reaction that is not notified is not, is what the theorems of the reactivity model establish ([[ref:sec-annex-d-lean-theorems]]); this library relies on them and does not prove them again. A `SvelteDate` also has the deriveds of [[MethodDeriveds]], which the model represents by their value, their version and the version of [[TimeSource]] they read (`DCell`): `refresh` re-evaluates a derived whose recorded version of [[TimeSource]] changed, and gives it a new version exactly when the new value is not StrictEquals to the old one, which is then kept (UpdateDerived, [[ref:sec-updatederived]]).

**createSubscriber.** One state record of [[ref:sec-createsubscriber-function]] is modelled by counters: [[Count]], the render effects of step 2.c that are alive, the teardown tasks of step 2.c.iii.1 that have been queued and have not run, and the version of [[VersionSource]]. The operations are a call of *subscribe* in a tracking context or not, the destruction of a render effect, a microtask flush that runs the queued tasks, and a call of *update*.

**Stores.** The store machine is a small-step machine over a configuration of writable stores (whose start functions call `set` synchronously with given values and return a stop function or not) and derived stores with automatic callbacks, created in order, so that every dependency of a derived store was created before it. Its state has the store records of [[ref:sec-store-records]], the subscriber records, one record per execution of DerivedStart (a **period**: `started`, `values`, `pending`, `unsubscribers`), the store notification queue with the index of the next notification to deliver, and instrumentation (every enqueued and delivered notification, and a log of the observable calls). A control stack holds the user actions still to run, the delivery loop of step 7 of StoreSet, the calls of `sync`, and the returns of `subscribe`. StoreSubscribe and the unsubscriber recurse into the dependencies of a derived store with a fuel larger than the id of the store, which never runs out in a well-formed configuration.

**Motion.** The easing functions are transcribed from the tables of [[ref:sec-svelte-easing]] over `F`; the frame of a `Tween` movement is `tweenFrame` (steps 8.c to 8.e of [[ref:sec-tween-set]], with GetInterpolator of two numbers, [[ref:sec-getinterpolator]]); the step of a `Spring` for a number is `springStep` ([[ref:sec-springstep]]).

## Theorems {#sec-annex-d-stdlib-theorems}

**SvelteMap.** For every map that satisfies the invariant `Inv` (distinct keys, every key source belongs to a key, distinct allocated sources, the size source holds the size), which every operation preserves (`step_inv`):

- a read returns the result of the built-in `Map` method on [[MapData]] (`read_builtin`, [[ref:lib.reactivity.builtins.subclass]]);
- **no lost change** ([[ref:lib.reactivity.map.get-present]], [[ref:lib.reactivity.map.get-absent]], [[ref:lib.reactivity.map.keys]], [[ref:lib.reactivity.map.values]], [[ref:lib.reactivity.map.size]]): after any read and any sequence of reads and writes, if the reaction that made the read is not notified, the read made again returns the same result, up to IsStrictlyEqual on values:

```lean
theorem no_lost_change {seq : V → V → Bool} (htr : ∀ a b c, seq a b → seq b c → seq a c)
    (m : St K V) (hi : Inv m) (r : Read K) (ops : List (Op K V))
    (hv : Valid (run seq (read m r).2.2 ops).heap (read m r).2.1) :
    ResRel seq (read m r).1 (builtin r (run seq (read m r).2.2 ops).data)
```

- the converse, write by write: `get_present_notified` (a reaction that read `get(k)` or `has(k)` of a present key is notified by `set` of a value that is not IsStrictlyEqual, by `delete(k)` and by `clear()`, [[ref:lib.reactivity.map.get-present]], [[ref:lib.reactivity.map.set-nan]]), `get_absent_notified` ([[ref:lib.reactivity.map.get-absent]]), `whole_notified` ([[ref:lib.reactivity.map.keys]], [[ref:lib.reactivity.map.values]], [[ref:lib.reactivity.map.size]]);
- and the writes that do not notify: `get_present_isolated` ([[ref:lib.reactivity.map.get-present-isolated]]), `size_value_change` ([[ref:lib.reactivity.map.size]]), `set_same` ([[ref:lib.reactivity.map.set-same]]), `delete_absent_clear_empty` ([[ref:lib.reactivity.map.delete-absent]], [[ref:lib.reactivity.map.clear-empty]]).

All of them hold for both resolutions of the implementation-defined increment of [[VersionSource]] in step 8.b of `set` (the flag `bump`).

**SvelteSet.** `has_present`, `has_absent`, `whole_notified`, `add_present` and `delete_absent_clear_empty` ([[ref:lib.reactivity.set.has-present]], [[ref:lib.reactivity.set.has-absent]], [[ref:lib.reactivity.set.iterate]], [[ref:lib.reactivity.set.size]], [[ref:lib.reactivity.set.add-present]], [[ref:lib.reactivity.set.delete-absent]]), from those of the map.

**SvelteDate.** A reaction that called a reading method `m` without arguments and saw `x` is notified by a sequence of writes made right after its read (with no read of `m` in between) exactly when the version of [[TimeSource]] changed and the result of `m` on the final time value is not IsStrictlyEqual to `x` ([[ref:lib.reactivity.date.getter]], [[ref:lib.reactivity.date.getter-isolated]], [[ref:lib.reactivity.date.invalid]]):

```lean
theorem getter_exact (O : Oracle T R M) (σ : St T R M) (m : M) (ts : List T) :
    notified O (writes O (readNo O σ m).2.2 ts) (readNo O σ m).2.1 ↔
      ((writes O (readNo O σ m).2.2 ts).tver ≠ σ.tver ∧
        O.seqR (readNo O σ m).1 (O.res m (writes O (readNo O σ m).2.2 ts).time) = false)
```

For all histories, with reads of `m` by other reactions or outside every reaction in between, only the direction "not notified, so nothing missed" holds: when IsStrictlyEqual on time values implies identity (time values are integral numbers or NaN, never -0), for every date that satisfies the invariant `Good` (every date made by the constructor does, `good_create`, and every operation preserves it, `good_run`), a reaction of `m` that is not notified after any writes and reads saw the result of the host's method on the current time value, or one IsStrictlyEqual to it ([[ref:lib.reactivity.date.getter]]):

```lean
theorem no_lost_change_host (O : Oracle T R M) (hT : ∀ a b, O.seqT a b = true → a = b) (σ : St T R M)
    (hg : Good O σ) (m : M) (os : List (Op T M))
    (hn : ¬ notified O (run O (readNo O σ m).2.2 os) (readNo O σ m).2.1) :
    (readNo O σ m).1 = O.res m (run O (readNo O σ m).2.2 os).time ∨
      O.seqR (readNo O σ m).1 (O.res m (run O (readNo O σ m).2.2 os).time) = true
```

Also: a reaction that called a reading method with arguments is notified exactly when the version of [[TimeSource]] changed (`getter_args`, [[ref:lib.reactivity.date.getter-args]], which holds by the definition of `notified` and checks the transcription of step 4.a); when IsStrictlyEqual on time values implies identity (time values are integral numbers or NaN, never -0), a write that leaves the time value IsStrictlyEqual changes nothing (`setter_same`, [[ref:lib.reactivity.date.setter-same]]); after any writes and reads by any reactions, a reaction of `m` that is not notified reads `x` itself again from the shared derived (`no_lost_change`, used by `no_lost_change_host`); and a reaction that read `m` earlier than another is notified whenever the later one is (`shared`, [[ref:lib.reactivity.date.shared]]).

**createSubscriber.** In every execution start and stop are called alternately, beginning with start, with a final start exactly while [[Count]] is positive (`start_stop_alternate`, [[ref:lib.reactivity.subscriber.start]], [[ref:lib.reactivity.subscriber.stop]]); so the number of calls of start minus the number of calls of stop is 1 while [[Count]] is positive and 0 otherwise, and (the invariant of the model) [[Count]] is positive exactly while a render effect of step 2.c is alive or its teardown task has not run (`held_iff_active`):

```lean
theorem held_iff_active (ops : List SOp) :
    held (run CS.init ops).log = (if 0 < (run CS.init ops).count then 1 else 0) ∧
    (0 < (run CS.init ops).count ↔ 0 < (run CS.init ops).act + (run CS.init ops).pend)
```

`MediaQuery` and `fromStore` are not modelled. Their start adds one `change` listener or subscribes to the store once, and their stop removes it ([[ref:sec-mediaquery-constructor]], [[ref:sec-store-fromstore]]); read with that, `held_iff_active` says that a listener or store subscription is held exactly while [[Count]] is positive, the subscription half of [[ref:lib.reactivity.mediaquery.listener]] and [[ref:lib.store.fromstore.reactive]], but this reading is not part of the proof. Also `sub_start` ([[ref:lib.reactivity.subscriber.shared]]), `rerun_keeps` ([[ref:lib.reactivity.subscriber.rerun]]), and `stop_last` and `no_stop_while_alive` ([[ref:lib.reactivity.subscriber.stop]]). `sub_untracked` ([[ref:lib.reactivity.subscriber.untracked]]), `update_notifies` ([[ref:lib.reactivity.subscriber.update]]) and `stop_bumps` ([[ref:lib.reactivity.subscriber.resubscribe-derived]]) only unfold the definition of a step: they check the transcription of the algorithm, and that a notification leads to a re-run is left to [[ref:sec-annex-d-lean]].

**Stores.** For every configuration and every program, in every reachable state of the machine:

```lean
theorem reach_started_iff_subscribers (c : Cfg V) {σ : St V} {k : List (Ctl V)} (h : Reach c σ k) (st : Nat) :
    (σ.store st).started = true ↔ (σ.store st).subs ≠ []

theorem reach_queue_fifo (c : Cfg V) {σ : St V} {k : List (Ctl V)} (h : Reach c σ k) :
    σ.dlv ++ σ.queue.drop σ.dIdx = σ.enq

theorem reach_quiescent_delivered (c : Cfg V) {σ : St V} (h : Reach c σ []) :
    σ.queue = [] ∧ σ.dlv = σ.enq
```

that is, a store is started exactly while it has subscribers ([[ref:lib.store.writable.start]], [[ref:lib.store.writable.stop]], [[ref:lib.store.derived.lazy]]), the delivered notifications followed by the undelivered ones are the enqueued ones in order, and when the machine stops every notification has been delivered exactly once, in the order in which it was enqueued (the order part of [[ref:lib.store.queue.reentrant]]; that this happens before the outermost `set` returns follows from the control stack but is not stated). Also: `subscribe_writable_start` (start is called exactly when the store had no subscriber, [[ref:lib.store.writable.start]]), `unsubscribe_writable_stop` (stop is called exactly by the last unsubscriber, [[ref:lib.store.writable.stop]]), `unsubscribe_twice` ([[ref:lib.store.writable.unsubscribe-idempotent]]), and `sync_calls_fn` (`sync` calls the callback of a derived store exactly when no dependency index is pending, step 5.a of [[ref:sec-derivedstart]]; it unfolds the definitions and checks the transcription). `diamond_example` and `unequal_paths_example` compute two programs: with stores 1 and 2 derived from store 0 and store 3 derived from both, one `set` of store 0 calls the callback of store 3 once, with both new values ([[ref:lib.store.derived.glitch-free]]); with store 1 derived from store 0 and store 2 derived from both, one `set` calls the callback of store 2 twice, first with the old value of store 1 ([[ref:lib.store.derived.unequal-paths]]).

**Motion.** Every easing function of the linear, polynomial, back and bounce families maps 0 to 0 and 1 to 1 in exact arithmetic (`linear_endpoints`, `quad_endpoints`, `cubic_endpoints`, `quart_endpoints`, `quint_endpoints`, `back_endpoints`, `bounce_endpoints`), and the pieces of `bounceOut` agree where they meet (`bounceOut_continuous`); `expoIn(0)`, `expoInOut(0)` are 0 and `expoOut(1)`, `expoInOut(1)` are 1 whatever `Math` returns (`expo_endpoints`, [[ref:lib.easing.expo]]); `sineIn(0)` is 0 and `sineIn(1)` is 1 when `Math.cos(0)` is 1 and the absolute value of `Math.cos(PI * 0.5)` is below 1e-14 (`sine_endpoints`, [[ref:lib.easing.sine]]). A frame of a `Tween` movement after the duration writes the target itself (`tween_end`, [[ref:lib.motion.tween.end]]); the frames start at the start value and end at the target when the easing maps 0 to 0 and 1 to 1 (`tween_start_end`), and lie between them when the eased fraction is between 0 and 1 (`tween_between`, [[ref:lib.motion.tween.frames]]); in exact arithmetic the formula of step 5 of GetInterpolator is constant when its two numbers are equal (`lerp_same`), so step 1 changes nothing for the numbers of `F`; step 1 itself, which is there for a first value NaN and for two equal infinities ([[ref:lib.motion.interpolate.same]]), is not modelled. A step of a `Spring` that settles returns the target itself (`spring_settle`, [[ref:lib.motion.spring.settle]]); with a time step of 0 the value does not move unless it settles (`spring_dt_zero`, [[ref:lib.motion.spring.dt-zero]]); and with the default stiffness and damping, frames exactly 1/60 second apart and no momentum, a spring moving towards a fixed target from any start settles after finitely many frames, for every precision greater than 0, over every Archimedean ordered field ([[ref:lib.motion.spring.defaults]], [[ref:lib.motion.spring.settle]]):

```lean
theorem spring_converges (p tgt x0 x1 : F) (hp : 0 < p) (harch : ∀ x : F, ∃ n : Nat, x < ncast n) :
    ∃ N, settles p tgt x0 x1 N
```

The proof factors the recurrence of the errors, e(n+2) = 21/20 e(n+1) - 1/5 e(n), whose characteristic roots are 4/5 and 1/4, and bounds the errors by a multiple of (4/5)^n.

### Not proved {#sec-annex-d-stdlib-not-proved}

- Glitch-freedom of `derived` in general. As first worded, [[ref:lib.store.derived.glitch-free]] did not hold for DerivedStart ([[ref:sec-annex-d-stdlib-findings]]); a positive statement for the case its second sentence describes (several dependencies derived directly from the written store, no subscriber callback that writes) is only computed for one program (`diamond_example`), not proved for all.
- That a notified reaction re-runs and one that is not notified does not: this is the subject of the reactivity model ([[ref:sec-annex-d-lean]]), whose simplifications apply.
- For `SvelteMap`, `SvelteSet` and `SvelteDate`, that a reaction is notified when what it read has changed is proved only for writes made right after the read (per write for the map and set, `getter_exact` for the date); for all histories only "not notified, so nothing missed" is proved. A reaction is not notified exactly when what it read has changed: it can be notified with an unchanged result (a key set and set back in one batch, the increment of step 8.b of `set` for readers of `keys()`, and the findings below).
- [[ref:lib.store.queue.reentrant]]: that the notifications are delivered before the outermost `set` returns.
- `MediaQuery` and `fromStore` themselves: that their start and stop add and remove one listener or store subscription (`held_iff_active` counts calls of start and stop), and that a reaction that read `fromStore(...).current` re-runs when the store delivers a new value (the first half of [[ref:lib.store.fromstore.reactive]]).
- Step 1 of GetInterpolator for infinities ([[ref:lib.motion.interpolate.same]]; NaN is covered by `interp_same`, [[ref:sec-annex-d-stdlib-full]]).
- Queued notifications after a stop ([[ref:lib.store.derived.stopped]]) and `readonly` ([[ref:lib.store.readonly]], a delegation that the model would only restate): not stated. The restart of a derived store, invalidate callbacks of user code and `toStore` are in [[ref:sec-annex-d-stdlib-full]].
- The constructors and brand checks: not modelled. `SvelteURL`, `SvelteURLSearchParams`, `svelte/reactivity/window`, `getOrInsert` and `getOrInsertComputed` are in [[ref:sec-annex-d-stdlib-full]].
- The convergence of a spring that is not underdamped, with momentum, or with frames at varying intervals; anything about the sine, circular and elastic families beyond their endpoints. Superseding `Tween` movements, the convergence of underdamped springs with any parameters and the endpoints of the other families are in [[ref:sec-annex-d-stdlib-full]].

## Findings {#sec-annex-d-stdlib-findings}

The model found places where a requirement or a note said more than the algorithms of this document. All of them are the behavior of the reference implementation (5.59.2), checked by running the same programs, and the requirements were corrected to state it, as the last sentence of each item says.

- **[[ref:lib.store.derived.glitch-free]].** `pending` of DerivedStart is a set of indices. When a subscriber callback writes a dependency again before the notification of its first write has reached the derived store, the dependency has two notifications in the queue but one index in `pending`; delivering the first removes the index, and `sync` calls the callback with a value the dependency no longer has. With `a = writable(0)`, `d = derived(a, (x) => x)`, a subscriber of `a` that calls `a.set(2)` when it receives 1, a subscriber of `d`, and `a.set(1)`: the callback of `d` is called with 1 while `a` holds 2, and the subscriber of `d` receives 1 and then 2. `glitch_counterexample` proves that the machine reaches a state in which the last call is the callback of the derived store with « 1 » while the notification of 2 to its run callback for dependency 0 is still in the queue, so the first sentence of the requirement ("MUST NOT be called while a dependency has been invalidated and has not yet delivered a value") contradicts step 7.a.ii of DerivedStart. The generated tests list the requirement only for programs whose subscriber callbacks do not write stores. Resolved: the requirement now speaks of a pending index, and [[ref:lib.store.derived.reentrant-write]] states the call with the earlier value (test `20-stdlib-reactivity/derived-reentrant-write`).
- **[[ref:lib.reactivity.date.getter]] and [[ref:lib.reactivity.date.getter-isolated]].** The derived of a reading method is shared, and it is re-evaluated by any read, also by a read outside every reaction. An effect reads `getUTCHours()` (10); then `setUTCHours(11)`, a call of `getUTCHours()` outside any reaction (the derived becomes 11, with a new version), `setUTCHours(10)`, and a flush: the derived is re-evaluated to 10, which is not 11, so it gets another new version and the effect re-runs, although the result it read is unchanged. Without the intermediate call the effect does not re-run (`getter_exact`), although the write `setUTCHours(11)` changed the result. If "a write changes a result" is read for the net effect of the writes, the first program breaks getter-isolated; if it is read write by write, the second breaks getter. Both requirements hold when the comparison is made when the reaction is checked, against the value that the derived of the method had when it was last evaluated. The first case is checked by a `#guard` of `Examples.lean`; `no_lost_change`, `no_lost_change_host` and `shared` hold in both. Resolved: [[ref:sec-sveltedate-reading]] now defines a change of a result as an evaluation of the shared derived whose result differs from that of the evaluation before it, both requirements use it, and [[ref:lib.reactivity.date.getter-read-between]] states the two programs (test `20-stdlib-reactivity/date-getter-read-between`). `getter_exact` is the case with no read in between.
- **The note of [[ref:sec-reactive-builtins]]** says that a read of an instance outside a reaction "performs the same Get operations, which have no effect there". For a `SvelteDate` such a read re-evaluates the shared derived of the method and can give it a new version, which is observable: in the programs of the previous item the effect re-runs or not depending on that read. Resolved: the note now says that such a Get evaluates the derived and can give it a new version.
- **[[ref:lib.reactivity.date.setter-same]] and [[ref:lib.reactivity.date.invalid]].** setter-same says that a writing method that leaves the time value unchanged MUST NOT re-run any reaction, but under invalid NaN to NaN is a change: with `d = new SvelteDate(NaN)`, effects that read `d.getTime()` and `d.toString()`, then `d.setTime(NaN)` and a flush, the effect of `getTime()` re-runs (InternalSet compares with IsStrictlyEqual). `setter_same` assumes that the time value left is IsStrictlyEqual to the old one, and the last `#guard` of `Examples.lean` computes this program; the generated tests list setter-same only for writes that leave an IsStrictlyEqual time value. Resolved: setter-same now speaks of a time value IsStrictlyEqual to the previous one, as `setter_same` assumes, and refers to [[ref:lib.reactivity.date.invalid]] for NaN.

## The executable {#sec-annex-d-stdlib-executable}

`svelte-model` ([[ref:sec-annex-d-core-executable]]) provides six subcommands from this library; each reads one JSON value and writes one, as described at the top of its source file:

- `store`: a configuration of stores, subscriber callbacks and a program of actions; the output is the log of observable calls (run callbacks with their values, start and stop functions, callbacks of derived stores with their arguments, results of `get`), whether the program finished within the step bound, and whether the log changes when SafeNotEqual is replaced by a function that is always true (so that the program depends on a write being ignored, [[ref:lib.store.safe-not-equal]]).
- `map`: initial entries, reads (one reaction per read) and writes; the output is the runs of the reactions after each write, and whether the two resolutions of step 8.b of `set` agree.
- `date`: an initial time value, readers, batches of writes given by the time values they leave, and the oracle table of the host's reading methods; the output is the runs of the readers after each batch.
- `easing`: an easing function of the rational families and a list of rational times; the output is the exact values, as decimal strings.
- `tween`: a `Tween` with a rational easing and one `set`, and frame times; the output is `current` after each frame.
- `spring`: a `Spring` with rational parameters and one `set`, with frames at a fixed interval; the output is `current` after each frame, the frame at which it settles, and the smallest distance between a quantity compared with the precision and the precision.

## Generated tests {#sec-annex-d-stdlib-tests}

`node tools/gen-lean-stdlib-tests.js` (options `--count`, `--seed`, `--out`, `--clean`) writes into `tests/suite/90-formal-stdlib`:

- `store-NNN`: random writable and derived stores, subscriber callbacks that set, subscribe, unsubscribe and call `get` when they receive given values, and a random program; the test compares the log of the model with that of `svelte/store`, in the client and in the server variant.
- `map-NNN` and `set-NNN`: a random `SvelteMap` or `SvelteSet`, one effect per random read, and random writes with a flush after each; the test compares the runs of the effects (sorted by write and effect, since the order of effects of different roots in one flush is not asserted). Only programs on which both resolutions of step 8.b of `set` agree are kept.
- `date-NNN`: a random `SvelteDate` (sometimes invalid), effects that call a reading method without arguments or `getTime(0)`, and random batches of writing methods (`setUTCMinutes`, `setTime(NaN)`, ...), with a flush after each. The generator computes the oracle with the `Date` of Node.js; only UTC methods are used, so that the tests do not depend on the time zone.
- `easing-NNN`: one test per rational easing function, at 16 dyadic times from 0 to 1, compared with the exact values within the tolerance of [[ref:sec-stdlib-motion-conventions]].
- `tween-NNN` and `spring-NNN`: a `Tween` or a `Spring` with random parameters and one `set`, and animation frames at a fixed interval; the test compares `current` after each frame within the tolerance, and checks that it ends exactly on the target. Only springs whose margin to the precision threshold stays above 1e-6 in every frame are kept, so that rounding cannot change the frame at which they settle.

Each test lists only the requirements it exercises: a requirement about an action is listed when the program contains that action, and a requirement about calls (start, stop, the callback of a derived store, `get`, a re-run or its absence after a batch that changed the time value, a write that leaves the time value IsStrictlyEqual, a write ignored by SafeNotEqual) when the model's log or runs contain them; for subscriber callbacks, whose actions run only for some values, an action counts when a callback contains it. Every store test also lists [[ref:sec-storeset]] and [[ref:sec-storesubscribe]], every date test [[ref:sec-sveltedate-reading]] and [[ref:sec-sveltedate-writing]].

When this clause was written, the generator with seed 1 and count 30 produced 30 tests of each kind and 19 `easing` tests (199 tests, 248 runs with the server variants), and all of them passed against the reference implementation.

## Simplifications {#sec-annex-d-stdlib-simplifications}

- **JavaScript.** Keys, values, time values, results and numbers are parameters ([[ref:sec-annex-d-stdlib-javascript]]). IEEE 754 rounding is not modelled: the motion theorems hold in exact arithmetic, and the tests use the tolerance of [[ref:sec-stdlib-motion-conventions]].
- **Reactions.** Reactions are observed through the versions of the sources and deriveds they read; effects, batches and flushes are those of [[ref:sec-annex-d-lean]]. [[CreationRun]], [[CreationReaction]] and CreateInstanceSource (sources owned by the run that created the instance, [[ref:lib.reactivity.owned.derived]], [[ref:lib.reactivity.owned.effect]]) are not modelled: every source is unowned. CheckMutation and `state_unsafe_mutation` are not modelled.
- **SvelteMap and SvelteSet.** The constructor's validation, brand checks, iterator objects and the server variant of `SvelteSet` are not modelled; the server variant of `SvelteMap`, `getOrInsert` and `getOrInsertComputed` are in [[ref:sec-annex-d-stdlib-full]]; reads return lists. `add` of a new element of a `SvelteSet` creates its value source in the model, as `set` of a map does, which is not observable since a read of the element creates it otherwise. The implementation-defined increment of step 8.b of `set` is the flag `bump`, also applied to step 7 when the key had no key source.
- **SvelteDate.** The installation of the methods ([[ref:sec-sveltedate-lazy-methods]]), coercion through `@@toPrimitive` ([[ref:lib.reactivity.date.coercion]]) and the arguments of writing methods are not modelled: a write is the time value it leaves, and the results of reading methods come from the oracle. The re-evaluation of a derived is modelled at the level of its value and versions, not by the machine of [[ref:sec-annex-d-lean]].
- **createSubscriber.** One state record; render effects and teardown tasks are counters; a flush runs all queued teardown tasks (equivalent to running them one by one, since [[Count]] is the number of live effects plus queued tasks); `start` and `stop` are calls that are logged; Untrack and CheckMutation of *update* are not modelled. `MediaQuery` and `fromStore` are not modelled: their start and stop are taken to add and remove one listener or store subscription, which is read off their algorithms, not proved; NormalizeMediaQuery, `current`, the server variants and the values delivered by `fromStore` are not modelled.
- **Stores.** Derived stores have automatic callbacks only (no `set`, `update` or cleanup), and `update` is not modelled (it is `set` of a computed value). Start functions call `set` synchronously with given values; stop functions only log. Nullish stores, stores whose `subscribe` returns an object, exceptions, and `readable` as a distinct object are not modelled (a readable store is a writable store that the program does not `set`); invalidate callbacks of user code and derived stores whose callback calls `set` are in [[ref:sec-annex-d-stdlib-full]]. The stop function of DerivedStart sets `started` to false before it unsubscribes instead of after (step 10.c), which is not observable in the model since unsubscribing calls no run callback. The machine runs for a bounded number of steps (the output reports whether it finished).
- **Motion.** `Tween`: one movement, numbers only, with a rational easing, and GetInterpolator without step 1 (which matters only for NaN and infinities, not numbers of `F`); `duration` as a function, the `interpolate` option, `Tween.of` and promises are not modelled; superseding movements and the other value types of GetInterpolator are in [[ref:sec-annex-d-stdlib-full]]. `Spring`: numbers only, inverse mass 1, the parameters fixed during a movement, frames at a fixed interval, no promises; the convergence theorem here is for the default stiffness and damping with frames exactly 1/60 second apart ([[ref:sec-annex-d-stdlib-full]] has `preserveMomentum`, changes of the parameters and underdamped springs with any parameters). `Math` is the parameter `MathOracle` here; its executable instance `ratMath` is in [[ref:sec-annex-d-stdlib-full]].

## The rest of the standard library {#sec-annex-d-stdlib-full}

The files `SvelteStdlib/Full*.lean` model what the sections above leave out. They follow the same conventions: JavaScript enters as parameters ([[ref:sec-annex-d-stdlib-javascript]]); sources are observed through their values and versions; every definition cites the clauses it models; and `SvelteStdlib/AxiomsFull.lean` has a `#guard_msgs` for each of their 152 theorems.

### Files {#sec-annex-d-stdlib-full-files}

| File | Content |
|---|---|
| `SvelteStdlib/FullURL.lean`, `FullURLProofs.lean` | `SvelteURL` and its `SvelteURLSearchParams` ([[ref:sec-svelteurl]], [[ref:sec-svelteurlsearchparams]]) over the parameter `Oracle` (the host's `URL` and `URLSearchParams`) and its hypotheses `Laws` |
| `SvelteStdlib/FullTween.lean`, `FullTweenProofs.lean` | `Tween` movements that supersede each other, in the machine of this document (`Pol.spec`) and in that of the reference implementation (`Pol.ref`), and the `tweened` store |
| `SvelteStdlib/FullInterp.lean`, `FullInterpProofs.lean` | GetInterpolator ([[ref:sec-getinterpolator]]) over JavaScript values (`JV`) |
| `SvelteStdlib/FullSpring.lean`, `FullSpringProofs.lean` | `Spring` with any parameters, `instant`, `preserveMomentum` and changes of the parameters; the convergence of an underdamped spring |
| `SvelteStdlib/FullEasing.lean` | the endpoints of the sine, circular and elastic families, and `ratMath`, an executable instance of `MathOracle` over the rationals that has the values the endpoint theorems assume |
| `SvelteStdlib/FullStore.lean`, `FullStoreProofs.lean` | invalidate callbacks of user code, derived stores whose callback calls `set`, `toStore` (both variants of step 3.a of the client variant, and the server variant) |
| `SvelteStdlib/FullMap.lean`, `FullMapProofs.lean` | `getOrInsert`, `getOrInsertComputed` and the server variant of `SvelteMap` |
| `SvelteStdlib/FullWindow.lean`, `FullWindowProofs.lean` | `svelte/reactivity/window` ([[ref:sec-svelte-reactivity-window]]) over the createSubscriber machine of `SvelteStdlib/Subscriber.lean` |
| `SvelteStdlib/FullEvents.lean`, `FullEventsProofs.lean` | `on` with DispatchDelegated ([[ref:sec-events-on]], [[ref:sec-dispatchdelegated]]), `createAttachmentKey` and `fromAction` |
| `SvelteStdlib/FullCommand.lean` | the subcommand `stdlib-full` |
| `SvelteStdlib/AxiomsFull.lean` | the axiom audit of these files |
| `tools/gen-lean-stdlib-full-tests.js` | the test generator; `tests/suite/90-formal-stdlib-full/` holds the generated tests |

### Theorems {#sec-annex-d-stdlib-full-theorems}

**SvelteURL.** The model is parametric in the host's `URL`: `Oracle` gives the built-in getters, setters, the parser and serializer of `URLSearchParams` and `sort`. The theorems that need properties of the URL Standard take them as the hypothesis `Laws`: a setter changes no component outside the list of step 2 of [[ref:sec-svelteurl-setters]] (`frame`), the query parses back to a serialized list (`round`), and the serializer is injective (`serInj`). Under `Laws`, every operation keeps the component sources and the list equal to the built-in getters (`sync_run`), so every read returns what a built-in `URL` returns (`result_builtin`, [[ref:lib.reactivity.variants.server-builtins]]). A reaction that read a component or `searchParams` and is not notified has missed no change (`no_lost_change`), and the same holds for `host`, `origin` and `href` when the built-in getter is a function of the components it reads (`composite_no_lost_change`, hypothesis `Determined`). A setter writes no component outside its list (`component_isolated`) and notifies the reaction of a component in its list exactly when the component changes (`component_notified`, [[ref:lib.reactivity.url.component]], with `protocol_port` for [[ref:lib.reactivity.url.protocol-port]]). The `search` and `href` setters replace the list of `searchParams` and notify its readers exactly when its serialization changes (`url_to_params`), and the writing methods of `searchParams` update `search` (`params_to_url`); `set` and `delete` that change nothing notify nothing (`params_no_change`, [[ref:lib.reactivity.params.no-change]]), and `set` of a name with several values always notifies (`set_collapse`, [[ref:lib.reactivity.params.set-collapse]]). `href_stale`, `href_stale_sort` and `origin_stale` compute the cases of [[ref:sec-annex-d-stdlib-full-findings]].

**Tween.** In the machine of this document, a `Tween` whose last movement has ended is at its target (`idle_target`), and the frame after the end of the last movement ends every movement on the target (`frame_done`); the `tweened` store goes through the same values as a `Tween` (`tweened_eq_tween`, [[ref:lib.motion.legacy.tweened.frames]]; that its subscribers are called with them follows from StoreSet and is not stated). `ref_supersede_diverges` computes a program on which the two machines end differently (the note of [[ref:sec-tween-set]]).

**GetInterpolator.** For values without NaN and Date objects, an interpolator reaches b at t = 1 (`interp_one`, with arrays and objects at any depth); `interp_same` ([[ref:lib.motion.interpolate.same]], including NaN), `interp_type_mismatch`, `interp_null`, `interp_date`, `interp_date_obj` (a Date to an object without keys), `interp_snap` and `interp_number` restate the steps for each kind of value.

**Spring.** With inverse mass 1, the step is d = (1 - damping)(current - last) - stiffness dt (current - target) for any parameters (`springD_general`), and with inverse mass 0 it keeps the velocity (`spring_inertial`, [[ref:lib.motion.spring.momentum]]); the inverse mass after n frames is min(1, n r) (`imAfter_eq`). For any stiffness k, damping c with 0 < c, time step dt and precision, an underdamped spring ((2 - c - k dt)^2 < 4(1 - c)) settles (`spring_converges_underdamped`, [[ref:lib.motion.spring.settle]]); the proof uses that x^2 - a x y + b y^2 decreases by the factor 1 - c in each frame (`energy_step`). The default spring (stiffness 0.15, damping 0.8) is overdamped and is covered only by `spring_converges` of [[ref:sec-annex-d-stdlib-theorems]].

**Easing.** `circ_endpoints`, `sine_out_endpoints` and `elastic_endpoints`: the families map 0 to 0 and 1 to 1 for any `Math` oracle with the stated values of `sin`, `cos`, `sqrt` and `2 **`. `ratMath_circ_hyps`, `ratMath_sine_hyps` and `ratMath_elastic_hyps` check by evaluation in the kernel that `ratMath` has these values (its Taylor series work at 10^-100 with π to 80 places and round to the nearest 10^-40), so none of the three is vacuous, and `ratMath_endpoints` applies them. IEEE 754 doubles have the values of the circular and sine theorems (`Math.sin(Math.PI / 2) === 1`, `Math.cos(Math.PI) === -1`), but not all those of the elastic one (`Math.sin(-13 * Math.PI)` is about 2e-15), which is why [[ref:lib.easing.elastic]] says "approximately".

**Stores.** `invalidate_first` ([[ref:lib.store.writable.invalidate]] and the at-most-once half of [[ref:lib.store.queue.snapshot]]): a `set` that changes the value of a store with subscribers appends a part A and then only run calls of step 7. A starts with the invalidate callback of the first subscriber, holds every invalidate call of the `set` in increasing subscription order and each record at most once, and its other calls are only the run calls of subscriptions made by invalidate callbacks (new ids, the new value). Step 7 calls one run callback for each invalidate call, in the same order, each with the new value. So every invalidate callback is called before every run callback of step 7. `invalidate_example` computes an invalidate callback that unsubscribes one subscriber and subscribes another ([[ref:lib.store.writable.invalidate-unsubscribe]], [[ref:lib.store.writable.invalidate-subscribe]]). For a derived store whose callback calls `set`: the cleanup is called once for each call of the callback but the last pending one (`cleanup_count`, [[ref:lib.store.derived.cleanup]]); a callback that never calls `set` leaves the initial value (`manual_initial`, [[ref:lib.store.derived.manual]]); and a restart calls the callback again and delivers the value kept from the last period (`restart_keeps`, [[ref:lib.store.derived.restart]]). For `toStore`: the first subscription calls get twice and delivers its value (`tostore_initial`, [[ref:lib.store.tostore.initial]]), a write delivers the new value at the next flush (`tostore_update`, [[ref:lib.store.tostore.update]]), nothing is delivered once the last subscriber has left (`tostore_stopped`), and `tostore_ref_restart` computes a program on which the two variants of step 3.a differ. In the server variant, after any subscriptions, calls of `set` and `update` and changes of get, every subscriber has received the value of get when `toStore` was called, and the set argument has been called once per `set` or `update` (`tostore_server`, [[ref:lib.store.tostore.server]]).

**SvelteMap.** The client variant returns the same results as the server variant, which is the built-in `Map` (`client_server_agree`); `getOrInsert` returns the value of the key afterwards and inserts only an absent key (`getOrInsert_spec`, [[ref:lib.reactivity.map.getorinsert]]); a reaction that called it and is not notified by any later reads and writes would get the same result from `get` now (`getOrInsert_no_lost_change`, [[ref:lib.reactivity.map.getorinsert-tracks]], from `no_lost_change`); and `getOrInsertComputed` returns the old value or else the callback's value, which it inserts (`getOrInsertComputed_spec`, [[ref:lib.reactivity.map.getorinsertcomputed]]).

**svelte/reactivity/window.** The listener of an export is not a field of the model: it is held between a call of start and the call of the function start returned, which `listening_iff` relates to [[Count]] through `held_iff_active`. In every state reached from a new export by reads, effect destructions, flushes, events and changes of the property: an event notifies the reactions that read `current` exactly when some reaction depends on it and the event is of one of the export's types (`event_notifies`, [[ref:lib.window.resize]], [[ref:lib.window.scroll]], [[ref:lib.window.online]]); `current` returns the value the host last gave the property, in a reaction or not, and undefined outside a browser (`read_live`, [[ref:lib.window.value]]); a change of the property never notifies by itself (`host_silent`); and without a tracking read start is never called, so no listener is added (`server_no_listener`, [[ref:lib.window.server]]). For `screenLeft` and `screenTop`, a frame notifies exactly when a reaction depends on the value and it differs from the last recorded one, and does nothing when no reaction depends on it (`frame_notifies`, [[ref:lib.window.screen]]). For `devicePixelRatio`, after any sequence of ratios, [[Source]] and the watched query follow the ratio and the source has one new version per change of the ratio (`dpr_follows`, [[ref:lib.window.dpr]]).

**on and attachments.** For every path of up to three nodes with up to two listeners added with `on` per node, the handlers run in the order of [[ref:lib.events.on.order]] and [[ref:event.delegate.same-node]] (`on_order_bounded`), and a delegated handler that stops propagation cuts that order after itself (`on_stop_bounded`, [[ref:lib.events.on.stop]], up to one listener per node); both are checked by the kernel over all such paths (`decide +kernel`, which adds no axiom). `keys_distinct`: any number of calls of `createAttachmentKey` return pairwise different keys ([[ref:lib.attachments.key.symbol]]). `fromAction_counts`: the log of an attachment that is applied and then sees changes and cleanups is the log of the application, where `fn` and then `action` are called first and `action` once ([[ref:lib.attachments.from-action.call]]), followed by a log in which `update` and `fn` are called once per change before the cleanup when the result has `update` and never otherwise ([[ref:lib.attachments.from-action.update]], [[ref:lib.attachments.from-action.no-update]]), and `destroy` once if there was a cleanup and the result has `destroy` ([[ref:lib.attachments.from-action.destroy]]). The number of calls of `fn` during the application is implementation-defined and not stated.

**Theorems that add little.** Some theorems hold almost by the definitions they are about, and are listed here so that they are not read as more: `keys_distinct` (Symbols are modelled by a counter), the call count of `getOrInsertComputed_spec` (the definition calls the callback only for an absent key), `tostore_server` (the server variant never writes its store), the `interp_*` theorems other than `interp_one` (one per step of GetInterpolator), and `server_no_listener` (only untracked reads). `readonly` ([[ref:lib.store.readonly]]) is not modelled: it only delegates `subscribe`, and a model would restate it.

### Not proved {#sec-annex-d-stdlib-full-not-proved}

- `on` for paths longer than three nodes or with more listeners per node: only checked exhaustively up to that size, not proved in general. `on` with `capture`, other options, and the function it returns are not modelled.
- The convergence of a spring that is critically damped or overdamped (except the default spring, [[ref:sec-annex-d-stdlib-theorems]]), with momentum, with changes of the parameters or with frames at varying intervals.
- The values of the sine, expo, circular and elastic families other than their endpoints; how close `ratMath` is to the host's `Math` (the tests compare it with the tolerance of [[ref:sec-stdlib-motion-conventions]]).
- `href` and `origin` are not covered by `composite_no_lost_change` in general: see [[ref:sec-annex-d-stdlib-full-findings]].
- That `toStore` and `fromAction` deliver the right values in the client variant beyond the logs of the model (numbers only), and `toStore` outliving its parent effect ([[ref:lib.store.tostore.outlives-parent]]).
- `readonly` ([[ref:lib.store.readonly]]): not modelled (see above).

### Findings {#sec-annex-d-stdlib-full-findings}

- **`href` of `SvelteURL`.** [[ref:sec-reactive-builtins]] says that a write invalidates the reactions that read something the write changed, but the `href` getter of [[ref:sec-svelteurl-getters]] reads only the eight component sources, and the built-in `href` can change while no component getter does, because the `search` getter is `""` both for an empty query and for none, and the `hash` getter is `""` both for an empty fragment and for none. `href_stale` computes it for `search` set to `"?"` on a URL without a query, and `href_stale_sort` for `searchParams.sort()` on `http://a/?`: there UpdateURL ([[ref:sec-svelteurlsearchparams-updateurl]]) sets `search` to `""`, which makes the query null, so this also concerns [[ref:lib.reactivity.url.params-to-url]] if "the query" there means the URL's query rather than the `search` getter. With the reference implementation 5.59.2, an effect that reads `url.href` does not re-run in these programs: `new SvelteURL('https://a.test/p')` then `url.search = '?'` (href `https://a.test/p?`, under Node.js) or `url.hash = '#'` (href `https://a.test/p#`); `new SvelteURL('https://a.test/p?')` then `url.searchParams.sort()` (href `https://a.test/p`); and `new SvelteURL('https://a.test/p?#')` then `url.hash = ''` (href `https://a.test/p?`). The last two also hold in Chromium 158; there `url.search = '?'` leaves no `?`, so that case does not arise. [[ref:lib.reactivity.url.composite]] was satisfied (no component changed), so the requirements and the algorithm agreed with the implementation, and the general sentence of [[ref:sec-reactive-builtins]] did not hold for `href`. The algorithm now has [[HrefSource]] and [[OriginSource]], which every setter updates, and [[ref:lib.reactivity.url.composite]] requires the re-run; the JSDoc of `SvelteURL` says that readers of `href` are re-evaluated when the URL changes, so the reference implementation's behavior is a defect ([[ref:sec-annex-f-url-href]], test `20-stdlib-reactivity/url-href-empty-query`). The model still implements the earlier getters, which read only the component sources: `href_stale`, `href_stale_sort` and `origin_stale` are about that earlier algorithm, which is the reference implementation's.
- **`origin` of `SvelteURL`.** For a `blob:` URL the built-in `origin` is that of the URL in its path, not a function of the protocol, the hostname and the port: `origin_stale` computes `href` set from `blob:https://a.test/0` to `blob:https://b.test/0`, which changes `origin` and no source it reads. In Node.js the effect does re-run, because the built-in `origin` getter of Node.js reads `this.pathname`, which `SvelteURL` overrides with a getter of [[PathnameSource]]. In a browser it does not: with the reference implementation 5.59.2 bundled for the browser and run in Chromium 158, after `new SvelteURL('blob:https://a.com/x')` and `url.href = 'blob:https://b.com/x'`, `url.origin` is `https://b.com` and the effect that read it last saw `https://a.com`. [[OriginSource]] now makes such an effect re-run.

### The executable and the tests {#sec-annex-d-stdlib-full-tests}

`svelte-model stdlib-full` takes an object whose `kind` is `tween`, `easing`, `interpolate`, `spring`, `invalidate`, `derived`, `tostore`, `on`, `from-action` or `window`, as described at the top of `SvelteStdlib/FullCommand.lean`. `node tools/gen-lean-stdlib-full-tests.js` (options `--count`, `--seed`, `--out`, `--clean`) writes into `tests/suite/90-formal-stdlib-full`: `tween-NNN` (superseding movements, only programs on which both machines agree), `easing-NNN` (the families that use `Math`, with `ratMath`), `interp-NNN` (nested values through a `Tween` with linear easing; programs on which GetInterpolator throws are not kept), `spring-NNN` (a second `set`, plain, instant or with `preserveMomentum`, and changes of the parameters; only programs whose margin to the precision threshold stays above 1e-6), `invalidate-NNN`, `derived-NNN` and `tostore-NNN` (logs of calls; `toStore` only where both variants agree), `on-NNN` (a click along a path with delegated handlers and listeners added with `on`), `from-action-NNN` (without the implementation-defined number of calls of `fn` during the application), `window-NNN` (an effect that reads one export, with changes of the property, events of the export's types and of other types, flushes and the destruction of the effect; the values the effect reads come from the model, and the server variant reads undefined) and `url-NNN`. The `url-NNN` tests use the host as the oracle, as `date-NNN` does: the generator replays the program on the `URL` of Node.js and, by `sync_run`, `composite_no_lost_change` and `component_notified`, the test expects every effect to see the built-in value after each flush and the effect of each component to re-run exactly when the component changes (programs in which `href` changes without a component are not kept). When this section was written, the generator with seed 1 and count 12 produced 127 tests (194 runs with the hydrate and server variants), and all of them passed against the reference implementation 5.59.2, also when the `window-NNN` tests ran alone.

### Simplifications {#sec-annex-d-stdlib-full-simplifications}

- **SvelteURL.** The URL Standard is the parameter `Oracle`; CheckMutation, the constructor's errors, brand checks and a `SvelteURLSearchParams` created on its own beyond its construction are not modelled. [[HrefSource]] and [[OriginSource]] of [[ref:sec-svelteurl]] are not modelled: the getters `href` and `origin` read the component sources only, as in the earlier algorithm (see the findings).
- **Tween and Spring.** Numbers only, easing as a function of the model, no promises, no `duration` function, no `Tween.of` or `Spring.of`; [[ref:sec-createframetask]] is a list of tasks run in creation order. The `tweened` store is modelled for numbers and its `set` with a duration of 0 follows this document.
- **GetInterpolator.** Object identity is not modelled (two objects are never IsStrictlyEqual), nor objects with keys that are integer indices (their enumeration order), nor values other than those of `JV`. `a[k]` reads only own keys: a key missing from a but inherited by it (for example a `__proto__` key of `JSON.parse` output) is undefined in the model, where the algorithm follows the prototype chain.
- **Easing.** `ratMath` is one instance of `MathOracle`, not a model of the host's `Math`; IEEE 754 rounding is not modelled.
- **Stores.** Values are primitives other than NaN, for which SafeNotEqual is inequality. Invalidate callbacks only subscribe and unsubscribe; a `set` made during a delivery is not modelled for them. The derived store has one writable dependency. `toStore` has one source read by get, and its render effect runs at a flush. `readonly` is not modelled.
- **Window.** The property values, events and frames are operations of the model; each event type of an export is one listener of start. The polling of `screenLeft` and `screenTop` is one frame at a time. For `devicePixelRatio`, the `change` event of the watched list is dispatched exactly when whether the ratio equals the watched one changes (the match state of `(resolution: Xdppx)`), and its `current` getter is not modelled beyond [[Source]].
- **on.** One bubbling event along a path ending at the delegation root, delegated handlers and handlers added with `on` that do not throw, `on` listeners added after the root was created; `stopImmediatePropagation()` is not modelled. The loop of step 13 of DispatchDelegated checks the stop flag only after a node that has a handler, which differs from the algorithm only when the flag is already set on entry, a case the model never reaches.
- **fromAction.** The attachment is applied once; `fn` reads one signal; a change is a write of that signal followed by a flush.

## Iterators, server variants, URL sources and toStore with its parent {#sec-annex-d-stdlib-ext}

The files `SvelteStdlib/Ext*.lean` extend the models of [[ref:sec-annex-d-stdlib]] and [[ref:sec-annex-d-stdlib-full]]. They follow the same conventions, and `SvelteStdlib/AxiomsExt.lean` has a `#guard_msgs` for each of their 43 theorems.

| File | Content |
|---|---|
| `SvelteStdlib/ExtURL.lean` | `XSt`: the state of `FullURL` with [[HrefSource]] and [[OriginSource]]; the constructor ([[ref:sec-svelteurl-constructor]]) over a parser oracle; the brand checks of the getters |
| `SvelteStdlib/ExtServer.lean` | the server variants of `SvelteSet` and `SvelteDate`; [[SetData]] with ~empty~ elements and the built-in Set iterators (ECMA-262 CreateSetIterator) |
| `SvelteStdlib/ExtToStore.lean` | `toStore` with the effect that was active when it was called |
| `SvelteStdlib/ExtCommand.lean` | the subcommand `stdlib-ext` |
| `SvelteStdlib/AxiomsExt.lean` | the axiom audit of these files |
| `tools/gen-lean-stdlib-ext-tests.js`, `tests/suite/90-formal-stdlib-ext/` | the test generator and its tests |

### Theorems {#sec-annex-d-stdlib-ext-theorems}

**[[HrefSource]] and [[OriginSource]].** `XSt` adds the two sources to the state of `FullURL`; every operation performs the InternalSet of step 6 of [[ref:sec-svelteurl-setters]] after it. An operation calls the built-in setter at most once and nothing after step 6 changes the URL record (`xstep_url`, `xstep_same_url`), so this gives the values and versions of the algorithm. `xrun_base` says that the rest of the state is that of `FullURL`, so its theorems still apply. With no hypothesis on the URL Standard (no `Laws`, no `Determined`), a reaction that read `href` or `origin` and is not notified after any history would read the same value again ([[ref:lib.reactivity.url.composite]]):

```lean
theorem composite_no_lost_change_x (σ : XSt U) (hs : XSync O σ) (os : List Op) (r : Read)
    (hr : r = .href ∨ r = .origin) (hn : ¬ XNotified (xrun O σ os) (xdeps σ r)) :
    urlRes O (xrun O σ os).base.url r = urlRes O σ.base.url r
```

`composite_rerun`: an operation that changes the built-in `href` or `origin` notifies its readers. `composite_first_kept`: every reader notified by the earlier getters is still notified. `href_stale_fixed`, `href_stale_sort_fixed` and `origin_stale_fixed` compute the three examples of [[ref:sec-annex-d-stdlib-full-findings]], now notified.

**Constructor and brand checks** ([[ref:lib.reactivity.url.constructor]], [[ref:sec-svelteurl-constructor]], [[ref:sec-svelteurl-getters]]). The URL parser is a parameter `Parser U`, with the hypothesis `Reparse` (parsing the serialization of a parsed URL gives it back). `construct_spec`: without `new` the constructor throws a TypeError; it throws a TypeError exactly when the built-in parser fails; otherwise every source holds the built-in getter of the record, so every read returns what `new URL(url, base)` returns. `construct_svelte`: a `SvelteURL` argument gives the same object as its `href` String, and records the dependencies of a read of `href`, so a reaction that constructs from it re-runs when its `href` changes. `brand_checks`: a getter of `SvelteURL.prototype` called on a `URL` or another object throws a TypeError, and a getter of `URL.prototype` called on a `SvelteURL` returns the same value but records nothing. These three theorems restate the definitions `construct`, `sGet` and `uGet` (`construct_spec` under `Reparse`; three of the four parts of `brand_checks` hold by `rfl`, and the fourth only uses that the component source holds the built-in getter, `Sync`), so the constructor and the brand checks are defined, not derived. The brand checks of the setters (step 3 of [[ref:sec-svelteurl-setters]]) and the constructor and brand checks of `SvelteURLSearchParams` are not modelled.

**Server variants** ([[ref:lib.reactivity.variants.server-builtins]], [[ref:lib.reactivity.builtins.subclass]]). `set_client_server_agree`: for any sequence of reads and writes, the reads of a client `SvelteSet` return what a built-in `Set` returns, from `SMap.client_server_agree` and the correspondence of the writes (`builtinWrite_toMap`). For `SvelteDate`, when IsStrictlyEqual on time values implies identity:

```lean
theorem date_client_server_agree (O : Oracle T R M) (hT : ∀ a b, O.seqT a b = true → a = b)
    (σ : St T R M) (hg : Good O σ) (os : List (Op T M)) :
    Pw (Agree O) (clientRun O σ os) (serverRun O σ.time os)
```

each read of the client returns the built-in `Date`'s result or a value IsStrictlyEqual to it.

**Iterators** ([[ref:sec-svelteset-values]], [[ref:sec-svelteset-keys]], [[ref:sec-svelteset-entries]], [[ref:sec-svelteset-iterator]], [[ref:lib.reactivity.set.iterate]]). [[SetData]] is a list in which `delete` and `clear` replace elements with ~empty~, and an iterator is the index of the closure of CreateSetIterator and whether its generator has returned. `compact_write` and `client_setdata`: its elements are written as the elements of `SetReq.lean`. `drain_all` and `values_iterator`: an iterator drained with no write in between yields the elements in insertion order, which the read `values` returns. `remaining_write`: a write between two calls of `next` changes what the iterator will yield as it changes the set (a new element at the end, a deleted one no longer, nothing after `clear()`), and an iterator that has returned yields nothing more, even after an `add`. Since the iterator is the built-in one in both variants, these hold on the client and on the server.

**`toStore` and its parent** ([[ref:lib.store.tostore.outlives-parent]], [[ref:reactivity.effect.root-independent]], [[ref:sec-destroyeffectchildren]]). The root effect of step 3.d of [[ref:sec-store-tostore]] is a child of the effect P that was active when `toStore` was called. Destroying or re-running P performs DestroyEffectChildren(P), which makes the root independent, and a flush runs the render effect only if its root is independent or P is in the tree. For every program in which the store is started only while P is not destroyed, the calls of get and the values delivered are those of `FullStore` without P, so `tostore_update` applies after P is destroyed:

```lean
theorem tostore_outlives_parent (σ : PS V) (hr : Reach σ) (os : List (POp V))
    (hs : StartsAlive σ os) :
    (prun .spec σ os).ts = trun .spec σ.ts (onlyT os)
```

`tostore_late_start` computes the program that `StartsAlive` excludes; see the findings.

### The executable and the tests {#sec-annex-d-stdlib-ext-tests}

`svelte-model stdlib-ext` takes an object whose `kind` is `set-iter` (iterators created and advanced between writes; the elements yielded) or `tostore-parent` (the log with P and the log of the model without P), as described at the top of `SvelteStdlib/ExtCommand.lean`.

`node tools/gen-lean-stdlib-ext-tests.js` writes four families into `tests/suite/90-formal-stdlib-ext/`: `iter-NNN` (iterators of the four kinds, advanced between `add`, `delete` and `clear`; client and server), `server-NNN` (a program on a `SvelteSet` and a `SvelteDate` compared read by read with a built-in `Set` and `Date` replaying it, with the host as the oracle; client and server; the expected values are computed by the built-ins at run time, not by the model: the theorems say that they agree), `tostore-NNN` (`toStore` called in an `$effect`, with subscriptions, writes, flushes and the destruction or a re-run of that effect, in programs that satisfy `StartsAlive`; every program subscribes first, keeps a subscriber after P is destroyed, and ends with two writes and flushes after P is destroyed; every write changes the value of the source, since `FullStore` marks the render effect dirty on every write; client) and `url-NNN` (the constructor with Strings, `URL` and `SvelteURL` objects, with and without a base, valid or not, and without `new`; the brand checks; an effect that constructs a `SvelteURL` from another one, which is then written; the expected values are computed by the built-in `URL` at run time, the oracle of the model). By default `url-NNN` writes only change `href` by changing a component, since the reference implementation lacks [[HrefSource]] ([[ref:sec-annex-f-url-href]]); `--defects` adds `hash = '#'`, and those tests fail against the reference implementation as that Annex F entry says (seed 4, count 8: 1 of 8 `url` tests). The suite is generated with `--seed 1 --count 6` (24 tests, 42 runs with the server variants) and passes against `svelte` 5.59.2, and so do seeds 2 and 3 with `--count 10` (40 tests each). It is registered in `tools/check-lean-tests.js` as `stdlib-ext`.

### Findings {#sec-annex-d-stdlib-ext-findings}

**Inconsistent: `toStore` started, or restarted, after its effect is destroyed.** [[ref:lib.store.tostore.update]] says that while the store has subscribers, a change of the signals read by get is delivered when effects are flushed, and the prose of [[ref:sec-store-tostore]] says that get keeps running until the last subscriber unsubscribes. The algorithm does not do this when the store is started (its first subscription, or a subscription after the last one was removed) after the effect P that was active when `toStore` was called has been destroyed: step 3.c makes P the ActiveEffect, step 6 of [[ref:sec-createeffect]] appends the root effect to P's children although P is destroyed, and no DestroyEffectChildren(P) will run again, so the root is never independent and never traversed. `tostore_late_start` computes `[destroyP, sub, write 1, flush]`: the subscriber receives 0 and never 1; the model gives the same for `[sub, destroyP, unsub, sub, …]`, a store that worked after P was destroyed and is restarted. The reference implementation behaves the same; it sets `active_effect` to the captured P before `effect_root` and restores it afterwards ([index-client.js](https://github.com/sveltejs/svelte/blob/b3d8f3e68d996ba3bfc9e26010b80c080d689e02/packages/svelte/src/store/index-client.js#L47-L75)): with `toStore` called inside `$effect` in `$effect.root`, the root destroyed, then `subscribe`, `s = 1`, `flushSync()`, `s = 2`, `flushSync()`, the log is `get, get, get, {run: 0}` against `svelte` 5.59.2; and a store subscribed before the destruction, which delivers `{run: 1}` after it, then unsubscribed, subscribed again and written twice, gives the new subscriber the current value 1 and neither write. [[ref:lib.store.tostore.outlives-parent]] covers only stores that already have subscribers when the effect is destroyed. [[ref:lib.store.tostore.update]] now excludes this case, and whether such a store delivers changes is implementation-defined ([[ref:sec-store-tostore]], Annex E), with the question recorded in [[ref:sec-annex-f-unclear]]; the algorithm, the model and the reference give no delivery, and the generated tests, whose stores are started while P is alive (`StartsAlive`), do not assert it.

### Not proved, and simplifications {#sec-annex-d-stdlib-ext-not-proved}

- **`readonly`** ([[ref:lib.store.readonly]]) is still not modelled: it delegates `subscribe`, and a model would restate it.
- **URL.** The two new sources are set at the end of each operation, which is equivalent only because an operation calls the built-in setter at most once (`xstep_url`). CheckMutation, the `URL` objects' own `toString` being replaced by user code, and a `base` argument that is a `URL` object are not modelled. `Reparse` is a hypothesis; the URL Standard has it for every URL the parser returns.
- **Iterators.** One `SvelteSet`; `entries()` is modelled as `values()` (the test checks that it yields `[v, v]`). `forEach` and the set-like methods are not modelled as iterators.
- **Dates.** The server agreement is for reading methods without arguments; with arguments the client returns the host's result directly ([[ref:sec-annex-d-stdlib-theorems]]).
- **`toStore`.** One effect P without its own parent; P is a user effect whose re-run happens at a flush (the test re-runs it through a source it reads). The order of the traversal between the render effect of the store and the re-run of P is not modelled; it does not change the log.
- **Restating theorems.** `xrun_base`, `brand_checks`, `xsync_step`, `construct_spec` and `construct_svelte` unfold their definitions.
- **Not modelled.** The brand checks of the setters of `SvelteURL` (RequireInternalSlot, step 3 of [[ref:sec-svelteurl-setters]]), and the constructor and the brand checks of `SvelteURLSearchParams`.
- **Writes of an equal value.** `FullStore` marks the render effect of `toStore` dirty on every write of the source; with `$state`, a write of an equal value marks nothing. The generator writes only new values.

## URL objects in a heap, and readonly stores {#sec-annex-d-stdlib-el-int}

The files `SvelteStdlib/ELInt*.lean` take the models of `SvelteURL` ([[ref:sec-annex-d-stdlib-full]], `FullURL.lean`) and of the store machine ([[ref:sec-annex-d-stdlib]], `Store.lean`) over whole programs. `SvelteStdlib/AxiomsELInt.lean` has a `#guard_msgs` for each of their 48 theorems.

| File | Content |
|---|---|
| `SvelteStdlib/ELIntURL.lean` | a heap of objects (`HObj`: built-in `URL` and `URLSearchParams` objects, `SvelteURL` objects with their `searchParams`, standalone `SvelteURLSearchParams`, other objects with the result of their ToString) with ConstructingURL; programs (`HOp`) of `new SvelteURL(url, base)` with a String or an object as url (converted with ToString, `argStr`, from the heap), `SvelteURL` and `SvelteURLSearchParams` called without `new`, the built-in constructors, `new SvelteURLSearchParams(init)`, and calls of the getters and setters of `SvelteURL.prototype` and of the reading (`get`, `has`, `toString`, `size`) and writing methods of `SvelteURLSearchParams.prototype` with any object as the this value; the constructor step by step ([[ref:sec-svelteurl-constructor]] steps 1 to 7: step 3 parses the `href` of the record of step 2 again, step 6 constructs the `searchParams` object, linked through ConstructingURL, [[ref:sec-svelteurlsearchparams-constructor]]) |
| `SvelteStdlib/ELIntReadonly.lean` | the actions that holders of `readonly` handles can make (`NoSet`, `ROnly`), `ReachP`, the reachable states of the store machine from a given program, and the objects themselves (`Handle`: a store as `writable` returns it, or the object that `readonly(x)` returns) with the calls on them (`HCall`) and the actions they perform (`lower`) |
| `SvelteStdlib/AxiomsELInt.lean` | the axiom audit of these files |

The URL Standard stays an oracle (`FullURL.Oracle` with its `Laws`, the parser `Parser`, and the hypothesis `Reparse`: the parser parses the serialization of a URL record to a record with the same components), never an axiom.

### Theorems {#sec-annex-d-stdlib-el-int-theorems}

- **Invariant of the heap** ([[ref:sec-svelteurl-constructor]], [[ref:sec-svelteurlsearchparams-constructor]], [[ref:lib.reactivity.url.search-params-identity]]). `heap_inv` (under `Laws` and `Reparse`): for every program from the empty heap, ConstructingURL is null between operations; every `SvelteURL` satisfies `Sync` of `FullURL.lean` (its component sources hold the built-in getters of its URL record, and the list of its `searchParams` is the list of its query), and its `searchParams` object is the one created with it, to which no other object is linked; every `SvelteURLSearchParams` that the program constructs is unlinked and satisfies `Sync`.
- **Brand checks of `SvelteURL`** ([[ref:sec-svelteurl-getters]] step 2, [[ref:sec-svelteurl-setters]] steps 3 and 5). In every reachable heap, a getter called on an object that is not a `SvelteURL` (a built-in `URL`, a `SvelteURLSearchParams`, any other object) throws a TypeError and changes nothing, and on a `SvelteURL` returns the URL Standard's getter of its URL record:

  ```lean
  theorem brand_get (hl : Laws O) (hrp : Reparse O P) (os : List HOp) (i : Nat) (c : Comp) :
      let h := (hrun O P u0 Heap.empty os).1
      (hstep O P u0 h (.get i c)).1 = h ∧
      ((∀ σ, h.objs[i]? ≠ some (.surl σ)) → (hstep O P u0 h (.get i c)).2 = .typeError) ∧
      (∀ σ, h.objs[i]? = some (.surl σ) → (hstep O P u0 h (.get i c)).2 = .val (O.get σ.url c))
  ```

  `brand_set`: a setter called on an object that is not a `SvelteURL` throws a TypeError before the built-in setter, and the heap is unchanged.
- **Brand checks of `SvelteURLSearchParams`** ([[ref:sec-svelteurlsearchparams-reading]], [[ref:sec-svelteurlsearchparams-writing]]). `brand_read`: in every reachable heap, a reading method called on an object without [[URLObject]] (a built-in `URLSearchParams` included) throws a TypeError and changes nothing; on the `searchParams` object of a `SvelteURL` it returns the value on the query of that URL record, and on a standalone `SvelteURLSearchParams` the value on its list:

  ```lean
  theorem brand_read (hl : Laws O) (hrp : Reparse O P) (os : List HOp) (i : Nat) (m : RMeth) :
      let h := (hrun O P u0 Heap.empty os).1
      (hstep O P u0 h (.pread i m)).1 = h ∧
      ((∀ j, h.objs[i]? ≠ some (.params j)) → (∀ σ, h.objs[i]? ≠ some (.sparams σ)) →
        (hstep O P u0 h (.pread i m)).2 = .typeError) ∧
      (∀ j, h.objs[i]? = some (.params j) →
        ∃ σ, h.objs[j]? = some (.surl σ) ∧ (hstep O P u0 h (.pread i m)).2 = readL O m (O.params σ.url)) ∧
      (∀ σ, h.objs[i]? = some (.sparams σ) → (hstep O P u0 h (.pread i m)).2 = readL O m σ.list)
  ```

  `brand_write`: a writing method called on such an object throws a TypeError and the heap is unchanged.
- **Constructor** ([[ref:lib.reactivity.url.constructor]], [[ref:sec-svelteurl-constructor]] steps 1 and 3). `ctor_errors`: in every reachable heap, calling `SvelteURL` or `SvelteURLSearchParams` without `new`, or `new SvelteURL` with a URL that does not parse, throws a TypeError and creates no object. `ctor_copy`: `new SvelteURL(x)` of a `SvelteURL` `x` creates a `SvelteURL` whose getters return those of `x` (under `Reparse`).
- **Other objects and independence** ([[ref:lib.reactivity.url.component]]). `foreign_stable`: no program changes a built-in `URL`, a built-in `URLSearchParams` or another object through these prototypes. `hrun_frame`: a `SvelteURL` that no operation of a program targets (no setter on it and no writing method on its `searchParams`) is unchanged by the program. `copy_independent`: after `new SvelteURL(x)`, whatever a later program does to `x` and to every other object, the getters of the copy return what those of `x` returned when the copy was made.
- **readonly** ([[ref:lib.store.readonly]], [[ref:sec-store-readonly]] steps 1 to 5, with [[ref:sec-store-writable]], [[ref:sec-storesubscribe]], [[ref:sec-storeset]], [[ref:sec-store-get]], [[ref:sec-derivedstart]]). For every reachable state of the store machine from a program in which user code holds only readonly handles of a writable store `s0` (no `set` on `s0` in the program or in any run callback), the value of `s0` is its initial value or a value its own start function sets, whatever the subscriptions, `get` calls and derived stores over it:

  ```lean
  theorem readonly_value_mem (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
      (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) {prog : List (Act V)}
      (hp : NoSet s0 prog) {σ : St V} {k : List (Ctl V)} (h : ReachP c prog σ k) :
      (σ.store s0).value ∈ v0 :: start
  ```

  The objects of steps 1 to 5 are `Handle.ro x`, whose only own property is `subscribe`, bound to `x`. `lower_ro`: their `subscribe` and `get` perform those of `x`. `lowerP_noSet`: `set` on them throws a TypeError, so a program of calls that holds only readonly objects of `s0` performs no `set` on it. `readonly_objects` is `readonly_value_mem` for programs and callbacks of such calls. `readonly_value_const` is the case of a start function that sets nothing. `reachP_reach` shows that `ReachP` states are states of `Reach`. The proof goes through every operation of the machine: StoreSubscribe and the start of derived stores (`subscribe_G`, for every fuel), the unsubscriber and DerivedStart's stop (`unsubscribe_val`), `sync` and the delivery loop.

### Not proved, and simplifications {#sec-annex-d-stdlib-el-int-not-proved}

- **URL.** The getters, setters and the parser of the URL Standard are oracles, and `Reparse` is a hypothesis about them. The reading methods are `get`, `has`, `toString` and `size` (`readL`); `getAll`, iteration, `keys`, `values` and `entries` are not modelled. The writing methods of a standalone `SvelteURLSearchParams` and the reactivity of the sources (which effects re-run, and the read of [[VersionSource]]) are those of `FullURL.lean`; the heap model only checks which object they reach. `brand_set`, `brand_write` and `ctor_errors` unfold one step of `hstep` in a reachable heap; their content is the definition of `hstep`, which transcribes the brand checks.
- **readonly.** `update` is a `set` in the store machine, and the `set` that a start function receives is modelled only as the values it sets synchronously when the store starts (`start`); values set later by that function (asynchronously, from a timer or a promise) are not modelled, so `readonly_value_mem` lists only the synchronous ones.
- **Tests.** No tests are generated from these files. The getter brand checks and the constructor are tested by [[ref:sec-annex-d-stdlib-ext-tests]]; the setter and `SvelteURLSearchParams` brand checks, the copy constructor and `readonly` are proved but not tested here.

## URL objects over whole programs, their iterators, and readonly stores set later {#sec-annex-d-stdlib-r20}

The files `SvelteStdlib/R20*.lean` take the heap machine of [[ref:sec-annex-d-stdlib-el-int]] (`ELIntURL.hstep`, `hrun`) and the store machine of [[ref:sec-annex-d-stdlib]] (`Store.step`, with `ELIntReadonly.ReachP`) over whole programs. Every definition cites the clauses it transcribes. `SvelteStdlib/AxiomsR20.lean` has a `#guard_msgs` for each of their 47 theorems.

| File | Content |
|---|---|
| `SvelteStdlib/R20URL.lean` | `Same` and `Keeps` (every object of a heap keeps its kind in every later heap, with versions that only grow, `FullURL.Le`), operations that throw a TypeError over programs, the number of `SvelteURL` objects, and reactions over the heap (`holder`) |
| `SvelteStdlib/R20Iter.lean` | the heap with the iterator objects of `keys()`, `values()`, `entries()` and `[Symbol.iterator]()` (`IHeap`, `istep`, `irun`), `getAll` and `forEach`, and `next()` of [Web IDL default iterator objects](https://webidl.spec.whatwg.org/#es-default-iterator-object) (an external standard, transcribed) |
| `SvelteStdlib/R20Readonly.lean` | programs that interleave the actions of user code holding only readonly handles with later calls of the `set` that the start function received (`SetsIn`, `ACall`) |
| `SvelteStdlib/R20Command.lean` | the subcommand `stdlib-r20`, with a concrete oracle for URLs `https://a.test/?<query>` (executable only) |
| `tools/gen-lean-stdlib-r20-tests.js`, `tests/suite/90-formal-stdlib-r20/` | the test generator and its tests |

### Theorems {#sec-annex-d-stdlib-r20-theorems}

- **Brand checks of setters and writing methods, and constructors, over programs** ([[ref:sec-svelteurl-setters]] steps 3 and 5, [[ref:sec-svelteurlsearchparams-writing]] step 2, [[ref:sec-svelteurl-constructor]] steps 1 and 2, [[ref:sec-svelteurlsearchparams-constructor]] step 1). `same_run`: an object of a reachable heap is, in every later heap, an object of the same kind. Hence, once an object without the `SvelteURL` brand exists, a setter called on it anywhere later in any program throws and the program behaves as without the call (`insert_set_fail`; `insert_write_fail` for the writing methods and objects without [[VersionSource]]; `insert_call_fail` for `SvelteURL` and `SvelteURLSearchParams` called without `new`; `insert_bad_url` for a URL that does not parse):

  ```lean
  theorem insert_set_fail (hl : Laws O) (hrp : Reparse O P) (os1 os2 os3 : List HOp) (i : Nat)
      (o : HObj U) (ho : (hrun O P u0 ELIntURL.Heap.empty os1).1.objs[i]? = some o) (hn : NotURL o)
      (s : Setter) (v : String) :
      hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2 ++ .set i s v :: os3) =
        ((hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2 ++ os3)).1,
          (hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).2 ++ .typeError ::
            (hrun O P u0 (hrun O P u0 ELIntURL.Heap.empty (os1 ++ os2)).1 os3).2)
  ```

  `erase_errors`: removing from any program every operation that threw gives the same final heap and the other results in order. `surl_count`: in every reachable heap the number of `SvelteURL` objects is the number of calls of `new SvelteURL` that returned normally.
- **Reactions in the heap** ([[ref:lib.reactivity.params.read]], [[ref:lib.reactivity.url.component]]). `heap_no_lost_change`: a reaction that read a component or the list of a `SvelteURL`, of its `searchParams` or of a standalone `SvelteURLSearchParams` in a reachable heap, and whose recorded versions are unchanged in the heap of any continuation, reads the same value there, whatever objects the continuation created or wrote through.
- **Reading methods and iterators** ([[ref:sec-svelteurlsearchparams-reading]], [[ref:lib.reactivity.url.search-params-identity]]). `brand_read_ext`: `getAll`, `forEach`, `keys`, `values` and `entries` throw a TypeError on an object without [[VersionSource]] and change nothing; on the `searchParams` of a `SvelteURL` they read the query of its current URL record. `next_follows_url`: in every reachable heap, `next()` of an iterator over the `searchParams` of a `SvelteURL` returns the entry at its index of the query of the current URL record (ReplaceParams replaces the list of the same object, step 5). `iter_drain`: without writes, `n + 1` calls of `next()` return the names, values or pairs of the list and then done. `iter_after_done`: an iterator whose index is the length of the list returns, after `append`, the appended pair (it is not done for ever); one whose index is past the end stays done. `sym_iter`: `[Symbol.iterator]` is Invoke(params, "entries"), so on a built-in `URLSearchParams` it returns an iterator over its list although `entries` of `SvelteURLSearchParams.prototype` throws there:

  ```lean
  theorem sym_iter (os : List IOp) (i : Nat) :
      let h := (irun O P u0 IHeap.empty os).1
      ((slist h.base i).isSome → istep O P u0 h (.symIter i) = istep O P u0 h (.iter i .entries)) ∧
      (∀ L, h.base.objs[i]? = some (.bparams L) →
        istep O P u0 h (.symIter i) = ({ h with iters := h.iters ++ [⟨i, .entries, 0⟩] }, .iter h.iters.length) ∧
        istep O P u0 h (.iter i .entries) = (h, .typeError)) ∧
      (blist h.base i = none → istep O P u0 h (.symIter i) = (h, .typeError))
  ```

- **readonly with values set later** ([[ref:lib.store.readonly]], [[ref:sec-store-readonly]], [[ref:sec-store-writable]], [[ref:sec-storeset]]). A start function may keep the `set` it receives and call it later; StoreSet does not check that the store is started. For every program that interleaves the actions of user code holding only readonly handles of `s0` with such later calls with values in `A`, in every reachable state:

  ```lean
  theorem readonly_async_mem (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
      (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) (A : List V)
      {prog : List (Act V)} (hp : SetsIn s0 A prog) {σ : St V} {k : List (Ctl V)}
      (h : ReachP c prog σ k) :
      (σ.store s0).value ∈ v0 :: start ++ A
  ```

  `readonly_objects_async` is the same for programs of calls on the objects that `readonly` returns; `readonly_async_nil` gives back `readonly_value_mem` of [[ref:sec-annex-d-stdlib-el-int]].

### The executable and the tests {#sec-annex-d-stdlib-r20-tests}

`svelte-model stdlib-r20` runs `irun` on a program of creations (`SvelteURL`, `SvelteURLSearchParams`, built-in `URLSearchParams`, other objects), writes (`append`, `set`, `delete`, the `search` setter) and reads (`getAll`, `forEach`, `keys`, `values`, `entries`, `[Symbol.iterator]`, `next()`) on objects of every kind, with the concrete oracle of `R20Command.lean`. `node tools/gen-lean-stdlib-r20-tests.js` writes `iter-NNN` into `tests/suite/90-formal-stdlib-r20/` (seed 1, 10 tests, client only: in the server variant `SvelteURLSearchParams` is the built-in): each method is called through `SvelteURLSearchParams.prototype` or the property descriptor of `SvelteURL.prototype` with the object as this value, and each result, a thrown TypeError included, is compared with the model. All 10 pass against `svelte` 5.59.2, and so do seeds 2 to 5 with `--count 15` (60 tests). It is registered in `tools/check-lean-tests.js` as `stdlib-r20`.

### Not proved, and simplifications {#sec-annex-d-stdlib-r20-not-proved}

- **URL.** The URL Standard stays an oracle with `Laws` and `Reparse`; the theorems that do not need them (`insert_call_fail`, `insert_bad_url`, `iter_drain`, `sym_iter`) do not assume them. Web IDL iterators are transcribed, not derived. An object other than the URL objects has no method `entries` in the model (user code could give it one, and `[Symbol.iterator]` would call it); the callback of `forEach` writes nothing.
- **Reactivity.** `heap_no_lost_change` is stated for the versions of `FullURL.lean`: which reactions re-run is the condition `Notified` of a recorded dependency list, not runs of the effect machine of `SvelteReactivity`, and the read of [[VersionSource]] by a reading method is the dependency of `FullURL.deps`, not an operation of the heap.
- **readonly.** The later calls of `set` are actions of the program with values in a given list `A`; when the event loop runs them (a timer, a promise) is not modelled, and neither is the value a start function computes from earlier values (`update`).
- **toStore.** A `toStore` store started after its parent effect was destroyed is implementation-defined ([[ref:sec-store-tostore]]) and is still not modelled.

## Later calls of set run by the event loop {#sec-annex-d-stdlib-r1920b}

`SvelteStdlib/R1920BLoop.lean` puts the store machine of [[ref:sec-annex-d-stdlib]] (`Store.step`) in an event loop ([HTML event loop processing model](https://html.spec.whatwg.org/multipage/webappapis.html#event-loop-processing-model), an external standard, as far as this model needs it). A state `ESt` has the store machine, the control stack of the task that runs, the tasks of user code not yet run (a program, in order) and the pending later calls of the `set` that the start function of the store `s0` received ([[ref:sec-store-writable]]). A step (`EStep`) is a step of the store machine, or, when the control stack is empty (run to completion), the next user task or any pending later call, or the start function's closure scheduling a later call with a value of `A`. `EReach` is the set of states reached from the initial state. `SvelteStdlib/AxiomsR1920B.lean` has a `#guard_msgs` for each of its 5 theorems, all with the standard axioms only.

### Theorems {#sec-annex-d-stdlib-r1920b-theorems}

- **Every run of the event loop is a run of the store machine** ([[ref:sec-svelte-store]]). `step_append`: a step of the store machine does not read the control stack below its head. `eReach_reachP`: every reached state is a reachable configuration (`ReachP`) of the program made of the tasks the loop ran, in order: user tasks of the program and later calls of `set` on `s0` with values of `A`.
- **readonly with later calls of set** ([[ref:lib.store.readonly]], [[ref:sec-store-readonly]], [[ref:sec-store-writable]], [[ref:sec-storeset]], [[ref:sec-storesubscribe]], [[ref:sec-store-get]]). For every program of user tasks holding only readonly handles of `s0`, and every run of the event loop in which the start function schedules later calls of its `set` with values in `A`, fired in any order between the user tasks, in every reached state the value of `s0` is its initial value, a value its start function sets synchronously, or a value of `A` (from `readonly_async_mem` of [[ref:sec-annex-d-stdlib-r20]]); `loop_value_nil` is the case without later calls:

  ```lean
  theorem loop_value_mem (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
      (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) (A : List V)
      {prog : List (Act V)} (hp : NoSet s0 prog) {e : ESt V} (h : EReach c s0 A prog e) :
      (e.σ.store s0).value ∈ v0 :: start ++ A
  ```

### The executable and the tests {#sec-annex-d-stdlib-r1920b-tests}

The tests use `svelte-model store` on the sequence of tasks of one run of the loop. `node tools/gen-lean-stdlib-r1920b-tests.js` writes `later-NNN` into `tests/suite/90-formal-stdlib-r1920b/` (seed 1, 10 tests, client and server): store 0 is a writable store whose start function sets its `start` values synchronously and, the first time it runs, schedules later calls of its `set` one timer task after the other (`setTimeout` with delay 0); user code holds only `readonly(store 0)` (subscriptions, `get`, and derived stores over it) and sets the other writable stores; the program runs in chunks, one timer task each, so the later calls fire between them, sometimes while the store has no subscribers ([[ref:lib.store.writable.idle-set]]). The generator replays the order of the timer tasks (Node runs timers with the same delay in the order they were scheduled, and the microtasks of each before the next one) to get the `user` and `fire` steps, and the test checks the log against the model, that the readonly object has `subscribe` as its only own property, and `loop_value_mem` for every value of store 0 that a subscriber or `get` sees. All 10 pass against `svelte` 5.59.2 (20 runs), and so do seeds 2 to 5 with `--count 15` (120 runs). It is registered in `tools/check-lean-tests.js` as `stdlib-r1920b`. No defect was found in this area.

### Not proved, and simplifications {#sec-annex-d-stdlib-r1920b-not-proved}

- The event loop is modelled only as far as needed: one task at a time, run to completion, any pending later call may fire. Microtasks, timer delays and the order in which a host runs timers are not modelled; the theorem holds for every order, and the tests rely on Node's order for timers with equal delay.
- The later values are a given list `A`, not computed by the closure from earlier values (`update`), and the closure may schedule at any time, not only after its start function ran; the theorem therefore over-approximates.
- **Still not modelled** in chapter 20: which reactions of the heap re-run as runs of the effect machine of `SvelteReactivity` (it is still the condition `Notified` of [[ref:sec-annex-d-stdlib-r20-not-proved]]), the URL Standard (an oracle), the Web IDL iterators (transcribed), and a `toStore` store started after its parent effect was destroyed (implementation-defined, [[ref:sec-store-tostore]]).

## Reactions that read URL objects, and flushes {#sec-annex-d-stdlib-r1920b-react}

`SvelteStdlib/R1920BReact.lean` adds reactions to the heap of URL objects of [[ref:sec-annex-d-stdlib-el-int]]. A state `RSt` has the heap, the reactions of the program and its heap operations so far. A reaction (`Rx`) is a list of reads (`RRead`: a getter of the `SvelteURL` at an index, [[ref:sec-svelteurl-getters]], or a reading method of a `searchParams` list, [[ref:sec-svelteurlsearchparams-reading]] step 3); when it runs (`runRx`), each read of an object that has the sources (`holder`) records the state it read, whose versions are the dependencies that [[ref:sec-get]] records (`FullURL.deps`), and a read of another object throws (the brand checks) and records nothing. An operation (`ROp`) is a heap operation (`hstep`: constructors, setters and writing methods of every kind of object), the first run of a new reaction, or a flush ([[ref:sec-flush]]) that runs again every reaction that is notified (`dirty`: a version that one of its reads recorded changed, `FullURL.Notified`).

`SvelteStdlib/R1920BReactMachine.lean` runs the same reactions as effects of the effect machine of Annex D.1 (`SvelteReactivity`), so that which reactions re-run is decided by that machine, not by `dirty`. Each component source of a `SvelteURL` and the [[VersionSource]] of its `searchParams`, read through the object at index `k` (`holder`), is the machine source `enc k s`, whose value is the value of the source (`cellVal`: the string of a component, the counter of [[VersionSource]] together with the list it versions). The graph `graphOf rxs` has one top-level `user` effect per reaction, whose function reads with Get ([[ref:sec-get]]) the sources of each of its reads (the table of [[ref:sec-svelteurl-getters]], [[ref:sec-svelteurlsearchparams-reading]] step 3), and no derived and no teardown. A run (`mrun`, operations `MOp`) starts from the empty heap and `init` of the machine (every effect created and scheduled, [[ref:sec-createeffect]]); a heap operation is `hstep` followed by Set ([[ref:sec-set]], [[ref:sec-internalset]]) of every source of every object of the heap to its value (`ups`, `setAll`), so that by InternalSet step 1 exactly the sources that the operation changed get a new version and mark their effects ([[ref:sec-markreactions]]); a flush is the flush of the machine with any round limit, whatever its outcome.

### Theorems {#sec-annex-d-stdlib-r1920b-react-theorems}

**On the effect machine** (`R1920BReactMachine.lean`; [[ref:lib.reactivity.url.component]], [[ref:lib.reactivity.params.read]], [[ref:sec-flush]], [[ref:reactivity.inv.no-lost-updates]]). For every list of reactions `rxs` and every program of heap operations and flushes:

```lean
theorem machine_react_current (prog : List MOp) :
    let s := mrun O P u0 rxs (MS.init rxs) prog
    ∀ e < rxs.length, s.m.dead e = false → (s.m.susp e = false ∨ s.m.effDeps e ≠ []) →
      e ∉ s.m.failed →
      (s.m.effStatus e = .clean ∧ ∀ x ∈ rxs.getD e [], ∀ σ, holder s.h x.k = some σ →
        ∀ src ∈ FullURL.srcs x.r,
          SvelteReactivity.lookup (s.m.effDeps e) (.src (enc x.k src)) = some (cellVal σ src)) ∨
      (s.m.effStatus e ≠ .clean ∧ (s.m.inert e = false → e ∈ s.m.sched ∨ e ∈ s.m.held))

theorem machine_flush_fresh (prog : List MOp) (n : Nat) :
    let s := mrun O P u0 rxs (MS.init rxs) prog
    ∀ st', SvelteReactivity.flush (graphOf rxs) n s.m = .ok st' →
    ∀ e < rxs.length, st'.live e = true → e ∉ st'.held → (st'.susp e = false ∨ st'.effDeps e ≠ []) →
      e ∉ st'.failed → st'.effStatus e = .clean ∧ st'.effRan e = true ∧
      ∀ x ∈ rxs.getD e [], ∀ σ, holder s.h x.k = some σ → ∀ src ∈ FullURL.srcs x.r,
        SvelteReactivity.lookup (st'.effDeps e) (.src (enc x.k src)) = some (cellVal σ src)
```

- `machine_react_current`: in every reached state, every reaction that exists and whose last run did not throw is either clean, and then its last run read, for every source of every read of an object of the heap, the current value of that source, or not clean, and then it is scheduled for the next flush unless it is inert (or was dropped by an earlier flush that hit the round limit, `held`). This is Theorems G and H of Annex D.1 (`dirty_scheduled`, `clean_effects_current`) transported to the heap through the invariant `MInv` (`mrun_inv`: the machine state is reachable and every machine source holds the value of its heap source, `Mirror`), which needs `flush_ostep` of [[ref:sec-annex-d-lean]] (a flush whose effects never write keeps the sources).
- `machine_flush_fresh`: after a flush that completes, every such reaction that is not inert and was not dropped is clean, has run, and read the current value of every source of every read (Theorem H', `no_lost_updates`). `machine_flush_seen` restates it for the reads of a component or of a `searchParams` list as the result of the read (`FullURL.result`).
- No hypothesis on the URL Standard is needed for these three theorems; the exclusions (`held`, `failed`, a suspended effect) are those of Theorem H', which no operation of these programs causes but which the theorems do not prove absent.

**On the flush of the model** (`R1920BReact.lean`). For every program of heap operations, runs of new reactions and flushes, from the empty heap ([[ref:lib.reactivity.url.component]], [[ref:lib.reactivity.params.read]]):

```lean
theorem react_inv (hl : Laws O) (hrp : Reparse O P) (prog : List ROp) :
    let s := rrun O P u0 RSt.empty prog
    ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, e.x.ok →
      ∃ σ', holder s.h e.x.k = some σ' ∧
        (¬ FullURL.Notified σ' (FullURL.deps e.σ e.x.r) → FullURL.result O σ' e.x.r = FullURL.result O e.σ e.x.r)

theorem changed_notified (hl : Laws O) (hrp : Reparse O P) (prog : List ROp) :
    let s := rrun O P u0 RSt.empty prog
    ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, e.x.ok → ∀ σ', holder s.h e.x.k = some σ' →
      FullURL.result O σ' e.x.r ≠ FullURL.result O e.σ e.x.r → dirty s.h ρ = true

theorem flush_clean (prog : List ROp) :
    let s := rrun O P u0 RSt.empty (prog ++ [.flush])
    ∀ ρ ∈ s.rx, dirty s.h ρ = false

theorem flush_fresh (hl : Laws O) (hrp : Reparse O P) (prog : List ROp) :
    let s := rrun O P u0 RSt.empty (prog ++ [.flush])
    ∀ ρ ∈ s.rx, ∀ e ∈ ρ.recs, e.x.ok →
      ∃ σ', holder s.h e.x.k = some σ' ∧ FullURL.result O σ' e.x.r = FullURL.result O e.σ e.x.r
```

- `react_inv`: every read of a component or of the list that a reaction recorded is of an object that still has its sources, and gives the value the reaction saw unless one of the versions it recorded changed. It rests on the invariant `RInv` (every record was made in a reachable heap of which the current heap is a continuation, `rrun_inv`) and on `heap_no_lost_change` of [[ref:sec-annex-d-stdlib-r20]].
- `changed_notified`: a reaction that saw a value that is no longer the current one is notified, so the next flush runs it again.
- `flush_clean` and `flush_fresh`: after a flush of the model no reaction is notified, and every reaction has seen the current value of every read it made. `flush_clean` follows from the definition of that flush (a reaction run on the current heap is not notified, for every state, reachable or not), and `react_inv` is `heap_no_lost_change` of [[ref:sec-annex-d-stdlib-r20]] with the invariant `RInv`; they are not counted as formalizing which reactions re-run, which the theorems on the effect machine above do.

### The executable and the tests {#sec-annex-d-stdlib-r1920b-react-tests}

`svelte-model stdlib-react` ([[ref:sec-annex-d-core-executable]], `SvelteStdlib/R1920BReactCommand.lean`) runs `mrun` with the concrete oracle of [[ref:sec-annex-d-stdlib-r20-tests]] (URLs `https://a.test/?<query>` with ASCII letters and digits): it creates the objects, flushes, runs the operations, and writes for each flush the effects that ran, in order, with the value each run read for each of its reads. `node tools/gen-lean-stdlib-react-tests.js` writes `tests/suite/90-formal-stdlib-react/` (seed 1, 12 tests `react-NNN`, client only), registered in `tools/check-lean-tests.js` as `stdlib-react`: a `.svelte.js` module creates one or two `SvelteURL` objects and maybe a `SvelteURLSearchParams`, and effects (in `$effect.root`) that read `search`, `hostname` or `pathname` of a `SvelteURL` and `toString()` of a `searchParams` list; the test calls the setter `search` and `append`, `set` and `delete` of the lists, with `flushSync()` between them, and compares the log of each flush with the model.

All 12 pass against `svelte` 5.59.2 (`node tests/harness/run.js tests/suite/90-formal-stdlib-react`), and so do seeds 2 to 6 with `--count 20` (100 tests); a negative control (a wrong effect number in the expected log of `react-000`) fails.

### Not proved, and simplifications {#sec-annex-d-stdlib-r1920b-react-not-proved}

- A reaction is a fixed list of reads, run again with the same reads; reads that depend on values, reactions that write and nested reactions are not modelled. On the machine (`R1920BReactMachine.lean`) the reactions are effects that all exist from the start (`init`), not effects created by a later operation, and the reads of an object that is not a `SvelteURL` or a `searchParams` object read a source that holds `none` instead of throwing (the brand checks of [[ref:sec-svelteurl-getters]] step 2 are in the heap model only); the theorems are about the reads of objects of the heap. On the model's own flush (`R1920BReact.lean`), the flush is a `List.map` over the notified reactions.
- The Sets after a heap operation are of every source of every object (`ups`): InternalSet step 1 makes those of unchanged values do nothing, but the model does not prove that this is the set of sources that the operation's own algorithm writes; `flush_ostep` comes from [[ref:sec-annex-d-lean]] (`SvelteReactivity/Rows0507OnceFlush.lean`).
- Reads of `host`, `origin` and `href` are recorded and can make a reaction notified, but `react_inv`, `changed_notified` and `flush_fresh` are stated only for reads of a component or of the list (`RRead.ok`, the hypothesis of `heap_no_lost_change`); `toString` and `toJSON` are not reads of this model.
- `flush_fresh` is about values, not about a minimal set of re-runs: a reaction may be notified although the value it read is unchanged (a version changed, [[ref:sec-annex-d-stdlib-r20-not-proved]]).
- The URL Standard stays an oracle (`Laws`, `Reparse`).
