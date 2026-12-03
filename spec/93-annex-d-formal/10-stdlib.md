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
- Step 1 of GetInterpolator ([[ref:lib.motion.interpolate.same]] for NaN and infinities).
- The restart of a derived store ([[ref:lib.store.derived.restart]]), queued notifications after a stop ([[ref:lib.store.derived.stopped]]), invalidate callbacks of user code ([[ref:lib.store.writable.invalidate]]), `toStore` and `readonly`: not stated.
- `SvelteURL`, `SvelteURLSearchParams`, `svelte/reactivity/window`, the constructors, brand checks, `getOrInsert` and `getOrInsertComputed`: not modelled.
- The convergence of a spring with other parameters, with momentum, or with frames at varying intervals; anything about the sine, circular and elastic families beyond the endpoints of `sineIn` and the expo family; `Tween` movements that supersede each other.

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
- **SvelteMap and SvelteSet.** The server variant, the constructor's validation, brand checks, iterator objects, `getOrInsert` and `getOrInsertComputed` are not modelled; reads return lists. `add` of a new element of a `SvelteSet` creates its value source in the model, as `set` of a map does, which is not observable since a read of the element creates it otherwise. The implementation-defined increment of step 8.b of `set` is the flag `bump`, also applied to step 7 when the key had no key source.
- **SvelteDate.** The installation of the methods ([[ref:sec-sveltedate-lazy-methods]]), coercion through `@@toPrimitive` ([[ref:lib.reactivity.date.coercion]]) and the arguments of writing methods are not modelled: a write is the time value it leaves, and the results of reading methods come from the oracle. The re-evaluation of a derived is modelled at the level of its value and versions, not by the machine of [[ref:sec-annex-d-lean]].
- **createSubscriber.** One state record; render effects and teardown tasks are counters; a flush runs all queued teardown tasks (equivalent to running them one by one, since [[Count]] is the number of live effects plus queued tasks); `start` and `stop` are calls that are logged; Untrack and CheckMutation of *update* are not modelled. `MediaQuery` and `fromStore` are not modelled: their start and stop are taken to add and remove one listener or store subscription, which is read off their algorithms, not proved; NormalizeMediaQuery, `current`, the server variants and the values delivered by `fromStore` are not modelled.
- **Stores.** Derived stores have automatic callbacks only (no `set`, `update` or cleanup), and `update` is not modelled (it is `set` of a computed value). Start functions call `set` synchronously with given values; stop functions only log. Invalidate callbacks of user code, nullish stores, stores whose `subscribe` returns an object, exceptions, and `readable` as a distinct object are not modelled (a readable store is a writable store that the program does not `set`). The stop function of DerivedStart sets `started` to false before it unsubscribes instead of after (step 10.c), which is not observable in the model since unsubscribing calls no run callback. The machine runs for a bounded number of steps (the output reports whether it finished).
- **Motion.** `Tween`: one movement, numbers only, with a rational easing, and GetInterpolator without step 1 (which matters only for NaN and infinities, not numbers of `F`); superseding movements, `duration` as a function, the `interpolate` option, `Tween.of`, promises and the other value types of GetInterpolator are not modelled. `Spring`: numbers only, inverse mass 1 (no `preserveMomentum`), the parameters fixed during a movement, frames at a fixed interval, no promises; the convergence theorem is for the default stiffness and damping with frames exactly 1/60 second apart. The `Math` functions are not modelled, so the sine, circular and elastic families have no executable form.
