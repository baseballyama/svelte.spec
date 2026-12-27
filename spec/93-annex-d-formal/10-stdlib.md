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

`MediaQuery` and `fromStore` are not modelled here (`MediaQuery` is in [[ref:sec-annex-d-stdlib-pkg-reduced]]). Their start adds one `change` listener or subscribes to the store once, and their stop removes it ([[ref:sec-mediaquery-constructor]], [[ref:sec-store-fromstore]]); read with that, `held_iff_active` says that a listener or store subscription is held exactly while [[Count]] is positive, the subscription half of [[ref:lib.reactivity.mediaquery.listener]] and [[ref:lib.store.fromstore.reactive]], but this reading is not part of the proof. Also `sub_start` ([[ref:lib.reactivity.subscriber.shared]]), `rerun_keeps` ([[ref:lib.reactivity.subscriber.rerun]]), and `stop_last` and `no_stop_while_alive` ([[ref:lib.reactivity.subscriber.stop]]). `sub_untracked` ([[ref:lib.reactivity.subscriber.untracked]]), `update_notifies` ([[ref:lib.reactivity.subscriber.update]]) and `stop_bumps` ([[ref:lib.reactivity.subscriber.resubscribe-derived]]) only unfold the definition of a step: they check the transcription of the algorithm, and that a notification leads to a re-run is left to [[ref:sec-annex-d-lean]].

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

- **JavaScript.** Keys, values, time values, results and numbers are parameters ([[ref:sec-annex-d-stdlib-javascript]]). IEEE 754 rounding is not modelled, except in [[ref:sec-annex-d-stdlib-pkg-easing]]: the motion theorems hold in exact arithmetic, and the tests use the tolerance of [[ref:sec-stdlib-motion-conventions]].
- **Reactions.** Reactions are observed through the versions of the sources and deriveds they read; effects, batches and flushes are those of [[ref:sec-annex-d-lean]]. [[CreationRun]] and CreateInstanceSource (sources owned by the run that created the instance, [[ref:lib.reactivity.owned.derived]], [[ref:lib.reactivity.owned.effect]]) are not modelled: every source is unowned. ([[ref:sec-annex-d-stdlib-pkg-date]] has the creation run of a `SvelteDate`, for the deriveds of its methods.) CheckMutation and `state_unsafe_mutation` are not modelled.
- **SvelteMap and SvelteSet.** The constructor's validation, brand checks, iterator objects and the server variant of `SvelteSet` are not modelled; the server variant of `SvelteMap`, `getOrInsert` and `getOrInsertComputed` are in [[ref:sec-annex-d-stdlib-full]]; reads return lists. `add` of a new element of a `SvelteSet` creates its value source in the model, as `set` of a map does, which is not observable since a read of the element creates it otherwise. The implementation-defined increment of step 8.b of `set` is the flag `bump`, also applied to step 7 when the key had no key source.
- **SvelteDate.** The installation of the methods ([[ref:sec-sveltedate-lazy-methods]]), coercion through `@@toPrimitive` ([[ref:lib.reactivity.date.coercion]]) and the arguments of writing methods are not modelled: a write is the time value it leaves, and the results of reading methods come from the oracle ([[ref:sec-annex-d-stdlib-pkg-date]] models the coercion, the constructor, the results of writing methods and the notified reactions of whole programs). The re-evaluation of a derived is modelled at the level of its value and versions, not by the machine of [[ref:sec-annex-d-lean]].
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
| `SvelteStdlib/FullShape.lean`, `FullShapeProofs.lean` | `Spring` and `Tween` with values of any type (`JV`): arrays and objects whose shape changes, a nullish current value, the `interpolate` option |
| `SvelteStdlib/FullEasing.lean` | the endpoints of the sine, circular and elastic families, and `ratMath`, an executable instance of `MathOracle` over the rationals that has the values the endpoint theorems assume |
| `SvelteStdlib/FullStore.lean`, `FullStoreProofs.lean` | invalidate callbacks of user code, derived stores whose callback calls `set`, `toStore` (both variants of step 3.a of the client variant, and the server variant) |
| `SvelteStdlib/FullMap.lean`, `FullMapProofs.lean` | `getOrInsert`, `getOrInsertComputed` (with a callback that is not callable), the server variant of `SvelteMap`, and the runs of an eager effect for the writes of one call |
| `SvelteStdlib/FullWindow.lean`, `FullWindowProofs.lean` | `svelte/reactivity/window` ([[ref:sec-svelte-reactivity-window]]) over the createSubscriber machine of `SvelteStdlib/Subscriber.lean` |
| `SvelteStdlib/FullEvents.lean`, `FullEventsProofs.lean` | `on` with DispatchDelegated ([[ref:sec-events-on]], [[ref:sec-dispatchdelegated]]), `createAttachmentKey` and `fromAction` |
| `SvelteStdlib/FullCommand.lean` | the subcommand `stdlib-full` |
| `SvelteStdlib/AxiomsFull.lean` | the axiom audit of these files |
| `tools/gen-lean-stdlib-full-tests.js` | the test generator; `tests/suite/90-formal-stdlib-full/` holds the generated tests |

### Theorems {#sec-annex-d-stdlib-full-theorems}

**SvelteURL.** The model is parametric in the host's `URL`: `Oracle` gives the built-in getters, setters, the parser and serializer of `URLSearchParams` and `sort`. The theorems that need properties of the URL Standard take them as the hypothesis `Laws`: a setter changes no component outside the list of step 2 of [[ref:sec-svelteurl-setters]] (`frame`), the query parses back to a serialized list (`round`), and the serializer is injective (`serInj`). Under `Laws`, every operation keeps the component sources and the list equal to the built-in getters (`sync_run`), so every read returns what a built-in `URL` returns (`result_builtin`, [[ref:lib.reactivity.variants.server-builtins]]). A reaction that read a component or `searchParams` and is not notified has missed no change (`no_lost_change`), and the same holds for `host`, `origin` and `href` when the built-in getter is a function of the components it reads (`composite_no_lost_change`, hypothesis `Determined`). A setter writes no component outside its list (`component_isolated`) and notifies the reaction of a component in its list exactly when the component changes (`component_notified`, [[ref:lib.reactivity.url.component]], with `protocol_port` for [[ref:lib.reactivity.url.protocol-port]]). The `search` and `href` setters replace the list of `searchParams` and notify its readers exactly when its serialization changes (`url_to_params`), and the writing methods of `searchParams` update `search` (`params_to_url`); `set` and `delete` that change nothing notify nothing (`params_no_change`, [[ref:lib.reactivity.params.no-change]]), and `set` of a name with several values always notifies (`set_collapse`, [[ref:lib.reactivity.params.set-collapse]]). `href_stale`, `href_stale_sort` and `origin_stale` compute the cases of [[ref:sec-annex-d-stdlib-full-findings]].

**Tween.** In the machine of this document, a `Tween` whose last movement has ended is at its target (`idle_target`), and the frame after the end of the last movement ends every movement on the target (`frame_done`); the `tweened` store goes through the same values as a `Tween` (`tweened_eq_tween`, [[ref:lib.motion.legacy.tweened.frames]]; that its subscribers are called with them follows from StoreSet and is not stated). `ref_supersede_diverges` computes a program on which the two machines end differently (the note of [[ref:sec-tween-set]]).

**GetInterpolator.** For values without NaN and Date objects, an interpolator reaches b at t = 1 (`interp_one`, with arrays and objects at any depth); `interp_same` ([[ref:lib.motion.interpolate.same]], including NaN), `interp_type_mismatch`, `interp_null`, `interp_date`, `interp_date_obj` (a Date to an object without keys), `interp_snap` and `interp_number` restate the steps for each kind of value. When the first value is undefined or null, the interpolator gives b for every t (`interp_nullish`), so `interp_type_mismatch` and `interp_null` are about a first value that is neither. For two arrays or two objects, the interpolator exists when those of the entries of the second value exist, its result has exactly these entries, each interpolated, and an entry that the first value does not have is b's at every t (`interp_arr`, [[ref:lib.motion.interpolate.array]]; `interp_obj`, [[ref:lib.motion.interpolate.object]]; [[ref:lib.motion.interpolate.new-entries]]). Svelte 5.59.2 throws for such entries ([[ref:sec-annex-f-tween-new-entries]]).

**Spring.** With inverse mass 1, the step is d = (1 - damping)(current - last) - stiffness dt (current - target) for any parameters (`springD_general`), and with inverse mass 0 it keeps the velocity (`spring_inertial`, [[ref:lib.motion.spring.momentum]]); the inverse mass after n frames is min(1, n r) (`imAfter_eq`). `momentum_recovers` states [[ref:lib.motion.spring.momentum]] for the class: after a `set` with `preserveMomentum` m, whether or not the spring was moving, the inverse mass is 0, and after n frames, if the spring still moves, it is min(1, n r) for the r of m; `momentum_persists` states that an instant `set` and a `set` without the option keep the momentum ([[ref:lib.motion.spring.momentum-persist]]). Svelte 5.59.2 reads the option only when the `set` starts an animation ([[ref:sec-annex-f-spring-momentum]]). For any stiffness k, damping c with 0 < c, time step dt and precision, an underdamped spring ((2 - c - k dt)^2 < 4(1 - c)) settles (`spring_converges_underdamped`, [[ref:lib.motion.spring.settle]]); the proof uses that x^2 - a x y + b y^2 decreases by the factor 1 - c in each frame (`energy_step`). The default spring (stiffness 0.15, damping 0.8) is overdamped and is covered only by `spring_converges` of [[ref:sec-annex-d-stdlib-theorems]].

**Values of any type.** SpringStep over `JV` gives a value with the shape of the target: an array of the target's length and an object with the target's keys (`stepArr_get`, `stepObj_get`; for a frame of the class `vframe_arr`, `vframe_obj`; [[ref:lib.motion.spring.shape]], [[ref:lib.motion.spring.compound]]). An entry that the current value lacks is the target's; the others move with the time step, the inverse mass and the parameters of the frame. A step in which every component settles returns the target (`stepV_settle`, `vframe_settle`, [[ref:lib.motion.spring.settle]]). A current value that is a String or a Boolean makes the frame throw (`vframe_invalid`, [[ref:lib.motion.spring.invalid-type]]), and an undefined one makes every `set` instant (`vset_undefined`, [[ref:lib.motion.spring.undefined-current]]). On numbers this class is that of `FullSpring.lean` (`embed_step`), so the theorems above hold for it. For a `Tween`, a `set` while the current value is undefined or null and no `interpolate` option is in effect sets it at once and stops every movement (`tset_nullish`, [[ref:lib.motion.tween.nullish-current]]); with the option, a new `Tween` calls the interpolator with the nullish value and each frame gives its result (`tset_custom`); in the other cases with a duration that is not 0, `current` is unchanged by `set` (`tset_target`, [[ref:lib.motion.tween.set-target]]). Svelte 5.59.2 keeps the shape of the current value of a spring and throws for the nullish value of a tween ([[ref:sec-annex-f-spring-shape]], [[ref:sec-annex-f-tween-nullish]]).

**Easing.** `circ_endpoints`, `sine_out_endpoints` and `elastic_endpoints`: the families map 0 to 0 and 1 to 1 for any `Math` oracle with the stated values of `sin`, `cos`, `sqrt` and `2 **`. `ratMath_circ_hyps`, `ratMath_sine_hyps` and `ratMath_elastic_hyps` check by evaluation in the kernel that `ratMath` has these values (its Taylor series work at 10^-100 with π to 80 places and round to the nearest 10^-40), so none of the three is vacuous, and `ratMath_endpoints` applies them. IEEE 754 doubles have the values of the circular and sine theorems (`Math.sin(Math.PI / 2) === 1`, `Math.cos(Math.PI) === -1`), but not all those of the elastic one (`Math.sin(-13 * Math.PI)` is about 2e-15), which is why [[ref:lib.easing.elastic]] says "approximately".

**Stores.** `invalidate_first` ([[ref:lib.store.writable.invalidate]] and the at-most-once half of [[ref:lib.store.queue.snapshot]]): a `set` that changes the value of a store with subscribers appends a part A and then only run calls of step 7. A starts with the invalidate callback of the first subscriber, holds every invalidate call of the `set` in increasing subscription order and each record at most once, and its other calls are only the run calls of subscriptions made by invalidate callbacks (new ids, the new value). Step 7 calls one run callback for each invalidate call, in the same order, each with the new value. So every invalidate callback is called before every run callback of step 7. `invalidate_example` computes an invalidate callback that unsubscribes one subscriber and subscribes another ([[ref:lib.store.writable.invalidate-unsubscribe]], [[ref:lib.store.writable.invalidate-subscribe]]). For a derived store whose callback calls `set`: the cleanup is called once for each call of the callback but the last pending one (`cleanup_count`, [[ref:lib.store.derived.cleanup]]); a callback that never calls `set` leaves the initial value (`manual_initial`, [[ref:lib.store.derived.manual]]); and a restart calls the callback again and delivers the value kept from the last period (`restart_keeps`, [[ref:lib.store.derived.restart]]). For `toStore`: the first subscription calls get twice and delivers its value (`tostore_initial`, [[ref:lib.store.tostore.initial]]), a write delivers the new value at the next flush (`tostore_update`, [[ref:lib.store.tostore.update]]), nothing is delivered once the last subscriber has left (`tostore_stopped`), and `tostore_ref_restart` computes a program on which the two variants of step 3.a differ. In the server variant, after any subscriptions, calls of `set` and `update` and changes of get, every subscriber has received the value of get when `toStore` was called, and the set argument has been called once per `set` or `update` (`tostore_server`, [[ref:lib.store.tostore.server]]).

**SvelteMap.** The client variant returns the same results as the server variant, which is the built-in `Map` (`client_server_agree`); `getOrInsert` returns the value of the key afterwards and inserts only an absent key (`getOrInsert_spec`, [[ref:lib.reactivity.map.getorinsert]]); a reaction that called it and is not notified by any later reads and writes would get the same result from `get` now (`getOrInsert_no_lost_change`, [[ref:lib.reactivity.map.getorinsert-tracks]], from `no_lost_change`); and `getOrInsertComputed` returns the old value or else the callback's value, which it inserts (`getOrInsertComputed_spec`, [[ref:lib.reactivity.map.getorinsertcomputed]]). `getOrInsertComputed_callable`: with a callback that is not callable, the call throws and the map is unchanged, also when the key exists ([[ref:lib.reactivity.map.getorinsertcomputed-callable]]). `write_one_change`: an eager effect that reads any sources of the map with any reads runs at most once for one call of `set`, `delete` or `clear`, and when it runs it reads what the built-in `Map` gives after the call ([[ref:lib.reactivity.map.write-one-change]], [[ref:sec-annex-f-map-one-change]]); that the effect is notified after all writes of the call, and not after each, is how the model defines the run.

**svelte/reactivity/window.** The listener of an export is not a field of the model: it is held between a call of start and the call of the function start returned, which `listening_iff` relates to [[Count]] through `held_iff_active`. In every state reached from a new export by reads, effect destructions, flushes, events and changes of the property: an event notifies the reactions that read `current` exactly when some reaction depends on it and the event is of one of the export's types (`event_notifies`, [[ref:lib.window.resize]], [[ref:lib.window.scroll]], [[ref:lib.window.online]]); `current` returns the value the host last gave the property, in a reaction or not, and undefined outside a browser (`read_live`, [[ref:lib.window.value]]); a change of the property never notifies by itself (`host_silent`); and without a tracking read start is never called, so no listener is added (`server_no_listener`, [[ref:lib.window.server]]). For `screenLeft` and `screenTop`, a frame notifies exactly when a reaction depends on the value and it differs from the last recorded one, and does nothing when no reaction depends on it (`frame_notifies`, [[ref:lib.window.screen]]). For `devicePixelRatio`, after any sequence of ratios, [[Source]] and the watched query follow the ratio and the source has one new version per change of the ratio (`dpr_follows`, [[ref:lib.window.dpr]]).

**on and attachments.** For every path of up to three nodes with up to two listeners added with `on` per node, the handlers run in the order of [[ref:lib.events.on.order]] and [[ref:event.delegate.same-node]] (`on_order_bounded`), and a delegated handler that stops propagation cuts that order after itself (`on_stop_bounded`, [[ref:lib.events.on.stop]], up to one listener per node); both are checked by the kernel over all such paths (`decide +kernel`, which adds no axiom). `keys_distinct`: any number of calls of `createAttachmentKey` return pairwise different keys ([[ref:lib.attachments.key.symbol]]). `fromAction_counts`: the log of an attachment that is applied and then sees changes and cleanups is the log of the application, where `fn` and then `action` are called first and `action` once ([[ref:lib.attachments.from-action.call]]), followed by a log in which `update` and `fn` are called once per change before the cleanup when the result has `update` and never otherwise ([[ref:lib.attachments.from-action.update]], [[ref:lib.attachments.from-action.no-update]]), and `destroy` once if there was a cleanup and the result has `destroy` ([[ref:lib.attachments.from-action.destroy]]). The number of calls of `fn` during the application is implementation-defined and not stated.

**Theorems that add little.** Some theorems hold almost by the definitions they are about, and are listed here so that they are not read as more: `keys_distinct` (Symbols are modelled by a counter), the call count of `getOrInsertComputed_spec` (the definition calls the callback only for an absent key), `tostore_server` (the server variant never writes its store), the `interp_*` theorems other than `interp_one` (one per step of GetInterpolator), and `server_no_listener` (only untracked reads). `readonly` ([[ref:lib.store.readonly]]) is not modelled: it only delegates `subscribe`, and a model would restate it. Of the theorems of `FullShape.lean`, `vframe_invalid`, `vset_undefined`, `tset_nullish` and `tset_target` unfold one branch of the definition.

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

`svelte-model stdlib-full` takes an object whose `kind` is `tween`, `tween-value`, `easing`, `interpolate`, `spring`, `spring-value`, `invalidate`, `derived`, `tostore`, `on`, `from-action` or `window`, as described at the top of `SvelteStdlib/FullCommand.lean`. `node tools/gen-lean-stdlib-full-tests.js` (options `--count`, `--seed`, `--out`, `--clean`) writes into `tests/suite/90-formal-stdlib-full`: `tween-NNN` (superseding movements, only programs on which both machines agree), `easing-NNN` (the families that use `Math`, with `ratMath`), `interp-NNN` (nested values through a `Tween` with linear easing; programs on which GetInterpolator throws are not kept), `spring-NNN` (a second `set`, plain, instant or with `preserveMomentum`, and changes of the parameters; only programs whose margin to the precision threshold stays above 1e-6), `interp-new-NNN` (targets with entries that the current value lacks), `spring-value-NNN` (a `Spring` between arrays and objects of different shapes), `tween-nullish-NNN` (a `Tween` whose current value is undefined or null, with and without `interpolate`), `invalidate-NNN`, `derived-NNN` and `tostore-NNN` (logs of calls; `toStore` only where both variants agree), `on-NNN` (a click along a path with delegated handlers and listeners added with `on`), `from-action-NNN` (without the implementation-defined number of calls of `fn` during the application), `window-NNN` (an effect that reads one export, with changes of the property, events of the export's types and of other types, flushes and the destruction of the effect; the values the effect reads come from the model, and the server variant reads undefined) and `url-NNN`. The `url-NNN` tests use the host as the oracle, as `date-NNN` does: the generator replays the program on the `URL` of Node.js and, by `sync_run`, `composite_no_lost_change` and `component_notified`, the test expects every effect to see the built-in value after each flush and the effect of each component to re-run exactly when the component changes (programs in which `href` changes without a component are not kept). When this section was written, the generator with seed 1 and count 12 produced 127 tests (194 runs with the hydrate and server variants), and all of them passed against the reference implementation 5.59.2, also when the `window-NNN` tests ran alone. The families `interp-new`, `spring-value` and `tween-nullish` were added later, with 12 tests each. Of the 163 tests, 35 fail against 5.59.2 because of recorded defects: all `interp-new` and `spring-value` tests, the 8 `tween-nullish` tests without `interpolate`, and `spring-000`, `spring-005` and `spring-008`, which call `set` with `preserveMomentum` while the spring moves. All 163 pass on a copy of 5.59.2 with these four defects corrected.

### Simplifications {#sec-annex-d-stdlib-full-simplifications}

- **SvelteURL.** The URL Standard is the parameter `Oracle`; CheckMutation, the constructor's errors, brand checks and a `SvelteURLSearchParams` created on its own beyond its construction are not modelled. [[HrefSource]] and [[OriginSource]] of [[ref:sec-svelteurl]] are not modelled: the getters `href` and `origin` read the component sources only, as in the earlier algorithm (see the findings).
- **Tween and Spring.** `FullTween.lean` and `FullSpring.lean` have numbers only; `FullShape.lean` has values of any type, but no result for a component that moves between a number and another type, a NaN target, and a current value `null` of a `Spring`. Easing as a function of the model, no promises, no `duration` function, no `Tween.of` or `Spring.of`; [[ref:sec-createframetask]] is a list of tasks run in creation order. The `tweened` store is modelled for numbers and its `set` with a duration of 0 follows this document.
- **GetInterpolator.** Object identity is not modelled (two objects are never IsStrictlyEqual), nor objects with keys that are integer indices (their enumeration order), nor values other than those of `JV`. `a[k]` reads only own keys: a key missing from a but inherited by it (for example a `__proto__` key of `JSON.parse` output) is undefined in the model, where the algorithm follows the prototype chain.
- **Easing.** `ratMath` is one instance of `MathOracle`, not a model of the host's `Math`; IEEE 754 rounding is modelled in [[ref:sec-annex-d-stdlib-pkg-easing]] only.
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

## SvelteDate programs (package 20-stdlib-reactivity-05) {#sec-annex-d-stdlib-pkg-date}

`SvelteStdlib/Pkg20StdlibReactivity05*.lean` extend the model of `SvelteDate` (`Date.lean`) from sequences of writes to whole programs over one date. The command `date-world` runs `runW`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-date-definitions}

- `evals` lists the results of the evaluations of the derived of a method that a history of writes and calls makes; no version occurs in it. `Changed` is the definition of a change of [[ref:sec-sveltedate-reading]]: an evaluation whose result is not IsStrictlyEqual to that of the evaluation before it.
- `Host` extends the oracle of `Date.lean` with the results of methods called with arguments, the methods that a built-in method calls on the date (`toJSON` calls `valueOf` and `toISOString`), the time value of the constructor for its arguments, and the time value and return value of the writing methods, or their exceptions.
- `construct` is [[ref:sec-sveltedate-constructor]]; `callNo`, `readM` and `doRead` are the reading methods and the conversions to a primitive (OrdinaryToPrimitive by the hint); `setW` is [[ref:sec-sveltedate-writing]]; `isDirty`, `flushOne` and `flushAll` check and run the reactions of a flush; `WOp` and `runW` are the programs: writing methods, reads outside every reaction, the creation and destruction of effects and of deriveds read by an effect, and flushes.
- `Rule` tells how the derived of a method is created. `Rule.fixed`: it has no [[Owner]] and is an owned source of the creation run only. `Rule.written`: the earlier algorithm, with ActiveReaction set to that of the construction and ActiveEffect unchanged.

### Theorems {#sec-annex-d-stdlib-pkg-date-theorems}

- `notified_exact`: for every history, a reaction that called a method without arguments is notified exactly when `Changed` holds for the evaluations since its call, the check included ([[ref:lib.reactivity.date.getter]], [[ref:lib.reactivity.date.getter-isolated]]). `getter_exact` is the case without calls in between.
- `notified_read_between` and, in a program, `rerun_read_between`: when the result is again the one seen, the reaction runs exactly when its method was called at a moment when the result differed ([[ref:lib.reactivity.date.getter-read-between]]).
- `rerun_exact`: in every program, a live reaction recorded each of its reads, and the next flush runs it exactly when what one of them saw changed (for a read with arguments: when a write changed the time value, [[ref:lib.reactivity.date.getter-args]]).
- `shared_observed`, `call_observed`, `read_between_observed` and `setter_observed` (`Pkg20StdlibReactivity05Observed.lean`) state [[ref:lib.reactivity.date.shared]], [[ref:lib.reactivity.date.coercion]], [[ref:lib.reactivity.date.getter-read-between]] and [[ref:lib.reactivity.date.setter-returns]] on the program and its observations, without the state of the model: `dateAfter` is the time value of a plain `Date` on which the same writing methods are called, `readers` lists the reactions of the program, and `lastRun` is what a reaction saw last. `read_between_observed` holds from one flush to the next.
- `constructor_reads` ([[ref:lib.reactivity.date.constructor]]), `coercion_result` and `coercion_rerun` ([[ref:lib.reactivity.date.coercion]]), `setter_returns` ([[ref:lib.reactivity.date.setter-returns]]).
- `shared_fresh`, `shared_call` and `shared_not_inert`: in every program, after a flush every live reaction has seen the current results, whichever reaction called a method first and whether or not it was destroyed; so has every call outside reactions; and no derived of a method goes inert ([[ref:lib.reactivity.date.shared]]).
- `written_destroyed` and `written_created_in_derived`: under `Rule.written` two programs lose writes. `written_created_in_derived` also stands for a date created by an effect that is still running, which the reference treats alike. They are the defects of [[ref:sec-annex-f-date-first-reader-destroyed]] and [[ref:sec-annex-f-date-created-in-derived]].

The hypotheses are `HLaws` (IsStrictlyEqual on time values implies identity, and on results is symmetric and transitive but not reflexive; `toString` and `valueOf` return no Object), which `tableHost_laws` proves for every host of the command, and for `setter_returns` that a built-in writing method returns the time value it stores. `exHost_laws` satisfies all of them.

### Tests {#sec-annex-d-stdlib-pkg-date-tests}

`tools/lean-packages/20-stdlib-reactivity-05.js` writes 129 tests: `constructor-*`, `between-*`, `coercion-*`, `setter-*`, `shared-*` and 30 random programs. The oracle is the `Date` of Node.js; results that depend on the time zone are not written into a test. For `new SvelteDate()` the model runs with the time value 0, and the test puts 0 in the place of the time value that the date got, after comparing it with the clock.

### Simplifications {#sec-annex-d-stdlib-pkg-date-simplifications}

- One date per program. The reactions run after the constructor has returned and outside the run that called it, so reads by the creation run ([[ref:lib.reactivity.owned.effect]]) are not modelled.
- Reactions only read; writes are made between flushes, outside every reaction, so CheckMutation does not throw. A derived returns a new object, so the effect that reads it runs whenever it does.
- Reading methods do not throw: `toISOString` of an invalid date is not modelled.
- `toString` and `valueOf` are those of `SvelteDate.prototype`, not overridden on the instance.
- `Rule.written` serves the two counterexamples and the choice of the random programs. It is not a complete model of the reference where a method that `toJSON` calls has gone inert, or where both defects meet.

## Objects of svelte/reactivity {#sec-annex-d-stdlib-pkg-objects}

`SvelteStdlib/Pkg20StdlibReactivity01*.lean` model programs over any number of maps, sets, dates, URLs and search params, built-in ones and those of `svelte/reactivity`, in either variant. The command `reactive-objects` runs `run`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-objects-definitions}

- `P` is a prototype object, `P.link` its [[Prototype]], and `lookup` the lookup of a property along the chain. `ownProp` gives the own properties: those of the built-in prototypes come from the host (`Host.own`), those of the classes of `svelte/reactivity` from the state of the realm (`World.sown`), which `install` changes at the first construction of a `SvelteSet` or a `SvelteDate`.
- `Obj` is a prototype and internal slots. `contents` is the slot of the built-in class ([[MapData]], [[SetData]], [[DateValue]], the URL record, the list of pairs). An instance of the client variant has the slots of its class too: the sources of `Map.lean`, `SetReq.lean`, `Date.lean` and `ELIntURL.lean`.
- `hostMap`, `hostSet`, `hostDate`, `hostUrl` and `hostPar` are the built-in methods on the contents, and `callHost` a call of one with any this value. `ovrMap`, `ovrSet`, `ovrDate` and `ovrUrl` are the overriding ones after RequireInternalSlot, and `call` a call of any function; methods that invoke other methods of the this value do so through `lookup`.
- `Op`, `step` and `run` are the programs: `new` with either class, methods and accessors of an object, methods taken from a prototype and called with any object, `next`, `instanceof`, `Object.prototype.toString`, methods of the built-in `searchParams` of a URL (`queryCall`), own properties of the prototypes, and the exports of the three modules (`moduleEnv`).
- `Std` says that the host's prototypes have the methods of ECMA-262; the executable decides it (`stdB`, `stdB_sound`).

### Theorems {#sec-annex-d-stdlib-pkg-objects-theorems}

- `reactivity_exports`, `window_exports`, `store_exports`: [[ref:lib.reactivity.exports]], [[ref:lib.window.exports]], [[ref:lib.store.exports]]. `reactivity_classes`: each class name denotes its class.
- `subclass_instanceof` and `subclass_instanceof_searchParams`: the instances and their constructors ([[ref:lib.reactivity.builtins.subclass]]).
- `native_same_as_builtin`: a built-in method called on an instance gives the result, and leaves the contents, that it gives on an object with the same contents. `subclass_program`: in a program over maps, sets and dates that mixes overriding and built-in calls, every built-in call sees what it sees in the program with `Map`, `Set` and `Date`. `url_contents` and `params_contents`: the overriding writes of URLs and search params leave the contents that the built-in ones leave. `new_contents` and `new_url_contents`: so do the constructors. `reads_keep`: the overriding methods that are no writing methods leave the contents of every object. `getOrInsert_contents`: `getOrInsert` and `getOrInsertComputed`. `own_through_chain`: a call through the prototype chain is a call of the own method. `native_query`: the built-in `searchParams` of a `SvelteURL` works on the query of its URL.
- `iterators` ([[ref:lib.reactivity.builtins.iterators]]); `brand`, `brand_call`, `brand_setter`, `brand_computed` and `overrides_own`, which says that the methods exist ([[ref:lib.reactivity.builtins.brand]]); `server_program` and `server_builtins` ([[ref:lib.reactivity.variants.server-builtins]]).
- `set_methods_installed`, `date_methods_installed`, `date_other_properties` and `date_other_properties_server` ([[ref:lib.reactivity.set.methods-installed]], [[ref:lib.reactivity.date.methods-installed]], [[ref:lib.reactivity.date.other-properties]]), for every list of own properties of the host's prototypes.

### Simplifications {#sec-annex-d-stdlib-pkg-objects-simplifications}

- The host's `Date` and the URL Standard are oracles. Calls that throw in the host's `Date` (`toISOString` of an invalid date) are excluded, and so are the calls that `toJSON` makes.
- The value −0 does not occur. The second argument of `getOrInsertComputed` stands for a function that returns it. The argument of a set method is a set. The iterators of search params are given as the values that they yield, and `getAll` as a list.
- The properties of `Object.prototype` and the identity of the built-in `searchParams` of a URL are not modelled; step 8.b of `SvelteMap.prototype.set`, which is optional, is always performed.
- `subclass_program` leaves out the set methods with an argument, `getOrInsert`, `getOrInsertComputed` and `@@toPrimitive`; `native_same_as_builtin`, `reads_keep` and `getOrInsert_contents` cover all of these but the last.
- Reactions are not part of these programs; the other modules of this library model them.
- The URL oracle of the command (`urlOracle`) knows http and https URLs that need no normalization, and does not tell an empty query or fragment from none; the generated tests check it against the host's `URL`.
- What an implementation may choose is not tested: more exports of `svelte/reactivity` and `svelte/store`, other own properties of `SvelteDate.prototype`, and whether the classes of the server variant are the built-in ones or subclasses.

## Easing in double arithmetic {#sec-annex-d-stdlib-pkg-easing}

`SvelteStdlib/Pkg21StdlibMotion01*.lean` evaluate the tables of [[ref:sec-svelte-easing]] in the arithmetic that [[ref:sec-stdlib-motion-conventions]] names, IEEE 754 binary64, and prove that the functions of the reference implementation conform to them for every Number. The subcommand `easing-double` runs `run`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-easing-definitions}

- `rnd` rounds a rational number to 53 significant bits, ties to even, with the spacing of the subnormal numbers near 0; `toDbl` adds the overflow to an infinity. `Dbl` is a Number value: NaN, an infinity, a signed zero, or a finite number; `IsDbl` says that a finite number is a double. `Dbl.add`, `sub`, `mul`, `div`, `neg`, `abs`, `lt` and `seq` are the Number operations of ECMA-262.
- `Host` is the parameter for the results that ECMA-262 leaves to the implementation: `Math.sin`, `Math.cos`, `Math.sqrt` and `**`. `execHost` is the computable instance that the subcommand uses.
- `Ex`, `Cnd` and `St` are the expressions, conditions and statements of the formulas and of the source, assignments included; `evalBody` evaluates them from left to right.
- `table` is the tables of the clause and `reference` the file `src/easing/index.js` of the reference implementation, both as data. `tools/lean-packages/21-stdlib-motion-01.js` parses the two files and fails if a term is not the parsed one.
- `run H table f t` and `run H reference f t` are the results of `f(t)`. `Conforms` is the tolerance of [[ref:sec-stdlib-motion-conventions]], with NaN for NaN and the same infinity for an infinity.

### Theorems {#sec-annex-d-stdlib-pkg-easing-theorems}

- One theorem per requirement (`linear_req`, `quad_req`, `cubic_req`, `quart_req`, `quint_req`, `sine_req`, `expo_req`, `circ_req`, `back_req`, `elastic_req`, `bounce_req`): for every double, NaN and the infinities included, each function of the reference returns a conforming result of its table entry. For 27 functions the results are the same double; the other 4 are `elasticInOut` and the bounce family. `bounceOut` computes `10.8 * t * t` instead of `10.8 * t2`; the results differ by a few roundings and overflow for the same doubles (`bounce_products`). `elasticInOut` computes `2 * t - 1 + 1` instead of `2 * t` (`elasticInOut_conforms`).
- `sine_req` and `expo_req` also give the exact results of [[ref:lib.easing.sine]] and [[ref:lib.easing.expo]]. `circ_req` gives the arguments for which the circular functions are NaN ([[ref:lib.easing.circ]]): below -1 or above 1 for `circIn`, below -2^-53 or above 2 for `circOut`, below -0.5 or above 1.5 for `circInOut`.
- The exact values of `Motion.lean` are conforming results too: for the linear, polynomial, back and bounce families for every double up to 2^188 in magnitude (second part of the theorems), and for the sine, exponential and elastic families for times from 0 to 1 (`sine_exact`, `expo_exact_values`, `elastic_exact`), if the host's `Math` is close to the exact functions (`MathClose`). This justifies the expected values of the subcommands `easing` and `tween`. The bound of the rounding errors is computed: `PE.bd` gives the size and the relative error of a polynomial expression, `growth` a lower bound of the polynomial, and `PE.close` proves the error from a check that the kernel evaluates.
- `circOut_exact_not_conforming`: for `circOut` this is false. At `t = 2 ** -60` the formula in double arithmetic is the square root of 0, and the exact value is above 1e-9.
- `rnd_nearest`, `rnd_fix`, `rnd_mono`, `rnd_err`: `rnd` gives a nearest double, leaves doubles unchanged, is monotone, and has a relative error of at most 2^-53 (absolute near 0).

### Hypotheses and simplifications {#sec-annex-d-stdlib-pkg-easing-simplifications}

- The hypotheses on the host are `CosValues` (`Math.cos(0)` is 1 and `Math.cos(Math.PI * 0.5)` is below 9e-15 in magnitude), `SqrtNaN`, `SinRange`, `PowSmall` (`2 ** q` is at most 1e-10 for `q` up to -100) and `PowAccurate` (`x ** 3` and `x ** 4` are accurate to 2^-45). `exec_*` prove all of them for `execHost`. `MathClose` is only shown to be satisfiable, by constant functions: that a host's functions are close to the real functions is not proved, since the library has no real numbers.
- The exact parts have a range (2^188, or times from 0 to 1); the conformance of the reference has none.
- The evaluator covers the constructs that the two files use. The source is normalized as described in `tools/lean-packages/lib/easing-ast.js` (`x *= e` is `x = x * e`, `return c ? a : b` is `if (c) return a; return b`, `Math.pow` is `**`).

### Tests {#sec-annex-d-stdlib-pkg-easing-tests}

`node tools/lean-packages/21-stdlib-motion-01.js` writes `tests/suite/90-formal-pkg-21-stdlib-motion-01`: `easing-*`, one test per function, with the doubles next to the switches of the pieces and at a relative distance of 1e-8 from them (where a moved switch of `bounceOut` gives results outside the tolerance), arguments outside the interval from 0 to 1, overflows, NaN and the infinities; `exact-*`, the exact results; `nan-circ`, the doubles on both sides of each limit of the circular functions. The generator also checks that `reference` gives bit for bit what the source gives in Node.js (within 1e-12 where `Math` or `**` is used).

## Arguments of the constructors {#sec-annex-d-stdlib-pkg-constructors}

`SvelteStdlib/Pkg20StdlibReactivity02*.lean` model the constructors of `SvelteMap`, `SvelteSet`, `SvelteURLSearchParams` and `SvelteURL` on any arguments, with the user code that they run. The command `reactive-ctor` runs `newMap`, `newSet` and `urun`, the functions that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-constructors-definitions}

- `Val` is an ECMAScript value, `Err` a thrown TypeError or a value thrown by user code. `Host S` is user code: GetIterator, IteratorStepValue, IteratorClose, Get, ToString and the own properties, as functions from any state of the program to a new state and a result. So an iterable can be infinite, can be used up, and can throw at every step.
- `loop` is the iteration, `destructure` the array pattern of step 9.a of [[ref:sec-sveltemap-constructor]], `entryOf` the reading of an element by the built-in `Map`, and `native` the constructors `Map` and `Set` of ECMA-262. They take a number of iteration steps and give no result when it does not suffice.
- `construct` is [[ref:sec-sveltemap-constructor]] and [[ref:sec-svelteset-constructor]] in a `Mode` (client in development mode, client in production mode, server); `newMap` and `newSet` are its two instances. A client instance is a state of `Map.lean`.
- `Iterates` and `Fails` are the iterations that end and those that throw, step by step, without a number of steps; `MapGives` and `SetGives` are the entries that a constructor takes from its argument. `contents L` has the distinct keys of `L` in order of first occurrence, each with its last value.
- `tableHost` is the host of the command: a table of objects with their iterators, properties and Strings.
- `initVal` and `stdInit` are the constructor of `URLSearchParams` (Web IDL conversion, URL Standard) over the same `Host`, with the parser of application/x-www-form-urlencoded as a parameter. `UOp`, `ustep` and `urun` add constructions with any arguments, by either class, to the programs of `ELIntURL.lean`; in `Env` the built-in constructor of `URLSearchParams` is a parameter.

### Theorems {#sec-annex-d-stdlib-pkg-constructors-theorems}

- `map_constructor`, `map_constructor_empty`, `map_of_arrays`, `contents_keys`, `contents_lookup`, `firstOcc_order` ([[ref:lib.reactivity.map.constructor]]): the map that is created, for every host, variant and mode.
- `map_not_iterable`, `map_bad_element`, `map_dev_throws`, `nativeMap_throws` ([[ref:lib.reactivity.map.constructor-invalid]]): the TypeErrors; in development mode the constructor throws exactly when `new Map(iterable)` does, with the same exception.
- `map_prod_falsy`, `falsy_iff`, `element_first_two`, `map_prod_gives`, `string_element`, `map_prod_of_strings`, `map_prod_bad_element` ([[ref:lib.reactivity.map.constructor-unvalidated]]): production mode.
- `set_constructor`, `set_constructor_empty`, `set_not_iterable`, `set_dev_throws`, `nativeSet_throws`, `set_of_array` ([[ref:lib.reactivity.set.constructor]]) and `set_prod_falsy` ([[ref:lib.reactivity.set.constructor-unvalidated]]).
- `params_constructor` ([[ref:lib.reactivity.params.constructor]]): after every program and for every init, `SvelteURLSearchParams` and `URLSearchParams` create the same list or throw the same exception, whatever the built-in constructor is; the new instance is linked to no URL. `init_string`, `init_nothing`, `init_sequence` and `init_record` give the lists of the forms of init; `params_creates` and `params_forms` say, after every program, that the new `SvelteURLSearchParams` has them.
- `url_constructor`, `url_object_arg`, `url_copy` ([[ref:lib.reactivity.url.constructor]]): after every program and for all arguments, `new SvelteURL(url, base)` throws exactly when `new URL(url, base)` does, a TypeError when the parser rejects the converted arguments, and otherwise all getters agree. The hypothesis `Roundtrip` says that the serialization of a record that the parser returned parses to a record with the same getters.
- `ofData_inv`: a new instance satisfies `SMap.Inv`, the hypothesis of the theorems about reads and writes of maps and sets.

### Tests {#sec-annex-d-stdlib-pkg-constructors-tests}

`tools/lean-packages/20-stdlib-reactivity-02.js` writes 14 tests, seven lists of cases in production and in development mode, each run in the client and the server variant: the reads of the new instance, the exception, and the calls that the constructor makes to iterators and to `toString`. The generator also runs every case with the constructors of Node.js and compares them with the built-in constructors of the model.

### Simplifications {#sec-annex-d-stdlib-pkg-constructors-simplifications}

- Numbers are the integers, -0 and NaN; Strings have no lone surrogates; `document.all`, a falsy Object, is not a value.
- `Map.prototype`, `Set.prototype` and the iterators of arrays and maps are not patched by user code. Reads of signals by user code during the construction are changes of the state of the program without further structure.
- NewTarget is the class itself; calls without `new` are in [[ref:sec-annex-d-stdlib-el-int]].
- A sequence that Web IDL converts is not closed when an element throws, as the standard says; hosts that close it differ in calls of `return`, which no test observes. A missing `url` argument is the value `undefined`.

## Exports of the motion modules and prefersReducedMotion {#sec-annex-d-stdlib-pkg-reduced}

`SvelteStdlib/Pkg21StdlibMotion02*.lean` compute the exports of the modules of [[ref:sec-stdlib-motion]] and model programs over `prefersReducedMotion` and other `MediaQuery` objects ([[ref:sec-mediaquery]]), read in effects and deriveds, with a host that changes media query lists. The subcommand `motion-library` runs `run`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-modules}

- `graph` is the export declarations of the source modules of the reference, as data: functions, classes with their superclass, objects constructed at the evaluation of the module, re-exports and `export *`. `tools/lean-packages/21-stdlib-motion-02.js` parses the files and fails if an entry is not the parsed one, or if a specifier has another module in the `exports` of the package.
- `resolve`, `exportedNames` and `moduleNs` are ResolveExport, GetExportedNames and GetModuleNamespace of ECMA-262. The modules have no default exports and no cycles; `depth` bounds the chains of re-exports (`depth_suffices`).
- `World.init v m fifo` is the state after the evaluation of `svelte/motion` in the variant `v`: `prefersReducedMotion` is constructed with the class that the import resolves to. `m` gives the `matches` value of the lists that the host returns.
- `construct` is the constructor of `MediaQuery` in both variants ([[ref:sec-mediaquery-constructor]]), with `normalize` for [[ref:sec-normalizemediaquery]]. The state of [[Subscribe]] is `Subscriber.CS`; its calls of start and stop add and remove the `change` listener of the list, and an event (`dispatch`) calls *update* once for each listener.
- `Body` is the function of an effect or a derived, a decision tree over the values that it reads: `current` (tracked or in `untrack`), state variables, and deriveds. `exec` runs it, records the dependencies with their versions, and calls *subscribe*. `refresh`, `connect`, `disconnect`, `runEff`, `visit` and `flush` are the evaluation of deriveds, the render effects that a derived owns when it is connected and disconnected, and a flush.
- `Op`, `step` and `run` are the programs; `reach v m fifo ops` is the state after one.

### Theorems {#sec-annex-d-stdlib-pkg-reduced-theorems}

- `easing_exports`, `transition_exports`, `animate_exports`, `motion_exports`, `events_exports` and `attachments_exports`: [[ref:lib.easing.exports]], [[ref:lib.transition.exports]], [[ref:lib.animate.exports]], [[ref:lib.motion.exports]], [[ref:lib.events.exports]], [[ref:lib.attachments.exports]]. `easing_exports` also says that the exported names are those with a table in [[ref:sec-svelte-easing]].
- `reduced_instance` ([[ref:lib.motion.reduced.instance]]): `instanceof` holds in both variants, at any moment.
- `reduced_current` ([[ref:lib.motion.reduced.current]]): after any program, a read of `current`, in a reaction or not, gives the `matches` value that the list of the module has at that moment.
- `reduced_reactive` and `reduced_reactive_now` ([[ref:lib.motion.reduced.reactive]]): an effect whose last run read `current` runs again after a `change` event, and sees the value of the list. `reduced_reactive_derived` and `reduced_reactive_through`: so does a derived. `change_reruns` is the statement for every `MediaQuery` object. The proof rests on two invariants: a recorded version that is still the current one means that the subscription is active (`Rec`), and the list has one listener exactly while it is (`Lis`).
- `reduced_reactive_observed` and `reduced_reactive_derived_observed` state the same on the program and its log only: the reads are those of the last run in the log, and the program does not destroy the effect. `effect_reads`: every effect whose function reads `current` first satisfies the hypothesis after the next flush. The events are those dispatched while no function runs, so these theorems do not state [[ref:lib.motion.reduced.reactive]] completely; [[ref:sec-annex-d-stdlib-pkg-reduced-events]] does.
- `reduced_server` ([[ref:lib.motion.reduced.server]]): on the server `current` is false and `matchMedia` is not called, whatever the host answers.

### Simplifications {#sec-annex-d-stdlib-pkg-reduced-simplifications}

- Functions of effects and deriveds do not write state, create effects, or dispatch events, and deriveds do not read deriveds; so a flush is one pass over the effects. An event that a running reaction dispatches after it read `current` is therefore outside the model; there the reference loses it in the first run of an effect, and the algorithm and the reference lose it in a derived. Effects run in the order of their creation. The tests do not compare the order of effects of different roots.
- [[ref:sec-flush]] runs the internal tasks before the batch. The reference has one queue for these tasks and the flush of a batch that was created outside a flush, so a teardown task of `createSubscriber` that was queued after the batch runs after the effects. The field `fifo` selects the order, the theorems hold for both, and the generated programs are those whose result does not depend on it.
- On the server, programs only read values: effects do not run.
- The order of the names of a namespace is not modelled.

### Generated tests {#sec-annex-d-stdlib-pkg-reduced-tests}

`tools/lean-packages/21-stdlib-motion-02.js` writes `tests/suite/90-formal-pkg-21-stdlib-motion-02`: `exports`, `current`, `reactive`, `derived`, `server` and five random programs. For each operation a test compares the result, the runs of effects and the evaluations of deriveds, with the values that they read. The generator itself compares `prefersReducedMotion instanceof MediaQuery` with the reference in both variants, because the harness loads the server build of `svelte/reactivity` twice. Each test runs in a process of its own, because `prefersReducedMotion` is created once, by the evaluation of the module, on the host that the test installs.

## Results, getOrInsert, set methods and stored values {#sec-annex-d-stdlib-pkg-collections}

`SvelteStdlib/Pkg20StdlibReactivity03*.lean` put any number of maps and sets, with the reactions that use them, into one program. The command `reactive-collections` runs `run`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-collections-definitions}

- A `World` is a list of objects: `SvelteMap` (a state of `Map.lean`), `SvelteSet` (a state of `SetReq.lean`), a set-like object with any `size`, `has` and `keys`, an ordinary object, and a `$state` proxy with a source for each property that was read. Every object has data properties.
- `call` calls one method on one object, or reads or writes a property. It gives the result (a value, the drained iterator, or an exception), the new world and the dependencies recorded.
- `runOp` is the seven set methods of ECMA-262 with an argument, step by step, with each reactive read of the argument; `native` is their result on a Set Record as filters.
- A list of calls can call a method on the result of an earlier call (`Target.res`), as `map.set(a, 1).set(b, 2)` and `map.get(k).n` do. A `Reaction` is such a list, with the calls and the dependencies of its last run. A run records no dependency on the maps and sets that it creates itself, for example the result of `union` in its body ([[ref:sec-createinstancesource]]).
- `Sys.step` runs a statement (create an object, create a reaction, make calls) and the flush after it (`pass`), which runs each reaction with a dependency whose version has changed.

### Theorems {#sec-annex-d-stdlib-pkg-collections-theorems}

- `after_inv`, `Later`: every program keeps the invariant of every object, and takes a map or a set only through the operations of `Map.lean`; so a reaction that is notified stays notified. `act_runs` and `act_quiet`: which reactions a flush runs.
- `map_set_returns` ([[ref:lib.reactivity.map.set-returns]]), `map_delete_absent` ([[ref:lib.reactivity.map.delete-absent]]), `set_add_present`, `set_add_returns` ([[ref:lib.reactivity.set.add-present]]), `set_delete_absent` ([[ref:lib.reactivity.set.delete-absent]]). `map_delete_absent_anywhere`, `set_add_present_anywhere` and `set_delete_absent_anywhere` say the same of a call at any point of any list of calls, also in a reaction.
- `getOrInsert_like_set` ([[ref:lib.reactivity.map.getorinsert]]): the state and the reactions after `getOrInsert` of an absent key are those after `set`. `getOrInsert_tracks`, `inserts_reads` ([[ref:lib.reactivity.map.getorinsert-tracks]]).
- `set_op_reruns` ([[ref:lib.reactivity.set.set-methods]], [[ref:lib.reactivity.set.set-like-result]]): after any later statements, a call that adds or deletes an element of the receiver runs the reaction again.
- `own_untracked`: writing a map or a set that the last run of a reaction created notifies nothing that this run read. The two theorems above are about the other maps and sets.
- `runOp_native`, `native_facts`, `native_nodup`, `set_op_result`, `set_like_result`: the results; the four set-like methods return a new `SvelteSet` with the elements of the built-in result, in order.
- `ordinary_later`, `stores_argument`, `stored_as_given`, `shallow`, `shallow_through_get` ([[ref:lib.reactivity.builtins.shallow]]): values are stored and returned as given, and a write of a property of an object that is not a `$state` proxy runs no reaction. `shallow_any`: whatever is stored, such a write runs a reaction only if one read a source of the object itself. An example shows that the same write to a stored `$state` proxy does.

### Tests {#sec-annex-d-stdlib-pkg-collections-tests}

`tools/lean-packages/20-stdlib-reactivity-03.js` writes 37 tests. After each statement a test compares the results of its calls and the reactions that ran again, with their results: 25 programs by requirement (calls in statements and in effects; sets that a reaction creates; the set methods with a `SvelteSet`, a `SvelteMap`, a built-in `Set`, inconsistent and infinite set-like objects, and the receiver itself as the argument) and 12 random programs.

### Simplifications {#sec-annex-d-stdlib-pkg-collections-simplifications}

- A flush runs each reaction at most once, in order of creation; the executable reports a program in which a reaction would be left to run, and the generator rejects it. The tests do not observe the order of the reactions.
- The contexts of [[ref:sec-checkmutation]] are not modelled.
- `add` of a new element creates its value source at once, as in [[ref:sec-annex-d-stdlib]]; no version differs.
- User code in `size`, `has`, `keys` and in the callback of `getOrInsertComputed` touches no source, and does not throw. -0 is not a value.
- The properties of a `$state` proxy hold the values written, without nested proxies.

## Creation runs, unsafe mutations and untracked reads (package 20-stdlib-reactivity-04) {#sec-annex-d-stdlib-pkg-context}

`SvelteStdlib/Pkg20StdlibReactivity04*.lean` run the methods of the five classes of `svelte/reactivity` in a context: inside effects, deriveds, block effects, async reactions and `untrack`. Every method is the list of the steps of its clause, on the primitives Get, CheckMutation, InternalSet, CreateSource and CreateInstanceSource. The command `reactive-context` runs `Sys.step`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-context-definitions}

- `Core` is the state of the agent: the instances with their [[CreationRun]], the sources, and the runs in progress (`Frame`), each with the kind and the runes flag of its reaction, its owned sources, its dependencies and its writes.
- `get`, `check`, `iset`, `createSource`, `createInstance` are the primitives; `call` is a method call, `computed` is `getOrInsertComputed` with a callback that is itself user code.
- `Rule` says who owns a source that an instance creates after its construction. `fixed` is [[ref:sec-createinstancesource]]: the creation run, whenever it is in progress. `written` is the rule of svelte 5.59.2 and of an earlier text of the specification: the current run, if it is the creation run ([[ref:sec-annex-f-instance-source-nested]]).
- `Code` is user code: a tree in which the next step is any function of the results so far. It constructs instances, calls methods, catches exceptions, calls `untrack`, and runs other reactions inside a run. `exec` runs it and records every call with the state before and after it.
- `Sys` adds effects; `flush` runs those that were scheduled by their own writes or have a changed dependency, until none is left.
- URL records, the methods of `Date.prototype`, experimental async mode and the choice of [[ref:sec-sveltemap-set]] step 8.b are parameters (`Env`).

### Theorems {#sec-annex-d-stdlib-pkg-context-theorems}

- `run_ok`: in every state that a program reaches, a run owns exactly the sources that the rule gives it, and every dependency of a run comes from a call that it made.
- `untracked_same`, `untracked_no_dependency`, `untracked` ([[ref:lib.reactivity.builtins.untracked]]).
- `owned_derived`, `owned_derived_computed`, `new_owned`, `searchParams_owned` ([[ref:lib.reactivity.owned.derived]]).
- `owned_effect`, `owned_effect_not_scheduled`, `owned_effect_any_path` ([[ref:lib.reactivity.owned.effect]]), for the rule `fixed` and with experimental async mode off. `written_nested`: with the rule `written`, an effect that creates a map, evaluates a derived that reads a key of it, reads the key itself and writes it is scheduled again in every pass of the flush. `owned_effect_any_path`: the run owns every source of its instances that it or a nested run wrote, also removed ones, so step 1.a of [[ref:sec-scheduleselfinvalidation]] skips them and no path of dependencies, also through a derived that was created elsewhere, schedules the effect; `written_through`: with the rule `written` such a derived does. `owned_effect_async`: with experimental async mode on, an effect that reads and writes its own map is scheduled again.
- `unsafe_mutation`, `mutation_allowed`, `legacy_block` ([[ref:lib.reactivity.unsafe-mutation]]).
- `computed_present`, `computed_not_allowed`, `computed_blocked`, `computed_absent`, `computed_exec` ([[ref:lib.reactivity.map.getorinsertcomputed]]).
- `parWrite_no_read`, `write_no_dependency` ([[ref:lib.reactivity.params.write-no-read]]).

### Tests {#sec-annex-d-stdlib-pkg-context-tests}

`tools/lean-packages/20-stdlib-reactivity-04.js` writes 60 tests. After each statement a test compares the runs that began, the results or error codes of all calls and the calls of callbacks. The programs `owned-effect-nested-read-*` are those in which the two rules differ; the generator checks that no other program does. The ones for maps and sets fail on the reference, and so do `owned-effect-derived-elsewhere-map` and `owned-effect-derived-elsewhere-set` ([[ref:sec-annex-f-instance-source-nested]]).

### Simplifications {#sec-annex-d-stdlib-pkg-context-simplifications}

- A reaction that runs inside a run (`Code.run`) runs once: a child effect is not run again when its dependencies change. The generated programs have none for which this matters.
- `flush` does not record a derived that a run read as a dependency of that run. That is exact for a derived that the run created, outside experimental async mode. For one that was created elsewhere, `owned_effect_any_path` covers the writes of the run itself (`reach` is any relation), and no generated program changes such a derived after the run.
- The theorems on scheduling count at least the writes that [[ref:sec-scheduleselfinvalidation]] counts: its step 1.a, which skips owned sources, is left out.
- The run of an async reaction is its part up to the first `await`.
- How the constructors read their arguments is not part of this model, and -0 is not a value.
- `values` stands for `entries`, `forEach` and iteration, which read the same sources.
- Batches are not modelled: with experimental async mode on, only the ownership of sources differs.

## Store subscriptions (package 03-scoping-05) {#sec-annex-d-stdlib-store-subscriptions}

`SvelteStdlib/Pkg03Scoping05*.lean` model Subscribe ([[ref:sec-subscribe]]) and StoreGet ([[ref:sec-storeget]]) with any stores, inside a machine of deriveds, effects and component instances. The command `store-subscriptions` runs `runOps`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-store-subscriptions-definitions}

- A `Store` is code (`SCode`) for `subscribe`, for the unsubscriber and for `set`. It keeps a value and a list of subscribers, reads and writes signals, throws, and calls the functions that it received, at any time and with any values. `subscribe` returns `undefined` or `null`, or an object that is a function or not and has any property `unsubscribe`. `writable` is the store of `svelte/store`.
- The code of a component (`Code`) evaluates store subscriptions, reads and writes signals, reads deriveds, calls `set`, assigns store names and receives the exceptions of these operations. `Mode` says whether it runs in an event handler, a derived, an effect or a teardown function.
- `storeGet` follows the steps of StoreGet on a table with a record for each instance and name. `assignName` is an assignment of a store name; with `Cfg.eager` it unsubscribes at once ([[ref:store.sub.store-change]]).
- The state has a log of the calls of `subscribe`, of subscribers and of unsubscribers, of evaluations and of runs. `lastRun`, `prevStore`, `lastSub` and `unsubCount` read it.
- `Steps` is the relation of the steps of the model; `steps_runOps` proves that every program is made of them, and `Reach` are the states at the points of runs. `Inv` relates the tables to the log, and `Reach.inv` proves it at every such point. For `writable`, `Reach.synced` and `Reach.opened` relate the store to the records.

With `Cfg.fixed` the model is [[ref:sec-storeget]]; without it, it is the algorithm of svelte 5.59.2, which lacks three things: a subscriber whose subscription has been replaced does nothing; the source is set to `undefined` before a new store is subscribed; and the result for the store `undefined` or `null` is always `undefined`. `Pkg03Scoping05Examples.lean` shows what the first two change.

### Theorems {#sec-annex-d-stdlib-store-subscriptions-theorems}

- `subscribe_untracked`, `storeGet_untracked`, `reaction_untracked` ([[ref:store.sub.subscribe-untracked]]); `contract_function`, `contract_object`, `contract_nullish`, `storeGet_contract_nullish` ([[ref:store.sub.contract-function]], [[ref:store.sub.contract-object]], [[ref:store.sub.contract-nullish]]).
- `store_value`, `async_first_value`, `initial_sync_values` ([[ref:store.sub.value]], [[ref:store.sub.async-first-value]], [[ref:store.sub.initial-sync-values]]).
- `evaluation_recorded`, `effect_depends`, `store_update`, `derived_updated`, `store_update_derived` ([[ref:store.sub.update]]); `object_update`, `equality_primitive`, `no_update` ([[ref:store.sub.equality]]).
- `subscribe_once`, `subscribe_at_most_once`, `same_store_no_call` ([[ref:store.sub.subscribe-once]]); `first_evaluation_subscribes`, `lazy_origin`, `never_evaluated_never_subscribed` ([[ref:store.sub.lazy]]); `lifetime`, `stop_keeps` ([[ref:store.sub.lifetime]]).
- `script_read`, `evaluation_current`, `script_read_writable` ([[ref:store.sub.script-read]]); `store_change`, `store_change_nullish`, `storeGet_log` ([[ref:store.sub.store-change]]); `store_nullish` ([[ref:store.sub.nullish]]); `invalid_shape` ([[ref:store.sub.invalid-shape]]).
- `unsubscribe_destroy`, `unsubscribe_at_most_once` ([[ref:store.sub.unsubscribe-destroy]]); `destroyed_value`, `destroyed_writable`, `destroying`, `set_always` ([[ref:store.sub.destroyed]]); `per_instance`, `other_records` ([[ref:store.sub.per-instance]]).

### Simplifications {#sec-annex-d-stdlib-store-subscriptions-simplifications}

- The code of a store calls no other store and evaluates no store subscription; it can write signals. `writable` has no start function.
- A reaction is found out of date by comparing the versions of its dependencies at each visit of a flush. Effects are visited in the order of their numbers, and a derived reads only deriveds with smaller numbers. A destroyed block names the effects and instances that it destroys.
- After a call of [[Unsubscribe]] the record has none, also if the call threw, and the destruction of an instance calls the other unsubscribers after one has thrown.
- The value -0 passed after 0 is not stored, as SafeEquals takes them for equal; the theorems about values identify the two.

## Programs over createSubscriber (package 20-stdlib-reactivity-06) {#sec-annex-d-stdlib-pkg-subscriber}

`SvelteStdlib/Pkg20StdlibReactivity06*.lean` run [[ref:sec-createsubscriber-function]] on an executable part of the reactivity model of chapter 7, for arbitrary user code. The command `create-subscriber` runs `step`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-subscriber-definitions}

- `Code` is user code as a tree: each operation (read or write of a state variable, read of a derived, read or assignment of a variable that is not reactive, *subscribe*, a call of a value, `untrack`, return, throw) is followed by a function of its result. Every operation gives its exception to the code that follows, so `try` statements are covered. `Env` holds the start functions, the deriveds, the variant, the depth of the call stack and the round limit.
- `Core` is the state of the agent: [[Count]], [[Stop]] and the version of [[VersionSource]] of each record, the live and the suspended render effects, the queued tasks, state variables, deriveds, effects, the stack of run records, Untracking. `St` adds the trace of events (`Ev`): beginnings and ends of runs, calls of *subscribe* and *update* with the states before and after, calls of `start` and of the stop function.
- `subscribe`, `update`, `getDerived`, `checkDeps` ([[ref:sec-isdirty]]), `refresh` ([[ref:sec-updatederived]]), `evaluate` ([[ref:sec-executederived]]), `connect` ([[ref:sec-reconnect]]), `runEff`, `runTasks` and `flush` are the algorithms. `lvl` gives them the call stack: at its end, a call throws.
- `Steps` lists the elementary changes of the state. Every function is a sequence of them (`lvl_ok`, `run_steps`), and the invariants (`inv_steps`, `ph_steps`, `hit_steps`, `keep_steps`) are proved by induction over `Steps`.

### Theorems {#sec-annex-d-stdlib-pkg-subscriber-theorems}

- `subscribe_untracked` ([[ref:lib.reactivity.subscriber.untracked]]).
- `subscribe_starts`, `subscribe_starts_exactly_once` ([[ref:lib.reactivity.subscriber.start]]), `subscribe_shares` ([[ref:lib.reactivity.subscriber.shared]]). `idle_count`: [[Count]] is the number of live render effects and queued tasks of the record. `subscribe_starts_exactly_once` supposes that `start` reaches no derived that calls *subscribe* of the same record (`Avoids`): from such a derived `start` is called again, because [[Count]] is still 0. It is proved with an invariant of whole programs (`Scoped`, `run_once`), since a derived that is connected again runs its suspended render effects without a call of *subscribe*. `subscribe_starts_once` is the special case of a `start` that reads no derived.
- `start_untracked`, `commit_dependencies` ([[ref:lib.reactivity.subscriber.start-untracked]]).
- `update_reruns_effect`, `update_before_subscribe_reruns`, `update_reruns_derived` (for an *update* while no evaluation in progress had read the derived), `update_reread_derived` (the next read, for every *update*), `update_in_evaluation_kept`, `reevaluation_cause` ([[ref:lib.reactivity.subscriber.update]]).
- `update_unsafe`, `update_safe`, `update_in_untrack` ([[ref:lib.reactivity.subscriber.update-unsafe]]).
- `resubscribe_reevaluates`, `resubscribe_program` ([[ref:lib.reactivity.subscriber.resubscribe-derived]]).
- `server_never_starts` ([[ref:lib.reactivity.subscriber.server]]).

`Pkg20StdlibReactivity06Examples.lean` has programs that satisfy the hypotheses of the theorems.

### Simplifications {#sec-annex-d-stdlib-pkg-subscriber-simplifications}

- Effects are user effects in effect roots of their own, created and destroyed outside every reaction; their exceptions are recorded and end nothing. Deriveds have no [[Owner]], and records and deriveds are not created by code. Batches, forks and asynchronous work are not modeled.
- There are no statuses: a reaction is dirty if a version that it recorded is not the current one. An effect records, for a source, the version at the start of its run, and for a derived the version that its first read saw, which gives [[ref:reactivity.set.self-invalidation]]. A derived records the versions at the end of its evaluation. So in the model a derived is also evaluated again after it called *update* for a derived that it had read, where [[ref:sec-commitdependencies]] leaves it clean and [[ref:lib.reactivity.subscriber.update]] has an exception. The theorem about the end of a flush has a hypothesis that excludes this case, `updated_evaluated_again` is the fact about the model without it, and the generated tests leave the case out.
- A derived that reads itself throws `derived_references_self`, as in development mode; in production mode the reference implementation recurses until the call stack is full. The generated tests have no such program.
- RemoveReaction is computed in closed form after each run (`settle`): the deriveds that no effect and no run in progress reaches are disconnected.
- In a flush, the queued tasks run before the next round over the effects, and the effects run in the order of their creation. Both orders are implementation-defined; the generated tests do not depend on them.
- A result of `start` that is not a function is ignored; step 2.c.iii.1.b.i would throw for it in a microtask.
- The run of the render effect has no run record while `start` runs: `start` is untracked, so none could be observed.

The generator `tools/lean-packages/20-stdlib-reactivity-06.js` writes 9 tests, one of them with 24 random programs. Its option `--fuzz` compares more programs: 900 random programs (seeds from 300000) agreed with svelte 5.59.2, and so did 200 programs whose start function reads deriveds that subscribe to the other record.

## Assignments to store subscriptions (package 03-scoping-06) {#sec-annex-d-stdlib-store-assignments}

`SvelteStdlib/Pkg03Scoping06*.lean` extend the machine of [[ref:sec-annex-d-stdlib-store-subscriptions]] with values, objects and the expressions that assign store subscriptions ([[ref:sec-store-subscription-assignment]]), with reassigned store names in legacy mode, and with server rendering. The command `store-assignments` runs `runProg`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-store-assignments-definitions}

- `JV` are the values: `undefined`, `null`, booleans, Numbers, BigInts, strings and objects. `Obj` is an ordinary object or an array. `Js` has the oracles of ECMA-262: the binary operators, StringToNumber, ToPrimitive and the addition of Numbers.
- `Expr` has assignments with every kind of operator, update expressions, destructuring assignments (`Pat`) and `for-of` and `for-in` heads, whose targets (`Root`) are store subscriptions, variables, state, store names, context bindings of each blocks and props, with a path of properties; and reads, calls of `set`, each blocks and component instances.
- `eval` evaluates an expression in a world `W`: a state of the machine, the objects, the variables and the effects. Every read of a store subscription is `storeGet`, every call of `set` is `callSet`.
- `Sets E md s v x w r` says that from `w` the result `r` is reached by one call `set(v)` of the store `s`, after which only code of the store runs, and that the value is `x`, or the exception of `set`.
- `Comp.isLegacyState` is step 3 of IsLegacyState ([[ref:sec-islegacystate]]) with the case of [[ref:store.sub.legacy-reassigned-let]].
- `Reads E md n e w u` says that the evaluation of `e` from `w` evaluates `$n` in the world `u`, at any place of `e`.
- `collStore` is the store subscription that the collection expression of an each block references; `Env.items` gives it to the context bindings of the block.
- `flush` visits the effects and runs those with a dependency of an older version.

### Theorems {#sec-annex-d-stdlib-store-assignments-theorems}

- `assign_store`, `assign_store_throws`, `read_after_sets` ([[ref:store.sub.assign]]); `compound_store`, `logical_store`, `logical_store_short` ([[ref:store.sub.compound]]); `update_store`, `update_types` ([[ref:store.sub.update-expression]]).
- `mutate_store`, `mutate_same`, `mutate_untracked`, `assignMem_eq` ([[ref:store.sub.mutate]]); `each_item_store`, `each_item_nullish`, `each_item_refs`, `each_item_plain` ([[ref:store.sub.each-item-mutation]]).
- `destr_store`, `destr_value`, `assignPat_calls`, `assignPat_order`, `tgt_assign`, `for_head_store`, `for_head_calls`, `for_statement_calls` ([[ref:store.sub.assign-pattern]]).
- `bind_store`, `bind_store_member`, `bind_component` ([[ref:store.sub.bind]]); `prop_mutate_store`, `sets_updates`, `reader_depends`, `prop_mutate_plain`, `prop_mutate_plain_updates_nothing` ([[ref:store.sub.bind-component-mutation]]).
- `legacy_let_is_state`, `legacy_state_only`, `runes_no_state`, `legacy_reassign_updates`, `legacy_switch`, `runes_reassign_inert` ([[ref:store.sub.legacy-reassigned-let]]).
- `server_read`, `server_once`, `server_unsubscribed`, `server_shape`, `server_assign` ([[ref:store.sub.server]]).

### Tests {#sec-annex-d-stdlib-store-assignments-tests}

`tools/lean-packages/03-scoping-06.js` writes 20 tests. After each step a test compares the calls of `subscribe`, of unsubscribers and of `set`, and the logged values. The generator checks that no expected result depends on a choice that the specification leaves open. Update expressions on strings and BigInts and store subscriptions in the head of a `for` statement are proved but not tested, because the reference fails there (Annex F). The value of an assignment to a context binding of an each block is not tested either: the reference evaluates it to `undefined` ([[ref:sec-annex-f-each-item-value]]).

### Simplifications {#sec-annex-d-stdlib-store-assignments-simplifications}

- Numbers are the integers, -0 and `NaN`. The oracles have no side effects, and property names are constants.
- Objects have no accessors and are no proxies; strings have no properties. Only arrays are iterable, and a `for` loop takes the elements when it starts.
- The code of a store does not access the objects of the component. Reads of context bindings record no dependency.
- `Pat.vals` gives the values for patterns whose targets are identifiers and whose defaults are literals; the order is proved for the others too, if the defaults only read. Both are proved for store names that are constants.
- Shadowing and the classification of names are in `SvelteStatic`; an each block has at most one store subscription in its collection expression.
- Of IsLegacyState only step 3 is modelled, since a store name is no collection. Assignments that a component makes to a store name are those of its expressions.
- Server rendering is synchronous. It uses the same `storeGet` as the client.

## MediaQuery and the values of svelte/reactivity/window (package 20-stdlib-reactivity-07) {#sec-annex-d-stdlib-pkg-media}

`SvelteStdlib/Pkg20StdlibReactivity07*.lean` model [[ref:sec-mediaquery]] and [[ref:sec-svelte-reactivity-window]] in programs with effects and deriveds. They extend the model of createSubscriber of [[ref:sec-annex-d-stdlib-pkg-subscriber]] by a browser. The command `media-query` runs the statements of `Prog.stmts`, which the theorems are about; the command `media-query-normalize` runs `normalize`.

### Definitions {#sec-annex-d-stdlib-pkg-media-definitions}

- `Host` is the part of the browser that is observed: the properties of `window`, the media query lists with `matches`, the registered callbacks (listeners and animation frame requests), and the `MediaQuery` objects. `HostOp` are its operations. Each one is recorded in the trace, with the state before it.
- `normalize` is NormalizeMediaQuery ([[ref:sec-normalizemediaquery]]) on UTF-16 code units. `Parenthesized` and `WholeWord` state its conditions without the algorithm.
- `UCode` is user code that also constructs `MediaQuery` objects, reads `current`, and, for the browser, changes a property or `matches` and dispatches events. `UCode.code` translates it to the code of the model of createSubscriber: `constructCode` ([[ref:sec-mediaquery-constructor]]), `currentCode` with `getter` ([[ref:sec-mediaquery-current]], [[ref:sec-createreactivevalue]]), `startCode` (the start functions, by the table `wants`), `watchCode` ([[ref:sec-watchresolution]]), `fireCode` (the callbacks of a dispatched event, called without an active reaction as in [[ref:sec-addmanagedlistener]]).
- `Prog` is a program with its variant, deriveds and browser; `runP` first evaluates the module `svelte/reactivity/window` (`bootCode`).
- `HostOK` and `WI` are the invariant: the registered callbacks of a record are those of `wants` while its [[Count]] is positive, and none otherwise; [[Stop]] removes exactly them.

### Theorems {#sec-annex-d-stdlib-pkg-media-theorems}

- `normalize_spec`, `normalize_unchanged` ([[ref:lib.reactivity.mediaquery.normalize]]).
- `matchMedia_calls`, `construct_once`, `constructed` ([[ref:lib.reactivity.mediaquery.construct]]).
- `current_matches` ([[ref:lib.reactivity.mediaquery.current]]).
- `change_reruns_effect`, `change_reruns_derived` ([[ref:lib.reactivity.mediaquery.reactive]]). `event_reruns_effect` and `event_reruns_derived` state the same for every event and every record, so also for the exports of `svelte/reactivity/window` whose start function adds listeners. `change_reread_derived` and `event_reread_derived`: a derived that no effect reads is evaluated again at its next read after the event.
- `one_listener`, `listener_added`, `listener_removed`, `listener_removed_derived`, `listener_kept` ([[ref:lib.reactivity.mediaquery.listener]]). `listener_removed_derived` is about a derived that no effect reads any longer and that keeps its [[Deps]]; it rests on the invariant `Held` (`run_held`): a derived whose [[Connected]] is true is reached from an effect or a run in progress, and one whose [[Connected]] is false owns no render effect of the record, unless it called *subscribe* while it was not connected.
- `mediaquery_server` ([[ref:lib.reactivity.mediaquery.server]]).
- `window_value` ([[ref:lib.window.value]]), `window_server`, `server_no_listener` ([[ref:lib.window.server]]).

`Pkg20StdlibReactivity07Examples.lean` has programs that satisfy the hypotheses of the theorems.

### Simplifications {#sec-annex-d-stdlib-pkg-media-simplifications}

- Those of [[ref:sec-annex-d-stdlib-pkg-subscriber]]. `current_matches` and `window_value` suppose that the call stack is not full, and the theorems about events that the program has no stack overflow. The theorems about a flush suppose that it ends normally.
- A browser changes `matches` and dispatches `change` by operations of the program, so that programs with a changed value and no event, and the converse, are covered too. A callback that throws ends only itself, as with the host's exception reporting.
- The callbacks of an event are called as in `untrack`, not with ActiveReaction null. Their writes behave the same: CheckMutation does not throw, and they read no signals.
- A request of the next animation frame that the function check makes stands for the one that called it.
- ToString of the ratio of the resolution query is parametric in what the program gives; it occurs in no theorem but as the argument of a call that WatchResolution makes.
- `matchMedia` does not throw and returns a new list at each call.
- When a derived dispatches `change` during its evaluation after it read another derived that depends on the list, the model evaluates both again before the flush ends; by [[ref:sec-commitdependencies]] the outer derived is clean, and the inner one is evaluated again at its next read, as the exception of [[ref:lib.reactivity.mediaquery.reactive]] says. The hypothesis of `change_reruns_derived` and `event_reruns_derived` on evaluations in progress excludes this case, and the generated tests leave it out.

The generator `tools/lean-packages/20-stdlib-reactivity-07.js` writes 8 tests: one for each group of requirements, one with random programs, one with 60 queries. Its option `--fuzz` compares more programs: 80 random segments agreed with svelte 5.59.2.

## get, readonly, derived, toStore and fromStore of svelte/store (package 20-stdlib-reactivity-08) {#sec-annex-d-stdlib-pkg-bridges}

`SvelteStdlib/Pkg20StdlibReactivity08*.lean` model [[ref:sec-store-get]], [[ref:sec-store-readonly]], [[ref:sec-subscribetostore]], [[ref:sec-store-tostore]] and [[ref:sec-store-fromstore]] in four parts, each with a command: `from-store`, `store-consumers`, `store-objects` and `to-store`. The theorems are about the functions that the commands run.

### Definitions {#sec-annex-d-stdlib-pkg-bridges-definitions}

- `From`: stores are code (`SCode`) that runs on the model of createSubscriber of [[ref:sec-annex-d-stdlib-pkg-subscriber]]. The callbacks that are subscribed to a store are registrations of its `Host`. `World.get` is `get`, `World.current` and `World.assign` are the getter and the setter of `current`, `runP` runs a program of effects, deriveds, code outside them and flushes.
- `Sub`: `subTo` is SubscribeToStore, `getStore` is `get`, `openAll` and `closeAll` are steps 7 and 10.a of [[ref:sec-derivedstart]], for the stores of the model of store subscriptions (`Pkg03Scoping05.lean`). An operation runs in a `Mode` (a derived, an effect, outside) and yields the dependencies that the reaction gets. `target` says how a subscription is ended.
- `Objects`: a heap of ECMAScript objects with prototypes, data and accessor properties and functions, with Call, Get and Set; user code is any function of the `this` value, the arguments and the heap. `readonly`, `toStoreObject` and `fromStoreObject` are the algorithms.
- `To`: `Get` is a function that reads sources and deriveds, that of `get` or of a derived, `refresh` brings the deriveds up to date, `run` runs subscriptions, writes, flushes, and re-runs and the destruction of the effect that was active when `toStore` was called. A derived reads sources and the deriveds before it. `outdated` says of a log that a signal which the last call of get read has changed since.

### Theorems {#sec-annex-d-stdlib-pkg-bridges-theorems}

- `get_object`, `get_nullish`, `get_spec` ([[ref:lib.store.get]]).
- `target_method`, `closeAll_spec`, `derived_start`, `derived_current`, `derived_stop`, `derived_accepts`, `derived_ends` ([[ref:lib.store.subscribe-to-store]]).
- `subTo_deps`, `subscribe_writes`, `get_deps`, `openAll_spec` ([[ref:lib.store.untracked-subscribe]]).
- `readonly_returns`, `readonly_keys`, `readonly_subscribe` ([[ref:lib.store.readonly]]).
- `tostore_returns`, `tostore_readable` ([[ref:lib.store.tostore.readable]]), `tostore_writable`, `update_user` ([[ref:lib.store.tostore.writable]]).
- `update`, `refresh_spec`, `outdated_iff`, `value_delivered`, `write_log`, `stopped` ([[ref:lib.store.tostore.update]]).
- `current_is_get`, `untracked_read` ([[ref:lib.store.fromstore.untracked]], [[ref:lib.store.fromstore.server]]).
- `delivery_reruns_effect`, `delivery_reruns_derived`, `delivery_reread_derived`, `current_tracked`, `delivered_value`, `at_most_one`, `subscribed_while_read`, `subscribed_or_outdated`, `unsubscribed_after`, `unsubscribed_after_derived` ([[ref:lib.store.fromstore.reactive]]).
- `fromstore_returns`, `fromstore_property`, `fromstore_assign` ([[ref:lib.store.fromstore.setter]]).

`Pkg20StdlibReactivity08Examples.lean` has programs that satisfy the hypotheses of the theorems.

### Simplifications {#sec-annex-d-stdlib-pkg-bridges-simplifications}

- `From` has the simplifications of [[ref:sec-annex-d-stdlib-pkg-subscriber]]. The theorems about a flush suppose that it ends normally. IsTrackingContext() is a call of *subscribe* of a record whose start function throws. RemoveReaction in closed form leaves one case out: when a derived that has become connected stops reading a derived that was evaluated outside every effect, [[ref:sec-commitdependencies]] suspends the effects of the latter, which ends its subscriptions, and the model keeps them. That is implementation-defined ([[ref:lib.store.fromstore.reactive]] requires the subscription only while an effect depends on *current*), and the generated tests leave this case out.
- In `Sub` a derived store has at most one subscriber and an automatic callback, its dependencies do not call the invalidate callback, and an element of its array for which no value was passed is `undefined`. What it does after a start or a stop that threw is not modeled. The model accepts dependencies that are `undefined` or `null`, which `derived` does not ([[ref:lib.store.derived.falsy]]).
- In `Objects`, objects have no symbol keys, and prototypes are not proxies. The command does not call the getter of `current` or `subscribe` of `toStore`, which the other parts model.
- In `To`, get only reads signals and does not throw, and a run callback does nothing that the store sees; if it writes a signal that get reads, get runs again in the same flush. The flush brings all deriveds up to date, not only those that get reads, and their evaluations are not in the log.

The generator `tools/lean-packages/20-stdlib-reactivity-08.js` writes 15 tests. Its option `--fuzz` compares more random programs.

## The class Spring {#sec-annex-d-stdlib-pkg-spring}

`SvelteStdlib/Pkg21StdlibMotion07*.lean` model a `Spring` ([[ref:sec-spring]]) with its constructor, accessors, options objects, frame tasks and promises. The command `spring-class` runs `construct` and `step`, the functions that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-spring-definitions}

- `Val` is an ECMAScript value; its Numbers are the doubles of [[ref:sec-annex-d-stdlib-pkg-easing]], with signed zeros, infinities and NaN. `Js` is ToNumber of Strings, functions, Arrays and objects, a parameter. `Arg` is an options argument: `undefined`, `null`, or a value with any function as its Get.
- `stepV` is [[ref:sec-springstep]] for Numbers, Date objects, Arrays and objects, with the division by 0 of IEEE 754; `ctxAt` and `springFrame` are [[ref:sec-springframe]].
- `St` is the object with the list of its frame tasks, each with [[Active]] and the promises that wait for it, the list of the promises that `set` has returned, and the queued microtasks. `set`, `update`, `runTask`, `frame` and `microtasks` are [[ref:sec-spring-set]], [[ref:sec-springupdate]], [[ref:sec-runframetasks]] and step 8 of `set`.
- `accessor` is the table of [[ref:sec-spring-accessors]], with optional setters. `Op`, `step` and `run` are programs of calls of `set`, reads and assignments, animation frames and microtasks, in any order.
- `setAsk` is `set` as a program that performs Get on its options (`Ask`), and `setReads` gives the properties that it reads.
- `Inv` is the invariant: only the task in [[Task]] is active, a pending promise is that of [[Deferred]], and the task of a moving spring will resolve it.
- `Since` gives the time of the previous frame, or of the `set` that started the animation, and the value before it, from the history of the program. `FrameIs` says that a frame makes `current` the result of SpringStep for given arguments.

### Theorems {#sec-annex-d-stdlib-pkg-spring-theorems}

- `spring_defaults`, `spring_options`, `clamp_spec`, `spring_accessors`, `spring_current_readonly`, `spring_target_setter`, `spring_target_assigned`: [[ref:lib.motion.spring.defaults]], [[ref:lib.motion.spring.options]], [[ref:lib.motion.spring.accessors]], [[ref:lib.motion.spring.current-readonly]], [[ref:lib.motion.spring.target-setter]].
- `spring_set_options`, `spring_set_reads`, `spring_set_target`, `spring_instant`: [[ref:lib.motion.spring.set-options]], [[ref:lib.motion.spring.set-target]], [[ref:lib.motion.spring.instant]], with every continuation of the program.
- `spring_promise`, `spring_promise_reject`: [[ref:lib.motion.spring.promise]], [[ref:lib.motion.spring.promise-reject]]. A `set` between the frame that settles and the microtasks still rejects the promise.
- `spring_step`, `spring_dt_clamp`, `spring_continue`, `spring_live_params`: [[ref:lib.motion.spring.step]], [[ref:lib.motion.spring.dt-clamp]], [[ref:lib.motion.spring.continue]], [[ref:lib.motion.spring.live-params]], for every state in which the spring moves and every time of the next frame.
- `spring_dt_zero_finite`: [[ref:lib.motion.spring.dt-zero]], in every component of an Array or object (`stepV_comp`) for which the sum of the velocity and the acceleration is finite; `stepD_dt_zero` says that the step is NaN otherwise. `spring_dt_zero` gives bounds that suffice: Numbers up to 2 ** 1000 in magnitude, momenta that are not negative, parameters that are not NaN. An example shows that without the time step of 1/60 the step is NaN.
- `spring_momentum`, `spring_momentum_persist`: [[ref:lib.motion.spring.momentum]], [[ref:lib.motion.spring.momentum-persist]]. The inverse mass is the number of recoveries since the last momentum, one for each frame that moved the spring; `step_deviation` says in exact arithmetic that the step differs from the previous movement by the acceleration times the inverse mass.

### Simplifications {#sec-annex-d-stdlib-pkg-spring-simplifications}

- Object identity is not modelled, nor are sparse Arrays, properties with integer keys out of order, getters, and conversions to Number that throw. If the current value and the target are not both Arrays or both objects, SpringStep has no result (`Fail.shape`).
- The sources are plain fields: [[ref:lib.motion.spring.reactive]] and [[ref:lib.motion.unsafe-mutation]] are not modelled here.
- An animation frame runs RunFrameTasks once. After a callback that throws the task stays active, which Annex E leaves to the implementation.

### Generated tests {#sec-annex-d-stdlib-pkg-spring-tests}

`tools/lean-packages/21-stdlib-motion-07.js` writes 15 tests of one or more programs. After each operation a test compares the result, `current` and `target`, after a `set` the properties that it read from its options, and after the microtasks the states of all promises; the promise of an instant `set` has to be fulfilled when `set` returns. Each test also compares the accessors of `Spring.prototype` with the table `accessor`. The generator also runs these programs and 60 random ones on the reference in a plain process and compares all Numbers bit for bit. A `preserveMomentum` that changes the momentum of a moving spring is left out ([[ref:sec-annex-f-spring-momentum]]).

## writable and readable of svelte/store (package 20-stdlib-reactivity-09) {#sec-annex-d-stdlib-pkg-writable}

`SvelteStdlib/Pkg20StdlibReactivity09*.lean` model [[ref:sec-store-writable-readable]] with the store notification queue ([[ref:sec-store-notification-queue]]) for any code of the callbacks. The command `writable` runs the function `runMain`, which the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-writable-definitions}

- `Code` is code of the program: it calls values, creates stores, inspects objects, returns and throws. The functions of the program are any function of the number, the arguments and the log so far, so that a callback may behave differently in each call.
- `World` has the store records, the subscriber records, the queue, the objects and the log. `Ev` are the events: a call says by its `Why` whether the program, start, stop, the first call of `subscribe`, the invalidation or the delivery of a set, or `update` makes it. A set is identified by the position of its write in the log.
- `run` performs a `Task`: a call, StoreSet (`set`, `visit` for step 6, `drain` for step 7), StoreSubscribe (`sub`) or an unsubscriber (`unsub`). A bound of the depth makes it total; the theorems are about every bound for which it yields a result.
- `Reach` are the states of programs. `Steps` is the relation of the changes that the algorithms make, `look` computes the record of a store from the log, and `Legal` says what holds when each event happens (`Pkg20StdlibReactivity09Inv.lean`). `Calm` says that no callback of a store threw, except in the first call of a run callback.

### Theorems {#sec-annex-d-stdlib-pkg-writable-theorems}

- `nested_set`, `outermost_set`, `call_queue` ([[ref:lib.store.queue.reentrant]], [[ref:lib.store.queue.snapshot]]), `late_not_notified` ([[ref:lib.store.queue.snapshot]]).
- `safeEq_spec`, `strictEq_spec`, `same_value`, `set_same` ([[ref:lib.store.safe-not-equal]]).
- `writable_shape` ([[ref:lib.store.writable.shape]]), `readable_shape` ([[ref:lib.store.readable]]).
- `call_set`, `set_notifies`, `quiet_notifies`, `set_plain` ([[ref:lib.store.writable.set]]), `notified_sorted` ([[ref:lib.store.writable.order]]), `delivery_origin` ([[ref:lib.store.writable.invalidate]]), `notified_value` ([[ref:lib.store.writable.invalidate-set]]), `left_not_notified` ([[ref:lib.store.writable.invalidate-unsubscribe]]), `joined_during_set` ([[ref:lib.store.writable.invalidate-subscribe]]).
- `idle_set` ([[ref:lib.store.writable.idle-set]]), `update_spec` ([[ref:lib.store.writable.update]]).
- `subscribe_spec`, `first_value`, `first_call_started` ([[ref:lib.store.writable.initial]]), `start_calls` ([[ref:lib.store.writable.start]]), `start_set_silent` ([[ref:lib.store.writable.start-set]]).
- `stopOr_spec`, `stop_started`, `last_unsubscribe` ([[ref:lib.store.writable.stop-result]]), `unsubscribe_idempotent`, `unsubscribe_again` ([[ref:lib.store.writable.unsubscribe-idempotent]]). `unsubscribe_idempotent` supposes that the stop function of the store is not running and did not throw (`stopping_iff`), because step 6.b of [[ref:sec-storesubscribe]] sets [[Stop]] to null after the call; `unsubscribe_again` says what happens otherwise: the call of the unsubscriber calls the stop function again.

`Pkg20StdlibReactivity09Examples.lean` has programs that satisfy the hypotheses of the theorems, and one in which an unsubscriber calls a stop function again.

### Simplifications {#sec-annex-d-stdlib-pkg-writable-simplifications}

- Values are `undefined`, `null`, booleans, integers, -0, `NaN`, strings and objects; there are no symbols and BigInts. The code of the program cannot change the objects that `writable` and `readable` return.
- What a set does after a callback threw is implementation-defined. The model leaves the queue as it is, as the reference does; the theorems about notifications suppose that no callback threw (`Calm`).
- Code of the program is a function of what the log has, so it depends on nothing outside the model.

The generator `tools/lean-packages/20-stdlib-reactivity-09.js` writes 18 tests, one of them with 24 random programs. Its option `--fuzz` compares more random programs. In the random programs of the suite, stop functions do not call functions of stores; the test `stopping` and the programs of `--fuzz` have stop functions that do.

## Springable values and the identity of objects {#sec-annex-d-stdlib-pkg-spring-values}

`SvelteStdlib/Pkg21StdlibMotion08*.lean` extend the machine of [[ref:sec-annex-d-stdlib-pkg-spring]] with the identity of Date objects, Arrays and objects. The command `spring-objects` runs `construct` and `stepW`, the functions that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-spring-values-definitions}

- `Ref` is an ECMAScript value whose objects carry an `Id`: `user n` for one that the program created, and `made f p` for one that the frame number `f` created for the component at the path `p`. Functions, Symbols and BigInts are `Ref.other`. `Ref.erase` forgets the identities, and `Ref.ids` lists them.
- `stepR` is [[ref:sec-springstep]] on such values; a step that settles returns the target itself, and the steps 1.j, 2 and 3.a create an object. `W`, `set`, `springFrame`, `frame`, `stepW` and `runW` are the object and its programs; `Reach` is the states that a program reaches with values that exist when it passes them (`Ref.old`) and whose objects have distinct keys (`Ref.wf`).
- `walk` gives the last value, the current value and the target of the component at a path, if SpringStep comes to it. `Component` says what a frame makes of one component.

### Theorems {#sec-annex-d-stdlib-pkg-spring-values-theorems}

- `stepW_st`, `runW_st`, `Reach.st`: without the identities, every operation and every program is one of the machine of [[ref:sec-annex-d-stdlib-pkg-spring]], so its theorems hold here too.
- `spring_undefined_current`: [[ref:lib.motion.spring.undefined-current]], with every continuation of the program; `spring_undefined_current_target` is the case of an assignment of `target`.
- `spring_settle_iff`, `spring_settle`: [[ref:lib.motion.spring.settle]]: when a frame stops the spring, which objects `current` then consists of, and that nothing changes it before the next `set`.
- `spring_compound`: [[ref:lib.motion.spring.compound]], at every depth and with one context.
- `spring_date`: [[ref:lib.motion.spring.date]]. An example runs the note of [[ref:sec-spring-requirements]]: from 1003 to 1000 the value stops at 998.
- `spring_invalid_type`: [[ref:lib.motion.spring.invalid-type]], in both directions.

### Simplifications {#sec-annex-d-stdlib-pkg-spring-values-simplifications}

- Those of [[ref:sec-annex-d-stdlib-pkg-spring]], except for the identity of objects. A conversion to Number that throws, such as that of a Symbol as the target, and the TypeError of a subtraction with a BigInt are not modelled.
- If the target of an Array is no Array, or that of an object or `null` is a primitive value, a function, an Array or a Date object, SpringStep has no result (`Fail.shape`); [[ref:sec-annex-e-stdlib-motion]] leaves these cases to the implementation.

### Generated tests {#sec-annex-d-stdlib-pkg-spring-values-tests}

`tools/lean-packages/21-stdlib-motion-08.js` writes 6 tests of several programs. After each operation a test compares `current` and `target` with the model, checks for every object that it is the one the model names or, if a frame created it, one that has not been seen before, and compares the states of the promises after the microtasks. The generator also runs these programs and 80 random ones on the reference in a plain process and compares all Numbers bit for bit. Targets of another shape than the current value are left out ([[ref:sec-annex-f-spring-shape]]).

## Exports of the public modules (package 00-front-10) {#sec-annex-d-stdlib-pkg-runtime-exports}

`SvelteStdlib/Pkg00Front10*.lean` model what `import` gives for the names of [[ref:sec-conformance-runtime-exports]]. The command `runtime-exports` runs `namespaceOf` and `typeofExport`, which the theorems are about. `SvelteElements/Pkg00Front10Behaviour.lean` joins the exports with the theorems about their models; it imports all libraries, so `Main.lean` imports it.

### Definitions {#sec-annex-d-stdlib-pkg-runtime-exports-definitions}

- `referenceGraph` has the export declarations of the source modules that the 13 public modules consist of, and `referenceExports` the conditional `exports` of the package. The generator compares both with the files of the reference.
- `target` and `entry` resolve a specifier for a list of conditions, as PACKAGE_TARGET_RESOLVE of Node.js does. `ClientConditions` and `ServerConditions` are the lists that select the client and the server runtime.
- `resolve`, `exportedNames` and `moduleNs` are ResolveExport, GetExportedNames and GetModuleNamespace of ECMA-262. A binding is a function, a class, an object made with `new`, a property of the global object, or another value; `typeofExport` is `typeof` of it.
- `table` is the table of the clause, which the generator compares with its text, and `otherModules` the exports that chapters 20 and 21 list.
- For an export of `specified`, `Behaves` is a structure with one field for each requirement of the clauses of the export; the type of the field is the statement of the theorems that prove the requirement. For any other export it is false. `pending` lists the other exports of the table with the requirements that no theorem states for the side.

### Theorems {#sec-annex-d-stdlib-pkg-runtime-exports-theorems}

- `core_exports`, `ssr_exports`, `hydration_exports`, `legacy_exports`, `async_exports` and `renderer_exports`: under every list of conditions, each export of the profile exists and is a function ([[ref:conformance.runtime.exports.core]], [[ref:conformance.runtime.exports.ssr]], [[ref:conformance.runtime.exports.hydration]], [[ref:conformance.runtime.exports.legacy]], [[ref:conformance.runtime.exports.experimental-async]], [[ref:conformance.runtime.exports.custom-renderers]]).
- `runtimes`: the module that each specifier selects in the client and in the server runtime. `depth_suffices`: the bound on chains of re-exports cuts none.
- `table_exports` and `other_exports`: every export of the claimed profiles, and of the profiles they depend on, is provided. `other_agree`: the names are those of the module environments of [[ref:sec-annex-d-stdlib-pkg-objects]] and [[ref:sec-annex-d-stdlib-pkg-modules]].
- `exports_behave`: 22 exports on the client and 5 on the server are functions whose models satisfy every requirement of their clauses. This is a part of [[ref:conformance.runtime.exports]], which stays open until the clauses of the other exports are proved. `accounted`: on each side, `specified` and `pending` together are the table, so no export is left out.

### Simplifications {#sec-annex-d-stdlib-pkg-runtime-exports-simplifications}

- The condition `types`, which only type checkers set, is excluded.
- The evaluation of the modules, and the linking of their imports that are not re-exports, are not modelled: that both succeed is checked by the generated tests and by the generator, which compares the namespaces with those of Node.js for seven lists of conditions. The order of the names is not modelled.
- That the function that a binding denotes is the one that a model describes is the reading of the clause names in `Behaves`, not a theorem.

### Generated tests {#sec-annex-d-stdlib-pkg-runtime-exports-tests}

`tests/suite/90-formal-pkg-00-front-10` has one test for each profile of the table and one for the other public modules.

## derived of svelte/store (package 20-stdlib-reactivity-10) {#sec-annex-d-stdlib-pkg-derived}

`SvelteStdlib/Pkg20StdlibReactivity10*.lean` model `derived` ([[ref:sec-store-derived]]) over `writable` and other derived stores, with StoreSet, StoreSubscribe and the store notification queue, for any code of the callbacks. The command `derived-stores` runs the function `runMain`, which the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-derived-definitions}

- `Code` is code of the program: it calls values, creates stores, subscribes, reads the array of the values, returns and throws. A function of the program is any function of its arguments and of what happened before.
- `World` has the store records, the subscriber records, the periods (one for each performance of DerivedStart, with its values, pending set, unsubscribers and cleanup function), the queue and the log. The events `Ev` say why each function is called.
- `World.derive` is `derived` itself; `length` gives the length of a callback from its parameters. `run` performs a `Task`, one for each algorithm; a bound of the depth makes it total, and a result does not depend on it (`run_mono`, `run_det`).
- `Reach` are the states of programs (`main_reach`). `Change` lists the changes that the algorithms make, `Legal` says what precedes each event, and `Inv` links the state and the log (`run_steps`: every run keeps it).
- `Quiet`: the callbacks that a delivery can call write no store, except that a manual callback may call `set` of its own store once. `Aside`, `Direct`: stores that do not depend on the written store, and derived stores that depend on it directly and otherwise only on such stores. `Settled`: no start of a derived store threw. `Messy`, `Missed`: a store was subscribed, or written, in a function that starts or stops it.

### Theorems {#sec-annex-d-stdlib-pkg-derived-theorems}

- `fn_values`, `single`, `array`, `array_empty` ([[ref:lib.store.derived.single]], [[ref:lib.store.derived.array]]): the arguments of every call of a callback.
- `derive_kind`, `length_eq`, `auto`, `set_run` ([[ref:lib.store.derived.auto]]); `manual`, `manual_wrote`, `sync_run` ([[ref:lib.store.derived.manual]]): what the result of a callback does.
- `lazy_subscribe`, `lazy_call`, `lazy_unsubscribe`, `lazy_idle` ([[ref:lib.store.derived.lazy]]); `stopped`, `stopped_call` ([[ref:lib.store.derived.stopped]]); `restart` ([[ref:lib.store.derived.restart]]); `falsy` ([[ref:lib.store.derived.falsy]]).
- `glitch_free`, for every program, and `once`, for any number of dependencies that are derived directly from the written store, or do not depend on it ([[ref:lib.store.derived.glitch-free]]).
- `reentrant_write` and `reentrant_queue`, for every program, and `in_order` ([[ref:lib.store.derived.reentrant-write]]); `twice` ([[ref:lib.store.derived.unequal-paths]]).
- `Pkg20StdlibReactivity10Examples.lean` has programs for which the hypotheses hold, and the examples of the requirements.

### Simplifications {#sec-annex-d-stdlib-pkg-derived-simplifications}

- The dependencies are stores of `svelte/store`; stores with their own `subscribe` are not modelled. User code calls `subscribe` without an invalidate callback.
- Objects of user code are opaque, functions of user code are numbered, and the array of the values is named by its period, so its identity is that period. User code does not change this array.
- The theorems are about programs that end. After a start or a delivery that threw, the reference may behave differently from the model, as that is implementation-defined; `once`, `twice` and `in_order` are about calls in which no function throws.
- The pending set is a set; the reference has a mask of 32 bits, which is a known deviation for more than 32 dependencies.

## The class Tween {#sec-annex-d-stdlib-pkg-tween}

`SvelteStdlib/Pkg21StdlibMotion09*.lean` model frame tasks ([[ref:sec-frame-tasks]]) and a `Tween` ([[ref:sec-tween]]) with its options objects, accessors, movements, promises, and the calls of the functions that the options give. The command `tween-class` runs `construct` and `step`, the functions that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-tween-definitions}

- `Host` is any object with its frame tasks (`Task`: the variables of the callback, [[Active]] and [[Promise]]) and the log of the callbacks that were called. The callback is a parameter that changes the object, may abort tasks, and may throw. `create`, `abort`, `runTask` and `runFrame` are [[ref:sec-createframetask]], [[ref:sec-abortframetask]] and [[ref:sec-runframetasks]]. A frame has a schedule, any list of tasks, since the order of the callbacks is implementation-defined. `HOp` and `hrun` are programs of such operations.
- `Val` is an ECMAScript value; its Numbers are the doubles of [[ref:sec-annex-d-stdlib-pkg-easing]]. A Date object, Array or object has the identity that the program gave it, or 0 for a new one that an interpolator made. `getInterpolator` is [[ref:sec-getinterpolator]].
- `Props` is an options object, `spread` the object spread, and `merge` is [[ref:sec-mergetweenoptions]]. An option is `undefined`, `null`, a Number or a function (`Fn`) that may throw.
- `Slots` are the internal slots of the object, with the properties of the constructor's options object, the log of the calls (`Call`) and the promises that `set` returned. `Move` is the variables of the callback of [[ref:sec-tween-set]] and `Go` those of a movement that has started; `callback` is step 8 and `set` the method. `accessor` is the table of [[ref:sec-tween-accessors]].
- `Op`, `step` and `run` are programs of calls of `set`, reads and assignments, changes of the constructor's options object, and animation frames. `Reach` is the states that they reach and `Inv` their invariant: [[Tasks]] has the active tasks, only the first of them can have started, and each movement that has started made the calls of its start once.
- `FirstFrame` is the first frame of a movement at or after its start time, in any program. `MovedAt` says what a frame does with a movement for given `from`, interpolator and duration. `CurrentAt` is the value of `current` when a callback is called in a frame. `Newest` says that no later movement runs in a frame.

### Theorems {#sec-annex-d-stdlib-pkg-tween-theorems}

- `frame_next_frame`, `frame_abort`, `frame_abort_callback`: [[ref:lib.motion.frame.next-frame]] and [[ref:lib.motion.frame.abort]] for frame tasks in general; `tween_next_frame` and `tween_stopped` for a `Tween`.
- `tween_defaults`, `tween_defaults_run`, `tween_options_merge`, `tween_current_readonly`, `tween_target_setter`: [[ref:lib.motion.tween.defaults]], [[ref:lib.motion.tween.options-merge]], [[ref:lib.motion.tween.current-readonly]], [[ref:lib.motion.tween.target-setter]].
- `tween_set_target`, `tween_duration_zero`: [[ref:lib.motion.tween.set-target]], [[ref:lib.motion.tween.duration-zero]], with every continuation of the program.
- `tween_frames`, `tween_end`, `tween_alone`: [[ref:lib.motion.tween.frames]], [[ref:lib.motion.tween.end]]. The interpolator and the duration of the first frame describe every later frame of the movement. A promise is resolved only by the end of its movement.
- `tween_duration_fn`, `tween_interpolate_option`: [[ref:lib.motion.tween.duration-fn]], [[ref:lib.motion.tween.interpolate-option]]: no call before the first frame, one call in it, and none later.
- `tween_delay`: [[ref:lib.motion.tween.delay]]. It relates the program with the `set` to the program without it, turn by turn.
- `tween_supersede`: [[ref:lib.motion.tween.supersede]], for every earlier movement.
- `tween_continues`: an active movement stops only by its end, by a `set` that takes step 5, or by the start of a later movement. `tween_started_supersedes`: in every reachable state, every movement before one that has started is stopped. `tween_starts`: the calls that the start of a movement makes, whatever else runs in the frame. These have no hypothesis about later movements.
- `fits_frame`, `tween_numbers`: a frame has a result if no function of the options throws, and a program of Numbers with the default easing and interpolator always has one.

### Simplifications {#sec-annex-d-stdlib-pkg-tween-simplifications}

- A frame in which a callback throws has no result, since Annex E leaves what follows to the implementation. The functions of the options are functions of their arguments: they do not call `set` or change state, so no frame task is created during a frame (whether such a task runs in that frame is implementation-defined). A duration function returns a Number.
- A program does not pass on an object that an interpolator made as a new target. Symbols, BigInts, sparse Arrays and getters are not modelled, nor are options that are Strings, Booleans or objects.
- The sources are plain fields: [[ref:lib.motion.tween.reactive]], [[ref:lib.motion.tween.of]] and [[ref:lib.motion.unsafe-mutation]] are not modelled here. A promise is resolved in the frame; the jobs of its reactions are not modelled.

### Generated tests {#sec-annex-d-stdlib-pkg-tween-tests}

`tools/lean-packages/21-stdlib-motion-09.js` writes 14 tests of one or more programs. After each operation a test compares the result, `current` and `target` (with the identity of the objects that the program gave), the calls of the functions of the options, and the states of all promises. The model runs each program with the creation order and with the reverse order of the callbacks in a frame; where the results differ, a test accepts both. The generator also runs these programs and 60 random ones on the reference in a plain process and compares all Numbers bit for bit. A `set` while two movements are active is left out, because the reference stops only the last one (the first note of [[ref:sec-tween-set]]).

## GetInterpolator on the whole recursion (`Pkg21StdlibMotion10*.lean`) {#sec-annex-d-stdlib-pkg-interpolator}

**Definitions.**

- `V` is an ECMAScript value: `undefined`, `null`, Booleans, Numbers (the doubles of [[ref:sec-annex-d-stdlib-pkg-easing]]), Strings, BigInts, Symbols, functions, and objects. An object has an identity (`Id`: one of the program, or the n-th that interpolators made), a kind (ordinary object, Array with its length, Date object with its time value), its own enumerable properties, and the other properties that Get finds, such as inherited ones. An Array has an entry for each element, so it can have holes.
- `getInterpolator` is [[ref:sec-getinterpolator]]. Its result `Interp` is what the closures of the algorithm capture. `call` is a call of it; it gets and returns the number of objects made so far, so an object that it makes has a new identity.
- `Reached a b p x y` says that the recursion for `a` and `b` comes to the values `x` and `y` at the path `p`. `Kept`, `Mismatch`, `ToNull`, `Arrays` and `Objects` are the conditions of the requirements.
- `set`, `callback` and `frames` are the movement of a `Tween` with GetInterpolator, on the frame tasks of `Pkg21StdlibMotion09Frames.lean`. The command `tween-interpolate` runs them.

**Theorems.**

- `interpolate_throws`: GetInterpolator throws exactly if the recursion reaches a pair that [[ref:lib.motion.interpolate.type-mismatch]] or [[ref:lib.motion.interpolate.null]] rejects (`interpolate_type_mismatch`, `interpolate_null`).
- `interpolate_same`, `interpolate_number`, `interpolate_snap`, `interpolate_date`, `interpolate_array`, `interpolate_object`: the value at every reached position, for every t.
- `interpolate_new_each`: two calls return different objects at every position with two Date objects, two Arrays or two other objects.
- `tween_throws`, `tween_frame_throws`: the error comes from the first frame at or after the start time, not from `set` or another frame. `tween_first`, `tween_snap`: `current` in that frame. `start_shown`, `start_snap`: `current` right after the callback in which a movement starts, with any other movements of the `Tween`.

**Simplifications.**

- Values are finite trees: an object that contains itself is not a value of the model. Getters that throw or have side effects, proxies and the key `__proto__` are not modelled, and neither are elements that a second Array inherits from its prototype.
- An object that an interpolator made has no inherited properties in the model, so a later movement that starts from it does not find those of `Object.prototype`.
- `tween_throws`, `tween_first` and `tween_snap` are about a `Tween` without another active movement, and options that are Numbers and an easing function that returns a Number. Movements that supersede others are in `Pkg21StdlibMotion09*.lean`. After an error the behavior is implementation-defined.
- The generated tests leave out a first value that is `undefined` or `null`, where the reference has a defect ([[ref:sec-annex-f-tween-new-entries]], [[ref:sec-annex-f-tween-nullish]]).

## The stores of spring and tweened {#sec-annex-d-stdlib-pkg-legacy-motion}

`SvelteStdlib/Pkg21StdlibMotion11*.lean` model the stores that `spring` and `tweened` return ([[ref:sec-motion-legacy-stores]]). SpringStep and the values of `spring` are those of the class `Spring`; the options objects, interpolators and frame tasks of `tweened` are those of the class `Tween`. The commands `spring-store` and `tweened-store` run `construct` and `step` of the two models, the functions that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-legacy-motion-definitions}

- `Out` is the store of a motion: one writable store of the machine of `Store.lean`, with the values that were written to it. `got` is the values that a subscriber got, `live` says that it is subscribed, and `changes` keeps of a list of written values those that are SafeNotEqual to the value before them.
- `St` is the object of `spring` with its private state, properties, store, frame tasks, promises and the microtasks of step 6 of `set`. `callback`, `set` and `update` follow [[ref:sec-legacy-spring]]. `Op`, `step`, `run` and `Reach` are programs of calls of `set`, `update` and `subscribe`, reads and assignments of the properties, frames and microtasks, and the states that they reach; `Inv` is their invariant. `history` computes the time of the last frame and the last value from the program, and `FrameIs` says what a frame does for a given context of SpringStep.
- In the namespace `Pkg21StdlibMotion11Tweened`, `Slots` is the variables of `tweened`, and `callback` and `set` follow [[ref:sec-legacy-tweened]]. `tween` gives the `Tween` with the same state. `writes` and `written` are the values that an operation and a program write, `FirstFrame` is the first frame of a movement at or after its start time.

### Theorems {#sec-annex-d-stdlib-pkg-legacy-motion-theorems}

- `write_spec`, `subscribe_spec`, `unsubscribe_spec`: what the operations of the store do to every subscriber. `spring_store` and `tweened_store`: [[ref:lib.motion.legacy.spring.store]] and [[ref:lib.motion.legacy.tweened.store]], for every program.
- `spring_set_options`, `spring_params`, `spring_step`, `spring_immediate`, `spring_soft`, `spring_update`, `spring_promise`: the other requirements of `spring`, for every reachable state and every program that follows. `spring_soft_immediate`: an immediate `set` ignores the option `soft`. `spring_step_plain`: without that option the inverse mass is 1. `spring_update_new` and `tweened_update_new`: `update` on a store on which `set` was not called. `spring_like_class`: with `stiffness` and `damping` from 0 to 1 and not both 1, a store and an object of the class `Spring` go through the same values.
- `callback_tween`, `set_tween`, `step_tween`: every operation on the store of `tweened` does to the values, the movements and the promises what it does to a `Tween`, except a `set` while the value is `undefined` or `null`.
- `tweened_options`, `tweened_frames`, `tweened_immediate`, `tweened_update`, `tweened_promise`, `tweened_supersede`: the other requirements of `tweened`. `tweened_continues`: an active movement stops only by its end, by a `set` with the duration 0, or by the start of a later movement. `tweened_started_supersedes`: in every reachable state, every movement before one that has started is stopped. `tweened_numbers`: programs of Numbers always have a result.

### Simplifications {#sec-annex-d-stdlib-pkg-legacy-motion-simplifications}

- The subscribers only log: they do not call `set`, `subscribe` or an unsubscriber. The functions given to `update` and in the options do not change state.
- A frame in which a callback throws has no result, since Annex E leaves what follows to the implementation. The values of `spring` have no identity: an object is a tree. The simplifications of the models of `Spring` and `Tween` hold here too.
- The options are objects or omitted; options that are `null` are not modelled. The options of `spring` are a function from names to values, so getters are not modelled.
- For `spring`, `spring_promise` excludes a `set` after an immediate one that is stopping a movement before the next frame, which Annex E leaves to the implementation; the model does there what the reference does.

### Generated tests {#sec-annex-d-stdlib-pkg-legacy-motion-tests}

`tools/lean-packages/21-stdlib-motion-11.js` writes 18 tests of one or more programs. After each operation a test compares the result, the value of the store, the values that each subscriber got, the calls of the functions given to `update` and in the options, and the states of all promises. For `tweened` the model runs each program with the creation order and with the reverse order of the callbacks in a frame; where the results differ, a test accepts both. The generator also runs these programs and 60 random ones for each store on the reference in a plain process and compares all Numbers bit for bit. How often a frame of `tweened` gives the subscribers an equal object is not compared, because RunFrameTasks may run twice in a frame (Annex E). Two cases are left out: the one that Annex E leaves to the implementation, and a `set` of `tweened` while two movements are active, because the reference stops only the last one (the note of [[ref:sec-legacy-tweened]]).

## Spring and Tween in the reactivity machine {#sec-annex-d-stdlib-pkg-motion-reactive}

`SvelteStdlib/Pkg21StdlibMotion12*.lean` put the objects of the classes `Spring` and `Tween` into the reactivity machine of `SvelteReactivity/Pkg07Reactivity09Machine.lean`, in which reactions create sources, deriveds and effects while they run and every write passes CheckMutation ([[ref:sec-checkmutation]]). What `set`, a frame and the constructors compute is taken from the models of the two classes. The command `motion-reactive` runs `act` and `srv`, the machines that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-motion-reactive-definitions}

- `SRef` and `TRef` are objects: the cells of [[Current]], [[Target]], [[Stiffness]], [[Damping]] and [[Precision]], which are sources, and one more cell with all other slots, which the code only uses as a plain variable (`peek`, `poke`). `springAt` and `tweenAt` are the states of the classes that the cells hold.
- `springSet`, `springAssign`, `springGet`, `springFrameP`, `newSpring`, `springOfP` and the same for `Tween` are the methods as programs of the machine ([[ref:sec-spring-set]], [[ref:sec-spring-accessors]], [[ref:sec-springframe]], [[ref:sec-spring-of]], [[ref:sec-tween-set]], [[ref:sec-tween-of]]). `SpringSetDone` and `TweenSetDone` say that a call of `set` has changed the cells as `set` of the class does, and no other cell.
- `tagFn` is the function of the effect of a template expression over sources, for a mode of [[ref:sec-legacy-template-expressions]], and `textOf` the text that its last run wrote. `Act` and `Reach` are the actions on a page (code outside every reaction, flushes, animation frames, destructions of effects) and the states that they reach.
- `Expr` is a template expression that may decide from the values that it has read what it reads next; `exprFn` is the function of its effect. `exprEff` is the effect of an expression in the machine of Annex D.1.
- `LastRun` relates a state to the last complete run of an effect. `Setter` is the effect of `Spring.of` or `Tween.of`, and `SetRun` one run of it.
- `srv` is a server machine for the same programs: state variables are variables, a derived is evaluated by its first read and keeps its value, effects do not run, and there is no CheckMutation; `stack` records the deriveds that are being evaluated.
- `ofEff` is the effect of `Spring.of` and `Tween.of` in the machine of Annex D.1.

### Theorems {#sec-annex-d-stdlib-pkg-motion-reactive-theorems}

- `spring_set_unsafe`, `tween_set_unsafe`, `spring_set_inner`, `tween_set_inner`: [[ref:lib.motion.unsafe-mutation]], at any point of the function of any derived. `spring_assign_unsafe`, `tween_assign_unsafe`: [[ref:lib.motion.unsafe-mutation.accessors]]. `spring_set_untracked`, `tween_set_untracked`, `spring_assign_untracked`: inside `untrack` the same writes complete ([[ref:sec-checkmutation]] step 2).
- `spring_set_server`, `tween_set_server`, `spring_assign_server`, `tween_assign_server`, `spring_instant_server`: [[ref:lib.motion.unsafe-mutation.server]], whatever deriveds are being evaluated. The effect on the slots is the relation of `spring_set_outside` and `tween_set_outside`, the theorems about calls outside every reaction on the client; `spring_assign_outside` is the one for the accessor properties.
- `last_run`: in every reachable state, what an effect depends on comes from one complete run of its function, unless its last run threw. `changed_reruns`: a changed source runs the effects that read it again. `dead_never_runs`, `kill_under`: a destroyed effect, and every effect below it, never runs again.
- `spring_get_depends`, `tween_get_depends`, `tag_shows`, `frame_template`, `spring_template`, `tween_template`, `expr_shows`, `expr_template`, `expr_current_derived`: [[ref:lib.motion.spring.reactive]] and [[ref:lib.motion.tween.reactive]].
- `spring_of_call`, `spring_of_initial`, `tween_of_call`, `tween_of_initial`, `of_last`, `of_current`, `of_current_expr`, `of_reruns`, `of_current_derived`, `of_ends`: [[ref:lib.motion.spring.of]], [[ref:lib.motion.spring.of-options]] and [[ref:lib.motion.tween.of]].

### Simplifications {#sec-annex-d-stdlib-pkg-motion-reactive-simplifications}

- The promise that `set` returns is not a value of a program; its state is in the plain slots. The current time is a plain variable. A reference to an object is not a value that can move.
- The theorems about calls that complete are for programs without `$inspect` and outside experimental async. Those about the last run of an effect exclude an effect whose last run threw or that a flush ending with an exception dropped.
- In the machine with the objects, a template expression reads sources; an expression that reads deriveds is covered by `expr_current_derived` and by the generated tests. The first call of `fn` by `Spring.of` happens in the run of the active effect; the machine has no effect whose function is untracked, so a component is an effect that creates its own state.
- `of_current_derived` and `expr_current_derived` are about the machine of Annex D.1, which has every acyclic graph of deriveds but no objects: `set` is there the Set of [[Target]].
- The order of the frame tasks in a frame is a parameter, since Annex E leaves it to the implementation. On the server no frame is modelled.

### Generated tests {#sec-annex-d-stdlib-pkg-motion-reactive-tests}

`tools/lean-packages/21-stdlib-motion-12.js` writes 6 tests: template expressions over all properties of both classes in runes mode and in an unmarked legacy component, after assignments and frames, one of which reads `current` only while a condition holds; deriveds, expressions with a call and effects that read each property, with the runs of the effects; every write from a derived, to an object from outside (caught by the derived or by its reader) to an object that another evaluation in progress has created, inside `untrack`, and to an object of the evaluation; the same writes on the server inside nested deriveds; and `Spring.of` and `Tween.of` with options, a state, a derived, frames, the destruction of the active effect and an active effect that runs again. The expected texts, values and exceptions are those of the model.

## prefersReducedMotion with events that reactions dispatch (package 21-stdlib-motion-15) {#sec-annex-d-stdlib-pkg-reduced-events}

`SvelteStdlib/Pkg21StdlibMotion15*.lean` model `prefersReducedMotion` ([[ref:sec-prefers-reduced-motion]]) in programs whose effects dispatch the `change` event, write state and create effects. They extend the model of `MediaQuery` of [[ref:sec-annex-d-stdlib-pkg-media]], whose functions run all reads, writes, events and deriveds, and use the module graph of [[ref:sec-annex-d-stdlib-pkg-modules]]. The command `reduced-motion` runs `runN`, the function that the theorems are about.

### Definitions {#sec-annex-d-stdlib-pkg-reduced-events-definitions}

- `NCode` is the body of an effect: pieces of user code (`UCode`), calls of `untrack`, and creations of child effects, each a `user` effect or one that runs when it is created (`pre` effects, the effects of a template). `execN` runs it. A `change` event can be dispatched at any point of it, and in deriveds and in code outside.
- `runEffN` is RunEffect ([[ref:sec-runeffect]]): the effects below the effect are destroyed, then its function runs. `visitN` is the check of [[ref:sec-isdirty]] before it.
- `passN` is ProcessBatch ([[ref:sec-processbatch]]) with ResolveRoots and TraverseEffectTree, for trees without branch effects; `flushSyncN` is Flush ([[ref:sec-flush]]).
- `created`, `motionCode` and `reducedMotion` are the evaluation of `svelte/motion` and the object that its export denotes, computed from the module graph. `start` is the state after the evaluation of `svelte/reactivity/window` and `svelte/motion`.

### Theorems {#sec-annex-d-stdlib-pkg-reduced-events-theorems}

- `reduced_first`, `reduced_object`: the export is the first object, and in every later state it is that object, with the list that `matchMedia` returned for the query (`runN_k`, `exec_k` and `execN_k` say that every program and all code keep it). `reduced_read`: a read of `prefersReducedMotion.current` in any such state calls *subscribe* for this list, the event that the next theorems speak about.
- `reduced_reruns_effect` ([[ref:lib.motion.reduced.reactive]]): an effect of any kind, at any depth, that read `current` and is alive at the end of the flush began to run again after the event, whoever dispatched it: code outside, another effect, its parent, its child, a derived, or the run that read `current`.
- `reduced_reruns_derived`, `reduced_reread_derived` ([[ref:lib.motion.reduced.reactive]]): the same for a derived that an effect reaches at the end, unless an evaluation in progress had read it (the exception of the requirement); and the next read of the derived after the event evaluates it, in every case.
- `runN_run`: every program is an execution in the sense of the packages 20-stdlib-reactivity-06 and 07, so their invariants hold. `flushSyncN_settled`: at the end of a flush no effect is dirty.

`Pkg21StdlibMotion15Examples.lean` has programs that satisfy the hypotheses.

### Simplifications {#sec-annex-d-stdlib-pkg-reduced-events-simplifications}

- Those of [[ref:sec-annex-d-stdlib-pkg-media]]: the theorems suppose that the call stack does not overflow and that the flush ends normally.
- Deriveds do not create effects, no effect calls `flushSync()`, and there are no blocks (branch effects). An exception that a body does not catch is only logged.
- The teardown functions of user effects are not modelled, so no theorem speaks about an event that one of them dispatches. Independent trees are processed in the order of their creation, which is implementation-defined.
- When a derived dispatches the event after it read another derived that depends on the list, the model evaluates both again in the flush; chapter 7 and svelte 5.59.2 keep the outer one. This is the exception of the requirement: `reduced_reruns_derived` excludes it, and the generator leaves it out (hand-written test `20-stdlib-reactivity/mediaquery-change-in-derived-dependency`).

The generator `tools/lean-packages/21-stdlib-motion-15.js` writes 4 tests, one with a random program. It leaves out a dispatch in the first run of an effect after its read, and a run that reads a derived before and after the dispatch, where svelte 5.59.2 loses the update ([[ref:sec-annex-f-inv-read-version]]). With `--fuzz`, 76 random programs of 8 segments agreed with svelte 5.59.2.
